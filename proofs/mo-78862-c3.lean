import OMAStatements.S_mo_78862_c3

/-!
Proof of `OMA.S_mo_78862_c3.main`.

Builds on the germ-level Euler invariance helpers (`euler_eventuallyEq`, `eulerIter_zero`)
and the `∂` vs `∂ - 1` counterexample idea from `mo-78862-c2`, extending them with:
- local power-series primitives and Cauchy-majorant local existence and uniqueness for linear
  analytic ODE systems, yielding good balls and `finrank = n` for all `n : ℕ` (including `n = 0`);
- global analytic continuation along paths, homotopy invariance via a Lebesgue-number grid,
  and the unique monodromy representation `π₁(U, b) → GL(V)`;
- the short exact sequence `0 → ℂ_triv → V → V₀ → 0` of `π₁(U, b)`-representations;
- direct verification of regular singularities on `ℙ¹` and non-isomorphic monodromy
  representations for `∂²` versus `(∂ - 1)∂` on `ℂ \ {0}`.
-/

namespace OMA.P_mo_78862_c3
noncomputable section

open OMA.S_mo_78862_c3 Complex Filter
open scoped Topology Nat

-- Section 1: Basic euler / eulerOp / SolGermSet lemmas

lemma euler_eventuallyEq {f g : Fn} {q : ℂ} (h : f =ᶠ[𝓝 q] g) :
    euler f =ᶠ[𝓝 q] euler g := by
  filter_upwards [h.eventuallyEq_nhds] with z hz
  exact congrArg (z * ·) hz.deriv_eq

lemma eulerIter_eventuallyEq (k : ℕ) {f g : Fn} {q : ℂ} (h : f =ᶠ[𝓝 q] g) :
    (euler^[k]) f =ᶠ[𝓝 q] (euler^[k]) g := by
  induction k generalizing f g with
  | zero => exact h
  | succ k ih =>
    simpa only [Function.iterate_succ_apply] using ih (euler_eventuallyEq h)

lemma eulerOp_eventuallyEq {n : ℕ} (a : Fin n → Fn) {f g : Fn} {q : ℂ} (h : f =ᶠ[𝓝 q] g) :
    eulerOp a f =ᶠ[𝓝 q] eulerOp a g := by
  have hn := eulerIter_eventuallyEq n h
  have hi : ∀ i : Fin n, (euler^[i.val]) f =ᶠ[𝓝 q] (euler^[i.val]) g :=
    fun i => eulerIter_eventuallyEq i.val h
  filter_upwards [hn, Filter.eventually_all.mpr hi] with z hzn hzi
  simp only [eulerOp, hzn, hzi]

lemma analyticAt_euler {f : Fn} {q : ℂ} (hf : AnalyticAt ℂ f q) :
    AnalyticAt ℂ (euler f) q :=
  analyticAt_id.mul hf.deriv

lemma analyticAt_eulerIter (k : ℕ) {f : Fn} {q : ℂ} (hf : AnalyticAt ℂ f q) :
    AnalyticAt ℂ ((euler^[k]) f) q := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact analyticAt_euler ih

lemma eulerIter_zero (k : ℕ) : (euler^[k]) (fun _ => 0) = (fun _ => 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext z
    simp [euler]

lemma euler_add_eventuallyEq {f g : Fn} {q : ℂ}
    (hf : AnalyticAt ℂ f q) (hg : AnalyticAt ℂ g q) :
    euler (f + g) =ᶠ[𝓝 q] euler f + euler g := by
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
  simp only [euler, Pi.add_apply, deriv_add hfz.differentiableAt hgz.differentiableAt, mul_add]

lemma eulerIter_add_eventuallyEq (k : ℕ) {f g : Fn} {q : ℂ}
    (hf : AnalyticAt ℂ f q) (hg : AnalyticAt ℂ g q) :
    (euler^[k]) (f + g) =ᶠ[𝓝 q] (euler^[k]) f + (euler^[k]) g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (euler_eventuallyEq ih).trans
      (euler_add_eventuallyEq (analyticAt_eulerIter k hf) (analyticAt_eulerIter k hg))

lemma euler_smul_eventuallyEq (c : ℂ) {f : Fn} {q : ℂ} (hf : AnalyticAt ℂ f q) :
    euler (c • f) =ᶠ[𝓝 q] c • euler f := by
  filter_upwards [hf.eventually_analyticAt] with z hfz
  simp only [euler, Pi.smul_apply, smul_eq_mul]
  change z * deriv (fun y => c * f y) z = c * (z * deriv f z)
  rw [deriv_const_mul c hfz.differentiableAt]
  ring

lemma eulerIter_smul_eventuallyEq (k : ℕ) (c : ℂ) {f : Fn} {q : ℂ} (hf : AnalyticAt ℂ f q) :
    (euler^[k]) (c • f) =ᶠ[𝓝 q] c • (euler^[k]) f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (euler_eventuallyEq ih).trans (euler_smul_eventuallyEq c (analyticAt_eulerIter k hf))

lemma eulerOp_zero {n : ℕ} (a : Fin n → Fn) : eulerOp a (fun _ => 0) = (fun _ => 0) := by
  funext q
  simp [eulerOp, eulerIter_zero]

lemma eulerOp_add_eventuallyEq {n : ℕ} (a : Fin n → Fn) {f g : Fn} {q : ℂ}
    (hf : AnalyticAt ℂ f q) (hg : AnalyticAt ℂ g q) :
    eulerOp a (f + g) =ᶠ[𝓝 q] eulerOp a f + eulerOp a g := by
  have hn := eulerIter_add_eventuallyEq n hf hg
  have hi : ∀ i : Fin n, (euler^[i.val]) (f + g) =ᶠ[𝓝 q] (euler^[i.val]) f + (euler^[i.val]) g :=
    fun i => eulerIter_add_eventuallyEq i.val hf hg
  filter_upwards [hn, Filter.eventually_all.mpr hi] with z hzn hzi
  simp only [eulerOp, Pi.add_apply, hzn, hzi, mul_add, Finset.sum_add_distrib]
  ring

lemma eulerOp_smul_eventuallyEq {n : ℕ} (a : Fin n → Fn) (c : ℂ) {f : Fn} {q : ℂ}
    (hf : AnalyticAt ℂ f q) :
    eulerOp a (c • f) =ᶠ[𝓝 q] c • eulerOp a f := by
  have hn := eulerIter_smul_eventuallyEq n c hf
  have hi : ∀ i : Fin n, (euler^[i.val]) (c • f) =ᶠ[𝓝 q] c • (euler^[i.val]) f :=
    fun i => eulerIter_smul_eventuallyEq i.val c hf
  filter_upwards [hn, Filter.eventually_all.mpr hi] with z hzn hzi
  simp only [eulerOp, Pi.smul_apply, smul_eq_mul, hzn, hzi]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

def solSubmodule {n : ℕ} (a : Fin n → Fn) (q : ℂ) : Submodule ℂ (Germ (𝓝 q) ℂ) where
  carrier := SolGermSet (eulerOp a) q
  zero_mem' := ⟨fun _ => 0, rfl, analyticAt_const, by simp [eulerOp_zero]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf, hDf⟩ ⟨g, rfl, hg, hDg⟩
    refine ⟨f + g, rfl, hf.add hg, ?_⟩
    filter_upwards [eulerOp_add_eventuallyEq a hf hg, hDf, hDg] with z hz h1 h2
    simp [hz, h1, h2]
  smul_mem' := by
    rintro c _ ⟨f, rfl, hf, hDf⟩
    refine ⟨c • f, rfl, analyticAt_const.mul hf, ?_⟩
    filter_upwards [eulerOp_smul_eventuallyEq a c hf, hDf] with z hz h1
    simp [hz, h1]

lemma eulerOp_shiftCoeff {n : ℕ} (a : Fin n → Fn) :
    eulerOp (shiftCoeff a) = eulerOp a ∘ euler := by
  funext f q
  simp only [eulerOp, shiftCoeff, Function.comp_apply, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add, Function.iterate_succ_apply]
  rfl

lemma hasOnlyRegularSingularities_shiftCoeff {n : ℕ} (a : Fin n → Fn) :
    HasOnlyRegularSingularities (shiftCoeff a) ↔ HasOnlyRegularSingularities a := by
  simp only [HasOnlyRegularSingularities, Fin.forall_fin_succ, shiftCoeff,
    Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
  refine ⟨fun ⟨h0, hinf, hf⟩ => ⟨h0.2, hinf.2, fun q₀ hq => (hf q₀ hq).2⟩,
    fun ⟨h0, hinf, hf⟩ => ⟨⟨⟨0, analyticAt_const, .rfl⟩, h0⟩,
      ⟨⟨0, analyticAt_const, .rfl⟩, hinf⟩,
      fun q₀ hq => ⟨⟨0, analyticAt_const, Eventually.of_forall fun _ => by simp⟩, hf q₀ hq⟩⟩⟩

-- Section 2: Power series toolkit and linear analytic ODEs

lemma analyticAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → Fn} {q : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) q) :
    AnalyticAt ℂ (fun z => ∑ i ∈ s, f i z) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a s ha ih =>
    have h1 : AnalyticAt ℂ (f a) q := hf a (Finset.mem_insert_self a s)
    have h2 : AnalyticAt ℂ (fun z => ∑ i ∈ s, f i z) q :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun z => ∑ i ∈ insert a s, f i z) = f a + (fun z => ∑ i ∈ s, f i z) := by
      funext z; exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

lemma exists_series_of_analyticAt {f : ℂ → ℂ} {q₀ : ℂ} (hf : AnalyticAt ℂ f q₀) :
    ∃ (c : ℕ → ℂ) (r C : ℝ), 0 < r ∧ 0 < C ∧
      (∀ m, ‖c m‖ ≤ C / r ^ m) ∧
      (∀ z ∈ Metric.ball q₀ r, HasSum (fun m => c m * (z - q₀) ^ m) (f z)) := by
  rcases hf with ⟨p, r', hfp⟩
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hfp.r_pos
  have hr₀_rad : (r₀ : ENNReal) < p.radius := lt_of_lt_of_le hr₀_lt hfp.r_le
  have hr₀_pos' : (0 : NNReal) < r₀ := by exact_mod_cast hr₀_pos
  have hr₀_real : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀_pos'
  obtain ⟨C, hC_pos, hC⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hr₀_pos' hr₀_rad
  refine ⟨fun m => p.coeff m, (r₀ : ℝ), C, hr₀_real, hC_pos, ?_, ?_⟩
  · intro m
    calc ‖p.coeff m‖ = ‖p m (fun _ => 1)‖ := rfl
      _ ≤ ‖p m‖ * ∏ _i : Fin m, ‖(1 : ℂ)‖ := (p m).le_opNorm _
      _ = ‖p m‖ := by simp
      _ ≤ C / (r₀ : ℝ) ^ m := hC m
  · intro z hz
    have hze : z ∈ Metric.eball q₀ r' := by
      rw [Metric.mem_eball, edist_dist]
      have hlt : ENNReal.ofReal (dist z q₀) < (r₀ : ENNReal) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hr₀_real).mpr hz
      exact lt_trans hlt hr₀_lt
    have hs := hfp.hasSum_sub hze
    refine hs.congr_fun fun m => ?_
    have h1 : p m (fun _ => z - q₀) = (z - q₀) ^ m • p m (fun _ => 1) := by
      have := (p m).map_smul_univ (fun _ : Fin m => z - q₀) (fun _ : Fin m => (1 : ℂ))
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
      exact this
    rw [h1, smul_eq_mul, mul_comm]
    rfl

lemma summable_nat_mul_pow {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Summable (fun m : ℕ => (m : ℝ) * θ ^ (m - 1)) := by
  rw [← summable_nat_add_iff 1]
  have hρ : ∃ ρ : ℝ, θ < ρ ∧ ρ < 1 := exists_between hθ1
  rcases hρ with ⟨ρ, hθρ, hρ1⟩
  have hρ0 : 0 < ρ := lt_of_le_of_lt hθ0 hθρ
  have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (θ / ρ) ^ m) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) * (θ / ρ) ^ m) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one (div_nonneg hθ0 hρ0.le) ((div_lt_one hρ0).mpr hθρ)
    have h2 : Tendsto (fun m : ℕ => (θ / ρ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hθ0 hρ0.le) ((div_lt_one hρ0).mpr hθρ)
    simpa [add_mul, one_mul] using h1.add h2
  have hbdd : ∀ᶠ (m : ℕ) in cofinite, ‖((m : ℝ) + 1) * θ ^ m‖ ≤ ρ ^ m := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hlim.eventually (ge_mem_nhds zero_lt_one)] with m hm
    rw [Real.norm_of_nonneg (by positivity)]
    have hmul : ((m : ℝ) + 1) * (θ / ρ) ^ m * ρ ^ m ≤ 1 * ρ ^ m :=
      mul_le_mul_of_nonneg_right hm (pow_nonneg hρ0.le m)
    have hdiv : (θ / ρ) ^ m * ρ ^ m = θ ^ m := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero m hρ0.ne')]
    linarith [show ((m : ℝ) + 1) * θ ^ m = ((m : ℝ) + 1) * (θ / ρ) ^ m * ρ ^ m by
      rw [mul_assoc, hdiv]]
  simpa [Nat.cast_add, Nat.cast_one] using
    Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one hρ0.le hρ1) hbdd

lemma summable_powerSeries {c : ℕ → ℂ} {q₀ : ℂ} {B C R : ℝ}
    (hB : 0 < B) (hRB : R * B < 1)
    (hc : ∀ m, ‖c m‖ ≤ C * B ^ m) {z : ℂ} (hz : z ∈ Metric.ball q₀ R) :
    Summable (fun m => ‖c m * (z - q₀) ^ m‖) := by
  have hdist : ‖z - q₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hθ1 : ‖z - q₀‖ * B < 1 := lt_trans (mul_lt_mul_of_pos_right hdist hB) hRB
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    ((summable_geometric_of_lt_one (by positivity) hθ1).mul_left C)
  rw [norm_mul, norm_pow, mul_pow]
  calc ‖c m‖ * ‖z - q₀‖ ^ m ≤ (C * B ^ m) * ‖z - q₀‖ ^ m :=
        mul_le_mul_of_nonneg_right (hc m) (by positivity)
    _ = C * (‖z - q₀‖ ^ m * B ^ m) := by ring

lemma hasDerivAt_powerSeries {c : ℕ → ℂ} (q₀ : ℂ) {B C R : ℝ}
    (hB : 0 < B) (hC : 0 ≤ C) (_hR : 0 < R) (hRB : R * B < 1)
    (hc : ∀ m, ‖c m‖ ≤ C * B ^ m) :
    (∀ z ∈ Metric.ball q₀ R,
      HasDerivAt (fun w => ∑' m : ℕ, c m * (w - q₀) ^ m)
        (∑' m : ℕ, (((m + 1 : ℕ) : ℂ) * c (m + 1)) * (z - q₀) ^ m) z) ∧
    AnalyticOnNhd ℂ (fun w => ∑' m : ℕ, c m * (w - q₀) ^ m) (Metric.ball q₀ R) ∧
    (∑' m : ℕ, c m * (q₀ - q₀) ^ m) = c 0 := by
  have hderiv : ∀ z ∈ Metric.ball q₀ R,
      HasDerivAt (fun w => ∑' m : ℕ, c m * (w - q₀) ^ m)
        (∑' m : ℕ, (((m + 1 : ℕ) : ℂ) * c (m + 1)) * (z - q₀) ^ m) z := by
    intro z hz
    have hdist : dist z q₀ < R := hz
    obtain ⟨r, hzr, hrR⟩ := exists_between hdist
    have hr0 : 0 ≤ r := le_trans dist_nonneg hzr.le
    have hrB : r * B < 1 := lt_trans (mul_lt_mul_of_pos_right hrR hB) hRB
    let g : ℕ → ℂ → ℂ := fun m w => c m * (w - q₀) ^ m
    let g' : ℕ → ℂ → ℂ := fun m w => if m = 0 then 0 else (m : ℂ) * c m * (w - q₀) ^ (m - 1)
    let u : ℕ → ℝ := fun m => C * B * ((m : ℝ) * (r * B) ^ (m - 1))
    have hu : Summable u := (summable_nat_mul_pow (by positivity) hrB).mul_left (C * B)
    have hg : ∀ m w, w ∈ Metric.ball q₀ r → HasDerivAt (g m) (g' m w) w := by
      intro m w _
      cases m with
      | zero => simpa [g, g'] using hasDerivAt_const w (c 0)
      | succ m =>
        have h1 : HasDerivAt (fun w => (w - q₀) ^ (m + 1))
            (((m + 1 : ℕ) : ℂ) * (w - q₀) ^ m) w := by
          have hcomp := (hasDerivAt_pow (m + 1) (w - q₀)).comp w ((hasDerivAt_id w).sub_const q₀)
          simpa [Function.comp_def] using hcomp
        simpa [g, g', mul_left_comm, mul_assoc, mul_comm] using h1.const_mul (c (m + 1))
    have hg' : ∀ m w, w ∈ Metric.ball q₀ r → ‖g' m w‖ ≤ u m := by
      intro m w hw
      cases m with
      | zero => simp [g', u]
      | succ m =>
        have hwr : ‖w - q₀‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
        simp only [g', u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        calc ((m + 1 : ℕ) : ℝ) * ‖c (m + 1)‖ * ‖w - q₀‖ ^ m
            ≤ ((m + 1 : ℕ) : ℝ) * (C * B ^ (m + 1)) * r ^ m := by
              gcongr
              exact hc (m + 1)
          _ = C * B * (((m + 1 : ℕ) : ℝ) * (r * B) ^ m) := by
              rw [pow_succ, mul_pow]; ring
    have hg0 : Summable (fun m => g m q₀) := by
      refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
      simp only [Finset.mem_singleton] at hm
      simp [g, zero_pow hm]
    have hz_mem : z ∈ Metric.ball q₀ r := hzr
    have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball q₀ r).isPreconnected hg hg' (Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg hzr))
      hg0 hz_mem
    exact htsum.congr_deriv (by
      have hsum : Summable (fun m => g' m z) :=
        Summable.of_norm_bounded (g := u) hu (fun m => hg' m z hzr)
      rw [hsum.tsum_eq_zero_add]
      simp [g', mul_assoc])
  refine ⟨hderiv, ?_, ?_⟩
  · exact DifferentiableOn.analyticOnNhd
      (fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt) Metric.isOpen_ball
  · rw [tsum_eq_single 0]
    · simp
    · intro m hm; simp [zero_pow hm]

lemma exists_analyticAt_deriv_eq {h : ℂ → ℂ} {q₀ : ℂ} (hh : AnalyticAt ℂ h q₀) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f q₀ ∧ ∀ᶠ z in 𝓝 q₀, deriv f z = h z := by
  obtain ⟨c, r, C, hr, hC, hc, hsum⟩ := exists_series_of_analyticAt hh
  let d : ℕ → ℂ := fun m => match m with | 0 => 0 | m + 1 => c m / ((m + 1 : ℕ) : ℂ)
  have hd : ∀ m, ‖d m‖ ≤ (C * r) * (r⁻¹) ^ m := by
    intro m
    cases m with
    | zero => simp [d]; positivity
    | succ m =>
      simp only [d, norm_div]
      have h1 : (1 : ℝ) ≤ ‖((m + 1 : ℕ) : ℂ)‖ := by
        rw [Complex.norm_natCast]
        exact_mod_cast Nat.succ_pos m
      calc ‖c m‖ / ‖((m + 1 : ℕ) : ℂ)‖ ≤ ‖c m‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one h1
        _ = ‖c m‖ := div_one _
        _ ≤ C / r ^ m := hc m
        _ = (C * r) * (r⁻¹) ^ (m + 1) := by
          rw [inv_pow, pow_succ]; field_simp
  have hRB : (r / 2) * r⁻¹ < 1 := by
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hr.ne']; norm_num
  have hp := hasDerivAt_powerSeries q₀ (inv_pos.mpr hr) (by positivity) (half_pos hr) hRB hd
  refine ⟨fun w => ∑' m, d m * (w - q₀) ^ m, hp.2.1 q₀ (Metric.mem_ball_self (half_pos hr)), ?_⟩
  filter_upwards [Metric.ball_mem_nhds q₀ (half_pos hr)] with z hz
  have hdz := (hp.1 z hz).deriv
  rw [hdz]
  have hz' : z ∈ Metric.ball q₀ r := Metric.ball_subset_ball (by linarith) hz
  rw [← (hsum z hz').tsum_eq]
  congr 1
  funext m
  simp only [d]
  have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [mul_div_cancel₀ _ hne]

def odeCoeff {n : ℕ} (c : Fin n → Fin n → ℕ → ℂ) (v : Fin n → ℂ) : ℕ → Fin n → ℂ
  | 0, i => v i
  | m + 1, i =>
      (((m + 1 : ℕ) : ℂ))⁻¹ *
        ∑ k ∈ Finset.range (m + 1), ∑ j : Fin n, c i j k * odeCoeff c v (m - k) j

lemma odeCoeff_norm_le {n : ℕ} {c : Fin n → Fin n → ℕ → ℂ} {v : Fin n → ℂ}
    {r₀ C₀ B M : ℝ} (hr₀ : 0 < r₀) (hC₀ : 0 ≤ C₀) (hB : 0 < B) (hM : 0 ≤ M)
    (hrB : 2 ≤ r₀ * B) (hnC : 2 * (n : ℝ) * C₀ ≤ B)
    (hc : ∀ i j k, ‖c i j k‖ ≤ C₀ / r₀ ^ k) (hv : ∀ i, ‖v i‖ ≤ M) :
    ∀ m i, ‖odeCoeff c v m i‖ ≤ M * B ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i
    cases m with
    | zero => simpa [odeCoeff] using hv i
    | succ m =>
      simp only [odeCoeff, norm_mul, norm_inv]
      have h1 : ‖((m + 1 : ℕ) : ℂ)‖⁻¹ ≤ 1 := by
        rw [Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos m)
      have hgeom : ∑ k ∈ Finset.range (m + 1), (r₀ * B)⁻¹ ^ k ≤ 2 := by
        calc ∑ k ∈ Finset.range (m + 1), (r₀ * B)⁻¹ ^ k
            ≤ ∑ k ∈ Finset.range (m + 1), ((1 : ℝ) / 2) ^ k := by
              apply Finset.sum_le_sum
              intro k _
              exact pow_le_pow_left₀ (by positivity) (by rw [one_div]; exact inv_anti₀ zero_lt_two hrB) k
          _ ≤ 2 := by
              rw [geom_sum_eq (by norm_num)]
              have hnonneg : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (m + 1) := by positivity
              have hrewrite : (((1 : ℝ) / 2) ^ (m + 1) - 1) / ((1 : ℝ) / 2 - 1) =
                  2 * (1 - ((1 : ℝ) / 2) ^ (m + 1)) := by ring
              linarith
      have hsum : ‖∑ k ∈ Finset.range (m + 1), ∑ j : Fin n, c i j k * odeCoeff c v (m - k) j‖
          ≤ M * B ^ (m + 1) := by
        calc ‖∑ k ∈ Finset.range (m + 1), ∑ j : Fin n, c i j k * odeCoeff c v (m - k) j‖
            ≤ ∑ k ∈ Finset.range (m + 1), ∑ j : Fin n, ‖c i j k * odeCoeff c v (m - k) j‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_sum_le _ _)
          _ ≤ ∑ k ∈ Finset.range (m + 1), ∑ _j : Fin n, (C₀ / r₀ ^ k) * (M * B ^ (m - k)) := by
              apply Finset.sum_le_sum; intro k hk
              apply Finset.sum_le_sum; intro j _
              rw [norm_mul]
              exact mul_le_mul (hc i j k) (ih (m - k) (by omega) j) (norm_nonneg _) (by positivity)
          _ = (n : ℝ) * C₀ * M * B ^ m * ∑ k ∈ Finset.range (m + 1), (r₀ * B)⁻¹ ^ k := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k hk
              have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hpow : B ^ (m - k) = B ^ m / B ^ k := by
                rw [eq_div_iff (pow_ne_zero k hB.ne'), ← pow_add, Nat.sub_add_cancel hkm]
              rw [hpow, inv_pow, mul_pow]
              field_simp
          _ ≤ (n : ℝ) * C₀ * M * B ^ m * 2 := by gcongr
          _ = (2 * (n : ℝ) * C₀) * (M * B ^ m) := by ring
          _ ≤ B * (M * B ^ m) := by gcongr
          _ = M * B ^ (m + 1) := by rw [pow_succ]; ring
      calc ‖((m + 1 : ℕ) : ℂ)‖⁻¹ * ‖∑ k ∈ Finset.range (m + 1), ∑ j : Fin n, c i j k * odeCoeff c v (m - k) j‖
          ≤ 1 * (M * B ^ (m + 1)) :=
            mul_le_mul h1 hsum (norm_nonneg _) zero_le_one
        _ = M * B ^ (m + 1) := one_mul _

lemma exists_local_ode_solution {n : ℕ} (A : Fin n → Fin n → Fn) {q₀ : ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (A i j) q₀) :
    ∃ R > 0, ∀ v : Fin n → ℂ, ∃ Y : Fin n → Fn,
      (∀ i, AnalyticOnNhd ℂ (Y i) (Metric.ball q₀ R)) ∧
      (∀ i, Y i q₀ = v i) ∧
      (∀ z ∈ Metric.ball q₀ R, ∀ i, deriv (Y i) z = ∑ j : Fin n, A i j z * Y j z) := by
  choose c r C hr hC hc hsum using fun i j => exists_series_of_analyticAt (hA i j)
  let pairs : Finset (Fin n × Fin n) := Finset.univ
  have hr₀_ex : ∃ r₀ > 0, ∀ i j, r₀ ≤ r i j := by
    by_cases hne : pairs.Nonempty
    · refine ⟨pairs.inf' hne (fun p => r p.1 p.2), ?_, fun i j => Finset.inf'_le _ (Finset.mem_univ (i, j))⟩
      change 0 < pairs.inf' hne (fun p => r p.1 p.2)
      rw [Finset.lt_inf'_iff]; intro p _; exact hr p.1 p.2
    · exact ⟨1, zero_lt_one, fun i j => (hne ⟨(i, j), Finset.mem_univ _⟩).elim⟩
  have hC₀_ex : ∃ C₀ > 0, ∀ i j, C i j ≤ C₀ := by
    by_cases hne : pairs.Nonempty
    · refine ⟨pairs.sup' hne (fun p => C p.1 p.2), ?_, fun i j => Finset.le_sup' (fun p => C p.1 p.2) (Finset.mem_univ (i, j))⟩
      rcases hne with ⟨p, hp⟩
      exact lt_of_lt_of_le (hC p.1 p.2) (Finset.le_sup' (fun p => C p.1 p.2) hp)
    · exact ⟨1, zero_lt_one, fun i j => (hne ⟨(i, j), Finset.mem_univ _⟩).elim⟩
  obtain ⟨r₀, hr₀, hr₀_le⟩ := hr₀_ex
  obtain ⟨C₀, hC₀, hC₀_ge⟩ := hC₀_ex
  have hc' : ∀ i j k, ‖c i j k‖ ≤ C₀ / r₀ ^ k := by
    intro i j k
    calc ‖c i j k‖ ≤ C i j / r i j ^ k := hc i j k
      _ ≤ C₀ / r₀ ^ k :=
        div_le_div₀ hC₀.le (hC₀_ge i j) (pow_pos hr₀ k) (pow_le_pow_left₀ hr₀.le (hr₀_le i j) k)
  let B : ℝ := max (2 / r₀) (2 * (n : ℝ) * C₀ + 1)
  have hB : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hrB : 2 ≤ r₀ * B := by
    calc (2 : ℝ) = r₀ * (2 / r₀) := by field_simp
      _ ≤ r₀ * B := mul_le_mul_of_nonneg_left (le_max_left _ _) hr₀.le
  have hnC : 2 * (n : ℝ) * C₀ ≤ B := le_trans (by linarith) (le_max_right _ _)
  let R : ℝ := min (r₀ / 2) (1 / (2 * B))
  have hR : 0 < R := lt_min (half_pos hr₀) (by positivity)
  have hR_lt_r₀ : R < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
  have hRB : R * B < 1 := by
    calc R * B ≤ (1 / (2 * B)) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  refine ⟨R, hR, fun v => ?_⟩
  let M : ℝ := ∑ j : Fin n, ‖v j‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hv : ∀ i, ‖v i‖ ≤ M := fun i =>
    Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ i)
  have hode := odeCoeff_norm_le hr₀ hC₀.le hB hM hrB hnC hc' hv
  let Y : Fin n → Fn := fun i w => ∑' m : ℕ, odeCoeff c v m i * (w - q₀) ^ m
  have hp : ∀ i, (∀ z ∈ Metric.ball q₀ R,
      HasDerivAt (Y i) (∑' m : ℕ, (((m + 1 : ℕ) : ℂ) * odeCoeff c v (m + 1) i) * (z - q₀) ^ m) z) ∧
      AnalyticOnNhd ℂ (Y i) (Metric.ball q₀ R) ∧ Y i q₀ = v i :=
    fun i => by simpa [Y, odeCoeff] using hasDerivAt_powerSeries q₀ hB hM hR hRB (fun m => hode m i)
  refine ⟨Y, fun i => (hp i).2.1, fun i => (hp i).2.2, fun z hz i => ?_⟩
  rw [((hp i).1 z hz).deriv]
  have hz_r₀ : z ∈ Metric.ball q₀ r₀ := Metric.ball_subset_ball hR_lt_r₀.le hz
  have hAsum : ∀ j, HasSum (fun k => c i j k * (z - q₀) ^ k) (A i j z) :=
    fun j => hsum i j z (Metric.ball_subset_ball (hr₀_le i j) hz_r₀)
  have hAnorm : ∀ j, Summable (fun k => ‖c i j k * (z - q₀) ^ k‖) := by
    intro j
    have hRr : R * r₀⁻¹ < 1 := by
      calc R * r₀⁻¹ ≤ (r₀ / 2) * r₀⁻¹ := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    refine summable_powerSeries (C := C₀) (inv_pos.mpr hr₀) hRr (fun k => ?_) hz
    simpa [div_eq_mul_inv, inv_pow] using hc' i j k
  have hYnorm : ∀ j, Summable (fun m => ‖odeCoeff c v m j * (z - q₀) ^ m‖) :=
    fun j => summable_powerSeries hB hRB (fun m => hode m j) hz
  have hprod : ∀ j, A i j z * Y j z =
      ∑' m, (∑ k ∈ Finset.range (m + 1), c i j k * odeCoeff c v (m - k) j) * (z - q₀) ^ m := by
    intro j
    rw [← (hAsum j).tsum_eq]
    dsimp only [Y]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hAnorm j) (hYnorm j)]
    congr 1; funext m
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => (c i j k * (z - q₀) ^ k) * (odeCoeff c v l j * (z - q₀) ^ l))]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (c i j k * (z - q₀) ^ k) * (odeCoeff c v (m - k) j * (z - q₀) ^ (m - k))
        = (c i j k * odeCoeff c v (m - k) j) * ((z - q₀) ^ k * (z - q₀) ^ (m - k)) := by ring
      _ = (c i j k * odeCoeff c v (m - k) j) * (z - q₀) ^ m := by
          rw [← pow_add, Nat.add_sub_cancel' hkm]
  have hsum_j : ∀ j, Summable (fun m =>
      (∑ k ∈ Finset.range (m + 1), c i j k * odeCoeff c v (m - k) j) * (z - q₀) ^ m) := by
    intro j
    apply Summable.of_norm
    refine summable_powerSeries hB hRB (C := 2 * C₀ * M) (fun m => ?_) hz
    have hgeom : ∑ k ∈ Finset.range (m + 1), (r₀ * B)⁻¹ ^ k ≤ 2 := by
      calc ∑ k ∈ Finset.range (m + 1), (r₀ * B)⁻¹ ^ k
          ≤ ∑ k ∈ Finset.range (m + 1), ((1 : ℝ) / 2) ^ k := by
            apply Finset.sum_le_sum; intro k _
            exact pow_le_pow_left₀ (by positivity) (by rw [one_div]; exact inv_anti₀ zero_lt_two hrB) k
        _ ≤ 2 := by
            rw [geom_sum_eq (by norm_num)]
            have hnonneg : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (m + 1) := by positivity
            have hrewrite : (((1 : ℝ) / 2) ^ (m + 1) - 1) / ((1 : ℝ) / 2 - 1) =
                2 * (1 - ((1 : ℝ) / 2) ^ (m + 1)) := by ring
            linarith
    calc ‖∑ k ∈ Finset.range (m + 1), c i j k * odeCoeff c v (m - k) j‖
        ≤ ∑ k ∈ Finset.range (m + 1), ‖c i j k * odeCoeff c v (m - k) j‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (m + 1), (C₀ / r₀ ^ k) * (M * B ^ (m - k)) := by
          apply Finset.sum_le_sum; intro k _
          rw [norm_mul]
          exact mul_le_mul (hc' i j k) (hode (m - k) j) (norm_nonneg _) (by positivity)
      _ = C₀ * M * B ^ m * ∑ k ∈ Finset.range (m + 1), (r₀ * B)⁻¹ ^ k := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k hk
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hpow : B ^ (m - k) = B ^ m / B ^ k := by
            rw [eq_div_iff (pow_ne_zero k hB.ne'), ← pow_add, Nat.sub_add_cancel hkm]
          rw [hpow, inv_pow, mul_pow]; field_simp
      _ ≤ C₀ * M * B ^ m * 2 := by gcongr
      _ = 2 * C₀ * M * B ^ m := by ring
  have hLHS : (fun m : ℕ => (((m + 1 : ℕ) : ℂ) * odeCoeff c v (m + 1) i) * (z - q₀) ^ m) =
      fun m => ∑ j : Fin n, (∑ k ∈ Finset.range (m + 1), c i j k * odeCoeff c v (m - k) j) * (z - q₀) ^ m := by
    funext m
    simp only [odeCoeff]
    have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [mul_inv_cancel_left₀ hne, Finset.sum_comm, Finset.sum_mul]
  rw [hLHS, Summable.tsum_finsetSum (fun j _ => hsum_j j)]
  exact Finset.sum_congr rfl fun j _ => (hprod j).symm

lemma unique_local_ode_solution {n : ℕ} (A : Fin n → Fin n → Fn) {q₀ : ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (A i j) q₀)
    {Y : Fin n → Fn} (hY : ∀ i, AnalyticAt ℂ (Y i) q₀)
    (h0 : ∀ i, Y i q₀ = 0)
    (hode : ∀ i, deriv (Y i) =ᶠ[𝓝 q₀] fun z => ∑ j : Fin n, A i j z * Y j z) :
    ∀ i, Y i =ᶠ[𝓝 q₀] 0 := by
  have hiter : ∀ m i, iteratedDeriv m (Y i) q₀ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i
      cases m with
      | zero => simpa using h0 i
      | succ m =>
        rw [iteratedDeriv_succ']
        have heq : iteratedDeriv m (deriv (Y i)) q₀ =
            iteratedDeriv m (fun z => ∑ j : Fin n, A i j z * Y j z) q₀ :=
          (hode i).iteratedDeriv_eq m
        rw [heq]
        have hsum_eq : (fun z => ∑ j : Fin n, A i j z * Y j z) =
            ∑ j : Fin n, (fun z => A i j z * Y j z) := by
          funext z; simp
        rw [hsum_eq]
        have hcd : ∀ j ∈ (Finset.univ : Finset (Fin n)),
            ContDiffAt ℂ m (fun z => A i j z * Y j z) q₀ :=
          fun j _ => ((hA i j).contDiffAt.mul (hY j).contDiffAt).of_le le_top
        rw [iteratedDeriv_sum hcd]
        apply Finset.sum_eq_zero
        intro j _
        rw [show (fun z => A i j z * Y j z) = A i j * Y j from rfl]
        rw [iteratedDeriv_mul ((hA i j).contDiffAt.of_le le_top) ((hY j).contDiffAt.of_le le_top)]
        apply Finset.sum_eq_zero
        intro k hk
        have hkm : k < m + 1 := Finset.mem_range.mp hk
        rw [ih (m - k) (by omega) j, mul_zero]
  intro i
  rcases hY i with ⟨p, r, hfp⟩
  have hev : ∀ᶠ z in 𝓝 q₀, Y i z = 0 := by
    filter_upwards [Metric.eball_mem_nhds q₀ hfp.r_pos] with z hz
    have hsub : z - q₀ ∈ Metric.eball (0 : ℂ) r := by
      simpa [Metric.mem_eball, edist_dist, dist_eq_norm] using hz
    have hs := hfp.hasSum_iteratedFDeriv hsub
    have hzero : (fun m : ℕ => ((Nat.factorial m : ℂ))⁻¹ • iteratedFDeriv ℂ m (Y i) q₀ (fun _ => z - q₀)) = 0 := by
      funext m
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hiter m i]
      simp
    rw [hzero] at hs
    have h0' := hs.unique hasSum_zero
    simpa [add_sub_cancel] using h0'
  exact hev

-- Companion matrix and good balls for eulerOp a

def companionMat {n : ℕ} (a : Fin n → Fn) (i j : Fin n) (q : ℂ) : ℂ :=
  if i.val + 1 < n then
    if j.val = i.val + 1 then q⁻¹ else 0
  else
    a j q * q⁻¹

lemma analyticOnNhd_companionMat {n : ℕ} {a : Fin n → Fn} {U : Set ℂ}
    (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U) (i j : Fin n) :
    AnalyticOnNhd ℂ (companionMat a i j) U := by
  intro q hq
  have hq0 : q ≠ 0 := fun h => h0U (h ▸ hq)
  unfold companionMat
  split_ifs
  · exact analyticAt_id.inv hq0
  · exact analyticAt_const
  · exact (ha j q hq).mul (analyticAt_id.inv hq0)

lemma exists_good_ball {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    {q₀ : ℂ} (hq₀ : q₀ ∈ U) :
    ∃ r > 0, Metric.ball q₀ r ⊆ U ∧
      (∀ y ∈ Metric.ball q₀ r, ∀ v : Fin n → ℂ, ∃ F : Fn,
        AnalyticOnNhd ℂ F (Metric.ball q₀ r) ∧
        (∀ z ∈ Metric.ball q₀ r, eulerOp a F z = 0) ∧
        (∀ i : Fin n, (euler^[i.val]) F y = v i)) ∧
      (∀ y ∈ Metric.ball q₀ r, ∀ f : Fn, AnalyticAt ℂ f y → eulerOp a f =ᶠ[𝓝 y] 0 →
        ∃ F : Fn, AnalyticOnNhd ℂ F (Metric.ball q₀ r) ∧
          (∀ z ∈ Metric.ball q₀ r, eulerOp a F z = 0) ∧
          F =ᶠ[𝓝 y] f) := by
  obtain ⟨rU, hrU_pos, hrU_sub⟩ := Metric.isOpen_iff.mp hU q₀ hq₀
  obtain ⟨R, hR_pos, hode⟩ := exists_local_ode_solution (companionMat a)
    (fun i j => analyticOnNhd_companionMat h0U ha i j q₀ hq₀)
  let R₁ := min rU R
  have hR₁_pos : 0 < R₁ := lt_min hrU_pos hR_pos
  have hR₁_U : Metric.ball q₀ R₁ ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hrU_sub
  have hR₁_R : Metric.ball q₀ R₁ ⊆ Metric.ball q₀ R := Metric.ball_subset_ball (min_le_right _ _)
  choose M hM_an hM_init hM_ode using fun k : Fin n => hode (Pi.single k 1)
  let mat : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => Matrix.of (fun i k => M k i z)
  have hmat_q₀ : mat q₀ = 1 := by
    ext i k
    simp [mat, hM_init k i, Pi.single_apply, Matrix.one_apply]
  have hmat_cont : ContinuousAt (fun z => (mat z).det) q₀ := by
    have hcont : ContinuousAt mat q₀ :=
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k =>
        (hM_an k i q₀ (Metric.mem_ball_self hR_pos)).continuousAt
    exact (Continuous.matrix_det continuous_id).continuousAt.comp hcont
  have hdet_q₀ : (mat q₀).det ≠ 0 := by rw [hmat_q₀, Matrix.det_one]; exact one_ne_zero
  have hdet_ev : ∀ᶠ z in 𝓝 q₀, (mat z).det ≠ 0 :=
    hmat_cont.eventually (isOpen_ne.mem_nhds hdet_q₀)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff_ball.mp hdet_ev
  let r := min R₁ r₂
  have hr_pos : 0 < r := lt_min hR₁_pos hr₂_pos
  have hr_U : Metric.ball q₀ r ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hR₁_U
  have hr_R : Metric.ball q₀ r ⊆ Metric.ball q₀ R := (Metric.ball_subset_ball (min_le_left _ _)).trans hR₁_R
  have hr_det : ∀ z ∈ Metric.ball q₀ r, (mat z).det ≠ 0 :=
    fun z hz => hr₂ z (Metric.ball_subset_ball (min_le_right _ _) hz)
  have hsys_ex : ∀ y ∈ Metric.ball q₀ r, ∀ v : Fin n → ℂ, ∃ Y : Fin n → Fn,
      (∀ i, AnalyticOnNhd ℂ (Y i) (Metric.ball q₀ r)) ∧
      (∀ i, Y i y = v i) ∧
      (∀ z ∈ Metric.ball q₀ r, ∀ i, deriv (Y i) z = ∑ j : Fin n, companionMat a i j z * Y j z) := by
    intro y hy v
    have hunit : IsUnit (mat y).det := isUnit_iff_ne_zero.mpr (hr_det y hy)
    let w : Fin n → ℂ := (mat y)⁻¹.mulVec v
    let Y : Fin n → Fn := fun i z => ∑ k : Fin n, M k i z * w k
    refine ⟨Y, ?_, ?_, ?_⟩
    · intro i z hz
      exact analyticAt_finset_sum Finset.univ fun k _ => (hM_an k i z (hr_R hz)).mul analyticAt_const
    · intro i
      have hmul : (mat y).mulVec w = v := by
        simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
      simpa [Y, mat, Matrix.mulVec, dotProduct] using congrFun hmul i
    · intro z hz i
      have hdiff : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          DifferentiableAt ℂ (fun x => M k i x * w k) z :=
        fun k _ => (hM_an k i z (hr_R hz)).differentiableAt.mul_const _
      have hderiv : deriv (Y i) z = ∑ k : Fin n, deriv (M k i) z * w k := by
        change deriv (fun x => ∑ k : Fin n, M k i x * w k) z = _
        rw [deriv_fun_sum hdiff]
        apply Finset.sum_congr rfl
        intro k _
        exact deriv_mul_const (hM_an k i z (hr_R hz)).differentiableAt (w k)
      rw [hderiv]
      calc ∑ k : Fin n, deriv (M k i) z * w k
          = ∑ k : Fin n, (∑ j : Fin n, companionMat a i j z * M k j z) * w k := by
            apply Finset.sum_congr rfl; intro k _; rw [hM_ode k z (hr_R hz) i]
        _ = ∑ j : Fin n, companionMat a i j z * (∑ k : Fin n, M k j z * w k) := by
            simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]
            rw [Finset.sum_comm]
  have hscalar_ex : ∀ y ∈ Metric.ball q₀ r, ∀ v : Fin n → ℂ, ∃ F : Fn,
      AnalyticOnNhd ℂ F (Metric.ball q₀ r) ∧
      (∀ z ∈ Metric.ball q₀ r, eulerOp a F z = 0) ∧
      (∀ i : Fin n, (euler^[i.val]) F y = v i) := by
    intro y hy v
    cases n with
    | zero =>
      exact ⟨fun _ => 0, fun _ _ => analyticAt_const, fun z _ => by simp [eulerOp], fun i => i.elim0⟩
    | succ m =>
      obtain ⟨Y, hY_an, hY_init, hY_ode⟩ := hsys_ex y hy v
      let F : Fn := Y ⟨0, Nat.succ_pos m⟩
      have hiter : ∀ k (hk : k < m + 1), ∀ z ∈ Metric.ball q₀ r, (euler^[k]) F z = Y ⟨k, hk⟩ z := by
        intro k
        induction k with
        | zero => intro hk z _; rfl
        | succ k ih =>
          intro hk z hz
          have hk' : k < m + 1 := Nat.lt_of_succ_lt hk
          have heq : (euler^[k]) F =ᶠ[𝓝 z] Y ⟨k, hk'⟩ := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
            exact ih hk' w hw
          rw [Function.iterate_succ_apply', euler, heq.deriv_eq, hY_ode z hz ⟨k, hk'⟩]
          have hz0 : z ≠ 0 := fun h => h0U (h ▸ hr_U hz)
          have hsum : ∑ j : Fin (m + 1), companionMat a ⟨k, hk'⟩ j z * Y j z =
              z⁻¹ * Y ⟨k + 1, hk⟩ z := by
            rw [Finset.sum_eq_single ⟨k + 1, hk⟩]
            · simp [companionMat, hk]
            · intro j _ hj
              have hjne : j.val ≠ k + 1 := fun h => hj (Fin.ext h)
              simp [companionMat, hk, hjne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsum, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
      refine ⟨F, hY_an ⟨0, Nat.succ_pos m⟩, ?_, fun i => by rw [hiter i.val i.isLt y hy, hY_init i]⟩
      intro z hz
      have hlast : (euler^[m]) F =ᶠ[𝓝 z] Y ⟨m, Nat.lt_succ_self m⟩ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        exact hiter m (Nat.lt_succ_self m) w hw
      have hz0 : z ≠ 0 := fun h => h0U (h ▸ hr_U hz)
      have hn_eq : (euler^[m + 1]) F z = ∑ j : Fin (m + 1), a j z * (euler^[j.val]) F z := by
        rw [Function.iterate_succ_apply', euler, hlast.deriv_eq, hY_ode z hz ⟨m, Nat.lt_succ_self m⟩]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [companionMat, lt_irrefl, ↓reduceIte]
        rw [hiter j.val j.isLt z hz]
        field_simp [hz0]
      simp only [eulerOp, hn_eq, sub_self]
  refine ⟨r, hr_pos, hr_U, hscalar_ex, ?_⟩
  intro y hy f hf hDf
  obtain ⟨F, hF_an, hF_sol, hF_init⟩ := hscalar_ex y hy (fun i => (euler^[i.val]) f y)
  refine ⟨F, hF_an, hF_sol, ?_⟩
  cases n with
  | zero =>
    have hF0 : F =ᶠ[𝓝 y] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      simpa [eulerOp] using hF_sol z hz
    have hf0 : f =ᶠ[𝓝 y] 0 := by
      filter_upwards [hDf] with z hz
      simpa [eulerOp] using hz
    exact hF0.trans hf0.symm
  | succ m =>
    let Z : Fin (m + 1) → Fn := fun i => (euler^[i.val]) F - (euler^[i.val]) f
    have hZ_an : ∀ i, AnalyticAt ℂ (Z i) y :=
      fun i => (analyticAt_eulerIter i.val (hF_an y hy)).sub (analyticAt_eulerIter i.val hf)
    have hZ_0 : ∀ i, Z i y = 0 := fun i => by simp [Z, hF_init i]
    have hF_ev : eulerOp a F =ᶠ[𝓝 y] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz using hF_sol z hz
    have hZ_ode : ∀ i, deriv (Z i) =ᶠ[𝓝 y] fun z => ∑ j, companionMat a i j z * Z j z := by
      intro i
      have h1 : ∀ᶠ z in 𝓝 y, z ∈ Metric.ball q₀ r := Metric.isOpen_ball.mem_nhds hy
      have h2 := (analyticAt_eulerIter i.val (hF_an y hy)).eventually_analyticAt
      have h3 := (analyticAt_eulerIter i.val hf).eventually_analyticAt
      filter_upwards [h1, h2, h3, hF_ev, hDf] with z hz hFz hfz hFzD hfzD
      have hz0 : z ≠ 0 := fun h => h0U (h ▸ hr_U hz)
      have hderiv_sub : deriv (Z i) z = deriv ((euler^[i.val]) F) z - deriv ((euler^[i.val]) f) z :=
        deriv_sub hFz.differentiableAt hfz.differentiableAt
      rw [hderiv_sub]
      by_cases hi : i.val + 1 < m + 1
      · have hsum : ∑ j : Fin (m + 1), companionMat a i j z * Z j z =
            z⁻¹ * Z ⟨i.val + 1, hi⟩ z := by
          rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
          · simp [companionMat, hi]
          · intro j _ hj
            have hjne : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
            simp [companionMat, hi, hjne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum]
        have hF_next : (euler^[i.val + 1]) F z = z * deriv ((euler^[i.val]) F) z := by
          rw [Function.iterate_succ_apply']; rfl
        have hf_next : (euler^[i.val + 1]) f z = z * deriv ((euler^[i.val]) f) z := by
          rw [Function.iterate_succ_apply']; rfl
        simp only [Z, Pi.sub_apply, hF_next, hf_next]
        field_simp [hz0]
      · have hival : i.val = m := by omega
        have hF_top : z * deriv ((euler^[i.val]) F) z = ∑ j : Fin (m + 1), a j z * (euler^[j.val]) F z := by
          have : (euler^[m + 1]) F z = z * deriv ((euler^[i.val]) F) z := by
            rw [hival, Function.iterate_succ_apply']; rfl
          rw [← this]
          exact sub_eq_zero.mp hFzD
        have hf_top : z * deriv ((euler^[i.val]) f) z = ∑ j : Fin (m + 1), a j z * (euler^[j.val]) f z := by
          have : (euler^[m + 1]) f z = z * deriv ((euler^[i.val]) f) z := by
            rw [hival, Function.iterate_succ_apply']; rfl
          rw [← this]
          exact sub_eq_zero.mp hfzD
        have hsum : ∑ j : Fin (m + 1), companionMat a i j z * Z j z =
            z⁻¹ * (∑ j : Fin (m + 1), a j z * (euler^[j.val]) F z -
                   ∑ j : Fin (m + 1), a j z * (euler^[j.val]) f z) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          simp only [companionMat, hi, ↓reduceIte, Z, Pi.sub_apply]
          ring
        rw [hsum, ← hF_top, ← hf_top]
        field_simp [hz0]
    have hZ_zero := unique_local_ode_solution (companionMat a)
      (fun i j => analyticOnNhd_companionMat h0U ha i j y (hr_U hy)) hZ_an hZ_0 hZ_ode ⟨0, Nat.succ_pos m⟩
    filter_upwards [hZ_zero] with z hz
    exact sub_eq_zero.mp hz

lemma finrank_solSubmodule {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    {q₀ : ℂ} (hq₀ : q₀ ∈ U) :
    Module.finrank ℂ (solSubmodule a q₀) = n := by
  obtain ⟨r, hr_pos, hr_U, hscalar_ex, _⟩ := exists_good_ball a hU h0U ha hq₀
  let jet : solSubmodule a q₀ →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun v i =>
        let f := Classical.choose v.2
        (euler^[i.val]) f q₀
      map_add' := by
        intro v w
        funext i
        let fv := Classical.choose v.2
        have hfv := Classical.choose_spec v.2
        let fw := Classical.choose w.2
        have hfw := Classical.choose_spec w.2
        let fvw := Classical.choose (v + w).2
        have hfvw := Classical.choose_spec (v + w).2
        have heq : fvw =ᶠ[𝓝 q₀] fv + fw := by
          apply Germ.coe_eq.mp
          rw [hfvw.1]
          exact congrArg₂ (· + ·) hfv.1.symm hfw.1.symm
        have h1 := (eulerIter_eventuallyEq i.val heq).trans
          (eulerIter_add_eventuallyEq i.val hfv.2.1 hfw.2.1)
        exact h1.eq_of_nhds
      map_smul' := by
        intro c v
        funext i
        let fv := Classical.choose v.2
        have hfv := Classical.choose_spec v.2
        let fcv := Classical.choose (c • v).2
        have hfcv := Classical.choose_spec (c • v).2
        have heq : fcv =ᶠ[𝓝 q₀] c • fv := by
          apply Germ.coe_eq.mp
          rw [hfcv.1]
          exact congrArg (c • ·) hfv.1.symm
        have h1 := (eulerIter_eventuallyEq i.val heq).trans
          (eulerIter_smul_eventuallyEq i.val c hfv.2.1)
        simpa using h1.eq_of_nhds }
  have hbij : Function.Bijective jet := by
    constructor
    · intro v w hvw
      have hsub : jet (v - w) = 0 := by rw [map_sub, hvw, sub_self]
      have hv_w : v - w = 0 := by
        let f := Classical.choose (v - w).2
        have hf := Classical.choose_spec (v - w).2
        have h0 : ∀ i : Fin n, (euler^[i.val]) f q₀ = 0 := fun i => congrFun hsub i
        apply Subtype.ext
        rw [← hf.1]
        change (f : Germ (𝓝 q₀) ℂ) = ((fun _ => 0 : Fn) : Germ (𝓝 q₀) ℂ)
        rw [Germ.coe_eq]
        cases n with
        | zero =>
          filter_upwards [hf.2.2] with z hz
          simpa [eulerOp] using hz
        | succ m =>
          let Z : Fin (m + 1) → Fn := fun i => (euler^[i.val]) f
          have hZ_an : ∀ i, AnalyticAt ℂ (Z i) q₀ := fun i => analyticAt_eulerIter i.val hf.2.1
          have hZ_ode : ∀ i, deriv (Z i) =ᶠ[𝓝 q₀] fun z => ∑ j, companionMat a i j z * Z j z := by
            intro i
            filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos),
              hf.2.2] with z hz hzD
            have hz0 : z ≠ 0 := fun h => h0U (h ▸ hr_U hz)
            by_cases hi : i.val + 1 < m + 1
            · have hsum : ∑ j : Fin (m + 1), companionMat a i j z * Z j z =
                  z⁻¹ * Z ⟨i.val + 1, hi⟩ z := by
                rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
                · simp [companionMat, hi]
                · intro j _ hj
                  have hjne : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
                  simp [companionMat, hi, hjne]
                · intro h; exact (h (Finset.mem_univ _)).elim
              rw [hsum]
              have hnext : (euler^[i.val + 1]) f z = z * deriv ((euler^[i.val]) f) z := by
                rw [Function.iterate_succ_apply']; rfl
              simp only [Z, hnext]
              field_simp [hz0]
            · have hival : i.val = m := by omega
              have htop : z * deriv ((euler^[i.val]) f) z = ∑ j : Fin (m + 1), a j z * (euler^[j.val]) f z := by
                have : (euler^[m + 1]) f z = z * deriv ((euler^[i.val]) f) z := by
                  rw [hival, Function.iterate_succ_apply']; rfl
                rw [← this]
                exact sub_eq_zero.mp hzD
              have hsum : ∑ j : Fin (m + 1), companionMat a i j z * Z j z =
                  z⁻¹ * ∑ j : Fin (m + 1), a j z * (euler^[j.val]) f z := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro j _
                simp only [companionMat, hi, ↓reduceIte, Z]
                ring
              rw [hsum, ← htop]
              dsimp only [Z]
              field_simp [hz0]
          exact unique_local_ode_solution (companionMat a)
            (fun i j => analyticOnNhd_companionMat h0U ha i j q₀ hq₀)
            hZ_an h0 hZ_ode ⟨0, Nat.succ_pos m⟩
      exact sub_eq_zero.mp hv_w
    · intro v
      obtain ⟨F, hF_an, hF_sol, hF_init⟩ := hscalar_ex q₀ (Metric.mem_ball_self hr_pos) v
      have hF_mem : (F : Germ (𝓝 q₀) ℂ) ∈ solSubmodule a q₀ := by
        refine ⟨F, rfl, hF_an q₀ (Metric.mem_ball_self hr_pos), ?_⟩
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with z hz
        exact hF_sol z hz
      refine ⟨⟨(F : Germ (𝓝 q₀) ℂ), hF_mem⟩, ?_⟩
      funext i
      let g := Classical.choose hF_mem
      have hg := Classical.choose_spec hF_mem
      have heq : g =ᶠ[𝓝 q₀] F := Germ.coe_eq.mp hg.1
      change (euler^[i.val]) g q₀ = v i
      rw [(eulerIter_eventuallyEq i.val heq).eq_of_nhds, hF_init i]
  rw [(LinearEquiv.ofBijective jet hbij).finrank_eq, Module.finrank_fin_fun]

-- Section 3: Analytic continuation and monodromy representation

lemma analyticContinuation_unique {U : Set ℂ} {x y : U} {γ : Path x y} {D : Fn → Fn}
    {f : Germ (𝓝 (x : ℂ)) ℂ} {h₁ h₂ : Germ (𝓝 (y : ℂ)) ℂ}
    (h1 : AnalyticContinuation γ D f h₁) (h2 : AnalyticContinuation γ D f h₂) :
    h₁ = h₂ := by
  rcases h1 with ⟨F₁, hF₁0, hF₁1, hF₁a, hF₁c⟩
  rcases h2 with ⟨F₂, hF₂0, hF₂1, hF₂a, hF₂c⟩
  let S : Set unitInterval := { t | F₁ t =ᶠ[𝓝 (γ t : ℂ)] F₂ t }
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨r₁, hr₁, hB₁⟩ := Metric.eventually_nhds_iff_ball.mp (hF₁a t).1.eventually_analyticAt
    obtain ⟨r₂, hr₂, hB₂⟩ := Metric.eventually_nhds_iff_ball.mp (hF₂a t).1.eventually_analyticAt
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hEqOn : Set.EqOn (F₁ t) (F₂ t) (Metric.ball (γ t : ℂ) r) :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun z hz => hB₁ z (Metric.ball_subset_ball (min_le_left _ _) hz))
        (fun z hz => hB₂ z (Metric.ball_subset_ball (min_le_right _ _) hz))
        (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr) ht
    have hcont : ContinuousAt (fun s : unitInterval => (γ s : ℂ)) t :=
      continuous_subtype_val.continuousAt.comp γ.continuous.continuousAt
    have hball : ∀ᶠ s in 𝓝 t, (γ s : ℂ) ∈ Metric.ball (γ t : ℂ) r :=
      hcont.eventually (Metric.ball_mem_nhds _ hr)
    filter_upwards [hball, hF₁c t, hF₂c t] with s hs h1s h2s
    have h12 : F₁ t =ᶠ[𝓝 (γ s : ℂ)] F₂ t := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hs] with z hz using hEqOn hz
    exact h1s.trans (h12.trans h2s.symm)
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨r₁, hr₁, hB₁⟩ := Metric.eventually_nhds_iff_ball.mp (hF₁a t).1.eventually_analyticAt
    obtain ⟨r₂, hr₂, hB₂⟩ := Metric.eventually_nhds_iff_ball.mp (hF₂a t).1.eventually_analyticAt
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hcont : ContinuousAt (fun s : unitInterval => (γ s : ℂ)) t :=
      continuous_subtype_val.continuousAt.comp γ.continuous.continuousAt
    have hball : ∀ᶠ s in 𝓝 t, (γ s : ℂ) ∈ Metric.ball (γ t : ℂ) r :=
      hcont.eventually (Metric.ball_mem_nhds _ hr)
    filter_upwards [hball, hF₁c t, hF₂c t] with s hs h1s h2s hsin
    have h12s : F₁ t =ᶠ[𝓝 (γ s : ℂ)] F₂ t := h1s.symm.trans (hsin.trans h2s)
    have hEqOn : Set.EqOn (F₁ t) (F₂ t) (Metric.ball (γ t : ℂ) r) :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun z hz => hB₁ z (Metric.ball_subset_ball (min_le_left _ _) hz))
        (fun z hz => hB₂ z (Metric.ball_subset_ball (min_le_right _ _) hz))
        (convex_ball _ _).isPreconnected hs h12s
    have h12t : F₁ t =ᶠ[𝓝 (γ t : ℂ)] F₂ t := by
      filter_upwards [Metric.ball_mem_nhds _ hr] with z hz using hEqOn hz
    exact ht h12t
  have h0 : (0 : unitInterval) ∈ S := by
    change F₁ 0 =ᶠ[𝓝 (γ 0 : ℂ)] F₂ 0
    rw [γ.source]
    exact Germ.coe_eq.mp (hF₁0.trans hF₂0.symm)
  have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have hS_univ : S = Set.univ := hclopen.eq_univ ⟨0, h0⟩
  have h1S : (1 : unitInterval) ∈ S := hS_univ ▸ Set.mem_univ _
  rw [← hF₁1, ← hF₂1, Germ.coe_eq]
  simpa [S, γ.target] using h1S

lemma analyticContinuation_refl {U : Set ℂ} {x : U} {D : Fn → Fn}
    {f : Germ (𝓝 (x : ℂ)) ℂ} (hf : f ∈ SolGermSet D (x : ℂ)) :
    AnalyticContinuation (Path.refl x) D f f := by
  rcases hf with ⟨F, rfl, hFa, hFD⟩
  exact ⟨fun _ => F, rfl, rfl, fun _ => ⟨hFa, hFD⟩, fun _ => Eventually.of_forall fun _ => .rfl⟩

lemma analyticContinuation_reparam {U : Set ℂ} {x y : U} {γ p : Path x y} {D : Fn → Fn}
    {f : Germ (𝓝 (x : ℂ)) ℂ} {g : Germ (𝓝 (y : ℂ)) ℂ}
    (reparam : ContinuousMap unitInterval unitInterval) (h0 : reparam 0 = 0) (h1 : reparam 1 = 1)
    (hp : ∀ t, p t = γ (reparam t))
    (h : AnalyticContinuation γ D f g) :
    AnalyticContinuation p D f g := by
  rcases h with ⟨F, hF0, hF1, hFa, hFc⟩
  refine ⟨fun t => F (reparam t), by dsimp only; rw [h0]; exact hF0, by dsimp only; rw [h1]; exact hF1,
    fun t => by rw [hp t]; exact hFa (reparam t), ?_⟩
  intro t
  have hcont := reparam.continuous.continuousAt (x := t)
  filter_upwards [hcont.eventually (hFc (reparam t))] with s hs
  simpa [hp s] using hs

lemma analyticContinuation_trans {U : Set ℂ} {x y z : U} {γ₁ : Path x y} {γ₂ : Path y z}
    {D : Fn → Fn} {f : Germ (𝓝 (x : ℂ)) ℂ} {g : Germ (𝓝 (y : ℂ)) ℂ} {h : Germ (𝓝 (z : ℂ)) ℂ}
    (h1 : AnalyticContinuation γ₁ D f g) (h2 : AnalyticContinuation γ₂ D g h) :
    AnalyticContinuation (γ₁.trans γ₂) D f h := by
  rcases h1 with ⟨F₁, hF₁0, hF₁1, hF₁a, hF₁c⟩
  rcases h2 with ⟨F₂, hF₂0, hF₂1, hF₂a, hF₂c⟩
  let φ₁ : unitInterval → unitInterval := fun t => ⟨min (2 * (t : ℝ)) 1,
    le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩
  let φ₂ : unitInterval → unitInterval := fun t => ⟨max (2 * (t : ℝ) - 1) 0,
    le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩
  have hφ₁_cont : Continuous φ₁ := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).min continuous_const) _
  have hφ₂_cont : Continuous φ₂ := Continuous.subtype_mk
    (((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const) _
  let F : unitInterval → Fn := fun t => if (t : ℝ) ≤ 1 / 2 then F₁ (φ₁ t) else F₂ (φ₂ t)
  have hγ_le : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → (γ₁.trans γ₂) t = γ₁ (φ₁ t) := by
    intro t ht
    simp only [Path.trans_apply, ht]
    congr 1; apply Subtype.ext; simp [φ₁, min_eq_left (by linarith : 2 * (t : ℝ) ≤ 1)]
  have hγ_gt : ∀ t : unitInterval, ¬ (t : ℝ) ≤ 1 / 2 → (γ₁.trans γ₂) t = γ₂ (φ₂ t) := by
    intro t ht
    simp only [Path.trans_apply, ht]
    congr 1; apply Subtype.ext; simp [φ₂, max_eq_left (by linarith : 0 ≤ 2 * (t : ℝ) - 1)]
  have hmid : F₁ 1 =ᶠ[𝓝 (y : ℂ)] F₂ 0 := Germ.coe_eq.mp (hF₁1.trans hF₂0.symm)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · have hφ10 : φ₁ 0 = 0 := by apply Subtype.ext; simp [φ₁]
    have hle0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [F, hle0, ↓reduceIte, hφ10]
    exact hF₁0
  · have hφ21 : φ₂ 1 = 1 := by apply Subtype.ext; simp [φ₂]; norm_num
    have hnot1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [F, hnot1, ↓reduceIte, hφ21]
    exact hF₂1
  · intro t
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [F, ht, ↓reduceIte, hγ_le t ht]
      exact hF₁a (φ₁ t)
    · simp only [F, ht, ↓reduceIte, hγ_gt t ht]
      exact hF₂a (φ₂ t)
  · intro t
    rcases lt_trichotomy (t : ℝ) (1 / 2) with hlt | heq | hgt
    · have hev_lt : ∀ᶠ s : unitInterval in 𝓝 t, (s : ℝ) < 1 / 2 :=
        continuous_subtype_val.continuousAt.eventually (Iio_mem_nhds hlt)
      have hev_c := hφ₁_cont.continuousAt.eventually (hF₁c (φ₁ t))
      filter_upwards [hev_lt, hev_c] with s hs hcs
      have hst : (t : ℝ) ≤ 1 / 2 := hlt.le
      have hss : (s : ℝ) ≤ 1 / 2 := hs.le
      simp only [F, hst, hss, ↓reduceIte, hγ_le s hss]
      exact hcs
    · have hφ₁t : φ₁ t = 1 := by apply Subtype.ext; simp [φ₁, heq]
      have hφ₂t : φ₂ t = 0 := by apply Subtype.ext; simp [φ₂, heq]
      have hFt : F t = F₁ 1 := by simp only [F, heq.le, ↓reduceIte, hφ₁t]
      have hF₁a1 : AnalyticAt ℂ (F₁ 1) (y : ℂ) := by simpa [γ₁.target] using (hF₁a 1).1
      have hF₂a0 : AnalyticAt ℂ (F₂ 0) (y : ℂ) := by simpa [γ₂.source] using (hF₂a 0).1
      obtain ⟨r₁, hr₁, hB₁⟩ := Metric.eventually_nhds_iff_ball.mp hF₁a1.eventually_analyticAt
      obtain ⟨r₂, hr₂, hB₂⟩ := Metric.eventually_nhds_iff_ball.mp hF₂a0.eventually_analyticAt
      let r := min r₁ r₂
      have hr : 0 < r := lt_min hr₁ hr₂
      have hEqOn : Set.EqOn (F₁ 1) (F₂ 0) (Metric.ball (y : ℂ) r) :=
        AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
          (fun z hz => hB₁ z (Metric.ball_subset_ball (min_le_left _ _) hz))
          (fun z hz => hB₂ z (Metric.ball_subset_ball (min_le_right _ _) hz))
          (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr) hmid
      have hγt : ((γ₁.trans γ₂) t : ℂ) = (y : ℂ) := by
        rw [hγ_le t heq.le, hφ₁t, γ₁.target]
      have hcont : ContinuousAt (fun s : unitInterval => ((γ₁.trans γ₂) s : ℂ)) t :=
        continuous_subtype_val.continuousAt.comp (γ₁.trans γ₂).continuous.continuousAt
      have hball : ∀ᶠ s in 𝓝 t, ((γ₁.trans γ₂) s : ℂ) ∈ Metric.ball (y : ℂ) r := by
        rw [← hγt]; exact hcont.eventually (Metric.ball_mem_nhds _ hr)
      have hc1 : ∀ᶠ s in 𝓝 t, F₁ (φ₁ s) =ᶠ[𝓝 (γ₁ (φ₁ s) : ℂ)] F₁ 1 := by
        rw [← hφ₁t]; exact hφ₁_cont.continuousAt.eventually (hF₁c (φ₁ t))
      have hc2 : ∀ᶠ s in 𝓝 t, F₂ (φ₂ s) =ᶠ[𝓝 (γ₂ (φ₂ s) : ℂ)] F₂ 0 := by
        rw [← hφ₂t]; exact hφ₂_cont.continuousAt.eventually (hF₂c (φ₂ t))
      filter_upwards [hball, hc1, hc2] with s hs h1s h2s
      rw [hFt]
      by_cases hss : (s : ℝ) ≤ 1 / 2
      · simp only [F, hss, ↓reduceIte, hγ_le s hss]
        exact h1s
      · simp only [F, hss, ↓reduceIte, hγ_gt s hss]
        have hEqs : F₂ 0 =ᶠ[𝓝 (γ₂ (φ₂ s) : ℂ)] F₁ 1 := by
          have hs' : (γ₂ (φ₂ s) : ℂ) ∈ Metric.ball (y : ℂ) r := by simpa [hγ_gt s hss] using hs
          filter_upwards [Metric.isOpen_ball.mem_nhds hs'] with z hz using (hEqOn hz).symm
        exact h2s.trans hEqs
    · have hev_gt : ∀ᶠ s : unitInterval in 𝓝 t, ¬ (s : ℝ) ≤ 1 / 2 :=
        continuous_subtype_val.continuousAt.eventually (by
          filter_upwards [Ioi_mem_nhds hgt] with x hx
          have hx' : (1 : ℝ) / 2 < x := hx
          exact not_le.mpr hx')
      have hev_c := hφ₂_cont.continuousAt.eventually (hF₂c (φ₂ t))
      filter_upwards [hev_gt, hev_c] with s hs hcs
      have hst : ¬ (t : ℝ) ≤ 1 / 2 := by linarith
      simp only [F, hst, hs, ↓reduceIte, hγ_gt s hs]
      exact hcs

-- Sub-paths on unitInterval
def affineI (a b t : unitInterval) : unitInterval :=
  ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), by
    have ha0 : (0 : ℝ) ≤ a := a.2.1; have ha1 : (a : ℝ) ≤ 1 := a.2.2
    have hb0 : (0 : ℝ) ≤ b := b.2.1; have hb1 : (b : ℝ) ≤ 1 := b.2.2
    have ht0 : (0 : ℝ) ≤ t := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
    constructor <;> nlinarith⟩

lemma continuous_affineI (a b : unitInterval) : Continuous (affineI a b) :=
  Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)) _

def subPath {U : Set ℂ} {x y : U} (γ : Path x y) (a b : unitInterval) : Path (γ a) (γ b) where
  toFun t := γ (affineI a b t)
  continuous_toFun := γ.continuous.comp (continuous_affineI a b)
  source' := by congr 1; apply Subtype.ext; simp [affineI]
  target' := by congr 1; apply Subtype.ext; simp [affineI]

def subPath0 {U : Set ℂ} {x y : U} (γ : Path x y) (b : unitInterval) : Path x (γ b) where
  toFun t := γ (affineI 0 b t)
  continuous_toFun := γ.continuous.comp (continuous_affineI 0 b)
  source' := by
    have : affineI 0 b 0 = 0 := by apply Subtype.ext; simp [affineI]
    rw [this, γ.source]
  target' := by congr 1; apply Subtype.ext; simp [affineI]

lemma analyticContinuation_subPath0_trans {U : Set ℂ} {x y : U} (γ : Path x y)
    {D : Fn → Fn} {b c : unitInterval} (hbc : b ≤ c)
    {f : Germ (𝓝 (x : ℂ)) ℂ} {g : Germ (𝓝 (γ b : ℂ)) ℂ} {h : Germ (𝓝 (γ c : ℂ)) ℂ}
    (h1 : AnalyticContinuation (subPath0 γ b) D f g)
    (h2 : AnalyticContinuation (subPath γ b c) D g h) :
    AnalyticContinuation (subPath0 γ c) D f h := by
  by_cases hb0 : (b : ℝ) = 0
  · have hEq : b = 0 := Subtype.ext hb0
    subst hEq
    rcases h1 with ⟨F₁, hF₁0, hF₁1, hF₁a, hF₁c⟩
    rcases h2 with ⟨F₂, hF₂0, hF₂1, hF₂a, hF₂c⟩
    have hconst : ∀ t, (subPath0 γ 0) t = x := fun t => by
      have h0 : affineI 0 0 t = 0 := by apply Subtype.ext; simp [affineI]
      change γ (affineI 0 0 t) = x
      rw [h0, γ.source]
    have hF10_a : AnalyticAt ℂ (F₁ 0) (x : ℂ) ∧ D (F₁ 0) =ᶠ[𝓝 (x : ℂ)] 0 := by
      have := hF₁a 0; rwa [hconst 0] at this
    have htriv : AnalyticContinuation (subPath0 γ 0) D f (F₁ 0 : Germ (𝓝 (γ 0 : ℂ)) ℂ) :=
      ⟨fun _ => F₁ 0, hF₁0, rfl, fun t => by rw [hconst t]; exact hF10_a,
        fun _ => Eventually.of_forall fun _ => .rfl⟩
    have huniq := analyticContinuation_unique htriv ⟨F₁, hF₁0, hF₁1, hF₁a, hF₁c⟩
    have hF20_f : (F₂ 0 : Germ (𝓝 (x : ℂ)) ℂ) = f := by
      rw [← hF₁0, Germ.coe_eq]
      have h12 : F₁ 0 =ᶠ[𝓝 (γ 0 : ℂ)] F₂ 0 := Germ.coe_eq.mp (huniq.trans hF₂0.symm)
      rw [γ.source] at h12
      exact h12.symm
    exact ⟨F₂, hF20_f, hF₂1, fun t => hF₂a t, fun t => hF₂c t⟩
  · by_cases hcb : (c : ℝ) = (b : ℝ)
    · have hEq : b = c := Subtype.ext hcb.symm
      subst hEq
      have hgh : g = h := by
        have hrefl : subPath γ b b = Path.refl (γ b) := by
          ext t; congr 1; apply Subtype.ext; simp [subPath, affineI]; ring
        rw [hrefl] at h2
        rcases h2 with ⟨F, hF0, hF1, hFa, hFc⟩
        have hsol : g ∈ SolGermSet D (γ b : ℂ) := by
          rw [← hF0]; exact ⟨F 0, rfl, hFa 0⟩
        exact analyticContinuation_unique (analyticContinuation_refl hsol)
          ⟨F, hF0, hF1, hFa, hFc⟩
      exact hgh ▸ h1
    · have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_le_of_ne b.2.1 (Ne.symm hb0)
      have hbc' : (b : ℝ) < (c : ℝ) := lt_of_le_of_ne hbc (Ne.symm hcb)
      have hc_pos : (0 : ℝ) < (c : ℝ) := lt_trans hb_pos hbc'
      let m : ℝ := (b : ℝ) / (c : ℝ)
      have hm0 : 0 < m := div_pos hb_pos hc_pos
      have hm1 : m < 1 := (div_lt_one hc_pos).mpr hbc'
      let ψFun : ℝ → ℝ := fun t =>
        if t ≤ m then t / (2 * m) else 1 / 2 + (t - m) / (2 * (1 - m))
      have hψ_cont : Continuous ψFun := by
        refine Continuous.if_le (continuous_id.div_const _)
          (continuous_const.add ((continuous_id.sub continuous_const).div_const _))
          continuous_id continuous_const ?_
        intro t ht; subst ht; field_simp [hm0.ne']; ring
      have hψ_mem : ∀ t : unitInterval, ψFun (t : ℝ) ∈ unitInterval := by
        intro t
        dsimp only [ψFun]
        split_ifs with htm
        · constructor
          · exact div_nonneg t.2.1 (by linarith)
          · have : (t : ℝ) / (2 * m) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
            linarith
        · constructor
          · have : 0 ≤ ((t : ℝ) - m) / (2 * (1 - m)) := div_nonneg (by linarith) (by linarith)
            linarith
          · have : ((t : ℝ) - m) / (2 * (1 - m)) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith [t.2.2]
            linarith
      let ψ : ContinuousMap unitInterval unitInterval :=
        ⟨fun t => ⟨ψFun (t : ℝ), hψ_mem t⟩,
          Continuous.subtype_mk (hψ_cont.comp continuous_subtype_val) hψ_mem⟩
      have hψ0 : ψ 0 = 0 := by apply Subtype.ext; simp [ψ, ψFun, hm0.le]
      have hψ1 : ψ 1 = 1 := by
        apply Subtype.ext
        have hnot : ¬ ((1 : ℝ) ≤ m) := by linarith
        simp only [ψ, ContinuousMap.coe_mk, Set.Icc.coe_one, ψFun, hnot, ↓reduceIte]
        field_simp [sub_ne_zero.mpr hm1.ne']
        ring
      have htrans := analyticContinuation_trans h1 h2
      refine analyticContinuation_reparam ψ hψ0 hψ1 ?_ htrans
      intro t
      by_cases htm : (t : ℝ) ≤ m
      · have hle : (ψ t : ℝ) ≤ 1 / 2 := by
          simp only [ψ, ContinuousMap.coe_mk, ψFun, htm, ↓reduceIte]
          rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
        simp only [Path.trans_apply, hle, subPath0, Path.coe_mk_mk]
        congr 1; apply Subtype.ext
        simp only [affineI, ψ, ContinuousMap.coe_mk, ψFun, htm, ↓reduceIte, Set.Icc.coe_zero]
        dsimp only [m]
        field_simp [hc_pos.ne', hb_pos.ne']
        ring
      · have hgt : ¬ (ψ t : ℝ) ≤ 1 / 2 := by
          simp only [ψ, ContinuousMap.coe_mk, ψFun, htm, ↓reduceIte]
          have : 0 < ((t : ℝ) - m) / (2 * (1 - m)) := div_pos (by linarith) (by linarith)
          linarith
        simp only [Path.trans_apply, hgt, subPath0, subPath, Path.coe_mk_mk]
        congr 1; apply Subtype.ext
        simp only [affineI, ψ, ContinuousMap.coe_mk, ψFun, htm, ↓reduceIte, Set.Icc.coe_zero]
        dsimp only [m]
        have hsub : 1 - (b : ℝ) / (c : ℝ) ≠ 0 := sub_ne_zero.mpr hm1.ne'
        field_simp [hc_pos.ne', hsub]
        ring

lemma analyticContinuation_of_in_good_ball {n : ℕ} {a : Fin n → Fn} {U : Set ℂ}
    {x y : U} (γ : Path x y) {q₀ : ℂ} {r : ℝ}
    (hγ : ∀ t, (γ t : ℂ) ∈ Metric.ball q₀ r)
    {F : Fn} (hF_an : AnalyticOnNhd ℂ F (Metric.ball q₀ r))
    (hF_sol : ∀ z ∈ Metric.ball q₀ r, eulerOp a F z = 0) :
    AnalyticContinuation γ (eulerOp a) (F : Germ (𝓝 (x : ℂ)) ℂ) (F : Germ (𝓝 (y : ℂ)) ℂ) := by
  refine ⟨fun _ => F, rfl, rfl, fun t => ⟨hF_an _ (hγ t), ?_⟩,
    fun _ => Eventually.of_forall fun _ => .rfl⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (hγ t)] with z hz using hF_sol z hz

def gridPt (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) : unitInterval :=
  ⟨(k : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N),
    (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hk)⟩

lemma gridPt_le {N : ℕ} {hN : 0 < N} {k₁ k₂ : ℕ} (h1 : k₁ ≤ N) (h2 : k₂ ≤ N) (hle : k₁ ≤ k₂) :
    gridPt N hN k₁ h1 ≤ gridPt N hN k₂ h2 :=
  Subtype.mk_le_mk.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg N))

lemma gridPt_zero {N : ℕ} (hN : 0 < N) : gridPt N hN 0 (Nat.zero_le N) = 0 := by
  apply Subtype.ext; simp [gridPt]

lemma gridPt_last {N : ℕ} (hN : 0 < N) : gridPt N hN N le_rfl = 1 := by
  apply Subtype.ext
  have hNe : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [gridPt, div_self hNe]

lemma analyticContinuation_exists {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    {x y : U} (γ : Path x y) (v : solSubmodule a (x : ℂ)) :
    ∃ w : solSubmodule a (y : ℂ), AnalyticContinuation γ (eulerOp a) v.1 w.1 := by
  have hball_cover : ∀ t : unitInterval, ∃ r > 0, Metric.ball (γ t : ℂ) r ⊆ U ∧
      ∀ y ∈ Metric.ball (γ t : ℂ) r, ∀ f : Fn, AnalyticAt ℂ f y → eulerOp a f =ᶠ[𝓝 y] 0 →
        ∃ F : Fn, AnalyticOnNhd ℂ F (Metric.ball (γ t : ℂ) r) ∧
          (∀ z ∈ Metric.ball (γ t : ℂ) r, eulerOp a F z = 0) ∧ F =ᶠ[𝓝 y] f := by
    intro t
    obtain ⟨r, hr, hrU, _, hext⟩ := exists_good_ball a hU h0U ha (γ t).2
    exact ⟨r, hr, hrU, hext⟩
  choose rad hrad_pos hrad_U hext using hball_cover
  let openCover : unitInterval → Set unitInterval :=
    fun t => (fun s : unitInterval => (γ s : ℂ)) ⁻¹' Metric.ball (γ t : ℂ) (rad t)
  have hopen : ∀ t, IsOpen (openCover t) :=
    fun t => Metric.isOpen_ball.preimage (continuous_subtype_val.comp γ.continuous)
  have hcov : (Set.univ : Set unitInterval) ⊆ ⋃ t, openCover t :=
    fun t _ => Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hrad_pos t)⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    rw [h0, Nat.cast_zero] at hN_gt
    linarith [one_div_pos.mpr hδ_pos]
  have hinv_lt : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have := (div_lt_iff₀ hδ_pos).mp hN_gt
    linarith
  have hstep : ∀ k (hk : k < N), ∃ t₀ : unitInterval,
      ∀ s : unitInterval, (γ (affineI (gridPt N hN_pos k hk.le) (gridPt N hN_pos (k + 1) hk) s) : ℂ) ∈
        Metric.ball (γ t₀ : ℂ) (rad t₀) := by
    intro k hk
    obtain ⟨t₀, ht₀⟩ := hδ (gridPt N hN_pos k hk.le) (Set.mem_univ _)
    refine ⟨t₀, fun s => ?_⟩
    apply ht₀
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    dsimp only [affineI, gridPt]
    have hs0 : (0 : ℝ) ≤ s := s.2.1; have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hdiff : ((1 - (s : ℝ)) * ((k : ℝ) / N) + (s : ℝ) * (((k + 1 : ℕ) : ℝ) / N)) - (k : ℝ) / N =
        (s : ℝ) * (1 / (N : ℝ)) := by push_cast; ring
    rw [hdiff, abs_of_nonneg (by positivity)]
    calc (s : ℝ) * (1 / (N : ℝ)) ≤ 1 * (1 / (N : ℝ)) := by gcongr
      _ = 1 / (N : ℝ) := one_mul _
      _ < δ := hinv_lt
  have hind : ∀ k (hk : k ≤ N), ∃ w : solSubmodule a (γ (gridPt N hN_pos k hk) : ℂ),
      AnalyticContinuation (subPath0 γ (gridPt N hN_pos k hk)) (eulerOp a) v.1 w.1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : γ (gridPt N hN_pos 0 hk) = x := by rw [gridPt_zero hN_pos, γ.source]
      rcases v.2 with ⟨f, hfv, hfa, hfD⟩
      have hf_mem : (f : Germ (𝓝 (γ (gridPt N hN_pos 0 hk) : ℂ)) ℂ) ∈
          solSubmodule a (γ (gridPt N hN_pos 0 hk) : ℂ) := by
        rw [h0]; exact ⟨f, rfl, hfa, hfD⟩
      refine ⟨⟨(f : Germ (𝓝 _) ℂ), hf_mem⟩, fun _ => f, hfv, rfl, ?_, fun _ => Eventually.of_forall fun _ => .rfl⟩
      intro t
      have hpt : (subPath0 γ (gridPt N hN_pos 0 hk)) t = x := by
        have : affineI 0 (gridPt N hN_pos 0 hk) t = 0 := by
          apply Subtype.ext; simp [affineI, gridPt]
        change γ (affineI 0 (gridPt N hN_pos 0 hk) t) = x
        rw [this, γ.source]
      rw [hpt]; exact ⟨hfa, hfD⟩
    | succ k ih =>
      intro hk
      obtain ⟨wk, hwk⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨t₀, ht₀⟩ := hstep k hk
      rcases wk.2 with ⟨f, hfg, hfa, hfD⟩
      have hmem0 : (γ (gridPt N hN_pos k (Nat.le_of_succ_le hk)) : ℂ) ∈
          Metric.ball (γ t₀ : ℂ) (rad t₀) := by
        have := ht₀ 0; simpa [affineI] using this
      obtain ⟨F, hF_an, hF_sol, hFf⟩ := hext t₀ _ hmem0 f hfa hfD
      have hseg := analyticContinuation_of_in_good_ball
        (subPath γ (gridPt N hN_pos k (Nat.le_of_succ_le hk)) (gridPt N hN_pos (k + 1) hk))
        ht₀ hF_an hF_sol
      have hF_wk : (F : Germ (𝓝 (γ (gridPt N hN_pos k (Nat.le_of_succ_le hk)) : ℂ)) ℂ) = wk.1 := by
        rw [← hfg, Germ.coe_eq]; exact hFf
      rw [hF_wk] at hseg
      have hmem1 : (γ (gridPt N hN_pos (k + 1) hk) : ℂ) ∈ Metric.ball (γ t₀ : ℂ) (rad t₀) := by
        have := ht₀ 1; simpa [affineI] using this
      have hF_mem1 : (F : Germ (𝓝 (γ (gridPt N hN_pos (k + 1) hk) : ℂ)) ℂ) ∈
          solSubmodule a (γ (gridPt N hN_pos (k + 1) hk) : ℂ) := by
        refine ⟨F, rfl, hF_an _ hmem1, ?_⟩
        filter_upwards [Metric.isOpen_ball.mem_nhds hmem1] with z hz using hF_sol z hz
      exact ⟨⟨(F : Germ (𝓝 _) ℂ), hF_mem1⟩,
        analyticContinuation_subPath0_trans γ (gridPt_le _ _ (Nat.le_succ k)) hwk hseg⟩
  obtain ⟨wN, hwN⟩ := hind N le_rfl
  have hNeq : γ (gridPt N hN_pos N le_rfl) = y := by rw [gridPt_last hN_pos, γ.target]
  have hsub_eq : ∀ t, (subPath0 γ (gridPt N hN_pos N le_rfl)) t = γ t := by
    intro t
    have : affineI 0 (gridPt N hN_pos N le_rfl) t = t := by
      apply Subtype.ext; simp [affineI, gridPt_last hN_pos]
    change γ (affineI 0 (gridPt N hN_pos N le_rfl) t) = γ t
    rw [this]
  rcases hwN with ⟨F, hF0, hF1, hFa, hFc⟩
  have hF1_mem : (F 1 : Germ (𝓝 (y : ℂ)) ℂ) ∈ solSubmodule a (y : ℂ) := by
    refine ⟨F 1, rfl, ?_⟩
    have := hFa 1
    rwa [hsub_eq 1, γ.target] at this
  refine ⟨⟨(F 1 : Germ (𝓝 (y : ℂ)) ℂ), hF1_mem⟩, F, hF0, rfl,
    fun t => by rw [← hsub_eq t]; exact hFa t,
    fun t => by filter_upwards [hFc t] with s hs; simpa [hsub_eq s] using hs⟩

def contPath {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    {x y : U} (γ : Path x y) (v : solSubmodule a (x : ℂ)) : solSubmodule a (y : ℂ) :=
  Classical.choose (analyticContinuation_exists a hU h0U ha γ v)

lemma contPath_spec {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    {x y : U} (γ : Path x y) (v : solSubmodule a (x : ℂ)) :
    AnalyticContinuation γ (eulerOp a) v.1 (contPath a hU h0U ha γ v).1 :=
  Classical.choose_spec (analyticContinuation_exists a hU h0U ha γ v)

lemma contPath_eq_of_ac {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    {x y : U} {γ : Path x y} {v : solSubmodule a (x : ℂ)} {w : solSubmodule a (y : ℂ)}
    (h : AnalyticContinuation γ (eulerOp a) v.1 w.1) :
    contPath a hU h0U ha γ v = w :=
  Subtype.ext (analyticContinuation_unique (contPath_spec a hU h0U ha γ v) h)

lemma contPath_refl {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    {x : U} (v : solSubmodule a (x : ℂ)) :
    contPath a hU h0U ha (Path.refl x) v = v :=
  contPath_eq_of_ac a hU h0U ha (analyticContinuation_refl v.2)

lemma contPath_trans {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    {x y z : U} (γ₁ : Path x y) (γ₂ : Path y z) (v : solSubmodule a (x : ℂ)) :
    contPath a hU h0U ha (γ₁.trans γ₂) v =
      contPath a hU h0U ha γ₂ (contPath a hU h0U ha γ₁ v) :=
  contPath_eq_of_ac a hU h0U ha
    (analyticContinuation_trans (contPath_spec a hU h0U ha γ₁ v)
      (contPath_spec a hU h0U ha γ₂ _))

lemma contPath_subPath0_trans {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    {x y : U} (γ : Path x y) {s₂ s₃ : unitInterval} (h23 : s₂ ≤ s₃)
    (v : solSubmodule a (x : ℂ)) :
    contPath a hU h0U ha (subPath0 γ s₃) v =
      contPath a hU h0U ha (subPath γ s₂ s₃) (contPath a hU h0U ha (subPath0 γ s₂) v) :=
  contPath_eq_of_ac a hU h0U ha
    (analyticContinuation_subPath0_trans γ h23
      (contPath_spec a hU h0U ha (subPath0 γ s₂) v)
      (contPath_spec a hU h0U ha (subPath γ s₂ s₃) _))

lemma contPath_homotopy_invariant {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    {x y : U} {γ₀ γ₁ : Path x y} (H : Path.Homotopy γ₀ γ₁)
    (v : solSubmodule a (x : ℂ)) :
    contPath a hU h0U ha γ₀ v = contPath a hU h0U ha γ₁ v := by
  have hball_cover : ∀ p : unitInterval × unitInterval, ∃ r > 0, Metric.ball (H p : ℂ) r ⊆ U ∧
      ∀ y ∈ Metric.ball (H p : ℂ) r, ∀ f : Fn, AnalyticAt ℂ f y → eulerOp a f =ᶠ[𝓝 y] 0 →
        ∃ F : Fn, AnalyticOnNhd ℂ F (Metric.ball (H p : ℂ) r) ∧
          (∀ z ∈ Metric.ball (H p : ℂ) r, eulerOp a F z = 0) ∧ F =ᶠ[𝓝 y] f := by
    intro p
    obtain ⟨r, hr, hrU, _, hext⟩ := exists_good_ball a hU h0U ha (H p).2
    exact ⟨r, hr, hrU, hext⟩
  choose rad hrad_pos hrad_U hext using hball_cover
  let openCover : unitInterval × unitInterval → Set (unitInterval × unitInterval) :=
    fun p => (fun q : unitInterval × unitInterval => (H q : ℂ)) ⁻¹' Metric.ball (H p : ℂ) (rad p)
  have hopen : ∀ p, IsOpen (openCover p) :=
    fun p => Metric.isOpen_ball.preimage (continuous_subtype_val.comp H.continuous)
  have hcov : (Set.univ : Set (unitInterval × unitInterval)) ⊆ ⋃ p, openCover p :=
    fun p _ => Set.mem_iUnion.mpr ⟨p, Metric.mem_ball_self (hrad_pos p)⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h
    have h0 : N = 0 := by omega
    rw [h0, Nat.cast_zero] at hN_gt
    linarith [one_div_pos.mpr hδ_pos]
  have hinv_lt : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have := (div_lt_iff₀ hδ_pos).mp hN_gt
    linarith
  let gp (k : ℕ) (hk : k ≤ N) : unitInterval := gridPt N hN_pos k hk
  let rowPath (i : ℕ) (hi : i ≤ N) : Path x y :=
    { toFun := fun t => H (gp i hi, t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
      source' := H.source (gp i hi)
      target' := H.target (gp i hi) }
  let vSeg (i : ℕ) (hi : i < N) (j : ℕ) (hj : j ≤ N) :
      Path (H (gp i hi.le, gp j hj)) (H (gp (i + 1) hi, gp j hj)) :=
    { toFun := fun s => H (affineI (gp i hi.le) (gp (i + 1) hi) s, gp j hj)
      continuous_toFun := H.continuous.comp ((continuous_affineI _ _).prodMk continuous_const)
      source' := by congr 1; apply Prod.ext <;> [apply Subtype.ext; rfl]; simp [affineI]
      target' := by congr 1; apply Prod.ext <;> [apply Subtype.ext; rfl]; simp [affineI] }
  let hSeg (i : ℕ) (hi : i ≤ N) (j : ℕ) (hj : j < N) :
      Path (H (gp i hi, gp j hj.le)) (H (gp i hi, gp (j + 1) hj)) :=
    subPath (rowPath i hi) (gp j hj.le) (gp (j + 1) hj)
  have haffine_mem : ∀ (u w s : unitInterval), (u : ℝ) ≤ (w : ℝ) →
      (u : ℝ) ≤ (affineI u w s : ℝ) ∧ (affineI u w s : ℝ) ≤ (w : ℝ) := by
    intro u w s huw
    have hs0 : (0 : ℝ) ≤ s := s.2.1; have hs1 : (s : ℝ) ≤ 1 := s.2.2
    constructor <;> dsimp [affineI] <;> nlinarith
  have hsquare : ∀ (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N)
      (g : solSubmodule a (H (gp i hi.le, gp j hj.le) : ℂ)),
      contPath a hU h0U ha (vSeg i hi (j + 1) hj) (contPath a hU h0U ha (hSeg i hi.le j hj) g) =
      contPath a hU h0U ha (hSeg (i + 1) hi j hj) (contPath a hU h0U ha (vSeg i hi j hj.le) g) := by
    intro i hi j hj g
    obtain ⟨p₀, hp₀⟩ := hδ (gp i hi.le, gp j hj.le) (Set.mem_univ _)
    have hin : ∀ (p : unitInterval × unitInterval),
        (gp i hi.le : ℝ) ≤ p.1 ∧ (p.1 : ℝ) ≤ gp (i + 1) hi ∧
        (gp j hj.le : ℝ) ≤ p.2 ∧ (p.2 : ℝ) ≤ gp (j + 1) hj →
        (H p : ℂ) ∈ Metric.ball (H p₀ : ℂ) (rad p₀) := by
      intro p ⟨h1, h2, h3, h4⟩
      apply hp₀
      rw [Metric.mem_ball, Prod.dist_eq]
      have hdiff_i : (gp (i + 1) hi : ℝ) - (gp i hi.le : ℝ) = 1 / (N : ℝ) := by
        simp only [gp, gridPt]; push_cast; ring
      have hdiff_j : (gp (j + 1) hj : ℝ) - (gp j hj.le : ℝ) = 1 / (N : ℝ) := by
        simp only [gp, gridPt]; push_cast; ring
      refine max_lt ?_ ?_
      · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith
      · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith
    have hgi_le : (gp i hi.le : ℝ) ≤ (gp (i + 1) hi : ℝ) := gridPt_le _ _ (Nat.le_succ i)
    have hgj_le : (gp j hj.le : ℝ) ≤ (gp (j + 1) hj : ℝ) := gridPt_le _ _ (Nat.le_succ j)
    rcases g.2 with ⟨f, hfg, hfa, hfD⟩
    have h00 : (H (gp i hi.le, gp j hj.le) : ℂ) ∈ Metric.ball (H p₀ : ℂ) (rad p₀) :=
      hin _ ⟨le_rfl, hgi_le, le_rfl, hgj_le⟩
    obtain ⟨F, hF_an, hF_sol, hFf⟩ := hext p₀ _ h00 f hfa hfD
    have hFg : (F : Germ (𝓝 (H (gp i hi.le, gp j hj.le) : ℂ)) ℂ) = g.1 := by
      rw [← hfg, Germ.coe_eq]; exact hFf
    have h11 : (H (gp (i + 1) hi, gp (j + 1) hj) : ℂ) ∈ Metric.ball (H p₀ : ℂ) (rad p₀) :=
      hin _ ⟨hgi_le, le_rfl, hgj_le, le_rfl⟩
    have hF11_mem : (F : Germ (𝓝 (H (gp (i + 1) hi, gp (j + 1) hj) : ℂ)) ℂ) ∈
        solSubmodule a (H (gp (i + 1) hi, gp (j + 1) hj) : ℂ) := by
      refine ⟨F, rfl, hF_an _ h11, ?_⟩
      filter_upwards [Metric.isOpen_ball.mem_nhds h11] with z hz using hF_sol z hz
    let w11 : solSubmodule a (H (gp (i + 1) hi, gp (j + 1) hj) : ℂ) := ⟨_, hF11_mem⟩
    have hLHS : contPath a hU h0U ha ((hSeg i hi.le j hj).trans (vSeg i hi (j + 1) hj)) g = w11 := by
      apply contPath_eq_of_ac
      rw [← hFg]
      refine analyticContinuation_of_in_good_ball _ ?_ hF_an hF_sol
      intro t
      rw [Path.trans_apply]
      split_ifs
      · exact hin _ ⟨le_rfl, hgi_le, (haffine_mem _ _ _ hgj_le).1, (haffine_mem _ _ _ hgj_le).2⟩
      · exact hin _ ⟨(haffine_mem _ _ _ hgi_le).1, (haffine_mem _ _ _ hgi_le).2, hgj_le, le_rfl⟩
    have hRHS : contPath a hU h0U ha ((vSeg i hi j hj.le).trans (hSeg (i + 1) hi j hj)) g = w11 := by
      apply contPath_eq_of_ac
      rw [← hFg]
      refine analyticContinuation_of_in_good_ball _ ?_ hF_an hF_sol
      intro t
      rw [Path.trans_apply]
      split_ifs
      · exact hin _ ⟨(haffine_mem _ _ _ hgi_le).1, (haffine_mem _ _ _ hgi_le).2, le_rfl, hgj_le⟩
      · exact hin _ ⟨hgi_le, le_rfl, (haffine_mem _ _ _ hgj_le).1, (haffine_mem _ _ _ hgj_le).2⟩
    rw [← contPath_trans, hLHS, ← contPath_trans, hRHS]
  have hrow_step : ∀ (i : ℕ) (hi : i < N),
      contPath a hU h0U ha (rowPath i hi.le) v = contPath a hU h0U ha (rowPath (i + 1) hi) v := by
    intro i hi
    have h0pt : gp 0 (Nat.zero_le N) = 0 := gridPt_zero hN_pos
    have hNpt : gp N le_rfl = 1 := gridPt_last hN_pos
    have hinv_j : ∀ (j : ℕ) (hj : j ≤ N),
        contPath a hU h0U ha (vSeg i hi j hj)
          (contPath a hU h0U ha (subPath0 (rowPath i hi.le) (gp j hj)) v) =
        contPath a hU h0U ha (subPath0 (rowPath (i + 1) hi) (gp j hj)) v := by
      intro j
      induction j with
      | zero =>
        intro hj
        have hconst_i : ∀ t, (subPath0 (rowPath i hi.le) (gp 0 hj)) t = x := fun t => by
          have : affineI 0 (gp 0 hj) t = 0 := by apply Subtype.ext; simp [affineI, gp, gridPt]
          change H (gp i hi.le, affineI 0 (gp 0 hj) t) = x
          rw [this]; exact H.source _
        have hconst_i1 : ∀ t, (subPath0 (rowPath (i + 1) hi) (gp 0 hj)) t = x := fun t => by
          have : affineI 0 (gp 0 hj) t = 0 := by apply Subtype.ext; simp [affineI, gp, gridPt]
          change H (gp (i + 1) hi, affineI 0 (gp 0 hj) t) = x
          rw [this]; exact H.source _
        have hconst_v : ∀ s, (vSeg i hi 0 hj) s = x := fun s => by
          change H (_, gp 0 hj) = x
          rw [h0pt]; exact H.source _
        rcases v.2 with ⟨f, hfv, hfa, hfD⟩
        have hsrc0 : H (gp i hi.le, gp 0 hj) = x := by rw [h0pt]; exact H.source _
        have hsrc1 : H (gp (i + 1) hi, gp 0 hj) = x := by rw [h0pt]; exact H.source _
        have hf_mem0 : (f : Germ (𝓝 (H (gp i hi.le, gp 0 hj) : ℂ)) ℂ) ∈
            solSubmodule a (H (gp i hi.le, gp 0 hj) : ℂ) := by
          rw [hsrc0]; exact ⟨f, rfl, hfa, hfD⟩
        have hf_mem1 : (f : Germ (𝓝 (H (gp (i + 1) hi, gp 0 hj) : ℂ)) ℂ) ∈
            solSubmodule a (H (gp (i + 1) hi, gp 0 hj) : ℂ) := by
          rw [hsrc1]; exact ⟨f, rfl, hfa, hfD⟩
        have h1 : contPath a hU h0U ha (subPath0 (rowPath i hi.le) (gp 0 hj)) v = ⟨_, hf_mem0⟩ := by
          apply contPath_eq_of_ac
          exact ⟨fun _ => f, hfv, rfl, fun t => by rw [hconst_i t]; exact ⟨hfa, hfD⟩,
            fun _ => Eventually.of_forall fun _ => .rfl⟩
        have h2 : contPath a hU h0U ha (subPath0 (rowPath (i + 1) hi) (gp 0 hj)) v = ⟨_, hf_mem1⟩ := by
          apply contPath_eq_of_ac
          exact ⟨fun _ => f, hfv, rfl, fun t => by rw [hconst_i1 t]; exact ⟨hfa, hfD⟩,
            fun _ => Eventually.of_forall fun _ => .rfl⟩
        rw [h1, h2]
        apply contPath_eq_of_ac
        exact ⟨fun _ => f, rfl, rfl, fun s => by rw [hconst_v s]; exact ⟨hfa, hfD⟩,
          fun _ => Eventually.of_forall fun _ => .rfl⟩
      | succ j ih =>
        intro hj
        have hlejj : gp j (Nat.le_of_succ_le hj) ≤ gp (j + 1) hj := gridPt_le _ _ (Nat.le_succ j)
        rw [contPath_subPath0_trans a hU h0U ha (rowPath i hi.le) hlejj]
        rw [contPath_subPath0_trans a hU h0U ha (rowPath (i + 1) hi) hlejj]
        rw [hsquare i hi j hj, ih (Nat.le_of_succ_le hj)]
    have hN := hinv_j N le_rfl
    have htgt0 : H (gp i hi.le, gp N le_rfl) = y := by rw [hNpt]; exact H.target _
    have htgt1 : H (gp (i + 1) hi, gp N le_rfl) = y := by rw [hNpt]; exact H.target _
    have hsub0 : ∀ t, (subPath0 (rowPath i hi.le) (gp N le_rfl)) t = rowPath i hi.le t := by
      intro t
      have : affineI 0 (gp N le_rfl) t = t := by apply Subtype.ext; simp [affineI, hNpt]
      change (rowPath i hi.le) (affineI 0 (gp N le_rfl) t) = rowPath i hi.le t
      rw [this]
    have hsub1 : ∀ t, (subPath0 (rowPath (i + 1) hi) (gp N le_rfl)) t = rowPath (i + 1) hi t := by
      intro t
      have : affineI 0 (gp N le_rfl) t = t := by apply Subtype.ext; simp [affineI, hNpt]
      change (rowPath (i + 1) hi) (affineI 0 (gp N le_rfl) t) = rowPath (i + 1) hi t
      rw [this]
    have hvN_const : ∀ s, (vSeg i hi N le_rfl) s = y := fun s => by
      change H (_, gp N le_rfl) = y; rw [hNpt]; exact H.target _
    rcases contPath_spec a hU h0U ha (subPath0 (rowPath i hi.le) (gp N le_rfl)) v with
      ⟨F₀, hF₀0, hF₀1, hF₀a, hF₀c⟩
    have hrow_i_ac : AnalyticContinuation (rowPath i hi.le) (eulerOp a) v.1 (F₀ 1 : Germ (𝓝 (y : ℂ)) ℂ) :=
      ⟨F₀, hF₀0, rfl, fun t => by rw [← hsub0 t]; exact hF₀a t,
        fun t => by filter_upwards [hF₀c t] with s hs; simpa [hsub0 s] using hs⟩
    have hF₀1_an : AnalyticAt ℂ (F₀ 1) (y : ℂ) ∧ eulerOp a (F₀ 1) =ᶠ[𝓝 (y : ℂ)] 0 := by
      have := hF₀a 1; rwa [hsub0 1, (rowPath i hi.le).target] at this
    have hvN_eq : (contPath a hU h0U ha (vSeg i hi N le_rfl)
        (contPath a hU h0U ha (subPath0 (rowPath i hi.le) (gp N le_rfl)) v)).1 =
        (F₀ 1 : Germ (𝓝 (H (gp (i + 1) hi, gp N le_rfl) : ℂ)) ℂ) := by
      have hspec := contPath_spec a hU h0U ha (vSeg i hi N le_rfl)
        (contPath a hU h0U ha (subPath0 (rowPath i hi.le) (gp N le_rfl)) v)
      have htriv : AnalyticContinuation (vSeg i hi N le_rfl) (eulerOp a)
          (contPath a hU h0U ha (subPath0 (rowPath i hi.le) (gp N le_rfl)) v).1
          (F₀ 1 : Germ (𝓝 (H (gp (i + 1) hi, gp N le_rfl) : ℂ)) ℂ) :=
        ⟨fun _ => F₀ 1, hF₀1, rfl, fun s => by rw [hvN_const s]; exact hF₀1_an,
          fun _ => Eventually.of_forall fun _ => .rfl⟩
      exact analyticContinuation_unique hspec htriv
    rcases contPath_spec a hU h0U ha (subPath0 (rowPath (i + 1) hi) (gp N le_rfl)) v with
      ⟨F₁, hF₁0, hF₁1, hF₁a, hF₁c⟩
    have hF₁1_eq : (F₁ 1 : Germ (𝓝 (H (gp (i + 1) hi, gp N le_rfl) : ℂ)) ℂ) =
        (F₀ 1 : Germ (𝓝 (H (gp (i + 1) hi, gp N le_rfl) : ℂ)) ℂ) := by
      rw [hF₁1, ← hN, hvN_eq]
    have hF₁1_eq_y : (F₁ 1 : Germ (𝓝 (y : ℂ)) ℂ) = (F₀ 1 : Germ (𝓝 (y : ℂ)) ℂ) := by
      rw [Germ.coe_eq]
      have := Germ.coe_eq.mp hF₁1_eq
      rwa [htgt1] at this
    have hrow_i1_ac : AnalyticContinuation (rowPath (i + 1) hi) (eulerOp a) v.1 (F₀ 1 : Germ (𝓝 (y : ℂ)) ℂ) :=
      ⟨F₁, hF₁0, hF₁1_eq_y, fun t => by rw [← hsub1 t]; exact hF₁a t,
        fun t => by filter_upwards [hF₁c t] with s hs; simpa [hsub1 s] using hs⟩
    have hres0 := analyticContinuation_unique (contPath_spec a hU h0U ha (rowPath i hi.le) v) hrow_i_ac
    have hres1 := analyticContinuation_unique (contPath_spec a hU h0U ha (rowPath (i + 1) hi) v) hrow_i1_ac
    exact Subtype.ext (hres0.trans hres1.symm)
  have hall : ∀ i (hi : i ≤ N),
      contPath a hU h0U ha (rowPath 0 (Nat.zero_le N)) v = contPath a hU h0U ha (rowPath i hi) v := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; exact (ih (Nat.le_of_succ_le hi)).trans (hrow_step i hi)
  have hrow0 : rowPath 0 (Nat.zero_le N) = γ₀ := by
    ext t; simp [rowPath, gp, gridPt_zero hN_pos]
  have hrowN : rowPath N le_rfl = γ₁ := by
    ext t; simp [rowPath, gp, gridPt_last hN_pos]
  rw [← hrow0, ← hrowN]
  exact hall N le_rfl

lemma contPath_add {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    {x y : U} (γ : Path x y) (v w : solSubmodule a (x : ℂ)) :
    contPath a hU h0U ha γ (v + w) = contPath a hU h0U ha γ v + contPath a hU h0U ha γ w := by
  apply contPath_eq_of_ac
  rcases contPath_spec a hU h0U ha γ v with ⟨F₁, hF₁0, hF₁1, hF₁a, hF₁c⟩
  rcases contPath_spec a hU h0U ha γ w with ⟨F₂, hF₂0, hF₂1, hF₂a, hF₂c⟩
  refine ⟨fun t => F₁ t + F₂ t, ?_, ?_, ?_, ?_⟩
  · exact congrArg₂ (· + ·) hF₁0 hF₂0
  · exact congrArg₂ (· + ·) hF₁1 hF₂1
  · intro t
    refine ⟨(hF₁a t).1.add (hF₂a t).1, ?_⟩
    filter_upwards [eulerOp_add_eventuallyEq a (hF₁a t).1 (hF₂a t).1, (hF₁a t).2, (hF₂a t).2] with z hz h1 h2
    simp [hz, h1, h2]
  · intro t
    filter_upwards [hF₁c t, hF₂c t] with s h1s h2s
    filter_upwards [h1s, h2s] with z hz1 hz2
    simp [hz1, hz2]

lemma contPath_smul {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    {x y : U} (γ : Path x y) (c : ℂ) (v : solSubmodule a (x : ℂ)) :
    contPath a hU h0U ha γ (c • v) = c • contPath a hU h0U ha γ v := by
  apply contPath_eq_of_ac
  rcases contPath_spec a hU h0U ha γ v with ⟨F, hF0, hF1, hFa, hFc⟩
  refine ⟨fun t => c • F t, ?_, ?_, ?_, ?_⟩
  · exact congrArg (c • ·) hF0
  · exact congrArg (c • ·) hF1
  · intro t
    refine ⟨analyticAt_const.mul (hFa t).1, ?_⟩
    filter_upwards [eulerOp_smul_eventuallyEq a c (hFa t).1, (hFa t).2] with z hz h1
    simp [hz, h1]
  · intro t
    filter_upwards [hFc t] with s hs
    filter_upwards [hs] with z hz
    simp [hz]

def contPathEquiv {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    {b : U} (γ : Path b b) : solSubmodule a (b : ℂ) ≃ₗ[ℂ] solSubmodule a (b : ℂ) where
  toFun := contPath a hU h0U ha γ
  map_add' := contPath_add a hU h0U ha γ
  map_smul' := contPath_smul a hU h0U ha γ
  invFun := contPath a hU h0U ha γ.symm
  left_inv v := by
    rw [← contPath_trans, contPath_homotopy_invariant a hU h0U ha (Path.Homotopic.trans_symm γ).some, contPath_refl]
  right_inv v := by
    rw [← contPath_trans, contPath_homotopy_invariant a hU h0U ha (Path.Homotopic.symm_trans γ).some, contPath_refl]

def monodromyRep {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    (b : U) : FundamentalGroup U b →* (solSubmodule a (b : ℂ) ≃ₗ[ℂ] solSubmodule a (b : ℂ)) where
  toFun := Quotient.lift (contPathEquiv a hU h0U ha) fun γ₀ γ₁ h =>
    LinearEquiv.ext fun v => contPath_homotopy_invariant a hU h0U ha h.some v
  map_one' := LinearEquiv.ext fun v => contPath_refl a hU h0U ha v
  map_mul' p q := by
    induction p using Quotient.inductionOn with
    | h γ₁ =>
      induction q using Quotient.inductionOn with
      | h γ₂ =>
        exact LinearEquiv.ext fun v => contPath_trans a hU h0U ha γ₂ γ₁ v

lemma monodromyRep_isMonodromyRep {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    (b : U) :
    IsMonodromyRep b (eulerOp a) (solSubmodule a (b : ℂ)) (monodromyRep a hU h0U ha b) :=
  fun γ v => contPath_spec a hU h0U ha γ v

lemma isMonodromyRep_iff_eq {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    (b : U) (ρ' : FundamentalGroup U b →* (solSubmodule a (b : ℂ) ≃ₗ[ℂ] solSubmodule a (b : ℂ))) :
    IsMonodromyRep b (eulerOp a) (solSubmodule a (b : ℂ)) ρ' ↔
      ρ' = monodromyRep a hU h0U ha b := by
  constructor
  · intro hρ'
    ext g v
    induction g using Quotient.inductionOn with
    | h γ =>
      have h1 := hρ' γ v
      have h2 := monodromyRep_isMonodromyRep a hU h0U ha b γ v
      exact analyticContinuation_unique h1 h2
  · rintro rfl
    exact monodromyRep_isMonodromyRep a hU h0U ha b

-- Section 4: Short exact sequence and equivariance

lemma analyticOnNhd_shiftCoeff {n : ℕ} {a : Fin n → Fn} {U : Set ℂ}
    (ha : ∀ i, AnalyticOnNhd ℂ (a i) U) :
    ∀ i : Fin (n + 1), AnalyticOnNhd ℂ (shiftCoeff a i) U := by
  intro i
  refine Fin.cases ?_ ?_ i
  · intro q _; exact analyticAt_const
  · exact ha

lemma const_mem_solSubmodule_shift {n : ℕ} (a : Fin n → Fn) (q c : ℂ) :
    ((fun _ : ℂ => c) : Germ (𝓝 q) ℂ) ∈ solSubmodule (shiftCoeff a) q := by
  refine ⟨fun _ => c, rfl, analyticAt_const, ?_⟩
  rw [eulerOp_shiftCoeff]
  have he : euler (fun _ => c) = (fun _ => 0) := by funext z; simp [euler]
  simp [Function.comp_apply, he, eulerOp_zero]
  rfl

lemma exact_sequence_and_equivariance {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U) (b : U) :
    let V₀ := solSubmodule a (b : ℂ)
    let V := solSubmodule (shiftCoeff a) (b : ℂ)
    let ρ₀ := monodromyRep a hU h0U ha b
    let ρ := monodromyRep (shiftCoeff a) hU h0U (analyticOnNhd_shiftCoeff ha) b
    ∃ (ι : ℂ →ₗ[ℂ] V) (π : V →ₗ[ℂ] V₀),
      (∀ c : ℂ, (ι c).1 = ((fun _ => c : Fn) : Germ (𝓝 (b : ℂ)) ℂ)) ∧
      (∀ (v : V) (f : Fn), (f : Germ (𝓝 (b : ℂ)) ℂ) = v.1 →
        (π v).1 = (euler f : Germ (𝓝 (b : ℂ)) ℂ)) ∧
      Function.Injective ι ∧
      LinearMap.ker π = LinearMap.range ι ∧
      Function.Surjective π ∧
      (∀ (g : FundamentalGroup U b) (c : ℂ), ρ g (ι c) = ι c) ∧
      (∀ (g : FundamentalGroup U b) (v : V), π (ρ g v) = ρ₀ g (π v)) := by
  intro V₀ V ρ₀ ρ
  let ι : ℂ →ₗ[ℂ] V :=
    { toFun := fun c => ⟨((fun _ => c : Fn) : Germ (𝓝 (b : ℂ)) ℂ), const_mem_solSubmodule_shift a b c⟩
      map_add' := fun c₁ c₂ => Subtype.ext rfl
      map_smul' := fun c₁ c₂ => Subtype.ext rfl }
  have heuler_mem : ∀ (v : V), (euler (Classical.choose v.2) : Germ (𝓝 (b : ℂ)) ℂ) ∈ V₀ := by
    intro v
    have hspec := Classical.choose_spec v.2
    refine ⟨euler (Classical.choose v.2), rfl, analyticAt_euler hspec.2.1, ?_⟩
    simpa [eulerOp_shiftCoeff] using hspec.2.2
  let π : V →ₗ[ℂ] V₀ :=
    { toFun := fun v => ⟨(euler (Classical.choose v.2) : Germ (𝓝 (b : ℂ)) ℂ), heuler_mem v⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        have hv := Classical.choose_spec v.2
        have hw := Classical.choose_spec w.2
        have hvw := Classical.choose_spec (v + w).2
        have heq : Classical.choose (v + w).2 =ᶠ[𝓝 (b : ℂ)]
            Classical.choose v.2 + Classical.choose w.2 := by
          apply Germ.coe_eq.mp
          rw [hvw.1]
          exact congrArg₂ (· + ·) hv.1.symm hw.1.symm
        show (euler (Classical.choose (v + w).2) : Germ (𝓝 (b : ℂ)) ℂ) =
          (euler (Classical.choose v.2) : Germ (𝓝 (b : ℂ)) ℂ) +
          (euler (Classical.choose w.2) : Germ (𝓝 (b : ℂ)) ℂ)
        rw [← Germ.coe_add, Germ.coe_eq]
        exact (euler_eventuallyEq heq).trans (euler_add_eventuallyEq hv.2.1 hw.2.1)
      map_smul' := by
        intro c v
        apply Subtype.ext
        have hv := Classical.choose_spec v.2
        have hcv := Classical.choose_spec (c • v).2
        have heq : Classical.choose (c • v).2 =ᶠ[𝓝 (b : ℂ)] c • Classical.choose v.2 := by
          apply Germ.coe_eq.mp
          rw [hcv.1]
          exact congrArg (c • ·) hv.1.symm
        show (euler (Classical.choose (c • v).2) : Germ (𝓝 (b : ℂ)) ℂ) =
          c • (euler (Classical.choose v.2) : Germ (𝓝 (b : ℂ)) ℂ)
        rw [← Germ.coe_smul, Germ.coe_eq]
        exact (euler_eventuallyEq heq).trans (euler_smul_eventuallyEq c hv.2.1) }
  have hπ_apply : ∀ (v : V) (f : Fn), (f : Germ (𝓝 (b : ℂ)) ℂ) = v.1 →
      (π v).1 = (euler f : Germ (𝓝 (b : ℂ)) ℂ) := by
    intro v f hf
    have hv := Classical.choose_spec v.2
    have heq : Classical.choose v.2 =ᶠ[𝓝 (b : ℂ)] f := Germ.coe_eq.mp (hv.1.trans hf.symm)
    exact Germ.coe_eq.mpr (euler_eventuallyEq heq)
  have hι_inj : Function.Injective ι := by
    intro c₁ c₂ h
    have h1 : (fun _ : ℂ => c₁) =ᶠ[𝓝 (b : ℂ)] (fun _ : ℂ => c₂) :=
      Germ.coe_eq.mp (congrArg Subtype.val h)
    exact h1.eq_of_nhds
  have hker : LinearMap.ker π = LinearMap.range ι := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hv0
      rcases v.2 with ⟨f, hfv, hfa, hfD⟩
      have he0 : euler f =ᶠ[𝓝 (b : ℂ)] 0 := by
        have := hπ_apply v f hfv
        rw [hv0] at this
        exact Germ.coe_eq.mp this.symm
      have hb0 : (b : ℂ) ≠ 0 := fun h => h0U (h ▸ b.2)
      obtain ⟨r₁, hr₁, hB₁⟩ := Metric.eventually_nhds_iff_ball.mp hfa.eventually_analyticAt
      obtain ⟨r₂, hr₂, hB₂⟩ := Metric.eventually_nhds_iff_ball.mp he0
      let r := min (min r₁ r₂) ‖(b : ℂ)‖
      have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (norm_pos_iff.mpr hb0)
      have hconst : ∀ z ∈ Metric.ball (b : ℂ) r, f z = f (b : ℂ) := by
        intro z hz
        apply (convex_ball (b : ℂ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        · exact fun w hw => (hB₁ w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw)).differentiableAt.differentiableWithinAt
        · intro w hw
          have hw0 : w ≠ 0 := by
            intro hwz; subst hwz
            have : dist (0 : ℂ) (b : ℂ) < ‖(b : ℂ)‖ :=
              lt_of_lt_of_le hw (min_le_right _ _)
            simp [dist_eq_norm] at this
          have hwe : w * deriv f w = 0 :=
            hB₂ w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw)
          have hdw : deriv f w = 0 := (mul_eq_zero.mp hwe).resolve_left hw0
          have hfderiv : fderiv ℂ f w = 0 := by
            have := (hB₁ w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw)).differentiableAt.hasDerivAt.hasFDerivAt.fderiv
            rw [this, hdw]; simp
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, hfderiv]
        · exact hz
        · exact Metric.mem_ball_self hr
      refine ⟨f (b : ℂ), Subtype.ext ?_⟩
      rw [← hfv]
      change ((fun _ => f (b : ℂ) : Fn) : Germ (𝓝 (b : ℂ)) ℂ) = (f : Germ (𝓝 (b : ℂ)) ℂ)
      rw [Germ.coe_eq]
      filter_upwards [Metric.ball_mem_nhds (b : ℂ) hr] with z hz
      exact (hconst z hz).symm
    · rintro ⟨c, rfl⟩
      apply Subtype.ext
      rw [hπ_apply (ι c) (fun _ => c) rfl]
      change (euler (fun _ => c) : Germ (𝓝 (b : ℂ)) ℂ) = ((fun _ => 0 : Fn) : Germ (𝓝 (b : ℂ)) ℂ)
      rw [Germ.coe_eq]
      exact Eventually.of_forall fun z => by simp [euler]
  have hsurj : Function.Surjective π := by
    intro w
    rcases w.2 with ⟨g, hgw, hga, hgD⟩
    have hb0 : (b : ℂ) ≠ 0 := fun h => h0U (h ▸ b.2)
    have hh_an : AnalyticAt ℂ (fun q => g q / q) (b : ℂ) := hga.div analyticAt_id hb0
    obtain ⟨f, hfa, hfd⟩ := exists_analyticAt_deriv_eq hh_an
    have hef : euler f =ᶠ[𝓝 (b : ℂ)] g := by
      filter_upwards [hfd, isOpen_ne.mem_nhds hb0] with q hq hq0
      simp only [euler, hq]
      exact mul_div_cancel₀ (g q) hq0
    have hf_mem : (f : Germ (𝓝 (b : ℂ)) ℂ) ∈ V := by
      refine ⟨f, rfl, hfa, ?_⟩
      rw [eulerOp_shiftCoeff]
      exact (eulerOp_eventuallyEq a hef).trans hgD
    refine ⟨⟨(f : Germ (𝓝 (b : ℂ)) ℂ), hf_mem⟩, Subtype.ext ?_⟩
    rw [hπ_apply ⟨_, hf_mem⟩ f rfl, ← hgw, Germ.coe_eq]
    exact hef
  have hι_eq : ∀ (g : FundamentalGroup U b) (c : ℂ), ρ g (ι c) = ι c := by
    intro g c
    induction g using Quotient.inductionOn with
    | h γ =>
      have h1 := monodromyRep_isMonodromyRep (shiftCoeff a) hU h0U (analyticOnNhd_shiftCoeff ha) b γ (ι c)
      have h2 : AnalyticContinuation γ (eulerOp (shiftCoeff a)) (ι c).1 (ι c).1 := by
        refine ⟨fun _ _ => c, rfl, rfl, fun t => ⟨analyticAt_const, ?_⟩,
          fun _ => Eventually.of_forall fun _ => .rfl⟩
        rw [eulerOp_shiftCoeff]
        have he : euler (fun _ => c) = (fun _ => 0) := by funext z; simp [euler]
        exact Eventually.of_forall fun q => by simp [Function.comp_apply, he, eulerOp_zero]
      exact Subtype.ext (analyticContinuation_unique h1 h2)
  have hπ_eq : ∀ (g : FundamentalGroup U b) (v : V), π (ρ g v) = ρ₀ g (π v) := by
    intro g v
    induction g using Quotient.inductionOn with
    | h γ =>
      have h1 := monodromyRep_isMonodromyRep (shiftCoeff a) hU h0U (analyticOnNhd_shiftCoeff ha) b γ v
      rcases h1 with ⟨F, hF0, hF1, hFa, hFc⟩
      have h2 : AnalyticContinuation γ (eulerOp a) (π v).1 (π (ρ (Path.Homotopic.Quotient.mk γ) v)).1 := by
        refine ⟨fun t => euler (F t), (hπ_apply v (F 0) hF0).symm,
          (hπ_apply _ (F 1) hF1).symm, fun t => ⟨analyticAt_euler (hFa t).1, ?_⟩, ?_⟩
        · simpa [eulerOp_shiftCoeff] using (hFa t).2
        · intro t
          filter_upwards [hFc t] with s hs using euler_eventuallyEq hs
      have h3 := monodromyRep_isMonodromyRep a hU h0U ha b γ (π v)
      exact Subtype.ext (analyticContinuation_unique h2 h3)
  exact ⟨ι, π, fun _ => rfl, hπ_apply, hι_inj, hker, hsurj, hι_eq, hπ_eq⟩

-- Section 5: Regular-singular counterexample (∂ vs ∂ - 1)

lemma hasOnlyRegularSingularities_const (c : ℂ) :
    HasOnlyRegularSingularities (fun _ : Fin 1 => (fun _ : ℂ => c)) := by
  refine ⟨fun _ => ⟨fun _ => c, analyticAt_const, .rfl⟩,
    fun _ => ⟨fun _ => c, analyticAt_const, .rfl⟩,
    fun q₀ _ i => ⟨fun q => (q - q₀) ^ (1 - i.val) * c,
      ((analyticAt_id.sub analyticAt_const).pow _).mul analyticAt_const, .rfl⟩⟩

lemma trivial_monodromy_of_global {n : ℕ} (a : Fin n → Fn) {U : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ) ∉ U) (ha : ∀ i, AnalyticOnNhd ℂ (a i) U)
    (b : U) (hglob : ∀ v : solSubmodule a (b : ℂ),
      ∃ F : Fn, AnalyticOnNhd ℂ F U ∧ (∀ z ∈ U, eulerOp a F z = 0) ∧
        (F : Germ (𝓝 (b : ℂ)) ℂ) = v.1) :
    monodromyRep a hU h0U ha b = 1 := by
  ext g v
  induction g using Quotient.inductionOn with
  | h γ =>
    obtain ⟨F, hF_an, hF_sol, hFv⟩ := hglob v
    have h1 := monodromyRep_isMonodromyRep a hU h0U ha b γ v
    have h2 : AnalyticContinuation γ (eulerOp a) v.1 v.1 := by
      refine ⟨fun _ => F, hFv, hFv, fun t => ⟨hF_an _ (γ t).2, ?_⟩,
        fun _ => Eventually.of_forall fun _ => .rfl⟩
      filter_upwards [hU.mem_nhds (γ t).2] with z hz using hF_sol z hz
    exact analyticContinuation_unique h1 h2

lemma const_of_euler_zero_at_one {f : Fn} (hfa : AnalyticAt ℂ f 1) (he0 : euler f =ᶠ[𝓝 1] 0) :
    f =ᶠ[𝓝 1] (fun _ => f 1) := by
  obtain ⟨r₁, hr₁, hB₁⟩ := Metric.eventually_nhds_iff_ball.mp hfa.eventually_analyticAt
  obtain ⟨r₂, hr₂, hB₂⟩ := Metric.eventually_nhds_iff_ball.mp he0
  let r := min (min r₁ r₂) (1 : ℝ)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) zero_lt_one
  filter_upwards [Metric.ball_mem_nhds (1 : ℂ) hr] with z hz
  apply (convex_ball (1 : ℂ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
  · exact fun w hw => (hB₁ w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw)).differentiableAt.differentiableWithinAt
  · intro w hw
    have hw0 : w ≠ 0 := by
      intro hwz; subst hwz
      have : dist (0 : ℂ) (1 : ℂ) < 1 := lt_of_lt_of_le hw (min_le_right _ _)
      simp [dist_eq_norm] at this
    have hwe : w * deriv f w = 0 :=
      hB₂ w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw)
    have hdw : deriv f w = 0 := (mul_eq_zero.mp hwe).resolve_left hw0
    have hfderiv : fderiv ℂ f w = 0 := by
      have := (hB₁ w (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw)).differentiableAt.hasDerivAt.hasFDerivAt.fderiv
      rw [this, hdw]; simp
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, hfderiv]
  · exact hz
  · exact Metric.mem_ball_self hr

lemma counterexample :
    let U₀ : Set ℂ := { q : ℂ | q ≠ 0 }
    let b₀ : U₀ := ⟨1, one_ne_zero⟩
    ∃ (a₁ a₂ : Fin 1 → Fn),
      (∀ i, AnalyticOnNhd ℂ (a₁ i) U₀) ∧
      (∀ i, AnalyticOnNhd ℂ (a₂ i) U₀) ∧
      HasOnlyRegularSingularities a₁ ∧
      HasOnlyRegularSingularities (shiftCoeff a₁) ∧
      HasOnlyRegularSingularities a₂ ∧
      HasOnlyRegularSingularities (shiftCoeff a₂) ∧
      ∃ (V₁ V₂ W₁ W₂ : Submodule ℂ (Germ (𝓝 (1 : ℂ)) ℂ))
        (ρ₁ : FundamentalGroup U₀ b₀ →* (V₁ ≃ₗ[ℂ] V₁))
        (ρ₂ : FundamentalGroup U₀ b₀ →* (V₂ ≃ₗ[ℂ] V₂))
        (τ₁ : FundamentalGroup U₀ b₀ →* (W₁ ≃ₗ[ℂ] W₁))
        (τ₂ : FundamentalGroup U₀ b₀ →* (W₂ ≃ₗ[ℂ] W₂)),
        (V₁ : Set _) = SolGermSet (eulerOp a₁) 1 ∧
        (V₂ : Set _) = SolGermSet (eulerOp a₂) 1 ∧
        (W₁ : Set _) = SolGermSet (eulerOp a₁ ∘ euler) 1 ∧
        (W₂ : Set _) = SolGermSet (eulerOp a₂ ∘ euler) 1 ∧
        IsMonodromyRep b₀ (eulerOp a₁) V₁ ρ₁ ∧
        IsMonodromyRep b₀ (eulerOp a₂) V₂ ρ₂ ∧
        IsMonodromyRep b₀ (eulerOp a₁ ∘ euler) W₁ τ₁ ∧
        IsMonodromyRep b₀ (eulerOp a₂ ∘ euler) W₂ τ₂ ∧
        (∃ e : V₁ ≃ₗ[ℂ] V₂,
          ∀ (g : FundamentalGroup U₀ b₀) (v : V₁), e (ρ₁ g v) = ρ₂ g (e v)) ∧
        ¬ ∃ e : W₁ ≃ₗ[ℂ] W₂,
          ∀ (g : FundamentalGroup U₀ b₀) (w : W₁), e (τ₁ g w) = τ₂ g (e w) := by
  intro U₀ b₀
  have hU₀ : IsOpen U₀ := isOpen_ne
  have h0U₀ : (0 : ℂ) ∉ U₀ := fun h => h rfl
  let a₁ : Fin 1 → Fn := fun _ _ => 0
  let a₂ : Fin 1 → Fn := fun _ _ => 1
  have ha₁ : ∀ i, AnalyticOnNhd ℂ (a₁ i) U₀ := fun _ _ _ => analyticAt_const
  have ha₂ : ∀ i, AnalyticOnNhd ℂ (a₂ i) U₀ := fun _ _ _ => analyticAt_const
  have hreg₁ : HasOnlyRegularSingularities a₁ := hasOnlyRegularSingularities_const 0
  have hreg₂ : HasOnlyRegularSingularities a₂ := hasOnlyRegularSingularities_const 1
  refine ⟨a₁, a₂, ha₁, ha₂, hreg₁, (hasOnlyRegularSingularities_shiftCoeff a₁).mpr hreg₁,
    hreg₂, (hasOnlyRegularSingularities_shiftCoeff a₂).mpr hreg₂, ?_⟩
  let V₁ := solSubmodule a₁ 1
  let V₂ := solSubmodule a₂ 1
  let W₁ := solSubmodule (shiftCoeff a₁) 1
  let W₂ := solSubmodule (shiftCoeff a₂) 1
  let ρ₁ := monodromyRep a₁ hU₀ h0U₀ ha₁ b₀
  let ρ₂ := monodromyRep a₂ hU₀ h0U₀ ha₂ b₀
  let τ₁ := monodromyRep (shiftCoeff a₁) hU₀ h0U₀ (analyticOnNhd_shiftCoeff ha₁) b₀
  let τ₂ := monodromyRep (shiftCoeff a₂) hU₀ h0U₀ (analyticOnNhd_shiftCoeff ha₂) b₀
  refine ⟨V₁, V₂, W₁, W₂, ρ₁, ρ₂, τ₁, τ₂, rfl, rfl,
    by simp [W₁, solSubmodule, eulerOp_shiftCoeff],
    by simp [W₂, solSubmodule, eulerOp_shiftCoeff],
    monodromyRep_isMonodromyRep a₁ hU₀ h0U₀ ha₁ b₀,
    monodromyRep_isMonodromyRep a₂ hU₀ h0U₀ ha₂ b₀,
    by simpa [eulerOp_shiftCoeff] using
      monodromyRep_isMonodromyRep (shiftCoeff a₁) hU₀ h0U₀ (analyticOnNhd_shiftCoeff ha₁) b₀,
    by simpa [eulerOp_shiftCoeff] using
      monodromyRep_isMonodromyRep (shiftCoeff a₂) hU₀ h0U₀ (analyticOnNhd_shiftCoeff ha₂) b₀,
    ?_, ?_⟩
  · have hρ₁ : ρ₁ = 1 := by
      apply trivial_monodromy_of_global
      intro v
      rcases v.2 with ⟨f, hfv, hfa, hfD⟩
      have he0 : euler f =ᶠ[𝓝 1] 0 := by
        filter_upwards [hfD] with q hq
        simpa [eulerOp, a₁] using hq
      refine ⟨fun _ => f 1, fun _ _ => analyticAt_const, fun q _ => by simp [eulerOp, a₁, euler], ?_⟩
      rw [← hfv, Germ.coe_eq]
      exact (const_of_euler_zero_at_one hfa he0).symm
    have hρ₂ : ρ₂ = 1 := by
      apply trivial_monodromy_of_global
      intro v
      rcases v.2 with ⟨f, hfv, hfa, hfD⟩
      have hdiv_an : AnalyticAt ℂ (fun q => f q / q) 1 := hfa.div analyticAt_id one_ne_zero
      have hdiv_e0 : euler (fun q => f q / q) =ᶠ[𝓝 1] 0 := by
        filter_upwards [hfa.eventually_analyticAt, hfD, isOpen_ne.mem_nhds one_ne_zero] with q hqa hqD hq0
        have hqeq : q * deriv f q = f q := by
          have : q * deriv f q - 1 * f q = 0 := by simpa [eulerOp, a₂, euler] using hqD
          linear_combination this
        have hd : deriv (fun z => f z / z) q = (deriv f q * q - f q) / q ^ 2 := by
          have h1 : HasDerivAt (fun z => f z / z) ((deriv f q * q - f q * 1) / q ^ 2) q :=
            hqa.differentiableAt.hasDerivAt.div (hasDerivAt_id' q) hq0
          simpa using h1.deriv
        change q * deriv (fun z => f z / z) q = 0
        rw [hd]
        field_simp [hq0]
        linear_combination hqeq
      have hdiv_c := const_of_euler_zero_at_one hdiv_an hdiv_e0
      refine ⟨fun q => f 1 * q, fun _ _ => analyticAt_const.mul analyticAt_id,
        fun q _ => by simp [eulerOp, a₂, euler]; ring, ?_⟩
      rw [← hfv, Germ.coe_eq]
      filter_upwards [hdiv_c, isOpen_ne.mem_nhds one_ne_zero] with q hq hq0
      simp only [div_one] at hq
      rw [← hq, div_mul_cancel₀ _ hq0]
    have hdim1 : Module.finrank ℂ V₁ = 1 := finrank_solSubmodule a₁ hU₀ h0U₀ ha₁ one_ne_zero
    have hdim2 : Module.finrank ℂ V₂ = 1 := finrank_solSubmodule a₂ hU₀ h0U₀ ha₂ one_ne_zero
    have : FiniteDimensional ℂ V₁ := Module.finite_of_finrank_pos (by omega)
    have : FiniteDimensional ℂ V₂ := Module.finite_of_finrank_pos (by omega)
    let e : V₁ ≃ₗ[ℂ] V₂ := LinearEquiv.ofFinrankEq V₁ V₂ (hdim1.trans hdim2.symm)
    refine ⟨e, fun g v => ?_⟩
    rw [hρ₁, hρ₂]
    simp
  · have hτ₂ : τ₂ = 1 := by
      apply trivial_monodromy_of_global
      intro w
      rcases w.2 with ⟨f, hfw, hfa, hfD⟩
      have hef_an : AnalyticAt ℂ (euler f) 1 := analyticAt_euler hfa
      have hef_D : eulerOp a₂ (euler f) =ᶠ[𝓝 1] 0 := by
        simpa [eulerOp_shiftCoeff] using hfD
      have hdiv_an : AnalyticAt ℂ (fun q => euler f q / q) 1 := hef_an.div analyticAt_id one_ne_zero
      have hdiv_e0 : euler (fun q => euler f q / q) =ᶠ[𝓝 1] 0 := by
        filter_upwards [hef_an.eventually_analyticAt, hef_D, isOpen_ne.mem_nhds one_ne_zero] with q hqa hqD hq0
        have hqeq : q * deriv (euler f) q = euler f q := by
          have : q * deriv (euler f) q - 1 * euler f q = 0 := by simpa [eulerOp, a₂, euler] using hqD
          linear_combination this
        have hd : deriv (fun z => euler f z / z) q = (deriv (euler f) q * q - euler f q) / q ^ 2 := by
          have h1 : HasDerivAt (fun z => euler f z / z) ((deriv (euler f) q * q - euler f q * 1) / q ^ 2) q :=
            hqa.differentiableAt.hasDerivAt.div (hasDerivAt_id' q) hq0
          simpa using h1.deriv
        change q * deriv (fun z => euler f z / z) q = 0
        rw [hd]
        field_simp [hq0]
        linear_combination hqeq
      have hdiv_c := const_of_euler_zero_at_one hdiv_an hdiv_e0
      let c₁ := euler f 1
      have hef_lin : euler f =ᶠ[𝓝 1] (fun q => c₁ * q) := by
        filter_upwards [hdiv_c, isOpen_ne.mem_nhds one_ne_zero] with q hq hq0
        simp only [div_one] at hq
        rw [show c₁ = euler f 1 from rfl, ← hq, div_mul_cancel₀ _ hq0]
      let g : Fn := fun q => f q - c₁ * q
      have hg_an : AnalyticAt ℂ g 1 := hfa.sub (analyticAt_const.mul analyticAt_id)
      have hg_e0 : euler g =ᶠ[𝓝 1] 0 := by
        filter_upwards [hfa.eventually_analyticAt, hef_lin] with q hqa hqe
        have hd : deriv g q = deriv f q - c₁ := by
          have h1 : HasDerivAt g (deriv f q - c₁) q := by
            have hlin : HasDerivAt (fun z => c₁ * z) c₁ q := by
              simpa using (hasDerivAt_id q).const_mul c₁
            exact hqa.differentiableAt.hasDerivAt.sub hlin
          exact h1.deriv
        simp only [euler, hd, Pi.zero_apply]
        have hqeq : q * deriv f q = c₁ * q := hqe
        linear_combination hqeq
      have hg_c := const_of_euler_zero_at_one hg_an hg_e0
      refine ⟨fun q => g 1 + c₁ * q,
        fun _ _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id),
        fun q _ => by
          rw [eulerOp_shiftCoeff]
          have he : euler (fun z => g 1 + c₁ * z) = fun z => c₁ * z := by
            funext z
            simp [euler, mul_comm]
          simp [Function.comp_apply, he, eulerOp, a₂, euler]
          ring,
        ?_⟩
      rw [← hfw, Germ.coe_eq]
      filter_upwards [hg_c] with q hq
      have : f q - c₁ * q = g 1 := hq
      linear_combination -this
    let γ₀ : Path b₀ b₀ :=
      { toFun := fun t => ⟨exp (2 * Real.pi * I * (t : ℂ)), exp_ne_zero _⟩
        continuous_toFun := Continuous.subtype_mk
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_subtype_val))) _
        source' := by apply Subtype.ext; simp [b₀]
        target' := by apply Subtype.ext; simp [b₀, exp_two_pi_mul_I] }
    have hlog_slit : (1 : ℂ) ∈ slitPlane := Or.inl zero_lt_one
    have hlog_an : AnalyticAt ℂ Complex.log 1 := by
      have hdiff : DifferentiableOn ℂ Complex.log slitPlane :=
        fun z hz => (Complex.hasDerivAt_log hz).differentiableAt.differentiableWithinAt
      exact (hdiff.analyticOnNhd isOpen_slitPlane) 1 hlog_slit
    have hlog_sol : eulerOp (shiftCoeff a₁) Complex.log =ᶠ[𝓝 1] 0 := by
      have he : euler Complex.log =ᶠ[𝓝 1] (fun _ => 1) := by
        filter_upwards [isOpen_slitPlane.mem_nhds hlog_slit, isOpen_ne.mem_nhds one_ne_zero] with z hz hz0
        simp [euler, (Complex.hasDerivAt_log hz).deriv, mul_inv_cancel₀ hz0]
      rw [eulerOp_shiftCoeff]
      have he2 : euler (euler Complex.log) =ᶠ[𝓝 1] 0 := by
        filter_upwards [euler_eventuallyEq he] with z hz
        rw [hz]; simp [euler]
      filter_upwards [he2] with z hz
      simpa [eulerOp, a₁] using hz
    let w_log : W₁ := ⟨((Complex.log : Fn) : Germ (𝓝 (1 : ℂ)) ℂ), ⟨Complex.log, rfl, hlog_an, hlog_sol⟩⟩
    let F : unitInterval → Fn :=
      fun t q => 2 * Real.pi * I * (t : ℂ) + Complex.log (q * exp (-(2 * Real.pi * I * (t : ℂ))))
    have hF_ac : AnalyticContinuation γ₀ (eulerOp (shiftCoeff a₁))
        w_log.1 ((fun q => 2 * Real.pi * I + Complex.log q) : Germ (𝓝 (1 : ℂ)) ℂ) := by
      refine ⟨F, ?_, ?_, ?_, ?_⟩
      · change (F 0 : Germ (𝓝 (1 : ℂ)) ℂ) = ((Complex.log : Fn) : Germ (𝓝 (1 : ℂ)) ℂ)
        rw [Germ.coe_eq]; exact Eventually.of_forall fun q => by simp [F]
      · rw [Germ.coe_eq]
        exact Eventually.of_forall fun q => by
          have hexp : exp (-(2 * Real.pi * I)) = 1 := by
            rw [exp_neg, exp_two_pi_mul_I, inv_one]
          simp [F, hexp]
      · intro t
        let α : ℂ := exp (-(2 * Real.pi * I * (t : ℂ)))
        have hmul1 : (γ₀ t : ℂ) * α = 1 := by
          simp only [γ₀, α, Path.coe_mk_mk, ← exp_add, add_neg_cancel, exp_zero]
        have hFt_an : AnalyticAt ℂ (F t) (γ₀ t : ℂ) := by
          have hcomp : AnalyticAt ℂ (fun q => Complex.log (q * α)) (γ₀ t : ℂ) := by
            have h1 : AnalyticAt ℂ (fun q => q * α) (γ₀ t : ℂ) := analyticAt_id.mul analyticAt_const
            have h2 : AnalyticAt ℂ Complex.log ((fun q => q * α) (γ₀ t : ℂ)) := by
              dsimp only; rw [hmul1]; exact hlog_an
            exact AnalyticAt.comp (f := fun q => q * α) (g := Complex.log) h2 h1
          exact analyticAt_const.add hcomp
        refine ⟨hFt_an, ?_⟩
        have hmem_slit : ∀ᶠ q in 𝓝 (γ₀ t : ℂ), q * α ∈ slitPlane := by
          have hcont : ContinuousAt (fun q : ℂ => q * α) (γ₀ t : ℂ) :=
            continuousAt_id.mul continuousAt_const
          exact hcont.eventually (by dsimp only; rw [hmul1]; exact isOpen_slitPlane.mem_nhds hlog_slit)
        have he : euler (F t) =ᶠ[𝓝 (γ₀ t : ℂ)] (fun _ => 1) := by
          filter_upwards [hmem_slit, isOpen_ne.mem_nhds (γ₀ t).2] with q hqs hq0
          have hd1 : HasDerivAt (fun z => z * α) α q := by simpa using (hasDerivAt_id q).mul_const α
          have hd2 : HasDerivAt (fun z => Complex.log (z * α)) ((q * α)⁻¹ * α) q := by
            simpa [Function.comp_def] using (Complex.hasDerivAt_log hqs).comp q hd1
          have hd3 : HasDerivAt (F t) ((q * α)⁻¹ * α) q := by
            simpa [F, α] using hd2.const_add (2 * Real.pi * I * (t : ℂ))
          have hα0 : α ≠ 0 := exp_ne_zero _
          simp only [euler, hd3.deriv]
          field_simp [hq0, hα0]
        rw [eulerOp_shiftCoeff]
        have he2 : euler (euler (F t)) =ᶠ[𝓝 (γ₀ t : ℂ)] 0 := by
          filter_upwards [euler_eventuallyEq he] with z hz
          rw [hz]; simp [euler]
        filter_upwards [he2] with z hz
        simpa [eulerOp, a₁] using hz
      · intro t
        have hnear : ∀ᶠ s : unitInterval in 𝓝 t, |(s : ℝ) - (t : ℝ)| < 1 / 4 := by
          have hcont : ContinuousAt (fun s : unitInterval => |(s : ℝ) - (t : ℝ)|) t :=
            (continuous_subtype_val.sub continuous_const).abs.continuousAt
          exact hcont.eventually (by
            have : |(t : ℝ) - (t : ℝ)| < 1 / 4 := by norm_num
            exact Iio_mem_nhds this)
        filter_upwards [hnear] with s hs
        let αs : ℂ := exp (-(2 * Real.pi * I * (s : ℂ)))
        let αt : ℂ := exp (-(2 * Real.pi * I * (t : ℂ)))
        have hst_slit : (γ₀ s : ℂ) * αt ∈ slitPlane := by
          have heq : (γ₀ s : ℂ) * αt = exp (2 * Real.pi * I * ((s : ℂ) - (t : ℂ))) := by
            simp only [γ₀, αt, Path.coe_mk_mk, ← exp_add]; congr 1; ring
          rw [heq]
          left
          rw [show (2 * Real.pi * I * ((s : ℂ) - (t : ℂ))) =
              ((2 * Real.pi * ((s : ℝ) - (t : ℝ)) : ℝ) : ℂ) * I by push_cast; ring]
          rw [exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero]
          have hpi : 0 < Real.pi := Real.pi_pos
          have habs : |2 * Real.pi * ((s : ℝ) - (t : ℝ))| < Real.pi / 2 := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            nlinarith
          have hlt := abs_lt.mp habs
          exact Real.cos_pos_of_mem_Ioo ⟨hlt.1, hlt.2⟩
        have hss_slit : (γ₀ s : ℂ) * αs ∈ slitPlane := by
          have : (γ₀ s : ℂ) * αs = 1 := by
            simp only [γ₀, αs, Path.coe_mk_mk, ← exp_add, add_neg_cancel, exp_zero]
          rw [this]; exact hlog_slit
        have hlog_on : AnalyticOnNhd ℂ Complex.log slitPlane :=
          DifferentiableOn.analyticOnNhd
            (fun z hz => (Complex.hasDerivAt_log hz).differentiableAt.differentiableWithinAt)
            isOpen_slitPlane
        have hdiff_an : AnalyticAt ℂ (fun q => F s q - F t q) (γ₀ s : ℂ) := by
          have hs_an : AnalyticAt ℂ (F s) (γ₀ s : ℂ) := by
            have h1 : AnalyticAt ℂ (fun q => q * αs) (γ₀ s : ℂ) := analyticAt_id.mul analyticAt_const
            have h2 : AnalyticAt ℂ Complex.log ((fun q => q * αs) (γ₀ s : ℂ)) := hlog_on _ hss_slit
            exact analyticAt_const.add (AnalyticAt.comp (f := fun q => q * αs) (g := Complex.log) h2 h1)
          have ht_an : AnalyticAt ℂ (F t) (γ₀ s : ℂ) := by
            have h1 : AnalyticAt ℂ (fun q => q * αt) (γ₀ s : ℂ) := analyticAt_id.mul analyticAt_const
            have h2 : AnalyticAt ℂ Complex.log ((fun q => q * αt) (γ₀ s : ℂ)) := hlog_on _ hst_slit
            exact analyticAt_const.add (AnalyticAt.comp (f := fun q => q * αt) (g := Complex.log) h2 h1)
          exact hs_an.sub ht_an
        have hval0 : F s (γ₀ s : ℂ) - F t (γ₀ s : ℂ) = 0 := by
          have h1 : (γ₀ s : ℂ) * αs = 1 := by
            simp only [γ₀, αs, Path.coe_mk_mk, ← exp_add, add_neg_cancel, exp_zero]
          have h2 : (γ₀ s : ℂ) * αt = exp (2 * Real.pi * I * ((s : ℂ) - (t : ℂ))) := by
            simp only [γ₀, αt, Path.coe_mk_mk, ← exp_add]; congr 1; ring
          simp only [F, ← show αs = exp (-(2 * Real.pi * I * (s : ℂ))) from rfl,
            ← show αt = exp (-(2 * Real.pi * I * (t : ℂ))) from rfl, h1, h2, Complex.log_one, add_zero]
          have him : (2 * Real.pi * I * ((s : ℂ) - (t : ℂ))).im = 2 * Real.pi * ((s : ℝ) - (t : ℝ)) := by
            rw [show (2 * Real.pi * I * ((s : ℂ) - (t : ℂ))) =
                ((2 * Real.pi * ((s : ℝ) - (t : ℝ)) : ℝ) : ℂ) * I by push_cast; ring]
            simp
          have hpi : 0 < Real.pi := Real.pi_pos
          have hlt := abs_lt.mp hs
          rw [Complex.log_exp (by rw [him]; nlinarith) (by rw [him]; nlinarith)]
          ring
        have hderiv0 : ∀ᶠ q in 𝓝 (γ₀ s : ℂ), deriv (fun z => F s z - F t z) q = 0 := by
          have hms : ∀ᶠ q in 𝓝 (γ₀ s : ℂ), q * αs ∈ slitPlane :=
            (continuousAt_id.mul continuousAt_const).eventually (isOpen_slitPlane.mem_nhds hss_slit)
          have hmt : ∀ᶠ q in 𝓝 (γ₀ s : ℂ), q * αt ∈ slitPlane :=
            (continuousAt_id.mul continuousAt_const).eventually (isOpen_slitPlane.mem_nhds hst_slit)
          filter_upwards [hms, hmt, isOpen_ne.mem_nhds (γ₀ s).2] with q hqs hqt hq0
          have hds : HasDerivAt (F s) q⁻¹ q := by
            have hd1 : HasDerivAt (fun z => z * αs) αs q := by simpa using (hasDerivAt_id q).mul_const αs
            have hd2 : HasDerivAt (F s) ((q * αs)⁻¹ * αs) q := by
              simpa [F, αs, Function.comp_def] using
                ((Complex.hasDerivAt_log hqs).comp q hd1).const_add (2 * Real.pi * I * (s : ℂ))
            have hαs0 : αs ≠ 0 := exp_ne_zero _
            have hval : (q * αs)⁻¹ * αs = q⁻¹ := by
              rw [mul_inv, mul_assoc, inv_mul_cancel₀ hαs0, mul_one]
            rwa [hval] at hd2
          have hdt : HasDerivAt (F t) q⁻¹ q := by
            have hd1 : HasDerivAt (fun z => z * αt) αt q := by simpa using (hasDerivAt_id q).mul_const αt
            have hd2 : HasDerivAt (F t) ((q * αt)⁻¹ * αt) q := by
              simpa [F, αt, Function.comp_def] using
                ((Complex.hasDerivAt_log hqt).comp q hd1).const_add (2 * Real.pi * I * (t : ℂ))
            have hαt0 : αt ≠ 0 := exp_ne_zero _
            have hval : (q * αt)⁻¹ * αt = q⁻¹ := by
              rw [mul_inv, mul_assoc, inv_mul_cancel₀ hαt0, mul_one]
            rwa [hval] at hd2
          have hsub : HasDerivAt (fun z => F s z - F t z) (q⁻¹ - q⁻¹) q := hds.sub hdt
          simpa using hsub.deriv
        obtain ⟨r₁, hr₁, hB₁⟩ := Metric.eventually_nhds_iff_ball.mp hdiff_an.eventually_analyticAt
        obtain ⟨r₂, hr₂, hB₂⟩ := Metric.eventually_nhds_iff_ball.mp hderiv0
        let r := min r₁ r₂
        have hr : 0 < r := lt_min hr₁ hr₂
        filter_upwards [Metric.ball_mem_nhds (γ₀ s : ℂ) hr] with q hq
        have hconst : F s q - F t q = F s (γ₀ s : ℂ) - F t (γ₀ s : ℂ) := by
          apply (convex_ball (γ₀ s : ℂ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
            (f := fun z => F s z - F t z)
          · exact fun w hw => (hB₁ w (Metric.ball_subset_ball (min_le_left _ _) hw)).differentiableAt.differentiableWithinAt
          · intro w hw
            have hdw : deriv (fun z => F s z - F t z) w = 0 :=
              hB₂ w (Metric.ball_subset_ball (min_le_right _ _) hw)
            have hfderiv : fderiv ℂ (fun z => F s z - F t z) w = 0 := by
              have := (hB₁ w (Metric.ball_subset_ball (min_le_left _ _) hw)).differentiableAt.hasDerivAt.hasFDerivAt.fderiv
              rw [this, hdw]; simp
            rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, hfderiv]
          · exact hq
          · exact Metric.mem_ball_self hr
        exact sub_eq_zero.mp (hconst.trans hval0)
    have hτ₁_ne : τ₁ (Path.Homotopic.Quotient.mk γ₀) w_log ≠ w_log := by
      intro heq
      have hspec := monodromyRep_isMonodromyRep (shiftCoeff a₁) hU₀ h0U₀ (analyticOnNhd_shiftCoeff ha₁) b₀ γ₀ w_log
      have huniq := analyticContinuation_unique hspec hF_ac
      rw [heq] at huniq
      have hev : Complex.log =ᶠ[𝓝 1] (fun q => 2 * Real.pi * I + Complex.log q) :=
        Germ.coe_eq.mp huniq
      have h1 := hev.eq_of_nhds
      simp only [Complex.log_one, add_zero] at h1
      have hne : (2 * Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, I_ne_zero]
      exact hne h1.symm
    rintro ⟨e, he⟩
    have h1 := he (Path.Homotopic.Quotient.mk γ₀) w_log
    rw [hτ₂, MonoidHom.one_apply] at h1
    exact hτ₁_ne (e.injective h1)

theorem main_proof :
    (∀ (n : ℕ) (a : Fin n → Fn),
      eulerOp (shiftCoeff a) = eulerOp a ∘ euler ∧
      (HasOnlyRegularSingularities (shiftCoeff a) ↔ HasOnlyRegularSingularities a)) ∧
    (∀ (n : ℕ) (a : Fin n → Fn) (U : Set ℂ) (_ : IsOpen U) (_ : (0 : ℂ) ∉ U)
      (_ : ∀ i : Fin n, AnalyticOnNhd ℂ (a i) U) (b : U),
      ∃ (V₀ V : Submodule ℂ (Germ (𝓝 (b : ℂ)) ℂ)),
        (V₀ : Set _) = SolGermSet (eulerOp a) b ∧
        (V : Set _) = SolGermSet (eulerOp a ∘ euler) b ∧
        Module.finrank ℂ V₀ = n ∧
        Module.finrank ℂ V = n + 1 ∧
        ∃ (ρ₀ : FundamentalGroup U b →* (V₀ ≃ₗ[ℂ] V₀))
          (ρ : FundamentalGroup U b →* (V ≃ₗ[ℂ] V)),
          (∀ ρ₀', IsMonodromyRep b (eulerOp a) V₀ ρ₀' ↔ ρ₀' = ρ₀) ∧
          (∀ ρ', IsMonodromyRep b (eulerOp a ∘ euler) V ρ' ↔ ρ' = ρ) ∧
          ∃ (ι : ℂ →ₗ[ℂ] V) (π : V →ₗ[ℂ] V₀),
            (∀ c : ℂ, (ι c).1 = ((fun _ => c : Fn) : Germ (𝓝 (b : ℂ)) ℂ)) ∧
            (∀ (v : V) (f : Fn), (f : Germ (𝓝 (b : ℂ)) ℂ) = v.1 →
              (π v).1 = (euler f : Germ (𝓝 (b : ℂ)) ℂ)) ∧
            Function.Injective ι ∧
            LinearMap.ker π = LinearMap.range ι ∧
            Function.Surjective π ∧
            (∀ (g : FundamentalGroup U b) (c : ℂ), ρ g (ι c) = ι c) ∧
            (∀ (g : FundamentalGroup U b) (v : V), π (ρ g v) = ρ₀ g (π v))) ∧
    (let U₀ : Set ℂ := { q : ℂ | q ≠ 0 }
     let b₀ : U₀ := ⟨1, one_ne_zero⟩
     ∃ (a₁ a₂ : Fin 1 → Fn),
       (∀ i, AnalyticOnNhd ℂ (a₁ i) U₀) ∧
       (∀ i, AnalyticOnNhd ℂ (a₂ i) U₀) ∧
       HasOnlyRegularSingularities a₁ ∧
       HasOnlyRegularSingularities (shiftCoeff a₁) ∧
       HasOnlyRegularSingularities a₂ ∧
       HasOnlyRegularSingularities (shiftCoeff a₂) ∧
       ∃ (V₁ V₂ W₁ W₂ : Submodule ℂ (Germ (𝓝 (1 : ℂ)) ℂ))
         (ρ₁ : FundamentalGroup U₀ b₀ →* (V₁ ≃ₗ[ℂ] V₁))
         (ρ₂ : FundamentalGroup U₀ b₀ →* (V₂ ≃ₗ[ℂ] V₂))
         (τ₁ : FundamentalGroup U₀ b₀ →* (W₁ ≃ₗ[ℂ] W₁))
         (τ₂ : FundamentalGroup U₀ b₀ →* (W₂ ≃ₗ[ℂ] W₂)),
         (V₁ : Set _) = SolGermSet (eulerOp a₁) 1 ∧
         (V₂ : Set _) = SolGermSet (eulerOp a₂) 1 ∧
         (W₁ : Set _) = SolGermSet (eulerOp a₁ ∘ euler) 1 ∧
         (W₂ : Set _) = SolGermSet (eulerOp a₂ ∘ euler) 1 ∧
         IsMonodromyRep b₀ (eulerOp a₁) V₁ ρ₁ ∧
         IsMonodromyRep b₀ (eulerOp a₂) V₂ ρ₂ ∧
         IsMonodromyRep b₀ (eulerOp a₁ ∘ euler) W₁ τ₁ ∧
         IsMonodromyRep b₀ (eulerOp a₂ ∘ euler) W₂ τ₂ ∧
         (∃ e : V₁ ≃ₗ[ℂ] V₂,
           ∀ (g : FundamentalGroup U₀ b₀) (v : V₁), e (ρ₁ g v) = ρ₂ g (e v)) ∧
         ¬ ∃ e : W₁ ≃ₗ[ℂ] W₂,
           ∀ (g : FundamentalGroup U₀ b₀) (w : W₁), e (τ₁ g w) = τ₂ g (e w)) := by
  refine ⟨fun n a => ⟨eulerOp_shiftCoeff a, hasOnlyRegularSingularities_shiftCoeff a⟩, ?_, counterexample⟩
  intro n a U hU h0U ha b
  have hshift := analyticOnNhd_shiftCoeff ha
  refine ⟨solSubmodule a b, solSubmodule (shiftCoeff a) b, rfl,
    by simp [solSubmodule, eulerOp_shiftCoeff],
    finrank_solSubmodule a hU h0U ha b.2,
    finrank_solSubmodule (shiftCoeff a) hU h0U hshift b.2,
    monodromyRep a hU h0U ha b,
    monodromyRep (shiftCoeff a) hU h0U hshift b,
    isMonodromyRep_iff_eq a hU h0U ha b,
    by simpa [eulerOp_shiftCoeff] using isMonodromyRep_iff_eq (shiftCoeff a) hU h0U hshift b,
    exact_sequence_and_equivariance a hU h0U ha b⟩

end
end OMA.P_mo_78862_c3

theorem OMA.solution : type_of% @OMA.S_mo_78862_c3.main :=
  OMA.P_mo_78862_c3.main_proof
