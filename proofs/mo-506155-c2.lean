import OMAStatements.S_mo_506155_c2
import Mathlib

-- Credit: @bigdegenenergy
open Set Filter Topology OMA.S_mo_506155_c2
open scoped NNReal

namespace OMA.P_mo_506155_c2

private def Renorm (V : Type*) (_ : V → ℝ) := V

private instance {V : Type*} [AddCommGroup V] (N : V → ℝ) :
    AddCommGroup (Renorm V N) := inferInstanceAs (AddCommGroup V)

private instance {V : Type*} [AddCommGroup V] [Module ℝ V] (N : V → ℝ) :
    Module ℝ (Renorm V N) := inferInstanceAs (Module ℝ V)

private instance {V : Type*} (N : V → ℝ) : Norm (Renorm V N) :=
  ⟨fun x => N x⟩

private theorem norm_zero' {V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : V → ℝ} (hn : IsNorm N) : N 0 = 0 := by
  simpa using hn.2.1 0 (0 : V)

private theorem norm_nonneg' {V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : V → ℝ} (hn : IsNorm N) (v : V) : 0 ≤ N v := by
  have he : N (-v) = N v := by simpa using hn.2.1 (-1) v
  have ht := hn.1 v (-v)
  rw [add_neg_cancel, norm_zero' hn, he] at ht
  linarith

private def normCore {V : Type*} [AddCommGroup V] [Module ℝ V]
    {N : V → ℝ} (hn : IsNorm N) : NormedSpace.Core ℝ (Renorm V N) where
  norm_nonneg v := norm_nonneg' (V := V) hn v
  norm_smul c v := by
    let x : V := v
    change N (c • x) = ‖c‖ * N x
    rw [hn.2.1, Real.norm_eq_abs]
  norm_triangle x y := hn.1 (show V from x) (show V from y)
  norm_eq_zero_iff v := ⟨hn.2.2 v, fun h => by subst v; exact norm_zero' hn⟩

-- A second norm on the same vector space gives a second Banach space.
-- The graph criterion identifies the two limits of a sequence.
private theorem normEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {N : V → ℝ} (hn : IsNorm N) (hc : IsCompleteNorm N)
    (hgraph : ∀ (s : ℕ → V) (v : V), Tendsto s atTop (𝓝 v) →
      Tendsto (fun n => N (s n)) atTop (𝓝 0) → v = 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ v, c * ‖v‖ ≤ N v ∧ N v ≤ C * ‖v‖ := by
  letI : NormedAddCommGroup (Renorm V N) := NormedAddCommGroup.ofCore (normCore hn)
  letI : NormedSpace ℝ (Renorm V N) := NormedSpace.ofCore (normCore hn)
  letI : CompleteSpace (Renorm V N) := by
    apply Metric.complete_of_cauchySeq_tendsto
    intro s hs
    obtain ⟨v, hv⟩ := hc (fun n => s n) (by
      intro ε hε
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hs ε hε
      refine ⟨K, fun m hm n hn' => ?_⟩
      have h := hK m hm n hn'
      rw [dist_eq_norm] at h
      exact h)
    exact ⟨v, tendsto_iff_norm_sub_tendsto_zero.mpr hv⟩
  let e : V ≃ₗ[ℝ] Renorm V N :=
    { toFun := fun v => v
      invFun := fun v => v
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Continuous e := by
    apply e.toLinearMap.continuous_of_seq_closed_graph
    intro s x y hx hy
    let z : V := y
    have hz : Tendsto (fun n => N (s n - z)) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hy
    have hw : Tendsto (fun n => s n - z) atTop (𝓝 (x - z)) :=
      hx.sub tendsto_const_nhds
    exact (sub_eq_zero.mp (hgraph _ _ hw hz)).symm
  let F := e.toContinuousLinearEquivOfContinuous he
  let A : ℝ := ‖F.symm.toContinuousLinearMap‖ + 1
  let B : ℝ := ‖F.toContinuousLinearMap‖ + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨1 / A, B, by positivity, hB, fun v => ⟨?_, ?_⟩⟩
  · have h := F.symm.toContinuousLinearMap.le_opNorm (F v)
    have hd : ‖v‖ ≤ ‖F.symm.toContinuousLinearMap‖ * N v := by
      rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
      exact h
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hA]
    exact hd.trans (by dsimp [A]; nlinarith [norm_nonneg' hn v])
  · exact (F.toContinuousLinearMap.le_opNorm v).trans (by dsimp [B]; linarith [norm_nonneg v])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a b : ℝ}

private abbrev X (a b : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc a b, E)

private noncomputable def extend (hab : a ≤ b) (u : X a b E) (s : ℝ) : E :=
  u (projIcc a b hab s)

private theorem continuous_extend (hab : a ≤ b) (u : X a b E) :
    Continuous (extend hab u) :=
  u.continuous.comp continuous_projIcc

private noncomputable def primitive (hab : a ≤ b) (u : X a b E) : X a b E :=
  ⟨fun t => ∫ s in a..(t : ℝ), extend hab u s,
    (intervalIntegral.continuous_primitive
      (fun x y => (continuous_extend hab u).intervalIntegrable x y) a).comp
      continuous_subtype_val⟩

private theorem primitive_nonneg (hab : a ≤ b) (u : X a b ℝ)
    (hu : ∀ t, 0 ≤ u t) (t : Icc a b) : 0 ≤ primitive hab u t :=
  intervalIntegral.integral_nonneg_of_forall t.2.1 (fun s => hu (projIcc a b hab s))

private theorem eq_zero_of_primitive_nonneg (hab : a < b) (u : X a b ℝ)
    (hu : ∀ t, 0 ≤ u t) (hz : primitive hab.le u ⟨b, hab.le, le_rfl⟩ = 0) : u = 0 := by
  ext t
  change u t = 0
  by_contra hn
  have hp : 0 < u t := lt_of_le_of_ne (hu t) (Ne.symm hn)
  have hi : 0 < ∫ s in a..b, extend hab.le u s :=
    intervalIntegral.integral_pos hab (continuous_extend hab.le u).continuousOn
      (fun s _ => hu (projIcc a b hab.le s))
      ⟨t, t.2, by simpa [extend, projIcc_of_mem hab.le t.2] using hp⟩
  exact hi.ne' hz

private noncomputable def magnitude (u : X a b E) : X a b ℝ :=
  ⟨fun t => ‖u t‖, u.continuous.norm⟩

private theorem partTwo (N : X a b E → ℝ) (hn : IsNorm N) (hc : IsCompleteNorm N)
    (he : ∀ t, ∃ C, ∀ u, ‖u t‖ ≤ C * N u) : EquivSup N := by
  apply normEquiv hn hc
  intro s v hs hN
  ext t
  obtain ⟨C, hC⟩ := he t
  have ha : Tendsto (fun n => ‖s n t‖) atTop (𝓝 ‖v t‖) :=
    ((continuous_eval_const t).tendsto v |>.comp hs).norm
  have hb : Tendsto (fun n => C * N (s n)) atTop (𝓝 0) := by
    simpa using hN.const_mul C
  have hn' := le_of_tendsto_of_tendsto' ha hb (fun n => hC (s n))
  simpa using hn'

private noncomputable def ray (hab : a ≤ b) (e : E) : X a b ℝ →ₗ[ℝ] X a b E where
  toFun u := ⟨fun t => primitive hab u t • e, (primitive hab u).continuous.smul continuous_const⟩
  map_add' u v := by
    ext t
    change (∫ s in a..(t : ℝ), extend hab u s + extend hab v s) • e =
      (∫ s in a..(t : ℝ), extend hab u s) • e + (∫ s in a..(t : ℝ), extend hab v s) • e
    rw [intervalIntegral.integral_add ((continuous_extend hab u).intervalIntegrable _ _)
      ((continuous_extend hab v).intervalIntegrable _ _), add_smul]
  map_smul' c u := by
    ext t
    change (∫ s in a..(t : ℝ), c * extend hab u s) • e =
      c • (∫ s in a..(t : ℝ), extend hab u s) • e
    rw [intervalIntegral.integral_const_mul, mul_smul]

-- Bounded scalar coefficients give a uniform bound on ray primitives.
-- Applying that bound to norm profiles identifies both graph limits.
private theorem partThree [Nontrivial E] {a h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    (N : X a (a + h) E → ℝ) (hn : IsNorm N) (hc : IsCompleteNorm N)
    (hall : ∀ (f : Icc a (a + h) → E → E) (y₀ : E), Continuous (Function.uncurry f) →
      (∀ s y z, ‖f s y - f s z‖ ≤ L * ‖y - z‖) →
      ∃ T : X a (a + h) E → X a (a + h) E,
        (∀ u, ⇑(T u) = picard hh.le f y₀ u) ∧
        ∃ q < 1, ∀ u v, N (T u - T v) ≤ q * N (u - v)) : EquivSup N := by
  let hab : a ≤ a + h := le_add_of_nonneg_right hh.le
  letI : Nonempty (Icc a (a + h)) := ⟨⟨a, le_rfl, hab⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  let R := ray hab e
  let ce : X a (a + h) E := ContinuousMap.const _ e
  have bound (p : X a (a + h) ℝ) (hp : ‖p‖ ≤ 1) (u : X a (a + h) E) :
      L * N (R (p * magnitude u)) ≤ N u := by
    let f (s : Icc a (a + h)) (y : E) : E := (L * p s * ‖y‖) • e
    have hf : Continuous (Function.uncurry f) :=
      ((continuous_const.mul (p.continuous.comp continuous_fst)).mul
        continuous_snd.norm).smul continuous_const
    have hLip (s : Icc a (a + h)) (y z : E) : ‖f s y - f s z‖ ≤ L * ‖y - z‖ := by
      have hs : |p s| ≤ 1 := (Real.norm_eq_abs (p s) ▸ p.norm_coe_le_norm s).trans hp
      dsimp [f]
      rw [← sub_smul, ← mul_sub, norm_smul, he, mul_one, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_pos hL]
      have hd : |‖y‖ - ‖z‖| ≤ ‖y - z‖ := abs_norm_sub_norm_le y z
      calc
        L * |p s| * |‖y‖ - ‖z‖| ≤ L * 1 * ‖y - z‖ := by gcongr
        _ = L * ‖y - z‖ := by ring
    obtain ⟨T, hT, q, hq, hqT⟩ := hall f 0 hf hLip
    have hval (v : X a (a + h) E) : T v = L • R (p * magnitude v) := by
      ext t
      rw [show T v t = picard hh.le f 0 v t from congrFun (hT v) t]
      change 0 + (∫ s in a..(t : ℝ),
        (L * extend hab p s * ‖extend hab v s‖) • e) =
        L • (∫ s in a..(t : ℝ), extend hab p s * ‖extend hab v s‖) • e
      rw [zero_add, intervalIntegral.integral_smul_const]
      simp only [mul_assoc, intervalIntegral.integral_const_mul, mul_smul]
    have hz : magnitude (0 : X a (a + h) E) = 0 := by ext t; simp [magnitude]
    have ht := hqT u 0
    rw [hval u, hval 0, hz, mul_zero, map_zero, smul_zero, sub_zero, sub_zero,
      hn.2.1, abs_of_pos hL] at ht
    exact ht.trans (by nlinarith [norm_nonneg' hn u])
  have hR (w : X a (a + h) ℝ) : N (R w) ≤ (N ce / L) * ‖w‖ := by
    by_cases hw : w = 0
    · simp [hw, norm_zero' hn]
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let p := ‖w‖⁻¹ • w
    have hp : ‖p‖ ≤ 1 := by
      dsimp [p]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwpos),
        inv_mul_cancel₀ hwpos.ne']
    have hm : magnitude ce = 1 := by ext t; exact he
    have hb := bound p hp ce
    rw [hm, mul_one] at hb
    have hwp : w = ‖w‖ • p := by
      dsimp [p]
      rw [smul_smul, mul_inv_cancel₀ hwpos.ne', one_smul]
    conv_lhs => rw [hwp, map_smul, hn.2.1, abs_of_pos hwpos]
    have hd : N (R p) ≤ N ce / L := (le_div_iff₀ hL).mpr (by linarith only [hb])
    calc
      ‖w‖ * N (R p) ≤ ‖w‖ * (N ce / L) := mul_le_mul_of_nonneg_left hd hwpos.le
      _ = _ := mul_comm _ _
  apply normEquiv hn hc
  intro s v hs hsN
  have hmag (u w : X a (a + h) E) : ‖magnitude u - magnitude w‖ ≤ ‖u - w‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    change |‖u t‖ - ‖w t‖| ≤ ‖u - w‖
    exact (abs_norm_sub_norm_le _ _).trans ((u - w).norm_coe_le_norm t)
  have hS : Tendsto (fun n => N (R (magnitude (s n)))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg' hn _) (g := fun n => N (s n) / L) _ (by simpa using hsN.div_const L)
    intro n
    exact (le_div_iff₀ hL).mpr (by simpa [mul_comm] using bound 1 (by simp) (s n))
  have hD : Tendsto (fun n => N (R (magnitude v - magnitude (s n)))) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => (N ce / L) * ‖v - s n‖) atTop (𝓝 0) := by
      simpa [norm_sub_rev] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hs).const_mul (N ce / L)
    refine squeeze_zero (fun _ => norm_nonneg' hn _) (fun n => (hR _).trans ?_) ht
    exact mul_le_mul_of_nonneg_left (hmag _ _) (div_nonneg (norm_nonneg' hn _) hL.le)
  have hzero : N (R (magnitude v)) ≤ 0 := by
    have htend : Tendsto (fun n => N (R (magnitude v - magnitude (s n))) +
        N (R (magnitude (s n)))) atTop (𝓝 0) := by simpa only [add_zero] using hD.add hS
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds htend
    intro n
    have ht := hn.1 (R (magnitude v - magnitude (s n))) (R (magnitude (s n)))
    rwa [← map_add, sub_add_cancel] at ht
  have hz := hn.2.2 _ (le_antisymm hzero (norm_nonneg' hn _))
  have hi : primitive hab (magnitude v) ⟨a + h, hab, le_rfl⟩ = 0 := by
    have hz' := congrArg (fun u : X a (a + h) E => ‖u ⟨a + h, hab, le_rfl⟩‖) hz
    change ‖primitive hab (magnitude v) ⟨a + h, hab, le_rfl⟩ • e‖ = ‖(0 : E)‖ at hz'
    rw [norm_smul, he, mul_one, norm_zero, norm_eq_zero] at hz'
    exact hz'
  have hm := eq_zero_of_primitive_nonneg (lt_add_of_pos_right a hh) (magnitude v)
    (fun t => norm_nonneg (v t)) hi
  ext t
  exact norm_eq_zero.mp (congrArg (fun u : X a (a + h) ℝ => u t) hm)

private theorem integralExp (a t k : ℝ) (hk : k ≠ 0) :
    (∫ s in a..t, Real.exp (k * (s - a))) = (Real.exp (k * (t - a)) - 1) / k := by
  let F (s : ℝ) := Real.exp (k * (s - a)) / k
  have hd (s : ℝ) : HasDerivAt F (Real.exp (k * (s - a))) s := by
    have H := (((hasDerivAt_id s).sub_const a).const_mul k).exp.div_const k
    simpa only [F, id_eq, mul_one, mul_div_cancel_right₀ _ hk] using H
  rw [intervalIntegral.integral_deriv_eq_sub' F (funext fun s => (hd s).deriv)
    (fun s _ => (hd s).differentiableAt) (by fun_prop)]
  simp [F, sub_div]

-- Use the supremum of a weighted prefix integral of the pointwise norm.
private noncomputable def weighted (hab : a ≤ b) (k : ℝ) (u : X a b E) : X a b ℝ :=
  ⟨fun t => Real.exp (-k * ((t : ℝ) - a)) * primitive hab (magnitude u) t,
    (show Continuous (fun t : Icc a b => Real.exp (-k * ((t : ℝ) - a))) by fun_prop).mul
      (primitive hab (magnitude u)).continuous⟩

private noncomputable def prefixNorm (hab : a ≤ b) (k : ℝ) (u : X a b E) : ℝ :=
  ‖weighted hab k u‖

private theorem weighted_nonneg (hab : a ≤ b) (k : ℝ) (u : X a b E) (t : Icc a b) :
    0 ≤ weighted hab k u t :=
  mul_nonneg (Real.exp_pos _).le (primitive_nonneg _ _ (fun x => norm_nonneg (u x)) _)

private theorem weighted_le (hab : a ≤ b) (k : ℝ) (u : X a b E) (t : Icc a b) :
    weighted hab k u t ≤ prefixNorm hab k u := by
  have H := (weighted hab k u).norm_coe_le_norm t
  rwa [Real.norm_eq_abs, abs_of_nonneg (weighted_nonneg _ _ _ _)] at H

private theorem prefixIsNorm (hab : a < b) (k : ℝ) :
    IsNorm (prefixNorm hab.le k : X a b E → ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    apply (ContinuousMap.norm_le _ (by unfold prefixNorm; positivity)).mpr
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (weighted_nonneg _ _ _ _)]
    refine le_trans ?_ (add_le_add (weighted_le hab.le k u t) (weighted_le hab.le k v t))
    change Real.exp _ * (∫ s in a..(t : ℝ), ‖extend hab.le (u + v) s‖) ≤
      Real.exp _ * (∫ s in a..(t : ℝ), ‖extend hab.le u s‖) +
      Real.exp _ * (∫ s in a..(t : ℝ), ‖extend hab.le v s‖)
    rw [← mul_add, ← intervalIntegral.integral_add
      ((continuous_extend hab.le u).norm.intervalIntegrable _ _)
      ((continuous_extend hab.le v).norm.intervalIntegrable _ _)]
    gcongr
    exact intervalIntegral.integral_mono_on t.2.1
      ((continuous_extend hab.le (u + v)).norm.intervalIntegrable _ _)
      (((continuous_extend hab.le u).norm.add (continuous_extend hab.le v).norm).intervalIntegrable _ _)
      (fun s _ => norm_add_le (extend hab.le u s) (extend hab.le v s))
  · intro c u
    have he : weighted hab.le k (c • u) = |c| • weighted hab.le k u := by
      ext t
      change Real.exp _ * (∫ s in a..(t : ℝ), ‖c • extend hab.le u s‖) =
        |c| * (Real.exp _ * (∫ s in a..(t : ℝ), ‖extend hab.le u s‖))
      simp only [norm_smul, Real.norm_eq_abs, intervalIntegral.integral_const_mul]
      ring
    unfold prefixNorm
    rw [he, norm_smul, Real.norm_eq_abs, abs_abs]
  · intro u hu
    have hw : weighted hab.le k u = 0 := norm_eq_zero.mp hu
    have hp : primitive hab.le (magnitude u) ⟨b, hab.le, le_rfl⟩ = 0 := by
      have ht := congrArg (fun w : X a b ℝ => w ⟨b, hab.le, le_rfl⟩) hw
      change Real.exp (-k * (b - a)) * primitive hab.le (magnitude u) ⟨b, hab.le, le_rfl⟩ = 0 at ht
      exact (mul_eq_zero.mp ht).resolve_left (Real.exp_ne_zero _)
    have hm := eq_zero_of_primitive_nonneg hab (magnitude u) (fun t => norm_nonneg (u t)) hp
    ext t
    exact norm_eq_zero.mp (congrArg (fun w : X a b ℝ => w t) hm)

private theorem prefixUpper (hab : a ≤ b) {k : ℝ} (hk : 0 ≤ k) (u : X a b E) :
    prefixNorm hab k u ≤ (b - a) * ‖u‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg _))).mpr
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (weighted_nonneg _ _ _ _)]
  have he : Real.exp (-k * ((t : ℝ) - a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (sub_nonneg.mpr t.2.1))
  have hi : primitive hab (magnitude u) t ≤ ((t : ℝ) - a) * ‖u‖ := by
    change (∫ s in a..(t : ℝ), ‖extend hab u s‖) ≤ _
    calc
      _ ≤ ∫ _ in a..(t : ℝ), ‖u‖ :=
        intervalIntegral.integral_mono_on t.2.1
          ((continuous_extend hab u).norm.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
          (fun s _ => u.norm_coe_le_norm (projIcc a b hab s))
      _ = _ := by simp
  change Real.exp _ * primitive hab (magnitude u) t ≤ _
  calc
    _ ≤ 1 * (((t : ℝ) - a) * ‖u‖) :=
      mul_le_mul he hi (primitive_nonneg _ _ (fun x => norm_nonneg (u x)) _) zero_le_one
    _ ≤ _ := by rw [one_mul]; gcongr; exact t.2.2

private theorem prefixNotEquiv [Nontrivial E] (hab : a < b) {k : ℝ} (hk : 0 ≤ k) :
    ¬ EquivSup (prefixNorm hab.le k : X a b E → ℝ) := by
  rintro ⟨c, C, hc, _, H⟩
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  let r : ℝ := 2 / c
  have hr : 0 < r := by dsimp [r]; positivity
  let u : X a b E :=
    ⟨fun t => Real.exp (-r * ((t : ℝ) - a)) • e, by fun_prop⟩
  have hu : 1 ≤ ‖u‖ := by
    have ht := u.norm_coe_le_norm ⟨a, le_rfl, hab.le⟩
    simpa [u, norm_smul, he] using ht
  have hN : prefixNorm hab.le k u ≤ 1 / r := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (weighted_nonneg _ _ _ _)]
    have hw : Real.exp (-k * ((t : ℝ) - a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (sub_nonneg.mpr t.2.1))
    have hi : primitive hab.le (magnitude u) t ≤ 1 / r := by
      change (∫ s in a..(t : ℝ), ‖extend hab.le u s‖) ≤ _
      rw [intervalIntegral.integral_congr (fun s hs => ?_)]
      · rw [integralExp a t (-r) (neg_ne_zero.mpr hr.ne')]
        rw [div_neg, ← neg_div, div_le_div_iff_of_pos_right hr]
        linarith [Real.exp_pos (-r * ((t : ℝ) - a))]
      · rw [uIcc_of_le t.2.1] at hs
        have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans t.2.2⟩
        simp [extend, projIcc_of_mem hab.le hs', u, norm_smul, he, abs_of_nonneg (Real.exp_pos _).le]
    change Real.exp _ * primitive hab.le (magnitude u) t ≤ _
    simpa using mul_le_mul hw hi
      (primitive_nonneg hab.le (magnitude u) (fun x => norm_nonneg (u x)) t) zero_le_one
  have hlow : c ≤ c * ‖u‖ := by nlinarith only [hc, hu]
  have hhigh : 1 / r < c := by dsimp [r]; field_simp; linarith
  exact (not_lt_of_ge (hlow.trans ((H u).1.trans hN))) hhigh

private noncomputable def picardMap {a h : ℝ} (hh : 0 ≤ h)
    (f : Icc a (a + h) → E → E) (y₀ : E) (hf : Continuous (Function.uncurry f))
    (u : X a (a + h) E) : X a (a + h) E :=
  ContinuousMap.const _ y₀ + primitive (le_add_of_nonneg_right hh)
    ⟨fun t => f t (u t), hf.comp (continuous_id.prodMk u.continuous)⟩

private theorem picard_pointwise {a h L : ℝ} (hh : 0 ≤ h)
    (f : Icc a (a + h) → E → E) (y₀ : E) (hf : Continuous (Function.uncurry f))
    (hLip : ∀ s y z, ‖f s y - f s z‖ ≤ L * ‖y - z‖)
    (u v : X a (a + h) E) (t : Icc a (a + h)) :
    ‖(picardMap hh f y₀ hf u - picardMap hh f y₀ hf v) t‖ ≤
      L * primitive (le_add_of_nonneg_right hh) (magnitude (u - v)) t := by
  let hab : a ≤ a + h := le_add_of_nonneg_right hh
  let U : X a (a + h) E := ⟨fun t => f t (u t), hf.comp (continuous_id.prodMk u.continuous)⟩
  let V : X a (a + h) E := ⟨fun t => f t (v t), hf.comp (continuous_id.prodMk v.continuous)⟩
  have cu := (continuous_extend hab U).intervalIntegrable (μ := MeasureTheory.volume) a (t : ℝ)
  have cv := (continuous_extend hab V).intervalIntegrable (μ := MeasureTheory.volume) a (t : ℝ)
  change ‖(y₀ + (∫ s in a..(t : ℝ), extend hab U s)) -
      (y₀ + (∫ s in a..(t : ℝ), extend hab V s))‖ ≤ _
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub cu cv]
  refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans ?_
  change (∫ s in a..(t : ℝ), ‖extend hab U s - extend hab V s‖) ≤
    L * (∫ s in a..(t : ℝ), ‖extend hab (u - v) s‖)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on t.2.1
    (((continuous_extend hab U).sub (continuous_extend hab V)).norm.intervalIntegrable _ _)
    ((continuous_const.mul (continuous_extend hab (u - v)).norm).intervalIntegrable _ _)
    (fun s _ => hLip (projIcc a (a + h) hab s) _ _)

private theorem primitive_bound (hab : a ≤ b) (k : ℝ) (u : X a b E) (t : Icc a b) :
    primitive hab (magnitude u) t ≤ Real.exp (k * ((t : ℝ) - a)) * prefixNorm hab k u := by
  have H := mul_le_mul_of_nonneg_left (weighted_le hab k u t)
    (Real.exp_pos (k * ((t : ℝ) - a))).le
  change Real.exp _ * (Real.exp _ * primitive hab (magnitude u) t) ≤ _ at H
  rw [← mul_assoc, ← Real.exp_add, show k * ((t : ℝ) - a) + -k * ((t : ℝ) - a) = 0 by ring,
    Real.exp_zero, one_mul] at H
  exact H

private theorem prefixContract {a h L k : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hk : 0 < k)
    (f : Icc a (a + h) → E → E) (y₀ : E) (hf : Continuous (Function.uncurry f))
    (hLip : ∀ s y z, ‖f s y - f s z‖ ≤ L * ‖y - z‖)
    (u v : X a (a + h) E) :
    prefixNorm (le_add_of_nonneg_right hh) k
      (picardMap hh f y₀ hf u - picardMap hh f y₀ hf v) ≤
      (L / k) * prefixNorm (le_add_of_nonneg_right hh) k (u - v) := by
  let hab : a ≤ a + h := le_add_of_nonneg_right hh
  let T := picardMap hh f y₀ hf
  let M := prefixNorm hab k (u - v)
  have hM : 0 ≤ M := norm_nonneg _
  apply (ContinuousMap.norm_le _ (mul_nonneg (div_nonneg hL hk.le) hM)).mpr
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (weighted_nonneg _ _ _ _)]
  change Real.exp (-k * ((t : ℝ) - a)) *
      (∫ s in a..(t : ℝ), ‖extend hab (T u - T v) s‖) ≤ (L / k) * M
  have H : (∫ s in a..(t : ℝ), ‖extend hab (T u - T v) s‖) ≤
      ∫ s in a..(t : ℝ), (L * M) * Real.exp (k * (s - a)) := by
    apply intervalIntegral.integral_mono_on t.2.1
      ((continuous_extend hab (T u - T v)).norm.intervalIntegrable _ _)
      ((show Continuous (fun s : ℝ => (L * M) * Real.exp (k * (s - a))) by fun_prop).intervalIntegrable _ _)
    intro s hs
    have hs' : s ∈ Icc a (a + h) := ⟨hs.1, hs.2.trans t.2.2⟩
    let x : Icc a (a + h) := ⟨s, hs'⟩
    have hp := picard_pointwise hh f y₀ hf hLip u v x
    have hb := primitive_bound hab k (u - v) x
    rw [extend, projIcc_of_mem hab hs']
    exact hp.trans ((mul_le_mul_of_nonneg_left hb hL).trans_eq (by dsimp [x, M]; ring))
  rw [intervalIntegral.integral_const_mul, integralExp a t k hk.ne'] at H
  refine (mul_le_mul_of_nonneg_left H (Real.exp_pos _).le).trans ?_
  have he : Real.exp (-k * ((t : ℝ) - a)) * Real.exp (k * ((t : ℝ) - a)) = 1 := by
    rw [← Real.exp_add, show -k * ((t : ℝ) - a) + k * ((t : ℝ) - a) = 0 by ring, Real.exp_zero]
  calc
    _ = (L / k) * M * (1 - Real.exp (-k * ((t : ℝ) - a))) := by
      rw [show Real.exp (-k * ((t : ℝ) - a)) *
          ((L * M) * ((Real.exp (k * ((t : ℝ) - a)) - 1) / k)) =
          (L / k) * M * (Real.exp (-k * ((t : ℝ) - a)) *
            Real.exp (k * ((t : ℝ) - a)) - Real.exp (-k * ((t : ℝ) - a))) by ring, he]
    _ ≤ _ := by nlinarith [mul_nonneg (div_nonneg hL hk.le) hM,
        Real.exp_pos (-k * ((t : ℝ) - a))]

-- One Picard step takes convergence in the prefix norm to uniform convergence.
private theorem picardCross {a h L k : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hk : 0 ≤ k)
    (f : Icc a (a + h) → E → E) (y₀ : E) (hf : Continuous (Function.uncurry f))
    (hLip : ∀ s y z, ‖f s y - f s z‖ ≤ L * ‖y - z‖)
    (u v : X a (a + h) E) :
    ‖picardMap hh f y₀ hf u - picardMap hh f y₀ hf v‖ ≤
      (L * Real.exp (k * h)) * prefixNorm (le_add_of_nonneg_right hh) k (u - v) := by
  let hab : a ≤ a + h := le_add_of_nonneg_right hh
  have hM : 0 ≤ prefixNorm hab k (u - v) := norm_nonneg _
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  refine (picard_pointwise hh f y₀ hf hLip u v t).trans ?_
  have H := primitive_bound hab k (u - v) t
  have he : Real.exp (k * ((t : ℝ) - a)) ≤ Real.exp (k * h) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [t.2.2]) hk)
  calc
    _ ≤ L * (Real.exp (k * h) * prefixNorm hab k (u - v)) :=
      mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_right he hM)) hL
    _ = _ := by ring

-- Enough prefix contractions followed by one smoothing step contract in the sup norm.
private theorem fixedByWeakerNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {N : V → ℝ} (hn : IsNorm N) (T : V → V)
    {q A B : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hub : ∀ u, N u ≤ A * ‖u‖)
    (hc : ∀ u v, N (T u - T v) ≤ q * N (u - v))
    (hs : ∀ u v, ‖T u - T v‖ ≤ B * N (u - v)) :
    ∃ y, T y = y ∧ (∀ z, T z = z → z = y) ∧
      ∀ u, Tendsto (fun k => T^[k] u) atTop (𝓝 y) ∧
        ∀ k : ℕ, N (T^[k] u - y) ≤ q ^ k / (1 - q) * N (T u - u) := by
  have hi (u v : V) (n : ℕ) : N (T^[n] u - T^[n] v) ≤ q ^ n * N (u - v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact (hc _ _).trans ((mul_le_mul_of_nonneg_left ih hq0).trans_eq (by rw [pow_succ]; ring))
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hlim : Tendsto (fun n : ℕ => B * q ^ n * A) atTop (𝓝 0) := by
    simpa using (hpow.const_mul B).mul_const A
  obtain ⟨n, hn'⟩ := (hlim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)).exists
  let K : ℝ≥0 := ⟨B * q ^ n * A, by positivity⟩
  have hK : ContractingWith K T^[n + 1] := by
    refine ⟨by exact_mod_cast hn', LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    rw [dist_eq_norm, dist_eq_norm, Function.iterate_succ_apply', Function.iterate_succ_apply']
    change ‖T (T^[n] u) - T (T^[n] v)‖ ≤ B * q ^ n * A * ‖u - v‖
    calc
      _ ≤ B * N (T^[n] u - T^[n] v) := hs _ _
      _ ≤ B * (q ^ n * N (u - v)) := mul_le_mul_of_nonneg_left (hi u v n) hB
      _ ≤ _ := by
        rw [show B * q ^ n * A * ‖u - v‖ = B * (q ^ n * (A * ‖u - v‖)) by ring]
        gcongr
        exact hub _
  let y := hK.fixedPoint T^[n + 1]
  have hy : T y = y := hK.isFixedPt_fixedPoint_iterate
  refine ⟨y, hy, ?_, ?_⟩
  · intro z hz
    exact hK.fixedPoint_unique (Function.IsFixedPt.iterate hz (n + 1))
  · intro u
    have hyk (k : ℕ) : T^[k] y = y := Function.IsFixedPt.iterate hy k
    have hgeom (k : ℕ) : N (T^[k] u - y) ≤ q ^ k * N (u - y) := by
      simpa only [hyk] using hi u y k
    have hconv : Tendsto (fun k : ℕ => T^[k + 1] u) atTop (𝓝 y) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have ht : Tendsto (fun k : ℕ => B * (q ^ k * N (u - y))) atTop (𝓝 0) := by
        simpa using (hpow.mul_const (N (u - y))).const_mul B
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) ht
      rw [Function.iterate_succ_apply']
      calc
        ‖T (T^[k] u) - y‖ = ‖T (T^[k] u) - T y‖ := by rw [hy]
        _ ≤ B * N (T^[k] u - y) := hs _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hgeom k) hB
    refine ⟨(tendsto_add_atTop_iff_nat 1).mp hconv, fun k => (hgeom k).trans ?_⟩
    have hsym : N (u - T u) = N (T u - u) := by
      rw [← neg_sub, show -(T u - u) = (-1 : ℝ) • (T u - u) by simp, hn.2.1]
      simp
    have ht := hn.1 (u - T u) (T u - y)
    rw [sub_add_sub_cancel, hsym] at ht
    have hcy : N (T u - y) ≤ q * N (u - y) := by simpa only [hy] using hc u y
    have hu : N (u - y) ≤ N (T u - u) / (1 - q) := by
      apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
      linarith only [ht, hcy]
    exact (mul_le_mul_of_nonneg_left hu (pow_nonneg hq0 k)).trans_eq (by ring)

private theorem partOne [Nontrivial E] (a h L : ℝ) (hh : 0 < h) (hL : 0 ≤ L) :
    ∃ (N : X a (a + h) E → ℝ) (q : ℝ), IsNorm N ∧ ¬ EquivSup N ∧ ¬ IsCompleteNorm N ∧
      0 ≤ q ∧ q < 1 ∧
      ∀ (f : Icc a (a + h) → E → E) (y₀ : E), Continuous (Function.uncurry f) →
        (∀ s y z, ‖f s y - f s z‖ ≤ L * ‖y - z‖) →
        ∃ T : X a (a + h) E → X a (a + h) E,
          (∀ u, ⇑(T u) = picard hh.le f y₀ u) ∧
          (∀ u v, N (T u - T v) ≤ q * N (u - v)) ∧
          ∃ y, T y = y ∧ (∀ z, T z = z → z = y) ∧
            ∀ u, Tendsto (fun k => T^[k] u) atTop (𝓝 y) ∧
              ∀ k : ℕ, N (T^[k] u - y) ≤ q ^ k / (1 - q) * N (T u - u) := by
  let hab := lt_add_of_pos_right a hh
  let k := L + 1
  have hk : 0 < k := by dsimp [k]; linarith
  let q := L / k
  have hq0 : 0 ≤ q := div_nonneg hL hk.le
  have hq1 : q < 1 := (div_lt_one hk).mpr (by dsimp [k]; linarith)
  let N : X a (a + h) E → ℝ := prefixNorm hab.le k
  have hn : IsNorm N := prefixIsNorm hab k
  have hne : ¬ EquivSup N := prefixNotEquiv hab hk.le
  have hub (u : X a (a + h) E) : N u ≤ h * ‖u‖ := by
    simpa only [add_sub_cancel_left] using prefixUpper hab.le hk.le u
  refine ⟨N, q, hn, hne, ?_, hq0, hq1, ?_⟩
  · intro hc
    apply hne
    apply normEquiv hn hc
    intro s v hs hn'
    have hdiff : Tendsto (fun n => N (s n - v)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg' hn _) (fun n => hub _) ?_
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hs).const_mul h
    have hneg (u : X a (a + h) E) : N (-u) = N u := by simpa using hn.2.1 (-1) u
    have hpair : Tendsto (fun n => N (s n) + N (s n - v)) atTop (𝓝 0) := by
      simpa using hn'.add hdiff
    have hz : N v ≤ 0 := by
      apply le_of_tendsto_of_tendsto' tendsto_const_nhds hpair
      intro n
      have H := hn.1 (s n) (-(s n - v))
      rw [hneg, show s n + -(s n - v) = v by abel] at H
      exact H
    exact hn.2.2 _ (le_antisymm hz (norm_nonneg' hn _))
  · intro f y₀ hf hLip
    let T := picardMap hh.le f y₀ hf
    have hT : ∀ u v, N (T u - T v) ≤ q * N (u - v) :=
      prefixContract hh.le hL hk f y₀ hf hLip
    exact ⟨T, fun _ => rfl, hT, fixedByWeakerNorm hn T hq0 hq1 hh.le
      (mul_nonneg hL (Real.exp_pos _).le) hub hT (picardCross hh.le hL hk.le f y₀ hf hLip)⟩

end OMA.P_mo_506155_c2

open OMA.P_mo_506155_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_506155_c2.main := by
  intro E _ _ _ _ a h L hh hL
  exact ⟨partOne a h L hh hL, partTwo, partThree hh⟩
