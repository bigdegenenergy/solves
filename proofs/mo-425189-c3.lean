import OMAStatements.S_mo_425189_c3

/-! The half-turn partition argument at exponent two comes from mo-425189-c2. -/

namespace OMA.P_mo_425189_c3

open OMA.S_mo_425189_c3 Real Filter
open scoped Topology
noncomputable section

private theorem linear_deriv (n : ℕ) (u : ℝ) :
    HasDerivAt (fun v : ℝ => (n : ℝ)^2 * v) ((n : ℝ)^2) u := by
  simpa using (hasDerivAt_id' u).const_mul ((n : ℝ)^2)

private theorem area_formula (n : ℕ) (hn : n ≠ 0) (s t : ℝ) :
    area (X n) s t = ((t - s) - sin ((n : ℝ)^2 * (t - s)) / (n : ℝ)^2) / 2 := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have e : (fun u => cross (X n u - X n s)
      (deriv (fun v => (X n v).1) u, deriv (fun v => (X n v).2) u)) =
      (fun u => 1 - cos ((n : ℝ)^2 * (u - s))) := by
    funext u
    simp only [X, cross, Prod.fst_sub, Prod.snd_sub]
    rw [((linear_deriv n u).sin.div_const (n : ℝ)).deriv,
      ((linear_deriv n u).cos.div_const (n : ℝ)).deriv]
    rw [mul_sub, cos_sub]
    field_simp
    linear_combination sin_sq_add_cos_sq ((n : ℝ)^2 * u)
  unfold area
  rw [e]
  have hd (u : ℝ) :
      HasDerivAt (fun v => (v - s) - sin ((n : ℝ)^2 * (v - s)) / (n : ℝ)^2)
        (1 - cos ((n : ℝ)^2 * (u - s))) u := by
    have D := (hasDerivAt_id' u).sub_const s
    have E := (D.const_mul ((n : ℝ)^2)).sin.div_const ((n : ℝ)^2)
    rw [mul_one, mul_div_cancel_right₀ _ (pow_ne_zero 2 h)] at E
    exact D.sub E
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

private theorem terminal (n : ℕ) (hn : n ≠ 0) : (lift (X n)).signedArea 0 (2 * π) = π := by
  change area (X n) 0 (2 * π) = π
  rw [area_formula n hn, sub_zero]
  have hs : sin ((n : ℝ)^2 * (2 * π)) = 0 := by
    convert sin_nat_mul_pi (n^2 * 2) using 2
    push_cast
    ring
  rw [hs, zero_div, sub_zero]
  ring

private theorem constant_path (f : ℝ → ℝ × ℝ)
    (hf : ∀ s t, (s, t) ∈ timeTriangle → (lift f).inc s t = 0) :
    ∃ c : ℝ × ℝ, (∀ t ∈ Set.Icc 0 (2 * π), f t = c) ∧
      ∀ s t, (s, t) ∈ timeTriangle → (lift f).signedArea s t = 0 := by
  refine ⟨f 0, fun t ht => sub_eq_zero.mp (hf 0 t ⟨le_rfl, ht.1, ht.2⟩), ?_⟩
  intro s t hst
  obtain ⟨hs, hst, ht⟩ := hst
  have he : Set.EqOn (fun u => cross (f u - f s)
      (deriv (fun v => (f v).1) u, deriv (fun v => (f v).2) u))
      (fun _ => 0) (Set.uIcc s t) := by
    intro u hu
    rw [Set.uIcc_of_le hst] at hu
    change cross (f u - f s) _ = 0
    rw [show f u - f s = 0 from hf s u ⟨hs, hu.1, hu.2.trans ht⟩]
    simp [cross]
  change area f s t = 0
  unfold area
  rw [intervalIntegral.integral_congr he]
  simp

private theorem zero_lift : lift (fun _ => 0) = zeroLift := by
  unfold lift zeroLift
  congr 1
  · funext s t
    simp
  · funext s t
    simp [area, cross]

private theorem triangle_of_partition {m : ℕ} {τ : ℕ → ℝ}
    (h : Partition m τ) {i : ℕ} (hi : i ∈ Finset.range m) :
    (τ i, τ (i + 1)) ∈ timeTriangle := by
  obtain ⟨h0, hm, hτ⟩ := h
  have him := Finset.mem_range.mp hi
  have him' : i + 1 ≤ m := him
  have mono := hτ.monotoneOn
  exact ⟨h0 ▸ mono (Nat.zero_le m) him.le (Nat.zero_le i),
    mono him.le him' (Nat.le_succ i), hm ▸ mono him' (Set.mem_Iic.mpr le_rfl) him'⟩

private theorem sum_bound {m : ℕ} {τ : ℕ → ℝ} (h : Partition m τ)
    (f : ℝ → ℝ → ℝ) (C : ℝ)
    (hf : ∀ s t, (s, t) ∈ timeTriangle → f s t ≤ C * (t - s)) :
    (∑ i ∈ Finset.range m, f (τ i) (τ (i + 1))) ≤ C * (2 * π) := by
  calc
    _ ≤ ∑ i ∈ Finset.range m, C * (τ (i + 1) - τ i) :=
      Finset.sum_le_sum fun i hi => hf _ _ (triangle_of_partition h hi)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub, h.1, h.2.1, sub_zero]

private theorem interp {x B L q : ℝ} {k : ℕ} (hx : 0 ≤ x) (hxB : x ≤ B)
    (hL : x ^ k ≤ L) (hq : 0 ≤ q) : x ^ ((k : ℝ) + q) ≤ B ^ q * L := by
  rw [Real.rpow_add_of_nonneg hx (by positivity) hq, Real.rpow_natCast, mul_comm]
  exact mul_le_mul (Real.rpow_le_rpow hx hxB hq) hL (by positivity)
    (Real.rpow_nonneg (hx.trans hxB) _)

private theorem chord_bounds (n : ℕ) (hn : n ≠ 0) {s t : ℝ} (hst : s ≤ t) :
    ‖X n t - X n s‖ ≤ 2 / (n : ℝ) ∧ ‖X n t - X n s‖ ^ 2 ≤ 2 * (t - s) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hu (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a - b| ≤ 2 :=
    (abs_sub a b).trans (by linarith)
  have hl (a b : ℝ) (hab : |a - b| ≤ |(n : ℝ)^2 * t - (n : ℝ)^2 * s|) :
      |a / (n : ℝ) - b / (n : ℝ)| ≤ (n : ℝ) * (t - s) := by
    rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    rw [← mul_sub, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hst))] at hab
    exact hab.trans_eq (by ring)
  have hbnd : ‖X n t - X n s‖ ≤ 2 / (n : ℝ) := by
    simp only [X, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff]
    simp only [← sub_div, abs_div, abs_of_pos hp]
    exact ⟨div_le_div_of_nonneg_right (hu _ _ (abs_cos_le_one _) (abs_cos_le_one _)) hp.le,
      div_le_div_of_nonneg_right (hu _ _ (abs_sin_le_one _) (abs_sin_le_one _)) hp.le⟩
  have hlin : ‖X n t - X n s‖ ≤ (n : ℝ) * (t - s) := by
    simp only [X, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff]
    exact ⟨hl _ _ (abs_cos_sub_cos_le _ _), hl _ _ (abs_sin_sub_sin_le _ _)⟩
  refine ⟨hbnd, ?_⟩
  calc
    ‖X n t - X n s‖ ^ 2 ≤ (2 / (n : ℝ)) * ((n : ℝ) * (t - s)) := by
      rw [pow_two]
      exact mul_le_mul hbnd hlin (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

private theorem area_error (n : ℕ) (hn : n ≠ 0) {s t : ℝ} (hst : s ≤ t) :
    |area (X n) s t - (t - s) / 2| ≤ 1 / (2 * (n : ℝ)^2) ∧
    |area (X n) s t - (t - s) / 2| ≤ (t - s) / 2 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [area_formula n hn]
  rw [show ((t - s - sin ((n : ℝ)^2 * (t - s)) / (n : ℝ)^2) / 2 -
      (t - s) / 2) = -(sin ((n : ℝ)^2 * (t - s)) / (2 * (n : ℝ)^2)) by ring]
  have hpos : 0 < 2 * (n : ℝ)^2 := by positivity
  rw [abs_neg, abs_div, abs_of_pos hpos]
  refine ⟨div_le_div_of_nonneg_right (abs_sin_le_one _) hpos.le, ?_⟩
  rw [div_le_iff₀ hpos]
  calc
    _ ≤ |(n : ℝ)^2 * (t - s)| := abs_sin_le_abs
    _ = _ := by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hst))]
      ring

private theorem chen (n : ℕ) (hn : n ≠ 0) (s u t : ℝ) :
    area (X n) s t = area (X n) s u + area (X n) u t +
      cross (X n u - X n s) (X n t - X n u) / 2 := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [area_formula n hn, X, cross, Prod.fst_sub, Prod.snd_sub, mul_sub, sin_sub]
  field_simp
  ring

private theorem finite_pure {p : ℝ} (hp : 2 ≤ p) : IsStepTwo p pureArea := by
  refine ⟨?_, ?_, ?_, (2 * π) ^ (p / 2 - 1) * (2 * π), ?_⟩
  · apply Continuous.continuousOn
    unfold pureArea
    fun_prop
  · intro t ht
    simp [pureArea]
  · intro s u t hs hsu hut ht
    simp [pureArea, cross]
    ring
  · intro m τ hτ
    constructor
    · simp [firstSum, pureArea, zeroLift, Real.zero_rpow (by linarith : p ≠ 0)]
      positivity
    · simp only [areaSum, pureArea, zeroLift, sub_zero]
      apply sum_bound hτ (fun s t => |(t - s) / 2| ^ (p / 2))
      intro s t hst
      obtain ⟨hs, hst, ht⟩ := hst
      have hd := sub_nonneg.mpr hst
      rw [abs_of_nonneg (by positivity : 0 ≤ (t - s) / 2)]
      have hb : (t - s) / 2 ≤ 2 * π := by linarith [pi_pos]
      have hlin : ((t - s) / 2) ^ (1 : ℕ) ≤ t - s := by simpa using (half_le_self hd)
      simpa [show (↑(1 : ℕ) : ℝ) + (p / 2 - 1) = p / 2 by push_cast; ring]
        using interp (by positivity) hb hlin (by linarith : 0 ≤ p / 2 - 1)

private theorem finite_lift {p : ℝ} (hp : 2 ≤ p) (n : ℕ) (hn : n ≠ 0) :
    IsStepTwo p (lift (X n)) := by
  let C := (2 / (n : ℝ)) ^ (p - 2) * 2
  let D := (2 * π) ^ (p / 2 - 1)
  refine ⟨?_, ?_, ?_, max (C * (2 * π)) (D * (2 * π)), ?_⟩
  · apply Continuous.continuousOn
    simp only [lift, area_formula n hn, X]
    fun_prop
  · intro t ht
    simp [lift, area_formula n hn]
  · intro s u t hs hsu hut ht
    exact ⟨by simp [lift], chen n hn s u t⟩
  · intro m τ hτ
    constructor
    · apply le_trans ?_ (le_max_left _ _)
      simp only [firstSum, lift, zeroLift, sub_zero]
      apply sum_bound hτ (fun s t => ‖X n t - X n s‖ ^ p) C
      intro s t hst
      obtain ⟨hb, hsq⟩ := chord_bounds n hn hst.2.1
      have h := interp (norm_nonneg _) hb hsq (by linarith : 0 ≤ p - 2)
      rw [show (↑(2 : ℕ) : ℝ) + (p - 2) = p by push_cast; ring, ← mul_assoc] at h
      exact h
    · apply le_trans ?_ (le_max_right _ _)
      simp only [areaSum, lift, zeroLift, sub_zero]
      apply sum_bound hτ (fun s t => |area (X n) s t| ^ (p / 2)) D
      intro s t hst
      obtain ⟨hs, hst, ht⟩ := hst
      have hd := sub_nonneg.mpr hst
      have hb : |area (X n) s t| ≤ t - s := by
        calc
          _ = |area (X n) s t - (t - s) / 2 + (t - s) / 2| := by ring_nf
          _ ≤ |area (X n) s t - (t - s) / 2| + |(t - s) / 2| := abs_add_le _ _
          _ ≤ _ := by
            rw [abs_of_nonneg (by positivity : 0 ≤ (t - s) / 2)]
            linarith [(area_error n hn hst).2]
      have hB : |area (X n) s t| ≤ 2 * π := hb.trans (by linarith)
      have hlin : |area (X n) s t| ^ (1 : ℕ) ≤ t - s := by simpa using hb
      simpa [show (↑(1 : ℕ) : ℝ) + (p / 2 - 1) = p / 2 by push_cast; ring]
        using interp (abs_nonneg _) hB hlin (by linarith : 0 ≤ p / 2 - 1)

private theorem variation_limit {p : ℝ} (hp : 2 < p) :
    ConvergesInVariation p (fun n => lift (X n)) pureArea := by
  let b : ℕ → ℝ := fun n => 2 / (n : ℝ)
  let a : ℕ → ℝ := fun n => 1 / (2 * (n : ℝ)^2)
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b, div_eq_mul_inv] using hinv.const_mul 2
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a, one_div, mul_inv, inv_pow] using (hinv.pow 2).mul_const (2 : ℝ)⁻¹
  have hbp : Tendsto (fun n => b n ^ (p - 2)) atTop (𝓝 0) := by
    have hq : 0 < p - 2 := by linarith
    simpa [Function.comp_def, Real.zero_rpow hq.ne'] using
      (Real.continuousAt_rpow_const 0 (p - 2) (Or.inr hq.le)).tendsto.comp hb
  have hap : Tendsto (fun n => a n ^ (p / 2 - 1)) atTop (𝓝 0) := by
    have hq : 0 < p / 2 - 1 := by linarith
    simpa [Function.comp_def, Real.zero_rpow hq.ne'] using
      (Real.continuousAt_rpow_const 0 (p / 2 - 1) (Or.inr hq.le)).tendsto.comp ha
  have hbL : Tendsto (fun n => b n ^ (p - 2) * 2 * (2 * π)) atTop (𝓝 0) := by
    simpa using (hbp.mul_const 2).mul_const (2 * π)
  have haL : Tendsto (fun n => a n ^ (p / 2 - 1) / 2 * (2 * π)) atTop (𝓝 0) := by
    simpa using (hap.div_const 2).mul_const (2 * π)
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ), hbL.eventually_lt_const hε,
    haL.eventually_lt_const hε] with n hn hbn han
  have hn' := Nat.ne_of_gt hn
  intro m τ hτ
  constructor
  · apply lt_of_le_of_lt ?_ hbn
    simp only [firstSum, lift, pureArea, sub_zero]
    apply sum_bound hτ (fun s t => ‖X n t - X n s‖ ^ p)
    intro s t hst
    obtain ⟨hb', hsq⟩ := chord_bounds n hn' hst.2.1
    have h := interp (norm_nonneg _) hb' hsq (by linarith : 0 ≤ p - 2)
    rw [show (↑(2 : ℕ) : ℝ) + (p - 2) = p by push_cast; ring, ← mul_assoc] at h
    exact h
  · apply lt_of_le_of_lt ?_ han
    simp only [areaSum, lift, pureArea]
    apply sum_bound hτ (fun s t => |area (X n) s t - (t - s) / 2| ^ (p / 2))
    intro s t hst
    obtain ⟨hb', hlin⟩ := area_error n hn' hst.2.1
    have hlin' : |area (X n) s t - (t - s) / 2| ^ (1 : ℕ) ≤ (t - s) / 2 := by
      simpa using hlin
    have h := interp (abs_nonneg _) hb' hlin' (by linarith : 0 ≤ p / 2 - 1)
    rw [show (↑(1 : ℕ) : ℝ) + (p / 2 - 1) = p / 2 by push_cast; ring] at h
    convert h using 1; ring

private theorem critical : ¬ ConvergesInVariation 2 (fun n => lift (X n)) pureArea := by
  intro hc
  obtain ⟨n, hn, H⟩ := ((eventually_gt_atTop (0 : ℕ)).and (hc 8 (by norm_num))).exists
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  let τ : ℕ → ℝ := fun i => i * π / (n : ℝ)^2
  have hm : StrictMono τ := by
    intro i j hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (Nat.cast_lt.mpr hij) pi_pos) (by positivity)
  have he : τ (2 * n^2) = 2 * π := by
    unfold τ
    push_cast
    field_simp
  have small := (H _ τ ⟨by simp [τ], he, hm.strictMonoOn _⟩).1
  have hx (i : ℕ) : X n (τ i) = ((-1 : ℝ)^i / n, 0) := by
    have ht : (n : ℝ)^2 * τ i = (i : ℝ) * π := by
      unfold τ
      field_simp
    simp [X, ht, cos_nat_mul_pi, sin_nat_mul_pi]
  have step (i : ℕ) : ‖X n (τ (i + 1)) - X n (τ i)‖ ^ 2 = (2 / (n : ℝ))^2 := by
    rw [hx, hx, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, norm_zero, Real.norm_eq_abs,
      pow_succ (-1 : ℝ) i]
    rw [max_eq_left (abs_nonneg _), sq_abs]
    rw [show (-1 : ℝ)^i * -1 / n - (-1 : ℝ)^i / n = (-1)^i * (-(2 / (n : ℝ))) by ring,
      mul_pow, ← pow_mul, mul_comm i, pow_mul]
    norm_num
  simp only [firstSum, lift, pureArea, sub_zero, Real.rpow_two, step] at small
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at small
  push_cast at small
  field_simp at small
  nlinarith

end
end OMA.P_mo_425189_c3

open OMA.S_mo_425189_c3 OMA.P_mo_425189_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_425189_c3.main := by
  refine ⟨constant_path, zero_lift, fun n hn s t _ => area_formula n hn s t, terminal,
    ?_, ?_, fun p hp => ⟨finite_pure hp, finite_lift hp⟩,
    fun p hp _ => variation_limit hp, critical⟩
  · intro s t hst
    refine ⟨rfl, rfl, ?_⟩
    change 0 < (t - s) / 2 ↔ s < t
    constructor <;> intro h <;> linarith
  · change (2 * Real.pi - 0) / 2 = Real.pi
    ring
