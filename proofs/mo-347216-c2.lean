import OMAStatements.S_mo_347216_c2

open OMA.S_mo_347216_c2
open scoped ComplexConjugate

private theorem recContinuous (a b : ℝ) (s : ℂ) (hs : Outside a b s) :
    ContinuousOn (fun u : ℝ => (s - (u : ℂ))⁻¹) (Set.Icc a b) :=
  ((continuous_const.sub Complex.continuous_ofReal).continuousOn).inv₀ hs

private theorem recMean (a b : ℝ) (hab : a < b) (s : ℂ)
    (hs : Outside a b s) : mean a b (fun u => (s - (u : ℂ))⁻¹) = F a b s := by
  have hi : IntervalIntegrable (fun u : ℝ => (s - (u : ℂ))⁻¹) MeasureTheory.volume a b :=
    (recContinuous a b s hs).intervalIntegrable_of_Icc hab.le
  have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  have slit (u : ℝ) (h : u ∈ Set.Icc a b) (hn : ¬ s.re < a) :
      s - (u : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases hi : s.im = 0
    · left
      have hlt : (u : ℝ) < s.re := by
        by_contra! hh
        exact hs s.re ⟨le_of_not_gt hn, hh.trans h.2⟩ (by
          apply Complex.ext <;> simp [hi])
      simpa using sub_pos.mpr hlt
    · right
      simpa using hi
  have leftSlit (u : ℝ) (h : u ∈ Set.Icc a b) (hn : s.re < a) :
      (u : ℂ) - s ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl (by simpa using sub_pos.mpr (hn.trans_le h.1))
  unfold mean F
  by_cases h : s.re < a
  · rw [if_pos h]
    congr 1
    have deriv (u : ℝ) (hu' : u ∈ Set.uIcc a b) :
        HasDerivAt (fun t : ℝ => -Complex.log ((t : ℂ) - s)) (s - (u : ℂ))⁻¹ u := by
      have hg := (hasDerivAt_id (u : ℂ)).sub_const s
      have hh := ((Complex.hasDerivAt_log (leftSlit u (hu ▸ hu') h)).comp (u : ℂ) hg).neg
      simpa only [id_eq, mul_one, ← inv_neg, neg_sub, Function.comp_apply, Pi.neg_apply] using hh.comp_ofReal
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv hi]
    ring
  · rw [if_neg h]
    congr 1
    have deriv (u : ℝ) (hu' : u ∈ Set.uIcc a b) :
        HasDerivAt (fun t : ℝ => -Complex.log (s - (t : ℂ))) (s - (u : ℂ))⁻¹ u := by
      have hg := (hasDerivAt_id (u : ℂ)).const_sub s
      simpa [id] using
        (((Complex.hasDerivAt_log (slit u (hu ▸ hu') h)).comp (u : ℂ) hg).neg).comp_ofReal
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv hi]
    ring

private theorem quoMean (a b : ℝ) (hab : a < b) (r s : ℂ)
    (hr : Outside a b r) (hs : Outside a b s) :
    mean a b (fun u => ((r - (u : ℂ)) * (s - (u : ℂ)))⁻¹) = H a b r s := by
  have hh : (b : ℂ) - a ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab.ne'
  have qc : ContinuousOn (fun u : ℝ => ((r - (u : ℂ)) * (s - (u : ℂ)))⁻¹) (Set.Icc a b) := by
    exact ((continuous_const.sub Complex.continuous_ofReal).mul
      (continuous_const.sub Complex.continuous_ofReal)).continuousOn.inv₀
      (fun u hu => mul_ne_zero (hr u hu) (hs u hu))
  unfold H
  split_ifs with h
  · subst r
    have deriv (u : ℝ) (hu : u ∈ Set.uIcc a b) :
        HasDerivAt (fun t : ℝ => (s - (t : ℂ))⁻¹)
          ((s - (u : ℂ)) * (s - (u : ℂ)))⁻¹ u := by
      rw [Set.uIcc_of_le hab.le] at hu
      have hg := ((hasDerivAt_id (u : ℂ)).const_sub s).inv (hs u hu)
      simpa [id, pow_two, one_div] using hg.comp_ofReal
    unfold mean
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv (qc.intervalIntegrable_of_Icc hab.le)]
    have ha := hs a ⟨le_rfl, hab.le⟩
    have hb := hs b ⟨hab.le, le_rfl⟩
    field_simp
    ring
  · have hi (t : ℂ) (ht : Outside a b t) :
          IntervalIntegrable (fun u : ℝ => (t - (u : ℂ))⁻¹) MeasureTheory.volume a b :=
        (recContinuous a b t ht).intervalIntegrable_of_Icc hab.le
    rw [← recMean a b hab r hr, ← recMean a b hab s hs]
    unfold mean
    rw [← sub_div, div_right_comm, ← intervalIntegral.integral_sub (hi r hr) (hi s hs),
      ← intervalIntegral.integral_div (s - r)]
    have he : (s - r) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    apply congrArg (fun t : ℂ => t / ((b : ℂ) - a))
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hab.le] at hu
    field_simp [hr u hu, hs u hu, he]
    <;> ring

private theorem hDiff (a b : ℝ) (r s : ℂ) :
    F a b r = F a b s + (s - r) * H a b r s := by
  unfold H
  split_ifs with h
  · simp [h]
  · field_simp [sub_ne_zero.mpr (Ne.symm h)]
    <;> ring

private theorem pencilDet (z : ℂ) (τ : ℝ) (x y v w : ℂ) (u : ℝ) :
    (pencil z τ x y v w u).det =
      x * w - (z - τ * v - u) * (conj z - τ * y - u) := by
  rw [pencil, Matrix.det_fin_two]
  simp
  ring

private theorem rootFactor (A B p : ℂ) :
    ∃ r s : ℂ, r + s = A + B ∧ r * s = A * B - p := by
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq ((A - B)^2 + 4 * p) (n := 2) (by decide)
  refine ⟨(A + B + q) / 2, (A + B - q) / 2, by ring, ?_⟩
  linear_combination -hq / 4

private theorem solveRoots (a b : ℝ) (hab : a < b) (z : ℂ) (τ : ℝ)
    (x y v w r s : ℂ)
    (ht : r + s = (z - τ * v) + (conj z - τ * y))
    (hp : r * s = (z - τ * v) * (conj z - τ * y) - x * w) :
    Solves a b z τ x y v w ↔
      Outside a b r ∧ Outside a b s ∧
      x = x * H a b r s ∧ w = w * H a b r s ∧
      y = F a b s + (z - τ * v - r) * H a b r s ∧
      v = F a b s + (conj z - τ * y - r) * H a b r s := by
  let A : ℂ := z - τ * v
  let B : ℂ := conj z - τ * y
  let Q : ℝ → ℂ := fun u => (r - (u : ℂ)) * (s - (u : ℂ))
  have det (u : ℝ) : (pencil z τ x y v w u).det = -Q u := by
    rw [pencilDet]
    change x * w - (A - u) * (B - u) = -((r - u) * (s - u))
    linear_combination hp - (u : ℂ) * ht
  have equiv : (∀ u ∈ Set.Icc a b, (pencil z τ x y v w u).det ≠ 0) ↔
      Outside a b r ∧ Outside a b s := by
    simp only [det, neg_ne_zero, Q, mul_ne_zero_iff, Outside]
    exact ⟨fun h => ⟨fun u hu => (h u hu).1, fun u hu => (h u hu).2⟩,
      fun ⟨hr, hs⟩ u hu => ⟨hr u hu, hs u hu⟩⟩
  have entries (hr : Outside a b r) (hs : Outside a b s) :
      (Matrix.of fun i j => mean a b fun u => (pencil z τ x y v w u)⁻¹ i j) =
      !![x * H a b r s, F a b s + (A - r) * H a b r s;
        F a b s + (B - r) * H a b r s, w * H a b r s] := by
    have inv (u : ℝ) : (pencil z τ x y v w u)⁻¹ =
        !![x * (Q u)⁻¹, (A - u) * (Q u)⁻¹;
           (B - u) * (Q u)⁻¹, w * (Q u)⁻¹] := by
      rw [Matrix.inv_def, det, Ring.inverse_eq_inv, pencil, Matrix.adjugate_fin_two_of]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.smul_apply, A, B] <;> ring
    have m (c : ℂ) : mean a b (fun u => c * (Q u)⁻¹) = c * H a b r s := by
      rw [← quoMean a b hab r s hr hs]
      unfold mean
      rw [intervalIntegral.integral_const_mul, mul_div_assoc]
    have qc : ContinuousOn (fun u => (Q u)⁻¹) (Set.Icc a b) := by
      exact ((continuous_const.sub Complex.continuous_ofReal).mul
        (continuous_const.sub Complex.continuous_ofReal)).continuousOn.inv₀
        (fun u hu => mul_ne_zero (hr u hu) (hs u hu))
    have n (c : ℂ) : mean a b (fun u => (c - (u : ℂ)) * (Q u)⁻¹) =
        F a b s + (c - r) * H a b r s := by
      have e : (Set.Icc a b).EqOn (fun u : ℝ => (c - (u : ℂ)) * (Q u)⁻¹)
          (fun u => (s - (u : ℂ))⁻¹ + (c - r) * (Q u)⁻¹) := by
        intro u hu
        dsimp [Q]
        field_simp [hr u hu, hs u hu]
        <;> ring
      rw [← recMean a b hab s hs, ← m]
      unfold mean
      rw [intervalIntegral.integral_congr (Set.uIcc_of_le hab.le ▸ e),
        intervalIntegral.integral_add ((recContinuous a b s hs).intervalIntegrable_of_Icc hab.le)
          ((continuousOn_const.fun_mul qc).intervalIntegrable_of_Icc hab.le), add_div]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [inv, m, n]
  unfold Solves
  rw [equiv]
  constructor
  · rintro ⟨⟨hr, hs⟩, h⟩
    rw [entries hr hs] at h
    refine ⟨hr, hs, ?_, ?_, ?_, ?_⟩
    all_goals first
      | simpa using congr_fun (congr_fun h (0 : Fin 2)) (0 : Fin 2)
      | simpa using congr_fun (congr_fun h (1 : Fin 2)) (1 : Fin 2)
      | simpa using congr_fun (congr_fun h (0 : Fin 2)) (1 : Fin 2)
      | simpa using congr_fun (congr_fun h (1 : Fin 2)) (0 : Fin 2)
  · rintro ⟨hr, hs, hx, hw, hy, hv⟩
    refine ⟨⟨hr, hs⟩, ?_⟩
    rw [entries hr hs]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> assumption

theorem OMA.solution : type_of% @OMA.S_mo_347216_c2.main := by
  intro a b hab z τ x y v w
  let A : ℂ := z - τ * v
  let B : ℂ := conj z - τ * y
  constructor
  · intro h
    by_cases hz : x = 0 ∧ w = 0
    · obtain ⟨hr, hs, _, _, hy, hv⟩ :=
        (solveRoots a b hab z τ x y v w A B rfl (by simp [A, B, hz.1])).mp h
      change y = F a b B + (A - A) * H a b A B at hy
      change v = F a b B + (B - A) * H a b A B at hv
      rw [sub_self, zero_mul, add_zero] at hy
      rw [← hDiff] at hv
      exact Or.inl ⟨A, B, hr, hs, by dsimp [A]; rw [← hv]; ring,
        by dsimp [B]; rw [← hy]; ring, hz.1, hz.2, hy, hv⟩
    · obtain ⟨r, s, ht, hp⟩ := rootFactor A B (x * w)
      obtain ⟨hr, hs, hx, hw, hy, hv⟩ :=
        (solveRoots a b hab z τ x y v w r s ht hp).mp h
      have hH : H a b r s = 1 := by
        by_contra hn
        apply hz
        exact ⟨(mul_eq_zero.mp (show x * (H a b r s - 1) = 0 by linear_combination -hx)).resolve_right
          (sub_ne_zero.mpr hn),
          (mul_eq_zero.mp (show w * (H a b r s - 1) = 0 by linear_combination -hw)).resolve_right
          (sub_ne_zero.mpr hn)⟩
      right
      refine ⟨s, r, A - B, hs, hr, ?_, ?_, hH, ?_, ?_, ?_⟩
      all_goals simp only [hH, mul_one] at hy hv
      all_goals dsimp [A, B] at *
      · linear_combination (1 + (τ : ℂ)) * ht - (τ : ℂ) * (hy + hv)
      · linear_combination (τ : ℂ) * (hy - hv)
      · linear_combination hp - (r + s + (z - τ * v) + (conj z - τ * y)) / 4 * ht
      · linear_combination hy - ht / 2
      · linear_combination hv - ht / 2
  · rintro (⟨r, s, hr, hs, hzr, hzs, hx, hw, hy, hv⟩ |
        ⟨s, r, d, hs, hr, ht, hd, hH, hp, hy, hv⟩)
    · have hA : A = r := by dsimp [A]; rw [hv]; linear_combination -hzr
      have hB : B = s := by dsimp [B]; rw [hy]; linear_combination -hzs
      apply (solveRoots a b hab z τ x y v w r s
        (show r + s = A + B by rw [hA, hB])
        (show r * s = A * B - x * w by rw [hA, hB, hx]; simp)).mpr
      refine ⟨hr, hs, by simp [hx], by simp [hw], ?_, ?_⟩
      · change y = F a b s + (A - r) * H a b r s
        simpa [hA] using hy
      · change v = F a b s + (B - r) * H a b r s
        rwa [hB, ← hDiff]
    · have hA : A = (r + s + d) / 2 := by
        dsimp [A]
        linear_combination -(τ : ℂ) * hv - ht / 2 - hd / 2
      have hB : B = (r + s - d) / 2 := by
        dsimp [B]
        linear_combination -(τ : ℂ) * hy - ht / 2 + hd / 2
      apply (solveRoots a b hab z τ x y v w r s
          (show r + s = A + B by rw [hA, hB]; ring)
          (show r * s = A * B - x * w by rw [hA, hB, hp]; ring)).mpr
      refine ⟨hr, hs, by rw [hH, mul_one], by rw [hH, mul_one], ?_, ?_⟩
      · change y = F a b s + (A - r) * H a b r s
        rw [hA, hH, hy]
        ring
      · change v = F a b s + (B - r) * H a b r s
        rw [hB, hH, hv]
        ring
