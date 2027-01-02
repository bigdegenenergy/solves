import OMAStatements.S_mse_2077302_c3

/-!
Disproof of the piecewise-linearity conjecture `OMA.S_mse_2077302_c3.main`.

For the parameters `V = 20`, `W = 6`, `p = 7`, `h = 5`, we construct a regular
simultaneous solution `(X₀, Y₀)` where `X₀ w = some 0` on `[0, 6]` and
`Y₀ v = some (min (max ((v - 9) / 2) 0) 4)` on `[7, 20]` (and `none` on
`[0, 7)`). Both objectives are strictly positive and uniquely maximized on
their entire interiors `[0, 6)` and `(7, 20]`, both functions are monotone and
continuous on their feasible domains, yet `Y₀` takes values `1, 4, 4` at
`v = 11, 17, 20`, which is incompatible with `max (a + b * v) 0` for any real
constants `a, b`.

The helper lemma `strictIntegral_Icc` adapts the strict-integral pattern from
`mse-2077302-c2`.
-/

namespace OMA.P_mse_2077302_c3

open Set MeasureTheory OMA.S_mse_2077302_c3

noncomputable section

def yVal (v : ℝ) : ℝ :=
  min (max ((v - 9) / 2) 0) 4

def X₀ (_ : ℝ) : Option ℝ :=
  some 0

def Y₀ (v : ℝ) : Option ℝ :=
  if 7 ≤ v then some (yVal v) else none

lemma yVal_nonneg (v : ℝ) : 0 ≤ yVal v := by
  unfold yVal
  exact le_min (le_max_right _ _) (by norm_num)

lemma yVal_le_four (v : ℝ) : yVal v ≤ 4 := by
  unfold yVal
  exact min_le_right _ _

lemma yVal_mono : Monotone yVal := by
  intro v₁ v₂ hle
  unfold yVal
  exact min_le_min_right 4 (max_le_max_right 0 (by linarith))

lemma yVal_cont : Continuous yVal := by
  unfold yVal
  fun_prop

lemma yVal_le_sub (v : ℝ) (hv : 7 ≤ v) : yVal v ≤ v - 7 := by
  unfold yVal
  exact (min_le_left _ _).trans (max_le (by linarith) (by linarith))

lemma yVal_11 : yVal 11 = 1 := by
  unfold yVal
  norm_num

lemma yVal_17 : yVal 17 = 4 := by
  unfold yVal
  norm_num

lemma yVal_19 : yVal 19 = 4 := by
  unfold yVal
  norm_num

lemma yVal_20 : yVal 20 = 4 := by
  unfold yVal
  norm_num

lemma feasibleY_iff (v : ℝ) : FeasibleY 6 7 5 X₀ v ↔ 7 ≤ v := by
  constructor
  · rintro ⟨y, hy, w, _, x, hx, _, hhi⟩
    cases hx
    linarith
  · intro hv
    exact ⟨0, le_rfl, 0, ⟨le_rfl, by norm_num⟩, 0, rfl, by norm_num, by linarith⟩

lemma feasibleX_of_le {w : ℝ} (hw : w ≤ 6) : FeasibleX 20 7 5 Y₀ w := by
  refine ⟨0, le_rfl, 20, ⟨by norm_num, le_rfl⟩, 4, ?_, by norm_num, by linarith⟩
  simp [Y₀, yVal_20]
  norm_num

lemma gc_eval (y v : ℝ) (hy : 0 ≤ y) :
    Gc 6 7 5 X₀ y v = (1 / 6) * (min 6 (y + 2) * max (v - 7 - y) 0) := by
  unfold Gc
  congr 1
  trans ∫ w in Icc (0 : ℝ) 6, (Iic (y + 2)).indicator (fun _ => max (v - 7 - y) 0) w
  · apply integral_congr_ae
    filter_upwards with w
    have hcond : y + 7 - 5 = y + 2 := by ring
    simp [X₀, indicator, mem_Iic, hcond]
  · have hEq : Icc (0 : ℝ) 6 ∩ Iic (y + 2) = Icc (0 : ℝ) (min 6 (y + 2)) := by
      ext w
      simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]
      tauto
    rw [setIntegral_indicator measurableSet_Iic, hEq, setIntegral_const,
      Real.volume_real_Icc, sub_zero,
      max_eq_left (le_min (by norm_num) (by linarith)), smul_eq_mul]

lemma buyer_strict_lt {v : ℝ} (hv : 7 < v) :
    0 < Gc 6 7 5 X₀ (yVal v) v ∧
      ∀ t ≥ 0, t ≠ yVal v → Gc 6 7 5 X₀ t v < Gc 6 7 5 X₀ (yVal v) v := by
  by_cases h1 : v ≤ 9
  · have hy : yVal v = 0 := by
      unfold yVal
      rw [max_eq_right (by linarith), min_eq_left (by norm_num)]
    have hval : Gc 6 7 5 X₀ (yVal v) v = (1 / 6) * (2 * (v - 7)) := by
      rw [hy, gc_eval 0 v le_rfl, zero_add, min_eq_right (by norm_num),
        sub_zero, max_eq_left (by linarith)]
    have hpos : 0 < Gc 6 7 5 X₀ (yVal v) v := by
      rw [hval]
      nlinarith
    refine ⟨hpos, fun t ht hne => ?_⟩
    rw [hy] at hne
    have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
    rw [gc_eval t v ht, hval]
    by_cases hm : v - 7 - t ≤ 0
    · rw [max_eq_right hm, mul_zero, mul_zero]
      nlinarith
    · have hm' : 0 < v - 7 - t := not_le.mp hm
      rw [max_eq_left hm'.le]
      have hmin : min 6 (t + 2) ≤ t + 2 := min_le_right _ _
      nlinarith
  · have h1' : 9 < v := not_le.mp h1
    by_cases h2 : v ≤ 17
    · have hy : yVal v = (v - 9) / 2 := by
        unfold yVal
        rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      have hval : Gc 6 7 5 X₀ (yVal v) v = (1 / 6) * (((v - 5) / 2) * ((v - 5) / 2)) := by
        rw [hy, gc_eval _ v (by linarith),
          show (v - 9) / 2 + 2 = (v - 5) / 2 by ring,
          min_eq_right (by linarith),
          show v - 7 - (v - 9) / 2 = (v - 5) / 2 by ring,
          max_eq_left (by linarith)]
      have hpos : 0 < Gc 6 7 5 X₀ (yVal v) v := by
        rw [hval]
        nlinarith
      refine ⟨hpos, fun t ht hne => ?_⟩
      rw [hy] at hne
      rw [gc_eval t v ht, hval]
      by_cases hm : v - 7 - t ≤ 0
      · rw [max_eq_right hm, mul_zero, mul_zero]
        nlinarith
      · have hm' : 0 < v - 7 - t := not_le.mp hm
        rw [max_eq_left hm'.le]
        have hmin : min 6 (t + 2) ≤ t + 2 := min_le_right _ _
        have hsq : 0 < (t - (v - 9) / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        nlinarith
    · have h2' : 17 < v := not_le.mp h2
      have hy : yVal v = 4 := by
        unfold yVal
        rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      have hval : Gc 6 7 5 X₀ (yVal v) v = (1 / 6) * (6 * (v - 11)) := by
        rw [hy, gc_eval 4 v (by norm_num),
          show (4 : ℝ) + 2 = 6 by norm_num, min_self,
          show v - 7 - 4 = v - 11 by ring, max_eq_left (by linarith)]
      have hpos : 0 < Gc 6 7 5 X₀ (yVal v) v := by
        rw [hval]
        nlinarith
      refine ⟨hpos, fun t ht hne => ?_⟩
      rw [hy] at hne
      rw [gc_eval t v ht, hval]
      by_cases hm : v - 7 - t ≤ 0
      · rw [max_eq_right hm, mul_zero, mul_zero]
        nlinarith
      · have hm' : 0 < v - 7 - t := not_le.mp hm
        rw [max_eq_left hm'.le]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmin : min 6 (t + 2) ≤ t + 2 := min_le_right _ _
          nlinarith
        · have hmin : min 6 (t + 2) ≤ 6 := min_le_left _ _
          nlinarith

lemma buyer_opt (v : ℝ) (hv : 7 ≤ v) :
    StrictOptimal (fun t => Gc 6 7 5 X₀ t v) (yVal v) ∧
      (7 < v → 0 < Gc 6 7 5 X₀ (yVal v) v) := by
  rcases eq_or_lt_of_le hv with rfl | hlt
  · have hzero : ∀ t ≥ 0, Gc 6 7 5 X₀ t 7 = 0 := by
      intro t ht
      rw [gc_eval t 7 ht, max_eq_right (by linarith), mul_zero, mul_zero]
    refine ⟨⟨yVal_nonneg 7, fun t ht => ?_, ?_⟩, fun h => (lt_irrefl _ h).elim⟩
    · dsimp only
      rw [hzero t ht, hzero (yVal 7) (yVal_nonneg 7)]
    · rintro ⟨t, ht, hpos⟩
      dsimp only at hpos
      rw [hzero t ht] at hpos
      exact (lt_irrefl _ hpos).elim
  · obtain ⟨hpos, hstrict⟩ := buyer_strict_lt hlt
    refine ⟨⟨yVal_nonneg v, fun t ht => ?_, fun _ => hstrict⟩, fun _ => hpos⟩
    by_cases h : t = yVal v
    · subst h
      exact le_rfl
    · exact (hstrict t ht h).le

def sGain (x w v : ℝ) : ℝ :=
  max (yVal v + 2 - x - w) 0

lemma sGain_cont (x w : ℝ) : Continuous (sGain x w) := by
  unfold sGain
  have hcont := yVal_cont
  fun_prop

lemma gs_eval (x w : ℝ) (hx : 0 ≤ x) :
    Gs 20 7 5 Y₀ x w = (1 / 20) * ∫ v in Icc (7 : ℝ) 20, sGain x w v := by
  unfold Gs
  congr 1
  trans ∫ v in Icc (0 : ℝ) 20, (Ici (7 : ℝ)).indicator (sGain x w) v
  · apply integral_congr_ae
    filter_upwards with v
    simp only [Y₀, indicator, mem_Ici, sGain]
    by_cases hv : 7 ≤ v
    · have hcond : 0 ≤ v + x - 7 - yVal v := by linarith [yVal_le_sub v hv]
      simp [hv, hcond, show yVal v + 7 - 5 - x - w = yVal v + 2 - x - w by ring]
    · simp [hv]
  · have hEq : Icc (0 : ℝ) 20 ∩ Ici (7 : ℝ) = Icc (7 : ℝ) 20 := by
      ext v
      simp only [mem_inter_iff, mem_Icc, mem_Ici]
      exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨by linarith [a.1], a.2⟩, a.1⟩⟩
    rw [setIntegral_indicator measurableSet_Ici, hEq]

lemma strictIntegral_Icc {f g : ℝ → ℝ} {a b c : ℝ} (hca : a < c) (hcb : c < b)
    (hf : Continuous f) (hg : Continuous g) (hle : ∀ v, f v ≤ g v)
    (hlt : f c < g c) :
    (∫ v in Icc a b, f v) < ∫ v in Icc a b, g v := by
  have fi : IntegrableOn f (Icc a b) := hf.continuousOn.integrableOn_Icc
  have gi : IntegrableOn g (Icc a b) := hg.continuousOn.integrableOn_Icc
  rw [← sub_pos, ← integral_sub gi fi]
  apply (integral_pos_iff_support_of_nonneg (fun v => sub_nonneg.mpr (hle v))
    (gi.sub fi)).mpr
  rw [Measure.restrict_apply' measurableSet_Icc]
  obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.mp (isOpen_lt hf hg) c hlt
  let δ := min ε (b - c)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr hcb)
  have hsub : Ioo c (c + δ) ⊆ Function.support (fun v => g v - f v) ∩ Icc a b := by
    rintro v ⟨hv1, hv2⟩
    have hdist : dist v c < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hv1)]
      exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
    have hfg : f v < g v := hε' hdist
    have hvb : v ≤ b := le_trans hv2.le (by linarith [min_le_right ε (b - c)])
    exact ⟨(sub_pos.mpr hfg).ne', by linarith, hvb⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; simp [hδ]) (measure_mono hsub)

lemma seller_opt (w : ℝ) (hw : w ≤ 6) :
    StrictOptimal (fun t => Gs 20 7 5 Y₀ t w) 0 ∧
      (w < 6 → 0 < Gs 20 7 5 Y₀ 0 w) := by
  have hmono : ∀ t ≥ 0, ∀ v, sGain t w v ≤ sGain 0 w v := by
    intro t ht v
    unfold sGain
    exact max_le_max (by linarith) le_rfl
  have hle : ∀ t ≥ 0, Gs 20 7 5 Y₀ t w ≤ Gs 20 7 5 Y₀ 0 w := by
    intro t ht
    rw [gs_eval t w ht, gs_eval 0 w le_rfl]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_on (sGain_cont t w).continuousOn.integrableOn_Icc
        (sGain_cont 0 w).continuousOn.integrableOn_Icc measurableSet_Icc
        (fun v _ => hmono t ht v))
      (by norm_num)
  rcases eq_or_lt_of_le hw with rfl | hlt
  · have hzero : ∀ t ≥ 0, Gs 20 7 5 Y₀ t 6 = 0 := by
      intro t ht
      rw [gs_eval t 6 ht]
      have h0 : ∀ v, sGain t 6 v = 0 := by
        intro v
        unfold sGain
        exact max_eq_right (by linarith [yVal_le_four v])
      simp [h0]
    refine ⟨⟨le_rfl, hle, ?_⟩, fun h => (lt_irrefl _ h).elim⟩
    rintro ⟨t, ht, hpos⟩
    dsimp only at hpos
    rw [hzero t ht] at hpos
    exact (lt_irrefl _ hpos).elim
  · have hstrict : ∀ t ≥ 0, t ≠ 0 → Gs 20 7 5 Y₀ t w < Gs 20 7 5 Y₀ 0 w := by
      intro t ht hne
      have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
      rw [gs_eval t w ht, gs_eval 0 w le_rfl]
      apply mul_lt_mul_of_pos_left _ (by norm_num : (0 : ℝ) < 1 / 20)
      apply strictIntegral_Icc (c := 19) (by norm_num) (by norm_num)
        (sGain_cont t w) (sGain_cont 0 w) (hmono t ht)
      unfold sGain
      rw [yVal_19, sub_zero]
      apply lt_of_lt_of_le _ (le_max_left _ _)
      exact max_lt (by linarith) (by linarith)
    have hpos : 0 < Gs 20 7 5 Y₀ 0 w := by
      have hnn : 0 ≤ Gs 20 7 5 Y₀ 1 w := by
        rw [gs_eval 1 w zero_le_one]
        exact mul_nonneg (by norm_num) (integral_nonneg (fun _ => le_max_right _ _))
      exact lt_of_le_of_lt hnn (hstrict 1 zero_le_one one_ne_zero)
    exact ⟨⟨le_rfl, hle, fun _ => hstrict⟩, fun _ => hpos⟩

lemma counterexample_regular : IsRegularSolution 20 6 7 5 X₀ Y₀ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hfx : FeasibleX 20 7 5 Y₀ w := feasibleX_of_le hw.2
    refine ⟨fun h => (h hfx).elim, fun _ => ?_⟩
    obtain ⟨hopt, hpos⟩ := seller_opt w hw.2
    refine ⟨0, rfl, hopt, ?_⟩
    rintro ⟨w', hw', hlt, _⟩
    exact hpos (lt_of_lt_of_le hlt hw'.2)
  · intro v hv
    have hfy := feasibleY_iff v
    refine ⟨fun h => if_neg (mt hfy.mpr h), fun h => ?_⟩
    have hv7 : 7 ≤ v := hfy.mp h
    obtain ⟨hopt, hpos⟩ := buyer_opt v hv7
    refine ⟨yVal v, if_pos hv7, hopt, ?_⟩
    rintro ⟨v', _, hlt, hv'f⟩
    exact hpos (lt_of_le_of_lt ((feasibleY_iff v').mp hv'f) hlt)
  · refine ⟨0, ⟨le_rfl, by norm_num⟩, 0, rfl, (seller_opt 0 (by norm_num)).2 (by norm_num)⟩
  · refine ⟨11, ⟨by norm_num, by norm_num⟩, yVal 11, if_pos (by norm_num),
      (buyer_opt 11 (by norm_num)).2 (by norm_num)⟩
  · intro w₁ _ w₂ _ _ x₁ x₂ hx₁ hx₂
    cases hx₁
    cases hx₂
    exact le_rfl
  · intro v₁ _ v₂ _ hle y₁ y₂ hy₁ hy₂
    unfold Y₀ at hy₁ hy₂
    split at hy₁
    · split at hy₂
      · cases hy₁
        cases hy₂
        exact yVal_mono hle
      · cases hy₂
    · cases hy₁
  · exact ⟨fun _ => 0, continuous_const, fun w _ x hx => by cases hx; rfl⟩
  · refine ⟨yVal, yVal_cont, fun v _ y hy => ?_⟩
    unfold Y₀ at hy
    split at hy
    · cases hy
      rfl
    · cases hy

end

end OMA.P_mse_2077302_c3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2077302_c3.main) := by
  intro hmain
  obtain ⟨a, b, c, d, _, hY⟩ :=
    hmain 20 6 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      OMA.P_mse_2077302_c3.X₀ OMA.P_mse_2077302_c3.Y₀
      OMA.P_mse_2077302_c3.counterexample_regular
  have h11 : (1 : ℝ) = max (a + b * 11) 0 :=
    hY 11 (by norm_num) 1 (by simp [OMA.P_mse_2077302_c3.Y₀, OMA.P_mse_2077302_c3.yVal_11]; norm_num)
  have h17 : (4 : ℝ) = max (a + b * 17) 0 :=
    hY 17 (by norm_num) 4 (by simp [OMA.P_mse_2077302_c3.Y₀, OMA.P_mse_2077302_c3.yVal_17]; norm_num)
  have h20 : (4 : ℝ) = max (a + b * 20) 0 :=
    hY 20 (by norm_num) 4 (by simp [OMA.P_mse_2077302_c3.Y₀, OMA.P_mse_2077302_c3.yVal_20]; norm_num)
  have eq_of_max : ∀ {r z : ℝ}, 0 < r → r = max z 0 → z = r := by
    intro r z hr h
    rcases max_choice z 0 with e | e <;> linarith
  have e11 := eq_of_max (by norm_num) h11
  have e17 := eq_of_max (by norm_num) h17
  have e20 := eq_of_max (by norm_num) h20
  linarith
