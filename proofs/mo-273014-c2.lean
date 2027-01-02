import OMAStatements.S_mo_273014_c2

open OMA.S_mo_273014_c2

theorem OMA.solution : type_of% @OMA.S_mo_273014_c2.main := by
  intro r R hr hrR u hlu huu
  have hR : 0 < R := hr.trans hrR
  have hrad : 0 < 1 - u ^ 2 := by
    nlinarith [mul_pos (show 0 < 1 + u by linarith) (show 0 < 1 - u by linarith)]
  let a := Real.sqrt (1 - u ^ 2)
  have ha : 0 < a := Real.sqrt_pos.2 hrad
  have ha2 : a ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hrad.le
  change sq R u (2 * R * a) = R ^ 2 ∧
    (∀ t ∈ Set.Ioo 0 (2 * R * a), sq R u t < R ^ 2) ∧
    ((∀ t ∈ Set.Icc 0 (2 * R * a), r ^ 2 < sq R u t) ↔ r < R * |u|)
  have hsum : a ^ 2 + u ^ 2 = 1 := by linarith
  have hsq (t : ℝ) : sq R u t = R ^ 2 + t * (t - 2 * R * a) := by
    change (R - a * t) ^ 2 + (u * t) ^ 2 = _
    calc
      _ = R ^ 2 - 2 * R * a * t + (a ^ 2 + u ^ 2) * t ^ 2 := by ring
      _ = _ := by rw [hsum]; ring
  have hmin (t : ℝ) : sq R u t = (t - R * a) ^ 2 + (R * |u|) ^ 2 := by
    rw [hsq, mul_pow, sq_abs]
    calc
      _ = (t - R * a) ^ 2 + R ^ 2 * (1 - a ^ 2) := by ring
      _ = _ := by rw [ha2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hsq]
    ring
  · intro t ht
    rw [hsq]
    have hneg := mul_neg_of_pos_of_neg ht.1 (sub_neg.mpr ht.2)
    linarith
  · have hb : 0 ≤ R * |u| := mul_nonneg hR.le (abs_nonneg u)
    have hm : 0 ≤ R * a := (mul_pos hR ha).le
    constructor
    · intro h
      have hmid : R * a ∈ Set.Icc 0 (2 * R * a) := ⟨hm, by linarith⟩
      have hs := h (R * a) hmid
      rw [hmin, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add] at hs
      by_contra! hn
      have hp := mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ r + R * |u| by linarith)
      nlinarith only [hs, hp]
    · intro h t _
      have hp := mul_pos (sub_pos.mpr h) (show 0 < R * |u| + r by linarith)
      rw [hmin]
      nlinarith only [hp, sq_nonneg (t - R * a)]
