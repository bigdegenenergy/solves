import OMAStatements.S_mo_147183_c2

open OMA.S_mo_147183_c2 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_147183_c2.main := by
  intro g hg hn _ hp R c ε δ _ he he' hflat hdec
  obtain ⟨s, hs, hdec⟩ := hdec
  have hz : ft g 0 = ∫ w : ℝ, g w := by simp [ft]
  have ht : |s / 2| ≤ R := by rw [abs_div]; norm_num; linarith
  have h0 := (abs_le.mp (hflat 0 (by simp; positivity))).2
  have h1 := (abs_le.mp (hflat (s / 2) ht)).1
  let a := 1 - 2 * ε
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hl : a * ft g 0 ≤ ft g (s / 2) := by dsimp [a]; linarith
  have hi (t : ℝ) : Integrable (fun w => g w * Real.cos (w * t)) := by
    apply hg.mul_bdd (c := 1) (by fun_prop)
    filter_upwards with w
    simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (w * t)
  have hsq : 0 ≤ ∫ w : ℝ, g w * (Real.cos (w * (s / 2)) - a) ^ 2 :=
    integral_nonneg fun w => mul_nonneg (hn w) (sq_nonneg _)
  have heq : (∫ w : ℝ, g w * (Real.cos (w * (s / 2)) - a) ^ 2) =
      (ft g s + ft g 0) / 2 - (2 * a) * ft g (s / 2) + a ^ 2 * ft g 0 := by
    have point (w : ℝ) :
        g w * (Real.cos (w * (s / 2)) - a) ^ 2 =
          (2⁻¹ * (g w * Real.cos (w * s) + g w) -
            (2 * a) * (g w * Real.cos (w * (s / 2)))) + a ^ 2 * g w := by
      have hd := Real.cos_two_mul (w * (s / 2))
      rw [show 2 * (w * (s / 2)) = w * s by ring] at hd
      rw [hd]
      ring
    simp_rw [point]
    erw [integral_add ((((hi s).add hg).const_mul (2 : ℝ)⁻¹).sub
      ((hi (s / 2)).const_mul (2 * a))) (hg.const_mul (a ^ 2)),
      integral_sub (((hi s).add hg).const_mul (2 : ℝ)⁻¹)
        ((hi (s / 2)).const_mul (2 * a)),
      integral_const_mul, integral_add (hi s) hg, integral_const_mul, integral_const_mul]
    rw [← hz]
    unfold ft
    ring
  rw [heq] at hsq
  have hm := mul_le_mul_of_nonneg_left hl ha
  have hb : (2 * a ^ 2) * ft g 0 ≤ (1 + δ) * ft g 0 := by nlinarith
  exact le_of_mul_le_mul_right hb hp
