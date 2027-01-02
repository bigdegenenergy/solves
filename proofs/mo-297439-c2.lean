import OMAStatements.S_mo_297439_c2

open OMA.S_mo_297439_c2
open scoped BigOperators Classical

private noncomputable def cross (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im
private noncomputable def skew (a b : ℂ) : ℝ := a.im * b.re - a.re * b.im
private noncomputable def csq (a : ℂ) : ℝ := a.re ^ 2 + a.im ^ 2
private noncomputable def F (z : Fin 3 → ℂ) : Fin 5 → ℝ :=
  ![cross (z 1) (z 2), csq (z 1) - csq (z 0), skew (z 1) (z 0),
    csq (z 2) - csq (z 0), skew (z 2) (z 0)]

private lemma csq_nonneg (a : ℂ) : 0 ≤ csq a := by unfold csq; positivity
private lemma sq_zero (a : ℂ) : csq a = 0 → a = 0 := by
  intro h
  unfold csq at h
  apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im]
  · exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by nlinarith [show 0 ≤ a.im ^ 2 by positivity])
  · exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by nlinarith [show 0 ≤ a.re ^ 2 by positivity])

private lemma components : HermitianComponents (m := 2) F := by
  classical
  intro k
  let A : Fin 5 → Matrix (Fin 3) (Fin 3) ℂ :=
    ![!![0,0,0;0,0,1/2;0,1/2,0],
      !![-1,0,0;0,1,0;0,0,0],
      !![0,Complex.I/2,0;-Complex.I/2,0,0;0,0,0],
      !![-1,0,0;0,0,0;0,0,1],
      !![0,0,Complex.I/2;0,0,0;-Complex.I/2,0,0]]
  refine ⟨A k, ?_, ?_⟩
  · intro i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> norm_num [A, Complex.div_re, Complex.div_im, Complex.star_def]
  · intro z
    fin_cases k <;> apply Complex.ext <;>
      norm_num [A, F, csq, skew, cross, pow_two, Fin.sum_univ_succ, Complex.mul_re,
        Complex.mul_im, Complex.div_re, Complex.div_im, Complex.star_def] <;> ring

private lemma cross_identity (a b c : ℂ) :
    cross a b * csq c = cross a c * cross b c + skew a c * skew b c := by
  unfold cross csq skew
  ring

private lemma pair_identity (a b : ℂ) :
    cross a b ^ 2 + skew a b ^ 2 = csq a * csq b := by
  unfold cross skew csq
  ring

private lemma nonvanish (z : Fin 3 → ℂ) (hz : z ≠ 0) : F z ≠ 0 := by
  intro h
  have h0 := congrFun h (0 : Fin 5)
  have h1 := congrFun h (1 : Fin 5)
  have h2 := congrFun h (2 : Fin 5)
  have h3 := congrFun h (3 : Fin 5)
  have h4 := congrFun h (4 : Fin 5)
  simp [F] at h0 h1 h2 h3 h4
  have ha := cross_identity (z 1) (z 2) (z 0)
  rw [h0, h2, h4] at ha
  simp at ha
  have hb := pair_identity (z 1) (z 0)
  have hc := pair_identity (z 2) (z 0)
  have he : csq (z 0) = 0 := by
    rcases ha with hh | hh
    · rw [hh, h2, sub_eq_zero.mp h1] at hb
      exact (mul_eq_zero.mp (by simpa using hb.symm)).elim id id
    · rw [hh, h4, sub_eq_zero.mp h3] at hc
      exact (mul_eq_zero.mp (by simpa using hc.symm)).elim id id
  apply hz
  funext i
  fin_cases i
  · exact sq_zero _ he
  · exact sq_zero _ (sub_eq_zero.mp h1 |>.trans he)
  · exact sq_zero _ (sub_eq_zero.mp h3 |>.trans he)

private noncomputable def p : Fin 2 → ℂ := ![1, 1]
private noncomputable def n : Fin 2 → ℂ := ![-1, -1]

private lemma cons_two (a : ℂ) (w : Fin 2 → ℂ) : Fin.cons (α := fun _ : Fin 3 ↦ ℂ) a w 2 = w 1 := rfl

private lemma fibers (w : Fin 2 → ℂ) :
    w ∈ ({p, n} : Finset (Fin 2 → ℂ)) ↔ north (m := 2) (F (Fin.cons (1 : ℂ) w)) := by
  classical
  simp only [Finset.mem_insert, Finset.mem_singleton, north, Fin.forall_fin_succ]
  simp [F, csq, skew, cross, cons_two]
  constructor
  · rintro (rfl | rfl) <;> norm_num [p, n]
  · rintro ⟨hp, h1, h2, h3, h4⟩
    simp [h2, h4] at hp h1 h3
    have ha : (w 0).re = 1 ∨ (w 0).re = -1 := by
      apply mul_eq_zero.mp (show ((w 0).re - 1) * ((w 0).re + 1) = 0 by linarith) |>.imp
      · intro h; linarith
      · intro h; linarith
    have hb : (w 1).re = 1 ∨ (w 1).re = -1 := by
      apply mul_eq_zero.mp (show ((w 1).re - 1) * ((w 1).re + 1) = 0 by linarith) |>.imp
      · intro h; linarith
      · intro h; linarith
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · left; funext i; fin_cases i <;> apply Complex.ext <;> simp [p, ha, hb, h2, h4]
    · rw [ha, hb] at hp; norm_num at hp
    · rw [ha, hb] at hp; norm_num at hp
    · right; funext i; fin_cases i <;> apply Complex.ext <;> simp [n, ha, hb, h2, h4]

private lemma outside (z : Fin 3 → ℂ) (h : north (m := 2) (F z)) : z 0 ≠ 0 := by
  intro hz
  have h1 := h.2 0
  have h3 := h.2 2
  have hp := h.1
  simp [F, hz, csq] at h1 h3
  have ha : z 1 = 0 := sq_zero _ (by simpa [csq] using h1)
  simpa [F, cross, ha] using hp

private lemma scale (r : ℝ) (z : Fin 3 → ℂ) : F (r • z) = r ^ 2 • F z := by
  funext i
  fin_cases i <;> simp [F, csq, cross, skew, Pi.smul_apply, Complex.smul_re, Complex.smul_im] <;> ring

private lemma proper : IsProperMap F := by
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, csq, skew, cross] <;> fun_prop
  obtain ⟨u, hu, hm⟩ := (isCompact_sphere (0 : Fin 3 → ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hF.norm.continuousOn
  have hu' : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  let c := ‖F u‖
  have hc : 0 < c := by
    apply norm_pos_iff.mpr (nonvanish u _)
    intro h
    simp [h] at hu'
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hF, fun K hK ↦ ?_⟩
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  apply (isCompact_closedBall 0 (max 1 (C / c))).of_isClosed_subset (hK.isClosed.preimage hF)
  intro z hz
  change F z ∈ K at hz
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_cases hsmall : ‖z‖ ≤ 1
  · exact hsmall.trans (le_max_left _ _)
  have hzpos : 0 < ‖z‖ := by linarith
  let v := ‖z‖⁻¹ • z
  have hv : v ∈ Metric.sphere (0 : Fin 3 → ℂ) 1 := by
    simp [v, Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos (inv_pos.mpr hzpos),
      inv_mul_cancel₀ hzpos.ne']
  have hvz : ‖z‖ • v = z := by simp [v, smul_smul, hzpos.ne']
  have he : ‖F z‖ = ‖z‖ ^ 2 * ‖F v‖ := by
    rw [← hvz, scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hvz]
  have hcv : c ≤ ‖F v‖ := hm hv
  apply le_trans ?_ (le_max_right _ _)
  apply (le_div_iff₀ hc).mpr
  have hh := mul_le_mul_of_nonneg_left hcv (show 0 ≤ ‖z‖ ^ 2 by positivity)
  have hh' := hC _ hz
  rw [he] at hh'
  have hzsq : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right hzsq hc.le).trans (hh.trans hh')

private lemma dquad (a b c d : ℝ) :
    deriv (fun t : ℝ ↦ (a + t * b)^2 + (c + t * d)^2 - 1) 0 = 2*a*b + 2*c*d := by
  have h (x y : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t * y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  have H := (((h a b).pow 2).add ((h c d).pow 2)).sub_const 1
  simpa [mul_assoc] using H.deriv

private lemma dlin (a b : ℝ) : deriv (fun t : ℝ ↦ a + t * b) 0 = b := by
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).deriv

private lemma dreal (x : ℝ) : deriv (fun t : ℝ ↦ (x + t)^2 - 1) 0 = 2*x := by
  simpa using dquad x 1 0 0

private lemma det_real (x : ℝ) :
    (jacobian (m := 2) F (![(x : ℂ), (x : ℂ)])).det = (2*x)^2 := by
  have h : jacobian (m := 2) F (![(x : ℂ), (x : ℂ)]) =
      Matrix.diagonal (![2*x, 1, 2*x, 1] : Fin 4 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [jacobian, F, direction, csq, skew, Matrix.diagonal, Fin.succ, cons_two,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, dquad, dlin, dreal, deriv_const]
  rw [h, Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]
  ring

private lemma determinant (w : Fin 2 → ℂ) (hw : w = p ∨ w = n) :
    (jacobian (m := 2) F w).det = 4 := by
  rcases hw with rfl | rfl
  · simpa [p] using (det_real 1).trans (show (2 * (1 : ℝ)) ^ 2 = 4 by norm_num)
  · have h := det_real (-1 : ℝ)
    norm_num at h
    exact h

theorem OMA.solution : type_of% @OMA.S_mo_297439_c2.main := by
  classical
  refine ⟨2, le_rfl, F, components, proper, nonvanish, ?_⟩
  refine ⟨1, F, {p,n}, by simp, by simp, outside, fibers, ?_, ?_⟩
  · intro w hw
    rw [determinant w (by simpa using hw)]
    norm_num
  · have hpn : p ≠ n := by
      intro h
      have h' := congrArg (fun x : Fin 2 → ℂ => (x 0).re) h
      norm_num [p, n] at h'
    rw [Finset.sum_insert (by simpa using hpn), Finset.sum_singleton,
      determinant p (Or.inl rfl), determinant n (Or.inr rfl)]
    norm_num
