import OMAStatements.S_mo_186445_c2

open OMA.S_mo_186445_c2

theorem OMA.solution : type_of% @OMA.S_mo_186445_c2.main := by
  intro u x _
  have rate (w : ℝ → Space) (hw : materialLine u x w) :
      deriv (fun t => ‖w t‖ ^ 2) 0 = 2 * strain u x (w 0) (w 0) := by
    have h := hw.2.norm_sq
    rw [h.deriv]
    unfold strain
    rw [real_inner_comm (fderiv ℝ u x (w 0)) (w 0)]
    ring
  have line (v : Space) (hv : v ≠ 0) :
      materialLine u x (fun t : ℝ => v + t • fderiv ℝ u x v) := by
    constructor
    · simpa using hv
    · convert
        (hasDerivAt_const (0 : ℝ) v).add
          ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ u x v)) using 1 <;> first | rfl | simp
  constructor
  · constructor
    · intro h w hw
      rw [rate w hw]
      linarith [h (w 0) hw.1]
    · intro h v hv
      have hl := line v hv
      have hs := h _ hl
      rw [rate _ hl] at hs
      simp only [zero_smul, add_zero] at hs
      linarith
  · constructor
    · intro h w hw
      rw [rate w hw]
      linarith [h (w 0) hw.1]
    · intro h v hv
      have hl := line v hv
      have hs := h _ hl
      rw [rate _ hl] at hs
      simp only [zero_smul, add_zero] at hs
      linarith
