import OMAStatements.S_mse_3142145_c2

open OMA.S_mse_3142145_c2
open Filter Topology
open Matrix hiding J
open scoped Matrix

private def f (x : Space 2) : Space 2 := ![x 0 + 1, x 1 + x 0 ^ 2]
private def g (x : Space 2) : Space 2 := ![x 0 - 1, x 1 - (x 0 - 1) ^ 2]

private theorem polyf : PolyMap f := by
  intro i
  fin_cases i
  · exact ⟨MvPolynomial.X 0 + 1, fun x => by simp [f]⟩
  · exact ⟨MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2, fun x => by simp [f]⟩

private theorem polyg : PolyMap g := by
  intro i
  fin_cases i
  · exact ⟨MvPolynomial.X 0 - 1, fun x => by simp [g]⟩
  · exact ⟨MvPolynomial.X 1 - (MvPolynomial.X 0 - 1) ^ 2, fun x => by simp [g]⟩

private theorem diffEval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun x : Space n => p.eval x) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using
      (differentiable_const (c := a) : Differentiable ℂ (fun _ : Space n => a))
  | add p q hp hq =>
      simp only [MvPolynomial.eval_add]
      exact hp.add hq
  | mul_X p i hp =>
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      exact hp.mul
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).differentiable

private theorem df (x : Space 2) : J f x = !![1, 0; 2 * x 0, 1] := by
  have h₀ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt (x := x)
  have h₁ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt (x := x)
  let L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ)
  have h : HasFDerivAt f (ContinuousLinearMap.pi ![L 0, L 1 + (2 * x 0) • L 0]) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact h₀.add_const 1
    · have h := h₁.add (h₀.pow 2)
      change HasFDerivAt (fun z : Space 2 => z 1 + z 0 ^ 2) _ x at h
      simpa [f, L, nsmul_eq_mul] using h
  rw [J, h.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix'_apply, L, Pi.single_apply]

private theorem dg (x : Space 2) : J g x = !![1, 0; -(2 * (x 0 - 1)), 1] := by
  have h₀ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt (x := x)
  have h₁ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt (x := x)
  let L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ)
  have h : HasFDerivAt g (ContinuousLinearMap.pi ![L 0, L 1 - (2 * (x 0 - 1)) • L 0]) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact h₀.sub_const 1
    · have h := h₁.sub ((h₀.sub_const 1).pow 2)
      change HasFDerivAt (fun z : Space 2 => z 1 - (z 0 - 1) ^ 2) _ x at h
      simpa [g, L, nsmul_eq_mul] using h
  rw [J, h.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix'_apply, L, Pi.single_apply]

theorem OMA.solution : type_of% @OMA.S_mse_3142145_c2.main := by
  constructor
  · intro n F G c hp hc hd y hg hinv
    have hf : DifferentiableAt ℂ F (G y) := by
      apply differentiableAt_pi.mpr
      intro i
      obtain ⟨p, hp⟩ := hp i
      have he : (fun x => F x i) = fun x => p.eval x := funext hp
      rw [he]
      exact (diffEval p).differentiableAt
    have hcomp := hf.hasFDerivAt.comp y hg.hasFDerivAt
    have hinv' : F ∘ G =ᶠ[𝓝 y] id := hinv
    have heq := (hcomp.congr_of_eventuallyEq hinv'.symm).fderiv
    have hm : J F (G y) * J G y = 1 := by
      rw [J, J, ← LinearMap.toMatrix'_comp]
      change LinearMap.toMatrix' ((fderiv ℂ F (G y)).comp (fderiv ℂ G y)).toLinearMap = 1
      rw [← heq, fderiv_id]
      simp
    have ha := congrArg (fun M => (J F (G y)).adjugate * M) hm
    rw [mul_one, ← mul_assoc, adjugate_mul, hd, smul_mul_assoc, one_mul] at ha
    rw [← ha, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · refine ⟨f, g, polyf, polyg, ?_, ?_, ?_, ?_⟩
    · intro x
      ext i
      fin_cases i <;> simp [f, g]
    · intro x
      ext i
      fin_cases i <;> simp [f, g]
    · intro x
      rw [df, Matrix.det_fin_two]
      simp
    · intro y h
      rw [dg, df, Matrix.adjugate_fin_two] at h
      have he := congrFun (congrFun h 1) 0
      simp at he
