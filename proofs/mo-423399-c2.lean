import OMAStatements.S_mo_423399_c2

open OMA.S_mo_423399_c2
open Filter Asymptotics
open scoped Topology

private noncomputable def remainder (v : ℝ → ℝ) (x : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  v (x + h) - taylorWithinEval v n Set.univ x (x + h)

private theorem expansion (n : ℕ) (v : ℝ → ℝ) (x : ℝ)
    (hv : ContDiff ℝ (↑(n + 1 : ℕ)) v) :
    remainder v x n =O[𝓝 0] (fun h : ℝ => h ^ (n + 1)) := by
  have ht : Tendsto (fun h : ℝ => x + h) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun h : ℝ => x + h) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have H := (taylor_isLittleO_univ (x₀ := x) hv).isBigO.comp_tendsto ht
  have H' : remainder v x (n + 1) =O[𝓝 0] (fun h : ℝ => h ^ (n + 1)) := by
    unfold remainder
    simpa only [Function.comp_def, add_sub_cancel_left] using H
  refine (H'.add ((isBigO_refl _ _).const_mul_left
    ((((n + 1 : ℝ) * n.factorial)⁻¹) * iteratedDeriv (n + 1) v x))).congr_left ?_
  intro h
  simp only [remainder, taylorWithinEval_succ, add_sub_cancel_left, smul_eq_mul,
    iteratedDerivWithin_univ]
  ring

private theorem scaled {A : ℝ → ℝ} {n : ℕ}
    (H : A =O[𝓝 0] (fun h : ℝ => h ^ n)) (a : ℝ) (m : ℕ) (hm : 0 < m) :
    (fun h : ℝ => A (a * h ^ m)) =O[𝓝 0] (fun h : ℝ => h ^ (m * n)) := by
  have ht : Tendsto (fun h : ℝ => a * h ^ m) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => a * h ^ m) := by fun_prop
    simpa [zero_pow (Nat.ne_of_gt hm)] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  refine (H.comp_tendsto ht).trans ?_
  simpa [Function.comp_def, mul_pow, ← pow_mul] using
    ((isBigO_refl (fun h : ℝ => h ^ (m * n)) (𝓝 0)).const_mul_left (a ^ n))

private theorem divided {A : ℝ → ℝ} {m n : ℕ}
    (H : A =O[𝓝[>] 0] (fun h : ℝ => h ^ (m + n))) :
    (fun h : ℝ => A h / h ^ m) =O[𝓝[>] 0] (fun h : ℝ => h ^ n) := by
  refine (H.mul (isBigO_refl (fun h : ℝ => (h ^ m)⁻¹) _)).congr' ?_ ?_
  · exact Eventually.of_forall fun h => (div_eq_mul_inv _ _).symm
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hp : 0 < h := hh
    change h ^ (m + n) * (h ^ m)⁻¹ = h ^ n
    rw [pow_add, mul_comm (h ^ m) (h ^ n), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), mul_one]

private theorem three_error {v : ℝ → ℝ} (hv : ContDiff ℝ 6 v) (x a : ℝ)
    (ha : a ≠ 0) :
    (fun h : ℝ => threePoint v x (a * h) -
      (iteratedDeriv 2 v x + (a * h)^2 / 12 * iteratedDeriv 4 v x))
      =O[𝓝[>] 0] (fun h : ℝ => h^4) := by
  have H := expansion 5 v x (by simpa using hv)
  have hp := scaled H a 1 (by decide)
  have hm := scaled H (-a) 1 (by decide)
  have E := divided (m := 2) (n := 4) ((hp.add hm).mono nhdsWithin_le_nhds)
  refine ((E.const_mul_left (a ^ 2)⁻¹).congr' ?_ (EventuallyEq.rfl))
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : h ≠ 0 := (show 0 < h from hh).ne'
  simp only [remainder, pow_one, neg_mul, ← sub_eq_add_neg, threePoint]
  norm_num [taylor_within_apply, Finset.sum_range_succ, Nat.factorial,
    iteratedDerivWithin_univ, smul_eq_mul]
  field_simp
  <;> ring

private theorem time_error {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (t r : ℝ)
    (hr : r ≠ 0) :
    (fun h : ℝ => bdf2 v t (r * h^2) - deriv v t)
      =O[𝓝[>] 0] (fun h : ℝ => h^4) := by
  have H := expansion 2 v t (by simpa using hv)
  have H₁ := scaled H (-r) 2 (by decide)
  have H₂ := scaled H (-(2 * r)) 2 (by decide)
  have E := divided (m := 2) (n := 4)
    (((H₂.sub (H₁.const_mul_left 4))).mono nhdsWithin_le_nhds)
  refine ((E.const_mul_left (2 * r)⁻¹).congr' ?_ (EventuallyEq.rfl))
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : h ≠ 0 := (show 0 < h from hh).ne'
  simp only [remainder, bdf2, neg_mul, ← sub_eq_add_neg, mul_assoc]
  norm_num [taylor_within_apply, Finset.sum_range_succ, Nat.factorial,
    iteratedDerivWithin_univ, smul_eq_mul, iteratedDeriv_one]
  field_simp
  <;> ring

private theorem five_error {v : ℝ → ℝ} (hv : ContDiff ℝ 6 v) (x : ℝ) :
    (fun h : ℝ => fivePoint v x h - iteratedDeriv 2 v x)
      =O[𝓝[>] 0] (fun h : ℝ => h^4) := by
  have H₁ := three_error hv x 1 (by norm_num)
  have H₂ := three_error hv x 2 (by norm_num)
  refine ((((H₁.const_mul_left 4).sub H₂).const_mul_left (1 / 3)).congr_left ?_)
  intro h
  simp only [one_mul, fivePoint]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_423399_c2.main := by
  intro f c t x r hr hf hu hv
  dsimp only
  have hF : ContDiff ℝ 6 (f ∘ c t) := hf.comp hu
  have ht := time_error hv t r hr.ne'
  have h₁ := three_error hF x 1 (by norm_num)
  have hu' := three_error hu x 1 (by norm_num)
  have h₂ := five_error (hF.add hu) x
  have ha : iteratedDeriv 2 ((f ∘ c t) + c t) x =
      iteratedDeriv 2 (f ∘ c t) x + iteratedDeriv 2 (c t) x :=
    iteratedDeriv_add (hF.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 6)).contDiffAt
      (hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 6)).contDiffAt
  constructor
  · refine (ht.sub h₁).congr_left ?_
    intro h
    simp only [one_mul]
    ring
  · refine (ht.sub (h₂.sub hu')).congr_left ?_
    intro h
    simp only [Pi.add_def] at ha
    simp only [one_mul, Pi.add_def, ha]
    ring
