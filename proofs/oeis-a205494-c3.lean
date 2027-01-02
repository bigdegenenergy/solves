import OMAStatements.S_oeis_a205494_c3
import Mathlib

/-!
Proof of OEIS A205494 (edition oeis-a205494-c3):
1. Conjecture 1: `a n = M n 4` and `M n 4 = M 4 n` for all `n`, where `a` is defined by the
   OEIS A205494 rational generating function `gfNum / gfDen` and `M` is the A205497 array.
2. Conjecture 2: `a(n+1)/a(n) → w^4 - 3w^2 + 1` with `w = 2 cos(π/11)`, and this limit equals
   `spectralRadius ℂ A11_4`.

Parts reused from `oeis-a205494-c2`:
- The transfer-matrix analytic ratio limit (`transfer`, `w`, `growth`, `growthVector`,
  `projection`, `restMat`, `limit_of_identity`), adapted from `a` to `M · 4`.
- The walk bijection (`walk_identity`) and zig-zag sorting bijections (`count_identity`,
  `T_symm`, `row_col`).

New parts in this proof:
- Generating-function identity (`a_eq_M`): using integer transfer matrices `transferZ m` for
  `m = 1..5`, each walk-count series `U_m` satisfies `f_m * U_m = R_m` in `PowerSeries ℤ` by the
  matrix annihilation identities for `transferZ m`. Repeated formal differentiation via the
  quotient step `f^(j+1) * F = R → f^(j+2) * F' = f * R' - (j+1) * f' * R` yields the rational
  generating function of each binomial-weighted term `C(n+7, 5-m) * massZ (transferZ m ^ (n+5))`.
  Combining the five terms gives `24 * X^7 * gfDen * M_series = 24 * X^7 * gfNum`, hence
  `M_series = gf` and `a n = (M n 4 : ℤ)` for all `n`.
- Spectral radius identity (`spectralRadius_A11_4`): `growthVector` gives an explicit eigenvector
  of `A11_4` with eigenvalue `growth`, and for any `μ ∈ spectrum ℂ A11_4`, decomposing an
  eigenvector along `projection` and `restMat` with `‖restMat‖ < 1` shows `‖μ‖ ≤ growth`.
-/

namespace OMA.P_oeis_a205494_c3

open OMA.S_oeis_a205494_c3

open Matrix Filter Topology
open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section
private abbrev Mat := Matrix (Fin 5) (Fin 5) ℝ

/-- The padded walk matrix for weak alternating words over an alphabet of size `m`.
Complementing the ranks at the valley positions makes each step a sum inequality. -/
private def transfer (m : ℕ) : Mat :=
  fun i j => if 5-m ≤ i.val ∧ 5-m ≤ j.val ∧ 9-m ≤ i.val+j.val then 1 else 0

private def w : ℝ := 2 * Real.cos (Real.pi / 11)
private def growth : ℝ := w^4 - 3*w^2 + 1

private lemma cos_five (θ : ℝ) :
    Real.cos (5*θ) = 16 * Real.cos θ ^ 5 - 20 * Real.cos θ ^ 3 + 5 * Real.cos θ := by
  have hsc := Real.sin_sq_add_cos_sq θ
  rw [show 5*θ = 3*θ + 2*θ by ring, Real.cos_add, Real.cos_three_mul, Real.cos_two_mul,
    Real.sin_three_mul, Real.sin_two_mul]
  linear_combination (8 * Real.cos θ * Real.sin θ ^ 2 - 8 * Real.cos θ ^ 3 + 2 * Real.cos θ) * hsc

private lemma w_sextic : w^6 + w^5 - 6*w^4 - 5*w^3 + 9*w^2 + 5*w - 2 = 0 := by
  have h5 := cos_five (Real.pi / 11)
  have h6 : Real.cos (6*(Real.pi/11)) =
      2 * (4 * Real.cos (Real.pi/11) ^ 3 - 3 * Real.cos (Real.pi/11))^2 - 1 := by
    rw [show 6*(Real.pi/11) = 2*(3*(Real.pi/11)) by ring, Real.cos_two_mul, Real.cos_three_mul]
  have hpi : Real.cos (6*(Real.pi/11)) = - Real.cos (5*(Real.pi/11)) := by
    rw [show 6*(Real.pi/11) = Real.pi - 5*(Real.pi/11) by ring, Real.cos_pi_sub]
  unfold w
  linear_combination 2 * hpi - 2 * h6 - 2 * h5

private lemma w_gt : (1917/1000 : ℝ) < w := by
  unfold w
  have hpi : Real.pi < 63/20 := by have := Real.pi_lt_d2; norm_num at this ⊢; linarith
  have hpos := Real.pi_pos
  have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 11)
  have hx : (Real.pi/11)^2 < (63/220)^2 := by
    apply pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  nlinarith

private lemma w_quintic : w^5 - w^4 - 4*w^3 + 3*w^2 + 3*w - 1 = 0 := by
  have h := w_sextic
  have hw : w + 2 ≠ 0 := by linarith [w_gt]
  have hf : (w + 2) * (w^5 - w^4 - 4*w^3 + 3*w^2 + 3*w - 1) = 0 := by linear_combination h
  exact (mul_eq_zero.mp hf).resolve_left hw

private lemma growth_gt : (17/5 : ℝ) < growth := by
  unfold growth
  have h := w_gt
  have hu : (367/100 : ℝ) < w^2 := by nlinarith
  nlinarith [mul_pos (sub_pos.2 hu) (by linarith : (0:ℝ) < w^2 + 67/100)]

private lemma growth_poly : growth^5 - 3*growth^4 - 3*growth^3 + 4*growth^2 + growth - 1 = 0 := by
  unfold growth
  linear_combination (w^15 + w^14 - 10*w^13 - 9*w^12 + 37*w^11 + 29*w^10 - 59*w^9 - 37*w^8 +
    28*w^7 + 7*w^6 + 22*w^5 + 18*w^4 - 22*w^3 - 9*w^2 + 3*w + 1) * w_quintic

private def growthVector : Fin 5 → ℝ :=
  ![growth^3-2*growth^2-growth+1, growth^3-growth^2, growth^3, growth^3+growth^2-growth,
    growth^4-2*growth^3-growth^2+growth]

private lemma growthVector_pos (i : Fin 5) : 0 < growthVector i := by
  have h := growth_gt
  have h' : 0 < growth := by linarith
  have h0 : 0 < growth^3-2*growth^2-growth+1 := by
    nlinarith [mul_pos (mul_pos h' h') (by linarith : (0:ℝ) < growth - 2)]
  fin_cases i <;> simp [growthVector]
  · exact h0
  · nlinarith [mul_pos (mul_pos h' h') (by linarith : (0:ℝ) < growth - 1)]
  · positivity
  · nlinarith [mul_pos (mul_pos h' h') (by linarith : (0:ℝ) < growth - 1)]
  · nlinarith [mul_pos h' h0]

private lemma transfer_growthVector (i : Fin 5) :
    (∑ j, transfer 5 i j * growthVector j) = growth * growthVector i := by
  have h0 : growthVector 0 = growth^3-2*growth^2-growth+1 := rfl
  have h1 : growthVector 1 = growth^3-growth^2 := rfl
  have h2 : growthVector 2 = growth^3 := rfl
  have h3 : growthVector 3 = growth^3+growth^2-growth := rfl
  have h4 : growthVector 4 = growth^4-2*growth^3-growth^2+growth := rfl
  fin_cases i <;>
    norm_num [transfer, Fin.sum_univ_five, h0, h1, h2, h3, h4]
  · change _ = growth * (growth^3-2*growth^2-growth+1); ring
  · change _ = growth * (growth^3-growth^2); ring
  · change _ = growth * growth^3; ring
  · change _ = growth * (growth^3+growth^2-growth); ring
  · change _ = growth * (growth^4-2*growth^3-growth^2+growth); linear_combination -growth_poly

private def vectorSq : ℝ := ∑ i, growthVector i ^ 2

private lemma vectorSq_pos : 0 < vectorSq :=
  Finset.sum_pos (fun i _ => sq_pos_of_pos (growthVector_pos i)) Finset.univ_nonempty

private def projection : Mat := Matrix.of fun i j => growthVector i * growthVector j / vectorSq

private lemma P_mul_P : projection*projection = projection := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin 5, (growthVector i * growthVector k / vectorSq) * (growthVector k * growthVector j / vectorSq)) = growthVector i * growthVector j / vectorSq
  calc
    _ = ∑ k : Fin 5, (growthVector i * growthVector j / vectorSq ^ 2) * growthVector k ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [← Finset.mul_sum]; change growthVector i * growthVector j / vectorSq ^ 2 * vectorSq = _; field_simp [vectorSq_pos.ne']

private lemma M_mul_P : transfer 5 * projection = growth • projection := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin 5, transfer 5 i k * (growthVector k * growthVector j / vectorSq)) = growth * (growthVector i * growthVector j / vectorSq)
  calc
    _ = ∑ k : Fin 5, (transfer 5 i k * growthVector k) * (growthVector j / vectorSq) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [← Finset.sum_mul, transfer_growthVector]; ring

private lemma P_mul_M : projection * transfer 5 = growth • projection := by
  have hs : (transfer 5)ᵀ = transfer 5 := by ext i j; simp [transfer, Matrix.transpose_apply, Nat.add_comm]
  have hp : projectionᵀ = projection := by ext i j; simp [projection, Matrix.transpose_apply, mul_comm]
  have h := congrArg Matrix.transpose M_mul_P
  simpa [Matrix.transpose_mul, hs, hp] using h

private def restMat : Mat := growth⁻¹ • transfer 5 - projection

private lemma B_mul_P : restMat * projection = 0 := by
  rw [restMat, sub_mul, smul_mul_assoc, M_mul_P, smul_smul, inv_mul_cancel₀ (by linarith [growth_gt]),
    one_smul, P_mul_P, sub_self]

private lemma P_mul_B : projection * restMat = 0 := by
  rw [restMat, mul_sub, mul_smul_comm, P_mul_M, smul_smul, inv_mul_cancel₀ (by linarith [growth_gt]),
    one_smul, P_mul_P, sub_self]

private lemma normalized_transfer_pow (n : ℕ) : (growth⁻¹ • transfer 5)^(n+1) = projection + restMat^(n+1) := by
  have h : growth⁻¹ • transfer 5 = projection+restMat := by simp [restMat]
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ (growth⁻¹ • transfer 5), ih, h, add_mul, mul_add, mul_add, P_mul_P, P_mul_B, pow_succ restMat (n := n), mul_assoc,
      B_mul_P, mul_zero, add_zero, zero_add, pow_succ restMat, pow_succ restMat n]

private lemma frob_sq (A : Mat) : ‖A‖^2 = ∑ i, ∑ j, (A i j)^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp
  · positivity

private lemma sum_M_sq : (∑ i : Fin 5, ∑ j : Fin 5, transfer 5 i j ^ 2) = 15 := by
  simp only [Fin.sum_univ_five]
  norm_num [transfer]

private lemma rest_norm_sq : ‖restMat‖^2 = 15/growth^2 - 1 := by
  rw [frob_sq]
  have hcross (i : Fin 5) :
      (∑ j : Fin 5, (transfer 5 i j * growthVector j) * (growthVector i / (growth * vectorSq))) = growthVector i ^ 2 / vectorSq := by
    rw [← Finset.sum_mul, transfer_growthVector]
    field_simp [vectorSq_pos.ne', (show growth ≠ 0 by linarith [growth_gt])]
  have hsum (i : Fin 5) :
      (∑ j : Fin 5, (growthVector i^2 / vectorSq^2) * growthVector j^2) = growthVector i^2 / vectorSq := by
    rw [← Finset.mul_sum]
    change growthVector i^2 / vectorSq^2 * vectorSq = _
    field_simp [vectorSq_pos.ne']
  have hexp (i j : Fin 5) :
      restMat i j ^ 2 = growth⁻¹^2 * (transfer 5 i j)^2 -
          2 * ((transfer 5 i j * growthVector j) * (growthVector i / (growth * vectorSq))) + (growthVector i^2 / vectorSq^2)*growthVector j^2 := by
    change (growth⁻¹ * transfer 5 i j - growthVector i * growthVector j / vectorSq)^2 = _
    ring
  have row (i : Fin 5) : (∑ j, restMat i j ^ 2) =
      growth⁻¹^2 * (∑ j, transfer 5 i j ^ 2) - 2 * (growthVector i ^ 2 / vectorSq) + growthVector i ^ 2 / vectorSq := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hcross, hsum]
  simp_rw [row, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_M_sq, ← Finset.sum_div]
  change growth⁻¹^2 * 15 - 2 * (vectorSq / vectorSq) + vectorSq / vectorSq = _
  rw [div_self vectorSq_pos.ne']
  ring

private lemma rest_norm : ‖restMat‖ < 1 := by
  have hp : 0 < growth^2 := sq_pos_of_pos (by linarith [growth_gt] : 0 < growth)
  have h : 15 / growth^2 < 2 := (div_lt_iff₀ hp).2 (by nlinarith [growth_gt, sq_nonneg (growth-17/5)])
  nlinarith [rest_norm_sq, norm_nonneg restMat, mul_nonneg (norm_nonneg restMat) (norm_nonneg restMat)]

/-- Sum of the entries, or the sum of walk counts over all endpoints. -/
private def mass (A : Mat) : ℝ := ∑ i, ∑ j, A i j

private lemma mass_cont : Continuous mass := by
  unfold mass
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => continuous_apply_apply i j))

private lemma mass_pos : 0 < mass projection := by
  exact Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ =>
    div_pos (mul_pos (growthVector_pos i) (growthVector_pos j)) vectorSq_pos) Finset.univ_nonempty) Finset.univ_nonempty

private lemma normalized (m k : ℕ) (q : ℝ) : mass ((q⁻¹ • transfer m)^k) = mass (transfer m ^ k) / q^k := by
  rw [smul_pow]
  simp [mass, ← Finset.mul_sum, inv_pow, div_eq_mul_inv, mul_comm]

private lemma lead_mass : Tendsto (fun n : ℕ => mass (transfer 5 ^ (n+5)) / growth^(n+5)) atTop (𝓝 (mass projection)) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one rest_norm).comp (tendsto_add_atTop_nat 5)
  have h' : Tendsto (fun n : ℕ => projection + restMat^(n+5)) atTop (𝓝 projection) := by
    simpa using (tendsto_const_nhds (x := projection)).add h
  convert (mass_cont.tendsto projection).comp h' using 1
  ext n
  rw [← normalized]
  change mass ((growth⁻¹ • transfer 5)^(n+4+1)) = mass (projection+restMat^(n+4+1))
  rw [normalized_transfer_pow]

private lemma small_norm (m : ℕ) (hm : m ≤ 4) :
    ‖((17/5 : ℝ)⁻¹ • transfer m)‖ < 1 := by
  have hs : ‖((17/5 : ℝ)⁻¹ • transfer m)‖ ^ 2 ≤ 250/289 := by
    rw [frob_sq]
    interval_cases m <;> simp only [Fin.sum_univ_five] <;> norm_num [transfer, Pi.smul_apply]
  nlinarith [norm_nonneg (((17/5 : ℝ)⁻¹ • transfer m) : Mat)]

private lemma choose_small (j : ℕ) :
    Tendsto (fun n : ℕ => ((n+7).choose j : ℝ) * ((17/5 : ℝ)/growth)^(n+5)) atTop (𝓝 0) := by
  have hL : 0 < growth := by linarith [growth_gt]
  let r := (17/5 : ℝ)/growth
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : |r| < 1 := by
    rw [abs_of_nonneg hr, show r = (17/5 : ℝ)/growth from rfl, div_lt_iff₀ hL, one_mul]
    exact growth_gt
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one j hr').comp (tendsto_add_atTop_nat 5)
  change Tendsto (fun n : ℕ => ((n+5 : ℕ) : ℝ)^j * r^(n+5)) atTop (𝓝 0) at h
  have h' : Tendsto (fun n : ℕ => 2^j * (((n+5 : ℕ) : ℝ)^j * r^(n+5))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ)^j)).mul h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)) (fun n => ?_)
  rw [← mul_assoc, ← mul_pow]
  gcongr
  calc
    ((n+7).choose j : ℝ) ≤ ((n+7 : ℕ) : ℝ)^j := by exact_mod_cast Nat.choose_le_pow (n+7) j
    _ ≤ (2 * ((n+5 : ℕ) : ℝ))^j := by gcongr; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma lower_mass (m j : ℕ) (hm : m ≤ 4) :
    Tendsto (fun n : ℕ => ((n+7).choose j : ℝ) * mass (transfer m ^ (n+5)) / growth^(n+5)) atTop (𝓝 0) := by
  have hmat := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (small_norm m hm)).comp
     (tendsto_add_atTop_nat 5)
  have hm' : Tendsto (fun n : ℕ => mass (((17/5 : ℝ)⁻¹ • transfer m)^(n+5))) atTop (𝓝 0) := by
    have h := (mass_cont.tendsto 0).comp hmat
    have hz : mass 0 = 0 := by simp [mass]
    rw [hz] at h
    exact h
  have h := (choose_small j).mul hm'
  rw [zero_mul] at h
  convert h using 1
  ext n
  rw [normalized, div_pow]
  have hL : growth ≠ 0 := by linarith [growth_gt]
  field_simp [hL]

/-- The coefficient formula for the fourth big-return row, expressed as five walk counts. -/
private def CountIdentity (seq : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, (seq n : ℝ) =
    mass (transfer 5 ^ (n+5)) - ((n+7).choose 1 : ℝ) * mass (transfer 4 ^ (n+5)) +
      ((n+7).choose 2 : ℝ) * mass (transfer 3 ^ (n+5)) -
      ((n+7).choose 3 : ℝ) * mass (transfer 2 ^ (n+5)) +
      ((n+7).choose 4 : ℝ) * mass (transfer 1 ^ (n+5))

private lemma limit_of_identity {seq : ℕ → ℕ} (h : CountIdentity seq) :
    Tendsto (fun n : ℕ => (seq (n+1) : ℝ) / (seq n : ℝ)) atTop (𝓝 (w^4 - 3*w^2 + 1)) := by
  let b : ℕ → ℝ := fun n => (seq n : ℝ) / growth^(n+5)
  have hb : Tendsto b atTop (𝓝 (mass projection)) := by
    have ht := (((lead_mass.sub (lower_mass 4 1 (by decide))).add
      (lower_mass 3 2 (by decide))).sub (lower_mass 2 3 (by decide))).add (lower_mass 1 4 (by decide))
    rw [sub_zero, add_zero, sub_zero, add_zero] at ht
    convert ht using 1
    ext n
    simp only [b, h n, sub_div, add_div]
  have hshift : Tendsto (fun n => b (n+1)) atTop (𝓝 (mass projection)) :=
    hb.comp (tendsto_add_atTop_nat 1)
  have hr := (tendsto_const_nhds (x := growth)).mul (hshift.div hb mass_pos.ne')
  rw [div_self mass_pos.ne', mul_one] at hr
  apply hr.congr'
  filter_upwards [hb.eventually_ne mass_pos.ne'] with n hn
  change growth * (((seq (n + 1) : ℝ) / growth^((n+1)+5)) / ((seq n : ℝ) / growth^(n+5))) = _
  have hL : growth ≠ 0 := by linarith [growth_gt]
  have ha : (seq n : ℝ) ≠ 0 := by
    intro hz
    apply hn
    simp [b, hz]
  rw [show n+1+5 = (n+5)+1 by omega, pow_succ]
  field_simp [hL, ha]

/-- The order polynomial of the zig-zag poset at `m`, with its alternating weak
inequalities written for zero-based ranks. -/
private def weakCount (n m : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin n → Fin m =>
    ∀ i j : Fin n, j.val = i.val + 1 →
      (Even i.val → f i ≤ f j) ∧ (Odd i.val → f j ≤ f i)).card

end

section Walks

open Finset

/-- Walks of length `k` (k+1 vertices) in `Fin 5` for the padded relation of alphabet size `m`. -/
private def walks (m k : ℕ) : Finset (Fin (k+1) → Fin 5) :=
  univ.filter fun x => ∀ t : Fin k,
    5-m ≤ (x t.castSucc).val ∧ 5-m ≤ (x t.succ).val ∧ 9-m ≤ (x t.castSucc).val + (x t.succ).val

private lemma mem_walks_succ (m k : ℕ) (x : Fin (k+2) → Fin 5) :
    x ∈ walks m (k+1) ↔ Fin.init x ∈ walks m k ∧
      (5-m ≤ (x (Fin.last k).castSucc).val ∧ 5-m ≤ (x (Fin.last (k+1))).val ∧
        9-m ≤ (x (Fin.last k).castSucc).val + (x (Fin.last (k+1))).val) := by
  simp only [walks, mem_filter, mem_univ, true_and]
  rw [Fin.forall_fin_succ']
  rw [Fin.succ_last]
  have e : ∀ t : Fin k, (Fin.castSucc t).succ = (Fin.succ t).castSucc := fun t => Fin.succ_castSucc t
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => ?_, h2⟩
    have := h1 t
    rw [e t] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => ?_, h2⟩
    have := h1 t
    rw [e t]
    exact this

private lemma walks_step (m k : ℕ) (j : Fin 5) :
    ((walks m (k+1)).filter fun x => x (Fin.last (k+1)) = j).card =
    ((walks m k).filter fun y => 5-m ≤ (y (Fin.last k)).val ∧ 5-m ≤ j.val ∧
        9-m ≤ (y (Fin.last k)).val + j.val).card := by
  refine Finset.card_bij' (fun x _ => Fin.init x) (fun y _ => Fin.snoc y j) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter] at hx ⊢
    obtain ⟨hw, hl⟩ := hx
    rw [mem_walks_succ] at hw
    refine ⟨hw.1, ?_⟩
    rw [← hl]
    exact hw.2
  · intro y hy
    simp only [mem_filter] at hy ⊢
    refine ⟨?_, by simp⟩
    rw [mem_walks_succ]
    refine ⟨by simpa using hy.1, ?_⟩
    simpa using hy.2
  · intro x hx
    simp only [mem_filter] at hx
    rw [← hx.2]
    exact Fin.snoc_init_self x
  · intro y _
    exact Fin.init_snoc _ _

private lemma colsum (m k : ℕ) (j : Fin 5) :
    (∑ i, (transfer m ^ k) i j) = (((walks m k).filter fun x => x (Fin.last k) = j).card : ℝ) := by
  induction k generalizing j with
  | zero =>
    have h : ((walks m 0).filter fun x => x (Fin.last 0) = j) = {fun _ => j} := by
      ext x
      simp only [walks, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨_, h⟩
        funext t
        rw [Fin.fin_one_eq_zero t]
        exact h
      · rintro rfl
        exact ⟨fun t => t.elim0, rfl⟩
    rw [h, card_singleton]
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ih]
    rw [walks_step]
    rw [card_eq_sum_card_fiberwise (f := fun y : Fin (k+1) → Fin 5 => y (Fin.last k)) (t := univ)
      (fun _ _ => mem_univ _)]
    push_cast
    apply Finset.sum_congr rfl
    intro l _
    rw [filter_filter]
    unfold transfer
    split_ifs with hr
    · rw [mul_one]
      congr 2
      ext y
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; exact hr, h2⟩
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
    · rw [mul_zero]
      symm
      norm_cast
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro y _ ⟨h1, h2⟩
      rw [h2] at h1
      exact hr h1

private lemma mass_eq (m k : ℕ) : mass (transfer m ^ k) = ((walks m k).card : ℝ) := by
  have h : mass (transfer m ^ k) = ∑ j : Fin 5, ∑ i : Fin 5, (transfer m ^ k) i j :=
    Finset.sum_comm
  rw [h]
  simp_rw [colsum]
  rw [card_eq_sum_card_fiberwise (f := fun y : Fin (k+1) → Fin 5 => y (Fin.last k)) (t := univ)
      (fun _ _ => mem_univ _)]
  push_cast
  rfl

private lemma weak_eq_walks (k m : ℕ) (hk : 1 ≤ k) (h1 : 1 ≤ m) (h5 : m ≤ 5) :
    weakCount (k+1) m = (walks m k).card := by
  unfold weakCount walks
  apply Finset.card_nbij'
    (fun f t => (⟨if t.val % 2 = 1 then (5-m) + (f t).val else (5-m) + (m-1-(f t).val),
      by have := (f t).isLt; split_ifs <;> omega⟩ : Fin 5))
    (fun x t => (⟨if t.val % 2 = 1 then (x t).val - (5-m) else m-1-((x t).val - (5-m)),
      by have := (x t).isLt; split_ifs <;> omega⟩ : Fin m))
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    intro t
    have h := hf t.castSucc t.succ (by simp)
    simp only [Fin.val_castSucc, Nat.even_iff, Nat.odd_iff, Fin.le_iff_val_le_val] at h
    have := (f t.castSucc).isLt
    have := (f t.succ).isLt
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    intro i j hij
    have hi : i.val < k := by have := j.isLt; omega
    have h := hx ⟨i.val, hi⟩
    have e1 : (⟨i.val, hi⟩ : Fin k).castSucc = i := Fin.ext (by simp)
    have e2 : (⟨i.val, hi⟩ : Fin k).succ = j := Fin.ext (by simp [hij])
    rw [e1, e2] at h
    have := (x i).isLt
    have := (x j).isLt
    simp only [Nat.even_iff, Nat.odd_iff, Fin.le_iff_val_le_val]
    rw [hij]
    split_ifs <;> omega
  · intro f _
    funext t
    apply Fin.ext
    have := (f t).isLt
    simp only
    split_ifs <;> omega
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
    funext t
    apply Fin.ext
    have := (x t).isLt
    have hge : 5 - m ≤ (x t).val := by
      by_cases ht : t.val < k
      · have h := hx ⟨t.val, ht⟩
        have e1 : (⟨t.val, ht⟩ : Fin k).castSucc = t := Fin.ext (by simp)
        rw [e1] at h
        exact h.1
      · have ht' : t.val = k := by have := t.isLt; omega
        have h := hx ⟨k-1, by omega⟩
        have e2 : (⟨k-1, by omega⟩ : Fin k).succ = t := Fin.ext (by simp; omega)
        rw [e2] at h
        exact h.2.1
    simp only
    split_ifs <;> omega

private lemma walk_identity (n m : ℕ) (h1 : 1 ≤ m) (h5 : m ≤ 5) :
    (weakCount (n+6) m : ℝ) = mass (transfer m ^ (n+5)) := by
  rw [mass_eq, weak_eq_walks (n+5) m (by omega) h1 h5]

end Walks

end OMA.P_oeis_a205494_c3

namespace OMA.P_oeis_a205494_c3.ZigzagCoefficient
open OMA.S_oeis_a205494_c3

open Finset Classical
open scoped BigOperators

private def zlabel (i : ℕ) : ℕ := 2 * i + (if i % 2 = 1 then 3 else 0)

private lemma zlabel_injective : Function.Injective zlabel := by
  intro i j h
  unfold zlabel at h
  split_ifs at h <;> omega

private lemma zlabel_far {i j : ℕ} (h : i+1 < j) : zlabel i < zlabel j := by
  unfold zlabel
  split_ifs <;> omega

private lemma zlabel_even {i : ℕ} (h : Even i) : zlabel i < zlabel (i+1) := by
  obtain ⟨k, hk⟩ := h
  unfold zlabel
  split_ifs <;> omega

private lemma zlabel_odd {i : ℕ} (h : Odd i) : zlabel (i+1) < zlabel i := by
  obtain ⟨k, hk⟩ := h
  unfold zlabel
  split_ifs <;> omega

private lemma desc_iff_big {N : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : IsUpDown σ)
    {i j : Fin N} (hij : σ i < σ j) : zlabel j.val < zlabel i.val ↔ j.val+1 < i.val := by
  refine ⟨fun hl => ?_, zlabel_far⟩
  by_contra! h
  by_cases hsame : i = j
  · subst j; exact (lt_irrefl _ hl)
  have hne : i.val ≠ j.val := fun e => hsame (Fin.ext e)
  by_cases hfar : i.val+1 < j.val
  · exact (zlabel_far hfar).not_gt hl
  by_cases he : i.val < j.val
  · have hs : j.val = i.val+1 := by omega
    rcases Nat.even_or_odd i.val with hp | hp
    · exact (hs ▸ zlabel_even hp).not_gt hl
    · exact (hσ _ _ hs).2 hp |>.not_gt hij
  · have hs : i.val = j.val+1 := by omega
    rcases Nat.even_or_odd j.val with hp | hp
    · exact ((hσ _ _ hs).1 hp).not_gt hij
    · exact (hs ▸ zlabel_odd hp).not_gt hl

private abbrev Weak {N m : ℕ} (f : Fin N → Fin m) : Prop :=
  ∀ i j : Fin N, j.val = i.val+1 → (Even i.val → f i ≤ f j) ∧ (Odd i.val → f j ≤ f i)

private def tag {N m : ℕ} (f : Fin N → Fin m) (i : Fin N) : Fin m ×ₗ ℕ :=
  toLex (f i, zlabel i.val)

private lemma tag_inj {N m : ℕ} (f : Fin N → Fin m) : Function.Injective (tag f) := by
  intro i j h
  exact Fin.ext <| zlabel_injective <| congrArg (fun z : Fin m ×ₗ ℕ => (ofLex z).2) h

private noncomputable def rankWord {N m : ℕ} (f : Fin N → Fin m) : Equiv.Perm (Fin N) :=
  (Tuple.sort (tag f)).symm

private lemma tag_sorted {N m : ℕ} (f : Fin N → Fin m) :
    StrictMono (fun i => tag f ((rankWord f).symm i)) := by
  exact (Tuple.monotone_sort (tag f)).strictMono_of_injective
    ((tag_inj f).comp (Tuple.sort (tag f)).injective)

private lemma rank_lt {N m : ℕ} (f : Fin N → Fin m) (i j : Fin N) :
    rankWord f i < rankWord f j ↔ tag f i < tag f j := by
  simpa using ((tag_sorted f).lt_iff_lt (a := rankWord f i) (b := rankWord f j)).symm

private lemma ranked_upDown {N m : ℕ} {f : Fin N → Fin m} (hf : Weak f) : IsUpDown (rankWord f) := by
  intro i j hj
  constructor
  · intro he
    apply (rank_lt f i j).2
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases ((hf i j hj).1 he).lt_or_eq with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h, hj ▸ zlabel_even he⟩
  · intro ho
    apply (rank_lt f j i).2
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases ((hf i j hj).2 ho).lt_or_eq with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h, hj ▸ zlabel_odd ho⟩

private def LabelSorted {N m : ℕ} (σ : Equiv.Perm (Fin N)) (g : Fin N → Fin m) : Prop :=
  StrictMono (fun i => toLex (g i, zlabel (σ.symm i).val))

private lemma weak_of_sorted {N m : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : IsUpDown σ)
    {g : Fin N → Fin m} (hg : LabelSorted σ g) : Weak (g ∘ σ) := by
  have mono : Monotone g := by
    refine monotone_iff_forall_lt.mpr fun i j hij => ?_
    rcases Prod.Lex.toLex_lt_toLex.mp (hg hij) with hi | ⟨he,_⟩
    · exact hi.le
    · exact he.le
  intro i j h
  exact ⟨fun he => mono ((hσ i j h).1 he).le, fun ho => mono ((hσ i j h).2 ho).le⟩

private lemma rank_of_sorted {N m : ℕ} {σ : Equiv.Perm (Fin N)}
    {g : Fin N → Fin m} (hg : LabelSorted σ g) : rankWord (g ∘ σ) = σ := by
  have hs : StrictMono (tag (g ∘ σ) ∘ σ.symm) := by
    simpa [tag, Function.comp_def, LabelSorted] using hg
  have he : σ.symm = Tuple.sort (tag (g ∘ σ)) := Tuple.eq_sort_iff.mpr
    ⟨hs.monotone, fun i j h e => ((hs h).ne e).elim⟩
  exact congrArg Equiv.symm he.symm

private lemma fiber_ext {N m : ℕ}
    {v w : Σ σ : {σ : Equiv.Perm (Fin N) // IsUpDown σ}, {g : Fin N → Fin m // LabelSorted σ.1 g}}
    (hs : v.1.1 = w.1.1) (hg : v.2.1 = w.2.1) : v = w := by
  rcases v with ⟨⟨σ,hσ⟩,⟨g,hg'⟩⟩
  rcases w with ⟨⟨τ,hτ⟩,⟨f,hf'⟩⟩
  change σ = τ at hs
  change g = f at hg
  subst τ; subst f; rfl

/-- Sorting bijects weak alternating words with up-down permutations decorated by a sorted word. -/
private noncomputable def fiberEquiv (N m : ℕ) :
    {f : Fin N → Fin m // Weak f} ≃
      (Σ σ : {σ : Equiv.Perm (Fin N) // IsUpDown σ}, {g : Fin N → Fin m // LabelSorted σ.1 g}) where
  toFun f := ⟨⟨rankWord f.1, ranked_upDown f.2⟩, ⟨f.1 ∘ (rankWord f.1).symm, tag_sorted f.1⟩⟩
  invFun v := ⟨v.2.1 ∘ v.1.1, weak_of_sorted v.1.2 v.2.2⟩
  left_inv f := by ext i; simp
  right_inv := by
    rintro ⟨⟨σ,hσ⟩,⟨g,hg⟩⟩
    apply fiber_ext (rank_of_sorted hg)
    funext i
    change g (σ ((rankWord (g ∘ σ)).symm i)) = g i
    simp [rank_of_sorted hg]

private def desc {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : Finset (Fin n) :=
  univ.filter fun i => zlabel (σ.symm i.succ).val < zlabel (σ.symm i.castSucc).val

private def descNat {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : Finset ℕ :=
  (desc σ).map Fin.valEmbedding

private lemma mem_descNat {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (i : Fin n) :
    i.val ∈ descNat σ ↔ zlabel (σ.symm i.succ).val < zlabel (σ.symm i.castSucc).val := by
  simp [descNat, desc, Fin.val_inj]

private lemma descNat_subset {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : descNat σ ⊆ range n := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := mem_map.mp hr
  exact mem_range.mpr i.isLt

private lemma bigReturns_eq {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (hσ : IsUpDown σ) :
    bigReturns σ = (descNat σ).card := by
  let nextPair : Fin n ↪ Fin (n+1) × Fin (n+1) :=
    ⟨fun i => (i.castSucc,i.succ), fun i j h => Fin.ext (congrArg (fun p => (p.1 : Fin (n+1)).val) h)⟩
  have heq : (univ.filter fun p : Fin (n+1) × Fin (n+1) => p.2.val = p.1.val+1 ∧
      (σ.symm p.2).val+1 < (σ.symm p.1).val) = (desc σ).map nextPair := by
    ext ⟨i,j⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨hij,hbig⟩
      have hj := j.isLt
      let r : Fin n := ⟨i.val,by omega⟩
      have he : r.castSucc = i := Fin.ext rfl
      have he' : r.succ = j := Fin.ext hij.symm
      refine ⟨r, ?_, Prod.ext he he'⟩
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [he, he']
      exact (desc_iff_big hσ (by simpa using (show i < j from (Fin.lt_def.mpr (by omega))))).2 hbig
    · rintro ⟨r,hr,e⟩
      have e₁ : r.castSucc = i := congrArg Prod.fst e
      have e₂ : r.succ = j := congrArg Prod.snd e
      subst i; subst j
      refine ⟨rfl, ?_⟩
      apply (desc_iff_big hσ (by simp)).1
      exact (mem_filter.mp hr).2
  simp only [bigReturns, heq, descNat, card_map]

/-- Number of steps before position `k` at which equality of successive word values is allowed. -/
private def before (D : Finset ℕ) (k : ℕ) := ((range k).filter (· ∉ D)).card

private lemma before_le (D : Finset ℕ) (k : ℕ) : before D k ≤ k := by
  simpa [before] using (card_le_card (filter_subset (fun r => r ∉ D) (range k)))

private lemma before_mono (D : Finset ℕ) : Monotone (before D) := by
  intro i j hij
  exact card_le_card (filter_subset_filter _ (range_mono hij))

private lemma before_succ (D : Finset ℕ) (k : ℕ) :
    before D (k+1) = before D k + (if k ∈ D then 0 else 1) := by
  classical
  simp only [before, range_add_one, filter_insert]
  by_cases h : k ∈ D <;> simp [h]

private lemma before_last {n : ℕ} {D : Finset ℕ} (hD : D ⊆ range n) : before D n = n-D.card := by
  have he : (range n).filter (· ∉ D) = range n \ D := by ext; simp
  simp only [before, he, card_sdiff_of_subset hD, card_range]

private def Allowed {n m : ℕ} (D : Finset ℕ) (g : Fin (n+1) → Fin m) :=
  ∀ i : Fin n, (g i.castSucc).val + (if i.val ∈ D then 1 else 0) ≤ (g i.succ).val

private lemma sorted_iff_allowed {n m : ℕ} (σ : Equiv.Perm (Fin (n+1))) (g : Fin (n+1) → Fin m) :
    LabelSorted σ g ↔ Allowed (descNat σ) g := by
  rw [LabelSorted, Fin.strictMono_iff_lt_succ]
  have hne (i : Fin n) : zlabel (σ.symm i.castSucc).val ≠ zlabel (σ.symm i.succ).val := by
    intro e
    exact i.castSucc_lt_succ.ne <| σ.symm.injective <| Fin.ext (zlabel_injective e)
  constructor
  · intro h i
    have hc := Prod.Lex.toLex_lt_toLex.mp (h i)
    by_cases hd : i.val ∈ descNat σ
    · have hl := (mem_descNat σ i).1 hd
      simp only [hd, if_true]
      rcases hc with lt | ⟨_,lt⟩
      · exact lt
      · exact (hl.not_gt lt).elim
    · simp only [hd, if_false, Nat.add_zero]; exact Fin.le_def.mp (hc.elim (fun h => h.le) (fun h => h.1.le))
  · intro h i
    apply Prod.Lex.toLex_lt_toLex.mpr
    have hi := h i
    by_cases hd : i.val ∈ descNat σ
    · simp [hd] at hi; exact Or.inl (Fin.lt_def.mpr hi)
    · simp [hd] at hi
      rcases (Fin.le_def.mpr hi).lt_or_eq with l|e
      · exact Or.inl l
      · exact Or.inr ⟨e, lt_of_le_of_ne (le_of_not_gt (fun hl => hd ((mem_descNat σ i).2 hl))) (hne i)⟩

private def shifted {n m : ℕ} (D : Finset ℕ) (g : Fin (n+1) → Fin m)
    (i : Fin (n+1)) : Fin (m + before D n) :=
  ⟨(g i).val + before D i.val, Nat.add_lt_add_of_lt_of_le (g i).isLt (before_mono D (by omega))⟩

private lemma shifted_strict {n m : ℕ} {D : Finset ℕ} {g : Fin (n+1) → Fin m} (h : Allowed D g) :
    StrictMono (shifted D g) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have he := h i
  change (g i.castSucc).val + before D i.val < (g i.succ).val + before D (i.val+1)
  rw [before_succ]; split_ifs at * <;> omega

private lemma index_le_strict {n k : ℕ} {e : Fin (n+1) → Fin k} (h : StrictMono e) (i : Fin (n+1)) :
    i.val ≤ (e i).val := by
  induction i using Fin.induction with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (h i.castSucc_lt_succ))

private lemma subtract_step {n m : ℕ} (D : Finset ℕ) {e : Fin (n+1) → Fin (m + before D n)}
    (h : StrictMono e) (i : Fin n) :
    ((e i.castSucc).val - before D i.val) + (if i.val ∈ D then 1 else 0) ≤
      (e i.succ).val - before D (i.val+1) := by
  have hi : (e i.castSucc).val < (e i.succ).val := h i.castSucc_lt_succ
  have hp : before D i.val ≤ (e i.castSucc).val := (before_le D _).trans (index_le_strict h i.castSucc)
  rw [before_succ]; split_ifs <;> omega

private def unshifted {n m : ℕ} (D : Finset ℕ) (e : Fin (n+1) → Fin (m + before D n))
    (h : StrictMono e) (i : Fin (n+1)) : Fin m := by
  let u (r : Fin (n+1)) := (e r).val - before D r.val
  have mono : Monotone u := by
    rw [Fin.monotone_iff_le_succ]
    intro r
    have hr := subtract_step D h r
    change (e r.castSucc).val - before D r.val ≤ (e r.succ).val - before D (r.val+1)
    omega
  have hi := mono (Fin.le_last i)
  have hl := (e (Fin.last n)).isLt
  have hp : before D n ≤ (e (Fin.last n)).val := (before_le D n).trans (index_le_strict h (Fin.last n))
  refine ⟨u i, hi.trans_lt ?_⟩
  change (e (Fin.last n)).val - before D n < m
  omega

/-- Adding the number of optional steps to each entry turns the word into a strictly increasing tuple. -/
private def shiftEquiv (n m : ℕ) (D : Finset ℕ) :
    {g : Fin (n+1) → Fin m // Allowed D g} ≃
    {e : Fin (n+1) → Fin (m + before D n) // StrictMono e} where
  toFun g := ⟨shifted D g.val, shifted_strict g.property⟩
  invFun e := ⟨unshifted D e.val e.property, fun i => subtract_step D e.property i⟩
  left_inv g := by
    apply Subtype.ext; funext i; apply Fin.ext
    exact Nat.add_sub_cancel _ _
  right_inv e := by
    apply Subtype.ext; funext i; apply Fin.ext
    exact Nat.sub_add_cancel ((before_le D i.val).trans (index_le_strict e.property i))

private noncomputable def subsetsEquiv (N K : ℕ) :
    {e : Fin N → Fin K // StrictMono e} ≃ {s : Finset (Fin K) // s.card = N} where
  toFun e := ⟨univ.image e.val, by rw [card_image_of_injective _ e.property.injective]; simp⟩
  invFun s := ⟨s.val.orderEmbOfFin s.property, (s.val.orderEmbOfFin s.property).strictMono⟩
  left_inv e := by
    apply Subtype.ext
    symm
    apply orderEmbOfFin_unique _ (fun i => mem_image_of_mem e.val (mem_univ i)) e.property
  right_inv s := Subtype.ext (image_orderEmbOfFin_univ s.val s.property)

private lemma fiber_card (n m : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    Fintype.card {g : Fin (n+1) → Fin m // LabelSorted σ g} =
      (m + (n - (descNat σ).card)).choose (n+1) := by
  classical
  let e := (Equiv.subtypeEquivRight (fun g => sorted_iff_allowed σ g)).trans
    ((shiftEquiv n m (descNat σ)).trans (subsetsEquiv _ _))
  rw [Fintype.card_congr e]
  simp [before_last (descNat_subset σ)]

private lemma weak_card (n m : ℕ) :
    ((univ.filter (Weak (N := n+1) (m := m))).card : ℝ) =
      ∑ s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ},
        ((m + (n - (descNat s.val).card)).choose (n+1) : ℝ) := by
  classical
  have h := Fintype.card_congr (fiberEquiv (n+1) m)
  rw [Fintype.card_subtype, Fintype.card_sigma] at h
  simp only [fiber_card] at h
  exact_mod_cast h

private lemma big_card (n : ℕ) :
    ((univ.filter fun σ : Equiv.Perm (Fin (n+1)) => IsUpDown σ ∧ bigReturns σ = 4).card : ℝ) =
      ∑ s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ},
        if (descNat s.val).card = 4 then (1:ℝ) else 0 := by
  classical
  let e : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ ∧ bigReturns σ = 4} ≃
      {s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ} // (descNat s.val).card = 4} :=
    { toFun := fun σ => ⟨⟨σ.val, σ.property.1⟩, (bigReturns_eq σ.val σ.property.1).symm.trans σ.property.2⟩
      invFun := fun s => ⟨s.val.val, s.val.property, (bigReturns_eq _ s.val.property).trans s.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_subtype] at h
  rw [h, ← sum_filter]
  simp

private lemma choose_three_real (k : ℕ) :
    (k.choose 3 : ℝ) = (k:ℝ) * (k-1) * (k-2) / 6 := by
  by_cases hk : 2 ≤ k
  · have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.descFactorial_eq_factorial_mul_choose k 3)
    norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_sub hk] at h
    linarith
  · have : k ≤ 1 := by omega
    interval_cases k <;> norm_num [Nat.choose]

private lemma choose_four_real (k : ℕ) :
    (k.choose 4 : ℝ) = (k:ℝ) * (k-1) * (k-2) * (k-3) / 24 := by
  by_cases hk : 3 ≤ k
  · have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.descFactorial_eq_factorial_mul_choose k 4)
    norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub hk] at h
    linarith
  · have : k ≤ 2 := by omega
    interval_cases k <;> norm_num [Nat.choose]

/-- The alternating binomial combination extracts the terms with exactly four descents. -/
private lemma fourth_coefficient (n d : ℕ) (hd : d ≤ n) :
    (if d = 4 then (1:ℝ) else 0) =
      ((5 + (n-d)).choose (n+1) : ℝ) - ((n+2).choose 1 : ℝ) * ((4+(n-d)).choose (n+1) : ℝ) +
         ((n+2).choose 2 : ℝ) * ((3+(n-d)).choose (n+1) : ℝ) -
         ((n+2).choose 3 : ℝ) * ((2+(n-d)).choose (n+1) : ℝ) +
         ((n+2).choose 4 : ℝ) * ((1+(n-d)).choose (n+1) : ℝ) := by
  have cell (m : ℕ) : ((m + (n-d)).choose (n+1) : ℝ) =
      if d < m then ((n+1+(m-1-d)).choose (m-1-d) : ℝ) else 0 := by
    split_ifs with hm
    · have he : m+(n-d) = n+1+(m-1-d) := by omega
      rw [he, Nat.choose_symm_of_eq_add (a := n+1) (b := m-1-d) rfl]
    · rw [Nat.choose_eq_zero_of_lt (by omega : m + (n-d) < n+1), Nat.cast_zero]
  rw [cell 5, cell 4, cell 3, cell 2, cell 1]
  by_cases h : d ≤ 4
  · interval_cases d <;> norm_num [Nat.cast_choose_two, choose_three_real, choose_four_real] <;> ring
  · simp [show d ≠ 4 by omega, show ¬d < 5 by omega, show ¬d < 4 by omega, show ¬d < 3 by omega,
      show ¬d < 2 by omega, show ¬d < 1 by omega]

private lemma coefficient_identity (n : ℕ) :
    ((univ.filter fun σ : Equiv.Perm (Fin (n+1)) => IsUpDown σ ∧ bigReturns σ = 4).card : ℝ) =
      ((univ.filter (Weak (N := n+1) (m := 5))).card : ℝ) -
      ((n+2).choose 1 : ℝ) * (univ.filter (Weak (N := n+1) (m := 4))).card +
      ((n+2).choose 2 : ℝ) * (univ.filter (Weak (N := n+1) (m := 3))).card -
      ((n+2).choose 3 : ℝ) * (univ.filter (Weak (N := n+1) (m := 2))).card +
      ((n+2).choose 4 : ℝ) * (univ.filter (Weak (N := n+1) (m := 1))).card := by
  rw [big_card, weak_card, weak_card, weak_card, weak_card, weak_card]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  exact fourth_coefficient n _ (by simpa using card_le_card (descNat_subset σ.val))

private lemma count_identity (n : ℕ) : (M n 4 : ℝ) =
    (OMA.P_oeis_a205494_c3.weakCount (n+6) 5 : ℝ) -
      ((n+7).choose 1 : ℝ) * OMA.P_oeis_a205494_c3.weakCount (n+6) 4 +
      ((n+7).choose 2 : ℝ) * OMA.P_oeis_a205494_c3.weakCount (n+6) 3 -
      ((n+7).choose 3 : ℝ) * OMA.P_oeis_a205494_c3.weakCount (n+6) 2 +
      ((n+7).choose 4 : ℝ) * OMA.P_oeis_a205494_c3.weakCount (n+6) 1 :=
  coefficient_identity (n+5)

private abbrev Strict {N m : ℕ} (f : Fin N → Fin m) : Prop :=
  ∀ i j : Fin N, j.val = i.val+1 → (Even i.val → f i < f j) ∧ (Odd i.val → f j < f i)

private def tagS {N m : ℕ} (f : Fin N → Fin m) (i : Fin N) : Fin m ×ₗ ℕᵒᵈ :=
  toLex (f i, OrderDual.toDual (zlabel i.val))

private lemma tagS_inj {N m : ℕ} (f : Fin N → Fin m) : Function.Injective (tagS f) := by
  intro i j h
  exact Fin.ext <| zlabel_injective <|
    congrArg (fun z : Fin m ×ₗ ℕᵒᵈ => OrderDual.ofDual (ofLex z).2) h

private noncomputable def rankWordS {N m : ℕ} (f : Fin N → Fin m) : Equiv.Perm (Fin N) :=
  (Tuple.sort (tagS f)).symm

private lemma tagS_sorted {N m : ℕ} (f : Fin N → Fin m) :
    StrictMono (fun i => tagS f ((rankWordS f).symm i)) := by
  exact (Tuple.monotone_sort (tagS f)).strictMono_of_injective
    ((tagS_inj f).comp (Tuple.sort (tagS f)).injective)

private lemma rankS_lt {N m : ℕ} (f : Fin N → Fin m) (i j : Fin N) :
    rankWordS f i < rankWordS f j ↔ tagS f i < tagS f j := by
  simpa using ((tagS_sorted f).lt_iff_lt (a := rankWordS f i) (b := rankWordS f j)).symm

private lemma rankedS_upDown {N m : ℕ} {f : Fin N → Fin m} (hf : Strict f) :
    IsUpDown (rankWordS f) := by
  intro i j hj
  constructor
  · intro he
    exact (rankS_lt f i j).2 (Prod.Lex.toLex_lt_toLex.mpr (Or.inl ((hf i j hj).1 he)))
  · intro ho
    exact (rankS_lt f j i).2 (Prod.Lex.toLex_lt_toLex.mpr (Or.inl ((hf i j hj).2 ho)))

private def LabelSortedS {N m : ℕ} (σ : Equiv.Perm (Fin N)) (g : Fin N → Fin m) : Prop :=
  StrictMono (fun i => toLex (g i, OrderDual.toDual (zlabel (σ.symm i).val)))

private lemma strict_of_sorted {N m : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : IsUpDown σ)
    {g : Fin N → Fin m} (hg : LabelSortedS σ g) : Strict (g ∘ σ) := by
  intro i j h
  constructor
  · intro he
    have hz : zlabel i.val < zlabel j.val := h ▸ zlabel_even he
    have hc := Prod.Lex.toLex_lt_toLex.mp (hg ((hσ i j h).1 he))
    simp only [Equiv.symm_apply_apply] at hc
    rcases hc with hc | ⟨_, hc⟩
    · exact hc
    · exact absurd (OrderDual.toDual_lt_toDual.mp hc) hz.not_gt
  · intro ho
    have hz : zlabel j.val < zlabel i.val := h ▸ zlabel_odd ho
    have hc := Prod.Lex.toLex_lt_toLex.mp (hg ((hσ i j h).2 ho))
    simp only [Equiv.symm_apply_apply] at hc
    rcases hc with hc | ⟨_, hc⟩
    · exact hc
    · exact absurd (OrderDual.toDual_lt_toDual.mp hc) hz.not_gt

private lemma rank_of_sortedS {N m : ℕ} {σ : Equiv.Perm (Fin N)}
    {g : Fin N → Fin m} (hg : LabelSortedS σ g) : rankWordS (g ∘ σ) = σ := by
  have hs : StrictMono (tagS (g ∘ σ) ∘ σ.symm) := by
    simpa [tagS, Function.comp_def, LabelSortedS] using hg
  have he : σ.symm = Tuple.sort (tagS (g ∘ σ)) := Tuple.eq_sort_iff.mpr
    ⟨hs.monotone, fun i j h e => ((hs h).ne e).elim⟩
  exact congrArg Equiv.symm he.symm

private lemma fiber_extS {N m : ℕ}
    {v w : Σ σ : {σ : Equiv.Perm (Fin N) // IsUpDown σ}, {g : Fin N → Fin m // LabelSortedS σ.1 g}}
    (hs : v.1.1 = w.1.1) (hg : v.2.1 = w.2.1) : v = w := by
  rcases v with ⟨⟨σ,hσ⟩,⟨g,hg'⟩⟩
  rcases w with ⟨⟨τ,hτ⟩,⟨f,hf'⟩⟩
  change σ = τ at hs
  change g = f at hg
  subst τ; subst f; rfl

private noncomputable def fiberEquivS (N m : ℕ) :
    {f : Fin N → Fin m // Strict f} ≃
      (Σ σ : {σ : Equiv.Perm (Fin N) // IsUpDown σ}, {g : Fin N → Fin m // LabelSortedS σ.1 g}) where
  toFun f := ⟨⟨rankWordS f.1, rankedS_upDown f.2⟩, ⟨f.1 ∘ (rankWordS f.1).symm, tagS_sorted f.1⟩⟩
  invFun v := ⟨v.2.1 ∘ v.1.1, strict_of_sorted v.1.2 v.2.2⟩
  left_inv f := by ext i; simp
  right_inv := by
    rintro ⟨⟨σ,hσ⟩,⟨g,hg⟩⟩
    apply fiber_extS (rank_of_sortedS hg)
    funext i
    change g (σ ((rankWordS (g ∘ σ)).symm i)) = g i
    simp [rank_of_sortedS hg]

private lemma sorted_iff_allowedS {n m : ℕ} (σ : Equiv.Perm (Fin (n+1))) (g : Fin (n+1) → Fin m) :
    LabelSortedS σ g ↔ Allowed (range n \ descNat σ) g := by
  rw [LabelSortedS, Fin.strictMono_iff_lt_succ]
  have hmem (i : Fin n) : i.val ∈ range n \ descNat σ ↔
      ¬ zlabel (σ.symm i.succ).val < zlabel (σ.symm i.castSucc).val := by
    rw [mem_sdiff, mem_descNat]
    exact ⟨fun h => h.2, fun h => ⟨mem_range.mpr i.isLt, h⟩⟩
  constructor
  · intro h i
    have hc := Prod.Lex.toLex_lt_toLex.mp (h i)
    by_cases hd : i.val ∈ range n \ descNat σ
    · rw [if_pos hd]
      rcases hc with lt | ⟨_, lt⟩
      · exact lt
      · exact ((hmem i).1 hd (OrderDual.toDual_lt_toDual.mp lt)).elim
    · rw [if_neg hd, Nat.add_zero]
      exact Fin.le_def.mp (hc.elim (fun h => h.le) (fun h => h.1.le))
  · intro h i
    apply Prod.Lex.toLex_lt_toLex.mpr
    have hi := h i
    by_cases hd : i.val ∈ range n \ descNat σ
    · rw [if_pos hd] at hi
      exact Or.inl (Fin.lt_def.mpr hi)
    · rw [if_neg hd, Nat.add_zero] at hi
      rcases (Fin.le_def.mpr hi).lt_or_eq with l|e
      · exact Or.inl l
      · exact Or.inr ⟨e, OrderDual.toDual_lt_toDual.mpr (not_not.mp ((hmem i).not.mp hd))⟩

private lemma fiber_cardS (n m : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    Fintype.card {g : Fin (n+1) → Fin m // LabelSortedS σ g} =
      (m + (descNat σ).card).choose (n+1) := by
  classical
  let e := (Equiv.subtypeEquivRight (fun g => sorted_iff_allowedS σ g)).trans
    ((shiftEquiv n m (range n \ descNat σ)).trans (subsetsEquiv _ _))
  rw [Fintype.card_congr e]
  have hsub : range n \ descNat σ ⊆ range n := sdiff_subset
  have hd : (descNat σ).card ≤ n := by simpa using card_le_card (descNat_subset σ)
  have hc : (range n \ descNat σ).card = n - (descNat σ).card := by
    rw [card_sdiff_of_subset (descNat_subset σ), card_range]
  simp [before_last hsub, hc, Nat.sub_sub_self hd]

private lemma strict_card (n m : ℕ) :
    (univ.filter (Strict (N := n+1) (m := m))).card =
      ∑ s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ}, (m + (descNat s.val).card).choose (n+1) := by
  classical
  have h := Fintype.card_congr (fiberEquivS (n+1) m)
  rw [Fintype.card_subtype, Fintype.card_sigma] at h
  simp only [fiber_cardS] at h
  exact h

private lemma weak_card_nat (n m : ℕ) :
    (univ.filter (Weak (N := n+1) (m := m))).card =
      ∑ s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ},
        (m + (n - (descNat s.val).card)).choose (n+1) := by
  classical
  have h := Fintype.card_congr (fiberEquiv (n+1) m)
  rw [Fintype.card_subtype, Fintype.card_sigma] at h
  simp only [fiber_card] at h
  exact h

private lemma strict_bounds {n m : ℕ} (hn : 1 ≤ n) {f : Fin (n+1) → Fin (m+2)} (hf : Strict f)
    (i : Fin (n+1)) : i.val % 2 ≤ (f i).val ∧ (f i).val + (1 - i.val % 2) ≤ m + 1 := by
  have hfi := (f i).isLt
  rcases Nat.even_or_odd i.val with he | ho
  · have h0 : i.val % 2 = 0 := Nat.even_iff.mp he
    refine ⟨by omega, ?_⟩
    by_cases hlast : i.val + 1 ≤ n
    · have hj := ((hf i ⟨i.val+1, by omega⟩ rfl).1 he)
      have := (f ⟨i.val+1, by omega⟩).isLt
      rw [Fin.lt_def] at hj
      omega
    · have hk : Odd (i.val - 1) := by
        rw [Nat.odd_iff]; omega
      have hj := ((hf ⟨i.val-1, by omega⟩ i (by simp only; omega)).2 hk)
      have := (f ⟨i.val-1, by omega⟩).isLt
      rw [Fin.lt_def] at hj
      omega
  · have h1 : i.val % 2 = 1 := Nat.odd_iff.mp ho
    have hk : Even (i.val - 1) := by
      rw [Nat.even_iff]; omega
    have hj := ((hf ⟨i.val-1, by omega⟩ i (by simp only; omega)).1 hk)
    rw [Fin.lt_def] at hj
    omega

private lemma shift_card (n m : ℕ) (hn : 1 ≤ n) :
    (univ.filter (Strict (N := n+1) (m := m+2))).card =
      (univ.filter (Weak (N := n+1) (m := m+1))).card := by
  apply Finset.card_nbij' (fun f i => ⟨min ((f i).val - i.val % 2) m, by omega⟩)
    (fun g i => ⟨(g i).val + i.val % 2, by have := (g i).isLt; have := Nat.mod_lt i.val two_pos; omega⟩)
  · intro f hf
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hf ⊢
    intro i j hij
    have bi := strict_bounds hn hf i
    have bj := strict_bounds hn hf j
    constructor
    · intro he
      have h := (hf i j hij).1 he
      have h0 : i.val % 2 = 0 := Nat.even_iff.mp he
      rw [Fin.lt_def] at h
      rw [Fin.le_def]
      simp only
      omega
    · intro ho
      have h := (hf i j hij).2 ho
      have h1 : i.val % 2 = 1 := Nat.odd_iff.mp ho
      rw [Fin.lt_def] at h
      rw [Fin.le_def]
      simp only
      omega
  · intro g hg
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hg ⊢
    intro i j hij
    constructor
    · intro he
      have h := (hg i j hij).1 he
      have h0 : i.val % 2 = 0 := Nat.even_iff.mp he
      rw [Fin.le_def] at h
      rw [Fin.lt_def]
      simp only
      omega
    · intro ho
      have h := (hg i j hij).2 ho
      have h1 : i.val % 2 = 1 := Nat.odd_iff.mp ho
      rw [Fin.le_def] at h
      rw [Fin.lt_def]
      simp only
      omega
  · intro f hf
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hf
    funext i
    have bi := strict_bounds hn hf i
    apply Fin.ext
    simp only
    omega
  · intro g _
    funext i
    have := (g i).isLt
    apply Fin.ext
    simp only
    omega

private lemma sum_by_returns (n : ℕ) (F : ℕ → ℕ) :
    ∑ s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ}, F (descNat s.val).card =
      ∑ k ∈ range (n+1), T (n+1) k * F k := by
  classical
  rw [← Finset.sum_subtype (univ.filter IsUpDown) (by simp) (fun σ => F (descNat σ).card)]
  rw [← Finset.sum_fiberwise_of_maps_to' (g := fun σ => (descNat σ).card) (t := range (n+1))
    (fun σ _ => mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_card (descNat_subset σ))))]
  apply sum_congr rfl
  intro k _
  rw [sum_const, smul_eq_mul, filter_filter]
  congr 1
  unfold T
  congr 1
  apply filter_congr
  intro σ _
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (bigReturns_eq σ h1).trans h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (bigReturns_eq σ h1).symm.trans h2⟩

private lemma returns_lt {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n+1))) (hσ : IsUpDown σ) :
    (descNat σ).card < n := by
  have hle : (descNat σ).card ≤ n := by simpa using card_le_card (descNat_subset σ)
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have hall : descNat σ = range n :=
      eq_of_subset_of_card_le (descNat_subset σ) (by rw [card_range, h])
    have hbig : ∀ i : Fin n, (σ.symm i.succ).val + 1 < (σ.symm i.castSucc).val := by
      intro i
      have hm : i.val ∈ descNat σ := hall ▸ mem_range.mpr i.isLt
      exact (desc_iff_big hσ (by simp)).1 ((mem_descNat σ i).1 hm)
    have key : ∀ j (hj : j ≤ n), 2 * j + (σ.symm ⟨j, by omega⟩).val ≤ (σ.symm 0).val := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 := hbig ⟨j, by omega⟩
        have h2 := ih (by omega)
        have e1 : (⟨j, by omega⟩ : Fin n).succ = (⟨j+1, by omega⟩ : Fin (n+1)) := rfl
        have e2 : (⟨j, by omega⟩ : Fin n).castSucc = (⟨j, by omega⟩ : Fin (n+1)) := rfl
        rw [e1, e2] at h1
        omega
    have h3 := key n le_rfl
    have h4 := (σ.symm 0).isLt
    omega

private lemma T_top {n : ℕ} (hn : 1 ≤ n) : T (n+1) n = 0 := by
  unfold T
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro σ - ⟨h1, h2⟩
  have := returns_lt hn σ h1
  rw [← bigReturns_eq σ h1] at this
  omega

private lemma triangular (p : ℕ) (u : ℕ → ℤ)
    (h : ∀ j, ∑ k ∈ range p, u k * ((j + k + 2).choose (p + 1) : ℤ) = 0) :
    ∀ k < p, u k = 0 := by
  have step : ∀ t, ∀ k < p, p - 1 - k = t → u k = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro k hk ht
      have hj := h t
      rw [Finset.sum_eq_single k] at hj
      · rw [show t + k + 2 = p + 1 by omega, Nat.choose_self] at hj
        simpa using hj
      · intro b hb hbk
        have hb' := mem_range.mp hb
        rcases lt_or_gt_of_ne hbk with hlt | hgt
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        · rw [ih (p - 1 - b) (by omega) b hb' rfl]; simp
      · intro hk'; exact absurd (mem_range.mpr hk) hk'
  exact fun k hk => step _ k hk rfl

private lemma T_symm (n : ℕ) (hn : 1 ≤ n) : ∀ k < n, T (n+1) k = T (n+1) (n - 1 - k) := by
  have key : ∀ m, ∑ k ∈ range (n+1), T (n+1) k * (m + 2 + k).choose (n+1) =
      ∑ k ∈ range (n+1), T (n+1) k * (m + 1 + (n - k)).choose (n+1) := by
    intro m
    rw [← sum_by_returns n (fun d => (m + 2 + d).choose (n+1)),
      ← sum_by_returns n (fun d => (m + 1 + (n - d)).choose (n+1)),
      ← strict_card, ← weak_card_nat, shift_card n m hn]
  have key2 : ∀ m, ∑ k ∈ range n, ((T (n+1) k : ℤ) - T (n+1) (n - 1 - k)) *
      ((m + k + 2).choose (n+1) : ℤ) = 0 := by
    intro m
    have h := key m
    simp only [sum_range_succ, T_top hn, zero_mul, add_zero] at h
    rw [← sum_range_reflect (fun k => T (n+1) k * (m + 1 + (n - k)).choose (n+1)) n] at h
    have h' : ∑ k ∈ range n, T (n+1) k * (m + k + 2).choose (n+1) =
        ∑ k ∈ range n, T (n+1) (n - 1 - k) * (m + k + 2).choose (n+1) := by
      rw [sum_congr rfl (fun k _ => by rw [show m + k + 2 = m + 2 + k by omega]), h]
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      rw [show m + 1 + (n - (n - 1 - k)) = m + k + 2 by omega]
    have h'' := congrArg (fun z : ℕ => (z : ℤ)) h'
    push_cast at h''
    simp only [sub_mul, sum_sub_distrib, h'', sub_self]
  intro k hk
  have := triangular n _ key2 k hk
  omega

private lemma row_col (n : ℕ) : M n 4 = M 4 n := by
  unfold M
  have h := T_symm (n+5) (by omega) n (by omega)
  rw [show n + 4 + 2 = n + 5 + 1 by omega, show 4 + n + 2 = n + 5 + 1 by omega, h,
    show n + 5 - 1 - n = 4 by omega]

end OMA.P_oeis_a205494_c3.ZigzagCoefficient

namespace OMA.P_oeis_a205494_c3.GeneratingFunction

open OMA.S_oeis_a205494_c3 OMA.P_oeis_a205494_c3
open Matrix Finset
open scoped BigOperators

private abbrev MatZ := Matrix (Fin 5) (Fin 5) ℤ

private def transferZ (m : ℕ) : MatZ :=
  fun i j => if 5-m ≤ i.val ∧ 5-m ≤ j.val ∧ 9-m ≤ i.val+j.val then 1 else 0

private def massZ (A : MatZ) : ℤ := ∑ i, ∑ j, A i j

private lemma massZ_add (A B : MatZ) : massZ (A + B) = massZ A + massZ B := by
  simp [massZ, Finset.sum_add_distrib]

private lemma massZ_sub (A B : MatZ) : massZ (A - B) = massZ A - massZ B := by
  simp [massZ, Finset.sum_sub_distrib]

private lemma massZ_smul (c : ℤ) (A : MatZ) : massZ (c • A) = c * massZ A := by
  simp [massZ, Finset.mul_sum]

private lemma massZ_zero : massZ 0 = 0 := by
  simp [massZ]

private lemma transferZ_pow_map (m k : ℕ) :
    (transferZ m ^ k).map (Int.castRingHom ℝ) = transfer m ^ k := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    simp only [transferZ, transfer]
    split_ifs <;> simp

private lemma massZ_cast (m k : ℕ) :
    (massZ (transferZ m ^ k) : ℝ) = mass (transfer m ^ k) := by
  rw [← transferZ_pow_map m k]
  simp [massZ, mass]

private lemma M_count_identity : CountIdentity (fun k => M k 4) := by
  intro k
  rw [OMA.P_oeis_a205494_c3.ZigzagCoefficient.count_identity k,
    walk_identity k 5 (by decide) (by decide),
    walk_identity k 4 (by decide) (by decide),
    walk_identity k 3 (by decide) (by decide),
    walk_identity k 2 (by decide) (by decide),
    walk_identity k 1 (by decide) (by decide)]

private lemma M_eq_massZ (n : ℕ) :
    (M n 4 : ℤ) =
      massZ (transferZ 5 ^ (n+5))
      - ((n+7).choose 1 : ℤ) * massZ (transferZ 4 ^ (n+5))
      + ((n+7).choose 2 : ℤ) * massZ (transferZ 3 ^ (n+5))
      - ((n+7).choose 3 : ℤ) * massZ (transferZ 2 ^ (n+5))
      + ((n+7).choose 4 : ℤ) * massZ (transferZ 1 ^ (n+5)) := by
  have h := M_count_identity n
  rw [← massZ_cast 5, ← massZ_cast 4, ← massZ_cast 3, ← massZ_cast 2, ← massZ_cast 1] at h
  exact_mod_cast h

private def walkVec (m : ℕ) : ℕ → Fin 5 → ℤ
  | 0 => fun _ => 1
  | k + 1 => transferZ m *ᵥ walkVec m k

private lemma walkVec_eq (m k : ℕ) :
    walkVec m k = (transferZ m ^ k) *ᵥ (fun _ => 1) := by
  induction k with
  | zero => simp [walkVec]
  | succ k ih => rw [walkVec, ih, pow_succ', Matrix.mulVec_mulVec]

private lemma massZ_eq_walkVec (m k : ℕ) :
    massZ (transferZ m ^ k) = ∑ i, walkVec m k i := by
  rw [walkVec_eq]
  simp [massZ, Matrix.mulVec, dotProduct]

private lemma annih1 : transferZ 1 ^ 2 - transferZ 1 = 0 := by decide
private lemma annih2 : transferZ 2 ^ 3 - transferZ 2 ^ 2 - transferZ 2 = 0 := by decide
private lemma annih3 : transferZ 3 ^ 4 - (2 : ℤ) • transferZ 3 ^ 3 - transferZ 3 ^ 2 + transferZ 3 = 0 := by decide
private lemma annih4 :
    transferZ 4 ^ 5 - (2 : ℤ) • transferZ 4 ^ 4 - (3 : ℤ) • transferZ 4 ^ 3 +
      transferZ 4 ^ 2 + transferZ 4 = 0 := by decide
private lemma annih5 :
    transferZ 5 ^ 5 - (3 : ℤ) • transferZ 5 ^ 4 - (3 : ℤ) • transferZ 5 ^ 3 +
      (4 : ℤ) • transferZ 5 ^ 2 + transferZ 5 - 1 = 0 := by decide

private lemma rec1 (k : ℕ) :
    massZ (transferZ 1 ^ (k + 6)) - massZ (transferZ 1 ^ (k + 5)) = 0 := by
  have h : massZ (transferZ 1 ^ (k + 4) * (transferZ 1 ^ 2 - transferZ 1)) = 0 := by
    rw [annih1, mul_zero, massZ_zero]
  rw [mul_sub, ← pow_add, ← pow_succ, massZ_sub] at h
  simpa only [show k + 4 + 2 = k + 6 by omega, show k + 4 + 1 = k + 5 by omega] using h

private lemma rec2 (k : ℕ) :
    massZ (transferZ 2 ^ (k + 7)) - massZ (transferZ 2 ^ (k + 6)) -
      massZ (transferZ 2 ^ (k + 5)) = 0 := by
  have h : massZ (transferZ 2 ^ (k + 4) * (transferZ 2 ^ 3 - transferZ 2 ^ 2 - transferZ 2)) = 0 := by
    rw [annih2, mul_zero, massZ_zero]
  rw [mul_sub, mul_sub, ← pow_add, ← pow_add, ← pow_succ, massZ_sub, massZ_sub] at h
  simpa only [show k + 4 + 3 = k + 7 by omega, show k + 4 + 2 = k + 6 by omega,
    show k + 4 + 1 = k + 5 by omega] using h

private lemma rec3 (k : ℕ) :
    massZ (transferZ 3 ^ (k + 8)) - 2 * massZ (transferZ 3 ^ (k + 7)) -
      massZ (transferZ 3 ^ (k + 6)) + massZ (transferZ 3 ^ (k + 5)) = 0 := by
  have h : massZ (transferZ 3 ^ (k + 4) *
      (transferZ 3 ^ 4 - (2 : ℤ) • transferZ 3 ^ 3 - transferZ 3 ^ 2 + transferZ 3)) = 0 := by
    rw [annih3, mul_zero, massZ_zero]
  rw [mul_add, mul_sub, mul_sub, mul_smul_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_succ,
    massZ_add, massZ_sub, massZ_sub, massZ_smul] at h
  simpa only [show k + 4 + 4 = k + 8 by omega, show k + 4 + 3 = k + 7 by omega,
    show k + 4 + 2 = k + 6 by omega, show k + 4 + 1 = k + 5 by omega] using h

private lemma rec4 (k : ℕ) :
    massZ (transferZ 4 ^ (k + 9)) - 2 * massZ (transferZ 4 ^ (k + 8)) -
      3 * massZ (transferZ 4 ^ (k + 7)) + massZ (transferZ 4 ^ (k + 6)) +
      massZ (transferZ 4 ^ (k + 5)) = 0 := by
  have h : massZ (transferZ 4 ^ (k + 4) *
      (transferZ 4 ^ 5 - (2 : ℤ) • transferZ 4 ^ 4 - (3 : ℤ) • transferZ 4 ^ 3 +
        transferZ 4 ^ 2 + transferZ 4)) = 0 := by
    rw [annih4, mul_zero, massZ_zero]
  rw [mul_add, mul_add, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, ← pow_add, ← pow_add,
    ← pow_add, ← pow_add, ← pow_succ, massZ_add, massZ_add, massZ_sub, massZ_sub, massZ_smul,
    massZ_smul] at h
  simpa only [show k + 4 + 5 = k + 9 by omega, show k + 4 + 4 = k + 8 by omega,
    show k + 4 + 3 = k + 7 by omega, show k + 4 + 2 = k + 6 by omega,
    show k + 4 + 1 = k + 5 by omega] using h

private lemma rec5 (k : ℕ) :
    massZ (transferZ 5 ^ (k + 10)) - 3 * massZ (transferZ 5 ^ (k + 9)) -
      3 * massZ (transferZ 5 ^ (k + 8)) + 4 * massZ (transferZ 5 ^ (k + 7)) +
      massZ (transferZ 5 ^ (k + 6)) - massZ (transferZ 5 ^ (k + 5)) = 0 := by
  have h : massZ (transferZ 5 ^ (k + 5) *
      (transferZ 5 ^ 5 - (3 : ℤ) • transferZ 5 ^ 4 - (3 : ℤ) • transferZ 5 ^ 3 +
        (4 : ℤ) • transferZ 5 ^ 2 + transferZ 5 - 1)) = 0 := by
    rw [annih5, mul_zero, massZ_zero]
  rw [mul_sub, mul_add, mul_add, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm,
    mul_one, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_succ, massZ_sub, massZ_add,
    massZ_add, massZ_sub, massZ_sub, massZ_smul, massZ_smul, massZ_smul] at h
  simpa only [show k + 5 + 5 = k + 10 by omega, show k + 5 + 4 = k + 9 by omega,
    show k + 5 + 3 = k + 8 by omega, show k + 5 + 2 = k + 7 by omega,
    show k + 5 + 1 = k + 6 by omega] using h

noncomputable section

private abbrev Xz : PowerSeries ℤ := PowerSeries.X

private def f1 : PowerSeries ℤ := 1 - Xz
private def f2 : PowerSeries ℤ := 1 - Xz - Xz ^ 2
private def f3 : PowerSeries ℤ := 1 - 2 * Xz - Xz ^ 2 + Xz ^ 3
private def f4 : PowerSeries ℤ := 1 - 2 * Xz - 3 * Xz ^ 2 + Xz ^ 3 + Xz ^ 4
private def f5 : PowerSeries ℤ := 1 - 3 * Xz - 3 * Xz ^ 2 + 4 * Xz ^ 3 + Xz ^ 4 - Xz ^ 5

private def U (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => massZ (transferZ m ^ (n + 5))

private lemma coeff_ofNat_mul (c : ℕ) [c.AtLeastTwo] (n : ℕ) (F : PowerSeries ℤ) :
    PowerSeries.coeff n ((OfNat.ofNat c : PowerSeries ℤ) * F) = (c : ℤ) * PowerSeries.coeff n F := by
  have hc : (OfNat.ofNat c : PowerSeries ℤ) = PowerSeries.C (c : ℤ) := by
    change ((c : ℕ) : PowerSeries ℤ) = PowerSeries.C ((c : ℕ) : ℤ)
    rw [map_natCast]
  rw [hc, PowerSeries.coeff_C_mul]

private lemma coeff_X_pow_mul (k n : ℕ) (F : PowerSeries ℤ) :
    PowerSeries.coeff n (Xz ^ k * F) = if k ≤ n then PowerSeries.coeff (n - k) F else 0 := by
  rw [mul_comm, PowerSeries.coeff_mul_X_pow']

private lemma coeff_X_mul (n : ℕ) (F : PowerSeries ℤ) :
    PowerSeries.coeff n (Xz * F) = if 1 ≤ n then PowerSeries.coeff (n - 1) F else 0 := by
  simpa using coeff_X_pow_mul 1 n F

private lemma coeff_ofNat_mul_X_pow (c : ℕ) [c.AtLeastTwo] (k n : ℕ) :
    PowerSeries.coeff n ((OfNat.ofNat c : PowerSeries ℤ) * Xz ^ k) =
      if n = k then (c : ℤ) else 0 := by
  rw [coeff_ofNat_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

private lemma coeff_one_eq (n : ℕ) :
    PowerSeries.coeff n (1 : PowerSeries ℤ) = if n = 0 then 1 else 0 :=
  PowerSeries.coeff_one n

private lemma coeff_ofNat_eq (c : ℕ) [c.AtLeastTwo] (n : ℕ) :
    PowerSeries.coeff n (OfNat.ofNat c : PowerSeries ℤ) = if n = 0 then (c : ℤ) else 0 := by
  have hc : (OfNat.ofNat c : PowerSeries ℤ) = PowerSeries.C (c : ℤ) := by
    change ((c : ℕ) : PowerSeries ℤ) = PowerSeries.C ((c : ℕ) : ℤ)
    rw [map_natCast]
  rw [hc, PowerSeries.coeff_C]

private lemma eq_U1 : f1 * U 1 = 1 := by
  ext n
  have hl : f1 * U 1 = U 1 - Xz * U 1 := by unfold f1; ring
  rw [hl, map_sub, coeff_X_mul, coeff_one_eq]
  simp only [U, PowerSeries.coeff_mk]
  rcases n with _ | k
  · simp [massZ_eq_walkVec]; decide
  · simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte,
      Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    simpa [show k + 1 + 5 = k + 6 by omega] using rec1 k

private lemma eq_U2 : f2 * U 2 = 21 + 13 * Xz := by
  ext n
  have hl : f2 * U 2 = U 2 - Xz * U 2 - Xz ^ 2 * U 2 := by unfold f2; ring
  rw [hl, map_sub, map_sub, coeff_X_mul, coeff_X_pow_mul, map_add, coeff_ofNat_eq,
    show (13 : PowerSeries ℤ) * Xz = (13 : PowerSeries ℤ) * Xz ^ 1 by ring, coeff_ofNat_mul_X_pow]
  simp only [U, PowerSeries.coeff_mk]
  by_cases hn : n < 2
  · interval_cases n <;> simp [massZ_eq_walkVec] <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ↓reduceIte,
      show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
      show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, add_zero]
    simpa [show k + 2 + 5 = k + 7 by omega, show k + 1 + 5 = k + 6 by omega] using rec2 k

private lemma eq_U3 : f3 * U 3 = 157 + 39 * Xz - 70 * Xz ^ 2 := by
  ext n
  have hl : f3 * U 3 = U 3 - (2 : PowerSeries ℤ) * (Xz * U 3) - Xz ^ 2 * U 3 + Xz ^ 3 * U 3 := by
    unfold f3; ring
  rw [hl, map_add, map_sub, map_sub, coeff_ofNat_mul, coeff_X_mul, coeff_X_pow_mul, coeff_X_pow_mul,
    map_sub, map_add, coeff_ofNat_eq,
    show (39 : PowerSeries ℤ) * Xz = (39 : PowerSeries ℤ) * Xz ^ 1 by ring,
    coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow]
  simp only [U, PowerSeries.coeff_mk]
  by_cases hn : n < 3
  · interval_cases n <;> simp [massZ_eq_walkVec] <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      ↓reduceIte, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      show k + 3 - 3 = k by omega, show k + 3 ≠ 0 by omega, show k + 3 ≠ 1 by omega,
      show k + 3 ≠ 2 by omega, add_zero, sub_zero]
    simpa [show k + 3 + 5 = k + 8 by omega, show k + 2 + 5 = k + 7 by omega,
      show k + 1 + 5 = k + 6 by omega] using rec3 k

private lemma eq_U4 : f4 * U 4 = 707 + 623 * Xz - 331 * Xz ^ 2 - 246 * Xz ^ 3 := by
  ext n
  have hl : f4 * U 4 = U 4 - (2 : PowerSeries ℤ) * (Xz * U 4) - (3 : PowerSeries ℤ) * (Xz ^ 2 * U 4) +
      Xz ^ 3 * U 4 + Xz ^ 4 * U 4 := by
    unfold f4; ring
  rw [hl, map_add, map_add, map_sub, map_sub, coeff_ofNat_mul, coeff_ofNat_mul, coeff_X_mul,
    coeff_X_pow_mul, coeff_X_pow_mul, coeff_X_pow_mul, map_sub, map_sub, map_add, coeff_ofNat_eq,
    show (623 : PowerSeries ℤ) * Xz = (623 : PowerSeries ℤ) * Xz ^ 1 by ring,
    coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow]
  simp only [U, PowerSeries.coeff_mk]
  by_cases hn : n < 4
  · interval_cases n <;> simp [massZ_eq_walkVec] <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    simp only [show 1 ≤ k + 4 by omega, show 2 ≤ k + 4 by omega, show 3 ≤ k + 4 by omega,
      show 4 ≤ k + 4 by omega, ↓reduceIte, show k + 4 - 1 = k + 3 by omega,
      show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega,
      show k + 4 - 4 = k by omega, show k + 4 ≠ 0 by omega, show k + 4 ≠ 1 by omega,
      show k + 4 ≠ 2 by omega, show k + 4 ≠ 3 by omega, add_zero, sub_zero]
    simpa [show k + 4 + 5 = k + 9 by omega, show k + 3 + 5 = k + 8 by omega,
      show k + 2 + 5 = k + 7 by omega, show k + 1 + 5 = k + 6 by omega] using rec4 k

private lemma eq_U5 :
    f5 * U 5 = 2353 + 1213 * Xz - 2819 * Xz ^ 2 - 481 * Xz ^ 3 + 671 * Xz ^ 4 := by
  ext n
  have hl : f5 * U 5 = U 5 - (3 : PowerSeries ℤ) * (Xz * U 5) - (3 : PowerSeries ℤ) * (Xz ^ 2 * U 5) +
      (4 : PowerSeries ℤ) * (Xz ^ 3 * U 5) + Xz ^ 4 * U 5 - Xz ^ 5 * U 5 := by
    unfold f5; ring
  rw [hl, map_sub, map_add, map_add, map_sub, map_sub, coeff_ofNat_mul, coeff_ofNat_mul,
    coeff_ofNat_mul, coeff_X_mul, coeff_X_pow_mul, coeff_X_pow_mul, coeff_X_pow_mul,
    coeff_X_pow_mul, map_add, map_sub, map_sub, map_add, coeff_ofNat_eq,
    show (1213 : PowerSeries ℤ) * Xz = (1213 : PowerSeries ℤ) * Xz ^ 1 by ring,
    coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow]
  simp only [U, PowerSeries.coeff_mk]
  by_cases hn : n < 5
  · interval_cases n <;> simp [massZ_eq_walkVec] <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp only [show 1 ≤ k + 5 by omega, show 2 ≤ k + 5 by omega, show 3 ≤ k + 5 by omega,
      show 4 ≤ k + 5 by omega, show 5 ≤ k + 5 by omega, ↓reduceIte,
      show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
      show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega,
      show k + 5 - 5 = k by omega, show k + 5 ≠ 0 by omega, show k + 5 ≠ 1 by omega,
      show k + 5 ≠ 2 by omega, show k + 5 ≠ 3 by omega, show k + 5 ≠ 4 by omega,
      add_zero, sub_zero]
    simpa [show k + 5 + 5 = k + 10 by omega, show k + 4 + 5 = k + 9 by omega,
      show k + 3 + 5 = k + 8 by omega, show k + 2 + 5 = k + 7 by omega,
      show k + 1 + 5 = k + 6 by omega] using rec5 k

/-- Formal derivative on `PowerSeries ℤ`. -/
private def psDeriv (F : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℤ) * PowerSeries.coeff (n + 1) F

private lemma psDeriv_add (F G : PowerSeries ℤ) :
    psDeriv (F + G) = psDeriv F + psDeriv G := by
  ext n; simp [psDeriv]; ring

private lemma psDeriv_sub (F G : PowerSeries ℤ) :
    psDeriv (F - G) = psDeriv F - psDeriv G := by
  ext n; simp [psDeriv]; ring

private lemma psDeriv_neg (F : PowerSeries ℤ) :
    psDeriv (-F) = -psDeriv F := by
  ext n; simp [psDeriv]

private lemma psDeriv_ofNat (c : ℕ) [c.AtLeastTwo] :
    psDeriv (ofNat(c) : PowerSeries ℤ) = 0 := by
  ext n
  simp [psDeriv, coeff_ofNat_eq]

private lemma psDeriv_one : psDeriv (1 : PowerSeries ℤ) = 0 := by
  ext n
  simp [psDeriv]

private lemma psDeriv_X : psDeriv Xz = 1 := by
  ext n
  simp only [psDeriv, PowerSeries.coeff_mk, Xz, PowerSeries.coeff_X, PowerSeries.coeff_one]
  split_ifs <;> omega

private lemma psDeriv_mul (F G : PowerSeries ℤ) :
    psDeriv (F * G) = psDeriv F * G + F * psDeriv G := by
  ext n
  simp only [psDeriv, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul, Finset.mul_sum]
  have hsplit : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        ((n + 1 : ℕ) : ℤ) * (PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G) =
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        (p.1 : ℤ) * PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G) +
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        PowerSeries.coeff p.1 F * ((p.2 : ℤ) * PowerSeries.coeff p.2 G)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = n + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have : ((n + 1 : ℕ) : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) := by omega
    rw [this]; ring
  rw [hsplit, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp

private lemma psDeriv_pow (F : PowerSeries ℤ) (j : ℕ) :
    psDeriv (F ^ (j + 1)) = (((j + 1 : ℕ) : ℤ) : PowerSeries ℤ) * F ^ j * psDeriv F := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, psDeriv_mul, ih]
    push_cast
    ring

private lemma psDeriv_X_pow (k : ℕ) :
    psDeriv (Xz ^ (k + 1)) = (((k + 1 : ℕ) : ℤ) : PowerSeries ℤ) * Xz ^ k := by
  rw [psDeriv_pow, psDeriv_X, mul_one]

private lemma psDeriv_quot_step {f F R : PowerSeries ℤ} {j : ℕ}
    (h : f ^ (j + 1) * F = R) :
    f ^ (j + 2) * psDeriv F =
      f * psDeriv R - (((j + 1 : ℕ) : ℤ) : PowerSeries ℤ) * psDeriv f * R := by
  have hd := congrArg psDeriv h
  rw [psDeriv_mul, psDeriv_pow] at hd
  have h1 := congrArg (f * ·) hd
  have h2 : f * ((((j + 1 : ℕ) : ℤ) : PowerSeries ℤ) * f ^ j * psDeriv f * F +
      f ^ (j + 1) * psDeriv F) =
      (((j + 1 : ℕ) : ℤ) : PowerSeries ℤ) * psDeriv f * (f ^ (j + 1) * F) +
      f ^ (j + 2) * psDeriv F := by ring
  rw [h2, h] at h1
  linear_combination h1

private lemma psDeriv_X_pow_mul (r : ℕ) (g : ℕ → ℤ) :
    psDeriv (Xz ^ (r + 1) * PowerSeries.mk g) =
      Xz ^ r * PowerSeries.mk (fun n => ((n + r + 1 : ℕ) : ℤ) * g n) := by
  ext s
  simp only [psDeriv, PowerSeries.coeff_mk, coeff_X_pow_mul]
  by_cases hs : r ≤ s
  · have hs1 : r + 1 ≤ s + 1 := by omega
    simp only [hs, hs1, ↓reduceIte, show s + 1 - (r + 1) = s - r by omega,
      show s - r + r + 1 = s + 1 by omega]
  · have hs1 : ¬ (r + 1 ≤ s + 1) := by omega
    simp [hs, hs1]

private lemma choose_one_Z (n : ℕ) : ((n + 7).choose 1 : ℤ) = ((n + 7 : ℕ) : ℤ) := by
  simp

private lemma choose_two_Z (n : ℕ) :
    2 * ((n + 7).choose 2 : ℤ) = ((n + 6 : ℕ) : ℤ) * ((n + 7 : ℕ) : ℤ) := by
  have h := congrArg (fun z : ℕ => (z : ℤ)) (Nat.descFactorial_eq_factorial_mul_choose (n + 7) 2)
  norm_num [Nat.descFactorial_succ, Nat.factorial] at h
  push_cast at h ⊢
  linarith

private lemma choose_three_Z (n : ℕ) :
    6 * ((n + 7).choose 3 : ℤ) =
      ((n + 5 : ℕ) : ℤ) * ((n + 6 : ℕ) : ℤ) * ((n + 7 : ℕ) : ℤ) := by
  have h := congrArg (fun z : ℕ => (z : ℤ)) (Nat.descFactorial_eq_factorial_mul_choose (n + 7) 3)
  norm_num [Nat.descFactorial_succ, Nat.factorial] at h
  push_cast at h ⊢
  linarith

private lemma choose_four_Z (n : ℕ) :
    24 * ((n + 7).choose 4 : ℤ) =
      ((n + 4 : ℕ) : ℤ) * ((n + 5 : ℕ) : ℤ) * ((n + 6 : ℕ) : ℤ) * ((n + 7 : ℕ) : ℤ) := by
  have h := congrArg (fun z : ℕ => (z : ℤ)) (Nat.descFactorial_eq_factorial_mul_choose (n + 7) 4)
  norm_num [Nat.descFactorial_succ, Nat.factorial] at h
  push_cast at h ⊢
  linarith

private def V (m k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((n + 7).choose k : ℤ) * massZ (transferZ m ^ (n + 5))

private lemma deriv_f1 : psDeriv f1 = -1 := by
  unfold f1
  rw [psDeriv_sub, psDeriv_one, psDeriv_X]
  ring

private lemma deriv_f2 : psDeriv f2 = -1 - 2 * Xz := by
  unfold f2
  rw [psDeriv_sub, psDeriv_sub, psDeriv_one, psDeriv_X, psDeriv_X_pow 1]
  push_cast; ring

private lemma deriv_f3 : psDeriv f3 = -2 - 2 * Xz + 3 * Xz ^ 2 := by
  unfold f3
  simp only [psDeriv_add, psDeriv_sub, psDeriv_mul, psDeriv_ofNat, psDeriv_one, psDeriv_X,
    psDeriv_X_pow, zero_mul, zero_add]
  push_cast; ring

private lemma deriv_f4 : psDeriv f4 = -2 - 6 * Xz + 3 * Xz ^ 2 + 4 * Xz ^ 3 := by
  unfold f4
  simp only [psDeriv_add, psDeriv_sub, psDeriv_mul, psDeriv_ofNat, psDeriv_one, psDeriv_X,
    psDeriv_X_pow, zero_mul, zero_add]
  push_cast; ring

private lemma term5_eq :
    f5 * (Xz ^ 7 * U 5) =
      Xz ^ 7 * (2353 + 1213 * Xz - 2819 * Xz ^ 2 - 481 * Xz ^ 3 + 671 * Xz ^ 4) := by
  calc
    f5 * (Xz ^ 7 * U 5) = Xz ^ 7 * (f5 * U 5) := by ring
    _ = _ := by rw [eq_U5]

private lemma term4_eq :
    f4 ^ 2 * (Xz ^ 6 * V 4 1) =
      4949 * Xz ^ 6 - 3500 * Xz ^ 7 - 22306 * Xz ^ 8 - 5550 * Xz ^ 9 +
        16615 * Xz ^ 10 + 6410 * Xz ^ 11 - 3377 * Xz ^ 12 - 1476 * Xz ^ 13 := by
  have h0 : f4 ^ 1 * (Xz ^ 7 * U 4) =
      707 * Xz ^ 7 + 623 * Xz ^ 8 - 331 * Xz ^ 9 - 246 * Xz ^ 10 := by
    calc
      f4 ^ 1 * (Xz ^ 7 * U 4) = Xz ^ 7 * (f4 * U 4) := by ring
      _ = Xz ^ 7 * (707 + 623 * Xz - 331 * Xz ^ 2 - 246 * Xz ^ 3) := by rw [eq_U4]
      _ = _ := by ring
  have h1 := psDeriv_quot_step h0
  have hderiv : psDeriv (Xz ^ 7 * U 4) = Xz ^ 6 * V 4 1 := by
    unfold U V
    rw [psDeriv_X_pow_mul 6]
    congr 1; ext n; simp; left; ring
  rw [hderiv] at h1
  rw [h1, deriv_f4]
  simp only [psDeriv_add, psDeriv_sub, psDeriv_mul, psDeriv_ofNat, psDeriv_X_pow, zero_mul,
    zero_add]
  unfold f4
  push_cast
  ring

private lemma term3_eq :
    f3 ^ 3 * (2 * Xz ^ 5 * V 3 2) =
      6594 * Xz ^ 5 - 19796 * Xz ^ 6 - 2166 * Xz ^ 7 + 41874 * Xz ^ 8 -
        8074 * Xz ^ 9 - 27072 * Xz ^ 10 + 7992 * Xz ^ 11 + 5680 * Xz ^ 12 - 2100 * Xz ^ 13 := by
  have h0 : f3 ^ 1 * (Xz ^ 7 * U 3) = 157 * Xz ^ 7 + 39 * Xz ^ 8 - 70 * Xz ^ 9 := by
    calc
      f3 ^ 1 * (Xz ^ 7 * U 3) = Xz ^ 7 * (f3 * U 3) := by ring
      _ = Xz ^ 7 * (157 + 39 * Xz - 70 * Xz ^ 2) := by rw [eq_U3]
      _ = _ := by ring
  have h1 := psDeriv_quot_step h0
  have h1' : f3 ^ 2 * psDeriv (Xz ^ 7 * U 3) =
      1099 * Xz ^ 6 - 1572 * Xz ^ 7 - 1961 * Xz ^ 8 + 1514 * Xz ^ 9 +
        685 * Xz ^ 10 - 420 * Xz ^ 11 := by
    rw [h1, deriv_f3]
    simp only [psDeriv_add, psDeriv_sub, psDeriv_mul, psDeriv_ofNat, psDeriv_X_pow, zero_mul,
      zero_add]
    unfold f3
    push_cast
    ring
  have h2 := psDeriv_quot_step h1'
  have hderiv : psDeriv (psDeriv (Xz ^ 7 * U 3)) = 2 * Xz ^ 5 * V 3 2 := by
    unfold U V
    rw [psDeriv_X_pow_mul 6, psDeriv_X_pow_mul 5]
    rw [show (2 : PowerSeries ℤ) * Xz ^ 5 * PowerSeries.mk (fun n => ((n + 7).choose 2 : ℤ) * massZ (transferZ 3 ^ (n + 5))) =
      Xz ^ 5 * ((2 : PowerSeries ℤ) * PowerSeries.mk (fun n => ((n + 7).choose 2 : ℤ) * massZ (transferZ 3 ^ (n + 5)))) by ring]
    congr 1
    ext n
    rw [coeff_ofNat_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hc := choose_two_Z n
    have h5s : ((n + 5 + 1 : ℕ) : ℤ) = ((n + 6 : ℕ) : ℤ) := by push_cast; ring
    have h6s : ((n + 6 + 1 : ℕ) : ℤ) = ((n + 7 : ℕ) : ℤ) := by push_cast; ring
    rw [h5s, h6s]
    calc
      ((n + 6 : ℕ) : ℤ) * (((n + 7 : ℕ) : ℤ) * massZ (transferZ 3 ^ (n + 5)))
        = (((n + 6 : ℕ) : ℤ) * ((n + 7 : ℕ) : ℤ)) * massZ (transferZ 3 ^ (n + 5)) := by ring
      _ = (2 * ((n + 7).choose 2 : ℤ)) * massZ (transferZ 3 ^ (n + 5)) := by rw [← hc]
      _ = 2 * (((n + 7).choose 2 : ℤ) * massZ (transferZ 3 ^ (n + 5))) := by ring
  rw [hderiv] at h2
  rw [h2, deriv_f3]
  simp only [psDeriv_add, psDeriv_sub, psDeriv_mul, psDeriv_ofNat, psDeriv_X_pow, zero_mul,
    zero_add]
  unfold f3
  push_cast
  ring

private lemma term2_eq :
    f2 ^ 4 * (6 * Xz ^ 4 * V 2 3) =
      4410 * Xz ^ 4 - 6216 * Xz ^ 5 - 9156 * Xz ^ 6 + 11328 * Xz ^ 7 +
        11022 * Xz ^ 8 - 5160 * Xz ^ 9 - 6720 * Xz ^ 10 - 1560 * Xz ^ 11 := by
  have h0 : f2 ^ 1 * (Xz ^ 7 * U 2) = 21 * Xz ^ 7 + 13 * Xz ^ 8 := by
    calc
      f2 ^ 1 * (Xz ^ 7 * U 2) = Xz ^ 7 * (f2 * U 2) := by ring
      _ = Xz ^ 7 * (21 + 13 * Xz) := by rw [eq_U2]
      _ = _ := by ring
  have h1 := psDeriv_quot_step h0
  have h1' : f2 ^ 2 * psDeriv (Xz ^ 7 * U 2) =
      147 * Xz ^ 6 - 22 * Xz ^ 7 - 196 * Xz ^ 8 - 78 * Xz ^ 9 := by
    rw [h1, deriv_f2]
    simp only [psDeriv_add, psDeriv_mul, psDeriv_ofNat, psDeriv_X_pow, zero_mul,
      zero_add]
    unfold f2
    push_cast
    ring
  have h2 := psDeriv_quot_step h1'
  have h2' : f2 ^ 3 * psDeriv (psDeriv (Xz ^ 7 * U 2)) =
      882 * Xz ^ 5 - 742 * Xz ^ 6 - 1752 * Xz ^ 7 + 540 * Xz ^ 8 +
        1330 * Xz ^ 9 + 390 * Xz ^ 10 := by
    rw [h2, deriv_f2]
    simp only [psDeriv_sub, psDeriv_mul, psDeriv_ofNat, psDeriv_X_pow, zero_mul,
      zero_add]
    unfold f2
    push_cast
    ring
  have h3 := psDeriv_quot_step h2'
  have hderiv : psDeriv (psDeriv (psDeriv (Xz ^ 7 * U 2))) = 6 * Xz ^ 4 * V 2 3 := by
    unfold U V
    rw [psDeriv_X_pow_mul 6, psDeriv_X_pow_mul 5, psDeriv_X_pow_mul 4]
    rw [show (6 : PowerSeries ℤ) * Xz ^ 4 * PowerSeries.mk (fun n => ((n + 7).choose 3 : ℤ) * massZ (transferZ 2 ^ (n + 5))) =
      Xz ^ 4 * ((6 : PowerSeries ℤ) * PowerSeries.mk (fun n => ((n + 7).choose 3 : ℤ) * massZ (transferZ 2 ^ (n + 5)))) by ring]
    congr 1
    ext n
    rw [coeff_ofNat_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hc := choose_three_Z n
    have h4 : ((n + 4 + 1 : ℕ) : ℤ) = ((n + 5 : ℕ) : ℤ) := by push_cast; ring
    have h5 : ((n + 5 + 1 : ℕ) : ℤ) = ((n + 6 : ℕ) : ℤ) := by push_cast; ring
    have h6 : ((n + 6 + 1 : ℕ) : ℤ) = ((n + 7 : ℕ) : ℤ) := by push_cast; ring
    rw [h4, h5, h6]
    calc
      ((n + 5 : ℕ) : ℤ) * (((n + 6 : ℕ) : ℤ) * (((n + 7 : ℕ) : ℤ) * massZ (transferZ 2 ^ (n + 5))))
        = (((n + 5 : ℕ) : ℤ) * ((n + 6 : ℕ) : ℤ) * ((n + 7 : ℕ) : ℤ)) * massZ (transferZ 2 ^ (n + 5)) := by ring
      _ = (6 * ((n + 7).choose 3 : ℤ)) * massZ (transferZ 2 ^ (n + 5)) := by rw [← hc]
      _ = 6 * (((n + 7).choose 3 : ℤ) * massZ (transferZ 2 ^ (n + 5))) := by ring
  rw [hderiv] at h3
  rw [h3, deriv_f2]
  simp only [psDeriv_add, psDeriv_sub, psDeriv_mul, psDeriv_ofNat, psDeriv_X_pow, zero_mul,
    zero_add]
  unfold f2
  push_cast
  ring

private lemma term1_eq :
    f1 ^ 5 * (24 * Xz ^ 3 * V 1 4) =
      840 * Xz ^ 3 - 2520 * Xz ^ 4 + 3024 * Xz ^ 5 - 1680 * Xz ^ 6 + 360 * Xz ^ 7 := by
  have h0 : f1 ^ 1 * (Xz ^ 7 * U 1) = Xz ^ 7 := by
    calc
      f1 ^ 1 * (Xz ^ 7 * U 1) = Xz ^ 7 * (f1 * U 1) := by ring
      _ = Xz ^ 7 := by rw [eq_U1, mul_one]
  have h1 := psDeriv_quot_step h0
  have h1' : f1 ^ 2 * psDeriv (Xz ^ 7 * U 1) = 7 * Xz ^ 6 - 6 * Xz ^ 7 := by
    rw [h1, deriv_f1]
    simp only [psDeriv_X_pow]
    unfold f1
    push_cast
    ring
  have h2 := psDeriv_quot_step h1'
  have h2' : f1 ^ 3 * psDeriv (psDeriv (Xz ^ 7 * U 1)) =
      42 * Xz ^ 5 - 70 * Xz ^ 6 + 30 * Xz ^ 7 := by
    rw [h2, deriv_f1]
    simp only [psDeriv_sub, psDeriv_mul, psDeriv_ofNat, psDeriv_X_pow, zero_mul, zero_add]
    unfold f1
    push_cast
    ring
  have h3 := psDeriv_quot_step h2'
  have h3' : f1 ^ 4 * psDeriv (psDeriv (psDeriv (Xz ^ 7 * U 1))) =
      210 * Xz ^ 4 - 504 * Xz ^ 5 + 420 * Xz ^ 6 - 120 * Xz ^ 7 := by
    rw [h3, deriv_f1]
    simp only [psDeriv_add, psDeriv_sub, psDeriv_mul, psDeriv_ofNat, psDeriv_X_pow, zero_mul,
      zero_add]
    unfold f1
    push_cast
    ring
  have h4 := psDeriv_quot_step h3'
  have hderiv : psDeriv (psDeriv (psDeriv (psDeriv (Xz ^ 7 * U 1)))) =
      24 * Xz ^ 3 * V 1 4 := by
    unfold U V
    rw [psDeriv_X_pow_mul 6, psDeriv_X_pow_mul 5, psDeriv_X_pow_mul 4, psDeriv_X_pow_mul 3]
    rw [show (24 : PowerSeries ℤ) * Xz ^ 3 * PowerSeries.mk (fun n => ((n + 7).choose 4 : ℤ) * massZ (transferZ 1 ^ (n + 5))) =
      Xz ^ 3 * ((24 : PowerSeries ℤ) * PowerSeries.mk (fun n => ((n + 7).choose 4 : ℤ) * massZ (transferZ 1 ^ (n + 5)))) by ring]
    congr 1
    ext n
    rw [coeff_ofNat_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hc := choose_four_Z n
    have h3s : ((n + 3 + 1 : ℕ) : ℤ) = ((n + 4 : ℕ) : ℤ) := by push_cast; ring
    have h4s : ((n + 4 + 1 : ℕ) : ℤ) = ((n + 5 : ℕ) : ℤ) := by push_cast; ring
    have h5s : ((n + 5 + 1 : ℕ) : ℤ) = ((n + 6 : ℕ) : ℤ) := by push_cast; ring
    have h6s : ((n + 6 + 1 : ℕ) : ℤ) = ((n + 7 : ℕ) : ℤ) := by push_cast; ring
    rw [h3s, h4s, h5s, h6s]
    calc
      ((n + 4 : ℕ) : ℤ) * (((n + 5 : ℕ) : ℤ) * (((n + 6 : ℕ) : ℤ) *
          (((n + 7 : ℕ) : ℤ) * massZ (transferZ 1 ^ (n + 5)))))
        = (((n + 4 : ℕ) : ℤ) * ((n + 5 : ℕ) : ℤ) * ((n + 6 : ℕ) : ℤ) * ((n + 7 : ℕ) : ℤ)) *
            massZ (transferZ 1 ^ (n + 5)) := by ring
      _ = (24 * ((n + 7).choose 4 : ℤ)) * massZ (transferZ 1 ^ (n + 5)) := by rw [← hc]
      _ = 24 * (((n + 7).choose 4 : ℤ) * massZ (transferZ 1 ^ (n + 5))) := by ring
  rw [hderiv] at h4
  rw [h4, deriv_f1]
  simp only [psDeriv_add, psDeriv_sub, psDeriv_mul, psDeriv_ofNat, psDeriv_X_pow, zero_mul,
    zero_add]
  unfold f1
  push_cast
  ring

private def Mseries : PowerSeries ℤ := PowerSeries.mk fun n => (M n 4 : ℤ)

private lemma Mseries_decomp :
    Mseries = U 5 - V 4 1 + V 3 2 - V 2 3 + V 1 4 := by
  ext n
  simp only [Mseries, U, V, map_add, map_sub, PowerSeries.coeff_mk]
  exact M_eq_massZ n

private lemma gfDen_eq : gfDen = f1 ^ 5 * f2 ^ 4 * f3 ^ 3 * f4 ^ 2 * f5 := rfl

private lemma scaled_gf_eq :
    (24 : PowerSeries ℤ) * Xz ^ 7 * gfDen * Mseries = (24 : PowerSeries ℤ) * Xz ^ 7 * gfNum := by
  rw [Mseries_decomp, gfDen_eq]
  have hlin :
      (24 : PowerSeries ℤ) * Xz ^ 7 * (f1 ^ 5 * f2 ^ 4 * f3 ^ 3 * f4 ^ 2 * f5) *
          (U 5 - V 4 1 + V 3 2 - V 2 3 + V 1 4) =
        24 * (f1 ^ 5 * f2 ^ 4 * f3 ^ 3 * f4 ^ 2) * (f5 * (Xz ^ 7 * U 5))
        - 24 * Xz * (f1 ^ 5 * f2 ^ 4 * f3 ^ 3 * f5) * (f4 ^ 2 * (Xz ^ 6 * V 4 1))
        + 12 * Xz ^ 2 * (f1 ^ 5 * f2 ^ 4 * f4 ^ 2 * f5) * (f3 ^ 3 * (2 * Xz ^ 5 * V 3 2))
        - 4 * Xz ^ 3 * (f1 ^ 5 * f3 ^ 3 * f4 ^ 2 * f5) * (f2 ^ 4 * (6 * Xz ^ 4 * V 2 3))
        + Xz ^ 4 * (f2 ^ 4 * f3 ^ 3 * f4 ^ 2 * f5) * (f1 ^ 5 * (24 * Xz ^ 3 * V 1 4)) := by
    ring
  rw [hlin, term5_eq, term4_eq, term3_eq, term2_eq, term1_eq]
  unfold f1 f2 f3 f4 f5 gfNum
  ring

private lemma gfDen_mul_Mseries : gfDen * Mseries = gfNum := by
  ext n
  have h := congrArg (PowerSeries.coeff (n + 7)) scaled_gf_eq
  rw [show (24 : PowerSeries ℤ) * Xz ^ 7 * gfDen * Mseries =
      (24 : PowerSeries ℤ) * (Xz ^ 7 * (gfDen * Mseries)) by ring,
    show (24 : PowerSeries ℤ) * Xz ^ 7 * gfNum =
      (24 : PowerSeries ℤ) * (Xz ^ 7 * gfNum) by ring] at h
  rw [coeff_ofNat_mul, coeff_ofNat_mul, coeff_X_pow_mul, coeff_X_pow_mul] at h
  simp only [show 7 ≤ n + 7 by omega, ↓reduceIte, show n + 7 - 7 = n by omega] at h
  omega

private lemma gfDen_constantCoeff : PowerSeries.constantCoeff gfDen = ((1 : ℤˣ) : ℤ) := by
  unfold gfDen
  simp [PowerSeries.constantCoeff_X]

private lemma Mseries_eq_gf : Mseries = gf := by
  unfold gf
  calc
    Mseries = 1 * Mseries := (one_mul _).symm
    _ = (PowerSeries.invOfUnit gfDen 1 * gfDen) * Mseries := by
      rw [PowerSeries.invOfUnit_mul gfDen 1 gfDen_constantCoeff]
    _ = PowerSeries.invOfUnit gfDen 1 * (gfDen * Mseries) := by rw [mul_assoc]
    _ = PowerSeries.invOfUnit gfDen 1 * gfNum := by rw [gfDen_mul_Mseries]
    _ = gfNum * PowerSeries.invOfUnit gfDen 1 := mul_comm _ _

private lemma a_eq_M (n : ℕ) : a n = (M n 4 : ℤ) := by
  unfold a
  rw [← Mseries_eq_gf]
  simp [Mseries]

end

end OMA.P_oeis_a205494_c3.GeneratingFunction

namespace OMA.P_oeis_a205494_c3.SpectralRadius

open OMA.S_oeis_a205494_c3 OMA.P_oeis_a205494_c3
open Matrix Finset
open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section

private abbrev MatC := Matrix (Fin 5) (Fin 5) ℂ

private def P_C : MatC := projection.map Complex.ofRealHom
private def R_C : MatC := restMat.map Complex.ofRealHom

private lemma A11_4_eq : A11_4 = (transfer 5).map Complex.ofRealHom := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A11_4, transfer]

private lemma mat_map_mul (A B : Matrix (Fin 5) (Fin 5) ℝ) :
    (A * B).map Complex.ofRealHom = A.map Complex.ofRealHom * B.map Complex.ofRealHom := by
  ext i j
  simp [Matrix.mul_apply]

private lemma P_C_mul_A : P_C * A11_4 = (growth : ℂ) • P_C := by
  rw [P_C, A11_4_eq, ← mat_map_mul, P_mul_M]
  ext i j
  simp

private lemma A_decomp : A11_4 = (growth : ℂ) • (P_C + R_C) := by
  have hg : growth ≠ 0 := by linarith [growth_gt]
  have hreal : transfer 5 = growth • (projection + restMat) := by
    rw [restMat, add_sub_cancel, smul_smul, mul_inv_cancel₀ hg, one_smul]
  rw [A11_4_eq, hreal]
  ext i j
  simp [P_C, R_C]
  ring

private lemma growth_mem_spectrum : (growth : ℂ) ∈ spectrum ℂ A11_4 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hu
  rcases hu with ⟨u, hu⟩
  let v : Fin 5 → ℂ := fun i => (growthVector i : ℂ)
  have hAv : A11_4 *ᵥ v = (growth : ℂ) • v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, A11_4_eq, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, v]
    have h := transfer_growthVector i
    have h' := congrArg (fun x : ℝ => (x : ℂ)) h
    simpa [Complex.ofReal_sum, Complex.ofReal_mul] using h'
  have hzero : ((growth : ℂ) • (1 : MatC) - A11_4) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv, sub_self]
  have hv0 : v = 0 := by
    calc
      v = (1 : MatC) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((u⁻¹ : MatCˣ) * u : MatC) *ᵥ v := by simp
      _ = (u⁻¹ : MatCˣ) *ᵥ ((u : MatC) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = (u⁻¹ : MatCˣ) *ᵥ 0 := by rw [hu, hzero]
      _ = 0 := Matrix.mulVec_zero _
  have h0 : growthVector 0 = 0 := by
    have := congrFun hv0 0
    simpa [v] using this
  linarith [growthVector_pos 0]

private lemma norm_le_growth_of_mem_spectrum {μ : ℂ} (hμ : μ ∈ spectrum ℂ A11_4) :
    ‖μ‖ ≤ growth := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  have hdet : (μ • (1 : MatC) - A11_4).det = 0 := by
    by_contra hne
    exact hμ (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hne))
  obtain ⟨v, hv, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := μ • (1 : MatC) - A11_4)).mpr hdet
  have hAv : A11_4 *ᵥ v = μ • v := by
    have : μ • v - A11_4 *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hMv
    exact (sub_eq_zero.mp this).symm
  by_cases hPv : P_C *ᵥ v = 0
  · have hRv : (growth : ℂ) • (R_C *ᵥ v) = μ • v := by
      calc
        (growth : ℂ) • (R_C *ᵥ v) = (growth : ℂ) • (P_C *ᵥ v + R_C *ᵥ v) := by rw [hPv, zero_add]
        _ = ((growth : ℂ) • (P_C + R_C)) *ᵥ v := by rw [Matrix.smul_mulVec, Matrix.add_mulVec]
        _ = A11_4 *ᵥ v := by rw [← A_decomp]
        _ = μ • v := hAv
    let S : ℝ := ∑ j : Fin 5, ‖v j‖ ^ 2
    have hSpos : 0 < S := by
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 5, v j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv (funext hall)
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩
    have hgrowth_pos : 0 < growth := by linarith [growth_gt]
    have hlhs : growth ^ 2 * ∑ i : Fin 5, ‖(R_C *ᵥ v) i‖ ^ 2 = ‖μ‖ ^ 2 * S := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := congrFun hRv i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      have hni := congrArg (fun z : ℂ => ‖z‖ ^ 2) hi
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgrowth_pos,
        mul_pow] at hni
      exact hni
    have hrhs : ∑ i : Fin 5, ‖(R_C *ᵥ v) i‖ ^ 2 ≤ ‖restMat‖ ^ 2 * S := by
      rw [frob_sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have htri : ‖(R_C *ᵥ v) i‖ ≤ ∑ j : Fin 5, |restMat i j| * ‖v j‖ := by
        simp only [Matrix.mulVec, dotProduct, R_C, Matrix.map_apply, Complex.ofRealHom_eq_coe]
        calc
          ‖∑ j : Fin 5, (restMat i j : ℂ) * v j‖
            ≤ ∑ j : Fin 5, ‖(restMat i j : ℂ) * v j‖ := norm_sum_le _ _
          _ = ∑ j : Fin 5, |restMat i j| * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Complex.norm_real, Real.norm_eq_abs]
      have hsq : ‖(R_C *ᵥ v) i‖ ^ 2 ≤ (∑ j : Fin 5, |restMat i j| * ‖v j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 5))
        (fun j => |restMat i j|) (fun j => ‖v j‖)
      have habs : (∑ j : Fin 5, |restMat i j| ^ 2) = ∑ j : Fin 5, restMat i j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => sq_abs _
      rw [habs] at hcs
      exact hsq.trans hcs
    have hmul : ‖μ‖ ^ 2 * S ≤ growth ^ 2 * (‖restMat‖ ^ 2 * S) := by
      rw [← hlhs]
      exact mul_le_mul_of_nonneg_left hrhs (sq_nonneg _)
    have hnorm2 : ‖restMat‖ ^ 2 < 1 := by
      nlinarith [rest_norm, norm_nonneg restMat]
    have hmu2 : ‖μ‖ ^ 2 ≤ growth ^ 2 := by
      nlinarith [mul_pos (sq_pos_of_pos hgrowth_pos) hSpos]
    nlinarith [norm_nonneg μ]
  · have hEq : μ • (P_C *ᵥ v) = (growth : ℂ) • (P_C *ᵥ v) := by
      calc
        μ • (P_C *ᵥ v) = P_C *ᵥ (μ • v) := (Matrix.mulVec_smul P_C μ v).symm
        _ = P_C *ᵥ (A11_4 *ᵥ v) := by rw [← hAv]
        _ = (P_C * A11_4) *ᵥ v := Matrix.mulVec_mulVec v P_C A11_4
        _ = ((growth : ℂ) • P_C) *ᵥ v := by rw [P_C_mul_A]
        _ = (growth : ℂ) • (P_C *ᵥ v) := Matrix.smul_mulVec _ _ _
    obtain ⟨i, hi⟩ : ∃ i : Fin 5, (P_C *ᵥ v) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hPv (funext hall)
    have hμeq : μ = (growth : ℂ) := by
      have hi' := congrFun hEq i
      simp only [Pi.smul_apply, smul_eq_mul] at hi'
      exact mul_right_cancel₀ hi hi'
    rw [hμeq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [growth_gt])]

private lemma spectralRadius_A11_4 :
    spectralRadius ℂ A11_4 = ENNReal.ofReal growth := by
  have hgrowth_nonneg : 0 ≤ growth := by linarith [growth_gt]
  apply le_antisymm
  · unfold spectralRadius
    refine iSup₂_le fun μ hμ => ?_
    have hle := norm_le_growth_of_mem_spectrum hμ
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hle
  · unfold spectralRadius
    refine le_iSup₂_of_le (growth : ℂ) growth_mem_spectrum ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    simp [Real.norm_eq_abs, abs_of_nonneg hgrowth_nonneg]

end

end OMA.P_oeis_a205494_c3.SpectralRadius

theorem OMA.solution : type_of% @OMA.S_oeis_a205494_c3.main := by
  refine ⟨fun n => ⟨OMA.P_oeis_a205494_c3.GeneratingFunction.a_eq_M n,
    OMA.P_oeis_a205494_c3.ZigzagCoefficient.row_col n⟩, ?_, ?_⟩
  · have hlim := OMA.P_oeis_a205494_c3.limit_of_identity
      OMA.P_oeis_a205494_c3.GeneratingFunction.M_count_identity
    refine hlim.congr fun n => ?_
    simp [OMA.P_oeis_a205494_c3.GeneratingFunction.a_eq_M]
  · exact OMA.P_oeis_a205494_c3.SpectralRadius.spectralRadius_A11_4
