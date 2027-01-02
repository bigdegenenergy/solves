import OMAStatements.S_mo_404475_c3

/-!
Proof of `OMA.S_mo_404475_c3.main`:
1. Exact quadratic Gauss sum `S 0 M = exp (π * I / 4) * √M` for every even `M > 0`,
   via Jacobi's theta transformation (`Complex.tsum_exp_neg_quadratic`).
2. Leading-order asymptotics `S d (2 * k) / (2 * k) ^ (d + 1 / 2) → (1 / 2) * exp (π * I / 4)`
   for every `d ≥ 1`, combining the reflection symmetry from `mo-404475-c2` with an elementary
   Kusmin-Landau tail bound and summation by parts.
-/

namespace OMA.P_mo_404475_c3

open Complex Filter
open scoped Topology
open OMA.S_mo_404475_c3

/-- The quadratic exponential term `e(k^2 / (2M)) = exp(2πi k^2 / (2M))`. -/
noncomputable def g (M : ℕ) (k : ℤ) : ℂ :=
  exp (2 * Real.pi * I * ((k : ℂ) ^ 2 / (2 * (M : ℂ))))

lemma g_eq_exp_pi (M : ℕ) (k : ℤ) :
    g M k = exp (I * Real.pi * ((k : ℂ) ^ 2 / (M : ℂ))) := by
  unfold g
  congr 1
  by_cases hM : (M : ℂ) = 0
  · simp [hM]
  · field_simp [hM]

lemma g_nat (M k : ℕ) :
    g M (k : ℤ) = exp (2 * Real.pi * I * ((k : ℂ) ^ 2 / (2 * (M : ℂ)))) := by
  simp [g]

lemma norm_g (M : ℕ) (k : ℤ) : ‖g M k‖ = 1 := by
  rw [g_eq_exp_pi]
  have h : I * Real.pi * ((k : ℂ) ^ 2 / (M : ℂ)) =
      ((Real.pi * ((k : ℝ) ^ 2 / (M : ℝ)) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma g_zero (M : ℕ) : g M 0 = 1 := by
  simp [g]

lemma g_add_mul (M : ℕ) (hM0 : 0 < M) (hMeven : Even M) (q r : ℤ) :
    g M (M * q + r) = g M r := by
  rcases hMeven with ⟨K, rfl⟩
  have hKne : (K : ℂ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  rw [g_eq_exp_pi, g_eq_exp_pi]
  have hexp :
      I * Real.pi * (((((K + K : ℕ) : ℤ) * q + r : ℤ) : ℂ) ^ 2 / ((K + K : ℕ) : ℂ)) =
      I * Real.pi * ((r : ℂ) ^ 2 / ((K + K : ℕ) : ℂ)) +
        (((K : ℤ) * q ^ 2 + q * r : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast
    field_simp [hKne]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma g_reflect (M : ℕ) (hM0 : 0 < M) (hMeven : Even M) (k : ℤ) :
    g M (M - k) = g M k := by
  have h1 : (M : ℤ) - k = (M : ℤ) * 1 + (-k) := by ring
  rw [h1, g_add_mul M hM0 hMeven 1 (-k)]
  simp [g]

lemma g_step (M : ℕ) (hM0 : 0 < M) (k : ℤ) :
    g M (k + 1) = g M k * exp (2 * Real.pi * I * ((2 * (k : ℂ) + 1) / (2 * (M : ℂ)))) := by
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM0)
  rw [g, g, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hMne]
  ring

/-! Part A: Exact evaluation of the quadratic Gauss sum `S 0 M` -/

lemma summable_exp_neg_pi_mul_sq_nat {u : ℝ} (hu : 0 < u) :
    Summable (fun k : ℕ => Real.exp (-Real.pi * u * ((k : ℝ) ^ 2))) := by
  have hr_nonneg : 0 ≤ Real.exp (-Real.pi * u) := le_of_lt (Real.exp_pos _)
  have hr_lt : Real.exp (-Real.pi * u) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  refine Summable.of_nonneg_of_le (fun k => le_of_lt (Real.exp_pos _)) (fun k => ?_)
    (summable_geometric_of_lt_one hr_nonneg hr_lt)
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    rcases k with _ | k
    · norm_num
    · have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
  nlinarith [mul_pos Real.pi_pos hu]

lemma summable_exp_neg_pi_mul_sq_int {u : ℝ} (hu : 0 < u) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * u * ((n : ℝ) ^ 2))) := by
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · simpa using summable_exp_neg_pi_mul_sq_nat hu
  · simpa using summable_exp_neg_pi_mul_sq_nat hu

lemma summable_cexp_neg_pi_sq {u : ℝ} (hu : 0 < u) (θ : ℤ → ℝ) :
    Summable (fun n : ℤ => exp (-Real.pi * (u : ℂ) * (n : ℂ) ^ 2 + I * (θ n : ℂ))) := by
  refine Summable.of_norm_bounded (summable_exp_neg_pi_mul_sq_int hu) (fun n => ?_)
  rw [Complex.norm_exp]
  have hre : (-Real.pi * (u : ℂ) * (n : ℂ) ^ 2 + I * (θ n : ℂ)).re =
      -Real.pi * u * (n : ℝ) ^ 2 := by
    simp [Complex.add_re, Complex.mul_re, sq]
  rw [hre]

lemma norm_tsum_cexp_sub_one_le {u : ℝ} (hu : 0 < u) (θ : ℤ → ℝ) (hθ0 : θ 0 = 0) :
    ‖(∑' n : ℤ, exp (-Real.pi * (u : ℂ) * (n : ℂ) ^ 2 + I * (θ n : ℂ))) - 1‖ ≤
      2 * Real.exp (-Real.pi * u) / (1 - Real.exp (-Real.pi * u)) := by
  set f : ℤ → ℂ := fun n => exp (-Real.pi * (u : ℂ) * (n : ℂ) ^ 2 + I * (θ n : ℂ))
  have hf : Summable f := summable_cexp_neg_pi_sq hu θ
  have hf0 : f 0 = 1 := by simp [f, hθ0]
  rw [hf.tsum_eq_add_tsum_ite (0 : ℤ), hf0, add_sub_cancel_left]
  set gR : ℤ → ℝ := fun n => if n = 0 then 0 else Real.exp (-Real.pi * u * (n : ℝ) ^ 2)
  have hgR : Summable gR := by
    refine Summable.of_nonneg_of_le (fun n => by dsimp only [gR]; split_ifs <;> positivity)
      (fun n => ?_) (summable_exp_neg_pi_mul_sq_int hu)
    dsimp only [gR]
    split_ifs
    · exact le_of_lt (Real.exp_pos _)
    · exact le_rfl
  have hnorm_le : ∀ n : ℤ, ‖if n = 0 then (0 : ℂ) else f n‖ ≤ gR n := by
    intro n
    dsimp only [gR]
    split_ifs with hn
    · simp
    · simp only [f, Complex.norm_exp]
      have hre : (-Real.pi * (u : ℂ) * (n : ℂ) ^ 2 + I * (θ n : ℂ)).re =
          -Real.pi * u * (n : ℝ) ^ 2 := by
        simp [Complex.add_re, Complex.mul_re, sq]
      rw [hre]
  have h1 : ‖∑' n : ℤ, if n = 0 then (0 : ℂ) else f n‖ ≤ ∑' n : ℤ, gR n :=
    norm_tsum_le_tsum_norm (hgR.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le) |>.trans
      (Summable.tsum_le_tsum hnorm_le
        (hgR.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le) hgR)
  refine h1.trans ?_
  have hr_pos : 0 < Real.exp (-Real.pi * u) := Real.exp_pos _
  have hr_lt : Real.exp (-Real.pi * u) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hgeom : Summable (fun k : ℕ => Real.exp (-Real.pi * u) ^ (k + 1)) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one (le_of_lt hr_pos) hr_lt).mul_right
      (Real.exp (-Real.pi * u))
  have hgeom_val : (∑' k : ℕ, Real.exp (-Real.pi * u) ^ (k + 1)) =
      Real.exp (-Real.pi * u) / (1 - Real.exp (-Real.pi * u)) := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (le_of_lt hr_pos) hr_lt, div_eq_inv_mul, mul_comm]
  have hpos_le : ∀ k : ℕ,
      Real.exp (-Real.pi * u * (((k : ℝ) + 1) ^ 2)) ≤ Real.exp (-Real.pi * u) ^ (k + 1) := by
    intro k
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    push_cast
    nlinarith [mul_pos Real.pi_pos hu]
  have hsum_pos : Summable (fun k : ℕ => Real.exp (-Real.pi * u * (((k : ℝ) + 1) ^ 2))) :=
    Summable.of_nonneg_of_le (fun _ => le_of_lt (Real.exp_pos _)) hpos_le hgeom
  have hpos_eq : (fun k : ℕ => gR ((k : ℤ) + 1)) =
      fun k : ℕ => Real.exp (-Real.pi * u * (((k : ℝ) + 1) ^ 2)) := by
    ext k
    have hne : ((k : ℤ) + 1) ≠ 0 := by omega
    simp [gR, hne]
  have hneg_eq : (fun k : ℕ => gR (-((k : ℤ) + 1))) =
      fun k : ℕ => Real.exp (-Real.pi * u * (((k : ℝ) + 1) ^ 2)) := by
    ext k
    have hne : -((k : ℤ) + 1) ≠ 0 := by omega
    dsimp only [gR]
    rw [if_neg hne]
    congr 1
    push_cast
    ring
  have hsplit := tsum_of_add_one_of_neg_add_one (f := gR)
    (by rw [hpos_eq]; exact hsum_pos) (by rw [hneg_eq]; exact hsum_pos)
  have hgR0 : gR 0 = 0 := by simp [gR]
  rw [hsplit, hgR0, add_zero, hpos_eq, hneg_eq, ← two_mul]
  have hle := Summable.tsum_le_tsum hpos_le hsum_pos hgeom
  rw [hgeom_val] at hle
  rw [mul_div_assoc]
  linarith

lemma tendsto_tsum_cexp_one (θ : ℤ → ℝ) (hθ0 : θ 0 = 0) :
    Tendsto
      (fun m : ℕ => ∑' n : ℤ, exp (-Real.pi * (((m : ℝ) + 1 : ℝ) : ℂ) * (n : ℂ) ^ 2 + I * (θ n : ℂ)))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun m : ℕ =>
      2 * Real.exp (-Real.pi * ((m : ℝ) + 1)) / (1 - Real.exp (-Real.pi * ((m : ℝ) + 1))))
      atTop (𝓝 0) := by
    have h_exp : Tendsto (fun m : ℕ => Real.exp (-Real.pi * ((m : ℝ) + 1))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) h1
    have hnum : Tendsto (fun m : ℕ => 2 * Real.exp (-Real.pi * ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using h_exp.const_mul 2
    have hden : Tendsto (fun m : ℕ => 1 - Real.exp (-Real.pi * ((m : ℝ) + 1))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h_exp
    have hdiv := hnum.div hden one_ne_zero
    simp only [zero_div] at hdiv
    exact hdiv
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, fun m hm => ?_⟩
  rw [Complex.dist_eq]
  have hu : 0 < (m : ℝ) + 1 := by positivity
  have h1 := norm_tsum_cexp_sub_one_le hu θ hθ0
  have h2 := hN m hm
  rw [Real.dist_eq, sub_zero] at h2
  have hnonneg : 0 ≤ 2 * Real.exp (-Real.pi * ((m : ℝ) + 1)) /
      (1 - Real.exp (-Real.pi * ((m : ℝ) + 1))) := by
    have hexp_lt : Real.exp (-Real.pi * ((m : ℝ) + 1)) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    have hexp_pos : 0 < Real.exp (-Real.pi * ((m : ℝ) + 1)) := Real.exp_pos _
    positivity
  rw [abs_of_nonneg hnonneg] at h2
  exact lt_of_le_of_lt h1 h2

lemma cpow_half_re_pos_im_neg {z : ℂ} (hre : 0 < z.re) (him : z.im < 0) :
    0 < (z ^ (1 / 2 : ℂ)).re ∧ (z ^ (1 / 2 : ℂ)).im < 0 := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hre
    simp at hre
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have harg_abs : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have harg_neg : z.arg < 0 := Complex.arg_neg_iff.mpr him
  have harg_gt : -(Real.pi / 2) < z.arg := (abs_lt.mp harg_abs).1
  have hhalf_gt : -(Real.pi / 2) < z.arg * (1 / 2) := by linarith [Real.pi_pos]
  have hhalf_lt : z.arg * (1 / 2) < 0 := by linarith
  have hcos : 0 < Real.cos (z.arg * (1 / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨hhalf_gt, by linarith [Real.pi_pos]⟩
  have hsin : Real.sin (z.arg * (1 / 2)) < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < -(z.arg * (1 / 2)) by linarith)
      (by linarith [Real.pi_pos])
    rw [Real.sin_neg] at h
    linarith
  have hcpow : z ^ ((1 / 2 : ℝ) : ℂ) =
      ((‖z‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (Real.cos (z.arg * (1 / 2)) + Real.sin (z.arg * (1 / 2)) * I) :=
    Complex.cpow_ofReal z (1 / 2 : ℝ)
  have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hcast] at hcpow
  have hrpow_pos : 0 < ‖z‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hnorm _
  constructor
  · rw [hcpow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
    exact mul_pos hrpow_pos hcos
  · rw [hcpow]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, zero_add, add_zero]
    exact mul_neg_of_pos_of_neg hrpow_pos hsin

lemma cpow_half_mul_eq {a c : ℂ} {r : ℝ} (hr : 0 < r)
    (hare : 0 < a.re) (haim : a.im < 0) (hcre : 0 < c.re) (hcim : c.im < 0)
    (hmac : a * c = -I * (r : ℂ)) :
    a ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ) = exp (-(Real.pi : ℂ) * I / 4) * (Real.sqrt r : ℂ) := by
  have ha0 : a ≠ 0 := by intro h; rw [h] at hare; simp at hare
  have hc0 : c ≠ 0 := by intro h; rw [h] at hcre; simp at hcre
  have hasq : (a ^ (1 / 2 : ℂ)) ^ 2 = a := by
    rw [sq, ← Complex.cpow_add _ _ ha0]
    norm_num
  have hcsq : (c ^ (1 / 2 : ℂ)) ^ 2 = c := by
    rw [sq, ← Complex.cpow_add _ _ hc0]
    norm_num
  set w : ℂ := exp (-(Real.pi : ℂ) * I / 4) * (Real.sqrt r : ℂ)
  have hwsq : w ^ 2 = -I * (r : ℂ) := by
    dsimp only [w]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hexp : (2 : ℕ) * (-(Real.pi : ℂ) * I / 4) = (-(Real.pi / 2) : ℝ) * I := by
      push_cast; ring
    rw [hexp, Complex.exp_mul_I]
    have hcos : Real.cos (-(Real.pi / 2)) = 0 := by rw [Real.cos_neg, Real.cos_pi_div_two]
    have hsin : Real.sin (-(Real.pi / 2)) = -1 := by rw [Real.sin_neg, Real.sin_pi_div_two]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    have hsq : ((Real.sqrt r : ℂ) ^ 2) = (r : ℂ) := by
      exact_mod_cast Real.sq_sqrt (le_of_lt hr)
    rw [hsq]
    push_cast
    ring
  have hsq_eq : (a ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ)) ^ 2 = w ^ 2 := by
    rw [mul_pow, hasq, hcsq, hmac, hwsq]
  have hpm : a ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ) = w ∨ a ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ) = -w :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
  rcases hpm with h | h
  · exact h
  · exfalso
    obtain ⟨ha1, ha2⟩ := cpow_half_re_pos_im_neg hare haim
    obtain ⟨hc1, hc2⟩ := cpow_half_re_pos_im_neg hcre hcim
    have hlhs_im : (a ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ)).im < 0 := by
      rw [Complex.mul_im]
      nlinarith
    have hw_im : w.im < 0 := by
      dsimp only [w]
      have harg : -(Real.pi : ℂ) * I / 4 = (-(Real.pi / 4) : ℝ) * I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
      rw [Real.sin_neg, Real.sin_pi_div_four]
      have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    rw [h, Complex.neg_im] at hlhs_im
    linarith

lemma tsum_int_split_mod (M : ℕ) (hM0 : 0 < M) (F : ℤ → ℂ) (hF : Summable F) :
    (∑' n : ℤ, F n) = ∑ r : Fin M, ∑' q : ℤ, F ((M : ℤ) * q + (r.val : ℤ)) := by
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM0
  let e : Fin M × ℤ ≃ ℤ :=
    { toFun := fun p => (M : ℤ) * p.2 + (p.1.val : ℤ)
      invFun := fun n => (⟨(n % (M : ℤ)).toNat, by
        have h1 : 0 ≤ n % (M : ℤ) := Int.emod_nonneg n (ne_of_gt hMpos)
        have h2 : n % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos n hMpos
        omega⟩, n / (M : ℤ))
      left_inv := fun ⟨r, q⟩ => by
        ext
        · dsimp
          have hr1 : (0 : ℤ) ≤ (r.val : ℤ) := Int.natCast_nonneg _
          have hr2 : (r.val : ℤ) < (M : ℤ) := by exact_mod_cast r.isLt
          rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr1 hr2]
          exact Int.toNat_natCast r.val
        · dsimp
          have hr1 : (0 : ℤ) ≤ (r.val : ℤ) := Int.natCast_nonneg _
          have hr2 : (r.val : ℤ) < (M : ℤ) := by exact_mod_cast r.isLt
          rw [add_comm, Int.add_mul_ediv_left _ _ (ne_of_gt hMpos), Int.ediv_eq_zero_of_lt hr1 hr2,
            zero_add]
      right_inv := fun n => by
        dsimp
        have h1 : 0 ≤ n % (M : ℤ) := Int.emod_nonneg n (ne_of_gt hMpos)
        rw [Int.toNat_of_nonneg h1]
        have h2 := ((Int.ediv_emod_unique'' (a := n) (b := (M : ℤ))
          (r := n % (M : ℤ)) (q := n / (M : ℤ)) (ne_of_gt hMpos)).mp ⟨rfl, rfl⟩).1
        linarith }
  have hFe : Summable (fun p : Fin M × ℤ => F (e p)) := (e.summable_iff).mpr hF
  have hprod : (∑' p : Fin M × ℤ, F (e p)) = ∑' r : Fin M, ∑' q : ℤ, F (e (r, q)) :=
    hFe.tsum_prod' (fun r => hFe.comp_injective (fun q₁ q₂ h => by simpa using h))
  rw [← e.tsum_eq F, hprod, tsum_fintype]
  rfl

lemma theta_double_transform (M : ℕ) (hM0 : 0 < M) (hMeven : Even M) {u : ℝ} (hu : 0 < u) :
    ((M : ℝ) * Real.sqrt (1 / ((M : ℝ) ^ 2 * u)) : ℂ) *
      (∑' n : ℤ, exp (-(Real.pi : ℂ) * (((1 / ((M : ℝ) ^ 2 * u) : ℝ) : ℂ) - I / (M : ℂ)) * (n : ℂ) ^ 2)) =
    exp (Real.pi * I / 4) * (Real.sqrt M : ℂ) *
      ∑' n : ℤ, exp (-Real.pi * (u : ℂ) * (n : ℂ) ^ 2 +
        I * ((-Real.pi * ((n : ℝ) ^ 2 / (M : ℝ)) : ℝ) : ℂ)) := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM0
  have hMC_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM0)
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hu)
  set ε : ℝ := 1 / ((M : ℝ) ^ 2 * u)
  have hε : 0 < ε := by positivity
  set a : ℂ := (ε : ℂ) - I / (M : ℂ)
  have hIM : I / (M : ℂ) = ((1 / (M : ℝ) : ℝ) : ℂ) * I := by push_cast; ring
  have hIM_re : (I / (M : ℂ)).re = 0 := by rw [hIM]; simp
  have hIM_im : (I / (M : ℂ)).im = 1 / (M : ℝ) := by rw [hIM]; simp
  have hare : 0 < a.re := by
    simp [a, Complex.sub_re, hIM_re, hε]
  have haim : a.im < 0 := by
    simp only [a, Complex.sub_im, Complex.ofReal_im, hIM_im, zero_sub]
    linarith [one_div_pos.mpr hMR_pos]
  have ha0 : a ≠ 0 := by intro h; rw [h] at hare; simp at hare
  have h1 := Complex.tsum_exp_neg_quadratic hare 0
  simp only [mul_zero, add_zero, zero_mul] at h1
  set c : ℂ := 1 / a - I * (M : ℂ)
  have hac : a * c = -I * ((M : ℝ) * ε : ℝ) := by
    calc a * c = a * (1 / a) - a * (I * (M : ℂ)) := by dsimp only [c]; ring
      _ = 1 - ((ε : ℂ) - I / (M : ℂ)) * (I * (M : ℂ)) := by rw [mul_one_div_cancel ha0]
      _ = 1 - I * (M : ℂ) * (ε : ℂ) + I ^ 2 * ((M : ℂ) / (M : ℂ)) := by ring
      _ = -I * ((M : ℝ) * ε : ℝ) := by rw [div_self hMC_ne, Complex.I_sq]; push_cast; ring
  have hcre : 0 < c.re := by
    have h1a_re : (1 / a).re = a.re / Complex.normSq a := by
      rw [one_div, Complex.inv_re]
    have hnsq : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha0
    simp only [c, Complex.sub_re, h1a_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, sub_zero]
    exact div_pos hare hnsq
  have hcim : c.im < 0 := by
    have hnsq_eq : Complex.normSq a = ε ^ 2 + (1 / (M : ℝ)) ^ 2 := by
      simp only [a, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, hIM_re, hIM_im, zero_sub]
      ring
    have h1a_im : (1 / a).im = (1 / (M : ℝ)) / (ε ^ 2 + (1 / (M : ℝ)) ^ 2) := by
      rw [one_div, Complex.inv_im, hnsq_eq]
      have him0 : a.im = -(1 / (M : ℝ)) := by
        simp only [a, Complex.sub_im, Complex.ofReal_im, hIM_im, zero_sub]
      rw [him0, neg_neg]
    have hc_im_eq : c.im = (1 / (M : ℝ)) / (ε ^ 2 + (1 / (M : ℝ)) ^ 2) - (M : ℝ) := by
      simp only [c, Complex.sub_im, h1a_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.natCast_re, Complex.natCast_im, zero_mul, one_mul, zero_add]
    rw [hc_im_eq]
    have hden_pos : 0 < ε ^ 2 + (1 / (M : ℝ)) ^ 2 := by positivity
    rw [sub_lt_zero, div_lt_iff₀ hden_pos]
    have hM_mul : (M : ℝ) * (1 / (M : ℝ)) ^ 2 = 1 / (M : ℝ) := by
      field_simp [ne_of_gt hMR_pos]
    nlinarith [sq_pos_of_pos hε]
  have hc0 : c ≠ 0 := by intro h; rw [h] at hcre; simp at hcre
  have hdrop : (∑' n : ℤ, exp (-(Real.pi : ℂ) / a * (n : ℂ) ^ 2)) =
      ∑' n : ℤ, exp (-(Real.pi : ℂ) * c * (n : ℂ) ^ 2) := by
    rcases hMeven with ⟨K, rfl⟩
    congr 1
    ext n
    have hexp : -(Real.pi : ℂ) / a * (n : ℂ) ^ 2 =
        -(Real.pi : ℂ) * c * (n : ℂ) ^ 2 + (((-(K : ℤ) * n ^ 2) : ℤ) : ℂ) * (2 * Real.pi * I) := by
      dsimp only [c]
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h2 := Complex.tsum_exp_neg_quadratic hcre 0
  simp only [mul_zero, add_zero, zero_mul] at h2
  have hinv_c : 1 / c = (u : ℂ) + I / (M : ℂ) := by
    have hMε_ne : ((M : ℝ) * ε : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (mul_pos hMR_pos hε))
    have h1c : 1 / c = a / (-I * ((M : ℝ) * ε : ℂ)) := by
      rw [div_eq_div_iff hc0 (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hMε_ne)]
      rw [one_mul, mul_comm, hac]
      push_cast
      ring
    rw [h1c]
    dsimp only [a, ε]
    push_cast
    field_simp [hMC_ne, huC, Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hcomb : (∑' n : ℤ, exp (-(Real.pi : ℂ) * a * (n : ℂ) ^ 2)) =
      (1 / (a ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ))) *
        ∑' n : ℤ, exp (-Real.pi * (u : ℂ) * (n : ℂ) ^ 2 +
          I * ((-Real.pi * ((n : ℝ) ^ 2 / (M : ℝ)) : ℝ) : ℂ)) := by
    rw [h1, hdrop, h2, ← mul_assoc]
    congr 1
    · ring
    · congr 1
      ext n
      congr 1
      rw [show -(Real.pi : ℂ) / c * (n : ℂ) ^ 2 = -(Real.pi : ℂ) * (1 / c) * (n : ℂ) ^ 2 by ring]
      rw [hinv_c]
      push_cast
      ring
  have hprod := cpow_half_mul_eq (mul_pos hMR_pos hε) hare haim hcre hcim hac
  rw [hprod] at hcomb
  have hcoeff : ((M : ℝ) * Real.sqrt ε : ℂ) *
      (1 / (exp (-(Real.pi : ℂ) * I / 4) * (Real.sqrt ((M : ℝ) * ε) : ℂ))) =
      exp (Real.pi * I / 4) * (Real.sqrt M : ℂ) := by
    have hexp_inv : (exp (-(Real.pi : ℂ) * I / 4))⁻¹ = exp (Real.pi * I / 4) := by
      rw [← Complex.exp_neg]
      congr 1
      ring
    rw [Real.sqrt_mul (le_of_lt hMR_pos)]
    push_cast
    have hsqM : (Real.sqrt (M : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr hMR_pos))
    have hsqε : (Real.sqrt ε : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr hε))
    have hMsq : (M : ℂ) = (Real.sqrt (M : ℝ) : ℂ) * (Real.sqrt (M : ℝ) : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt (le_of_lt hMR_pos)).symm
    calc ((M : ℂ) * (Real.sqrt ε : ℂ)) *
          (1 / (exp (-(Real.pi : ℂ) * I / 4) * ((Real.sqrt (M : ℝ) : ℂ) * (Real.sqrt ε : ℂ))))
        = (exp (-(Real.pi : ℂ) * I / 4))⁻¹ *
            ((M : ℂ) * (Real.sqrt ε : ℂ) / ((Real.sqrt (M : ℝ) : ℂ) * (Real.sqrt ε : ℂ))) := by
          ring
      _ = exp (Real.pi * I / 4) * (Real.sqrt (M : ℝ) : ℂ) := by
          rw [hexp_inv, hMsq]
          field_simp [hsqM, hsqε]
  rw [hcomb, ← mul_assoc, hcoeff]

lemma theta_gauss_identity (M : ℕ) (hM0 : 0 < M) (hMeven : Even M) {u : ℝ} (hu : 0 < u) :
    (∑ r : Fin M,
      g M (r.val : ℤ) *
        ∑' q : ℤ, exp (-Real.pi * (u : ℂ) * (q : ℂ) ^ 2 +
          I * ((-2 * Real.pi * ((r.val : ℝ) / (M : ℝ)) * (q : ℝ) : ℝ) : ℂ))) =
    exp (Real.pi * I / 4) * (Real.sqrt M : ℂ) *
      ∑' n : ℤ, exp (-Real.pi * (u : ℂ) * (n : ℂ) ^ 2 +
        I * ((-Real.pi * ((n : ℝ) ^ 2 / (M : ℝ)) : ℝ) : ℂ)) := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM0
  have hMC_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM0)
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hu)
  set ε : ℝ := 1 / ((M : ℝ) ^ 2 * u)
  have hε : 0 < ε := by positivity
  set a : ℂ := (ε : ℂ) - I / (M : ℂ)
  rw [← theta_double_transform M hM0 hMeven hu]
  set F : ℤ → ℂ := fun n => exp (-(Real.pi : ℂ) * a * (n : ℂ) ^ 2)
  have hF_summable : Summable F := by
    have hEq : F = fun n : ℤ => exp (-Real.pi * (ε : ℂ) * (n : ℂ) ^ 2 +
        I * ((Real.pi * ((n : ℝ) ^ 2 / (M : ℝ)) : ℝ) : ℂ)) := by
      ext n
      dsimp only [F, a]
      congr 1
      push_cast
      ring
    rw [hEq]
    exact summable_cexp_neg_pi_sq hε _
  rw [tsum_int_split_mod M hM0 F hF_summable, Finset.mul_sum]
  have hMsqrtε_eq : (M : ℝ) * Real.sqrt ε = 1 / Real.sqrt u := by
    have hε_eq : ε = 1 / ((M : ℝ) ^ 2 * u) := rfl
    rw [hε_eq, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (le_of_lt hMR_pos)]
    field_simp [ne_of_gt hMR_pos, ne_of_gt (Real.sqrt_pos.mpr hu)]
  congr 1
  ext r
  have hF_factor : ∀ q : ℤ,
      F ((M : ℤ) * q + (r.val : ℤ)) =
      g M (r.val : ℤ) * exp (-Real.pi * (ε : ℂ) * (((M : ℤ) * q + (r.val : ℤ) : ℤ) : ℂ) ^ 2) := by
    intro q
    have harg : -(Real.pi : ℂ) * a * (((M : ℤ) * q + (r.val : ℤ) : ℤ) : ℂ) ^ 2 =
        I * Real.pi * ((((M : ℤ) * q + (r.val : ℤ) : ℤ) : ℂ) ^ 2 / (M : ℂ)) +
        -Real.pi * (ε : ℂ) * (((M : ℤ) * q + (r.val : ℤ) : ℤ) : ℂ) ^ 2 := by
      dsimp only [a]
      ring
    dsimp only [F]
    rw [harg, Complex.exp_add, ← g_eq_exp_pi, g_add_mul M hM0 hMeven q (r.val : ℤ)]
  simp_rw [hF_factor, tsum_mul_left]
  have hu_re : 0 < (u : ℂ).re := by simp [hu]
  set b' : ℂ := -I * ((r.val : ℂ) / (M : ℂ))
  have h3 := Complex.tsum_exp_neg_quadratic hu_re b'
  have hu_cpow : (u : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt u : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (le_of_lt hu), ← Real.sqrt_eq_rpow]
  rw [hu_cpow] at h3
  have h1_div_sqrt_u : (1 : ℂ) / (Real.sqrt u : ℂ) = ((M : ℝ) * Real.sqrt ε : ℂ) := by
    exact_mod_cast hMsqrtε_eq.symm
  rw [h1_div_sqrt_u] at h3
  have hLHS3 : (∑' q : ℤ, exp (-Real.pi * (u : ℂ) * (q : ℂ) ^ 2 +
      I * ((-2 * Real.pi * ((r.val : ℝ) / (M : ℝ)) * (q : ℝ) : ℝ) : ℂ))) =
      ∑' q : ℤ, exp (-(Real.pi : ℂ) * (u : ℂ) * (q : ℂ) ^ 2 + 2 * Real.pi * b' * (q : ℂ)) := by
    congr 1
    ext q
    congr 1
    dsimp only [b']
    push_cast
    ring
  have hRHS3 : (∑' q : ℤ, exp (-(Real.pi : ℂ) / (u : ℂ) * ((q : ℂ) + I * b') ^ 2)) =
      ∑' q : ℤ, exp (-Real.pi * (ε : ℂ) * (((M : ℤ) * q + (r.val : ℤ) : ℤ) : ℂ) ^ 2) := by
    congr 1
    ext q
    congr 1
    dsimp only [b', ε]
    push_cast
    field_simp [hMC_ne, huC]
    ring_nf
    simp [Complex.I_sq]
  rw [hLHS3, h3, hRHS3]
  ring

lemma S_zero_eq (M : ℕ) (hM0 : 0 < M) (hMeven : Even M) :
    S 0 M = exp (Real.pi * I / 4) * (Real.sqrt M : ℂ) := by
  have hL : Tendsto (fun m : ℕ =>
      ∑ r : Fin M, g M (r.val : ℤ) *
        ∑' q : ℤ, exp (-Real.pi * (((m : ℝ) + 1 : ℝ) : ℂ) * (q : ℂ) ^ 2 +
          I * ((-2 * Real.pi * ((r.val : ℝ) / (M : ℝ)) * (q : ℝ) : ℝ) : ℂ)))
      atTop (𝓝 (∑ r : Fin M, g M (r.val : ℤ))) := by
    have hterm : ∀ r : Fin M, Tendsto (fun m : ℕ =>
        g M (r.val : ℤ) *
          ∑' q : ℤ, exp (-Real.pi * (((m : ℝ) + 1 : ℝ) : ℂ) * (q : ℂ) ^ 2 +
            I * ((-2 * Real.pi * ((r.val : ℝ) / (M : ℝ)) * (q : ℝ) : ℝ) : ℂ)))
        atTop (𝓝 (g M (r.val : ℤ))) := by
      intro r
      have h := tendsto_tsum_cexp_one (fun q : ℤ => -2 * Real.pi * ((r.val : ℝ) / (M : ℝ)) * (q : ℝ))
        (by simp)
      simpa using h.const_mul (g M (r.val : ℤ))
    exact tendsto_finsetSum Finset.univ (fun r _ => hterm r)
  have hR : Tendsto (fun m : ℕ =>
      exp (Real.pi * I / 4) * (Real.sqrt M : ℂ) *
        ∑' n : ℤ, exp (-Real.pi * (((m : ℝ) + 1 : ℝ) : ℂ) * (n : ℂ) ^ 2 +
          I * ((-Real.pi * ((n : ℝ) ^ 2 / (M : ℝ)) : ℝ) : ℂ)))
      atTop (𝓝 (exp (Real.pi * I / 4) * (Real.sqrt M : ℂ))) := by
    have h := tendsto_tsum_cexp_one (fun n : ℤ => -Real.pi * ((n : ℝ) ^ 2 / (M : ℝ))) (by simp)
    simpa using h.const_mul (exp (Real.pi * I / 4) * (Real.sqrt M : ℂ))
  have hEq : (fun m : ℕ =>
      ∑ r : Fin M, g M (r.val : ℤ) *
        ∑' q : ℤ, exp (-Real.pi * (((m : ℝ) + 1 : ℝ) : ℂ) * (q : ℂ) ^ 2 +
          I * ((-2 * Real.pi * ((r.val : ℝ) / (M : ℝ)) * (q : ℝ) : ℝ) : ℂ))) =
      (fun m : ℕ =>
      exp (Real.pi * I / 4) * (Real.sqrt M : ℂ) *
        ∑' n : ℤ, exp (-Real.pi * (((m : ℝ) + 1 : ℝ) : ℂ) * (n : ℂ) ^ 2 +
          I * ((-Real.pi * ((n : ℝ) ^ 2 / (M : ℝ)) : ℝ) : ℂ))) := by
    ext m
    exact theta_gauss_identity M hM0 hMeven (by positivity)
  rw [hEq] at hL
  have hsum_eq : (∑ r : Fin M, g M (r.val : ℤ)) = exp (Real.pi * I / 4) * (Real.sqrt M : ℂ) :=
    tendsto_nhds_unique hL hR
  rw [← hsum_eq]
  -- Show `S 0 M = ∑ r : Fin M, g M r`
  have hS0 : S 0 M = ∑ n ∈ Finset.Icc 1 M, g M (n : ℤ) := by
    simp [S, g]
  rw [hS0, Fin.sum_univ_eq_sum_range (fun k : ℕ => g M (k : ℤ)) M]
  have hIcc : Finset.Icc 1 M = insert M (Finset.Ico 1 M) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hRange : Finset.range M = insert 0 (Finset.Ico 1 M) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hMnot : M ∉ Finset.Ico 1 M := by simp
  have h0not : (0 : ℕ) ∉ Finset.Ico 1 M := by simp
  rw [hIcc, hRange, Finset.sum_insert hMnot, Finset.sum_insert h0not]
  have hgM : g M (M : ℤ) = g M ((0 : ℕ) : ℤ) := by
    simpa using g_reflect M hM0 hMeven 0
  rw [hgM]

/-! Part B: Leading-order asymptotics for `d ≥ 1` -/

/-- Auxiliary weight `w(k) = k^d + (M - k)^d - M^d` for `k ≤ M`. -/
def w (d M k : ℕ) : ℝ :=
  (k : ℝ) ^ d + ((M - k : ℕ) : ℝ) ^ d - (M : ℝ) ^ d

lemma sum_reflect_split (d K : ℕ) (hK : 0 < K) :
    S d (2 * K) =
      (∑ k ∈ Finset.range K, ((2 * K - k : ℕ) : ℂ) ^ d * g (2 * K) (k : ℤ)) +
      (∑ k ∈ Finset.Icc 1 K, (k : ℂ) ^ d * g (2 * K) (k : ℤ)) := by
  have hM0 : 0 < 2 * K := by omega
  have hMeven : Even (2 * K) := ⟨K, by ring⟩
  have hS : S d (2 * K) = ∑ n ∈ Finset.Icc 1 (2 * K), (n : ℂ) ^ d * g (2 * K) (n : ℤ) := by
    simp [S, g]
  rw [hS]
  have hsplit : Finset.Icc 1 (2 * K) = Finset.Icc 1 K ∪ Finset.Icc (K + 1) (2 * K) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (2 * K)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_comm]
  congr 1
  refine Finset.sum_nbij (fun n => 2 * K - n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
    omega
  · intro n₁ hn₁ n₂ hn₂ h
    simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
    dsimp at h
    omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_range] at hk
    exact ⟨2 * K - k, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp; omega⟩
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    have hsub : 2 * K - (2 * K - n) = n := by omega
    have hcast : ((2 * K - n : ℕ) : ℤ) = ((2 * K : ℕ) : ℤ) - (n : ℤ) := by omega
    rw [hsub, hcast, g_reflect (2 * K) hM0 hMeven (n : ℤ)]

lemma half_gauss_sum (K : ℕ) (hK : 0 < K) :
    (∑ k ∈ Finset.range K, g (2 * K) (k : ℤ)) =
      (1 / 2 : ℂ) * S 0 (2 * K) + (1 - g (2 * K) (K : ℤ)) / 2 := by
  have h0 := sum_reflect_split 0 K hK
  simp only [pow_zero, one_mul] at h0
  have hRange : Finset.range K = insert 0 (Finset.Ico 1 K) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hIcc : Finset.Icc 1 K = insert K (Finset.Ico 1 K) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0not : (0 : ℕ) ∉ Finset.Ico 1 K := by simp
  have hKnot : K ∉ Finset.Ico 1 K := by simp
  have hdiff : (∑ k ∈ Finset.Icc 1 K, g (2 * K) (k : ℤ)) =
      (∑ k ∈ Finset.range K, g (2 * K) (k : ℤ)) - 1 + g (2 * K) (K : ℤ) := by
    rw [hRange, hIcc, Finset.sum_insert h0not, Finset.sum_insert hKnot, Nat.cast_zero, g_zero]
    ring
  rw [hdiff] at h0
  have : 2 * (∑ k ∈ Finset.range K, g (2 * K) (k : ℤ)) =
      S 0 (2 * K) + (1 - g (2 * K) (K : ℤ)) := by
    linear_combination -h0
  linear_combination (1 / 2 : ℂ) * this

lemma S_sub_main_decomp (d K : ℕ) (_hd : 1 ≤ d) (hK : 0 < K) :
    S d (2 * K) - (1 / 2 : ℂ) * exp (Real.pi * I / 4) *
        (((2 * K : ℕ) : ℂ) ^ d * (Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ)) =
      ((1 - g (2 * K) (K : ℤ)) / 2) * ((2 * K : ℕ) : ℂ) ^ d +
      (K : ℂ) ^ d * g (2 * K) (K : ℤ) +
      ∑ k ∈ Finset.Ico 1 K, (w d (2 * K) k : ℂ) * g (2 * K) (k : ℤ) := by
  have hM0 : 0 < 2 * K := by omega
  have hMeven : Even (2 * K) := ⟨K, by ring⟩
  have hgauss : S 0 (2 * K) = exp (Real.pi * I / 4) * (Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ) :=
    S_zero_eq (2 * K) hM0 hMeven
  have hhalf := half_gauss_sum K hK
  have hmain : ((2 * K : ℕ) : ℂ) ^ d * (∑ k ∈ Finset.range K, g (2 * K) (k : ℤ)) =
      (1 / 2 : ℂ) * exp (Real.pi * I / 4) *
        (((2 * K : ℕ) : ℂ) ^ d * (Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ)) +
      ((1 - g (2 * K) (K : ℤ)) / 2) * ((2 * K : ℕ) : ℂ) ^ d := by
    rw [hhalf, hgauss]
    ring
  have hRange : Finset.range K = insert 0 (Finset.Ico 1 K) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hIcc : Finset.Icc 1 K = insert K (Finset.Ico 1 K) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0not : (0 : ℕ) ∉ Finset.Ico 1 K := by simp
  have hKnot : K ∉ Finset.Ico 1 K := by simp
  have hsplit := sum_reflect_split d K hK
  have hdiff : S d (2 * K) - ((2 * K : ℕ) : ℂ) ^ d * (∑ k ∈ Finset.range K, g (2 * K) (k : ℤ)) =
      (K : ℂ) ^ d * g (2 * K) (K : ℤ) +
      ∑ k ∈ Finset.Ico 1 K, (w d (2 * K) k : ℂ) * g (2 * K) (k : ℤ) := by
    rw [hsplit, Finset.mul_sum, hRange, hIcc, Finset.sum_insert h0not, Finset.sum_insert h0not,
      Finset.sum_insert hKnot]
    simp only [Nat.sub_zero]
    have hsum_eq :
        (∑ k ∈ Finset.Ico 1 K, ((2 * K - k : ℕ) : ℂ) ^ d * g (2 * K) (k : ℤ)) +
        (∑ k ∈ Finset.Ico 1 K, (k : ℂ) ^ d * g (2 * K) (k : ℤ)) -
        (∑ k ∈ Finset.Ico 1 K, ((2 * K : ℕ) : ℂ) ^ d * g (2 * K) (k : ℤ)) =
        ∑ k ∈ Finset.Ico 1 K, (w d (2 * K) k : ℂ) * g (2 * K) (k : ℤ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [w]
      push_cast
      ring
    linear_combination hsum_eq
  linear_combination hdiff + hmain

/-- Summation by parts for `c k * (f (k + 1) - f k)` on `Finset.Ico A B`. -/
lemma sum_by_parts_diff (c f : ℕ → ℂ) (A B : ℕ) (hAB : A < B) :
    ∑ k ∈ Finset.Ico A B, c k * (f (k + 1) - f k) =
      c (B - 1) * f B - c A * f A +
      ∑ k ∈ Finset.Ico A (B - 1), (c k - c (k + 1)) * f (k + 1) := by
  induction B with
  | zero => omega
  | succ n ih =>
    by_cases hAn : A = n
    · subst hAn
      simp
      ring
    · have hAlt : A < n := by omega
      have h1 : Finset.Ico A (n + 1) = insert n (Finset.Ico A n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have h2 : Finset.Ico A n = insert (n - 1) (Finset.Ico A (n - 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot1 : n ∉ Finset.Ico A n := by simp
      have hnot2 : n - 1 ∉ Finset.Ico A (n - 1) := by simp
      rw [h1, Finset.sum_insert hnot1, ih hAlt]
      simp only [Nat.add_sub_cancel]
      rw [h2, Finset.sum_insert hnot2]
      have hsucc : n - 1 + 1 = n := by omega
      rw [hsucc]
      ring

/-- Telescoping sum of differences `a k - a (k + 1)` on `Finset.Ico A B`. -/
lemma sum_Ico_sub_succ (a : ℕ → ℝ) (A B : ℕ) (hAB : A ≤ B) :
    ∑ k ∈ Finset.Ico A B, (a k - a (k + 1)) = a A - a B := by
  induction B with
  | zero =>
    have hA : A = 0 := by omega
    subst hA
    simp
  | succ n ih =>
    by_cases hAn : A = n + 1
    · subst hAn
      simp
    · have hAle : A ≤ n := by omega
      have h1 : Finset.Ico A (n + 1) = insert n (Finset.Ico A n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : n ∉ Finset.Ico A n := by simp
      rw [h1, Finset.sum_insert hnot, ih hAle]
      ring

/-- Elementary Kusmin-Landau tail bound for the quadratic exponential sum. -/
lemma kusmin_landau_tail (K A : ℕ) (hK : 0 < K) (hA1 : 1 ≤ A) (hAK : A ≤ K) :
    ‖∑ k ∈ Finset.Ico A K, g (2 * K) (k : ℤ)‖ ≤ (2 * (K : ℝ)) / (A : ℝ) := by
  by_cases hAeq : A = K
  · subst hAeq
    simp only [Finset.Ico_self, Finset.sum_empty, norm_zero]
    positivity
  have hAlt : A < K := by omega
  have hM0 : 0 < 2 * K := by omega
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let θ : ℕ → ℝ := fun k => (2 * (k : ℝ) + 1) / (4 * (K : ℝ))
  let cotVal : ℕ → ℝ := fun k => Real.cos (Real.pi * θ k) / Real.sin (Real.pi * θ k)
  let c : ℕ → ℂ := fun k => -(1 / 2 : ℂ) - (I / 2) * (cotVal k : ℂ)
  have hθ_bounds : ∀ k : ℕ, k < K → 0 < Real.pi * θ k ∧ Real.pi * θ k < Real.pi / 2 := by
    intro k hk
    have hkR : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hk
    dsimp only [θ]
    constructor
    · positivity
    · have hlt : (2 * (k : ℝ) + 1) / (4 * (K : ℝ)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      nlinarith [Real.pi_pos]
  have hsin_pos : ∀ k : ℕ, k < K → 0 < Real.sin (Real.pi * θ k) := by
    intro k hk
    obtain ⟨h1, h2⟩ := hθ_bounds k hk
    exact Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
  have hcos_pos : ∀ k : ℕ, k < K → 0 < Real.cos (Real.pi * θ k) := by
    intro k hk
    obtain ⟨h1, h2⟩ := hθ_bounds k hk
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
  have hstep : ∀ k : ℕ, k < K →
      g (2 * K) (k : ℤ) = c k * (g (2 * K) ((k + 1 : ℕ) : ℤ) - g (2 * K) (k : ℤ)) := by
    intro k hk
    have hsin : Real.sin (Real.pi * θ k) ≠ 0 := ne_of_gt (hsin_pos k hk)
    have hsinC : (Real.sin (Real.pi * θ k) : ℂ) ≠ 0 := by exact_mod_cast hsin
    have hg1 : g (2 * K) ((k + 1 : ℕ) : ℤ) =
        g (2 * K) (k : ℤ) * exp (((2 * (Real.pi * θ k) : ℝ) : ℂ) * I) := by
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hcast, g_step (2 * K) hM0 (k : ℤ)]
      congr 2
      dsimp only [θ]
      push_cast
      have hKC : (K : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
      field_simp [hKC]
      ring
    rw [hg1]
    have hfac : g (2 * K) (k : ℤ) * exp (((2 * (Real.pi * θ k) : ℝ) : ℂ) * I) - g (2 * K) (k : ℤ) =
        g (2 * K) (k : ℤ) * (exp (((2 * (Real.pi * θ k) : ℝ) : ℂ) * I) - 1) := by ring
    rw [hfac, ← mul_assoc, mul_comm (c k) (g (2 * K) (k : ℤ)), mul_assoc]
    suffices hmul : c k * (exp (((2 * (Real.pi * θ k) : ℝ) : ℂ) * I) - 1) = 1 by
      rw [hmul, mul_one]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_two_mul, Real.sin_two_mul]
    set s : ℂ := (Real.sin (Real.pi * θ k) : ℂ)
    set co : ℂ := (Real.cos (Real.pi * θ k) : ℂ)
    have hpyth : co ^ 2 + s ^ 2 = 1 := by
      dsimp only [co, s]
      exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi * θ k)
    have hs_ne : s ≠ 0 := hsinC
    have hc_eq : c k = -(1 / 2 : ℂ) - (I / 2) * (co / s) := by
      dsimp only [c, cotVal, s, co]
      push_cast
      rfl
    have he_eq : ((2 * Real.cos (Real.pi * θ k) ^ 2 - 1 : ℝ) : ℂ) +
        ((2 * Real.sin (Real.pi * θ k) * Real.cos (Real.pi * θ k) : ℝ) : ℂ) * I - 1 =
        2 * co ^ 2 - 2 + 2 * s * co * I := by
      dsimp only [s, co]
      push_cast
      ring
    rw [hc_eq, he_eq]
    have h2co : 2 * co ^ 2 - 2 + 2 * s * co * I = 2 * s * (-s + I * co) := by
      linear_combination 2 * hpyth
    rw [h2co]
    calc (-(1 / 2 : ℂ) - I / 2 * (co / s)) * (2 * s * (-s + I * co))
        = s ^ 2 - I ^ 2 * co ^ 2 := by field_simp [hs_ne]; ring
      _ = 1 := by rw [Complex.I_sq]; linear_combination hpyth
  have hsum_rw : (∑ k ∈ Finset.Ico A K, g (2 * K) (k : ℤ)) =
      ∑ k ∈ Finset.Ico A K, c k * (g (2 * K) ((k + 1 : ℕ) : ℤ) - g (2 * K) (k : ℤ)) :=
    Finset.sum_congr rfl (fun k hk => hstep k (Finset.mem_Ico.mp hk).2)
  rw [hsum_rw, sum_by_parts_diff c (fun k => g (2 * K) (k : ℤ)) A K hAlt]
  have hnorm_c : ∀ k : ℕ, k < K → ‖c k‖ = 1 / (2 * Real.sin (Real.pi * θ k)) := by
    intro k hk
    have hsp := hsin_pos k hk
    have hnsq : ‖c k‖ ^ 2 = (1 / (2 * Real.sin (Real.pi * θ k))) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      set x : ℝ := cotVal k
      have hre : (-(1 / 2 : ℂ) - I / 2 * (x : ℂ)).re = -(1 / 2 : ℝ) := by
        simp [Complex.sub_re, Complex.mul_re]
      have him : (-(1 / 2 : ℂ) - I / 2 * (x : ℂ)).im = -(x / 2) := by
        simp [Complex.sub_im, Complex.mul_im]
        ring
      have hck : c k = -(1 / 2 : ℂ) - I / 2 * (x : ℂ) := rfl
      rw [hck, Complex.normSq_apply, hre, him]
      dsimp only [x, cotVal]
      have hpyth := Real.sin_sq_add_cos_sq (Real.pi * θ k)
      have hsn : Real.sin (Real.pi * θ k) ≠ 0 := ne_of_gt hsp
      field_simp [hsn]
      nlinarith
    have hnonneg : 0 ≤ 1 / (2 * Real.sin (Real.pi * θ k)) := by positivity
    nlinarith [norm_nonneg (c k)]
  have hcot_anti : ∀ k : ℕ, k + 1 < K → cotVal (k + 1) ≤ cotVal k := by
    intro k hk
    have hk' : k < K := by omega
    obtain ⟨h1, h2⟩ := hθ_bounds k hk'
    obtain ⟨h3, h4⟩ := hθ_bounds (k + 1) hk
    have hθ_le : Real.pi * θ k ≤ Real.pi * θ (k + 1) := by
      dsimp only [θ]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt Real.pi_pos)
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast
      linarith
    have hsin_le : Real.sin (Real.pi * θ k) ≤ Real.sin (Real.pi * θ (k + 1)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (le_of_lt h4) hθ_le
    have hcos_le : Real.cos (Real.pi * θ (k + 1)) ≤ Real.cos (Real.pi * θ k) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt h1) (by linarith [Real.pi_pos]) hθ_le
    dsimp only [cotVal]
    rw [div_le_div_iff₀ (hsin_pos (k + 1) hk) (hsin_pos k hk')]
    nlinarith [hcos_pos (k + 1) hk, hsin_pos k hk']
  have hnorm_cdiff : ∀ k : ℕ, k + 1 < K →
      ‖c k - c (k + 1)‖ = (1 / 2 : ℝ) * (cotVal k - cotVal (k + 1)) := by
    intro k hk
    have hEq : c k - c (k + 1) =
        (((1 / 2 : ℝ) * (cotVal (k + 1) - cotVal k) : ℝ) : ℂ) * I := by
      dsimp only [c]
      push_cast
      ring
    rw [hEq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hle := hcot_anti k hk
    rw [abs_of_nonpos (by linarith)]
    ring
  have htri : ‖c (K - 1) * g (2 * K) (K : ℤ) - c A * g (2 * K) (A : ℤ) +
      ∑ k ∈ Finset.Ico A (K - 1), (c k - c (k + 1)) * g (2 * K) ((k + 1 : ℕ) : ℤ)‖ ≤
      ‖c (K - 1)‖ + ‖c A‖ +
      ∑ k ∈ Finset.Ico A (K - 1), ‖c k - c (k + 1)‖ := by
    calc ‖c (K - 1) * g (2 * K) (K : ℤ) - c A * g (2 * K) (A : ℤ) +
            ∑ k ∈ Finset.Ico A (K - 1), (c k - c (k + 1)) * g (2 * K) ((k + 1 : ℕ) : ℤ)‖
        ≤ ‖c (K - 1) * g (2 * K) (K : ℤ) - c A * g (2 * K) (A : ℤ)‖ +
            ‖∑ k ∈ Finset.Ico A (K - 1), (c k - c (k + 1)) * g (2 * K) ((k + 1 : ℕ) : ℤ)‖ :=
          norm_add_le _ _
      _ ≤ (‖c (K - 1) * g (2 * K) (K : ℤ)‖ + ‖c A * g (2 * K) (A : ℤ)‖) +
            ∑ k ∈ Finset.Ico A (K - 1), ‖(c k - c (k + 1)) * g (2 * K) ((k + 1 : ℕ) : ℤ)‖ := by
          gcongr
          · exact norm_sub_le _ _
          · exact norm_sum_le _ _
      _ = ‖c (K - 1)‖ + ‖c A‖ + ∑ k ∈ Finset.Ico A (K - 1), ‖c k - c (k + 1)‖ := by
          simp_rw [norm_mul, norm_g, mul_one]
  refine htri.trans ?_
  have hsum_tele : (∑ k ∈ Finset.Ico A (K - 1), ‖c k - c (k + 1)‖) =
      (1 / 2 : ℝ) * (cotVal A - cotVal (K - 1)) := by
    have hcongr : (∑ k ∈ Finset.Ico A (K - 1), ‖c k - c (k + 1)‖) =
        ∑ k ∈ Finset.Ico A (K - 1), (1 / 2 : ℝ) * (cotVal k - cotVal (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      exact hnorm_cdiff k (by have := (Finset.mem_Ico.mp hk).2; omega)
    rw [hcongr, ← Finset.mul_sum, sum_Ico_sub_succ cotVal A (K - 1) (by omega)]
  rw [hnorm_c (K - 1) (by omega), hnorm_c A hAlt, hsum_tele]
  have hsin_AK : Real.sin (Real.pi * θ A) ≤ Real.sin (Real.pi * θ (K - 1)) := by
    obtain ⟨h1, _⟩ := hθ_bounds A hAlt
    obtain ⟨_, h4⟩ := hθ_bounds (K - 1) (by omega)
    have hθ_le : Real.pi * θ A ≤ Real.pi * θ (K - 1) := by
      dsimp only [θ]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt Real.pi_pos)
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hAK1 : (A : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (show A ≤ K - 1 by omega)
      linarith
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (le_of_lt h4) hθ_le
  have h1 : 1 / (2 * Real.sin (Real.pi * θ (K - 1))) ≤ 1 / (2 * Real.sin (Real.pi * θ A)) := by
    apply one_div_le_one_div_of_le (by linarith [hsin_pos A hAlt])
    linarith
  have h2 : cotVal A - cotVal (K - 1) ≤ 1 / Real.sin (Real.pi * θ A) := by
    have hcotK_pos : 0 < cotVal (K - 1) :=
      div_pos (hcos_pos (K - 1) (by omega)) (hsin_pos (K - 1) (by omega))
    have hcotA_le : cotVal A ≤ 1 / Real.sin (Real.pi * θ A) := by
      dsimp only [cotVal]
      exact div_le_div_of_nonneg_right (Real.cos_le_one _) (le_of_lt (hsin_pos A hAlt))
    linarith
  have h3 : 1 / (2 * Real.sin (Real.pi * θ (K - 1))) + 1 / (2 * Real.sin (Real.pi * θ A)) +
      (1 / 2 : ℝ) * (cotVal A - cotVal (K - 1)) ≤ 3 / (2 * Real.sin (Real.pi * θ A)) := by
    have hsum : 1 / (2 * Real.sin (Real.pi * θ A)) + 1 / (2 * Real.sin (Real.pi * θ A)) +
        (1 / 2 : ℝ) * (1 / Real.sin (Real.pi * θ A)) = 3 / (2 * Real.sin (Real.pi * θ A)) := by ring
    linarith
  refine h3.trans ?_
  -- Jordan's inequality: `sin (π * θ A) ≥ 2 * θ A = (2 A + 1) / (2 K)`
  obtain ⟨hθ1, hθ2⟩ := hθ_bounds A hAlt
  have hjordan : 2 / Real.pi * (Real.pi * θ A) ≤ Real.sin (Real.pi * θ A) :=
    Real.mul_le_sin (le_of_lt hθ1) (le_of_lt hθ2)
  have hjordan' : (2 * (A : ℝ) + 1) / (2 * (K : ℝ)) ≤ Real.sin (Real.pi * θ A) := by
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hEq : 2 / Real.pi * (Real.pi * θ A) = (2 * (A : ℝ) + 1) / (2 * (K : ℝ)) := by
      dsimp only [θ]
      field_simp [hpi, ne_of_gt hKR]
      ring
    linarith
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hsin_lb : (3 : ℝ) * (A : ℝ) / (4 * (K : ℝ)) ≤ Real.sin (Real.pi * θ A) := by
    refine le_trans ?_ hjordan'
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [div_le_div_iff₀ (by linarith [hsin_pos A hAlt]) hApos]
  have : 3 * (A : ℝ) ≤ 4 * (K : ℝ) * Real.sin (Real.pi * θ A) := by
    have hmul := (div_le_iff₀ (show (0 : ℝ) < 4 * (K : ℝ) by positivity)).mp hsin_lb
    linarith
  linarith

lemma pow_sub_pow_le {d : ℕ} (hd : 1 ≤ d) {a b M : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (haM : a ≤ M) :
    0 ≤ a ^ d - b ^ d ∧ a ^ d - b ^ d ≤ (d : ℝ) * (a - b) * M ^ (d - 1) := by
  have hfac : (∑ i ∈ Finset.range d, a ^ i * b ^ (d - 1 - i)) * (a - b) = a ^ d - b ^ d :=
    geom_sum₂_mul a b d
  have hM0 : 0 ≤ M := le_trans hb (le_trans hba haM)
  have ha0 : 0 ≤ a := le_trans hb hba
  have hterm_nonneg : ∀ i ∈ Finset.range d, 0 ≤ a ^ i * b ^ (d - 1 - i) := fun i _ => by positivity
  have hterm_le : ∀ i ∈ Finset.range d, a ^ i * b ^ (d - 1 - i) ≤ M ^ (d - 1) := by
    intro i hi
    have hi' : i ≤ d - 1 := by
      have := Finset.mem_range.mp hi
      omega
    have h1 : a ^ i ≤ M ^ i := pow_le_pow_left₀ ha0 haM i
    have h2 : b ^ (d - 1 - i) ≤ M ^ (d - 1 - i) :=
      pow_le_pow_left₀ hb (le_trans hba haM) (d - 1 - i)
    calc a ^ i * b ^ (d - 1 - i)
        ≤ M ^ i * M ^ (d - 1 - i) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = M ^ (i + (d - 1 - i)) := (pow_add M i (d - 1 - i)).symm
      _ = M ^ (d - 1) := by congr 1; omega
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range d, a ^ i * b ^ (d - 1 - i) :=
    Finset.sum_nonneg hterm_nonneg
  have hsum_le : (∑ i ∈ Finset.range d, a ^ i * b ^ (d - 1 - i)) ≤ (d : ℝ) * M ^ (d - 1) := by
    calc (∑ i ∈ Finset.range d, a ^ i * b ^ (d - 1 - i))
        ≤ ∑ _i ∈ Finset.range d, M ^ (d - 1) := Finset.sum_le_sum hterm_le
      _ = (d : ℝ) * M ^ (d - 1) := by simp
  constructor
  · rw [← hfac]
    exact mul_nonneg hsum_nonneg (sub_nonneg.mpr hba)
  · rw [← hfac]
    have := mul_le_mul_of_nonneg_right hsum_le (sub_nonneg.mpr hba)
    linarith

lemma abs_w_le {d M k : ℕ} (hd : 1 ≤ d) (hkM : k ≤ M) :
    |w d M k| ≤ ((d : ℝ) + 1) * (M : ℝ) ^ (d - 1) * (k : ℝ) := by
  have hkR : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
  have hsub_cast : ((M - k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub hkM
  have h1 := pow_sub_pow_le (a := (M : ℝ)) (b := ((M - k : ℕ) : ℝ)) (M := (M : ℝ)) hd
    (by positivity) (by rw [hsub_cast]; linarith) le_rfl
  have h2 : (k : ℝ) ^ d ≤ (k : ℝ) * (M : ℝ) ^ (d - 1) := by
    have hd_eq : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd_eq, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkR (d - 1)) (by positivity)
  have h3 : (M : ℝ) ^ d - ((M - k : ℕ) : ℝ) ^ d ≤ (d : ℝ) * (k : ℝ) * (M : ℝ) ^ (d - 1) := by
    have h := h1.2
    have hdiff : (M : ℝ) - ((M - k : ℕ) : ℝ) = (k : ℝ) := by rw [hsub_cast]; ring
    rw [hdiff] at h
    exact h
  dsimp only [w]
  rw [abs_le]
  constructor
  · have hk_nn : 0 ≤ (k : ℝ) ^ d := by positivity
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ (M : ℝ) by positivity) (d - 1)]
  · have hsub_nn := h1.1
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ (M : ℝ) by positivity) (d - 1)]

lemma abs_w_sub_le {d M k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    |w d M k - w d M (k - 1)| ≤ 2 * (d : ℝ) * (M : ℝ) ^ (d - 1) := by
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk1
  have hMk_cast : ((M - k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub hkM
  have hMk1_cast : ((M - (k - 1) : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) + 1 := by
    have hle : k - 1 ≤ M := by omega
    have h := Nat.cast_sub (R := ℝ) hle
    rw [hk_cast] at h
    linarith
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have h1 := pow_sub_pow_le (a := (k : ℝ)) (b := ((k - 1 : ℕ) : ℝ)) (M := (M : ℝ)) hd
    (by positivity) (by rw [hk_cast]; linarith) (by exact_mod_cast hkM)
  have h2 := pow_sub_pow_le (a := ((M - (k - 1) : ℕ) : ℝ)) (b := ((M - k : ℕ) : ℝ)) (M := (M : ℝ)) hd
    (by positivity) (by rw [hMk_cast, hMk1_cast]; linarith) (by rw [hMk1_cast]; linarith)
  have h1' : (k : ℝ) ^ d - ((k - 1 : ℕ) : ℝ) ^ d ≤ (d : ℝ) * (M : ℝ) ^ (d - 1) := by
    have h := h1.2
    have hdiff : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by rw [hk_cast]; ring
    rw [hdiff, mul_one] at h
    exact h
  have h2' : ((M - (k - 1) : ℕ) : ℝ) ^ d - ((M - k : ℕ) : ℝ) ^ d ≤ (d : ℝ) * (M : ℝ) ^ (d - 1) := by
    have h := h2.2
    have hdiff : ((M - (k - 1) : ℕ) : ℝ) - ((M - k : ℕ) : ℝ) = 1 := by
      rw [hMk1_cast, hMk_cast]; ring
    rw [hdiff, mul_one] at h
    exact h
  have hw_diff : w d M k - w d M (k - 1) =
      ((k : ℝ) ^ d - ((k - 1 : ℕ) : ℝ) ^ d) -
      (((M - (k - 1) : ℕ) : ℝ) ^ d - ((M - k : ℕ) : ℝ) ^ d) := by
    dsimp only [w]
    ring
  rw [hw_diff, abs_le]
  constructor <;> linarith [h1.1, h2.1]

/-- Summation by parts using tail sums `P k = ∑ j ∈ Ico k K, f j`. -/
lemma sum_by_parts_tail (a : ℕ → ℝ) (f : ℕ → ℂ) (L K : ℕ) (hLK : L ≤ K) :
    ∑ k ∈ Finset.Ico L K, (a k : ℂ) * f k =
      (a L : ℂ) * (∑ j ∈ Finset.Ico L K, f j) +
      ∑ k ∈ Finset.Ico (L + 1) K, ((a k - a (k - 1) : ℝ) : ℂ) * (∑ j ∈ Finset.Ico k K, f j) := by
  set P : ℕ → ℂ := fun k => ∑ j ∈ Finset.Ico k K, f j
  have hPstep : ∀ k, k < K → f k = P k - P (k + 1) := by
    intro k hk
    dsimp only [P]
    have h1 : Finset.Ico k K = insert k (Finset.Ico (k + 1) K) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : k ∉ Finset.Ico (k + 1) K := by simp
    rw [h1, Finset.sum_insert hnot]
    ring
  have hPK : P K = 0 := by simp [P]
  have hgen : ∀ B, L ≤ B → B ≤ K →
      ∑ k ∈ Finset.Ico L B, (a k : ℂ) * (P k - P (k + 1)) =
      (a L : ℂ) * P L - (if L < B then (a (B - 1) : ℂ) * P B else (a L : ℂ) * P L) +
      ∑ k ∈ Finset.Ico (L + 1) B, ((a k - a (k - 1) : ℝ) : ℂ) * P k := by
    intro B hLB hBK
    induction B with
    | zero =>
      have hL0 : L = 0 := by omega
      subst hL0
      simp
    | succ n ih =>
      by_cases hLn : L = n + 1
      · subst hLn
        simp
      · have hLle : L ≤ n := by omega
        have h1 : Finset.Ico L (n + 1) = insert n (Finset.Ico L n) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot1 : n ∉ Finset.Ico L n := by simp
        rw [h1, Finset.sum_insert hnot1, ih hLle (by omega)]
        by_cases hLlt : L < n
        · have h2 : Finset.Ico (L + 1) (n + 1) = insert n (Finset.Ico (L + 1) n) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot2 : n ∉ Finset.Ico (L + 1) n := by simp
          rw [h2, Finset.sum_insert hnot2]
          simp only [hLlt, show L < n + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
          push_cast
          ring
        · have hLeq : L = n := by omega
          subst hLeq
          have hlt : L < L + 1 := by omega
          have hnlt : ¬ L < L := by omega
          have hemp : Finset.Ico (L + 1) L = ∅ := Finset.Ico_eq_empty (by omega)
          simp only [hlt, hnlt, ↓reduceIte, Nat.add_sub_cancel, Finset.Ico_self, hemp,
            Finset.sum_empty]
          ring
  have hrew : ∑ k ∈ Finset.Ico L K, (a k : ℂ) * f k =
      ∑ k ∈ Finset.Ico L K, (a k : ℂ) * (P k - P (k + 1)) :=
    Finset.sum_congr rfl (fun k hk => by rw [hPstep k (Finset.mem_Ico.mp hk).2])
  rw [hrew, hgen K hLK le_rfl]
  by_cases hLlt : L < K
  · simp only [hLlt, ↓reduceIte, hPK, mul_zero, sub_zero]
    rfl
  · have hLeq : L = K := by omega
    subst hLeq
    simp [P]

lemma error_bound_with_split (d K L : ℕ) (hd : 1 ≤ d) (hL1 : 1 ≤ L) (hLK : L ≤ K) :
    ‖S d (2 * K) - (1 / 2 : ℂ) * exp (Real.pi * I / 4) *
        (((2 * K : ℕ) : ℂ) ^ d * (Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ))‖ ≤
      ((d : ℝ) + 3) * ((2 * K : ℕ) : ℝ) ^ d +
      ((d : ℝ) + 1) * ((2 * K : ℕ) : ℝ) ^ (d - 1) * (L : ℝ) ^ 2 +
      (d : ℝ) * ((2 * K : ℕ) : ℝ) ^ (d + 1) / (L : ℝ) := by
  have hK : 0 < K := by omega
  have hLR_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  set M : ℕ := 2 * K
  have hMR_eq : (M : ℝ) = 2 * (K : ℝ) := by simp [M]
  have hMR_nn : (0 : ℝ) ≤ (M : ℝ) := by positivity
  rw [S_sub_main_decomp d K hd hK]
  -- Split `Ico 1 K = Ico 1 L ∪ Ico L K`
  have hsplit : Finset.Ico 1 K = Finset.Ico 1 L ∪ Finset.Ico L K := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 1 L) (Finset.Ico L K) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  -- Bound the four pieces
  have hpiece1 : ‖((1 - g M (K : ℤ)) / 2) * (M : ℂ) ^ d‖ ≤ (M : ℝ) ^ d := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]
    have hsub : ‖(1 : ℂ) - g M (K : ℤ)‖ ≤ 2 := by
      calc ‖(1 : ℂ) - g M (K : ℤ)‖ ≤ ‖(1 : ℂ)‖ + ‖g M (K : ℤ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_g]; norm_num
    have hdiv : ‖(1 : ℂ) - g M (K : ℤ)‖ / 2 ≤ 1 := by linarith
    have := mul_le_mul_of_nonneg_right hdiv (pow_nonneg hMR_nn d)
    linarith
  have hpiece2 : ‖(K : ℂ) ^ d * g M (K : ℤ)‖ ≤ (M : ℝ) ^ d := by
    rw [norm_mul, norm_pow, Complex.norm_natCast, norm_g, mul_one]
    exact pow_le_pow_left₀ (by positivity) (by simp [M]; linarith) d
  have hpiece3 : ‖∑ k ∈ Finset.Ico 1 L, (w d M k : ℂ) * g M (k : ℤ)‖ ≤
      ((d : ℝ) + 1) * (M : ℝ) ^ (d - 1) * (L : ℝ) ^ 2 := by
    calc ‖∑ k ∈ Finset.Ico 1 L, (w d M k : ℂ) * g M (k : ℤ)‖
        ≤ ∑ k ∈ Finset.Ico 1 L, ‖(w d M k : ℂ) * g M (k : ℤ)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.Ico 1 L, |w d M k| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_g, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ _k ∈ Finset.Ico 1 L, ((d : ℝ) + 1) * (M : ℝ) ^ (d - 1) * (L : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkL : k < L := (Finset.mem_Ico.mp hk).2
          have h1 := abs_w_le (d := d) (M := M) (k := k) hd (by dsimp [M]; omega)
          have hkLR : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt hkL
          calc |w d M k| ≤ ((d : ℝ) + 1) * (M : ℝ) ^ (d - 1) * (k : ℝ) := h1
            _ ≤ ((d : ℝ) + 1) * (M : ℝ) ^ (d - 1) * (L : ℝ) := by
              exact mul_le_mul_of_nonneg_left hkLR (by positivity)
      _ = ((L - 1 : ℕ) : ℝ) * (((d : ℝ) + 1) * (M : ℝ) ^ (d - 1) * (L : ℝ)) := by
          simp [Nat.card_Ico]
      _ ≤ (L : ℝ) * (((d : ℝ) + 1) * (M : ℝ) ^ (d - 1) * (L : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.sub_le L 1
      _ = ((d : ℝ) + 1) * (M : ℝ) ^ (d - 1) * (L : ℝ) ^ 2 := by ring
  have hpiece4 : ‖∑ k ∈ Finset.Ico L K, (w d M k : ℂ) * g M (k : ℤ)‖ ≤
      ((d : ℝ) + 1) * (M : ℝ) ^ d + (d : ℝ) * (M : ℝ) ^ (d + 1) / (L : ℝ) := by
    rw [sum_by_parts_tail (w d M) (fun k => g M (k : ℤ)) L K hLK]
    refine (norm_add_le _ _).trans ?_
    have h4a : ‖(w d M L : ℂ) * (∑ j ∈ Finset.Ico L K, g M (j : ℤ))‖ ≤
        ((d : ℝ) + 1) * (M : ℝ) ^ d := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hwL := abs_w_le (d := d) (M := M) (k := L) hd (by dsimp [M]; omega)
      have hKL := kusmin_landau_tail K L hK hL1 hLK
      calc |w d M L| * ‖∑ j ∈ Finset.Ico L K, g M (j : ℤ)‖
          ≤ (((d : ℝ) + 1) * (M : ℝ) ^ (d - 1) * (L : ℝ)) * ((2 * (K : ℝ)) / (L : ℝ)) :=
            mul_le_mul hwL hKL (norm_nonneg _) (by positivity)
        _ = ((d : ℝ) + 1) * ((M : ℝ) ^ (d - 1) * (M : ℝ)) := by
            rw [← hMR_eq]
            field_simp [ne_of_gt hLR_pos]
        _ = ((d : ℝ) + 1) * (M : ℝ) ^ d := by
            congr 1
            have hd_eq : (d - 1) + 1 = d := by omega
            rw [← pow_succ, hd_eq]
    have h4b : ‖∑ k ∈ Finset.Ico (L + 1) K,
        ((w d M k - w d M (k - 1) : ℝ) : ℂ) * (∑ j ∈ Finset.Ico k K, g M (j : ℤ))‖ ≤
        (d : ℝ) * (M : ℝ) ^ (d + 1) / (L : ℝ) := by
      calc ‖∑ k ∈ Finset.Ico (L + 1) K,
              ((w d M k - w d M (k - 1) : ℝ) : ℂ) * (∑ j ∈ Finset.Ico k K, g M (j : ℤ))‖
          ≤ ∑ k ∈ Finset.Ico (L + 1) K,
              ‖((w d M k - w d M (k - 1) : ℝ) : ℂ) * (∑ j ∈ Finset.Ico k K, g M (j : ℤ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Ico (L + 1) K,
              (2 * (d : ℝ) * (M : ℝ) ^ (d - 1)) * ((M : ℝ) / (L : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_mem := Finset.mem_Ico.mp hk
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hw_diff := abs_w_sub_le (d := d) (M := M) (k := k) hd (by omega) (by dsimp [M]; omega)
            have hKL := kusmin_landau_tail K k hK (by omega) (by omega)
            have hdiv : (2 * (K : ℝ)) / (k : ℝ) ≤ (M : ℝ) / (L : ℝ) := by
              rw [← hMR_eq]
              exact div_le_div_of_nonneg_left hMR_nn hLR_pos (by exact_mod_cast (show L ≤ k by omega))
            exact mul_le_mul hw_diff (hKL.trans hdiv) (norm_nonneg _) (by positivity)
        _ = ((K - (L + 1) : ℕ) : ℝ) * ((2 * (d : ℝ) * (M : ℝ) ^ (d - 1)) * ((M : ℝ) / (L : ℝ))) := by
            simp [Nat.card_Ico]
        _ ≤ (K : ℝ) * ((2 * (d : ℝ) * (M : ℝ) ^ (d - 1)) * ((M : ℝ) / (L : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Nat.sub_le K (L + 1)
        _ = (d : ℝ) * (M : ℝ) ^ (d + 1) / (L : ℝ) := by
            have hd_eq : (M : ℝ) ^ (d - 1) * (M : ℝ) * (M : ℝ) = (M : ℝ) ^ (d + 1) := by
              have h1 : (d - 1) + 1 = d := by omega
              rw [← pow_succ, h1, ← pow_succ]
            calc (K : ℝ) * (2 * (d : ℝ) * (M : ℝ) ^ (d - 1) * ((M : ℝ) / (L : ℝ)))
                = (d : ℝ) * ((M : ℝ) ^ (d - 1) * (M : ℝ) * (2 * (K : ℝ))) / (L : ℝ) := by ring
              _ = (d : ℝ) * (M : ℝ) ^ (d + 1) / (L : ℝ) := by rw [← hMR_eq, hd_eq]
    linarith
  have htri : ‖((1 - g M (K : ℤ)) / 2) * (M : ℂ) ^ d + (K : ℂ) ^ d * g M (K : ℤ) +
      ((∑ k ∈ Finset.Ico 1 L, (w d M k : ℂ) * g M (k : ℤ)) +
       (∑ k ∈ Finset.Ico L K, (w d M k : ℂ) * g M (k : ℤ)))‖ ≤
      ‖((1 - g M (K : ℤ)) / 2) * (M : ℂ) ^ d‖ + ‖(K : ℂ) ^ d * g M (K : ℤ)‖ +
      ‖∑ k ∈ Finset.Ico 1 L, (w d M k : ℂ) * g M (k : ℤ)‖ +
      ‖∑ k ∈ Finset.Ico L K, (w d M k : ℂ) * g M (k : ℤ)‖ := by
    calc _ ≤ ‖((1 - g M (K : ℤ)) / 2) * (M : ℂ) ^ d + (K : ℂ) ^ d * g M (K : ℤ)‖ +
            ‖(∑ k ∈ Finset.Ico 1 L, (w d M k : ℂ) * g M (k : ℤ)) +
             (∑ k ∈ Finset.Ico L K, (w d M k : ℂ) * g M (k : ℤ))‖ := norm_add_le _ _
      _ ≤ (‖((1 - g M (K : ℤ)) / 2) * (M : ℂ) ^ d‖ + ‖(K : ℂ) ^ d * g M (K : ℤ)‖) +
            (‖∑ k ∈ Finset.Ico 1 L, (w d M k : ℂ) * g M (k : ℤ)‖ +
             ‖∑ k ∈ Finset.Ico L K, (w d M k : ℂ) * g M (k : ℤ)‖) := by
          gcongr <;> exact norm_add_le _ _
      _ = _ := by ring
  linarith

lemma rpow_nat_add_half (x : ℝ) (hx : 0 < x) (d : ℕ) :
    x ^ ((d : ℝ) + 1 / 2) = x ^ d * Real.sqrt x := by
  rw [Real.rpow_add hx, Real.rpow_natCast, Real.sqrt_eq_rpow]

lemma tendsto_S_div_rpow (d : ℕ) (hd : 1 ≤ d) :
    Tendsto
      (fun k : ℕ => S d (2 * k) / (((2 * k : ℝ) ^ ((d : ℝ) + 1 / 2) : ℝ) : ℂ))
      atTop (𝓝 ((1 / 2 : ℂ) * exp (Real.pi * I / 4))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := 4 * (d : ℝ) / ε + 1
  have hC_pos : 0 < C := by positivity
  set B : ℝ := ((d : ℝ) + 3) + ((d : ℝ) + 1) * (C + 1) ^ 2
  have hB_pos : 0 < B := by positivity
  set R : ℝ := max (2 * (C + 1)) (2 * B / ε + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set K₀ : ℕ := Nat.ceil (R ^ 2) + 1
  refine ⟨K₀, fun K hK => ?_⟩
  have hK_pos : 0 < K := by omega
  have hM_pos : (0 : ℝ) < (2 * (K : ℝ)) := by positivity
  have hM_ge_one : (1 : ℝ) ≤ 2 * (K : ℝ) := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
    linarith
  have hsqrt_ge_R : R ≤ Real.sqrt (2 * (K : ℝ)) := by
    have h1 : R ^ 2 ≤ (K : ℝ) := by
      have hceil : R ^ 2 ≤ (Nat.ceil (R ^ 2) : ℝ) := Nat.le_ceil _
      have hK' : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hK0' : (Nat.ceil (R ^ 2) : ℝ) ≤ (K₀ : ℝ) := by
        dsimp only [K₀]; push_cast; linarith
      linarith
    have h2 : R ^ 2 ≤ 2 * (K : ℝ) := by linarith
    calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq (le_of_lt hR_pos)).symm
      _ ≤ Real.sqrt (2 * (K : ℝ)) := Real.sqrt_le_sqrt h2
  have hsqrt_pos : 0 < Real.sqrt (2 * (K : ℝ)) := Real.sqrt_pos.mpr hM_pos
  have hsqrt_ge_1 : 1 ≤ Real.sqrt (2 * (K : ℝ)) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (2 * (K : ℝ)) := Real.sqrt_le_sqrt hM_ge_one
  set L : ℕ := Nat.ceil (C * Real.sqrt (2 * (K : ℝ)))
  have hL_ge : C * Real.sqrt (2 * (K : ℝ)) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_le : (L : ℝ) ≤ (C + 1) * Real.sqrt (2 * (K : ℝ)) := by
    have hceil_lt : (L : ℝ) < C * Real.sqrt (2 * (K : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hL1 : 1 ≤ L := by
    have : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (mul_pos hC_pos hsqrt_pos) hL_ge
    exact_mod_cast (show 0 < L by exact_mod_cast this)
  have hLK : L ≤ K := by
    have hR1 : 2 * (C + 1) ≤ Real.sqrt (2 * (K : ℝ)) := le_trans (le_max_left _ _) hsqrt_ge_R
    have hLK_R : (L : ℝ) ≤ (K : ℝ) := by
      have hsq : Real.sqrt (2 * (K : ℝ)) * Real.sqrt (2 * (K : ℝ)) = 2 * (K : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hM_pos)
      nlinarith
    exact_mod_cast hLK_R
  -- Rewrite the denominator `(2 * K) ^ (d + 1/2)` as `(2 * K) ^ d * √(2 * K)`
  have hden_eq : (((2 * (K : ℝ)) ^ ((d : ℝ) + 1 / 2) : ℝ) : ℂ) =
      (((2 * K : ℕ) : ℂ) ^ d * (Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ)) := by
    rw [rpow_nat_add_half (2 * (K : ℝ)) hM_pos d]
    push_cast
    rfl
  have hden_pos : (0 : ℝ) < ((2 * K : ℕ) : ℝ) ^ d * Real.sqrt ((2 * K : ℕ) : ℝ) := by positivity
  have hden_ne : (((2 * K : ℕ) : ℂ) ^ d * (Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (ne_of_gt hden_pos)
  rw [Complex.dist_eq, hden_eq]
  have hsub_div :
      S d (2 * K) / (((2 * K : ℕ) : ℂ) ^ d * (Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ)) -
        (1 / 2 : ℂ) * exp (Real.pi * I / 4) =
      (S d (2 * K) - (1 / 2 : ℂ) * exp (Real.pi * I / 4) *
        (((2 * K : ℕ) : ℂ) ^ d * (Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ))) /
        (((2 * K : ℕ) : ℂ) ^ d * (Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ)) := by
    symm
    rw [sub_div, mul_div_cancel_right₀ _ hden_ne]
  rw [hsub_div, norm_div]
  have hnorm_den : ‖(((2 * K : ℕ) : ℂ) ^ d * (Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ))‖ =
      ((2 * K : ℕ) : ℝ) ^ d * Real.sqrt ((2 * K : ℕ) : ℝ) := by
    rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hnorm_den]
  have herr := error_bound_with_split d K L hd hL1 hLK
  have hMcast : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
  have hdiv_le :
      ‖S d (2 * K) - (1 / 2 : ℂ) * exp (Real.pi * I / 4) *
          (((2 * K : ℕ) : ℂ) ^ d * (Real.sqrt ((2 * K : ℕ) : ℝ) : ℂ))‖ /
        (((2 * K : ℕ) : ℝ) ^ d * Real.sqrt ((2 * K : ℕ) : ℝ)) ≤
      B / Real.sqrt (2 * (K : ℝ)) + (d : ℝ) / C := by
    refine (div_le_div_of_nonneg_right herr (le_of_lt hden_pos)).trans ?_
    rw [hMcast]
    have hMd_pos : (0 : ℝ) < (2 * (K : ℝ)) ^ d := by positivity
    have hMd_eq : (2 * (K : ℝ)) ^ (d - 1) * (2 * (K : ℝ)) = (2 * (K : ℝ)) ^ d := by
      have h1 : (d - 1) + 1 = d := by omega
      rw [← pow_succ, h1]
    have hMd1_eq : (2 * (K : ℝ)) ^ (d + 1) = (2 * (K : ℝ)) ^ d * (2 * (K : ℝ)) := pow_succ _ d
    have hsq : Real.sqrt (2 * (K : ℝ)) * Real.sqrt (2 * (K : ℝ)) = 2 * (K : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hM_pos)
    have hterm1 : ((d : ℝ) + 3) * (2 * (K : ℝ)) ^ d /
        ((2 * (K : ℝ)) ^ d * Real.sqrt (2 * (K : ℝ))) =
        ((d : ℝ) + 3) / Real.sqrt (2 * (K : ℝ)) := by
      field_simp [ne_of_gt hMd_pos, ne_of_gt hsqrt_pos]
    have hterm2 : ((d : ℝ) + 1) * (2 * (K : ℝ)) ^ (d - 1) * (L : ℝ) ^ 2 /
        ((2 * (K : ℝ)) ^ d * Real.sqrt (2 * (K : ℝ))) ≤
        ((d : ℝ) + 1) * (C + 1) ^ 2 / Real.sqrt (2 * (K : ℝ)) := by
      have hLsq : (L : ℝ) ^ 2 ≤ (C + 1) ^ 2 * (2 * (K : ℝ)) := by
        calc (L : ℝ) ^ 2 ≤ ((C + 1) * Real.sqrt (2 * (K : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hL_le 2
          _ = (C + 1) ^ 2 * (Real.sqrt (2 * (K : ℝ)) * Real.sqrt (2 * (K : ℝ))) := by ring
          _ = (C + 1) ^ 2 * (2 * (K : ℝ)) := by rw [hsq]
      calc ((d : ℝ) + 1) * (2 * (K : ℝ)) ^ (d - 1) * (L : ℝ) ^ 2 /
              ((2 * (K : ℝ)) ^ d * Real.sqrt (2 * (K : ℝ)))
          ≤ ((d : ℝ) + 1) * (2 * (K : ℝ)) ^ (d - 1) * ((C + 1) ^ 2 * (2 * (K : ℝ))) /
              ((2 * (K : ℝ)) ^ d * Real.sqrt (2 * (K : ℝ))) := by
            gcongr
        _ = ((d : ℝ) + 1) * (C + 1) ^ 2 * ((2 * (K : ℝ)) ^ (d - 1) * (2 * (K : ℝ))) /
              ((2 * (K : ℝ)) ^ d * Real.sqrt (2 * (K : ℝ))) := by ring
        _ = ((d : ℝ) + 1) * (C + 1) ^ 2 / Real.sqrt (2 * (K : ℝ)) := by
            rw [hMd_eq]
            field_simp [ne_of_gt hMd_pos, ne_of_gt hsqrt_pos]
    have hterm3 : (d : ℝ) * (2 * (K : ℝ)) ^ (d + 1) / (L : ℝ) /
        ((2 * (K : ℝ)) ^ d * Real.sqrt (2 * (K : ℝ))) ≤ (d : ℝ) / C := by
      have hLR_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      have hsimp : (d : ℝ) * (2 * (K : ℝ)) ^ (d + 1) / (L : ℝ) /
          ((2 * (K : ℝ)) ^ d * Real.sqrt (2 * (K : ℝ))) =
          (d : ℝ) * Real.sqrt (2 * (K : ℝ)) / (L : ℝ) := by
        calc (d : ℝ) * (2 * (K : ℝ)) ^ (d + 1) / (L : ℝ) /
              ((2 * (K : ℝ)) ^ d * Real.sqrt (2 * (K : ℝ)))
            = (d : ℝ) * ((2 * (K : ℝ)) ^ d * (Real.sqrt (2 * (K : ℝ)) * Real.sqrt (2 * (K : ℝ)))) / (L : ℝ) /
              ((2 * (K : ℝ)) ^ d * Real.sqrt (2 * (K : ℝ))) := by rw [hMd1_eq, hsq]
          _ = (d : ℝ) * Real.sqrt (2 * (K : ℝ)) / (L : ℝ) := by
              field_simp [ne_of_gt hMd_pos, ne_of_gt hsqrt_pos, ne_of_gt hLR_pos]
      rw [hsimp, div_le_div_iff₀ hLR_pos hC_pos]
      have := mul_le_mul_of_nonneg_left hL_ge (show (0 : ℝ) ≤ (d : ℝ) by positivity)
      linarith
    rw [add_div, add_div, hterm1]
    have hB_def : B / Real.sqrt (2 * (K : ℝ)) =
        ((d : ℝ) + 3) / Real.sqrt (2 * (K : ℝ)) +
        ((d : ℝ) + 1) * (C + 1) ^ 2 / Real.sqrt (2 * (K : ℝ)) := by
      dsimp only [B]
      ring
    linarith
  refine lt_of_le_of_lt hdiv_le ?_
  have h1 : B / Real.sqrt (2 * (K : ℝ)) < ε / 2 := by
    have hR2 : 2 * B / ε + 1 ≤ Real.sqrt (2 * (K : ℝ)) := le_trans (le_max_right _ _) hsqrt_ge_R
    have hgt : 2 * B / ε < Real.sqrt (2 * (K : ℝ)) := by linarith
    rw [div_lt_iff₀ hsqrt_pos]
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  have h2 : (d : ℝ) / C < ε / 4 := by
    rw [div_lt_div_iff₀ hC_pos (by norm_num)]
    have hC_gt : 4 * (d : ℝ) / ε < C := by dsimp only [C]; linarith
    have := (div_lt_iff₀ hε).mp hC_gt
    linarith
  linarith

end OMA.P_mo_404475_c3

theorem OMA.solution : type_of% @OMA.S_mo_404475_c3.main :=
  ⟨OMA.P_mo_404475_c3.S_zero_eq, OMA.P_mo_404475_c3.tendsto_S_div_rpow⟩
