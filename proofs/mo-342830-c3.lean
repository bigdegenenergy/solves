import OMAStatements.S_mo_342830_c3

/-!
Proof of `OMA.S_mo_342830_c3.main` (MathOverflow 342830).

* Part 1 (Question 1): uses the cotangent series representation at `i * x` to expand
  `1 / (exp (2 * π * x) - 1)` and `1 / (exp ((2 * j + 1) * π) + 1)` into reciprocal-square
  series, evaluates the resulting symmetric double sums via the algebraic identity for
  `(a^(2*m + 1) + b^(2*m + 1)) / (a + b)`, and converts even zeta values to Bernoulli numbers
  using `riemannZeta_two_mul_nat`.
* Part 2 (Question 2): reuses the Eisenstein series modularity argument from `mo-342830-c2`
  at `z = -1 + i` and rewrites the Lambert terms directly in terms of `seriesTerm`.
-/

namespace OMA.P_mo_342830_c3

open Complex ModularForm EisensteinSeries UpperHalfPlane ModularGroup
  SlashInvariantForm CongruenceSubgroup MatrixGroups OMA.S_mo_342830_c3
open scoped Real ArithmeticFunction.sigma

/-! Part 2 helpers (adapted from `mo-342830-c2`) -/

private noncomputable def lambert (p : ℕ) (q : ℂ) (k : ℕ+) : ℂ :=
  (k : ℕ) ^ p * q ^ (k : ℕ) / (1 - q ^ (k : ℕ))

private lemma lsum (p : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (lambert p q) (∑' k : ℕ+, σ p k * q ^ (k : ℕ)) := by
  rw [← tsum_pow_div_one_sub_eq_tsum_sigma hq p]
  apply Summable.hasSum
  apply (summable_prod_mul_pow p hq).prod_symm.prod.congr
  intro k
  have h : ‖q ^ (k : ℕ)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (NeZero.ne _)
  simp only [lambert, div_eq_mul_inv, ← tsum_geometric_of_norm_lt_one h,
    ← tsum_mul_left, mul_assoc, ← _root_.pow_succ',
    ← tsum_pnat_eq_tsum_succ (f := fun m ↦ (k : ℕ) ^ p * (q ^ (k : ℕ)) ^ m)]
  exact tsum_congr fun j ↦ by simp [mul_comm j.val k.val, pow_mul]

private lemma transE {k : ℕ} (hk : 3 ≤ k) (z : ℍ) :
    E hk (S • z) = (z : ℂ) ^ k * E hk z := by
  have : SlashInvariantFormClass (ModularForm 𝒮ℒ k) Γ(1) k :=
    Gamma_one_coe_eq_SL ▸ (inferInstance : SlashInvariantFormClass (ModularForm 𝒮ℒ k) 𝒮ℒ k)
  simpa only [denom_S, zpow_natCast] using slash_action_eqn_SL'' (E hk) (mem_Gamma_one S) z

private lemma solveCoeff (a b d x y : ℂ) (ha : a ≠ 1) (hd : d ≠ 0)
    (h : 1 - 2 * d / b * x = a * (1 - 2 * d / b * y)) :
    x - a * y = (a - 1) * (-1 * b / d) / 2 := by
  have hb : b ≠ 0 := by
    intro e
    subst b
    simp at h
    exact ha h.symm
  field_simp at h ⊢
  linear_combination -h

private lemma part2_lambert (n : ℕ) :
    let a := (-4 : ℂ) ^ (n + 1)
    HasSum (fun k : ℕ+ =>
      lambert (4 * n + 3) (-Complex.exp (-Real.pi)) k -
      a * lambert (4 * n + 3) (Complex.exp (-2 * Real.pi)) k)
      ((a - 1) * riemannZeta (-((4 * n + 3 : ℕ) : ℂ)) / 2) := by
  dsimp only
  let z : ℍ := ⟨-1 + Complex.I, by simp⟩
  let p := 4 * n + 3
  let k := p + 1
  let a := (-4 : ℂ) ^ (n + 1)
  have hk : 3 ≤ k := by unfold k p; omega
  have he : Even k := ⟨2 * n + 2, by unfold k p; omega⟩
  have ha : a ≠ 1 := by
    intro e
    have h := congrArg norm e
    simp [a, norm_pow] at h
    exact (ne_of_gt (one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) (Nat.succ_ne_zero n))) h
  have hz : (z : ℂ) ^ k = a := by
    rw [show k = 4 * (n + 1) by unfold k p; omega, pow_mul]
    change ((-1 + Complex.I) ^ 4) ^ (n + 1) = a
    have h : (-1 + Complex.I) ^ 4 = -4 := by
      rw [show (-1 + Complex.I) ^ 4 = ((-1 + Complex.I) ^ 2) ^ 2 by ring]
      have hs : (-1 + Complex.I) ^ 2 = -2 * Complex.I := by linear_combination Complex.I_sq
      rw [hs, mul_pow, Complex.I_sq]; norm_num
    rw [h]
  have hq : cexp (2 * π * Complex.I * z) = cexp (-2 * π) := by
    change cexp (2 * π * Complex.I * (-1 + Complex.I)) = _
    rw [show 2 * (π : ℂ) * Complex.I * (-1 + Complex.I) =
        -2 * π + -(2 * π * Complex.I) by linear_combination 2 * (π : ℂ) * Complex.I_sq,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  have hs : cexp (2 * π * Complex.I * ↑(S • z)) = -cexp (-π) := by
    rw [modular_S_smul]
    change cexp (2 * π * Complex.I * (-(-1 + Complex.I))⁻¹) = _
    have hi : (-(-1 + Complex.I))⁻¹ = (1 + Complex.I) / 2 := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination -Complex.I_sq / 2
    rw [hi, show 2 * (π : ℂ) * Complex.I * ((1 + Complex.I) / 2) =
        -(π : ℂ) + π * Complex.I by linear_combination (π : ℂ) * Complex.I_sq,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have h := transE hk z
  rw [hz, q_expansion_bernoulli hk he, q_expansion_bernoulli hk he] at h
  simp only [zpow_natCast, show k - 1 = p by simp [k]] at h
  have t := solveCoeff a (bernoulli k) k _ _ ha (by exact_mod_cast (show k ≠ 0 by omega)) h
  have s := (lsum p (norm_exp_two_pi_I_lt_one (S • z))).sub
    ((lsum p (norm_exp_two_pi_I_lt_one z)).mul_left a)
  rw [t] at s
  simp only [hs, hq] at s
  have ho : Odd p := ⟨2 * n + 1, by unfold p; omega⟩
  rw [riemannZeta_neg_nat_eq_bernoulli, ho.neg_one_pow]
  simpa only [k, Nat.cast_add, Nat.cast_one, p, a, ofReal_neg] using s

private lemma neg_lambert_neg_exp (p : ℕ) (k : ℕ+) :
    -lambert p (-Complex.exp (-Real.pi)) k = (seriesTerm (p : ℤ) k : ℂ) := by
  unfold lambert seriesTerm
  have hE : Complex.exp ((k : ℕ) * (Real.pi : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hq : (-Complex.exp (-(Real.pi : ℂ))) ^ (k : ℕ) =
      (-1 : ℂ) ^ (k : ℕ) * (Complex.exp ((k : ℕ) * (Real.pi : ℂ)))⁻¹ := by
    rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
    rw [show ((k : ℕ) : ℂ) * -(Real.pi : ℂ) = -(((k : ℕ) : ℂ) * (Real.pi : ℂ)) by ring]
    rw [Complex.exp_neg]
  have hpos : (1 : ℝ) < Real.exp ((k : ℕ) * Real.pi) :=
    Real.one_lt_exp_iff.mpr (mul_pos (Nat.cast_pos.mpr k.pos) Real.pi_pos)
  have hdenR : Real.exp ((k : ℕ) * Real.pi) - (-1 : ℝ) ^ (k : ℕ) ≠ 0 := by
    have hle : (-1 : ℝ) ^ (k : ℕ) ≤ 1 := by
      rcases Nat.even_or_odd k with hk | hk
      · rw [hk.neg_one_pow]
      · rw [hk.neg_one_pow]; norm_num
    linarith
  have hdenC : Complex.exp ((k : ℕ) * (Real.pi : ℂ)) - (-1 : ℂ) ^ (k : ℕ) ≠ 0 := by
    have hcast : Complex.exp ((k : ℕ) * (Real.pi : ℂ)) - (-1 : ℂ) ^ (k : ℕ) =
        ((Real.exp ((k : ℕ) * Real.pi) - (-1 : ℝ) ^ (k : ℕ) : ℝ) : ℂ) := by
      push_cast [Complex.ofReal_exp]; rfl
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hdenR
  have h1q : 1 - (-Complex.exp (-(Real.pi : ℂ))) ^ (k : ℕ) ≠ 0 := by
    rw [hq]
    intro h0
    apply hdenC
    have h2 := congrArg (· * Complex.exp ((k : ℕ) * (Real.pi : ℂ))) h0
    simp only [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hE, mul_one, zero_mul] at h2
    exact h2
  rw [zpow_natCast]
  push_cast [Complex.ofReal_exp]
  rw [hq]
  rw [hq] at h1q
  field_simp [hE, hdenC, h1q]
  rw [pow_succ]
  ring

private lemma lambert_exp_two_pi (p : ℕ) (k : ℕ+) :
    lambert p (Complex.exp (-2 * Real.pi)) k =
      ((((k : ℕ) : ℝ) ^ p / (Real.exp (2 * (k : ℕ) * Real.pi) - 1) : ℝ) : ℂ) := by
  unfold lambert
  have hE : Complex.exp (2 * (k : ℕ) * (Real.pi : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hq : (Complex.exp (-2 * (Real.pi : ℂ))) ^ (k : ℕ) =
      (Complex.exp (2 * (k : ℕ) * (Real.pi : ℂ)))⁻¹ := by
    rw [← Complex.exp_nat_mul]
    rw [show ((k : ℕ) : ℂ) * (-2 * (Real.pi : ℂ)) = -(2 * ((k : ℕ) : ℂ) * (Real.pi : ℂ)) by ring]
    rw [Complex.exp_neg]
  have hpos : (1 : ℝ) < Real.exp (2 * (k : ℕ) * Real.pi) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  have hdenC : Complex.exp (2 * (k : ℕ) * (Real.pi : ℂ)) - 1 ≠ 0 := by
    have hcast : Complex.exp (2 * (k : ℕ) * (Real.pi : ℂ)) - 1 =
        ((Real.exp (2 * (k : ℕ) * Real.pi) - 1 : ℝ) : ℂ) := by
      push_cast [Complex.ofReal_exp]; rfl
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have h1q : 1 - (Complex.exp (-2 * (Real.pi : ℂ))) ^ (k : ℕ) ≠ 0 := by
    rw [hq]
    intro h0
    apply hdenC
    have h2 := congrArg (· * Complex.exp (2 * (k : ℕ) * (Real.pi : ℂ))) h0
    simp only [sub_mul, one_mul, inv_mul_cancel₀ hE, zero_mul] at h2
    exact h2
  push_cast [Complex.ofReal_exp]
  rw [hq]
  rw [hq] at h1q
  field_simp [hE, hdenC, h1q]

private lemma part2 (n : ℕ) :
    HasSum (fun k : ℕ+ =>
      ((seriesTerm (4 * (n : ℤ) + 3) k +
        (-4 : ℝ) ^ (n + 1) * ((k : ℕ) : ℝ) ^ (4 * n + 3) /
          (Real.exp (2 * (k : ℕ) * Real.pi) - 1) : ℝ) : ℂ))
      ((1 - (-4 : ℂ) ^ (n + 1)) * riemannZeta (-((4 * n + 3 : ℕ) : ℂ)) / 2) := by
  have h := (part2_lambert n).neg
  have hrhs : -(((-4 : ℂ) ^ (n + 1) - 1) * riemannZeta (-((4 * n + 3 : ℕ) : ℂ)) / 2) =
      (1 - (-4 : ℂ) ^ (n + 1)) * riemannZeta (-((4 * n + 3 : ℕ) : ℂ)) / 2 := by ring
  rw [hrhs] at h
  refine h.congr_fun fun k => ?_
  have hp : (4 * (n : ℤ) + 3) = ((4 * n + 3 : ℕ) : ℤ) := by omega
  rw [hp]
  have h1 := neg_lambert_neg_exp (4 * n + 3) k
  have h2 := lambert_exp_two_pi (4 * n + 3) k
  rw [Complex.ofReal_add, mul_div_assoc, Complex.ofReal_mul, ← h1, ← h2]
  push_cast
  ring

/-! Part 1 helpers -/

private lemma summable_one_div_pnat_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n : ℕ+ => (1 : ℝ) / ((n : ℕ) : ℝ) ^ k) := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ k) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  exact hnat.subtype _

private lemma summable_one_div_odd_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun j : ℕ => (1 : ℝ) / (2 * (j : ℝ) + 1) ^ k) := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ k) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hcomp : Summable (fun j : ℕ => (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ k) :=
    hnat.comp_injective (fun a b hab => by omega)
  exact hcomp.congr fun j => by push_cast; rfl

private lemma summable_div_sq_add_pnat (x : ℝ) :
    Summable (fun n : ℕ+ => x / (x ^ 2 + ((n : ℕ) : ℝ) ^ 2)) := by
  have h0 : Summable (fun n : ℕ+ => (1 : ℝ) / ((n : ℕ) : ℝ) ^ 2) :=
    summable_one_div_pnat_pow (by omega)
  refine Summable.of_norm_bounded (g := fun n : ℕ+ => |x| * ((1 : ℝ) / ((n : ℕ) : ℝ) ^ 2))
    (h0.mul_left |x|) fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < x ^ 2 + ((n : ℕ) : ℝ) ^ 2)]
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left (abs_nonneg x) (by positivity)
    (le_add_of_nonneg_left (sq_nonneg x))

private def pnatSumEquiv : ℕ+ ⊕ ℕ ≃ ℕ+ where
  toFun
    | Sum.inl n => ⟨2 * (n : ℕ), Nat.mul_pos (by norm_num) n.pos⟩
    | Sum.inr j => ⟨2 * j + 1, Nat.succ_pos _⟩
  invFun k :=
    if h : (k : ℕ) % 2 = 0 then
      Sum.inl ⟨(k : ℕ) / 2, by have := k.pos; omega⟩
    else
      Sum.inr ((k : ℕ) / 2)
  left_inv x := by
    cases x with
    | inl n =>
      dsimp only
      split_ifs with h
      · congr 1
        apply Subtype.ext
        change 2 * (n : ℕ) / 2 = (n : ℕ)
        omega
      · exfalso
        change ¬ 2 * (n : ℕ) % 2 = 0 at h
        omega
    | inr j =>
      dsimp only
      split_ifs with h
      · exfalso
        change (2 * j + 1) % 2 = 0 at h
        omega
      · congr 1
        change (2 * j + 1) / 2 = j
        omega
  right_inv k := by
    dsimp only
    split_ifs with h
    · apply Subtype.ext; change 2 * ((k : ℕ) / 2) = (k : ℕ); omega
    · apply Subtype.ext; change 2 * ((k : ℕ) / 2) + 1 = (k : ℕ); omega

private lemma tsum_pnat_eq_even_add_odd {f : ℕ+ → ℝ} (hf : Summable f) :
    ∑' k : ℕ+, f k =
      (∑' n : ℕ+, f ⟨2 * (n : ℕ), Nat.mul_pos (by norm_num) n.pos⟩) +
      (∑' j : ℕ, f ⟨2 * j + 1, Nat.succ_pos _⟩) := by
  have h1 : ∑' k : ℕ+, f k = ∑' x : ℕ+ ⊕ ℕ, f (pnatSumEquiv x) :=
    (pnatSumEquiv.tsum_eq f).symm
  have hcomp : Summable (f ∘ pnatSumEquiv) := hf.comp_injective pnatSumEquiv.injective
  have hl : Summable ((f ∘ pnatSumEquiv) ∘ Sum.inl) := hcomp.comp_injective Sum.inl_injective
  have hr : Summable ((f ∘ pnatSumEquiv) ∘ Sum.inr) := hcomp.comp_injective Sum.inr_injective
  rw [h1]
  exact Summable.tsum_sum (f := f ∘ pnatSumEquiv) hl hr

private lemma inv_exp_two_pi_sub_one {x : ℝ} (hx : 0 < x) :
    1 / (Real.exp (2 * Real.pi * x) - 1) =
      1 / (2 * Real.pi * x) - 1 / 2 +
        (1 / Real.pi) * ∑' n : ℕ+, x / (x ^ 2 + ((n : ℕ) : ℝ) ^ 2) := by
  let z : ℂ := Complex.I * (x : ℂ)
  have hz : z ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have him := congrArg Complex.im hn
    simp [z] at him
    linarith
  have hcot := cot_series_rep hz
  have hratio := Complex.cot_pi_eq_exp_ratio z
  let E : ℝ := Real.exp (2 * Real.pi * x)
  have hE1 : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  have hE0 : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hEsub : (E : ℂ) - 1 ≠ 0 := by
    have hcast : (E : ℂ) - 1 = ((E - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) = (E : ℂ)⁻¹ := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * z = -((2 * Real.pi * x : ℝ) : ℂ) := by
      simp only [z]
      push_cast
      linear_combination 2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I_sq
    rw [h1, Complex.exp_neg, ← Complex.ofReal_exp]
  have h1E : 1 - (E : ℂ)⁻¹ ≠ 0 := by
    intro h0
    apply hEsub
    have h2 := congrArg (· * (E : ℂ)) h0
    simp only [sub_mul, one_mul, inv_mul_cancel₀ hE0, zero_mul] at h2
    exact h2
  have hlhs : Complex.I * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z)) =
      ((Real.pi * (1 + 2 / (E - 1)) : ℝ) : ℂ) := by
    rw [hratio, hexp]
    push_cast
    field_simp [Complex.I_ne_zero, hE0, hEsub, h1E]
    ring
  have hterm : ∀ n : ℕ+, Complex.I * (1 / (z - ((n : ℕ) : ℂ)) + 1 / (z + ((n : ℕ) : ℂ))) =
      ((2 * x / (x ^ 2 + ((n : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) := by
    intro n
    have hzn1 : z - ((n : ℕ) : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp [z] at him
      linarith
    have hzn2 : z + ((n : ℕ) : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp [z] at him
      linarith
    have hden : ((x ^ 2 + ((n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast at hden ⊢
    field_simp [hzn1, hzn2, hden]
    simp only [z]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hrhs_tsum : Complex.I * ∑' n : ℕ+, (1 / (z - ((n : ℕ) : ℂ)) + 1 / (z + ((n : ℕ) : ℂ))) =
      ((∑' n : ℕ+, (2 * x / (x ^ 2 + ((n : ℕ) : ℝ) ^ 2)) : ℝ) : ℂ) := by
    rw [← tsum_mul_left, tsum_congr hterm, Complex.ofReal_tsum]
  have hIz : Complex.I * (1 / z) = ((1 / x : ℝ) : ℂ) := by
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    simp only [z]
    push_cast
    field_simp [Complex.I_ne_zero, hxC]
  have hIeq := congrArg (Complex.I * ·) hcot
  rw [mul_add, hlhs, hIz, hrhs_tsum] at hIeq
  have hreal : Real.pi * (1 + 2 / (E - 1)) =
      1 / x + ∑' n : ℕ+, (2 * x / (x ^ 2 + ((n : ℕ) : ℝ) ^ 2)) := by
    exact Complex.ofReal_inj.mp (by rw [Complex.ofReal_add]; exact hIeq)
  have h2 : ∑' n : ℕ+, (2 * x / (x ^ 2 + ((n : ℕ) : ℝ) ^ 2)) =
      2 * ∑' n : ℕ+, (x / (x ^ 2 + ((n : ℕ) : ℝ) ^ 2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    ring
  rw [h2] at hreal
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hx0 : x ≠ 0 := by linarith
  have hEsubR : E - 1 ≠ 0 := by linarith
  change 1 / (E - 1) = _
  field_simp [hpi, hx0, hEsubR] at hreal ⊢
  linarith

private lemma inv_exp_odd_pi_add_one (j : ℕ) :
    1 / (Real.exp (((2 * j + 1 : ℕ) : ℝ) * Real.pi) + 1) =
      1 / 2 - (2 / Real.pi) *
        ∑' k : ℕ, ((2 * j + 1 : ℕ) : ℝ) /
          (((2 * j + 1 : ℕ) : ℝ) ^ 2 + ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
  let a : ℝ := ((2 * j + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsplit : 1 / (Real.exp (a * Real.pi) + 1) =
      1 / (Real.exp (a * Real.pi) - 1) - 2 / (Real.exp (2 * (a * Real.pi)) - 1) := by
    have hE1 : 1 < Real.exp (a * Real.pi) := Real.one_lt_exp_iff.mpr (by positivity)
    have hE2 : Real.exp (2 * (a * Real.pi)) = (Real.exp (a * Real.pi)) ^ 2 := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hE2]
    have hd1 : Real.exp (a * Real.pi) + 1 ≠ 0 := by linarith
    have hd2 : Real.exp (a * Real.pi) - 1 ≠ 0 := by linarith
    have hd3 : (Real.exp (a * Real.pi)) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hd1, hd2, hd3]
    ring
  have h1 := inv_exp_two_pi_sub_one (x := a / 2) (by positivity)
  have h2 := inv_exp_two_pi_sub_one (x := a) ha
  rw [show 2 * Real.pi * (a / 2) = a * Real.pi by ring] at h1
  rw [show 2 * Real.pi * a = 2 * (a * Real.pi) by ring] at h2
  have hs1 : ∑' n : ℕ+, (a / 2) / ((a / 2) ^ 2 + ((n : ℕ) : ℝ) ^ 2) =
      2 * a * ∑' n : ℕ+, 1 / (a ^ 2 + (2 * ((n : ℕ) : ℝ)) ^ 2) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hd1 : (a / 2) ^ 2 + ((n : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
    have hd2 : a ^ 2 + (2 * ((n : ℕ) : ℝ)) ^ 2 ≠ 0 := by positivity
    field_simp [hd1, hd2]
  have hs2 : ∑' n : ℕ+, a / (a ^ 2 + ((n : ℕ) : ℝ) ^ 2) =
      a * ∑' n : ℕ+, 1 / (a ^ 2 + ((n : ℕ) : ℝ) ^ 2) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    ring
  have hf_sum : Summable (fun n : ℕ+ => (1 : ℝ) / (a ^ 2 + ((n : ℕ) : ℝ) ^ 2)) := by
    have h0 : Summable (fun n : ℕ+ => (1 : ℝ) / ((n : ℕ) : ℝ) ^ 2) :=
      summable_one_div_pnat_pow (by omega)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h0
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (le_add_of_nonneg_left (sq_nonneg a))
  have heven_odd := tsum_pnat_eq_even_add_odd hf_sum
  simp only [PNat.mk_coe] at heven_odd
  have heven_eq : ∑' n : ℕ+, (1 : ℝ) / (a ^ 2 + ((2 * (n : ℕ) : ℕ) : ℝ) ^ 2) =
      ∑' n : ℕ+, 1 / (a ^ 2 + (2 * ((n : ℕ) : ℝ)) ^ 2) :=
    tsum_congr fun n => by push_cast; rfl
  rw [heven_eq] at heven_odd
  have hsub : ∑' n : ℕ+, 1 / (a ^ 2 + (2 * ((n : ℕ) : ℝ)) ^ 2) -
      ∑' n : ℕ+, 1 / (a ^ 2 + ((n : ℕ) : ℝ) ^ 2) =
      -∑' k : ℕ, 1 / (a ^ 2 + ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
    linarith
  have hgoal_sum : ∑' k : ℕ, a / (a ^ 2 + ((2 * k + 1 : ℕ) : ℝ) ^ 2) =
      a * ∑' k : ℕ, 1 / (a ^ 2 + ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    ring
  change 1 / (Real.exp (a * Real.pi) + 1) =
    1 / 2 - (2 / Real.pi) * ∑' k : ℕ, a / (a ^ 2 + ((2 * k + 1 : ℕ) : ℝ) ^ 2)
  rw [hsplit, show 2 / (Real.exp (2 * (a * Real.pi)) - 1) =
      2 * (1 / (Real.exp (2 * (a * Real.pi)) - 1)) by ring, h1, h2, hs1, hs2, hgoal_sum]
  have ha0 : a ≠ 0 := by linarith
  have hden1 : a * Real.pi ≠ 0 := mul_ne_zero ha0 hpi
  have hden2 : 2 * (a * Real.pi) ≠ 0 := mul_ne_zero (by norm_num) hden1
  have hcancel : 1 / (a * Real.pi) - 2 * (1 / (2 * (a * Real.pi))) = 0 := by
    field_simp [hden1, hden2]
    ring
  linear_combination hcancel + (2 * a / Real.pi) * hsub

private lemma add_mul_alternating_sum (a b : ℝ) (m : ℕ) :
    (a + b) * ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r * a ^ (2 * m - r) * b ^ r =
      a ^ (2 * m + 1) + b ^ (2 * m + 1) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hhead : ∑ r ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ r * a ^ (2 * (m + 1) - r) * b ^ r =
        a ^ 2 * ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r * a ^ (2 * m - r) * b ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [show 2 * (m + 1) - r = (2 * m - r) + 2 by omega, pow_add]
      ring
    rw [hhead]
    have he1 : 2 * (m + 1) - (2 * m + 1) = 1 := by omega
    have he2 : 2 * (m + 1) - (2 * m + 1 + 1) = 0 := by omega
    rw [he1, he2, pow_one, pow_zero, mul_one]
    have hs1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    have hs2 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
    rw [hs1, hs2]
    calc
      (a + b) * (a ^ 2 * (∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r * a ^ (2 * m - r) * b ^ r) +
          -1 * a * b ^ (2 * m + 1) + 1 * b ^ (2 * m + 1 + 1))
        = a ^ 2 * ((a + b) * ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r * a ^ (2 * m - r) * b ^ r) +
          (a + b) * (-a * b ^ (2 * m + 1) + b ^ (2 * m + 2)) := by ring
      _ = a ^ 2 * (a ^ (2 * m + 1) + b ^ (2 * m + 1)) +
          (a + b) * (-a * b ^ (2 * m + 1) + b ^ (2 * m + 2)) := by rw [ih]
      _ = a ^ (2 * m + 1 + 1 + 1) + b ^ (2 * m + 1 + 1 + 1) := by ring

private lemma inv_pow_mul_add_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    1 / (a ^ (2 * m + 1) * (a + b)) + 1 / (b ^ (2 * m + 1) * (a + b)) =
      ∑ r ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ r * (1 / a ^ (r + 1)) * (1 / b ^ (2 * m + 1 - r)) := by
  have hmul : a ^ (2 * m + 1) * b ^ (2 * m + 1) * (a + b) ≠ 0 := by positivity
  apply mul_left_cancel₀ hmul
  have hlhs : (a ^ (2 * m + 1) * b ^ (2 * m + 1) * (a + b)) *
      (1 / (a ^ (2 * m + 1) * (a + b)) + 1 / (b ^ (2 * m + 1) * (a + b))) =
      a ^ (2 * m + 1) + b ^ (2 * m + 1) := by
    have ha0 : a ^ (2 * m + 1) ≠ 0 := by positivity
    have hb0 : b ^ (2 * m + 1) ≠ 0 := by positivity
    have hab : a + b ≠ 0 := by positivity
    field_simp [ha0, hb0, hab]
    ring
  have hrhs : (a ^ (2 * m + 1) * b ^ (2 * m + 1) * (a + b)) *
      ∑ r ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ r * (1 / a ^ (r + 1)) * (1 / b ^ (2 * m + 1 - r)) =
      (a + b) * ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r * a ^ (2 * m - r) * b ^ r := by
    rw [mul_comm (a ^ (2 * m + 1) * b ^ (2 * m + 1)) (a + b), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have ha1 : a ^ (2 * m + 1) = a ^ (r + 1) * a ^ (2 * m - r) := by
      rw [← pow_add, show (r + 1) + (2 * m - r) = 2 * m + 1 by omega]
    have hb1 : b ^ (2 * m + 1) = b ^ (2 * m + 1 - r) * b ^ r := by
      rw [← pow_add, show (2 * m + 1 - r) + r = 2 * m + 1 by omega]
    have ha0 : a ^ (r + 1) ≠ 0 := by positivity
    have hb0 : b ^ (2 * m + 1 - r) ≠ 0 := by positivity
    rw [ha1, hb1]
    field_simp [ha0, hb0]
  rw [hlhs, hrhs, add_mul_alternating_sum]

private lemma summable_inv_pow_of_ge_one {ι : Type*} {f : ι → ℝ}
    (hf1 : ∀ i, 1 ≤ f i) (hsum : Summable (fun i => 1 / (f i) ^ 2)) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun i => 1 / (f i) ^ k) := by
  refine Summable.of_nonneg_of_le (fun i => by have := hf1 i; positivity) (fun i => ?_) hsum
  have h1 := hf1 i
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ h1 hk)

private lemma summable_prod_mul_nonneg {ι : Type*} {u v : ι → ℝ}
    (hu : Summable u) (hv : Summable v) (hu0 : ∀ i, 0 ≤ u i) (hv0 : ∀ i, 0 ≤ v i) :
    Summable (fun p : ι × ι => u p.1 * v p.2) :=
  Summable.mul_of_nonneg hu hv hu0 hv0

private lemma double_sum_symm {ι : Type} {f : ι → ℝ}
    (hf1 : ∀ i, 1 ≤ f i) (hsum2 : Summable (fun i => 1 / (f i) ^ 2)) (m : ℕ) :
    ∑' i : ι, ∑' j : ι, 1 / ((f i) ^ (4 * m + 2) * ((f i) ^ 2 + (f j) ^ 2)) =
      (1 / 2) * ∑ r ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ r * (∑' i : ι, 1 / (f i) ^ (2 * r + 2)) *
          (∑' j : ι, 1 / (f j) ^ (4 * m + 2 - 2 * r)) := by
  let g : ι × ι → ℝ := fun p =>
    1 / ((f p.1) ^ (4 * m + 2) * ((f p.1) ^ 2 + (f p.2) ^ 2))
  have hprod2 := summable_prod_mul_nonneg hsum2 hsum2
    (fun i => by have := hf1 i; positivity) (fun i => by have := hf1 i; positivity)
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le (fun p => by have := hf1 p.1; have := hf1 p.2; positivity)
      (fun p => ?_) hprod2
    dsimp [g]
    have h1 := hf1 p.1
    have h2 := hf1 p.2
    rw [one_div_mul_one_div]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hp1 : (f p.1) ^ 2 ≤ (f p.1) ^ (4 * m + 2) := pow_le_pow_right₀ h1 (by omega)
    have hp2 : (f p.2) ^ 2 ≤ (f p.1) ^ 2 + (f p.2) ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    exact mul_le_mul hp1 hp2 (by positivity) (by positivity)
  have hg_swap : Summable (fun p : ι × ι => g p.swap) :=
    hg_sum.comp_injective Prod.swap_injective
  have hswap_eq : ∑' p : ι × ι, g p.swap = ∑' p : ι × ι, g p :=
    (Equiv.prodComm ι ι).tsum_eq g
  have hterm_sum : ∀ r ∈ Finset.range (2 * m + 1),
      Summable (fun p : ι × ι =>
        (-1 : ℝ) ^ r * (1 / (f p.1) ^ (2 * r + 2)) * (1 / (f p.2) ^ (4 * m + 2 - 2 * r))) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hu := summable_inv_pow_of_ge_one hf1 hsum2 (k := 2 * r + 2) (by omega)
    have hv := summable_inv_pow_of_ge_one hf1 hsum2 (k := 4 * m + 2 - 2 * r) (by omega)
    have hp := summable_prod_mul_nonneg hu hv
      (fun i => by have := hf1 i; positivity) (fun i => by have := hf1 i; positivity)
    exact (hp.mul_left ((-1 : ℝ) ^ r)).congr fun p => by ring
  have hpoint : ∀ p : ι × ι, g p + g p.swap =
      ∑ r ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ r * (1 / (f p.1) ^ (2 * r + 2)) * (1 / (f p.2) ^ (4 * m + 2 - 2 * r)) := by
    intro p
    have ha : 0 < (f p.1) ^ 2 := by have := hf1 p.1; positivity
    have hb : 0 < (f p.2) ^ 2 := by have := hf1 p.2; positivity
    have hsym := inv_pow_mul_add_symm ha hb m
    have h1 : g p = 1 / (((f p.1) ^ 2) ^ (2 * m + 1) * ((f p.1) ^ 2 + (f p.2) ^ 2)) := by
      dsimp [g]; rw [← pow_mul, show 2 * (2 * m + 1) = 4 * m + 2 by omega]
    have h2 : g p.swap = 1 / (((f p.2) ^ 2) ^ (2 * m + 1) * ((f p.1) ^ 2 + (f p.2) ^ 2)) := by
      dsimp [g]; rw [← pow_mul, show 2 * (2 * m + 1) = 4 * m + 2 by omega, add_comm ((f p.2) ^ 2)]
    rw [h1, h2, hsym]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [← pow_mul, ← pow_mul, show 2 * (r + 1) = 2 * r + 2 by omega,
      show 2 * (2 * m + 1 - r) = 4 * m + 2 - 2 * r by omega]
  have h2g : 2 * (∑' p : ι × ι, g p) =
      ∑ r ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ r * (∑' i : ι, 1 / (f i) ^ (2 * r + 2)) *
          (∑' j : ι, 1 / (f j) ^ (4 * m + 2 - 2 * r)) := by
    calc
      2 * (∑' p : ι × ι, g p)
        = (∑' p : ι × ι, g p) + ∑' p : ι × ι, g p.swap := by rw [hswap_eq]; ring
      _ = ∑' p : ι × ι, (g p + g p.swap) := (hg_sum.tsum_add hg_swap).symm
      _ = ∑' p : ι × ι, ∑ r ∈ Finset.range (2 * m + 1),
            (-1 : ℝ) ^ r * (1 / (f p.1) ^ (2 * r + 2)) * (1 / (f p.2) ^ (4 * m + 2 - 2 * r)) :=
          tsum_congr hpoint
      _ = ∑ r ∈ Finset.range (2 * m + 1), ∑' p : ι × ι,
            (-1 : ℝ) ^ r * (1 / (f p.1) ^ (2 * r + 2)) * (1 / (f p.2) ^ (4 * m + 2 - 2 * r)) :=
          Summable.tsum_finsetSum hterm_sum
      _ = ∑ r ∈ Finset.range (2 * m + 1),
            (-1 : ℝ) ^ r * (∑' i : ι, 1 / (f i) ^ (2 * r + 2)) *
              (∑' j : ι, 1 / (f j) ^ (4 * m + 2 - 2 * r)) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.mem_range] at hr
          have hu := summable_inv_pow_of_ge_one hf1 hsum2 (k := 2 * r + 2) (by omega)
          have hv := summable_inv_pow_of_ge_one hf1 hsum2 (k := 4 * m + 2 - 2 * r) (by omega)
          have hp := summable_prod_mul_nonneg hu hv
            (fun i => by have := hf1 i; positivity) (fun i => by have := hf1 i; positivity)
          rw [show (fun p : ι × ι => (-1 : ℝ) ^ r * (1 / (f p.1) ^ (2 * r + 2)) *
                (1 / (f p.2) ^ (4 * m + 2 - 2 * r))) =
              fun p : ι × ι => (-1 : ℝ) ^ r * ((1 / (f p.1) ^ (2 * r + 2)) *
                (1 / (f p.2) ^ (4 * m + 2 - 2 * r))) by ext p; ring]
          rw [tsum_mul_left, ← hu.tsum_mul_tsum hv hp, mul_assoc]
  rw [← hg_sum.tsum_prod]
  linarith

private noncomputable def zetaR (k : ℕ) : ℝ :=
  ∑' n : ℕ+, (1 : ℝ) / ((n : ℕ) : ℝ) ^ k

private noncomputable def lambdaR (k : ℕ) : ℝ :=
  ∑' j : ℕ, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ k

private lemma lambdaR_eq {k : ℕ} (hk : 2 ≤ k) :
    lambdaR k = (1 - (2 : ℝ)⁻¹ ^ k) * zetaR k := by
  have hsplit := tsum_pnat_eq_even_add_odd (summable_one_div_pnat_pow hk)
  have heven : ∑' n : ℕ+, (1 : ℝ) / ((2 * (n : ℕ) : ℕ) : ℝ) ^ k = (2 : ℝ)⁻¹ ^ k * zetaR k := by
    unfold zetaR
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    push_cast
    rw [mul_pow, inv_pow, ← one_div_mul_one_div, one_div]
  change zetaR k = (∑' n : ℕ+, (1 : ℝ) / ((2 * (n : ℕ) : ℕ) : ℝ) ^ k) + lambdaR k at hsplit
  rw [heven] at hsplit
  linarith

private lemma zetaR_coe_eq_riemannZeta {k : ℕ} (hk : 2 ≤ k) :
    (zetaR k : ℂ) = riemannZeta (k : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < k)]
  unfold zetaR
  rw [Complex.ofReal_tsum]
  have hf : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ k) := by
    have h0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ k) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    simpa [Complex.ofReal_div, Complex.ofReal_pow] using Complex.ofRealCLM.summable h0
  rw [← tsum_zero_pnat_eq_tsum_nat hf]
  have h0 : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ k = 0 := by simp [zero_pow (by omega : k ≠ 0)]
  rw [h0, zero_add]
  refine tsum_congr fun n => ?_
  push_cast
  rfl

private lemma even_part_eval (m : ℕ) :
    ∑' n : ℕ+, 1 / (((2 * (n : ℕ) : ℕ) : ℝ) ^ (4 * m + 3) *
      (Real.exp (2 * (n : ℕ) * Real.pi) - 1)) =
      (2 : ℝ)⁻¹ ^ (4 * m + 3) *
        (1 / (2 * Real.pi) * zetaR (4 * m + 4) - (1 / 2) * zetaR (4 * m + 3) +
          (1 / (2 * Real.pi)) * ∑ r ∈ Finset.range (2 * m + 1),
            (-1 : ℝ) ^ r * zetaR (2 * r + 2) * zetaR (4 * m + 2 - 2 * r)) := by
  have hfactor : ∀ n : ℕ+,
      1 / (((2 * (n : ℕ) : ℕ) : ℝ) ^ (4 * m + 3) * (Real.exp (2 * (n : ℕ) * Real.pi) - 1)) =
      (2 : ℝ)⁻¹ ^ (4 * m + 3) *
        (1 / (((n : ℕ) : ℝ) ^ (4 * m + 3)) * (1 / (Real.exp (2 * Real.pi * (n : ℕ)) - 1))) := by
    intro n
    push_cast
    rw [mul_pow, inv_pow, show 2 * Real.pi * ((n : ℕ) : ℝ) = 2 * ((n : ℕ) : ℝ) * Real.pi by ring]
    rw [← one_div_mul_one_div, ← one_div_mul_one_div, one_div]
    ring
  rw [tsum_congr hfactor, tsum_mul_left]
  congr 1
  have hsub : ∀ n : ℕ+,
      1 / (((n : ℕ) : ℝ) ^ (4 * m + 3)) * (1 / (Real.exp (2 * Real.pi * (n : ℕ)) - 1)) =
      (1 / (2 * Real.pi)) * (1 / ((n : ℕ) : ℝ) ^ (4 * m + 4)) +
      (-(1 / 2)) * (1 / ((n : ℕ) : ℝ) ^ (4 * m + 3)) +
      (1 / Real.pi) * ∑' k : ℕ+,
        1 / (((n : ℕ) : ℝ) ^ (4 * m + 2) * (((n : ℕ) : ℝ) ^ 2 + ((k : ℕ) : ℝ) ^ 2)) := by
    intro n
    have hn : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    rw [inv_exp_two_pi_sub_one hn]
    have hmul_sum : 1 / ((n : ℕ) : ℝ) ^ (4 * m + 3) *
        ((1 / Real.pi) * ∑' k : ℕ+, ((n : ℕ) : ℝ) / (((n : ℕ) : ℝ) ^ 2 + ((k : ℕ) : ℝ) ^ 2)) =
        (1 / Real.pi) * ∑' k : ℕ+,
          1 / (((n : ℕ) : ℝ) ^ (4 * m + 2) * (((n : ℕ) : ℝ) ^ 2 + ((k : ℕ) : ℝ) ^ 2)) := by
      rw [← mul_assoc, mul_comm (1 / ((n : ℕ) : ℝ) ^ (4 * m + 3)) (1 / Real.pi), mul_assoc,
        ← tsum_mul_left]
      congr 1
      refine tsum_congr fun k => ?_
      have hn0 : ((n : ℕ) : ℝ) ≠ 0 := by linarith
      have hd : ((n : ℕ) : ℝ) ^ 2 + ((k : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      have hs : ((n : ℕ) : ℝ) ^ (4 * m + 3) = ((n : ℕ) : ℝ) * ((n : ℕ) : ℝ) ^ (4 * m + 2) := by
        rw [show 4 * m + 3 = (4 * m + 2) + 1 by omega, pow_succ']
      rw [hs]
      field_simp [hn0, hd]
    rw [mul_add, mul_sub, hmul_sum]
    have h4 : 1 / ((n : ℕ) : ℝ) ^ (4 * m + 3) * (1 / (2 * Real.pi * (n : ℕ))) =
        1 / (2 * Real.pi) * (1 / ((n : ℕ) : ℝ) ^ (4 * m + 4)) := by
      rw [show 4 * m + 4 = (4 * m + 3) + 1 by omega, pow_succ]
      rw [← one_div_mul_one_div, one_div_mul_one_div, one_div_mul_one_div]
      ring
    rw [h4]
    ring
  rw [tsum_congr hsub]
  have hs1 : Summable (fun n : ℕ+ => (1 / (2 * Real.pi)) * (1 / ((n : ℕ) : ℝ) ^ (4 * m + 4))) :=
    (summable_one_div_pnat_pow (by omega)).mul_left _
  have hs2 : Summable (fun n : ℕ+ => (-(1 / 2)) * (1 / ((n : ℕ) : ℝ) ^ (4 * m + 3))) :=
    (summable_one_div_pnat_pow (by omega)).mul_left _
  have hprod_sum : Summable (fun p : ℕ+ × ℕ+ =>
      1 / (((p.1 : ℕ) : ℝ) ^ (4 * m + 2) * (((p.1 : ℕ) : ℝ) ^ 2 + ((p.2 : ℕ) : ℝ) ^ 2))) := by
    have h2 := summable_one_div_pnat_pow (by omega : 2 ≤ 2)
    have hprod2 := summable_prod_mul_nonneg h2 h2 (fun n => by positivity) (fun n => by positivity)
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hprod2
    rw [one_div_mul_one_div]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have h1 : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast p.1.pos
    exact mul_le_mul (pow_le_pow_right₀ h1 (by omega)) (le_add_of_nonneg_left (sq_nonneg _))
      (by positivity) (by positivity)
  have hs3 : Summable (fun n : ℕ+ => (1 / Real.pi) * ∑' k : ℕ+,
      1 / (((n : ℕ) : ℝ) ^ (4 * m + 2) * (((n : ℕ) : ℝ) ^ 2 + ((k : ℕ) : ℝ) ^ 2))) :=
    hprod_sum.prod.mul_left _
  rw [(hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2]
  rw [tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have hdbl := double_sum_symm (f := fun n : ℕ+ => ((n : ℕ) : ℝ))
    (fun n => by exact_mod_cast n.pos) (summable_one_div_pnat_pow (by omega)) m
  rw [hdbl]
  simp only [zetaR]
  ring

private lemma odd_part_eval (m : ℕ) :
    ∑' j : ℕ, 1 / (((2 * j + 1 : ℕ) : ℝ) ^ (4 * m + 3) *
      (Real.exp (((2 * j + 1 : ℕ) : ℝ) * Real.pi) + 1)) =
      (1 / 2) * lambdaR (4 * m + 3) -
        (1 / Real.pi) * ∑ r ∈ Finset.range (2 * m + 1),
          (-1 : ℝ) ^ r * lambdaR (2 * r + 2) * lambdaR (4 * m + 2 - 2 * r) := by
  have hsub : ∀ j : ℕ,
      1 / (((2 * j + 1 : ℕ) : ℝ) ^ (4 * m + 3) * (Real.exp (((2 * j + 1 : ℕ) : ℝ) * Real.pi) + 1)) =
      (1 / 2) * (1 / ((2 * j + 1 : ℕ) : ℝ) ^ (4 * m + 3)) +
      (-(2 / Real.pi)) * ∑' k : ℕ,
        1 / (((2 * j + 1 : ℕ) : ℝ) ^ (4 * m + 2) *
          (((2 * j + 1 : ℕ) : ℝ) ^ 2 + ((2 * k + 1 : ℕ) : ℝ) ^ 2)) := by
    intro j
    rw [← one_div_mul_one_div, inv_exp_odd_pi_add_one j]
    have hmul_sum : 1 / ((2 * j + 1 : ℕ) : ℝ) ^ (4 * m + 3) *
        ((2 / Real.pi) * ∑' k : ℕ, ((2 * j + 1 : ℕ) : ℝ) /
          (((2 * j + 1 : ℕ) : ℝ) ^ 2 + ((2 * k + 1 : ℕ) : ℝ) ^ 2)) =
        (2 / Real.pi) * ∑' k : ℕ,
          1 / (((2 * j + 1 : ℕ) : ℝ) ^ (4 * m + 2) *
            (((2 * j + 1 : ℕ) : ℝ) ^ 2 + ((2 * k + 1 : ℕ) : ℝ) ^ 2)) := by
      rw [← mul_assoc, mul_comm (1 / ((2 * j + 1 : ℕ) : ℝ) ^ (4 * m + 3)) (2 / Real.pi), mul_assoc,
        ← tsum_mul_left]
      congr 1
      refine tsum_congr fun k => ?_
      have ha0 : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hd : ((2 * j + 1 : ℕ) : ℝ) ^ 2 + ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      have hs : ((2 * j + 1 : ℕ) : ℝ) ^ (4 * m + 3) =
          ((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) ^ (4 * m + 2) := by
        rw [show 4 * m + 3 = (4 * m + 2) + 1 by omega, pow_succ']
      rw [hs]
      field_simp [ha0, hd]
    rw [mul_sub, hmul_sum]
    ring
  rw [tsum_congr hsub]
  have hs1 : Summable (fun j : ℕ => (1 / 2 : ℝ) * (1 / ((2 * j + 1 : ℕ) : ℝ) ^ (4 * m + 3))) := by
    have h0 := summable_one_div_odd_pow (k := 4 * m + 3) (by omega)
    exact (h0.congr fun j => by push_cast; rfl).mul_left _
  have hodd2 : Summable (fun j : ℕ => (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_one_div_odd_pow (k := 2) (by omega)).congr fun j => by push_cast; rfl
  have hprod_sum : Summable (fun p : ℕ × ℕ =>
      1 / (((2 * p.1 + 1 : ℕ) : ℝ) ^ (4 * m + 2) *
        (((2 * p.1 + 1 : ℕ) : ℝ) ^ 2 + ((2 * p.2 + 1 : ℕ) : ℝ) ^ 2))) := by
    have hprod2 := summable_prod_mul_nonneg hodd2 hodd2
      (fun j => by positivity) (fun j => by positivity)
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hprod2
    rw [one_div_mul_one_div]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have h1 : (1 : ℝ) ≤ ((2 * p.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    exact mul_le_mul (pow_le_pow_right₀ h1 (by omega)) (le_add_of_nonneg_left (sq_nonneg _))
      (by positivity) (by positivity)
  have hs2 : Summable (fun j : ℕ => (-(2 / Real.pi)) * ∑' k : ℕ,
      1 / (((2 * j + 1 : ℕ) : ℝ) ^ (4 * m + 2) *
        (((2 * j + 1 : ℕ) : ℝ) ^ 2 + ((2 * k + 1 : ℕ) : ℝ) ^ 2))) :=
    hprod_sum.prod.mul_left _
  rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left]
  have hdbl := double_sum_symm (f := fun j : ℕ => ((2 * j + 1 : ℕ) : ℝ))
    (fun j => by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) hodd2 m
  rw [hdbl]
  simp only [lambdaR]
  ring

private lemma summable_seriesTerm_neg (m : ℕ) :
    Summable (fun k : ℕ+ => seriesTerm (-(4 * (m : ℤ) + 3)) k) := by
  have hbase : Summable (fun k : ℕ+ => (1 : ℝ) / ((k : ℕ) : ℝ) ^ (4 * m + 3)) :=
    summable_one_div_pnat_pow (by omega)
  refine Summable.of_norm_bounded (g := fun k : ℕ+ => (1 : ℝ) / ((k : ℕ) : ℝ) ^ (4 * m + 3))
    hbase fun k => ?_
  unfold seriesTerm
  have hpi : (2 : ℝ) < Real.exp ((k : ℕ) * Real.pi) := by
    have h1 : (1 : ℝ) < (k : ℕ) * Real.pi := by
      have hk : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast k.pos
      have hp : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    have h2 : ((k : ℕ) : ℝ) * Real.pi + 1 ≤ Real.exp ((k : ℕ) * Real.pi) :=
      Real.add_one_le_exp _
    linarith
  have hden : (1 : ℝ) ≤ Real.exp ((k : ℕ) * Real.pi) - (-1 : ℝ) ^ (k : ℕ) := by
    have hle : (-1 : ℝ) ^ (k : ℕ) ≤ 1 := by
      rcases Nat.even_or_odd k with hk | hk
      · rw [hk.neg_one_pow]
      · rw [hk.neg_one_pow]; norm_num
    linarith
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_pos (by linarith : 0 < Real.exp ((k : ℕ) * Real.pi) - (-1 : ℝ) ^ (k : ℕ))]
  have hz : ((k : ℕ) : ℝ) ^ (-(4 * (m : ℤ) + 3)) = 1 / ((k : ℕ) : ℝ) ^ (4 * m + 3) := by
    rw [show -(4 * (m : ℤ) + 3) = -((4 * m + 3 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  rw [hz, abs_of_pos (by positivity)]
  exact div_le_self (by positivity) hden

private lemma tsum_seriesTerm_neg_real (m : ℕ) :
    ∑' k : ℕ+, seriesTerm (-(4 * (m : ℤ) + 3)) k =
      (1 / 2) * zetaR (4 * m + 3) -
        ((2 : ℝ)⁻¹ ^ (4 * m + 3) / (2 * Real.pi)) * zetaR (4 * m + 4) -
        (1 / Real.pi) * ∑ r ∈ Finset.range (2 * m + 1),
          (-1 : ℝ) ^ r *
            ((1 - (2 : ℝ)⁻¹ ^ (2 * r + 2)) * (1 - (2 : ℝ)⁻¹ ^ (4 * m + 2 - 2 * r)) +
              (2 : ℝ)⁻¹ ^ (4 * m + 4)) *
            zetaR (2 * r + 2) * zetaR (4 * m + 2 - 2 * r) := by
  have hsplit := tsum_pnat_eq_even_add_odd (summable_seriesTerm_neg m)
  have heven : ∑' n : ℕ+, seriesTerm (-(4 * (m : ℤ) + 3)) ⟨2 * (n : ℕ), Nat.mul_pos (by norm_num) n.pos⟩ =
      -(∑' n : ℕ+, 1 / (((2 * (n : ℕ) : ℕ) : ℝ) ^ (4 * m + 3) *
        (Real.exp (2 * (n : ℕ) * Real.pi) - 1))) := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    unfold seriesTerm
    change (-1 : ℝ) ^ (2 * (n : ℕ) + 1) * ((2 * (n : ℕ) : ℕ) : ℝ) ^ (-(4 * (m : ℤ) + 3)) /
        (Real.exp (((2 * (n : ℕ) : ℕ) : ℝ) * Real.pi) - (-1 : ℝ) ^ (2 * (n : ℕ))) = _
    have hp1 : (-1 : ℝ) ^ (2 * (n : ℕ) + 1) = -1 := Odd.neg_one_pow ⟨(n : ℕ), rfl⟩
    have hp2 : (-1 : ℝ) ^ (2 * (n : ℕ)) = 1 := Even.neg_one_pow ⟨(n : ℕ), by omega⟩
    rw [hp1, hp2, show -(4 * (m : ℤ) + 3) = -((4 * m + 3 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, neg_mul, one_mul, neg_div, ← one_div, div_div]
    congr 2
    congr 1
    push_cast
    rfl
  have hodd : ∑' j : ℕ, seriesTerm (-(4 * (m : ℤ) + 3)) ⟨2 * j + 1, Nat.succ_pos _⟩ =
      ∑' j : ℕ, 1 / (((2 * j + 1 : ℕ) : ℝ) ^ (4 * m + 3) *
        (Real.exp (((2 * j + 1 : ℕ) : ℝ) * Real.pi) + 1)) := by
    refine tsum_congr fun j => ?_
    unfold seriesTerm
    change (-1 : ℝ) ^ (2 * j + 1 + 1) * ((2 * j + 1 : ℕ) : ℝ) ^ (-(4 * (m : ℤ) + 3)) /
        (Real.exp (((2 * j + 1 : ℕ) : ℝ) * Real.pi) - (-1 : ℝ) ^ (2 * j + 1)) = _
    have hp1 : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := Even.neg_one_pow ⟨j + 1, by omega⟩
    have hp2 : (-1 : ℝ) ^ (2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
    rw [hp1, hp2, show -(4 * (m : ℤ) + 3) = -((4 * m + 3 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, one_mul, sub_neg_eq_add, ← one_div, div_div]
  rw [heven, hodd, even_part_eval m, odd_part_eval m] at hsplit
  rw [hsplit, lambdaR_eq (by omega : 2 ≤ 4 * m + 3)]
  have hlam : ∑ r ∈ Finset.range (2 * m + 1),
      (-1 : ℝ) ^ r * lambdaR (2 * r + 2) * lambdaR (4 * m + 2 - 2 * r) =
      ∑ r ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ r * ((1 - (2 : ℝ)⁻¹ ^ (2 * r + 2)) * (1 - (2 : ℝ)⁻¹ ^ (4 * m + 2 - 2 * r))) *
          zetaR (2 * r + 2) * zetaR (4 * m + 2 - 2 * r) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [lambdaR_eq (by omega : 2 ≤ 2 * r + 2), lambdaR_eq (by omega : 2 ≤ 4 * m + 2 - 2 * r)]
    ring
  rw [hlam]
  have hcomb :
      (1 / Real.pi) * ∑ r ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ r * ((1 - (2 : ℝ)⁻¹ ^ (2 * r + 2)) * (1 - (2 : ℝ)⁻¹ ^ (4 * m + 2 - 2 * r))) *
          zetaR (2 * r + 2) * zetaR (4 * m + 2 - 2 * r) +
      (2 : ℝ)⁻¹ ^ (4 * m + 3) * ((1 / (2 * Real.pi)) * ∑ r ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ r * zetaR (2 * r + 2) * zetaR (4 * m + 2 - 2 * r)) =
      (1 / Real.pi) * ∑ r ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ r *
          ((1 - (2 : ℝ)⁻¹ ^ (2 * r + 2)) * (1 - (2 : ℝ)⁻¹ ^ (4 * m + 2 - 2 * r)) +
            (2 : ℝ)⁻¹ ^ (4 * m + 4)) *
          zetaR (2 * r + 2) * zetaR (4 * m + 2 - 2 * r) := by
    rw [← mul_assoc, show (2 : ℝ)⁻¹ ^ (4 * m + 3) * (1 / (2 * Real.pi)) =
      (1 / Real.pi) * (2 : ℝ)⁻¹ ^ (4 * m + 4) by rw [pow_succ, ← one_div_mul_one_div, one_div]; ring]
    rw [mul_assoc (1 / Real.pi), ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  linear_combination -hcomb

private lemma part1 (m : ℕ) :
    HasSum (fun k : ℕ+ => (seriesTerm (-(4 * (m : ℤ) + 3)) k : ℂ))
      (riemannZeta ((4 * m + 3 : ℕ) : ℂ) / 2 +
        ((Real.pi : ℂ) ^ (4 * m + 3) / 4) *
          ∑ j ∈ Finset.range (2 * m + 3),
            (-1 : ℂ) ^ j *
              (((2 : ℂ) ^ (2 * j) - 1) * ((2 : ℂ) ^ (4 * m + 4 - 2 * j) - 1) + 1) *
              ((bernoulli (2 * j) : ℂ) / (Nat.factorial (2 * j) : ℂ)) *
              ((bernoulli (4 * m + 4 - 2 * j) : ℂ) /
                (Nat.factorial (4 * m + 4 - 2 * j) : ℂ))) := by
  have hreal_hs : HasSum (fun k : ℕ+ => seriesTerm (-(4 * (m : ℤ) + 3)) k)
      (∑' k : ℕ+, seriesTerm (-(4 * (m : ℤ) + 3)) k) :=
    (summable_seriesTerm_neg m).hasSum
  have hC_hs : HasSum (fun k : ℕ+ => (seriesTerm (-(4 * (m : ℤ) + 3)) k : ℂ))
      ((∑' k : ℕ+, seriesTerm (-(4 * (m : ℤ) + 3)) k : ℝ) : ℂ) :=
    Complex.ofRealCLM.hasSum hreal_hs
  convert hC_hs using 1
  rw [tsum_seriesTerm_neg_real m]
  push_cast
  rw [zetaR_coe_eq_riemannZeta (by omega : 2 ≤ 4 * m + 3),
    zetaR_coe_eq_riemannZeta (by omega : 2 ≤ 4 * m + 4)]
  rw [show ((4 * m + 3 : ℕ) : ℂ) = 4 * (m : ℂ) + 3 by push_cast; ring]
  -- Split the Bernoulli sum into j = 0, middle j = r + 1 (0 ≤ r < 2m + 1), and j = 2m + 2
  have hsplit_sum :
      ∑ j ∈ Finset.range (2 * m + 3),
        (-1 : ℂ) ^ j *
          (((2 : ℂ) ^ (2 * j) - 1) * ((2 : ℂ) ^ (4 * m + 4 - 2 * j) - 1) + 1) *
          ((bernoulli (2 * j) : ℂ) / (Nat.factorial (2 * j) : ℂ)) *
          ((bernoulli (4 * m + 4 - 2 * j) : ℂ) /
            (Nat.factorial (4 * m + 4 - 2 * j) : ℂ)) =
      2 * ((bernoulli (4 * m + 4) : ℂ) / (Nat.factorial (4 * m + 4) : ℂ)) +
      ∑ r ∈ Finset.range (2 * m + 1),
        (-1 : ℂ) ^ (r + 1) *
          (((2 : ℂ) ^ (2 * r + 2) - 1) * ((2 : ℂ) ^ (4 * m + 2 - 2 * r) - 1) + 1) *
          ((bernoulli (2 * r + 2) : ℂ) / (Nat.factorial (2 * r + 2) : ℂ)) *
          ((bernoulli (4 * m + 2 - 2 * r) : ℂ) /
            (Nat.factorial (4 * m + 2 - 2 * r) : ℂ)) := by
    rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ']
    have hlast_idx : 2 * (2 * m + 2) = 4 * m + 4 := by omega
    have hlast_sign : (-1 : ℂ) ^ (2 * m + 2) = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
    rw [hlast_idx, Nat.sub_self, hlast_sign]
    simp only [mul_zero, Nat.sub_zero, pow_zero, sub_self, zero_mul, mul_zero, zero_add,
      one_mul, mul_one, bernoulli_zero, Nat.factorial_zero, Rat.cast_one, Nat.cast_one, div_one]
    have hmid :
        ∑ x ∈ Finset.range (2 * m + 1),
          (-1 : ℂ) ^ (x + 1) *
            (((2 : ℂ) ^ (2 * (x + 1)) - 1) * ((2 : ℂ) ^ (4 * m + 4 - 2 * (x + 1)) - 1) + 1) *
            ((bernoulli (2 * (x + 1)) : ℂ) / (Nat.factorial (2 * (x + 1)) : ℂ)) *
            ((bernoulli (4 * m + 4 - 2 * (x + 1)) : ℂ) /
              (Nat.factorial (4 * m + 4 - 2 * (x + 1)) : ℂ)) =
        ∑ r ∈ Finset.range (2 * m + 1),
          (-1 : ℂ) ^ (r + 1) *
            (((2 : ℂ) ^ (2 * r + 2) - 1) * ((2 : ℂ) ^ (4 * m + 2 - 2 * r) - 1) + 1) *
            ((bernoulli (2 * r + 2) : ℂ) / (Nat.factorial (2 * r + 2) : ℂ)) *
            ((bernoulli (4 * m + 2 - 2 * r) : ℂ) /
              (Nat.factorial (4 * m + 2 - 2 * r) : ℂ)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, show 4 * m + 4 - (2 * r + 2) = 4 * m + 2 - 2 * r by omega]
    rw [hmid]
    ring
  rw [hsplit_sum, mul_add]
  -- Evaluate the endpoint term -2^{-(4m+3)} / (2π) * ζ(4m+4)
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hend : -((2 : ℂ)⁻¹ ^ (4 * m + 3) / (2 * (Real.pi : ℂ))) *
      riemannZeta ((4 * m + 4 : ℕ) : ℂ) =
      ((Real.pi : ℂ) ^ (4 * m + 3) / 4) *
        (2 * ((bernoulli (4 * m + 4) : ℂ) / (Nat.factorial (4 * m + 4) : ℂ))) := by
    have hz4 : riemannZeta ((4 * m + 4 : ℕ) : ℂ) =
        (-1 : ℂ) ^ (2 * m + 2 + 1) * (2 : ℂ) ^ (4 * m + 3) * (Real.pi : ℂ) ^ (4 * m + 4) *
          (bernoulli (4 * m + 4) : ℂ) / (Nat.factorial (4 * m + 4) : ℂ) := by
      have h := riemannZeta_two_mul_nat (k := 2 * m + 2) (by omega)
      have harg : (2 : ℂ) * ((2 * m + 2 : ℕ) : ℂ) = ((4 * m + 4 : ℕ) : ℂ) := by push_cast; ring
      rw [harg] at h
      rw [show 2 * (2 * m + 2) - 1 = 4 * m + 3 by omega,
        show 2 * (2 * m + 2) = 4 * m + 4 by omega] at h
      exact h
    rw [hz4]
    have hodd : (-1 : ℂ) ^ (2 * m + 2 + 1) = -1 := Odd.neg_one_pow ⟨m + 1, by omega⟩
    rw [hodd, inv_pow, show (Real.pi : ℂ) ^ (4 * m + 4) = (Real.pi : ℂ) * (Real.pi : ℂ) ^ (4 * m + 3) by
      rw [pow_succ']]
    have h2p : (2 : ℂ) ^ (4 * m + 3) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hpiC, h2p]
    ring
  -- Evaluate the middle sum term by term
  have hmid_eq :
      -((1 / (Real.pi : ℂ)) * ∑ r ∈ Finset.range (2 * m + 1),
        (-1 : ℂ) ^ r *
          ((1 - (2 : ℂ)⁻¹ ^ (2 * r + 2)) * (1 - (2 : ℂ)⁻¹ ^ (4 * m + 2 - 2 * r)) +
            (2 : ℂ)⁻¹ ^ (4 * m + 4)) *
          (zetaR (2 * r + 2) : ℂ) * (zetaR (4 * m + 2 - 2 * r) : ℂ)) =
      ((Real.pi : ℂ) ^ (4 * m + 3) / 4) *
        ∑ r ∈ Finset.range (2 * m + 1),
          (-1 : ℂ) ^ (r + 1) *
            (((2 : ℂ) ^ (2 * r + 2) - 1) * ((2 : ℂ) ^ (4 * m + 2 - 2 * r) - 1) + 1) *
            ((bernoulli (2 * r + 2) : ℂ) / (Nat.factorial (2 * r + 2) : ℂ)) *
            ((bernoulli (4 * m + 2 - 2 * r) : ℂ) /
              (Nat.factorial (4 * m + 2 - 2 * r) : ℂ)) := by
    rw [← neg_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [zetaR_coe_eq_riemannZeta (by omega : 2 ≤ 2 * r + 2),
      zetaR_coe_eq_riemannZeta (by omega : 2 ≤ 4 * m + 2 - 2 * r)]
    have hz1 := riemannZeta_two_mul_nat (k := r + 1) (by omega)
    have hz2 := riemannZeta_two_mul_nat (k := 2 * m + 1 - r) (by omega)
    have hz1' : riemannZeta ((2 * r + 2 : ℕ) : ℂ) =
        (-1 : ℂ) ^ (r + 2) * (2 : ℂ) ^ (2 * r + 1) * (Real.pi : ℂ) ^ (2 * r + 2) *
          (bernoulli (2 * r + 2) : ℂ) / (Nat.factorial (2 * r + 2) : ℂ) := by
      have harg : (2 : ℂ) * ((r + 1 : ℕ) : ℂ) = ((2 * r + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [harg] at hz1
      rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega,
        show 2 * (r + 1) = 2 * r + 2 by omega,
        show r + 1 + 1 = r + 2 by omega] at hz1
      exact hz1
    have hz2' : riemannZeta ((4 * m + 2 - 2 * r : ℕ) : ℂ) =
        (-1 : ℂ) ^ (2 * m + 2 - r) * (2 : ℂ) ^ (4 * m + 1 - 2 * r) *
          (Real.pi : ℂ) ^ (4 * m + 2 - 2 * r) *
          (bernoulli (4 * m + 2 - 2 * r) : ℂ) / (Nat.factorial (4 * m + 2 - 2 * r) : ℂ) := by
      have harg : (2 : ℂ) * ((2 * m + 1 - r : ℕ) : ℂ) = ((4 * m + 2 - 2 * r : ℕ) : ℂ) := by
        have h1 : 4 * m + 2 - 2 * r = 2 * (2 * m + 1 - r) := by omega
        rw [h1]; push_cast; ring
      rw [harg] at hz2
      rw [show 2 * (2 * m + 1 - r) - 1 = 4 * m + 1 - 2 * r by omega,
        show 2 * (2 * m + 1 - r) = 4 * m + 2 - 2 * r by omega,
        show 2 * m + 1 - r + 1 = 2 * m + 2 - r by omega] at hz2
      exact hz2
    rw [hz1', hz2']
    have hsign : (-1 : ℂ) ^ (r + 2) * (-1 : ℂ) ^ (2 * m + 2 - r) = 1 := by
      rw [← pow_add, show (r + 2) + (2 * m + 2 - r) = 2 * (m + 2) by omega]
      exact Even.neg_one_pow ⟨m + 2, by omega⟩
    have hpi_pow : (Real.pi : ℂ) ^ (2 * r + 2) * (Real.pi : ℂ) ^ (4 * m + 2 - 2 * r) =
        (Real.pi : ℂ) * (Real.pi : ℂ) ^ (4 * m + 3) := by
      rw [← pow_add, show (2 * r + 2) + (4 * m + 2 - 2 * r) = (4 * m + 3) + 1 by omega, pow_succ']
    have h2_pow : (2 : ℂ) ^ (2 * r + 1) * (2 : ℂ) ^ (4 * m + 1 - 2 * r) =
        (2 : ℂ) ^ (4 * m + 2) := by
      rw [← pow_add, show (2 * r + 1) + (4 * m + 1 - 2 * r) = 4 * m + 2 by omega]
    have h2_prod : (2 : ℂ) ^ (2 * r + 2) * (2 : ℂ) ^ (4 * m + 2 - 2 * r) =
        (2 : ℂ) ^ (4 * m + 4) := by
      rw [← pow_add, show (2 * r + 2) + (4 * m + 2 - 2 * r) = 4 * m + 4 by omega]
    have h2_4 : (2 : ℂ) ^ (4 * m + 4) = 4 * (2 : ℂ) ^ (4 * m + 2) := by
      rw [show 4 * m + 4 = (4 * m + 2) + 2 by omega, pow_add]; norm_num; ring
    have h2a : (2 : ℂ) ^ (2 * r + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2b : (2 : ℂ) ^ (4 * m + 2 - 2 * r) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2_eq2 : (2 : ℂ) ^ (4 * m + 2) * 4 =
        (2 : ℂ) ^ (2 * r + 2) * (2 : ℂ) ^ (4 * m + 2 - 2 * r) := by
      rw [h2_prod, h2_4]; ring
    have hbracket :
        (2 : ℂ) ^ (4 * m + 2) *
          ((1 - (2 : ℂ)⁻¹ ^ (2 * r + 2)) * (1 - (2 : ℂ)⁻¹ ^ (4 * m + 2 - 2 * r)) +
            (2 : ℂ)⁻¹ ^ (4 * m + 4)) =
        (((2 : ℂ) ^ (2 * r + 2) - 1) * ((2 : ℂ) ^ (4 * m + 2 - 2 * r) - 1) + 1) / 4 := by
      rw [inv_pow, inv_pow, inv_pow, ← h2_prod]
      field_simp [h2a, h2b]
      linear_combination
        (((2 : ℂ) ^ (2 * r + 2) - 1) * ((2 : ℂ) ^ (4 * m + 2 - 2 * r) - 1) + 1) * h2_eq2
    have hr1 : (-1 : ℂ) ^ (r + 1) = -((-1 : ℂ) ^ r) := by rw [pow_succ]; ring
    have hf1 : (Nat.factorial (2 * r + 2) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : (Nat.factorial (4 * m + 2 - 2 * r) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    -- Combine all pieces cleanly
    calc
      -(1 / (Real.pi : ℂ)) *
        ((-1 : ℂ) ^ r *
          ((1 - (2 : ℂ)⁻¹ ^ (2 * r + 2)) * (1 - (2 : ℂ)⁻¹ ^ (4 * m + 2 - 2 * r)) +
            (2 : ℂ)⁻¹ ^ (4 * m + 4)) *
          ((-1 : ℂ) ^ (r + 2) * (2 : ℂ) ^ (2 * r + 1) * (Real.pi : ℂ) ^ (2 * r + 2) *
            (bernoulli (2 * r + 2) : ℂ) / (Nat.factorial (2 * r + 2) : ℂ)) *
          ((-1 : ℂ) ^ (2 * m + 2 - r) * (2 : ℂ) ^ (4 * m + 1 - 2 * r) *
            (Real.pi : ℂ) ^ (4 * m + 2 - 2 * r) *
            (bernoulli (4 * m + 2 - 2 * r) : ℂ) / (Nat.factorial (4 * m + 2 - 2 * r) : ℂ)))
        = (-((-1 : ℂ) ^ r)) *
          ((-1 : ℂ) ^ (r + 2) * (-1 : ℂ) ^ (2 * m + 2 - r)) *
          ((1 / (Real.pi : ℂ)) *
            ((Real.pi : ℂ) ^ (2 * r + 2) * (Real.pi : ℂ) ^ (4 * m + 2 - 2 * r))) *
          (((2 : ℂ) ^ (2 * r + 1) * (2 : ℂ) ^ (4 * m + 1 - 2 * r)) *
            ((1 - (2 : ℂ)⁻¹ ^ (2 * r + 2)) * (1 - (2 : ℂ)⁻¹ ^ (4 * m + 2 - 2 * r)) +
              (2 : ℂ)⁻¹ ^ (4 * m + 4))) *
          ((bernoulli (2 * r + 2) : ℂ) / (Nat.factorial (2 * r + 2) : ℂ)) *
          ((bernoulli (4 * m + 2 - 2 * r) : ℂ) /
            (Nat.factorial (4 * m + 2 - 2 * r) : ℂ)) := by ring
      _ = (-1 : ℂ) ^ (r + 1) * 1 *
          ((1 / (Real.pi : ℂ)) * ((Real.pi : ℂ) * (Real.pi : ℂ) ^ (4 * m + 3))) *
          ((((2 : ℂ) ^ (2 * r + 2) - 1) * ((2 : ℂ) ^ (4 * m + 2 - 2 * r) - 1) + 1) / 4) *
          ((bernoulli (2 * r + 2) : ℂ) / (Nat.factorial (2 * r + 2) : ℂ)) *
          ((bernoulli (4 * m + 2 - 2 * r) : ℂ) /
            (Nat.factorial (4 * m + 2 - 2 * r) : ℂ)) := by
          rw [← hr1, hsign, hpi_pow, h2_pow, hbracket]
      _ = ((Real.pi : ℂ) ^ (4 * m + 3) / 4) *
          ((-1 : ℂ) ^ (r + 1) *
            (((2 : ℂ) ^ (2 * r + 2) - 1) * ((2 : ℂ) ^ (4 * m + 2 - 2 * r) - 1) + 1) *
            ((bernoulli (2 * r + 2) : ℂ) / (Nat.factorial (2 * r + 2) : ℂ)) *
            ((bernoulli (4 * m + 2 - 2 * r) : ℂ) /
              (Nat.factorial (4 * m + 2 - 2 * r) : ℂ))) := by
          field_simp [hpiC, hf1, hf2]
  linear_combination -hend - hmid_eq

end OMA.P_mo_342830_c3

theorem OMA.solution : type_of% @OMA.S_mo_342830_c3.main :=
  ⟨OMA.P_mo_342830_c3.part1, OMA.P_mo_342830_c3.part2⟩
