import OMAStatements.S_mo_230512_c3

namespace OMA.P_mo_230512_c3

noncomputable section

/-!
Proof of `OMA.S_mo_230512_c3.main`:
We construct four explicit complex reflections `U_0, U_1, U_2, U_3` in `SU(4)` along the rational
unit vectors `v_0 = (1, 0, 0, 0)`, `v_1 = (2/3, 1/3, 2/3, 0)`, `v_2 = (0, 0, 1, 0)`, and
`v_3 = (2/3, 0, -2/3, 1/3)`, with rotation angle `θ = arccos(-1/8)`.
1. Orthogonality of `(v_0, v_2)` and `(v_1, v_3)` gives non-adjacent commutation.
2. Inner products `|⟨v_k, v_{k+1}⟩| = 2/3` and `4 ω^2 + ω + 4 = 0` give the cyclic braid relations
   and adjacent non-commutation.
3. A Chebyshev recurrence shows `2 * 4^n * cos(n θ)` is an odd integer for all `n ≥ 1`, so
   `θ / (8π)` is irrational. By Kronecker density on `ℕ`, the closure `H` of the generated
   submonoid contains the full 1-parameter subgroups `exp(t A_k)` for all `t ∈ ℝ` and `k ∈ Fin 4`.
4. Using the Trotter product formula and the derivative of conjugation, the tangent space of `H`
   is a closed real Lie subalgebra of `su(4)` containing `A_0, A_1, A_2, A_3`.
5. Explicit Lie brackets of `A_0, A_1, A_2, A_3` span all 15 basis elements of `su(4)`.
6. Via the Cayley transform and the Hermitian spectral theorem, `exp : su(4) → SU(4)` is
   surjective, so `H = SU(4)`.
-/

-- Step 1: Explicit vectors, projections, and SU(4) generators

def vR : Fin 4 → Fin 4 → ℝ
  | 0 => ![1, 0, 0, 0]
  | 1 => ![2 / 3, 1 / 3, 2 / 3, 0]
  | 2 => ![0, 0, 1, 0]
  | 3 => ![2 / 3, 0, -(2 / 3), 1 / 3]

def vC (k : Fin 4) : Fin 4 → ℂ := fun i => (vR k i : ℂ)

def P (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.vecMulVec (vC k) (vC k)

def A (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Complex.I • (P k - (1 / 4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))

noncomputable def E (k : Fin 4) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Complex.exp (-(t : ℂ) * Complex.I / 4) •
    ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (Complex.exp ((t : ℂ) * Complex.I) - 1) • P k)

noncomputable def θ : ℝ := Real.arccos (-1 / 8)

noncomputable def ω : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

lemma vecMulVec_mul_vecMulVec (u₁ u₂ w₁ w₂ : Fin 4 → ℂ) :
    Matrix.vecMulVec u₁ u₂ * Matrix.vecMulVec w₁ w₂ =
      (u₂ ⬝ᵥ w₁) • Matrix.vecMulVec u₁ w₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _; ring

lemma vC_dot_self (k : Fin 4) : vC k ⬝ᵥ vC k = 1 := by
  fin_cases k <;> simp [dotProduct, vC, vR, Fin.sum_univ_four] <;> norm_num

lemma vC_dot_nonadj_02 : vC 0 ⬝ᵥ vC 2 = 0 := by
  simp [dotProduct, vC, vR, Fin.sum_univ_four]

lemma vC_dot_nonadj_20 : vC 2 ⬝ᵥ vC 0 = 0 := by
  simp [dotProduct, vC, vR, Fin.sum_univ_four]

lemma vC_dot_nonadj_13 : vC 1 ⬝ᵥ vC 3 = 0 := by
  simp [dotProduct, vC, vR, Fin.sum_univ_four]

lemma vC_dot_nonadj_31 : vC 3 ⬝ᵥ vC 1 = 0 := by
  simp [dotProduct, vC, vR, Fin.sum_univ_four]

lemma vC_dot_adj_sq (k : Fin 4) : (vC k ⬝ᵥ vC (k + 1)) * (vC (k + 1) ⬝ᵥ vC k) = 4 / 9 := by
  fin_cases k <;> simp [dotProduct, vC, vR, Fin.sum_univ_four] <;> norm_num

lemma P_conjTranspose (k : Fin 4) : (P k).conjTranspose = P k := by
  ext i j
  simp [P, vC, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

lemma P_mul_P_self (k : Fin 4) : P k * P k = P k := by
  rw [P, vecMulVec_mul_vecMulVec, vC_dot_self, one_smul]

lemma P_pow_succ (k : Fin 4) (n : ℕ) : P k ^ (n + 1) = P k := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, P_mul_P_self]

lemma P_mul_nonadj_02 : P 0 * P 2 = 0 := by
  rw [P, P, vecMulVec_mul_vecMulVec, vC_dot_nonadj_02, zero_smul]

lemma P_mul_nonadj_20 : P 2 * P 0 = 0 := by
  rw [P, P, vecMulVec_mul_vecMulVec, vC_dot_nonadj_20, zero_smul]

lemma P_mul_nonadj_13 : P 1 * P 3 = 0 := by
  rw [P, P, vecMulVec_mul_vecMulVec, vC_dot_nonadj_13, zero_smul]

lemma P_mul_nonadj_31 : P 3 * P 1 = 0 := by
  rw [P, P, vecMulVec_mul_vecMulVec, vC_dot_nonadj_31, zero_smul]

lemma P_braid_aux (k : Fin 4) : P k * P (k + 1) * P k = (4 / 9 : ℂ) • P k := by
  rw [P, P, vecMulVec_mul_vecMulVec, Matrix.smul_mul, vecMulVec_mul_vecMulVec, smul_smul,
    vC_dot_adj_sq]

lemma P_braid_aux' (k : Fin 4) : P (k + 1) * P k * P (k + 1) = (4 / 9 : ℂ) • P (k + 1) := by
  rw [P, P, vecMulVec_mul_vecMulVec, Matrix.smul_mul, vecMulVec_mul_vecMulVec, smul_smul,
    mul_comm, vC_dot_adj_sq]

lemma A_conjTranspose (k : Fin 4) : (A k).conjTranspose = -A k := by
  simp [A, P_conjTranspose, neg_smul]

lemma A_trace (k : Fin 4) : (A k).trace = 0 := by
  have hP : (P k).trace = 1 := by
    simpa [P, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct] using vC_dot_self k
  simp [A, hP, Matrix.trace_one, Fintype.card_fin]

lemma det_one_add_smul_P (k : Fin 4) (c : ℂ) :
    ((1 : Matrix (Fin 4) (Fin 4) ℂ) + c • P k).det = 1 + c := by
  have hP : c • P k = Matrix.replicateCol Unit (c • vC k) * Matrix.replicateRow Unit (vC k) := by
    ext i j
    simp [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, mul_assoc]
  rw [hP, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul,
    vC_dot_self, mul_one]

lemma E_zero (k : Fin 4) : E k 0 = 1 := by
  simp [E]

lemma E_mul (k : Fin 4) (s t : ℝ) : E k s * E k t = E k (s + t) := by
  simp only [E, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
  have h1 : -(t : ℂ) * Complex.I / 4 + -(s : ℂ) * Complex.I / 4 =
      -(((s + t : ℝ) : ℂ)) * Complex.I / 4 := by push_cast; ring
  rw [h1]
  congr 1
  simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    P_mul_P_self]
  rw [add_assoc, ← add_smul, ← add_smul]
  congr 2
  push_cast
  have h2 : ((s : ℂ) + (t : ℂ)) * Complex.I = (s : ℂ) * Complex.I + (t : ℂ) * Complex.I := by ring
  rw [h2, Complex.exp_add]
  ring

lemma E_pow (k : Fin 4) (t : ℝ) (n : ℕ) : E k t ^ n = E k (n * t) := by
  induction n with
  | zero => simp [E_zero]
  | succ n ih =>
    rw [pow_succ, ih, E_mul]
    congr 1
    push_cast
    ring

lemma E_conjTranspose (k : Fin 4) (t : ℝ) : (E k t).conjTranspose = E k (-t) := by
  simp only [E, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    P_conjTranspose]
  have hc1 : star (Complex.exp (-(t : ℂ) * Complex.I / 4)) =
      Complex.exp (-((-t : ℝ) : ℂ) * Complex.I / 4) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, Complex.conj_ofNat]
  have hc2 : star (Complex.exp ((t : ℂ) * Complex.I) - 1) =
      Complex.exp (((-t : ℝ) : ℂ) * Complex.I) - 1 := by
    rw [Complex.star_def, map_sub, map_one, ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal]
  rw [hc1, hc2]

lemma E_mem_SU4 (k : Fin 4) (t : ℝ) : E k t ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · rw [Matrix.star_eq_conjTranspose, E_conjTranspose, E_mul, add_neg_cancel, E_zero]
  · rw [E, Matrix.det_smul, Fintype.card_fin, det_one_add_smul_P, add_sub_cancel,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    have h0 : ((4 : ℕ) : ℂ) * (-(t : ℂ) * Complex.I / 4) + (t : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]

lemma E_periodic (k : Fin 4) (t : ℝ) (m : ℤ) : E k (t + 8 * Real.pi * m) = E k t := by
  simp only [E]
  have h1 : Complex.exp (-((t + 8 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I / 4) =
      Complex.exp (-(t : ℂ) * Complex.I / 4) := by
    have : -((t + 8 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I / 4 =
        -(t : ℂ) * Complex.I / 4 + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h2 : Complex.exp (((t + 8 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
    have : ((t + 8 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I =
        (t : ℂ) * Complex.I + ((4 * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1, h2]

lemma cos_theta : Real.cos θ = -1 / 8 := by
  rw [θ, Real.cos_arccos (by norm_num) (by norm_num)]

lemma sin_theta : Real.sin θ = 3 * Real.sqrt 7 / 8 := by
  rw [θ, Real.sin_arccos]
  have h : (1 : ℝ) - (-1 / 8 : ℝ) ^ 2 = (3 / 8) ^ 2 * 7 := by norm_num
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

lemma omega_eq : ω = (-1 / 8 : ℂ) + (3 * (Real.sqrt 7 : ℂ) / 8) * Complex.I := by
  rw [ω, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_theta, sin_theta]
  push_cast
  ring

lemma omega_quad : 1 + (ω - 1) + (4 / 9 : ℂ) * (ω - 1) ^ 2 = 0 := by
  rw [omega_eq]
  have h7 : ((Real.sqrt 7 : ℂ)) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hid : 1 + ((-1 / 8 : ℂ) + 3 * (Real.sqrt 7 : ℂ) / 8 * Complex.I - 1) +
      4 / 9 * ((-1 / 8 : ℂ) + 3 * (Real.sqrt 7 : ℂ) / 8 * Complex.I - 1) ^ 2 =
      (7 - (Real.sqrt 7 : ℂ) ^ 2) * (1 / 16) +
      (Complex.I ^ 2 + 1) * (4 / 9 * (3 * (Real.sqrt 7 : ℂ) / 8) ^ 2) := by ring
  rw [hid, h7, hI]
  ring

lemma omega_sub_one_ne_zero : ω - 1 ≠ 0 := by
  intro h
  have h1 : ω = 1 := sub_eq_zero.mp h
  have hq := omega_quad
  rw [h1] at hq
  norm_num at hq

noncomputable def U (k : Fin 4) : Matrix.specialUnitaryGroup (Fin 4) ℂ :=
  ⟨E k θ, E_mem_SU4 k θ⟩

lemma U_injective : Function.Injective U := by
  intro i j h
  have hE : E i θ = E j θ := congrArg Subtype.val h
  simp only [E] at hE
  have h1 := smul_right_injective _ (Complex.exp_ne_zero _) hE
  have h2 : (ω - 1) • P i = (ω - 1) • P j := by
    simpa [ω] using add_left_cancel h1
  have hP : P i = P j := smul_right_injective _ omega_sub_one_ne_zero h2
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    have h00 := congrFun (congrFun hP 0) 0
    have h11 := congrFun (congrFun hP 1) 1
    have h22 := congrFun (congrFun hP 2) 2
    simp [P, vC, vR, Matrix.vecMulVec_apply] at h00 h11 h22
    try norm_num at h00 h11 h22

lemma U_comm_nonadj {i j : Fin 4} (hP : P i * P j = 0) (hP' : P j * P i = 0) :
    U i * U j = U j * U i := by
  ext a b
  suffices h : E i θ * E j θ = E j θ * E i θ by exact congrFun (congrFun h a) b
  simp only [E, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hP, hP', smul_zero, add_zero]
  abel

lemma U_braid (k : Fin 4) : U k * U (k + 1) * U k = U (k + 1) * U k * U (k + 1) := by
  ext a b
  suffices h : E k θ * E (k + 1) θ * E k θ = E (k + 1) θ * E k θ * E (k + 1) θ by
    exact congrFun (congrFun h a) b
  simp only [E, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  set c : ℂ := ω - 1
  have hc : 1 + c + (4 / 9 : ℂ) * c ^ 2 = 0 := omega_quad
  change (1 + c • P k) * (1 + c • P (k + 1)) * (1 + c • P k) =
      (1 + c • P (k + 1)) * (1 + c • P k) * (1 + c • P (k + 1))
  have hlhs : (1 + c • P k) * (1 + c • P (k + 1)) * (1 + c • P k) =
      1 + (2 * c + c ^ 2 + (4 / 9 : ℂ) * c ^ 3) • P k + c • P (k + 1) +
      c ^ 2 • (P k * P (k + 1) + P (k + 1) * P k) := by
    simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      P_mul_P_self, P_braid_aux, smul_add]
    ext r s; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hrhs : (1 + c • P (k + 1)) * (1 + c • P k) * (1 + c • P (k + 1)) =
      1 + c • P k + (2 * c + c ^ 2 + (4 / 9 : ℂ) * c ^ 3) • P (k + 1) +
      c ^ 2 • (P k * P (k + 1) + P (k + 1) * P k) := by
    simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      P_mul_P_self, P_braid_aux', smul_add]
    ext r s; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hlhs, hrhs]
  have hcoef : 2 * c + c ^ 2 + (4 / 9 : ℂ) * c ^ 3 = c := by
    calc 2 * c + c ^ 2 + (4 / 9 : ℂ) * c ^ 3 = c + c * (1 + c + (4 / 9 : ℂ) * c ^ 2) := by ring
      _ = c := by rw [hc]; ring
  rw [hcoef]

lemma U_not_comm_adj (k : Fin 4) : U k * U (k + 1) ≠ U (k + 1) * U k := by
  intro h
  have hE : E k θ * E (k + 1) θ = E (k + 1) θ * E k θ := congrArg Subtype.val h
  simp only [E, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hE
  have h1 := smul_right_injective _ (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) hE
  have h2 : (ω - 1) ^ 2 • (P k * P (k + 1)) = (ω - 1) ^ 2 • (P (k + 1) * P k) := by
    have h1' : (1 + (ω - 1) • P k) * (1 + (ω - 1) • P (k + 1)) =
        (1 + (ω - 1) • P (k + 1)) * (1 + (ω - 1) • P k) := by simpa [ω] using h1
    ext r s
    have hrs := congrFun (congrFun h1' r) s
    simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hrs ⊢
    linear_combination hrs
  have hP : P k * P (k + 1) = P (k + 1) * P k :=
    smul_right_injective _ (pow_ne_zero 2 omega_sub_one_ne_zero) h2
  rw [P, P, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec] at hP
  fin_cases k
  · have h01 := congrFun (congrFun hP 0) 1
    simp [dotProduct, vC, vR, Matrix.vecMulVec_apply, Fin.sum_univ_four] at h01
  · have h12 := congrFun (congrFun hP 1) 2
    simp [dotProduct, vC, vR, Matrix.vecMulVec_apply, Fin.sum_univ_four] at h12
  · have h23 := congrFun (congrFun hP 2) 3
    simp [dotProduct, vC, vR, Matrix.vecMulVec_apply, Fin.sum_univ_four] at h23
  · have h30 := congrFun (congrFun hP 3) 0
    simp [dotProduct, vC, vR, Matrix.vecMulVec_apply, Fin.sum_univ_four] at h30

-- Step 2 & 3: Irrationality of θ / (8π) and Kronecker density on ℕ

def chebB : ℕ → ℤ
  | 0 => 2
  | 1 => -1
  | n + 2 => -chebB (n + 1) - 16 * chebB n

lemma chebB_eq (n : ℕ) : (chebB n : ℝ) = 2 * 4 ^ n * Real.cos (n * θ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [chebB]
    | 1 =>
      simp only [chebB, Int.cast_neg, Int.cast_one, pow_one, Nat.cast_one, one_mul, cos_theta]
      norm_num
    | n + 2 =>
      rw [chebB]
      push_cast
      rw [ih (n + 1) (by omega), ih n (by omega)]
      have hcos : Real.cos (((n + 2 : ℕ) : ℝ) * θ) + Real.cos ((n : ℝ) * θ) =
          2 * Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ := by
        have h1 : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
        have h2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        ring
      rw [cos_theta] at hcos
      have hcos' : Real.cos (((n + 2 : ℕ) : ℝ) * θ) =
          -(1 / 4) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) - Real.cos ((n : ℝ) * θ) := by linarith
      push_cast at hcos' ⊢
      rw [hcos']
      ring

lemma chebB_odd : ∀ n : ℕ, 1 ≤ n → Odd (chebB n)
  | 0, h => by omega
  | 1, _ => ⟨-1, by decide⟩
  | n + 2, _ => by
    obtain ⟨k, hk⟩ := chebB_odd (n + 1) (by omega)
    refine ⟨-k - 1 - 8 * chebB n, ?_⟩
    rw [chebB, hk]
    ring

lemma cos_nat_mul_theta_ne_one (n : ℕ) (hn : 1 ≤ n) : Real.cos (n * θ) ≠ 1 := by
  intro h
  have h1 := chebB_eq n
  rw [h, mul_one] at h1
  have h2 : chebB n = 2 * 4 ^ n := by
    exact_mod_cast h1
  obtain ⟨k, hk⟩ := chebB_odd n hn
  omega

lemma irrational_theta_div_eight_pi : Irrational (θ / (8 * Real.pi)) := by
  intro ⟨q, hq⟩
  have hden : 1 ≤ q.den := q.pos
  have hpi : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  have hmul : (q.den : ℝ) * θ = (q.num : ℝ) * (8 * Real.pi) := by
    have hq' : (q.num : ℝ) / (q.den : ℝ) = θ / (8 * Real.pi) := by
      simpa [Rat.cast_def] using hq
    have hd0 : (q.den : ℝ) ≠ 0 := by positivity
    field_simp at hq'
    linarith
  have hcos : Real.cos ((q.den : ℝ) * θ) = 1 := by
    rw [hmul]
    have : (q.num : ℝ) * (8 * Real.pi) = ((4 * q.num : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.cos_int_mul_two_pi]
  exact cos_nat_mul_theta_ne_one q.den hden hcos

lemma kronecker_nat (α : ℝ) (hα : Irrational α) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (m : ℤ), |(n : ℝ) * α - m - x| < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hKpos : 0 < K := by
    by_contra h
    have hK0 : K = 0 := by omega
    rw [hK0] at hK
    have : (0 : ℝ) < 1 / ε := by positivity
    linarith
  have hKreal : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  have hinvK : 1 / (K : ℝ) < ε := by
    rw [div_lt_iff₀ hKreal]
    have := (div_lt_iff₀ hε).mp hK
    linarith
  let f : Fin (K + 1) → Fin K := fun j =>
    ⟨⌊(K : ℝ) * Int.fract ((j : ℕ) * α)⌋₊, by
      have hf1 : Int.fract ((j : ℕ) * α) < 1 := Int.fract_lt_one _
      have hmul : (K : ℝ) * Int.fract ((j : ℕ) * α) < K := by nlinarith
      exact (Nat.floor_lt (by positivity)).mpr hmul⟩
  have hcard : Fintype.card (Fin K) < Fintype.card (Fin (K + 1)) := by simp
  obtain ⟨j1, j2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have h12 : j1.val < j2.val ∨ j2.val < j1.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  suffices hstep : ∃ (d : ℕ) (m0 : ℤ), 1 ≤ d ∧ 0 < |(d : ℝ) * α - m0| ∧
      |(d : ℝ) * α - m0| < ε by
    obtain ⟨d, m0, hd, hδpos, hδlt⟩ := hstep
    set δ : ℝ := (d : ℝ) * α - m0
    have hδne : δ ≠ 0 := abs_pos.mp hδpos
    rcases lt_or_gt_of_ne hδne with hδneg | hδp
    · have hndp : 0 < -δ := neg_pos.mpr hδneg
      have hndlt : -δ < ε := by rwa [abs_of_neg hδneg] at hδlt
      set y0 : ℝ := 1 - Int.fract x
      have hy0 : 0 ≤ y0 := by linarith [Int.fract_lt_one x]
      set k : ℕ := ⌊y0 / (-δ)⌋₊
      have hk1 : (k : ℝ) ≤ y0 / (-δ) := Nat.floor_le (div_nonneg hy0 hndp.le)
      have hk2 : y0 / (-δ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : (k : ℝ) * (-δ) ≤ y0 := (le_div_iff₀ hndp).mp hk1
      have h2 : y0 < ((k : ℝ) + 1) * (-δ) := (div_lt_iff₀ hndp).mp hk2
      refine ⟨k * d, k * m0 - ⌊x⌋ - 1, ?_⟩
      have heq_x : ((k * d : ℕ) : ℝ) * α - ((k * m0 - ⌊x⌋ - 1 : ℤ) : ℝ) - x = y0 - (k : ℝ) * (-δ) := by
        have hfx : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
        rw [Nat.cast_mul]
        push_cast
        simp only [δ, y0]
        linarith
      rw [heq_x, abs_of_nonneg (by linarith)]
      linarith
    · have hδlt' : δ < ε := by rwa [abs_of_pos hδp] at hδlt
      set x0 : ℝ := Int.fract x
      have hx0 : 0 ≤ x0 := Int.fract_nonneg x
      set k : ℕ := ⌊x0 / δ⌋₊
      have hk1 : (k : ℝ) ≤ x0 / δ := Nat.floor_le (div_nonneg hx0 hδp.le)
      have hk2 : x0 / δ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : (k : ℝ) * δ ≤ x0 := (le_div_iff₀ hδp).mp hk1
      have h2 : x0 < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδp).mp hk2
      refine ⟨k * d, k * m0 - ⌊x⌋, ?_⟩
      have heq_x : ((k * d : ℕ) : ℝ) * α - ((k * m0 - ⌊x⌋ : ℤ) : ℝ) - x = -(x0 - (k : ℝ) * δ) := by
        have hfx : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
        rw [Nat.cast_mul]
        push_cast
        simp only [δ, x0]
        linarith
      rw [heq_x, abs_neg, abs_of_nonneg (by linarith)]
      linarith
  have haux : ∀ (a b : Fin (K + 1)), a.val < b.val → f a = f b →
      ∃ (d : ℕ) (m0 : ℤ), 1 ≤ d ∧ 0 < |(d : ℝ) * α - m0| ∧ |(d : ℝ) * α - m0| < ε := by
    intro a b hab hfab
    have hfl : ⌊(K : ℝ) * Int.fract ((a : ℕ) * α)⌋₊ = ⌊(K : ℝ) * Int.fract ((b : ℕ) * α)⌋₊ :=
      congrArg Fin.val hfab
    set m := ⌊(K : ℝ) * Int.fract ((a : ℕ) * α)⌋₊
    have ha1 : (m : ℝ) ≤ (K : ℝ) * Int.fract ((a : ℕ) * α) :=
      Nat.floor_le (by positivity)
    have ha2 : (K : ℝ) * Int.fract ((a : ℕ) * α) < (m : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hb1 : (m : ℝ) ≤ (K : ℝ) * Int.fract ((b : ℕ) * α) := by
      rw [hfl]; exact Nat.floor_le (by positivity)
    have hb2 : (K : ℝ) * Int.fract ((b : ℕ) * α) < (m : ℝ) + 1 := by
      rw [hfl]; exact Nat.lt_floor_add_one _
    have hdiff : |Int.fract ((b : ℕ) * α) - Int.fract ((a : ℕ) * α)| < 1 / (K : ℝ) := by
      rw [abs_lt]
      constructor
      · have : (K : ℝ) * (Int.fract ((b : ℕ) * α) - Int.fract ((a : ℕ) * α)) > -1 := by linarith
        rw [← neg_div, div_lt_iff₀ hKreal]; linarith
      · have : (K : ℝ) * (Int.fract ((b : ℕ) * α) - Int.fract ((a : ℕ) * α)) < 1 := by linarith
        rw [lt_div_iff₀ hKreal]; linarith
    refine ⟨b.val - a.val, ⌊(b : ℕ) * α⌋ - ⌊(a : ℕ) * α⌋, by omega, ?_, ?_⟩
    · rw [abs_pos]
      intro h0
      have hdpos : ((b.val - a.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine hα ⟨((⌊(b : ℕ) * α⌋ - ⌊(a : ℕ) * α⌋ : ℤ) : ℚ) / ((b.val - a.val : ℕ) : ℚ), ?_⟩
      push_cast at h0 ⊢
      rw [div_eq_iff hdpos]
      linarith
    · have hrew : ((b.val - a.val : ℕ) : ℝ) * α - ((⌊(b : ℕ) * α⌋ - ⌊(a : ℕ) * α⌋ : ℤ) : ℝ) =
          Int.fract ((b : ℕ) * α) - Int.fract ((a : ℕ) * α) := by
        rw [Nat.cast_sub hab.le]
        simp only [Int.fract]
        push_cast
        ring
      rw [hrew]
      linarith
  rcases h12 with hlt | hgt
  · exact haux j1 j2 hlt heq
  · exact haux j2 j1 hgt heq.symm

-- Step 6: Lie algebra generation of su(4) (purely algebraic)

def comm (X Y : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := X * Y - Y * X

def B4 : Matrix (Fin 4) (Fin 4) ℂ := !![
  0, (-2 / 9 : ℂ), (-4 / 9 : ℂ), 0;
  (2 / 9 : ℂ), 0, 0, 0;
  (4 / 9 : ℂ), 0, 0, 0;
  0, 0, 0, 0]

def B5 : Matrix (Fin 4) (Fin 4) ℂ := !![
  0, 0, (4 / 9 : ℂ), (-2 / 9 : ℂ);
  0, 0, 0, 0;
  (-4 / 9 : ℂ), 0, 0, 0;
  (2 / 9 : ℂ), 0, 0, 0]

def B6 : Matrix (Fin 4) (Fin 4) ℂ := !![
  0, 0, (-4 / 9 : ℂ), 0;
  0, 0, (-2 / 9 : ℂ), 0;
  (4 / 9 : ℂ), (2 / 9 : ℂ), 0, 0;
  0, 0, 0, 0]

def B7 : Matrix (Fin 4) (Fin 4) ℂ := !![
  0, 0, (-4 / 9 : ℂ), 0;
  0, 0, 0, 0;
  (4 / 9 : ℂ), 0, 0, (2 / 9 : ℂ);
  0, 0, (-2 / 9 : ℂ), 0]

def B8 : Matrix (Fin 4) (Fin 4) ℂ := !![
  0, (2 / 9 : ℂ) * Complex.I, (4 / 9 : ℂ) * Complex.I, 0;
  (2 / 9 : ℂ) * Complex.I, 0, 0, 0;
  (4 / 9 : ℂ) * Complex.I, 0, 0, 0;
  0, 0, 0, 0]

def B9 : Matrix (Fin 4) (Fin 4) ℂ := !![
  0, 0, (-4 / 9 : ℂ) * Complex.I, 0;
  0, 0, 0, 0;
  (-4 / 9 : ℂ) * Complex.I, 0, 0, 0;
  0, 0, 0, 0]

def B13 : Matrix (Fin 4) (Fin 4) ℂ := !![
  0, 0, (-4 / 9 : ℂ), 0;
  0, 0, 0, 0;
  (4 / 9 : ℂ), 0, 0, 0;
  0, 0, 0, 0]

def rMat (j k : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.single j k 1 - Matrix.single k j 1

def sMat (j k : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.single j k Complex.I + Matrix.single k j Complex.I

def dMat : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => Matrix.diagonal ![Complex.I, -Complex.I, 0, 0]
  | 1 => Matrix.diagonal ![0, Complex.I, -Complex.I, 0]
  | 2 => Matrix.diagonal ![0, 0, Complex.I, -Complex.I]

lemma comm_A_eq (i j : Fin 4) : comm (A i) (A j) = -(P i * P j - P j * P i) := by
  simp only [comm, A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, one_mul,
    mul_one, smul_sub]
  have h1 : Complex.I * (1 / 4 : ℂ) * Complex.I = -(1 / 4 : ℂ) := by
    rw [mul_comm _ Complex.I, ← mul_assoc, Complex.I_mul_I]; ring
  have h2 : Complex.I * (Complex.I * (1 / 4 : ℂ)) = -(1 / 4 : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  rw [h1, h2, Complex.I_mul_I]
  simp only [neg_one_smul, neg_neg, one_smul]
  abel

lemma comm_X_A (X : Matrix (Fin 4) (Fin 4) ℂ) (k : Fin 4) :
    comm X (A k) = Complex.I • (X * P k - P k * X) := by
  simp only [comm, A, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_one, one_mul,
    smul_sub]
  abel

lemma B4_eq : comm (A 0) (A 1) = B4 := by
  rw [comm_A_eq, P, P, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec]
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [B4, dotProduct, vC, vR, Matrix.vecMulVec_apply, Fin.sum_univ_four]
    try norm_num

lemma B5_eq : comm (A 0) (A 3) = B5 := by
  rw [comm_A_eq, P, P, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec]
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [B5, dotProduct, vC, vR, Matrix.vecMulVec_apply, Fin.sum_univ_four]
    try norm_num

lemma B6_eq : comm (A 1) (A 2) = B6 := by
  rw [comm_A_eq, P, P, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec]
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [B6, dotProduct, vC, vR, Matrix.vecMulVec_apply, Fin.sum_univ_four]
    try norm_num

lemma B7_eq : comm (A 2) (A 3) = B7 := by
  rw [comm_A_eq, P, P, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec]
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [B7, dotProduct, vC, vR, Matrix.vecMulVec_apply, Fin.sum_univ_four]
    try norm_num

lemma B8_eq : comm B4 (A 0) = B8 := by
  rw [comm_X_A]
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [B4, B8, P, vC, vR, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply,
      Fin.sum_univ_four]
    try ring

lemma B9_eq : comm B4 (A 2) = B9 := by
  rw [comm_X_A]
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [B4, B9, P, vC, vR, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply,
      Fin.sum_univ_four]
    try ring

lemma B13_eq : comm B8 (A 2) = B13 := by
  rw [comm_X_A]
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [B8, B13, P, vC, vR, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply,
      Fin.sum_univ_four]
    try (ring_nf; simp [Complex.I_sq]; ring)

lemma s02_eq : (-9 / 4 : ℝ) • B9 = sMat 0 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [B9, sMat, Matrix.single, Complex.real_smul]
    try ring

lemma r02_eq : (-9 / 4 : ℝ) • B13 = rMat 0 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [B13, rMat, Matrix.single, Complex.real_smul]
    try norm_num

lemma r01_eq : (-9 / 2 : ℝ) • B4 + (9 / 2 : ℝ) • B13 = rMat 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [B4, B13, rMat, Matrix.single, Complex.real_smul]
    try norm_num

lemma r03_eq : (-9 / 2 : ℝ) • B5 + (-9 / 2 : ℝ) • B13 = rMat 0 3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [B5, B13, rMat, Matrix.single, Complex.real_smul]
    try norm_num

lemma r12_eq : (-9 / 2 : ℝ) • B6 + (9 / 2 : ℝ) • B13 = rMat 1 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [B6, B13, rMat, Matrix.single, Complex.real_smul]
    try norm_num

lemma r23_eq : (9 / 2 : ℝ) • B7 + (-9 / 2 : ℝ) • B13 = rMat 2 3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [B7, B13, rMat, Matrix.single, Complex.real_smul]
    try norm_num

lemma r13_eq : (-1 : ℝ) • comm (rMat 0 1) (rMat 0 3) = rMat 1 3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [comm, rMat, Matrix.single, Matrix.mul_apply, Fin.sum_univ_four, Complex.real_smul]

lemma s01_eq : comm (rMat 1 2) (sMat 0 2) = sMat 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [comm, rMat, sMat, Matrix.single, Matrix.mul_apply, Fin.sum_univ_four]

lemma s03_eq : (-1 : ℝ) • comm (rMat 2 3) (sMat 0 2) = sMat 0 3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [comm, rMat, sMat, Matrix.single, Matrix.mul_apply, Fin.sum_univ_four, Complex.real_smul]

lemma s12_eq : (-1 : ℝ) • comm (rMat 0 1) (sMat 0 2) = sMat 1 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [comm, rMat, sMat, Matrix.single, Matrix.mul_apply, Fin.sum_univ_four, Complex.real_smul]

lemma s13_eq : (-1 : ℝ) • comm (rMat 0 1) (sMat 0 3) = sMat 1 3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [comm, rMat, sMat, Matrix.single, Matrix.mul_apply, Fin.sum_univ_four, Complex.real_smul]

lemma s23_eq : (-1 : ℝ) • comm (rMat 0 3) (sMat 0 2) = sMat 2 3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [comm, rMat, sMat, Matrix.single, Matrix.mul_apply, Fin.sum_univ_four, Complex.real_smul]

lemma d0_eq : (1 / 2 : ℝ) • comm (rMat 0 1) (sMat 0 1) = dMat 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [comm, rMat, sMat, dMat, Matrix.single, Matrix.mul_apply, Fin.sum_univ_four,
      Complex.real_smul]
    try ring

lemma d1_eq : (1 / 2 : ℝ) • comm (rMat 1 2) (sMat 1 2) = dMat 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [comm, rMat, sMat, dMat, Matrix.single, Matrix.mul_apply, Fin.sum_univ_four,
      Complex.real_smul]
    try ring

lemma d2_eq : (1 / 2 : ℝ) • comm (rMat 2 3) (sMat 2 3) = dMat 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [comm, rMat, sMat, dMat, Matrix.single, Matrix.mul_apply, Fin.sum_univ_four,
      Complex.real_smul]
    try ring

lemma su4_decomp (X : Matrix (Fin 4) (Fin 4) ℂ) (hskew : X.conjTranspose = -X) (htr : X.trace = 0) :
    X =
      (X 0 0).im • dMat 0 +
      ((X 0 0).im + (X 1 1).im) • dMat 1 +
      ((X 0 0).im + (X 1 1).im + (X 2 2).im) • dMat 2 +
      (X 0 1).re • rMat 0 1 + (X 0 2).re • rMat 0 2 + (X 0 3).re • rMat 0 3 +
      (X 1 2).re • rMat 1 2 + (X 1 3).re • rMat 1 3 + (X 2 3).re • rMat 2 3 +
      (X 0 1).im • sMat 0 1 + (X 0 2).im • sMat 0 2 + (X 0 3).im • sMat 0 3 +
      (X 1 2).im • sMat 1 2 + (X 1 3).im • sMat 1 3 + (X 2 3).im • sMat 2 3 := by
  have hentry : ∀ i j : Fin 4, star (X j i) = -X i j := fun i j => by
    have h := congrFun (congrFun hskew i) j
    simpa [Matrix.conjTranspose_apply] using h
  have hre_diag : ∀ i : Fin 4, (X i i).re = 0 := fun i => by
    have h := congrArg Complex.re (hentry i i)
    simp at h
    linarith
  have hre_off : ∀ i j : Fin 4, (X j i).re = -(X i j).re := fun i j => by
    have h := congrArg Complex.re (hentry i j)
    simpa using h
  have him_off : ∀ i j : Fin 4, (X j i).im = (X i j).im := fun i j => by
    have h := congrArg Complex.im (hentry i j)
    simp at h
    linarith
  have htr_im : (X 0 0).im + (X 1 1).im + (X 2 2).im + (X 3 3).im = 0 := by
    have h := congrArg Complex.im htr
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four] at h
    linarith
  ext i j
  apply Complex.ext <;>
  · fin_cases i <;> fin_cases j <;>
    · simp [dMat, rMat, sMat, Matrix.single, Complex.real_smul]
      try linarith [hre_diag 0, hre_diag 1, hre_diag 2, hre_diag 3,
        hre_off 0 1, hre_off 0 2, hre_off 0 3, hre_off 1 2, hre_off 1 3, hre_off 2 3,
        him_off 0 1, him_off 0 2, him_off 0 3, him_off 1 2, him_off 1 3, him_off 2 3, htr_im]

-- Step 4, 5, 7 in Frobenius norm topology, then transfer to standard topology

section Frobenius

open scoped Matrix.Norms.Frobenius

lemma frob_norm_sq_eq_trace (X : Matrix (Fin 4) (Fin 4) ℂ) :
    ‖X‖ ^ 2 = ((X.conjTranspose * X).trace).re := by
  have hdef := Matrix.frobenius_norm_def X
  have hnonneg : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖X i j‖ ^ (2 : ℝ) := by
    apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _; positivity
  have hsq : ‖X‖ ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, ‖X i j‖ ^ 2 := by
    rw [hdef, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
    norm_num
  rw [hsq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma frob_norm_unitary_mul {W : Matrix (Fin 4) (Fin 4) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    (X : Matrix (Fin 4) (Fin 4) ℂ) : ‖W * X‖ = ‖X‖ := by
  have hW' : W.conjTranspose * W = 1 := (Matrix.mem_unitaryGroup_iff').mp hW
  have hsq : ‖W * X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [frob_norm_sq_eq_trace, frob_norm_sq_eq_trace, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc W.conjTranspose W X, hW', one_mul]
  nlinarith [norm_nonneg (W * X), norm_nonneg X]

lemma frob_norm_mul_unitary {W : Matrix (Fin 4) (Fin 4) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    (X : Matrix (Fin 4) (Fin 4) ℂ) : ‖X * W‖ = ‖X‖ := by
  have hW' : W * W.conjTranspose = 1 := (Matrix.mem_unitaryGroup_iff).mp hW
  have hsq : ‖X * W‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [frob_norm_sq_eq_trace, frob_norm_sq_eq_trace, Matrix.conjTranspose_mul]
    have htr : (W.conjTranspose * X.conjTranspose * (X * W)).trace = (X.conjTranspose * X).trace := by
      calc (W.conjTranspose * X.conjTranspose * (X * W)).trace
          = (W.conjTranspose * (X.conjTranspose * X * W)).trace := by simp [Matrix.mul_assoc]
        _ = (X.conjTranspose * X * W * W.conjTranspose).trace := Matrix.trace_mul_comm W.conjTranspose _
        _ = (X.conjTranspose * X * (W * W.conjTranspose)).trace := by simp [Matrix.mul_assoc]
        _ = (X.conjTranspose * X).trace := by rw [hW', mul_one]
    rw [htr]
  nlinarith [norm_nonneg (X * W), norm_nonneg X]

lemma frob_norm_entry_le (X : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) : ‖X i j‖ ≤ ‖X‖ := by
  have hdef := Matrix.frobenius_norm_def X
  have hnonneg : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4, ‖X a b‖ ^ (2 : ℝ) := by
    apply Finset.sum_nonneg; intro a _; apply Finset.sum_nonneg; intro b _; positivity
  have hsq : ‖X‖ ^ 2 = ∑ a : Fin 4, ∑ b : Fin 4, ‖X a b‖ ^ 2 := by
    rw [hdef, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
    norm_num
  have hi : ∑ b : Fin 4, ‖X i b‖ ^ 2 ≤ ∑ a : Fin 4, ∑ b : Fin 4, ‖X a b‖ ^ 2 :=
    Finset.single_le_sum (f := fun a : Fin 4 => ∑ b : Fin 4, ‖X a b‖ ^ 2)
      (fun a _ => Finset.sum_nonneg (fun b _ => by positivity)) (Finset.mem_univ i)
  have hj : ‖X i j‖ ^ 2 ≤ ∑ b : Fin 4, ‖X i b‖ ^ 2 :=
    Finset.single_le_sum (f := fun b : Fin 4 => ‖X i b‖ ^ 2) (fun b _ => by positivity) (Finset.mem_univ j)
  nlinarith [norm_nonneg (X i j), norm_nonneg X]

lemma norm_pow_le_of_pos (Z : Matrix (Fin 4) (Fin 4) ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖Z ^ n‖ ≤ ‖Z‖ ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [pow_succ, pow_succ]
      calc ‖Z ^ (m + 1) * Z‖ ≤ ‖Z ^ (m + 1)‖ * ‖Z‖ := norm_mul_le _ _
        _ ≤ ‖Z‖ ^ (m + 1) * ‖Z‖ := mul_le_mul_of_nonneg_right (ih (by omega)) (norm_nonneg Z)

noncomputable def mexp (X : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  @NormedSpace.exp (Matrix (Fin 4) (Fin 4) ℂ) _
    Matrix.frobeniusNormedRing.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ X

lemma mexp_zero : mexp 0 = 1 :=
  @NormedSpace.exp_zero (Matrix (Fin 4) (Fin 4) ℂ) _
    Matrix.frobeniusNormedRing.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _

lemma mexp_add_of_commute {A B : Matrix (Fin 4) (Fin 4) ℂ} (h : Commute A B) :
    mexp (A + B) = mexp A * mexp B :=
  @NormedSpace.exp_add_of_commute (Matrix (Fin 4) (Fin 4) ℂ) Matrix.frobeniusNormedRing _ _ A B h

lemma mexp_nsmul (n : ℕ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    mexp (n • A) = mexp A ^ n :=
  @NormedSpace.exp_nsmul (Matrix (Fin 4) (Fin 4) ℂ) Matrix.frobeniusNormedRing _ _ n A

lemma mexp_units_conj (u : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    mexp ((u : Matrix (Fin 4) (Fin 4) ℂ) * A * ((u⁻¹ : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) : Matrix (Fin 4) (Fin 4) ℂ)) =
      (u : Matrix (Fin 4) (Fin 4) ℂ) * mexp A * ((u⁻¹ : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) : Matrix (Fin 4) (Fin 4) ℂ) :=
  @NormedSpace.exp_units_conj (Matrix (Fin 4) (Fin 4) ℂ) Matrix.frobeniusNormedRing _ _ u A

lemma mexp_series_approx (X : Matrix (Fin 4) (Fin 4) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      ‖(∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • X ^ i) - mexp X‖ < ε := by
  have htend := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X).tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  exact ⟨N, fun n hn => by simpa [dist_eq_norm, mexp] using hN n hn⟩

lemma exp_tail_bound (Z : Matrix (Fin 4) (Fin 4) ℂ) (hZ : ‖Z‖ ≤ 1) :
    ‖mexp Z - 1 - Z‖ ≤ Real.exp 1 * ‖Z‖ ^ 2 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N, hN⟩ := mexp_series_approx Z hε
  set n := max N 2
  have hnN : N ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := le_max_right _ _
  have happrox := hN n hnN
  set S := ∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • Z ^ i
  have hS_split : S - 1 - Z =
      ∑ k ∈ Finset.range (n - 2), ((Nat.factorial (2 + k) : ℝ)⁻¹) • Z ^ (2 + k) := by
    have hn_eq : n = 2 + (n - 2) := (Nat.add_sub_of_le hn2).symm
    have h1 : S = ∑ i ∈ Finset.range 2, ((Nat.factorial i : ℝ)⁻¹) • Z ^ i +
        ∑ k ∈ Finset.range (n - 2), ((Nat.factorial (2 + k) : ℝ)⁻¹) • Z ^ (2 + k) := by
      simp only [S]
      conv_lhs => rw [hn_eq]
      rw [Finset.sum_range_add]
    have h2 : ∑ i ∈ Finset.range 2, ((Nat.factorial i : ℝ)⁻¹) • Z ^ i = 1 + Z := by
      simp [Finset.sum_range_succ]
    rw [h1, h2]
    abel
  have hS_bound : ‖S - 1 - Z‖ ≤ Real.exp 1 * ‖Z‖ ^ 2 := by
    rw [hS_split]
    calc ‖∑ k ∈ Finset.range (n - 2), ((Nat.factorial (2 + k) : ℝ)⁻¹) • Z ^ (2 + k)‖
        ≤ ∑ k ∈ Finset.range (n - 2), ‖((Nat.factorial (2 + k) : ℝ)⁻¹) • Z ^ (2 + k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n - 2), ‖Z‖ ^ 2 * ((1 : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
          apply Finset.sum_le_sum; intro k _
          rw [norm_smul, Real.norm_of_nonneg (by positivity), one_pow, one_div]
          have hpow : ‖Z ^ (2 + k)‖ ≤ ‖Z‖ ^ 2 := by
            calc ‖Z ^ (2 + k)‖ ≤ ‖Z‖ ^ (2 + k) := norm_pow_le_of_pos Z (by omega)
              _ = ‖Z‖ ^ 2 * ‖Z‖ ^ k := by rw [pow_add]
              _ ≤ ‖Z‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg Z) hZ) (by positivity)
              _ = ‖Z‖ ^ 2 := mul_one _
          have hfac : (Nat.factorial (2 + k) : ℝ)⁻¹ ≤ (Nat.factorial k : ℝ)⁻¹ := by
            apply inv_anti₀ (by positivity)
            exact_mod_cast Nat.factorial_le (by omega)
          calc (Nat.factorial (2 + k) : ℝ)⁻¹ * ‖Z ^ (2 + k)‖
              ≤ (Nat.factorial k : ℝ)⁻¹ * ‖Z‖ ^ 2 := mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
            _ = ‖Z‖ ^ 2 * (Nat.factorial k : ℝ)⁻¹ := mul_comm _ _
      _ = ‖Z‖ ^ 2 * ∑ k ∈ Finset.range (n - 2), (1 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ ‖Z‖ ^ 2 * Real.exp 1 := by
          exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg zero_le_one (n - 2)) (by positivity)
      _ = Real.exp 1 * ‖Z‖ ^ 2 := mul_comm _ _
  have htri : ‖mexp Z - 1 - Z‖ ≤ ‖S - 1 - Z‖ + ‖S - mexp Z‖ := by
    have h1 : mexp Z - 1 - Z = (S - 1 - Z) + (mexp Z - S) := by abel
    rw [h1, norm_sub_rev S (mexp Z)]
    exact norm_add_le _ _
  linarith

lemma frob_norm_conjTranspose (X : Matrix (Fin 4) (Fin 4) ℂ) : ‖X.conjTranspose‖ = ‖X‖ := by
  have hsq : ‖X.conjTranspose‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [frob_norm_sq_eq_trace, frob_norm_sq_eq_trace, Matrix.conjTranspose_conjTranspose,
      Matrix.trace_mul_comm]
  nlinarith [norm_nonneg X.conjTranspose, norm_nonneg X]

lemma exp_conjTranspose_frob (X : Matrix (Fin 4) (Fin 4) ℂ) :
    mexp X.conjTranspose = (mexp X).conjTranspose := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨N1, hN1⟩ := mexp_series_approx X.conjTranspose (half_pos hε)
  obtain ⟨N2, hN2⟩ := mexp_series_approx X (half_pos hε)
  set n := max N1 N2
  have h1 := hN1 n (le_max_left _ _)
  have h2 := hN2 n (le_max_right _ _)
  have hsum_eq : (∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • X ^ i).conjTranspose =
      ∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • X.conjTranspose ^ i := by
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_pow]
    simp
  rw [dist_eq_norm]
  have h2' : ‖(∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • X.conjTranspose ^ i) -
      (mexp X).conjTranspose‖ < ε / 2 := by
    rw [← hsum_eq, ← Matrix.conjTranspose_sub, frob_norm_conjTranspose]
    exact h2
  calc ‖mexp X.conjTranspose - (mexp X).conjTranspose‖
      = ‖(mexp X.conjTranspose - ∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • X.conjTranspose ^ i) +
          ((∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • X.conjTranspose ^ i) - (mexp X).conjTranspose)‖ := by
        congr 1; abel
    _ ≤ ‖mexp X.conjTranspose - ∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • X.conjTranspose ^ i‖ +
        ‖(∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • X.conjTranspose ^ i) - (mexp X).conjTranspose‖ :=
        norm_add_le _ _
    _ = ‖(∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • X.conjTranspose ^ i) - mexp X.conjTranspose‖ +
        ‖(∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • X.conjTranspose ^ i) - (mexp X).conjTranspose‖ := by
        rw [norm_sub_rev]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1.le h2'.le
    _ = ε := add_halves ε

lemma exp_diagonal_frob (v : Fin 4 → ℂ) :
    mexp (Matrix.diagonal v) = Matrix.diagonal (fun i => Complex.exp (v i)) := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨N1, hN1⟩ := mexp_series_approx (Matrix.diagonal v) (half_pos hε)
  have hc : ∀ i : Fin 4, ∃ N : ℕ, ∀ n ≥ N,
      ‖(∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (v i) ^ k) - Complex.exp (v i)‖ < ε / 8 := by
    intro i
    have htend : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (v i) ^ k)
        Filter.atTop (nhds (Complex.exp (v i))) := by
      have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (v i)).tendsto_sum_nat
      simpa [Complex.exp_eq_exp_ℂ] using h
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (ε / 8) (by positivity)
    exact ⟨N, fun n hn => by simpa [dist_eq_norm] using hN n hn⟩
  choose Nf hNf using hc
  set n := max N1 (Finset.univ.sup Nf)
  have h1 := hN1 n (le_max_left _ _)
  have hdiag_sum : ∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (Matrix.diagonal v) ^ k =
      Matrix.diagonal (fun i => ∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (v i) ^ k) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_pow, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have h2 : ‖Matrix.diagonal (fun i => ∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (v i) ^ k) -
      Matrix.diagonal (fun i => Complex.exp (v i))‖ < ε / 2 := by
    have hsub : Matrix.diagonal (fun i => ∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (v i) ^ k) -
        Matrix.diagonal (fun i => Complex.exp (v i)) =
        Matrix.diagonal (fun i => (∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (v i) ^ k) - Complex.exp (v i)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsub]
    have hsq : ‖Matrix.diagonal (fun i => (∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (v i) ^ k) - Complex.exp (v i))‖ ^ 2 <
        (ε / 2) ^ 2 := by
      rw [frob_norm_sq_eq_trace]
      have htr : ((Matrix.diagonal (fun i => (∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (v i) ^ k) - Complex.exp (v i))).conjTranspose *
          Matrix.diagonal (fun i => (∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (v i) ^ k) - Complex.exp (v i))).trace.re =
          ∑ i : Fin 4, ‖(∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (v i) ^ k) - Complex.exp (v i)‖ ^ 2 := by
        simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
          Complex.re_sum, Pi.star_apply, Complex.star_def]
        apply Finset.sum_congr rfl; intro i _
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [htr]
      have hbound : ∀ i : Fin 4, ‖(∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (v i) ^ k) - Complex.exp (v i)‖ ^ 2 <
          (ε / 8) ^ 2 := fun i => by
        have hi := hNf i n (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _))
        nlinarith [norm_nonneg ((∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (v i) ^ k) - Complex.exp (v i))]
      have hsum_lt : ∑ i : Fin 4, ‖(∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (v i) ^ k) - Complex.exp (v i)‖ ^ 2 <
          ∑ _i : Fin 4, (ε / 8) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hbound i)
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_lt
      nlinarith
    nlinarith [norm_nonneg (Matrix.diagonal (fun i => (∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (v i) ^ k) - Complex.exp (v i)))]
  rw [dist_eq_norm]
  calc ‖mexp (Matrix.diagonal v) - Matrix.diagonal (fun i => Complex.exp (v i))‖
      = ‖(mexp (Matrix.diagonal v) - ∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (Matrix.diagonal v) ^ k) +
          ((∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (Matrix.diagonal v) ^ k) -
            Matrix.diagonal (fun i => Complex.exp (v i)))‖ := by congr 1; abel
    _ ≤ ‖mexp (Matrix.diagonal v) - ∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (Matrix.diagonal v) ^ k‖ +
        ‖(∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (Matrix.diagonal v) ^ k) -
          Matrix.diagonal (fun i => Complex.exp (v i))‖ := norm_add_le _ _
    _ = ‖(∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (Matrix.diagonal v) ^ k) - mexp (Matrix.diagonal v)‖ +
        ‖Matrix.diagonal (fun i => ∑ k ∈ Finset.range n, ((Nat.factorial k : ℝ)⁻¹) • (v i) ^ k) -
          Matrix.diagonal (fun i => Complex.exp (v i))‖ := by rw [norm_sub_rev, hdiag_sum]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1.le h2.le
    _ = ε := add_halves ε

lemma pow_sub_pow_norm_le (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    ∀ m : ℕ, ‖A ^ (m + 1) - B ^ (m + 1)‖ ≤ ((m + 1 : ℕ) : ℝ) * (max ‖A‖ ‖B‖) ^ m * ‖A - B‖
  | 0 => by simp
  | m + 1 => by
    set R := max ‖A‖ ‖B‖
    have hA : ‖A‖ ≤ R := le_max_left _ _
    have hB : ‖B‖ ≤ R := le_max_right _ _
    have hR : 0 ≤ R := le_trans (norm_nonneg A) hA
    have hdecomp : A ^ (m + 2) - B ^ (m + 2) = A * (A ^ (m + 1) - B ^ (m + 1)) + (A - B) * B ^ (m + 1) := by
      have hA2 : A ^ (m + 2) = A * A ^ (m + 1) := pow_succ' A (m + 1)
      have hB2 : B ^ (m + 2) = B * B ^ (m + 1) := pow_succ' B (m + 1)
      rw [hA2, hB2, mul_sub, sub_mul]; abel
    have h1 : ‖A * (A ^ (m + 1) - B ^ (m + 1))‖ ≤ R * (((m + 1 : ℕ) : ℝ) * R ^ m * ‖A - B‖) := by
      calc ‖A * (A ^ (m + 1) - B ^ (m + 1))‖
          ≤ ‖A‖ * ‖A ^ (m + 1) - B ^ (m + 1)‖ := norm_mul_le _ _
        _ ≤ R * (((m + 1 : ℕ) : ℝ) * R ^ m * ‖A - B‖) :=
            mul_le_mul hA (pow_sub_pow_norm_le A B m) (norm_nonneg _) hR
    have h2 : ‖(A - B) * B ^ (m + 1)‖ ≤ ‖A - B‖ * R ^ (m + 1) := by
      calc ‖(A - B) * B ^ (m + 1)‖
          ≤ ‖A - B‖ * ‖B ^ (m + 1)‖ := norm_mul_le _ _
        _ ≤ ‖A - B‖ * ‖B‖ ^ (m + 1) :=
            mul_le_mul_of_nonneg_left (norm_pow_le_of_pos B (by omega)) (norm_nonneg _)
        _ ≤ ‖A - B‖ * R ^ (m + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg B) hB _) (norm_nonneg _)
    calc ‖A ^ (m + 2) - B ^ (m + 2)‖
        = ‖A * (A ^ (m + 1) - B ^ (m + 1)) + (A - B) * B ^ (m + 1)‖ := by rw [hdecomp]
      _ ≤ ‖A * (A ^ (m + 1) - B ^ (m + 1))‖ + ‖(A - B) * B ^ (m + 1)‖ := norm_add_le _ _
      _ ≤ R * (((m + 1 : ℕ) : ℝ) * R ^ m * ‖A - B‖) + ‖A - B‖ * R ^ (m + 1) := add_le_add h1 h2
      _ = ((m + 2 : ℕ) : ℝ) * R ^ (m + 1) * ‖A - B‖ := by push_cast; ring

lemma exp_sub_norm_le (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    ‖mexp A - mexp B‖ ≤ Real.exp (max ‖A‖ ‖B‖) * ‖A - B‖ := by
  set R := max ‖A‖ ‖B‖
  have hR : 0 ≤ R := le_trans (norm_nonneg A) (le_max_left _ _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N1, hN1⟩ := mexp_series_approx A (half_pos hε)
  obtain ⟨N2, hN2⟩ := mexp_series_approx B (half_pos hε)
  set n := max (max N1 N2) 1
  have h1 := hN1 n (le_trans (le_max_left _ _) (le_max_left _ _))
  have h2 := hN2 n (le_trans (le_max_right _ _) (le_max_left _ _))
  have hn1 : 1 ≤ n := le_max_right _ _
  set SA := ∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • A ^ i
  set SB := ∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • B ^ i
  have hSA_SB : SA - SB =
      ∑ m ∈ Finset.range (n - 1), ((Nat.factorial (1 + m) : ℝ)⁻¹) • (A ^ (1 + m) - B ^ (1 + m)) := by
    have hn_eq : n = 1 + (n - 1) := (Nat.add_sub_of_le hn1).symm
    have hsub : SA - SB = ∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • (A ^ i - B ^ i) := by
      simp only [SA, SB, ← Finset.sum_sub_distrib, smul_sub]
    rw [hsub]
    conv_lhs => rw [hn_eq]
    rw [Finset.sum_range_add]
    simp [Finset.sum_range_one]
  have hS_bound : ‖SA - SB‖ ≤ Real.exp R * ‖A - B‖ := by
    rw [hSA_SB]
    calc ‖∑ m ∈ Finset.range (n - 1), ((Nat.factorial (1 + m) : ℝ)⁻¹) • (A ^ (1 + m) - B ^ (1 + m))‖
        ≤ ∑ m ∈ Finset.range (n - 1), ‖((Nat.factorial (1 + m) : ℝ)⁻¹) • (A ^ (1 + m) - B ^ (1 + m))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (n - 1), (R ^ m / (Nat.factorial m : ℝ)) * ‖A - B‖ := by
          apply Finset.sum_le_sum; intro m _
          rw [add_comm 1 m, norm_smul, Real.norm_of_nonneg (by positivity)]
          have hfac : ((Nat.factorial (m + 1) : ℝ)⁻¹) * ((m + 1 : ℕ) : ℝ) = (Nat.factorial m : ℝ)⁻¹ := by
            rw [Nat.factorial_succ]
            push_cast
            have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
            have hmf : (Nat.factorial m : ℝ) ≠ 0 := by positivity
            field_simp
          calc (Nat.factorial (m + 1) : ℝ)⁻¹ * ‖A ^ (m + 1) - B ^ (m + 1)‖
              ≤ (Nat.factorial (m + 1) : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) * R ^ m * ‖A - B‖) :=
                mul_le_mul_of_nonneg_left (pow_sub_pow_norm_le A B m) (by positivity)
            _ = ((Nat.factorial (m + 1) : ℝ)⁻¹ * ((m + 1 : ℕ) : ℝ)) * R ^ m * ‖A - B‖ := by ring
            _ = (R ^ m / (Nat.factorial m : ℝ)) * ‖A - B‖ := by rw [hfac, div_eq_mul_inv]; ring
      _ = (∑ m ∈ Finset.range (n - 1), R ^ m / (Nat.factorial m : ℝ)) * ‖A - B‖ := by
          rw [← Finset.sum_mul]
      _ ≤ Real.exp R * ‖A - B‖ :=
          mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg hR (n - 1)) (norm_nonneg _)
  have htri : ‖mexp A - mexp B‖ ≤ ‖SA - SB‖ + ‖SA - mexp A‖ + ‖SB - mexp B‖ := by
    have heq : mexp A - mexp B = (SA - SB) + (mexp A - SA) + (SB - mexp B) := by abel
    rw [heq, norm_sub_rev SA (mexp A)]
    linarith [norm_add_le ((SA - SB) + (mexp A - SA)) (SB - mexp B),
      norm_add_le (SA - SB) (mexp A - SA)]
  linarith

lemma exp_mem_unitary_of_skew {Z : Matrix (Fin 4) (Fin 4) ℂ} (hZ : Z.conjTranspose = -Z) :
    mexp Z ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← exp_conjTranspose_frob, hZ,
    ← mexp_add_of_commute (Commute.neg_right (Commute.refl Z)), add_neg_cancel, mexp_zero]

lemma unitary_pow_sub_norm_le {W₁ W₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (hW₁ : W₁ ∈ Matrix.unitaryGroup (Fin 4) ℂ) (hW₂ : W₂ ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    ∀ n : ℕ, ‖W₁ ^ n - W₂ ^ n‖ ≤ n * ‖W₁ - W₂‖
  | 0 => by simp
  | n + 1 => by
    have hdecomp : W₁ ^ (n + 1) - W₂ ^ (n + 1) = W₁ * (W₁ ^ n - W₂ ^ n) + (W₁ - W₂) * W₂ ^ n := by
      rw [pow_succ', pow_succ', mul_sub, sub_mul]
      abel
    calc ‖W₁ ^ (n + 1) - W₂ ^ (n + 1)‖
        = ‖W₁ * (W₁ ^ n - W₂ ^ n) + (W₁ - W₂) * W₂ ^ n‖ := by rw [hdecomp]
      _ ≤ ‖W₁ * (W₁ ^ n - W₂ ^ n)‖ + ‖(W₁ - W₂) * W₂ ^ n‖ := norm_add_le _ _
      _ = ‖W₁ ^ n - W₂ ^ n‖ + ‖W₁ - W₂‖ := by
          rw [frob_norm_unitary_mul hW₁, frob_norm_mul_unitary (Submonoid.pow_mem _ hW₂ n)]
      _ ≤ n * ‖W₁ - W₂‖ + ‖W₁ - W₂‖ := by linarith [unitary_pow_sub_norm_le hW₁ hW₂ n]
      _ = ((n + 1 : ℕ) : ℝ) * ‖W₁ - W₂‖ := by push_cast; ring

lemma trotter_skew {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : X.conjTranspose = -X) (hY : Y.conjTranspose = -Y) :
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
      ‖(mexp (((n : ℝ)⁻¹) • X) * mexp (((n : ℝ)⁻¹) • Y)) ^ n -
        mexp (X + Y)‖ < ε := by
  intro ε hε
  set M : ℝ := max 1 (‖X‖ + ‖Y‖)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMX : ‖X‖ ≤ M := le_trans (by linarith [norm_nonneg Y]) (le_max_right _ _)
  have hMY : ‖Y‖ ≤ M := le_trans (by linarith [norm_nonneg X]) (le_max_right _ _)
  have hMXY : ‖X + Y‖ ≤ M := le_trans (norm_add_le X Y) (le_max_right _ _)
  have h1norm : ‖(1 : Matrix (Fin 4) (Fin 4) ℂ)‖ ≤ 2 := by
    have hsq : ‖(1 : Matrix (Fin 4) (Fin 4) ℂ)‖ ^ 2 = 4 := by
      rw [frob_norm_sq_eq_trace]
      simp [Matrix.trace_one, Fintype.card_fin]
    nlinarith [norm_nonneg (1 : Matrix (Fin 4) (Fin 4) ℂ)]
  set C : ℝ := M ^ 2 + Real.exp 1 * M ^ 2 * (3 + Real.exp 1) + 3 * Real.exp 1 * M ^ 2 + Real.exp 1 * M ^ 2
  have hCpos : 0 < C := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max M (C / ε))
  refine ⟨n, ?_⟩
  have hn_gt_M : M < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hn_gt_C : C / ε < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hinv_M : (n : ℝ)⁻¹ * M ≤ 1 := by
    rw [inv_mul_le_iff₀ hn_pos]; linarith
  set a := ((n : ℝ)⁻¹) • X
  set b := ((n : ℝ)⁻¹) • Y
  have ha_norm : ‖a‖ ≤ (n : ℝ)⁻¹ * M := by
    rw [norm_smul, Real.norm_of_nonneg hinv_pos.le]
    exact mul_le_mul_of_nonneg_left hMX hinv_pos.le
  have hb_norm : ‖b‖ ≤ (n : ℝ)⁻¹ * M := by
    rw [norm_smul, Real.norm_of_nonneg hinv_pos.le]
    exact mul_le_mul_of_nonneg_left hMY hinv_pos.le
  have hab_norm : ‖a + b‖ ≤ (n : ℝ)⁻¹ * M := by
    rw [← smul_add, norm_smul, Real.norm_of_nonneg hinv_pos.le]
    exact mul_le_mul_of_nonneg_left hMXY hinv_pos.le
  have hEa := exp_tail_bound a (le_trans ha_norm hinv_M)
  have hEb := exp_tail_bound b (le_trans hb_norm hinv_M)
  have hEab := exp_tail_bound (a + b) (le_trans hab_norm hinv_M)
  set Ea := mexp a - 1 - a
  set Eb := mexp b - 1 - b
  set Eab := mexp (a + b) - 1 - (a + b)
  have hEa_le : ‖Ea‖ ≤ Real.exp 1 * ((n : ℝ)⁻¹ * M) ^ 2 := by
    calc ‖Ea‖ ≤ Real.exp 1 * ‖a‖ ^ 2 := hEa
      _ ≤ Real.exp 1 * ((n : ℝ)⁻¹ * M) ^ 2 := by
          gcongr
  have hEb_le : ‖Eb‖ ≤ Real.exp 1 * ((n : ℝ)⁻¹ * M) ^ 2 := by
    calc ‖Eb‖ ≤ Real.exp 1 * ‖b‖ ^ 2 := hEb
      _ ≤ Real.exp 1 * ((n : ℝ)⁻¹ * M) ^ 2 := by
          gcongr
  have hEab_le : ‖Eab‖ ≤ Real.exp 1 * ((n : ℝ)⁻¹ * M) ^ 2 := by
    calc ‖Eab‖ ≤ Real.exp 1 * ‖a + b‖ ^ 2 := hEab
      _ ≤ Real.exp 1 * ((n : ℝ)⁻¹ * M) ^ 2 := by
          gcongr
  have hdiff_eq : mexp a * mexp b - mexp (a + b) =
      a * b + Ea * (1 + b + Eb) + (1 + a) * Eb - Eab := by
    have h1 : mexp a = 1 + a + Ea := by simp [Ea]
    have h2 : mexp b = 1 + b + Eb := by simp [Eb]
    have h3 : mexp (a + b) = 1 + (a + b) + Eab := by simp [Eab]
    rw [h1, h2, h3]
    noncomm_ring
  have hnorm_1bEb : ‖1 + b + Eb‖ ≤ 3 + Real.exp 1 := by
    have hEb1 : ‖Eb‖ ≤ Real.exp 1 := by
      have : ((n : ℝ)⁻¹ * M) ^ 2 ≤ 1 := by nlinarith [hinv_M, mul_nonneg hinv_pos.le (le_trans zero_le_one hM1)]
      nlinarith [Real.exp_pos 1]
    linarith [norm_add_le (1 + b) Eb, norm_add_le (1 : Matrix (Fin 4) (Fin 4) ℂ) b]
  have hnorm_1a : ‖1 + a‖ ≤ 3 := by
    calc ‖1 + a‖ ≤ ‖(1 : Matrix (Fin 4) (Fin 4) ℂ)‖ + ‖a‖ := norm_add_le _ _
      _ ≤ 2 + 1 := by linarith
      _ = 3 := by ring
  have hstep_norm : ‖mexp a * mexp b - mexp (a + b)‖ ≤
      C * (n : ℝ)⁻¹ ^ 2 := by
    rw [hdiff_eq]
    have h1 : ‖a * b‖ ≤ ((n : ℝ)⁻¹ * M) ^ 2 := by
      calc ‖a * b‖ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
        _ ≤ ((n : ℝ)⁻¹ * M) * ((n : ℝ)⁻¹ * M) :=
            mul_le_mul ha_norm hb_norm (norm_nonneg b) (by positivity)
        _ = ((n : ℝ)⁻¹ * M) ^ 2 := by ring
    have h2 : ‖Ea * (1 + b + Eb)‖ ≤ Real.exp 1 * ((n : ℝ)⁻¹ * M) ^ 2 * (3 + Real.exp 1) := by
      calc ‖Ea * (1 + b + Eb)‖ ≤ ‖Ea‖ * ‖1 + b + Eb‖ := norm_mul_le _ _
        _ ≤ (Real.exp 1 * ((n : ℝ)⁻¹ * M) ^ 2) * (3 + Real.exp 1) :=
            mul_le_mul hEa_le hnorm_1bEb (norm_nonneg _) (by positivity)
    have h3 : ‖(1 + a) * Eb‖ ≤ 3 * (Real.exp 1 * ((n : ℝ)⁻¹ * M) ^ 2) := by
      calc ‖(1 + a) * Eb‖ ≤ ‖1 + a‖ * ‖Eb‖ := norm_mul_le _ _
        _ ≤ 3 * (Real.exp 1 * ((n : ℝ)⁻¹ * M) ^ 2) :=
            mul_le_mul hnorm_1a hEb_le (norm_nonneg _) (by positivity)
    have htri : ‖a * b + Ea * (1 + b + Eb) + (1 + a) * Eb - Eab‖ ≤
        ‖a * b‖ + ‖Ea * (1 + b + Eb)‖ + ‖(1 + a) * Eb‖ + ‖Eab‖ := by
      linarith [norm_sub_le (a * b + Ea * (1 + b + Eb) + (1 + a) * Eb) Eab,
        norm_add_le (a * b + Ea * (1 + b + Eb)) ((1 + a) * Eb),
        norm_add_le (a * b) (Ea * (1 + b + Eb))]
    calc ‖a * b + Ea * (1 + b + Eb) + (1 + a) * Eb - Eab‖
        ≤ ‖a * b‖ + ‖Ea * (1 + b + Eb)‖ + ‖(1 + a) * Eb‖ + ‖Eab‖ := htri
      _ ≤ ((n : ℝ)⁻¹ * M) ^ 2 + Real.exp 1 * ((n : ℝ)⁻¹ * M) ^ 2 * (3 + Real.exp 1) +
          3 * (Real.exp 1 * ((n : ℝ)⁻¹ * M) ^ 2) + Real.exp 1 * ((n : ℝ)⁻¹ * M) ^ 2 := by
            linarith
      _ = C * (n : ℝ)⁻¹ ^ 2 := by simp only [C]; ring
  have hUa : mexp a ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    apply exp_mem_unitary_of_skew
    simp [a, Matrix.conjTranspose_smul, hX]
  have hUb : mexp b ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    apply exp_mem_unitary_of_skew
    simp [b, Matrix.conjTranspose_smul, hY]
  have hUab : mexp (a + b) ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    apply exp_mem_unitary_of_skew
    simp [a, b, Matrix.conjTranspose_smul, hX, hY, neg_add, add_comm]
  have hVn : mexp (a + b) ^ n = mexp (X + Y) := by
    rw [← mexp_nsmul]
    congr 1
    rw [← smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  rw [← hVn]
  calc ‖(mexp a * mexp b) ^ n - mexp (a + b) ^ n‖
      ≤ (n : ℝ) * ‖mexp a * mexp b - mexp (a + b)‖ :=
        unitary_pow_sub_norm_le (Submonoid.mul_mem _ hUa hUb) hUab n
    _ ≤ (n : ℝ) * (C * (n : ℝ)⁻¹ ^ 2) := mul_le_mul_of_nonneg_left hstep_norm hn_pos.le
    _ = C / (n : ℝ) := by field_simp
    _ < ε := by
        rw [div_lt_iff₀ hn_pos]
        have := (div_lt_iff₀ hε).mp hn_gt_C
        linarith

lemma exp_smul_P (k : Fin 4) (z : ℂ) :
    mexp (z • P k) = 1 + (Complex.exp z - 1) • P k := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨N1, hN1⟩ := mexp_series_approx (z • P k) (half_pos hε)
  have htend : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • z ^ i)
      Filter.atTop (nhds (Complex.exp z)) := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) z).tendsto_sum_nat
    simpa [Complex.exp_eq_exp_ℂ] using h
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp htend) (ε / (2 * (‖P k‖ + 1))) (by positivity)
  set n := max (max N1 N2) 1
  have h1 := hN1 n (le_trans (le_max_left _ _) (le_max_left _ _))
  have h2 := hN2 n (le_trans (le_max_right _ _) (le_max_left _ _))
  have hn1 : 1 ≤ n := le_max_right _ _
  have hsum_eq : ∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • (z • P k) ^ i =
      1 + ((∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • z ^ i) - 1) • P k := by
    have hn_eq : n = 1 + (n - 1) := (Nat.add_sub_of_le hn1).symm
    have hL : ∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • (z • P k) ^ i =
        1 + ∑ m ∈ Finset.range (n - 1), (((Nat.factorial (1 + m) : ℝ)⁻¹) • z ^ (1 + m)) • P k := by
      conv_lhs => rw [hn_eq]
      rw [Finset.sum_range_add]
      simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
        one_smul]
      congr 1
      apply Finset.sum_congr rfl; intro m _
      rw [add_comm 1 m, smul_pow, P_pow_succ, smul_assoc]
    have hR : (∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • z ^ i) - 1 =
        ∑ m ∈ Finset.range (n - 1), ((Nat.factorial (1 + m) : ℝ)⁻¹) • z ^ (1 + m) := by
      conv_lhs => rw [hn_eq]
      rw [Finset.sum_range_add]
      simp [Finset.sum_range_one]
    rw [hL, hR, Finset.sum_smul]
  have h2' : ‖(1 + ((∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • z ^ i) - 1) • P k) -
      (1 + (Complex.exp z - 1) • P k)‖ < ε / 2 := by
    have hsub : (1 + ((∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • z ^ i) - 1) • P k) -
        (1 + (Complex.exp z - 1) • P k) =
        ((∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • z ^ i) - Complex.exp z) • P k := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsub, norm_smul]
    rw [dist_eq_norm] at h2
    have hPk1 : 0 < ‖P k‖ + 1 := by positivity
    calc ‖(∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • z ^ i) - Complex.exp z‖ * ‖P k‖
        ≤ ‖(∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • z ^ i) - Complex.exp z‖ * (‖P k‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (2 * (‖P k‖ + 1))) * (‖P k‖ + 1) := mul_lt_mul_of_pos_right h2 hPk1
      _ = ε / 2 := by field_simp
  rw [dist_eq_norm]
  calc ‖mexp (z • P k) - (1 + (Complex.exp z - 1) • P k)‖
      = ‖(mexp (z • P k) - ∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • (z • P k) ^ i) +
          ((∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • (z • P k) ^ i) -
            (1 + (Complex.exp z - 1) • P k))‖ := by congr 1; abel
    _ ≤ ‖mexp (z • P k) - ∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • (z • P k) ^ i‖ +
        ‖(∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • (z • P k) ^ i) -
          (1 + (Complex.exp z - 1) • P k)‖ := norm_add_le _ _
    _ = ‖(∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • (z • P k) ^ i) - mexp (z • P k)‖ +
        ‖(1 + ((∑ i ∈ Finset.range n, ((Nat.factorial i : ℝ)⁻¹) • z ^ i) - 1) • P k) -
          (1 + (Complex.exp z - 1) • P k)‖ := by rw [norm_sub_rev, hsum_eq]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1.le h2'.le
    _ = ε := add_halves ε

lemma exp_smul_A (k : Fin 4) (t : ℝ) : mexp (t • A k) = E k t := by
  have hsplit : t • A k = ((t : ℂ) * Complex.I) • P k +
      (-(t : ℂ) * Complex.I / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    simp only [A, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul]
    ring
  have hcomm : Commute (((t : ℂ) * Complex.I) • P k)
      ((-(t : ℂ) * Complex.I / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) :=
    (Commute.one_right _).smul_left _ |>.smul_right _
  rw [hsplit, mexp_add_of_commute hcomm, exp_smul_P]
  have hdiag : (-(t : ℂ) * Complex.I / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      Matrix.diagonal (fun _ : Fin 4 => -(t : ℂ) * Complex.I / 4) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, exp_diagonal_frob]
  have hexp_diag : Matrix.diagonal (fun _ : Fin 4 => Complex.exp (-(t : ℂ) * Complex.I / 4)) =
      Complex.exp (-(t : ℂ) * Complex.I / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hexp_diag, Matrix.mul_smul, mul_one]
  rfl

-- The Frobenius closure Hset of the submonoid generated by {E k θ}
def Mset : Set (Matrix (Fin 4) (Fin 4) ℂ) :=
  (Subtype.val '' (Submonoid.closure (Set.range U) : Set (Matrix.specialUnitaryGroup (Fin 4) ℂ)))

def Hset : Set (Matrix (Fin 4) (Fin 4) ℂ) :=
  {X | ∀ ε : ℝ, 0 < ε → ∃ Y ∈ Mset, ‖X - Y‖ < ε}

lemma one_mem_Hset : (1 : Matrix (Fin 4) (Fin 4) ℂ) ∈ Hset :=
  fun _ hε => ⟨1, ⟨1, Submonoid.one_mem _, rfl⟩, by simpa⟩

lemma E_pow_mem_Mset (k : Fin 4) (n : ℕ) : E k (n * θ) ∈ Mset := by
  refine ⟨U k ^ n, Submonoid.pow_mem _ (Submonoid.subset_closure (Set.mem_range_self k)) n, ?_⟩
  have hval : ((U k ^ n : Matrix.specialUnitaryGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) =
      (U k : Matrix (Fin 4) (Fin 4) ℂ) ^ n := by
    induction n with
    | zero => rfl
    | succ m ih => rw [pow_succ, pow_succ, Submonoid.coe_mul, ih]
  rw [hval]
  exact E_pow k θ n

lemma E_mem_Hset (k : Fin 4) (t : ℝ) : E k t ∈ Hset := by
  intro ε hε
  have hpi : 0 < 8 * Real.pi := by positivity
  set R : ℝ := (|t| + 1) * ‖A k‖
  have hR : 0 ≤ R := by positivity
  set δ : ℝ := min 1 (ε / (Real.exp R * (‖A k‖ + 1)))
  have hδpos : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨n, m, hkr⟩ := kronecker_nat (θ / (8 * Real.pi)) irrational_theta_div_eight_pi
    (t / (8 * Real.pi)) (div_pos hδpos hpi)
  refine ⟨E k (n * θ), E_pow_mem_Mset k n, ?_⟩
  set s : ℝ := (n : ℝ) * θ - 8 * Real.pi * (m : ℝ)
  have hper : E k (n * θ) = E k s := by
    have h := E_periodic k s m
    simpa [s, sub_add_cancel] using h
  have hst : |s - t| < δ := by
    have hdiff : s - t =
        (8 * Real.pi) * ((n : ℝ) * (θ / (8 * Real.pi)) - (m : ℝ) - t / (8 * Real.pi)) := by
      simp only [s]; field_simp
    rw [hdiff, abs_mul, abs_of_pos hpi]
    have := (lt_div_iff₀ hpi).mp hkr
    linarith
  have hs_le : |s| ≤ |t| + 1 := by
    have h1 : |s - t| ≤ 1 := le_trans hst.le (min_le_left _ _)
    have h2 : |s| - |t| ≤ |s - t| := abs_sub_abs_le_abs_sub s t
    linarith
  have hmax : max ‖t • A k‖ ‖s • A k‖ ≤ R := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    apply max_le
    · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right hs_le (norm_nonneg _)
  have hAk1 : 0 < ‖A k‖ + 1 := by positivity
  have hERpos : 0 < Real.exp R := Real.exp_pos R
  have hδle : δ ≤ ε / (Real.exp R * (‖A k‖ + 1)) := min_le_right _ _
  rw [hper, ← exp_smul_A, ← exp_smul_A]
  calc ‖mexp (t • A k) - mexp (s • A k)‖
      ≤ Real.exp (max ‖t • A k‖ ‖s • A k‖) * ‖t • A k - s • A k‖ := exp_sub_norm_le _ _
    _ ≤ Real.exp R * (|s - t| * ‖A k‖) := by
        have hsub : ‖t • A k - s • A k‖ = |s - t| * ‖A k‖ := by
          rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
        rw [hsub]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hmax) (by positivity)
    _ ≤ Real.exp R * (|s - t| * (‖A k‖ + 1)) := by
        gcongr; linarith
    _ < Real.exp R * (δ * (‖A k‖ + 1)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hst hAk1) hERpos
    _ ≤ Real.exp R * ((ε / (Real.exp R * (‖A k‖ + 1))) * (‖A k‖ + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδle hAk1.le) hERpos.le
    _ = ε := by field_simp

lemma Hset_mul {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ Hset) (hY : Y ∈ Hset) :
    X * Y ∈ Hset := by
  intro ε hε
  obtain ⟨X', hX'M, hX'⟩ := hX (ε / (2 * (‖Y‖ + 1))) (by positivity)
  obtain ⟨Y', hY'M, hY'⟩ := hY (ε / (2 * (‖X'‖ + 1))) (by positivity)
  have hXY'M : X' * Y' ∈ Mset := by
    rcases hX'M with ⟨a, ha, rfl⟩
    rcases hY'M with ⟨b, hb, rfl⟩
    exact ⟨a * b, Submonoid.mul_mem _ ha hb, rfl⟩
  refine ⟨X' * Y', hXY'M, ?_⟩
  have hdecomp : X * Y - X' * Y' = (X - X') * Y + X' * (Y - Y') := by noncomm_ring
  rw [hdecomp]
  have h1 : ‖(X - X') * Y‖ < ε / 2 := by
    have hY1 : 0 < ‖Y‖ + 1 := by positivity
    calc ‖(X - X') * Y‖ ≤ ‖X - X'‖ * ‖Y‖ := norm_mul_le _ _
      _ ≤ ‖X - X'‖ * (‖Y‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (2 * (‖Y‖ + 1))) * (‖Y‖ + 1) := mul_lt_mul_of_pos_right hX' hY1
      _ = ε / 2 := by field_simp
  have h2 : ‖X' * (Y - Y')‖ < ε / 2 := by
    have hX1 : 0 < ‖X'‖ + 1 := by positivity
    calc ‖X' * (Y - Y')‖ ≤ ‖X'‖ * ‖Y - Y'‖ := norm_mul_le _ _
      _ ≤ (‖X'‖ + 1) * ‖Y - Y'‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖X'‖ + 1) * (ε / (2 * (‖X'‖ + 1))) := mul_lt_mul_of_pos_left hY' hX1
      _ = ε / 2 := by field_simp
  calc ‖(X - X') * Y + X' * (Y - Y')‖ ≤ ‖(X - X') * Y‖ + ‖X' * (Y - Y')‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

lemma Hset_pow {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ Hset) : ∀ n : ℕ, X ^ n ∈ Hset
  | 0 => by simpa using one_mem_Hset
  | n + 1 => by rw [pow_succ]; exact Hset_mul (Hset_pow hX n) hX

-- Tangent Lie algebra of Hset inside su(4)
def lieH : Set (Matrix (Fin 4) (Fin 4) ℂ) :=
  {X | X.conjTranspose = -X ∧ X.trace = 0 ∧ ∀ t : ℝ, mexp (t • X) ∈ Hset}

lemma A_mem_lieH (k : Fin 4) : A k ∈ lieH := by
  refine ⟨A_conjTranspose k, A_trace k, fun t => ?_⟩
  rw [exp_smul_A]
  exact E_mem_Hset k t

lemma lieH_smul {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ lieH) (c : ℝ) : c • X ∈ lieH := by
  rcases hX with ⟨hskew, htr, hexp⟩
  refine ⟨?_, ?_, fun t => ?_⟩
  · simp [Matrix.conjTranspose_smul, hskew]
  · simp [Matrix.trace_smul, htr]
  · rw [smul_smul]; exact hexp (t * c)

lemma lieH_add {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ lieH) (hY : Y ∈ lieH) :
    X + Y ∈ lieH := by
  rcases hX with ⟨hXskew, hXtr, hXexp⟩
  rcases hY with ⟨hYskew, hYtr, hYexp⟩
  refine ⟨by simp [hXskew, hYskew, add_comm], by simp [hXtr, hYtr], fun t ε hε => ?_⟩
  have htX : (t • X).conjTranspose = -(t • X) := by simp [Matrix.conjTranspose_smul, hXskew]
  have htY : (t • Y).conjTranspose = -(t • Y) := by simp [Matrix.conjTranspose_smul, hYskew]
  obtain ⟨n, hn⟩ := trotter_skew htX htY (ε / 2) (half_pos hε)
  rw [← smul_add] at hn
  have hUn : (mexp (((n : ℝ)⁻¹) • (t • X)) *
      mexp (((n : ℝ)⁻¹) • (t • Y))) ^ n ∈ Hset := by
    apply Hset_pow
    apply Hset_mul
    · rw [smul_smul]; exact hXexp ((n : ℝ)⁻¹ * t)
    · rw [smul_smul]; exact hYexp ((n : ℝ)⁻¹ * t)
  obtain ⟨Z, hZM, hZ⟩ := hUn (ε / 2) (half_pos hε)
  refine ⟨Z, hZM, ?_⟩
  calc ‖mexp (t • (X + Y)) - Z‖
      = ‖(mexp (t • (X + Y)) -
          (mexp (((n : ℝ)⁻¹) • (t • X)) * mexp (((n : ℝ)⁻¹) • (t • Y))) ^ n) +
         ((mexp (((n : ℝ)⁻¹) • (t • X)) * mexp (((n : ℝ)⁻¹) • (t • Y))) ^ n - Z)‖ := by
        congr 1; abel
    _ ≤ ‖mexp (t • (X + Y)) -
          (mexp (((n : ℝ)⁻¹) • (t • X)) * mexp (((n : ℝ)⁻¹) • (t • Y))) ^ n‖ +
        ‖(mexp (((n : ℝ)⁻¹) • (t • X)) * mexp (((n : ℝ)⁻¹) • (t • Y))) ^ n - Z‖ :=
        norm_add_le _ _
    _ = ‖(mexp (((n : ℝ)⁻¹) • (t • X)) * mexp (((n : ℝ)⁻¹) • (t • Y))) ^ n -
          mexp (t • (X + Y))‖ +
        ‖(mexp (((n : ℝ)⁻¹) • (t • X)) * mexp (((n : ℝ)⁻¹) • (t • Y))) ^ n - Z‖ := by
        rw [norm_sub_rev]
    _ < ε / 2 + ε / 2 := add_lt_add hn hZ
    _ = ε := add_halves ε

lemma lieH_sub {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ lieH) (hY : Y ∈ lieH) :
    X - Y ∈ lieH := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Y]
  exact lieH_add hX (lieH_smul hY (-1))

lemma lieH_conj_exp {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ lieH) (hY : Y ∈ lieH) (s : ℝ) :
    mexp (s • X) * Y * mexp ((-s) • X) ∈ lieH := by
  rcases hX with ⟨hXskew, _, hXexp⟩
  rcases hY with ⟨hYskew, hYtr, hYexp⟩
  have hU : mexp (s • X) * mexp ((-s) • X) = 1 := by
    rw [← mexp_add_of_commute (((Commute.refl X).smul_left s).smul_right (-s))]
    rw [← add_smul, add_neg_cancel, zero_smul, mexp_zero]
  have hU' : mexp ((-s) • X) * mexp (s • X) = 1 := by
    rw [← mexp_add_of_commute (((Commute.refl X).smul_left (-s)).smul_right s)]
    rw [← add_smul, neg_add_cancel, zero_smul, mexp_zero]
  have hstar : (mexp (s • X)).conjTranspose = mexp ((-s) • X) := by
    rw [← exp_conjTranspose_frob, Matrix.conjTranspose_smul, star_trivial, hXskew, smul_neg, neg_smul]
  have hstar' : (mexp ((-s) • X)).conjTranspose = mexp (s • X) := by
    rw [← exp_conjTranspose_frob, Matrix.conjTranspose_smul, star_trivial, hXskew, smul_neg,
      neg_smul, neg_neg]
  refine ⟨?_, ?_, fun t => ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hstar, hstar', hYskew]
    simp [Matrix.mul_assoc]
  · calc (mexp (s • X) * Y * mexp ((-s) • X)).trace
        = (mexp ((-s) • X) * (mexp (s • X) * Y)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (mexp ((-s) • X) * mexp (s • X) * Y).trace := by
          simp [Matrix.mul_assoc]
      _ = Y.trace := by rw [hU', one_mul]
      _ = 0 := hYtr
  · let u : (Matrix (Fin 4) (Fin 4) ℂ)ˣ :=
      ⟨mexp (s • X), mexp ((-s) • X), hU, hU'⟩
    have hsmul : t • (mexp (s • X) * Y * mexp ((-s) • X)) =
        (u : Matrix (Fin 4) (Fin 4) ℂ) * (t • Y) * ((u⁻¹ : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) : Matrix (Fin 4) (Fin 4) ℂ) := by
      simp [u, Matrix.smul_mul, Matrix.mul_smul]
    rw [hsmul, mexp_units_conj]
    exact Hset_mul (Hset_mul (hXexp s) (hYexp t)) (hXexp (-s))

lemma lieH_comm {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ lieH) (hY : Y ∈ lieH) :
    comm X Y ∈ lieH := by
  have hskew : (comm X Y).conjTranspose = -comm X Y := by
    rw [comm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hX.1, hY.1]
    simp
  have htr : (comm X Y).trace = 0 := by
    rw [comm, Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]
  refine ⟨hskew, htr, fun t ε hε => ?_⟩
  have h1norm : ‖(1 : Matrix (Fin 4) (Fin 4) ℂ)‖ ≤ 2 := by
    have hsq : ‖(1 : Matrix (Fin 4) (Fin 4) ℂ)‖ ^ 2 = 4 := by
      rw [frob_norm_sq_eq_trace]
      simp [Matrix.trace_one, Fintype.card_fin]
    nlinarith [norm_nonneg (1 : Matrix (Fin 4) (Fin 4) ℂ)]
  set K : ℝ := ‖X * Y * X‖ + Real.exp 1 * ‖X‖ ^ 2 * ‖Y‖ * (3 + Real.exp 1) +
      3 * ‖Y‖ * Real.exp 1 * ‖X‖ ^ 2 + 1
  have hKpos : 0 < K := by positivity
  set R : ℝ := |t| * (‖comm X Y‖ + 1)
  have hR : 0 ≤ R := by positivity
  set δ : ℝ := min 1 (ε / (2 * Real.exp R * (|t| + 1)))
  have hδpos : 0 < δ := lt_min zero_lt_one (by positivity)
  set s : ℝ := min (1 / (‖X‖ + 1)) (δ / (2 * K))
  have hspos : 0 < s := lt_min (by positivity) (by positivity)
  have hsX : s * ‖X‖ ≤ 1 := by
    have h1 : s ≤ 1 / (‖X‖ + 1) := min_le_left _ _
    have h2 : s * (‖X‖ + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [norm_nonneg X]
  set E1 := mexp (s • X) - 1 - s • X
  set E2 := mexp ((-s) • X) - 1 - (-s) • X
  have hE1 : ‖E1‖ ≤ Real.exp 1 * (s * ‖X‖) ^ 2 := by
    have h := exp_tail_bound (s • X) (by rw [norm_smul, Real.norm_of_nonneg hspos.le]; exact hsX)
    rwa [norm_smul, Real.norm_of_nonneg hspos.le] at h
  have hE2 : ‖E2‖ ≤ Real.exp 1 * (s * ‖X‖) ^ 2 := by
    have h := exp_tail_bound ((-s) • X) (by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hspos]; exact hsX)
    rwa [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hspos] at h
  set W : Matrix (Fin 4) (Fin 4) ℂ :=
    s⁻¹ • (mexp (s • X) * Y * mexp ((-s) • X) - Y)
  have hW_mem : W ∈ lieH := lieH_smul (lieH_sub (lieH_conj_exp hX hY s) hY) s⁻¹
  have hW_diff : W - comm X Y =
      s⁻¹ • (-(s ^ 2) • (X * Y * X) + E1 * Y * (1 + (-s) • X + E2) + (1 + s • X) * Y * E2) := by
    have hexp1 : mexp (s • X) = 1 + s • X + E1 := by simp only [E1]; abel
    have hexp2 : mexp ((-s) • X) = 1 + (-s) • X + E2 := by simp only [E2]; abel
    have hinner : mexp (s • X) * Y * mexp ((-s) • X) - Y - s • comm X Y =
        -(s ^ 2) • (X * Y * X) + E1 * Y * (1 + (-s) • X + E2) + (1 + s • X) * Y * E2 := by
      rw [hexp1, hexp2, comm]
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        smul_sub, neg_smul, neg_mul, mul_neg, sq]
      module
    have hW' : W - comm X Y =
        s⁻¹ • (mexp (s • X) * Y * mexp ((-s) • X) - Y - s • comm X Y) := by
      simp only [W, smul_sub, smul_smul, inv_mul_cancel₀ hspos.ne', one_smul]
    rw [hW', hinner]
  have hnorm_1msE2 : ‖1 + (-s) • X + E2‖ ≤ 3 + Real.exp 1 := by
    have hmsX : ‖(-s) • X‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hspos]; exact hsX
    have hE2_le : ‖E2‖ ≤ Real.exp 1 := by
      have : (s * ‖X‖) ^ 2 ≤ 1 := by nlinarith [hsX, mul_nonneg hspos.le (norm_nonneg X)]
      nlinarith [Real.exp_pos 1]
    linarith [norm_add_le (1 + (-s) • X) E2, norm_add_le (1 : Matrix (Fin 4) (Fin 4) ℂ) ((-s) • X)]
  have hnorm_1ps : ‖1 + s • X‖ ≤ 3 := by
    have hpsX : ‖s • X‖ ≤ 1 := by rw [norm_smul, Real.norm_of_nonneg hspos.le]; exact hsX
    calc ‖1 + s • X‖ ≤ ‖(1 : Matrix (Fin 4) (Fin 4) ℂ)‖ + ‖s • X‖ := norm_add_le _ _
      _ ≤ 2 + 1 := by linarith
      _ = 3 := by ring
  have hW_dist : ‖W - comm X Y‖ < δ := by
    rw [hW_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hspos.le)]
    have ht1 : ‖-(s ^ 2) • (X * Y * X)‖ = s ^ 2 * ‖X * Y * X‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg s)]
    have ht2 : ‖E1 * Y * (1 + (-s) • X + E2)‖ ≤
        s ^ 2 * (Real.exp 1 * ‖X‖ ^ 2 * ‖Y‖ * (3 + Real.exp 1)) := by
      calc ‖E1 * Y * (1 + (-s) • X + E2)‖
          ≤ ‖E1 * Y‖ * ‖1 + (-s) • X + E2‖ := norm_mul_le _ _
        _ ≤ (‖E1‖ * ‖Y‖) * (3 + Real.exp 1) :=
            mul_le_mul (norm_mul_le E1 Y) hnorm_1msE2 (norm_nonneg _) (by positivity)
        _ ≤ (Real.exp 1 * (s * ‖X‖) ^ 2 * ‖Y‖) * (3 + Real.exp 1) := by
            have := mul_le_mul_of_nonneg_right hE1 (norm_nonneg Y)
            have hpos3 : 0 ≤ 3 + Real.exp 1 := by positivity
            exact mul_le_mul_of_nonneg_right this hpos3
        _ = s ^ 2 * (Real.exp 1 * ‖X‖ ^ 2 * ‖Y‖ * (3 + Real.exp 1)) := by ring
    have ht3 : ‖(1 + s • X) * Y * E2‖ ≤ s ^ 2 * (3 * ‖Y‖ * Real.exp 1 * ‖X‖ ^ 2) := by
      calc ‖(1 + s • X) * Y * E2‖
          ≤ ‖(1 + s • X) * Y‖ * ‖E2‖ := norm_mul_le _ _
        _ ≤ (3 * ‖Y‖) * (Real.exp 1 * (s * ‖X‖) ^ 2) :=
            mul_le_mul (le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right hnorm_1ps (norm_nonneg Y)))
              hE2 (norm_nonneg _) (by positivity)
        _ = s ^ 2 * (3 * ‖Y‖ * Real.exp 1 * ‖X‖ ^ 2) := by ring
    have htri : ‖-(s ^ 2) • (X * Y * X) + E1 * Y * (1 + (-s) • X + E2) + (1 + s • X) * Y * E2‖ ≤
        s ^ 2 * K := by
      have hsum3 : ‖-(s ^ 2) • (X * Y * X) + E1 * Y * (1 + (-s) • X + E2) + (1 + s • X) * Y * E2‖ ≤
          ‖-(s ^ 2) • (X * Y * X)‖ + ‖E1 * Y * (1 + (-s) • X + E2)‖ + ‖(1 + s • X) * Y * E2‖ :=
        by linarith [norm_add_le (-(s ^ 2) • (X * Y * X) + E1 * Y * (1 + (-s) • X + E2)) ((1 + s • X) * Y * E2),
          norm_add_le (-(s ^ 2) • (X * Y * X)) (E1 * Y * (1 + (-s) • X + E2))]
      calc ‖-(s ^ 2) • (X * Y * X) + E1 * Y * (1 + (-s) • X + E2) + (1 + s • X) * Y * E2‖
          ≤ s ^ 2 * ‖X * Y * X‖ + s ^ 2 * (Real.exp 1 * ‖X‖ ^ 2 * ‖Y‖ * (3 + Real.exp 1)) +
            s ^ 2 * (3 * ‖Y‖ * Real.exp 1 * ‖X‖ ^ 2) := by linarith
        _ ≤ s ^ 2 * K := by simp only [K]; nlinarith [sq_nonneg s]
    calc s⁻¹ * ‖-(s ^ 2) • (X * Y * X) + E1 * Y * (1 + (-s) • X + E2) + (1 + s • X) * Y * E2‖
        ≤ s⁻¹ * (s ^ 2 * K) := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hspos.le)
      _ = s * K := by field_simp
      _ ≤ (δ / (2 * K)) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hKpos.le
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδpos
  have hW_norm_le : ‖W‖ ≤ ‖comm X Y‖ + 1 := by
    have h1 : ‖W‖ - ‖comm X Y‖ ≤ ‖W - comm X Y‖ := norm_sub_norm_le W (comm X Y)
    have h2 : δ ≤ 1 := min_le_left _ _
    linarith
  have hmax : max ‖t • comm X Y‖ ‖t • W‖ ≤ R := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs]
    apply max_le
    · exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
    · exact mul_le_mul_of_nonneg_left hW_norm_le (abs_nonneg t)
  have hERpos : 0 < Real.exp R := Real.exp_pos R
  have ht1 : 0 < |t| + 1 := by positivity
  have hδle : δ ≤ ε / (2 * Real.exp R * (|t| + 1)) := min_le_right _ _
  have hexp_close : ‖mexp (t • comm X Y) - mexp (t • W)‖ < ε / 2 := by
    have hsub_norm : ‖t • comm X Y - t • W‖ = |t| * ‖W - comm X Y‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
    calc ‖mexp (t • comm X Y) - mexp (t • W)‖
        ≤ Real.exp (max ‖t • comm X Y‖ ‖t • W‖) * ‖t • comm X Y - t • W‖ := exp_sub_norm_le _ _
      _ ≤ Real.exp R * (|t| * ‖W - comm X Y‖) := by
          rw [hsub_norm]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hmax) (by positivity)
      _ ≤ Real.exp R * ((|t| + 1) * ‖W - comm X Y‖) := by
          gcongr; linarith
      _ < Real.exp R * ((|t| + 1) * δ) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hW_dist ht1) hERpos
      _ ≤ Real.exp R * ((|t| + 1) * (ε / (2 * Real.exp R * (|t| + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδle ht1.le) hERpos.le
      _ = ε / 2 := by field_simp
  obtain ⟨Z, hZM, hZ⟩ := hW_mem.2.2 t (ε / 2) (half_pos hε)
  refine ⟨Z, hZM, ?_⟩
  calc ‖mexp (t • comm X Y) - Z‖
      = ‖(mexp (t • comm X Y) - mexp (t • W)) +
          (mexp (t • W) - Z)‖ := by congr 1; abel
    _ ≤ ‖mexp (t • comm X Y) - mexp (t • W)‖ +
        ‖mexp (t • W) - Z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hexp_close hZ
    _ = ε := add_halves ε

lemma su4_subset_lieH {X : Matrix (Fin 4) (Fin 4) ℂ} (hskew : X.conjTranspose = -X) (htr : X.trace = 0) :
    X ∈ lieH := by
  have hB4 : B4 ∈ lieH := B4_eq ▸ lieH_comm (A_mem_lieH 0) (A_mem_lieH 1)
  have hB5 : B5 ∈ lieH := B5_eq ▸ lieH_comm (A_mem_lieH 0) (A_mem_lieH 3)
  have hB6 : B6 ∈ lieH := B6_eq ▸ lieH_comm (A_mem_lieH 1) (A_mem_lieH 2)
  have hB7 : B7 ∈ lieH := B7_eq ▸ lieH_comm (A_mem_lieH 2) (A_mem_lieH 3)
  have hB8 : B8 ∈ lieH := B8_eq ▸ lieH_comm hB4 (A_mem_lieH 0)
  have hB9 : B9 ∈ lieH := B9_eq ▸ lieH_comm hB4 (A_mem_lieH 2)
  have hB13 : B13 ∈ lieH := B13_eq ▸ lieH_comm hB8 (A_mem_lieH 2)
  have hs02 : sMat 0 2 ∈ lieH := s02_eq ▸ lieH_smul hB9 (-9 / 4)
  have hr02 : rMat 0 2 ∈ lieH := r02_eq ▸ lieH_smul hB13 (-9 / 4)
  have hr01 : rMat 0 1 ∈ lieH := r01_eq ▸ lieH_add (lieH_smul hB4 (-9 / 2)) (lieH_smul hB13 (9 / 2))
  have hr03 : rMat 0 3 ∈ lieH := r03_eq ▸ lieH_add (lieH_smul hB5 (-9 / 2)) (lieH_smul hB13 (-9 / 2))
  have hr12 : rMat 1 2 ∈ lieH := r12_eq ▸ lieH_add (lieH_smul hB6 (-9 / 2)) (lieH_smul hB13 (9 / 2))
  have hr23 : rMat 2 3 ∈ lieH := r23_eq ▸ lieH_add (lieH_smul hB7 (9 / 2)) (lieH_smul hB13 (-9 / 2))
  have hr13 : rMat 1 3 ∈ lieH := r13_eq ▸ lieH_smul (lieH_comm hr01 hr03) (-1)
  have hs01 : sMat 0 1 ∈ lieH := s01_eq ▸ lieH_comm hr12 hs02
  have hs03 : sMat 0 3 ∈ lieH := s03_eq ▸ lieH_smul (lieH_comm hr23 hs02) (-1)
  have hs12 : sMat 1 2 ∈ lieH := s12_eq ▸ lieH_smul (lieH_comm hr01 hs02) (-1)
  have hs13 : sMat 1 3 ∈ lieH := s13_eq ▸ lieH_smul (lieH_comm hr01 hs03) (-1)
  have hs23 : sMat 2 3 ∈ lieH := s23_eq ▸ lieH_smul (lieH_comm hr03 hs02) (-1)
  have hd0 : dMat 0 ∈ lieH := d0_eq ▸ lieH_smul (lieH_comm hr01 hs01) (1 / 2)
  have hd1 : dMat 1 ∈ lieH := d1_eq ▸ lieH_smul (lieH_comm hr12 hs12) (1 / 2)
  have hd2 : dMat 2 ∈ lieH := d2_eq ▸ lieH_smul (lieH_comm hr23 hs23) (1 / 2)
  rw [su4_decomp X hskew htr]
  repeat' apply lieH_add
  all_goals apply lieH_smul; assumption

-- Step 7: Surjectivity of exp : su(4) → SU(4) via Cayley transform + Hermitian spectral theorem

lemma cayley_angle (d : ℝ) :
    (1 + (d : ℂ) * Complex.I) / (1 - (d : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.arctan d : ℝ) : ℂ) * Complex.I) := by
  have hden : (1 : ℂ) - (d : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hsq : 0 < 1 + d ^ 2 := by positivity
  have hsqrt_ne : (Real.sqrt (1 + d ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hsq).ne'
  have hexp : Complex.exp (((2 * Real.arctan d : ℝ) : ℂ) * Complex.I) =
      (Complex.exp ((Real.arctan d : ℂ) * Complex.I)) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan]
  push_cast
  have hsq_c : (Real.sqrt (1 + d ^ 2) : ℂ) ^ 2 = 1 + (d : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hsq.le]
    push_cast; ring
  have hprod : (1 + (d : ℂ) * Complex.I) * (1 - (d : ℂ) * Complex.I) = 1 + (d : ℂ) ^ 2 := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (1 + (d : ℂ) * Complex.I) * (1 - (d : ℂ) * Complex.I)
        = 1 - (d : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = 1 + (d : ℂ) ^ 2 := by rw [hI]; ring
  field_simp [hden, hsqrt_ne]
  rw [hsq_c]
  linear_combination -(1 + (d : ℂ) * Complex.I) * hprod

lemma exists_phase_det_add_ne_zero (G : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ φ : ℝ, (1 + Complex.exp (-(φ : ℂ) * Complex.I) • G).det ≠ 0 := by
  let p : Polynomial ℂ := (-G).charpoly
  have hp_ne : p ≠ 0 := (Matrix.charpoly_monic (-G)).ne_zero
  have hp_deg : p.natDegree = 4 := by
    simpa [p] using Matrix.charpoly_natDegree_eq_dim (-G)
  let z : Fin 5 → ℂ := fun k => Complex.exp (((k : ℕ) : ℝ) * (Real.pi / 4) * Complex.I)
  have hz_inj : Function.Injective z := by
    intro a b hab
    have hdiv : Complex.exp ((((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) * (Real.pi / 4) * Complex.I) = 1 := by
      have : (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) * (Real.pi / 4) * Complex.I =
          (((a : ℕ) : ℝ) * (Real.pi / 4) * Complex.I) -
          (((b : ℕ) : ℝ) * (Real.pi / 4) * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_sub]
      change z a / z b = 1
      rw [hab, div_self (Complex.exp_ne_zero _)]
    rw [Complex.exp_eq_one_iff] at hdiv
    obtain ⟨m, hm⟩ := hdiv
    have him := congrArg Complex.im hm
    simp at him
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hdiff : ((a : ℕ) : ℝ) - ((b : ℕ) : ℝ) = 8 * (m : ℝ) := by
      have : (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) * (Real.pi / 4) = (m : ℝ) * (2 * Real.pi) := him
      have h4 : (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ) - 8 * (m : ℝ)) * Real.pi = 0 := by linarith
      rcases mul_eq_zero.mp h4 with h | h
      · linarith
      · exact absurd h hpi
    have hdiff_int : (a.val : ℤ) - (b.val : ℤ) = 8 * m := by
      exact_mod_cast hdiff
    have ha := a.isLt
    have hb := b.isLt
    ext
    omega
  have hcard : p.roots.toFinset.card < (Finset.univ.image z).card := by
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin]
    calc p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ = 4 := hp_deg
      _ < 5 := by omega
  obtain ⟨w, hw_img, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_image] at hw_img
  obtain ⟨k, _, rfl⟩ := hw_img
  refine ⟨((k : ℕ) : ℝ) * (Real.pi / 4), ?_⟩
  have hpeval : p.eval (z k) ≠ 0 := by
    intro h0
    apply hw_not
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    exact h0
  have hev : p.eval (z k) = (z k • (1 : Matrix (Fin 4) (Fin 4) ℂ) + G).det := by
    simp [p, Matrix.eval_charpoly, Matrix.scalar_apply, sub_neg_eq_add]
    congr 1
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hev] at hpeval
  have hfac : (1 : Matrix (Fin 4) (Fin 4) ℂ) +
      Complex.exp (-((((k : ℕ) : ℝ) * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) • G =
      Complex.exp (-((((k : ℕ) : ℝ) * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) •
      (z k • (1 : Matrix (Fin 4) (Fin 4) ℂ) + G) := by
    have h1 : Complex.exp (-((((k : ℕ) : ℝ) * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) * z k = 1 := by
      simp only [z, ← Complex.exp_add]
      have : -((((k : ℕ) : ℝ) * (Real.pi / 4) : ℝ) : ℂ) * Complex.I +
          (((k : ℕ) : ℝ) : ℂ) * ((Real.pi : ℂ) / 4) * Complex.I = 0 := by push_cast; ring
      rw [this, Complex.exp_zero]
    rw [smul_add, smul_smul, h1, one_smul]
  rw [hfac, Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero 4 (Complex.exp_ne_zero _)) hpeval

lemma exp_surjective_SU4 (G : Matrix (Fin 4) (Fin 4) ℂ)
    (hG : G ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ) :
    ∃ X : Matrix (Fin 4) (Fin 4) ℂ, X.conjTranspose = -X ∧ X.trace = 0 ∧ mexp X = G := by
  have hGU : G ∈ Matrix.unitaryGroup (Fin 4) ℂ := Matrix.specialUnitaryGroup_le_unitaryGroup hG
  have hGdet : G.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hG).2
  obtain ⟨φ, hφ⟩ := exists_phase_det_add_ne_zero G
  let ζ : ℂ := Complex.exp (-(φ : ℂ) * Complex.I)
  have hζ_mul : ζ * star ζ = 1 := by
    simp only [ζ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have : -(φ : ℂ) * Complex.I + (starRingEnd ℂ) (-(φ : ℂ) * Complex.I) = 0 := by
      simp [Complex.conj_ofReal]
    rw [this, Complex.exp_zero]
  let W : Matrix (Fin 4) (Fin 4) ℂ := ζ • G
  have hW_unitary : W ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [W, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (star ζ) ζ, hζ_mul, one_smul]
    exact (Matrix.mem_unitaryGroup_iff.mp hGU)
  have hWW' : W * W.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hW_unitary
  have hW'W : W.conjTranspose * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_unitary
  have h1W_unit : IsUnit (1 + W).det := isUnit_iff_ne_zero.mpr hφ
  have h1W_inv_mul : (1 + W)⁻¹ * (1 + W) = 1 := Matrix.nonsing_inv_mul _ h1W_unit
  have h1W_mul_inv : (1 + W) * (1 + W)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h1W_unit
  have h1W'_unit : IsUnit (1 + W.conjTranspose).det := by
    have : (1 + W.conjTranspose).det = star (1 + W).det := by
      rw [← Matrix.det_conjTranspose, Matrix.conjTranspose_add, Matrix.conjTranspose_one]
    rw [this]
    exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hφ)
  let K : Matrix (Fin 4) (Fin 4) ℂ := Complex.I • ((1 - W) * (1 + W)⁻¹)
  have hK_herm : K.IsHermitian := by
    rw [Matrix.IsHermitian]
    have hinv_conj : ((1 + W)⁻¹).conjTranspose = (1 + W.conjTranspose)⁻¹ := by
      symm
      apply Matrix.inv_eq_right_inv
      have h : ((1 + W)⁻¹ * (1 + W)).conjTranspose = (1 : Matrix (Fin 4) (Fin 4) ℂ).conjTranspose :=
        congrArg Matrix.conjTranspose h1W_inv_mul
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one] using h
    have hmid : (1 + W.conjTranspose) * (1 - W) = -((1 - W.conjTranspose) * (1 + W)) := by
      simp only [mul_sub, mul_add, add_mul, sub_mul, one_mul, mul_one, hW'W]
      abel
    have hskew : (1 + W.conjTranspose)⁻¹ * (1 - W.conjTranspose) = -((1 - W) * (1 + W)⁻¹) := by
      have h1 := congrArg (fun M => (1 + W.conjTranspose)⁻¹ * M * (1 + W)⁻¹) hmid
      simp only [Matrix.mul_assoc] at h1
      have hL : (1 + W.conjTranspose)⁻¹ * ((1 + W.conjTranspose) * ((1 - W) * (1 + W)⁻¹)) = (1 - W) * (1 + W)⁻¹ := by
        rw [← Matrix.mul_assoc (1 + W.conjTranspose)⁻¹ (1 + W.conjTranspose), Matrix.nonsing_inv_mul _ h1W'_unit, one_mul]
      simp only [Matrix.neg_mul, Matrix.mul_neg] at h1
      rw [hL, Matrix.mul_assoc (1 - W.conjTranspose), h1W_mul_inv, mul_one] at h1
      exact neg_eq_iff_eq_neg.mp h1.symm
    simp only [K, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hinv_conj, hskew, smul_neg]
    simp
  have hspec := hK_herm.spectral_theorem
  let V : Matrix (Fin 4) (Fin 4) ℂ := (hK_herm.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ)
  let d : Fin 4 → ℝ := hK_herm.eigenvalues
  have hVU : V ∈ Matrix.unitaryGroup (Fin 4) ℂ := hK_herm.eigenvectorUnitary.2
  have hVV' : V * V.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp hVU
  have hV'V : V.conjTranspose * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hVU
  have hK_diag : K = V * Matrix.diagonal (fun j => (d j : ℂ)) * V.conjTranspose := by
    simpa [V, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hspec
  have h1mIK : (1 - Complex.I • K) * (1 + W) = (2 : ℂ) • 1 := by
    have hIK : Complex.I • K = -((1 - W) * (1 + W)⁻¹) := by
      simp [K, smul_smul, Complex.I_mul_I]
    rw [hIK, sub_neg_eq_add, add_mul, one_mul, Matrix.mul_assoc, h1W_inv_mul, mul_one]
    ext i j; simp [two_smul]; ring
  have h1pIK : (1 + Complex.I • K) * (1 + W) = (2 : ℂ) • W := by
    have hIK : Complex.I • K = -((1 - W) * (1 + W)⁻¹) := by
      simp [K, smul_smul, Complex.I_mul_I]
    rw [hIK, ← sub_eq_add_neg, sub_mul, one_mul, Matrix.mul_assoc, h1W_inv_mul, mul_one]
    ext i j; simp [two_smul]; ring
  have hden_ne : ∀ j : Fin 4, (1 : ℂ) - Complex.I * (d j : ℂ) ≠ 0 := fun j h => by
    have hre := congrArg Complex.re h
    simp at hre
  have hdiag_1m : 1 - Complex.I • K =
      V * Matrix.diagonal (fun j => 1 - Complex.I * (d j : ℂ)) * V.conjTranspose := by
    rw [hK_diag, ← Matrix.smul_mul, ← Matrix.mul_smul]
    have h1 : (1 : Matrix (Fin 4) (Fin 4) ℂ) = V * Matrix.diagonal (fun _ : Fin 4 => (1 : ℂ)) * V.conjTranspose := by
      simp [Matrix.diagonal_one, hVV']
    conv_lhs => rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag_1p : 1 + Complex.I • K =
      V * Matrix.diagonal (fun j => 1 + Complex.I * (d j : ℂ)) * V.conjTranspose := by
    rw [hK_diag, ← Matrix.smul_mul, ← Matrix.mul_smul]
    have h1 : (1 : Matrix (Fin 4) (Fin 4) ℂ) = V * Matrix.diagonal (fun _ : Fin 4 => (1 : ℂ)) * V.conjTranspose := by
      simp [Matrix.diagonal_one, hVV']
    conv_lhs => rw [h1]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j; by_cases hij : i = j <;> simp [hij]
  let Linv : Matrix (Fin 4) (Fin 4) ℂ :=
    V * Matrix.diagonal (fun j => (1 - Complex.I * (d j : ℂ))⁻¹) * V.conjTranspose
  have hLinv_mul : Linv * (1 - Complex.I • K) = 1 := by
    rw [hdiag_1m]
    simp only [Linv, Matrix.mul_assoc]
    have h1 : V.conjTranspose * (V * (Matrix.diagonal (fun j => 1 - Complex.I * (d j : ℂ)) * V.conjTranspose)) =
        Matrix.diagonal (fun j => 1 - Complex.I * (d j : ℂ)) * V.conjTranspose := by
      rw [← Matrix.mul_assoc V.conjTranspose V, hV'V, one_mul]
    rw [h1, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have hdiag1 : Matrix.diagonal (fun j => (1 - Complex.I * (d j : ℂ))⁻¹ * (1 - Complex.I * (d j : ℂ))) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (hden_ne i)]
      · simp [hij]
    rw [hdiag1, one_mul, hVV']
  have h1W_eq : 1 + W = (2 : ℂ) • Linv := by
    calc 1 + W = Linv * (1 - Complex.I • K) * (1 + W) := by rw [hLinv_mul, one_mul]
      _ = Linv * ((1 - Complex.I • K) * (1 + W)) := by rw [Matrix.mul_assoc]
      _ = Linv * ((2 : ℂ) • 1) := by rw [h1mIK]
      _ = (2 : ℂ) • Linv := by simp [Matrix.mul_smul]
  have hW_eq : W = V * Matrix.diagonal (fun j => (1 + (d j : ℂ) * Complex.I) / (1 - (d j : ℂ) * Complex.I)) * V.conjTranspose := by
    have h2W : (2 : ℂ) • W =
        (2 : ℂ) • (V * Matrix.diagonal (fun j => (1 + (d j : ℂ) * Complex.I) / (1 - (d j : ℂ) * Complex.I)) * V.conjTranspose) := by
      rw [← h1pIK, h1W_eq, Matrix.mul_smul, hdiag_1p]
      congr 1
      simp only [Linv, Matrix.mul_assoc]
      have h1 : V.conjTranspose * (V * (Matrix.diagonal (fun j => (1 - Complex.I * (d j : ℂ))⁻¹) * V.conjTranspose)) =
          Matrix.diagonal (fun j => (1 - Complex.I * (d j : ℂ))⁻¹) * V.conjTranspose := by
        rw [← Matrix.mul_assoc V.conjTranspose V, hV'V, one_mul]
      rw [h1, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      congr 2
      ext i j; by_cases hij : i = j
      · subst hij; simp [div_eq_mul_inv, mul_comm]
      · simp [hij]
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2W
  have hG_eq : G = V * Matrix.diagonal (fun j =>
      Complex.exp (((φ + 2 * Real.arctan (d j) : ℝ) : ℂ) * Complex.I)) * V.conjTranspose := by
    have hGW : G = Complex.exp ((φ : ℂ) * Complex.I) • W := by
      simp only [W, ζ, smul_smul, ← Complex.exp_add]
      have : (φ : ℂ) * Complex.I + -(φ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero, one_smul]
    rw [hGW, hW_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, cayley_angle,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    · simp [hij]
  have hdet_prod : Complex.exp (((∑ j : Fin 4, (φ + 2 * Real.arctan (d j)) : ℝ) : ℂ) * Complex.I) = 1 := by
    have hdet1 : (V * Matrix.diagonal (fun j =>
        Complex.exp (((φ + 2 * Real.arctan (d j) : ℝ) : ℂ) * Complex.I)) * V.conjTranspose).det = 1 := by
      rw [← hG_eq]; exact hGdet
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (V.det * _), ← mul_assoc, ← Matrix.det_mul,
      hV'V, Matrix.det_one, one_mul, Matrix.det_diagonal] at hdet1
    rw [← hdet1, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [Complex.exp_eq_one_iff] at hdet_prod
  obtain ⟨m, hm⟩ := hdet_prod
  have hsum_eq : ∑ j : Fin 4, (φ + 2 * Real.arctan (d j)) = (m : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hm
    rw [Complex.mul_I_im, Complex.ofReal_re] at him
    have hrhs : (((m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
      rw [← mul_assoc, Complex.mul_I_im]
      norm_cast
    linarith
  let ψ : Fin 4 → ℝ := fun j =>
    φ + 2 * Real.arctan (d j) - if j = 0 then (m : ℝ) * (2 * Real.pi) else 0
  have hψ_sum : ∑ j : Fin 4, ψ j = 0 := by
    simp only [ψ, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hsum_eq, sub_self]
  have hψ_exp : ∀ j : Fin 4, Complex.exp ((ψ j : ℂ) * Complex.I) =
      Complex.exp (((φ + 2 * Real.arctan (d j) : ℝ) : ℂ) * Complex.I) := by
    intro j
    by_cases hj : j = 0
    · simp only [ψ, hj, ↓reduceIte]
      have : (((φ + 2 * Real.arctan (d 0) - (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
          (((φ + 2 * Real.arctan (d 0) : ℝ) : ℂ) * Complex.I) -
          ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    · simp [ψ, hj]
  let X : Matrix (Fin 4) (Fin 4) ℂ := V * Matrix.diagonal (fun j => (ψ j : ℂ) * Complex.I) * V.conjTranspose
  refine ⟨X, ?_, ?_, ?_⟩
  · simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [Matrix.diagonal_conjTranspose]
    have hneg : Matrix.diagonal (star (fun j : Fin 4 => (ψ j : ℂ) * Complex.I)) =
        -Matrix.diagonal (fun j : Fin 4 => (ψ j : ℂ) * Complex.I) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Complex.star_def, Complex.conj_ofReal]
      · simp [hij]
    rw [hneg, Matrix.neg_mul, Matrix.mul_neg]
  · calc X.trace
        = (V.conjTranspose * (V * Matrix.diagonal (fun j => (ψ j : ℂ) * Complex.I))).trace :=
          Matrix.trace_mul_comm _ _
      _ = (V.conjTranspose * V * Matrix.diagonal (fun j => (ψ j : ℂ) * Complex.I)).trace := by
          simp [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun j => (ψ j : ℂ) * Complex.I)).trace := by rw [hV'V, one_mul]
      _ = ∑ j : Fin 4, (ψ j : ℂ) * Complex.I := Matrix.trace_diagonal _
      _ = ((∑ j : Fin 4, ψ j : ℝ) : ℂ) * Complex.I := by rw [Complex.ofReal_sum, Finset.sum_mul]
      _ = 0 := by rw [hψ_sum]; simp
  · let uV : (Matrix (Fin 4) (Fin 4) ℂ)ˣ := ⟨V, V.conjTranspose, hVV', hV'V⟩
    change mexp ((uV : Matrix (Fin 4) (Fin 4) ℂ) *
      Matrix.diagonal (fun j => (ψ j : ℂ) * Complex.I) *
      ((uV⁻¹ : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) : Matrix (Fin 4) (Fin 4) ℂ)) = G
    rw [mexp_units_conj, exp_diagonal_frob]
    rw [hG_eq]
    congr 2
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, hψ_exp]
    · simp [hij]

lemma SU4_subset_Hset (G : Matrix (Fin 4) (Fin 4) ℂ)
    (hG : G ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ) : G ∈ Hset := by
  obtain ⟨X, hskew, htr, hexp⟩ := exp_surjective_SU4 G hG
  have hX : X ∈ lieH := su4_subset_lieH hskew htr
  have h1 := hX.2.2 1
  rwa [one_smul, hexp] at h1

lemma exists_Mset_entry_close (G : Matrix (Fin 4) (Fin 4) ℂ)
    (hG : G ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ (Submonoid.closure (Set.range U) : Set (Matrix.specialUnitaryGroup (Fin 4) ℂ)),
      ∀ i j : Fin 4, ‖(W : Matrix (Fin 4) (Fin 4) ℂ) i j - G i j‖ < ε := by
  obtain ⟨Y, ⟨W, hW, rfl⟩, hdist⟩ := SU4_subset_Hset G hG ε hε
  refine ⟨W, hW, fun i j => ?_⟩
  calc ‖(W : Matrix (Fin 4) (Fin 4) ℂ) i j - G i j‖
      = ‖((W : Matrix (Fin 4) (Fin 4) ℂ) - G) i j‖ := rfl
    _ ≤ ‖(W : Matrix (Fin 4) (Fin 4) ℂ) - G‖ := frob_norm_entry_le _ i j
    _ = ‖G - (W : Matrix (Fin 4) (Fin 4) ℂ)‖ := norm_sub_rev _ _
    _ < ε := hdist

end Frobenius

lemma dense_submonoid_U :
    Dense (Submonoid.closure (Set.range U) : Set (Matrix.specialUnitaryGroup (Fin 4) ℂ)) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro G
  have hex : ∀ n : ℕ, ∃ W ∈ (Submonoid.closure (Set.range U) : Set (Matrix.specialUnitaryGroup (Fin 4) ℂ)),
      ∀ i j : Fin 4, ‖(W : Matrix (Fin 4) (Fin 4) ℂ) i j - (G : Matrix (Fin 4) (Fin 4) ℂ) i j‖ <
        1 / ((n : ℝ) + 1) :=
    fun n => exists_Mset_entry_close G.1 G.2 (by positivity)
  choose W hW hclose using hex
  have htend_entry : ∀ i j : Fin 4,
      Filter.Tendsto (fun n : ℕ => (W n : Matrix (Fin 4) (Fin 4) ℂ) i j)
        Filter.atTop (nhds ((G : Matrix (Fin 4) (Fin 4) ℂ) i j)) := by
    intro i j
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    calc ‖(W n : Matrix (Fin 4) (Fin 4) ℂ) i j - (G : Matrix (Fin 4) (Fin 4) ℂ) i j‖
        < 1 / ((n : ℝ) + 1) := hclose n i j
      _ < ε := by
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [div_lt_iff₀ hn1]
          have h1 : 1 / ε < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            linarith
          have := (div_lt_iff₀ hε).mp h1
          linarith
  have htend_mat : Filter.Tendsto (fun n : ℕ => (W n : Matrix (Fin 4) (Fin 4) ℂ))
      Filter.atTop (nhds (G : Matrix (Fin 4) (Fin 4) ℂ)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (htend_entry i)
  have htend_G : Filter.Tendsto W Filter.atTop (nhds G) :=
    tendsto_subtype_rng.mpr htend_mat
  exact mem_closure_of_tendsto htend_G (Filter.Eventually.of_forall hW)

lemma dense_subgroup_U :
    Dense (Subgroup.closure (Set.range U) : Set (Matrix.specialUnitaryGroup (Fin 4) ℂ)) :=
  dense_submonoid_U.mono fun x hx => by
    have hsub : Submonoid.closure (Set.range U) ≤ (Subgroup.closure (Set.range U)).toSubmonoid :=
      Submonoid.closure_le.mpr Subgroup.subset_closure
    exact hsub hx

end

end OMA.P_mo_230512_c3

open OMA.S_mo_230512_c3 OMA.P_mo_230512_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_230512_c3.main := by
  refine ⟨4, le_refl 4, U, U_injective, ?_, ?_, ?_, dense_submonoid_U, dense_subgroup_U⟩
  · intro i j hne h1 h2
    fin_cases i <;> fin_cases j <;> simp [cyclicNext] at hne h1 h2
    · exact U_comm_nonadj P_mul_nonadj_02 P_mul_nonadj_20
    · exact U_comm_nonadj P_mul_nonadj_13 P_mul_nonadj_31
    · exact U_comm_nonadj P_mul_nonadj_20 P_mul_nonadj_02
    · exact U_comm_nonadj P_mul_nonadj_31 P_mul_nonadj_13
  · intro i
    have hnext : cyclicNext (by omega : 0 < 4) i = i + 1 := by
      fin_cases i <;> rfl
    rw [hnext]
    exact U_braid i
  · intro i
    have hnext : cyclicNext (by omega : 0 < 4) i = i + 1 := by
      fin_cases i <;> rfl
    rw [hnext]
    exact U_not_comm_adj i
