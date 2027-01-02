import OMAStatements.S_mo_360988_c3

/-!
Proof of `OMA.S_mo_360988_c3.main`.

The balanced residue helpers, `MatModEq` toolkit, Dixon linear lifting correctness,
Cramer adjugate equivalence, Leibniz cofactor bound, Hensel-Newton quadratic lifting
correctness, unimodularity dichotomy, and nonnegative-digit non-termination trap are
reused and adapted from `mo-360988-c2`. This proof adds:
- bounded modular inverse representatives `0 <= B0 i j < x`;
- explicit closed-form step horizons `dixonHorizon`, `dpoSteps`, and `baseLiftSteps`;
- operational semantics, exact AST-derived operation counts (`progMatMuls`, `progScalarOps`),
  and per-instruction intermediate magnitude bounds (`TraceBounded`) for the straight-line
  matrix machine programs `dixonProg`, `henselProg`, `quadCertProg`, `dpoProg`, and `dpoBootProg`;
- full correctness, ghost invariants, ghost magnitude bounds, uniform polynomial trace bounds,
  and logarithmic bit-length bounds for Pauderis-Storjohann generalized Double-plus-One lifting,
  both directly for large `x` and bootstrapped for arbitrary `x >= 3`;
- direct proof that termwise products `a_0 * b_m` with both balanced and nonnegative
  leading `x`-adic digits of `A` remain nonzero infinitely often on `A = B = 2 • 1` at `x = 3`.
-/

namespace OMA.P_mo_360988_c3

open OMA.S_mo_360988_c3

/-! Section 1: Balanced Residue, Quotient, and Matrix Entry Bound Helpers -/

private def balQuot (x a : ℤ) : ℤ :=
  (a - balMod x a) / x

private def geomSum (x : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => 1 + x * geomSum x k

private lemma emod_eq_of_dvd_sub {m a b : ℤ} (h : m ∣ (a - b)) : a % m = b % m := by
  obtain ⟨k, hk⟩ := h
  have ha : a = b + m * k := by linarith
  rw [ha, Int.add_mul_emod_self_left]

private lemma balMod_dvd_sub (x a : ℤ) : x ∣ (balMod x a - a) := by
  have hdiv : x * (a / x) + a % x = a := Int.mul_ediv_add_emod a x
  unfold balMod
  dsimp only
  split_ifs
  · exact ⟨-(a / x) - 1, by linarith⟩
  · exact ⟨-(a / x), by linarith⟩

private lemma balMod_eq_of_dvd {x a b : ℤ} (h : x ∣ (a - b)) : balMod x a = balMod x b := by
  unfold balMod
  rw [emod_eq_of_dvd_sub h]

private lemma balMod_zero {x : ℤ} (hx : 0 ≤ x) : balMod x 0 = 0 := by
  unfold balMod
  simp only [Int.zero_emod, mul_zero]
  split_ifs with h
  · omega
  · rfl

private lemma balMod_bounds {x a : ℤ} (hx : 3 ≤ x) :
    -((x - 1) / 2) ≤ balMod x a ∧ balMod x a ≤ x / 2 := by
  have h1 : 0 ≤ a % x := Int.emod_nonneg a (by omega)
  have h2 : a % x < x := Int.emod_lt_of_pos a (by omega)
  unfold balMod
  dsimp only
  split_ifs <;> omega

private lemma balMod_abs_le {x a : ℤ} (hx : 3 ≤ x) : |balMod x a| ≤ x / 2 := by
  have h := balMod_bounds (a := a) hx
  rw [abs_le]
  omega

private lemma two_mul_balMod_abs_le {x a : ℤ} (hx : 3 ≤ x) : 2 * |balMod x a| ≤ x := by
  have h := balMod_abs_le (a := a) hx
  omega

private lemma balMod_eq_self {x a : ℤ} (hx : 3 ≤ x) (hlo : -x < 2 * a) (hhi : 2 * a ≤ x) :
    balMod x a = a := by
  unfold balMod
  dsimp only
  by_cases ha : 0 ≤ a
  · have hmod : a % x = a := Int.emod_eq_of_lt ha (by omega)
    rw [hmod]
    split_ifs <;> omega
  · have hmod : a % x = a + x := by
      have hshift : a % x = (a + x) % x := (Int.add_emod_right a x).symm
      rw [hshift, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]
    split_ifs <;> omega

private lemma balMod_eq_self_of_three_mul_abs {x a : ℤ} (hx : 3 ≤ x)
    (h : 3 * |a| ≤ x - 1) : balMod x a = a := by
  have habs : -|a| ≤ a ∧ a ≤ |a| := ⟨neg_abs_le a, le_abs_self a⟩
  exact balMod_eq_self hx (by omega) (by omega)

private lemma balMod_add_mul_balQuot {x a : ℤ} : balMod x a + x * balQuot x a = a := by
  obtain ⟨k, hk⟩ := balMod_dvd_sub x a
  have hdvd : x ∣ (a - balMod x a) := ⟨-k, by linarith⟩
  have hmul : x * balQuot x a = a - balMod x a := Int.mul_ediv_cancel' hdvd
  linarith

private lemma geomSum_mul_sub (x : ℤ) : ∀ k : ℕ, (x - 1) * geomSum x k = x ^ k - 1
  | 0 => by simp [geomSum]
  | k + 1 => by
    have ih := geomSum_mul_sub x k
    calc
      (x - 1) * geomSum x (k + 1) = (x - 1) + x * ((x - 1) * geomSum x k) := by
        simp only [geomSum]; ring
      _ = (x - 1) + x * (x ^ k - 1) := by rw [ih]
      _ = x ^ (k + 1) - 1 := by rw [pow_succ']; ring

private lemma geomSum_nonneg {x : ℤ} (hx : 1 ≤ x) : ∀ k : ℕ, 0 ≤ geomSum x k
  | 0 => by simp [geomSum]
  | k + 1 => by
    have ih := geomSum_nonneg hx k
    simp only [geomSum]
    nlinarith

private lemma balQuot_iterate_eq_zero {x : ℤ} (hx : 3 ≤ x) :
    ∀ (K : ℕ) (z : ℤ),
      -((x - 1) / 2) * geomSum x K ≤ z →
      z ≤ (x / 2) * geomSum x K →
      (balQuot x)^[K] z = 0
  | 0, z, hlo, hhi => by
    simp only [geomSum, mul_zero] at hlo hhi
    simp only [Function.iterate_zero, id_eq]
    omega
  | K + 1, z, hlo, hhi => by
    rw [Function.iterate_succ_apply]
    have hsplit : balMod x z + x * balQuot x z = z := balMod_add_mul_balQuot
    have hbd := balMod_bounds (a := z) hx
    have hsum : (x - 1) / 2 + x / 2 = x - 1 := by omega
    simp only [geomSum] at hlo hhi
    have hq_lo : -((x - 1) / 2) * geomSum x K ≤ balQuot x z := by
      have h1 : x * (balQuot x z + ((x - 1) / 2) * geomSum x K) ≥ -(x - 1) := by nlinarith
      nlinarith
    have hq_hi : balQuot x z ≤ (x / 2) * geomSum x K := by
      have h1 : x * (balQuot x z - (x / 2) * geomSum x K) ≤ x - 1 := by nlinarith
      nlinarith
    exact balQuot_iterate_eq_zero hx K (balQuot x z) hq_lo hq_hi

private lemma balQuot_iterate_eq_zero_of_three_mul_abs {x : ℤ} {K : ℕ} {z : ℤ}
    (hx : 3 ≤ x) (h : 3 * |z| ≤ x ^ K - 1) : (balQuot x)^[K] z = 0 := by
  have hg_eq : (x - 1) * geomSum x K = x ^ K - 1 := geomSum_mul_sub x K
  have hg_nn : 0 ≤ geomSum x K := geomSum_nonneg (by omega) K
  have h3L : x - 1 ≤ 3 * ((x - 1) / 2) := by omega
  have hLU : (x - 1) / 2 ≤ x / 2 := by omega
  have habs_le : |z| ≤ ((x - 1) / 2) * geomSum x K := by nlinarith
  have hlo : -((x - 1) / 2) * geomSum x K ≤ z := by
    have := neg_abs_le z
    linarith
  have hhi : z ≤ (x / 2) * geomSum x K := by
    have := le_abs_self z
    nlinarith
  exact balQuot_iterate_eq_zero hx K z hlo hhi

private lemma matMul_abs_le {n : ℕ} {P Q : MatZ n} {M_P M_Q : ℤ}
    (hP0 : 0 ≤ M_P) (hP : ∀ i j, |P i j| ≤ M_P) (hQ : ∀ i j, |Q i j| ≤ M_Q) (i j : Fin n) :
    |(P * Q) i j| ≤ (n : ℤ) * M_P * M_Q := by
  rw [Matrix.mul_apply]
  have h1 : |∑ k : Fin n, P i k * Q k j| ≤ ∑ _k : Fin n, M_P * M_Q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hP i k) (hQ k j) (abs_nonneg _) hP0
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using h1

private lemma matMul_two_abs_le_left {n : ℕ} {P Q : MatZ n} {M_P M_Q : ℤ}
    (hP0 : 0 ≤ M_P) (hP : ∀ i j, 2 * |P i j| ≤ M_P) (hQ : ∀ i j, |Q i j| ≤ M_Q) (i j : Fin n) :
    2 * |(P * Q) i j| ≤ (n : ℤ) * M_P * M_Q := by
  rw [Matrix.mul_apply]
  have h1 : 2 * |∑ k : Fin n, P i k * Q k j| ≤ ∑ _k : Fin n, M_P * M_Q := by
    calc
      2 * |∑ k : Fin n, P i k * Q k j|
          ≤ 2 * ∑ k : Fin n, |P i k * Q k j| := by
            have := Finset.abs_sum_le_sum_abs (fun k : Fin n => P i k * Q k j) Finset.univ
            linarith
      _ = ∑ k : Fin n, (2 * |P i k|) * |Q k j| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [abs_mul]; ring
      _ ≤ ∑ _k : Fin n, M_P * M_Q := Finset.sum_le_sum fun k _ =>
            mul_le_mul (hP i k) (hQ k j) (abs_nonneg _) hP0
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using h1

private lemma matMul_four_abs_le_right {n : ℕ} {P Q : MatZ n} {M_P M_Q : ℤ}
    (hP0 : 0 ≤ M_P) (hP : ∀ i j, |P i j| ≤ M_P) (hQ : ∀ i j, 4 * |Q i j| ≤ M_Q) (i j : Fin n) :
    4 * |(P * Q) i j| ≤ (n : ℤ) * M_P * M_Q := by
  rw [Matrix.mul_apply]
  have h1 : 4 * |∑ k : Fin n, P i k * Q k j| ≤ ∑ _k : Fin n, M_P * M_Q := by
    calc
      4 * |∑ k : Fin n, P i k * Q k j|
          ≤ 4 * ∑ k : Fin n, |P i k * Q k j| := by
            have := Finset.abs_sum_le_sum_abs (fun k : Fin n => P i k * Q k j) Finset.univ
            linarith
      _ = ∑ k : Fin n, |P i k| * (4 * |Q k j|) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [abs_mul]; ring
      _ ≤ ∑ _k : Fin n, M_P * M_Q := Finset.sum_le_sum fun k _ =>
            mul_le_mul (hP i k) (hQ k j) (by have := abs_nonneg (Q k j); linarith) hP0
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using h1

/-! Section 2: `MatModEq` Toolkit, Modular Commutativity, and Coprimality -/

private lemma matModEq_symm {n : ℕ} {m : ℤ} {P Q : MatZ n}
    (h : MatModEq m P Q) : MatModEq m Q P := fun i j => by
  obtain ⟨k, hk⟩ := h i j
  exact ⟨-k, by linarith⟩

private lemma matModEq_trans {n : ℕ} {m : ℤ} {P Q R : MatZ n}
    (h1 : MatModEq m P Q) (h2 : MatModEq m Q R) : MatModEq m P R := fun i j => by
  obtain ⟨k1, hk1⟩ := h1 i j
  obtain ⟨k2, hk2⟩ := h2 i j
  exact ⟨k1 + k2, by linarith⟩

private lemma matModEq_neg {n : ℕ} {m : ℤ} {P Q : MatZ n}
    (h : MatModEq m P Q) : MatModEq m (-P) (-Q) := fun i j => by
  obtain ⟨k, hk⟩ := h i j
  exact ⟨-k, by simp only [Matrix.neg_apply]; linarith⟩

private lemma matModEq_mul_left {n : ℕ} {m : ℤ} (R : MatZ n)
    {P Q : MatZ n} (h : MatModEq m P Q) :
    MatModEq m (R * P) (R * Q) := fun i j => by
  have heq : (R * P) i j - (R * Q) i j = ∑ k : Fin n, R i k * (P k j - Q k j) := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, mul_sub]
  rw [heq]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (h k j) _

private lemma matModEq_mul_right {n : ℕ} {m : ℤ} (R : MatZ n)
    {P Q : MatZ n} (h : MatModEq m P Q) :
    MatModEq m (P * R) (Q * R) := fun i j => by
  have heq : (P * R) i j - (Q * R) i j = ∑ k : Fin n, (P i k - Q i k) * R k j := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, sub_mul]
  rw [heq]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (h i k) _

private lemma matModEq_map_balMod {n : ℕ} (m : ℤ) (P : MatZ n) :
    MatModEq m (P.map (balMod m)) P := fun i j => by
  simpa only [Matrix.map_apply] using balMod_dvd_sub m (P i j)

private lemma matModEq_map_emod {n : ℕ} (m : ℤ) (P : MatZ n) :
    MatModEq m (P.map (fun z => z % m)) P := fun i j => by
  have hdiv : m * (P i j / m) + P i j % m = P i j := Int.mul_ediv_add_emod (P i j) m
  exact ⟨-(P i j / m), by simp only [Matrix.map_apply]; linarith⟩

private lemma map_balMod_eq_of_matModEq {n : ℕ} {m : ℤ} {P Q : MatZ n}
    (h : MatModEq m P Q) : P.map (balMod m) = Q.map (balMod m) := by
  ext i j
  simp only [Matrix.map_apply]
  exact balMod_eq_of_dvd (h i j)

private lemma map_emod_eq_of_matModEq {n : ℕ} {m : ℤ} {P Q : MatZ n}
    (h : MatModEq m P Q) : P.map (fun z => z % m) = Q.map (fun z => z % m) := by
  ext i j
  simp only [Matrix.map_apply]
  exact emod_eq_of_dvd_sub (h i j)

private lemma matModEq_mul_one_comm {n : ℕ} {x : ℤ} {B B₀ : MatZ n}
    (hx : 1 ≤ x) (h : MatModEq x (B * B₀) 1) : MatModEq x (B₀ * B) 1 := by
  let φ : ℤ →+* ZMod x.toNat := Int.castRingHom (ZMod x.toNat)
  have hx_cast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
  set P : Matrix (Fin n) (Fin n) (ZMod x.toNat) := φ.mapMatrix B
  set Q : Matrix (Fin n) (Fin n) (ZMod x.toNat) := φ.mapMatrix B₀
  have h1 : P * Q = 1 := by
    have hmul : P * Q = φ.mapMatrix (B * B₀) := (map_mul φ.mapMatrix B B₀).symm
    rw [hmul]
    ext i j
    have hdvd : (x.toNat : ℤ) ∣ ((B * B₀) i j - (1 : MatZ n) i j) := by
      rw [hx_cast]
      exact h i j
    have hz : (((B * B₀) i j - (1 : MatZ n) i j : ℤ) : ZMod x.toNat) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    have hsub : (((B * B₀) i j : ℤ) : ZMod x.toNat) -
        (((1 : MatZ n) i j : ℤ) : ZMod x.toNat) = 0 := by
      simpa [Int.cast_sub] using hz
    have heq := sub_eq_zero.mp hsub
    simpa [φ, RingHom.mapMatrix_apply, Matrix.one_apply] using heq
  have hdet : P.det * Q.det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  have hQ : Q = Q.det • P.adjugate := by
    calc
      Q = (Q.det * P.det) • Q := by rw [mul_comm, hdet, one_smul]
      _ = Q.det • (P.det • Q) := by rw [smul_smul]
      _ = Q.det • ((P.adjugate * P) * Q) := by
          rw [Matrix.adjugate_mul, smul_mul_assoc, Matrix.one_mul]
      _ = Q.det • (P.adjugate * (P * Q)) := by rw [Matrix.mul_assoc]
      _ = Q.det • P.adjugate := by rw [h1, Matrix.mul_one]
  have h2 : Q * P = 1 := by
    calc
      Q * P = (Q.det • P.adjugate) * P := congrArg (· * P) hQ
      _ = Q.det • (P.adjugate * P) := smul_mul_assoc _ _ _
      _ = Q.det • (P.det • (1 : Matrix (Fin n) (Fin n) (ZMod x.toNat))) := by
          rw [Matrix.adjugate_mul]
      _ = (Q.det * P.det) • (1 : Matrix (Fin n) (Fin n) (ZMod x.toNat)) := by rw [smul_smul]
      _ = 1 := by rw [mul_comm, hdet, one_smul]
  have h2' : φ.mapMatrix (B₀ * B) = φ.mapMatrix 1 := by
    rw [map_mul, map_one]
    exact h2
  intro i j
  have hij : φ.mapMatrix (B₀ * B) i j = φ.mapMatrix 1 i j := congrFun (congrFun h2' i) j
  have hz : (((B₀ * B) i j - (1 : MatZ n) i j : ℤ) : ZMod x.toNat) = 0 := by
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (by simpa [φ, RingHom.mapMatrix_apply] using hij)
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  rwa [hx_cast] at hdvd

private lemma isCoprime_det_of_matModEq {n : ℕ} {x : ℤ} {B B₀ : MatZ n}
    (hx : 1 ≤ x) (h : MatModEq x (B * B₀) 1) : IsCoprime B.det x := by
  let φ : ℤ →+* ZMod x.toNat := Int.castRingHom (ZMod x.toNat)
  have hx_cast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
  have h1 : φ.mapMatrix (B * B₀) = 1 := by
    ext i j
    have hdvd : (x.toNat : ℤ) ∣ ((B * B₀) i j - (1 : MatZ n) i j) := by
      rw [hx_cast]
      exact h i j
    have hz : (((B * B₀) i j - (1 : MatZ n) i j : ℤ) : ZMod x.toNat) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    have hsub : (((B * B₀) i j : ℤ) : ZMod x.toNat) -
        (((1 : MatZ n) i j : ℤ) : ZMod x.toNat) = 0 := by
      simpa [Int.cast_sub] using hz
    have heq := sub_eq_zero.mp hsub
    simpa [φ, RingHom.mapMatrix_apply, Matrix.one_apply] using heq
  have hdet : ((B.det * B₀.det - 1 : ℤ) : ZMod x.toNat) = 0 := by
    have hmap : φ (B * B₀).det = 1 := by
      rw [RingHom.map_det, h1, Matrix.det_one]
    rw [Matrix.det_mul, map_mul] at hmap
    rw [Int.cast_sub, Int.cast_mul, Int.cast_one]
    exact sub_eq_zero.mpr (by simpa [φ] using hmap)
  have hdvd : x ∣ (B.det * B₀.det - 1) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdet
    rwa [hx_cast] at this
  obtain ⟨k, hk⟩ := hdvd
  exact ⟨B₀.det, -k, by linarith⟩

private lemma one_le_MB_of_det_ne_zero {n M_B : ℕ} (hn : 1 ≤ n)
    {B : MatZ n} (hdet : B.det ≠ 0) (hB : MatBound M_B B) : 1 ≤ M_B := by
  by_contra h
  have h0 : M_B = 0 := by omega
  have hB0 : B = 0 := by
    ext i j
    have hij := hB i j
    rw [h0] at hij
    simp only [Nat.cast_zero] at hij
    exact abs_nonpos_iff.mp hij
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [hB0, Matrix.det_zero] at hdet
  exact hdet rfl

private lemma smul_map_ediv {n : ℕ} {x : ℤ} {M : MatZ n}
    (h : ∀ i j, x ∣ M i j) : x • M.map (fun z => z / x) = M := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact Int.mul_ediv_cancel' (h i j)

private lemma map_ediv_smul {n : ℕ} {x : ℤ} (hx : x ≠ 0) (M : MatZ n) :
    (x • M).map (fun z => z / x) = M := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact Int.mul_ediv_cancel_left (M i j) hx

/-! Section 3: Clause 1 (Bounded Modular Inverse Existence) -/

private lemma clause1 (n : ℕ) (B : MatZ n) (x : ℤ) (hcop : IsCoprime B.det x) :
    ∃ B₀ : MatZ n, MatModEq x (B * B₀) 1 ∧ (1 ≤ x → ∀ i j, 0 ≤ B₀ i j ∧ B₀ i j < x) := by
  obtain ⟨u, v, huv⟩ := hcop
  set B₀' : MatZ n := u • B.adjugate
  have hinv' : MatModEq x (B * B₀') 1 := by
    intro i j
    have hmul : B * B₀' = (u * B.det) • (1 : MatZ n) := by
      simp only [B₀', Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    rw [hmul]
    simp only [Matrix.smul_apply, smul_eq_mul]
    have h1 : u * B.det - 1 = -(v * x) := by linarith
    refine ⟨-v * (1 : MatZ n) i j, ?_⟩
    calc
      u * B.det * (1 : MatZ n) i j - (1 : MatZ n) i j
          = (u * B.det - 1) * (1 : MatZ n) i j := by ring
      _ = (-(v * x)) * (1 : MatZ n) i j := by rw [h1]
      _ = x * (-v * (1 : MatZ n) i j) := by ring
  by_cases hx : 1 ≤ x
  · refine ⟨B₀'.map (fun z => z % x), ?_, ?_⟩
    · exact matModEq_trans (matModEq_mul_left B (matModEq_map_emod x B₀')) hinv'
    · intro _ i j
      simp only [Matrix.map_apply]
      exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  · exact ⟨B₀', hinv', fun h => absurd h hx⟩

/-! Section 4: Explicit Closed-Form Horizons, `baseLiftSteps`, and Log Bounds -/

private lemma factorial_le_pow : ∀ n : ℕ, Nat.factorial n ≤ n ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := factorial_le_pow n
    have hpow : n ^ n ≤ (n + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ n) n
    calc
      Nat.factorial (n + 1) = (n + 1) * Nat.factorial n := Nat.factorial_succ n
      _ ≤ (n + 1) * n ^ n := Nat.mul_le_mul_left (n + 1) ih
      _ ≤ (n + 1) * (n + 1) ^ n := Nat.mul_le_mul_left (n + 1) hpow
      _ = (n + 1) ^ (n + 1) := by rw [pow_succ']

private lemma four_mul_bound_lt_two_pow_dixonHorizon {n M_A M_B : ℕ} (hn : 1 ≤ n) :
    4 * (n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1)) < 2 ^ dixonHorizon n M_A M_B := by
  have hfac : n * Nat.factorial (n - 1) = Nat.factorial n := Nat.mul_factorial_pred (by omega)
  rw [hfac]
  set an : ℕ := bitLen n
  set aA : ℕ := bitLen M_A
  set aB : ℕ := bitLen M_B
  have hn_lt : n < 2 ^ an := Nat.lt_pow_succ_log_self (by decide) n
  have hA_lt : M_A < 2 ^ aA := Nat.lt_pow_succ_log_self (by decide) M_A
  have hB_lt : M_B < 2 ^ aB := Nat.lt_pow_succ_log_self (by decide) M_B
  have hfac_le : Nat.factorial n ≤ 2 ^ (n * an) := by
    calc
      Nat.factorial n ≤ n ^ n := factorial_le_pow n
      _ ≤ (2 ^ an) ^ n := Nat.pow_le_pow_left (le_of_lt hn_lt) n
      _ = 2 ^ (an * n) := (pow_mul 2 an n).symm
      _ = 2 ^ (n * an) := by rw [mul_comm]
  have hB_le : M_B ^ (n - 1) ≤ 2 ^ ((n - 1) * aB) := by
    calc
      M_B ^ (n - 1) ≤ (2 ^ aB) ^ (n - 1) := Nat.pow_le_pow_left (le_of_lt hB_lt) (n - 1)
      _ = 2 ^ (aB * (n - 1)) := (pow_mul 2 aB (n - 1)).symm
      _ = 2 ^ ((n - 1) * aB) := by rw [mul_comm]
  have h1 : Nat.factorial n * M_A < 2 ^ (n * an) * 2 ^ aA := by
    calc
      Nat.factorial n * M_A ≤ 2 ^ (n * an) * M_A := Nat.mul_le_mul_right M_A hfac_le
      _ < 2 ^ (n * an) * 2 ^ aA := Nat.mul_lt_mul_of_pos_left hA_lt (Nat.two_pow_pos _)
  have h2 : Nat.factorial n * M_A * M_B ^ (n - 1) <
      (2 ^ (n * an) * 2 ^ aA) * 2 ^ ((n - 1) * aB) := by
    calc
      Nat.factorial n * M_A * M_B ^ (n - 1)
          ≤ Nat.factorial n * M_A * 2 ^ ((n - 1) * aB) := Nat.mul_le_mul_left _ hB_le
      _ < (2 ^ (n * an) * 2 ^ aA) * 2 ^ ((n - 1) * aB) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
  have h3 : 4 * (Nat.factorial n * M_A * M_B ^ (n - 1)) <
      2 ^ 2 * ((2 ^ (n * an) * 2 ^ aA) * 2 ^ ((n - 1) * aB)) :=
    Nat.mul_lt_mul_of_pos_left h2 (by decide)
  have hrhs : 2 ^ 2 * ((2 ^ (n * an) * 2 ^ aA) * 2 ^ ((n - 1) * aB)) =
      2 ^ dixonHorizon n M_A M_B := by
    simp only [← pow_add, dixonHorizon, an, aA, aB]
    congr 1
    ring
  rw [← hrhs]
  exact h3

private lemma four_mul_bound_lt_pow_x {n M_A M_B K : ℕ} {x : ℤ}
    (hn : 1 ≤ n) (hx : 3 ≤ x) (hK : dixonHorizon n M_A M_B ≤ K) :
    4 * ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) < x ^ K := by
  have hnat := four_mul_bound_lt_two_pow_dixonHorizon (M_A := M_A) (M_B := M_B) hn
  have hZ : 4 * ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) <
      (2 : ℤ) ^ dixonHorizon n M_A M_B := by
    exact_mod_cast hnat
  have hpow1 : (2 : ℤ) ^ dixonHorizon n M_A M_B ≤ (2 : ℤ) ^ K :=
    pow_le_pow_right₀ (by norm_num) hK
  have hpow2 : (2 : ℤ) ^ K ≤ x ^ K :=
    pow_le_pow_left₀ (by norm_num) (by omega) K
  linarith

private lemma dixonHorizon_le_two_pow_dpoSteps_sub_one (n M_A M_B : ℕ) :
    dixonHorizon n M_A M_B ≤ 2 ^ dpoSteps n M_A M_B - 1 := by
  have h : dixonHorizon n M_A M_B + 1 < 2 ^ dpoSteps n M_A M_B :=
    Nat.lt_pow_succ_log_self (by decide) (dixonHorizon n M_A M_B + 1)
  omega

private lemma baseLiftStepsAux_le (x : ℤ) (T : ℕ) :
    ∀ (fuel r : ℕ) (m : ℤ), baseLiftStepsAux x T fuel r m ≤ r + fuel
  | 0, r, _ => by simp [baseLiftStepsAux]
  | fuel + 1, r, m => by
    simp only [baseLiftStepsAux]
    split_ifs
    · omega
    · have ih := baseLiftStepsAux_le x T fuel (r + 1) (m * m)
      omega

private lemma baseLiftSteps_le (x : ℤ) (T : ℕ) :
    baseLiftSteps x T ≤ bitLen (bitLen T) := by
  simpa [baseLiftSteps] using baseLiftStepsAux_le x T (bitLen (bitLen T)) 0 x

private lemma pow_two_pow_succ (x : ℤ) (r : ℕ) :
    x ^ (2 ^ (r + 1)) = x ^ (2 ^ r) * x ^ (2 ^ r) := by
  rw [pow_succ, mul_two, pow_add]

private lemma baseLiftStepsAux_lower {x : ℤ} {T : ℕ} :
    ∀ (fuel r : ℕ) (m : ℤ),
      m = x ^ (2 ^ r) →
      (T : ℤ) ≤ x ^ (2 ^ (r + fuel)) →
      (T : ℤ) ≤ x ^ (2 ^ (baseLiftStepsAux x T fuel r m))
  | 0, r, m, _, hT => by simpa [baseLiftStepsAux] using hT
  | fuel + 1, r, m, hm, hT => by
    simp only [baseLiftStepsAux]
    split_ifs with hle
    · rwa [← hm]
    · apply baseLiftStepsAux_lower fuel (r + 1) (m * m)
      · rw [hm, pow_two_pow_succ]
      · have hidx : r + 1 + fuel = r + (fuel + 1) := by omega
        rwa [hidx]

private lemma baseLiftSteps_lower {x : ℤ} (hx : 3 ≤ x) (T : ℕ) :
    (T : ℤ) ≤ x ^ (2 ^ baseLiftSteps x T) := by
  unfold baseLiftSteps
  apply baseLiftStepsAux_lower (bitLen (bitLen T)) 0 x (by simp)
  rw [zero_add]
  have h1 : T < 2 ^ bitLen T := Nat.lt_pow_succ_log_self (by decide) T
  have h2 : bitLen T < 2 ^ bitLen (bitLen T) :=
    Nat.lt_pow_succ_log_self (by decide) (bitLen T)
  have h3 : 2 ^ bitLen T ≤ 2 ^ (2 ^ bitLen (bitLen T)) :=
    Nat.pow_le_pow_right (by decide) (le_of_lt h2)
  have h4 : (T : ℤ) ≤ (2 : ℤ) ^ (2 ^ bitLen (bitLen T)) := by
    exact_mod_cast le_of_lt (lt_of_lt_of_le h1 h3)
  have h5 : (2 : ℤ) ^ (2 ^ bitLen (bitLen T)) ≤ x ^ (2 ^ bitLen (bitLen T)) :=
    pow_le_pow_left₀ (by norm_num) (by omega) _
  exact h4.trans h5

private lemma baseLiftStepsAux_upper {x : ℤ} {T : ℕ} (hx : 1 ≤ x) :
    ∀ (fuel r : ℕ) (m : ℤ),
      m = x ^ (2 ^ r) →
      m ≤ max x ((T : ℤ) ^ 2) →
      x ^ (2 ^ (baseLiftStepsAux x T fuel r m)) ≤ max x ((T : ℤ) ^ 2)
  | 0, r, m, hm, hle => by
    simp only [baseLiftStepsAux]
    rwa [← hm]
  | fuel + 1, r, m, hm, hle => by
    simp only [baseLiftStepsAux]
    split_ifs with hT
    · rwa [← hm]
    · apply baseLiftStepsAux_upper hx fuel (r + 1) (m * m)
      · rw [hm, pow_two_pow_succ]
      · have hm0 : 0 ≤ m := by rw [hm]; exact pow_nonneg (by omega) _
        have hmT : m < (T : ℤ) := not_le.mp hT
        have hsq : m * m ≤ (T : ℤ) ^ 2 := by nlinarith
        exact hsq.trans (le_max_right _ _)

private lemma baseLiftSteps_upper {x : ℤ} (hx : 1 ≤ x) (T : ℕ) :
    x ^ (2 ^ baseLiftSteps x T) ≤ max x ((T : ℤ) ^ 2) := by
  unfold baseLiftSteps
  exact baseLiftStepsAux_upper hx (bitLen (bitLen T)) 0 x (by simp) (le_max_left _ _)

private lemma entryCap_log_bound (n M_A M_B xN : ℕ) :
    bitLen (n * (M_A + n ^ 3 * M_B ^ 2 + M_B) * xN) ≤
      4 * bitLen n + 2 * bitLen M_B + bitLen M_A + bitLen xN + 2 := by
  set a : ℕ := bitLen n
  set b : ℕ := bitLen M_B
  set c : ℕ := bitLen M_A
  set e : ℕ := bitLen xN
  set E : ℕ := 4 * a + 2 * b + c + e
  have hn : n < 2 ^ a := Nat.lt_pow_succ_log_self (by decide) n
  have hB : M_B < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) M_B
  have hA : M_A < 2 ^ c := Nat.lt_pow_succ_log_self (by decide) M_A
  have hx : xN < 2 ^ e := Nat.lt_pow_succ_log_self (by decide) xN
  have hterm1 : n * M_A * xN < 2 ^ E := by
    have h1 : n * M_A * xN < 2 ^ a * 2 ^ c * 2 ^ e := by
      have h1a : n * M_A < 2 ^ a * 2 ^ c := by
        calc
          n * M_A ≤ 2 ^ a * M_A := Nat.mul_le_mul_right M_A (le_of_lt hn)
          _ < 2 ^ a * 2 ^ c := Nat.mul_lt_mul_of_pos_left hA (Nat.two_pow_pos _)
      calc
        n * M_A * xN ≤ 2 ^ a * 2 ^ c * xN := Nat.mul_le_mul_right xN (le_of_lt h1a)
        _ < 2 ^ a * 2 ^ c * 2 ^ e := Nat.mul_lt_mul_of_pos_left hx (by positivity)
    have h2 : 2 ^ a * 2 ^ c * 2 ^ e ≤ 2 ^ E := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le h1 h2
  have hterm2 : n * (n ^ 3 * M_B ^ 2) * xN < 2 ^ E := by
    have hn4 : n ^ 4 ≤ 2 ^ (4 * a) := by
      calc
        n ^ 4 ≤ (2 ^ a) ^ 4 := Nat.pow_le_pow_left (le_of_lt hn) 4
        _ = 2 ^ (4 * a) := by rw [← pow_mul, mul_comm]
    have hB2 : M_B ^ 2 ≤ 2 ^ (2 * b) := by
      calc
        M_B ^ 2 ≤ (2 ^ b) ^ 2 := Nat.pow_le_pow_left (le_of_lt hB) 2
        _ = 2 ^ (2 * b) := by rw [← pow_mul, mul_comm]
    have heq : n * (n ^ 3 * M_B ^ 2) * xN = (n ^ 4 * M_B ^ 2) * xN := by ring
    rw [heq]
    have h1 : (n ^ 4 * M_B ^ 2) * xN < (2 ^ (4 * a) * 2 ^ (2 * b)) * 2 ^ e := by
      calc
        (n ^ 4 * M_B ^ 2) * xN ≤ (2 ^ (4 * a) * 2 ^ (2 * b)) * xN :=
          Nat.mul_le_mul_right xN (Nat.mul_le_mul hn4 hB2)
        _ < (2 ^ (4 * a) * 2 ^ (2 * b)) * 2 ^ e :=
          Nat.mul_lt_mul_of_pos_left hx (by positivity)
    have h2 : (2 ^ (4 * a) * 2 ^ (2 * b)) * 2 ^ e ≤ 2 ^ E := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le h1 h2
  have hterm3 : n * M_B * xN < 2 ^ E := by
    have h1 : n * M_B * xN < 2 ^ a * 2 ^ b * 2 ^ e := by
      have h1a : n * M_B < 2 ^ a * 2 ^ b := by
        calc
          n * M_B ≤ 2 ^ a * M_B := Nat.mul_le_mul_right M_B (le_of_lt hn)
          _ < 2 ^ a * 2 ^ b := Nat.mul_lt_mul_of_pos_left hB (Nat.two_pow_pos _)
      calc
        n * M_B * xN ≤ 2 ^ a * 2 ^ b * xN := Nat.mul_le_mul_right xN (le_of_lt h1a)
        _ < 2 ^ a * 2 ^ b * 2 ^ e := Nat.mul_lt_mul_of_pos_left hx (by positivity)
    have h2 : 2 ^ a * 2 ^ b * 2 ^ e ≤ 2 ^ E := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le h1 h2
  have hcap_lt : n * (M_A + n ^ 3 * M_B ^ 2 + M_B) * xN < 2 ^ (E + 2) := by
    have hexpand : n * (M_A + n ^ 3 * M_B ^ 2 + M_B) * xN =
        n * M_A * xN + n * (n ^ 3 * M_B ^ 2) * xN + n * M_B * xN := by ring
    rw [hexpand]
    have h4 : 2 ^ (E + 2) = 4 * 2 ^ E := by rw [pow_add]; ring
    omega
  by_cases hz : n * (M_A + n ^ 3 * M_B ^ 2 + M_B) * xN = 0
  · rw [bitLen, hz, Nat.log_zero_right]
    omega
  · have hlog : Nat.log 2 (n * (M_A + n ^ 3 * M_B ^ 2 + M_B) * xN) < E + 2 :=
      Nat.log_lt_of_lt_pow hz hcap_lt
    unfold bitLen
    omega

private lemma bootCap_log_bound (n M_A M_B xN : ℕ) :
    let T : ℕ := max (6 * n ^ 2 * M_B) (2 * M_A)
    let XCap : ℕ := max xN (T ^ 2)
    bitLen (n * (M_A + n ^ 3 * M_B ^ 2 + 3 * M_B) * XCap ^ 2) ≤
      12 * bitLen n + 6 * bitLen M_B + 5 * bitLen M_A + 2 * bitLen xN + 19 := by
  dsimp only
  set T : ℕ := max (6 * n ^ 2 * M_B) (2 * M_A)
  set XCap : ℕ := max xN (T ^ 2)
  set a : ℕ := bitLen n
  set b : ℕ := bitLen M_B
  set c : ℕ := bitLen M_A
  set e : ℕ := bitLen xN
  have hn : n < 2 ^ a := Nat.lt_pow_succ_log_self (by decide) n
  have hB : M_B < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) M_B
  have hA : M_A < 2 ^ c := Nat.lt_pow_succ_log_self (by decide) M_A
  have hx : xN < 2 ^ e := Nat.lt_pow_succ_log_self (by decide) xN
  have hT_lt : T < 2 ^ (2 * a + b + c + 3) := by
    apply max_lt
    · have hn2 : n ^ 2 ≤ 2 ^ (2 * a) := by
        calc
          n ^ 2 ≤ (2 ^ a) ^ 2 := Nat.pow_le_pow_left (le_of_lt hn) 2
          _ = 2 ^ (2 * a) := by rw [← pow_mul, mul_comm]
      have h1 : 6 * n ^ 2 * M_B < 8 * 2 ^ (2 * a) * 2 ^ b := by
        calc
          6 * n ^ 2 * M_B ≤ 8 * 2 ^ (2 * a) * M_B :=
            Nat.mul_le_mul_right M_B (Nat.mul_le_mul (by decide) hn2)
          _ < 8 * 2 ^ (2 * a) * 2 ^ b := Nat.mul_lt_mul_of_pos_left hB (by positivity)
      have h2 : 8 * 2 ^ (2 * a) * 2 ^ b ≤ 2 ^ (2 * a + b + c + 3) := by
        have h8 : 8 * 2 ^ (2 * a) * 2 ^ b = 2 ^ (2 * a + b + 3) := by
          have : (8 : ℕ) = 2 ^ 3 := by decide
          rw [this, ← pow_add, ← pow_add]
          congr 1; ring
        rw [h8]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le h1 h2
    · have h1 : 2 * M_A < 2 ^ (c + 1) := by
        rw [pow_succ']
        exact Nat.mul_lt_mul_of_pos_left hA (by decide)
      have h2 : 2 ^ (c + 1) ≤ 2 ^ (2 * a + b + c + 3) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le h1 h2
  have hXCap_lt : XCap < 2 ^ (4 * a + 2 * b + 2 * c + e + 6) := by
    apply max_lt
    · exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
    · have hsq : T ^ 2 < (2 ^ (2 * a + b + c + 3)) ^ 2 := by
        have : T * T < 2 ^ (2 * a + b + c + 3) * 2 ^ (2 * a + b + c + 3) :=
          Nat.mul_lt_mul'' hT_lt hT_lt
        simpa [pow_two] using this
      have heq : (2 ^ (2 * a + b + c + 3)) ^ 2 = 2 ^ (4 * a + 2 * b + 2 * c + 6) := by
        rw [← pow_mul]
        congr 1; ring
      rw [heq] at hsq
      exact lt_of_lt_of_le hsq (Nat.pow_le_pow_right (by decide) (by omega))
  have hXCap2_le : XCap ^ 2 ≤ 2 ^ (8 * a + 4 * b + 4 * c + 2 * e + 12) := by
    calc
      XCap ^ 2 ≤ (2 ^ (4 * a + 2 * b + 2 * c + e + 6)) ^ 2 :=
        Nat.pow_le_pow_left (le_of_lt hXCap_lt) 2
      _ = 2 ^ (8 * a + 4 * b + 4 * c + 2 * e + 12) := by
        rw [← pow_mul]; congr 1; ring
  have hfac_lt : n * (M_A + n ^ 3 * M_B ^ 2 + 3 * M_B) < 2 ^ (4 * a + 2 * b + c + 3) := by
    set F : ℕ := 4 * a + 2 * b + c
    have ht1 : n * M_A < 2 ^ F := by
      have h1 : n * M_A < 2 ^ a * 2 ^ c := by
        calc
          n * M_A ≤ 2 ^ a * M_A := Nat.mul_le_mul_right M_A (le_of_lt hn)
          _ < 2 ^ a * 2 ^ c := Nat.mul_lt_mul_of_pos_left hA (Nat.two_pow_pos _)
      have h2 : 2 ^ a * 2 ^ c ≤ 2 ^ F := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le h1 h2
    have ht2 : n ^ 4 * M_B ^ 2 ≤ 2 ^ F := by
      have hn4 : n ^ 4 ≤ 2 ^ (4 * a) := by
        calc
          n ^ 4 ≤ (2 ^ a) ^ 4 := Nat.pow_le_pow_left (le_of_lt hn) 4
          _ = 2 ^ (4 * a) := by rw [← pow_mul, mul_comm]
      have hB2 : M_B ^ 2 ≤ 2 ^ (2 * b) := by
        calc
          M_B ^ 2 ≤ (2 ^ b) ^ 2 := Nat.pow_le_pow_left (le_of_lt hB) 2
          _ = 2 ^ (2 * b) := by rw [← pow_mul, mul_comm]
      calc
        n ^ 4 * M_B ^ 2 ≤ 2 ^ (4 * a) * 2 ^ (2 * b) := Nat.mul_le_mul hn4 hB2
        _ = 2 ^ (4 * a + 2 * b) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ F := Nat.pow_le_pow_right (by decide) (by omega)
    have ht3 : 3 * (n * M_B) < 4 * 2 ^ F := by
      have h1 : n * M_B < 2 ^ a * 2 ^ b := by
        calc
          n * M_B ≤ 2 ^ a * M_B := Nat.mul_le_mul_right M_B (le_of_lt hn)
          _ < 2 ^ a * 2 ^ b := Nat.mul_lt_mul_of_pos_left hB (Nat.two_pow_pos _)
      have h2 : 2 ^ a * 2 ^ b ≤ 2 ^ F := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : n * M_B < 2 ^ F := lt_of_lt_of_le h1 h2
      omega
    have hexp : n * (M_A + n ^ 3 * M_B ^ 2 + 3 * M_B) =
        n * M_A + n ^ 4 * M_B ^ 2 + 3 * (n * M_B) := by ring
    have h8 : 2 ^ (F + 3) = 8 * 2 ^ F := by rw [pow_add]; ring
    rw [hexp]
    omega
  have hprod_lt : n * (M_A + n ^ 3 * M_B ^ 2 + 3 * M_B) * XCap ^ 2 <
      2 ^ (12 * a + 6 * b + 5 * c + 2 * e + 15) := by
    have h1 : n * (M_A + n ^ 3 * M_B ^ 2 + 3 * M_B) * XCap ^ 2 <
        2 ^ (4 * a + 2 * b + c + 3) * 2 ^ (8 * a + 4 * b + 4 * c + 2 * e + 12) := by
      calc
        n * (M_A + n ^ 3 * M_B ^ 2 + 3 * M_B) * XCap ^ 2
            ≤ n * (M_A + n ^ 3 * M_B ^ 2 + 3 * M_B) * 2 ^ (8 * a + 4 * b + 4 * c + 2 * e + 12) :=
              Nat.mul_le_mul_left _ hXCap2_le
        _ < 2 ^ (4 * a + 2 * b + c + 3) * 2 ^ (8 * a + 4 * b + 4 * c + 2 * e + 12) :=
              Nat.mul_lt_mul_of_pos_right hfac_lt (Nat.two_pow_pos _)
    have h2 : 2 ^ (4 * a + 2 * b + c + 3) * 2 ^ (8 * a + 4 * b + 4 * c + 2 * e + 12) =
        2 ^ (12 * a + 6 * b + 5 * c + 2 * e + 15) := by
      rw [← pow_add]; congr 1; ring
    rwa [h2] at h1
  by_cases hz : n * (M_A + n ^ 3 * M_B ^ 2 + 3 * M_B) * XCap ^ 2 = 0
  · rw [bitLen, hz, Nat.log_zero_right]
    omega
  · have hlog : Nat.log 2 (n * (M_A + n ^ 3 * M_B ^ 2 + 3 * M_B) * XCap ^ 2) <
        12 * a + 6 * b + 5 * c + 2 * e + 15 :=
      Nat.log_lt_of_lt_pow hz hprod_lt
    unfold bitLen
    omega

/-! Section 5: Generic Straight-Line Matrix Machine Lemmas -/

private lemma writeReg_self {n : ℕ} (env : RegBank n) (d : ℕ) (v : MatZ n) :
    writeReg env d v d = v := by
  simp [writeReg]

private lemma writeReg_ne {n : ℕ} (env : RegBank n) {d r : ℕ} (h : r ≠ d) (v : MatZ n) :
    writeReg env d v r = env r := by
  simp [writeReg, h]

private lemma execProg_append {n : ℕ} (env : RegBank n) (p q : List MatInstr) :
    execProg env (p ++ q) = execProg (execProg env p) q := by
  induction p generalizing env with
  | nil => rfl
  | cons ins rest ih => exact ih (stepInstr env ins)

private lemma progMatMuls_append (p q : List MatInstr) :
    progMatMuls (p ++ q) = progMatMuls p + progMatMuls q := by
  induction p with
  | nil => simp [progMatMuls]
  | cons ins rest ih => simp [progMatMuls, ih, Nat.add_assoc]

private lemma progScalarOps_append (n : ℕ) (p q : List MatInstr) :
    progScalarOps n (p ++ q) = progScalarOps n p + progScalarOps n q := by
  induction p with
  | nil => simp [progScalarOps]
  | cons ins rest ih => simp [progScalarOps, ih, Nat.add_assoc]

private lemma traceBounded_append {n : ℕ} {cap : ℤ} {env : RegBank n} {p q : List MatInstr}
    (hp : TraceBounded cap env p) (hq : TraceBounded cap (execProg env p) q) :
    TraceBounded cap env (p ++ q) := by
  induction p generalizing env with
  | nil => exact hq
  | cons ins rest ih =>
    rcases hp with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, ih h3 hq⟩

private lemma traceBounded_mono {n : ℕ} {c₁ c₂ : ℤ} (hle : c₁ ≤ c₂)
    {env : RegBank n} {p : List MatInstr} (hp : TraceBounded c₁ env p) :
    TraceBounded c₂ env p := by
  induction p generalizing env with
  | nil => trivial
  | cons ins rest ih =>
    rcases hp with ⟨h1, h2, h3⟩
    exact ⟨h1.trans hle, fun i j => (h2 i j).trans hle, ih h3⟩

/-! Section 6: Dixon Linear Lifting, Cramer Equivalence, Entry Bounds, and `dixonProg` -/

private lemma dixonRem_succ {n : ℕ} (x : ℤ) (B B₀ A : MatZ n) (k : ℕ) :
    dixonRem x B B₀ A (k + 1) =
      (dixonRem x B B₀ A k - dixonDigit x B B₀ A k * B).map (fun z => z / x) := rfl

private lemma dixonPart_succ {n : ℕ} (x : ℤ) (B B₀ A : MatZ n) (k : ℕ) :
    dixonPartial x B B₀ A (k + 1) =
      dixonPartial x B B₀ A k + (x ^ k) • dixonDigit x B B₀ A k := rfl

private lemma dixon_step_exact {n : ℕ} {x : ℤ} {B B₀ : MatZ n}
    (hx : 3 ≤ x) (hinv : MatModEq x (B * B₀) 1) (R : MatZ n) :
    x • (R - (R * B₀).map (balMod x) * B).map (fun z => z / x) =
      R - (R * B₀).map (balMod x) * B := by
  have hinv' : MatModEq x (B₀ * B) 1 := matModEq_mul_one_comm (by omega) hinv
  have h1 : MatModEq x ((R * B₀).map (balMod x) * B) (R * B₀ * B) :=
    matModEq_mul_right B (matModEq_map_balMod x (R * B₀))
  have h2 : MatModEq x (R * B₀ * B) R := by
    rw [Matrix.mul_assoc]
    simpa [Matrix.mul_one] using matModEq_mul_left R hinv'
  have h3 : MatModEq x R ((R * B₀).map (balMod x) * B) :=
    matModEq_symm (matModEq_trans h1 h2)
  exact smul_map_ediv (fun i j => by simpa [Matrix.sub_apply] using h3 i j)

private lemma dixon_invariant {n : ℕ} {x : ℤ} {A B B₀ : MatZ n}
    (hx : 3 ≤ x) (hinv : MatModEq x (B * B₀) 1) :
    ∀ k : ℕ, (x ^ k) • dixonRem x B B₀ A k + dixonPartial x B B₀ A k * B = A
  | 0 => by simp [dixonRem, dixonPartial, dixonState]
  | k + 1 => by
    have ih := dixon_invariant (A := A) hx hinv k
    have hstep : x • dixonRem x B B₀ A (k + 1) =
        dixonRem x B B₀ A k - dixonDigit x B B₀ A k * B :=
      dixon_step_exact hx hinv (dixonRem x B B₀ A k)
    calc
      (x ^ (k + 1)) • dixonRem x B B₀ A (k + 1) + dixonPartial x B B₀ A (k + 1) * B
          = (x ^ k) • (x • dixonRem x B B₀ A (k + 1)) +
              (dixonPartial x B B₀ A k + (x ^ k) • dixonDigit x B B₀ A k) * B := by
              rw [pow_succ, smul_smul, dixonPart_succ]
      _ = (x ^ k) • (dixonRem x B B₀ A k - dixonDigit x B B₀ A k * B) +
            (dixonPartial x B B₀ A k * B + (x ^ k) • (dixonDigit x B B₀ A k * B)) := by
            rw [hstep, add_mul, smul_mul_assoc]
      _ = (x ^ k) • dixonRem x B B₀ A k + dixonPartial x B B₀ A k * B := by
            rw [smul_sub]
            abel
      _ = A := ih

private lemma dixon_zero_stable {n : ℕ} {x : ℤ} {A B B₀ : MatZ n}
    (hx : 3 ≤ x) {k : ℕ} (hk : dixonRem x B B₀ A k = 0) :
    ∀ m : ℕ, k ≤ m → dixonRem x B B₀ A m = 0 ∧ dixonDigit x B B₀ A m = 0 := by
  have hdigit_of_rem : ∀ m : ℕ, dixonRem x B B₀ A m = 0 → dixonDigit x B B₀ A m = 0 := by
    intro m hm
    unfold dixonDigit
    rw [hm, Matrix.zero_mul]
    ext i j
    simp only [Matrix.map_apply, Matrix.zero_apply]
    exact balMod_zero (by omega)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨hk, hdigit_of_rem k hk⟩
  | succ m _ ih =>
    have hrem : dixonRem x B B₀ A (m + 1) = 0 := by
      rw [dixonRem_succ, ih.1, ih.2, Matrix.zero_mul, sub_zero]
      ext i j
      simp
    exact ⟨hrem, hdigit_of_rem (m + 1) hrem⟩

private lemma overRat_eq_mul_inv_iff {n : ℕ} {A B Y : MatZ n}
    (hdet : B.det ≠ 0) :
    overRat Y = overRat A * (overRat B)⁻¹ ↔ Y * B = A := by
  have hdetQ : (overRat B).det ≠ 0 := by
    unfold overRat
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdet
  have hunit : IsUnit (overRat B).det := isUnit_iff_ne_zero.mpr hdetQ
  have hmul_inv : overRat B * (overRat B)⁻¹ = 1 := Matrix.mul_nonsing_inv (overRat B) hunit
  have hinv_mul : (overRat B)⁻¹ * overRat B = 1 := Matrix.nonsing_inv_mul (overRat B) hunit
  constructor
  · intro h
    have h1 : overRat (Y * B) = overRat A := by
      calc
        overRat (Y * B) = overRat Y * overRat B := map_mul (Int.castRingHom ℚ).mapMatrix Y B
        _ = (overRat A * (overRat B)⁻¹) * overRat B := by rw [h]
        _ = overRat A * ((overRat B)⁻¹ * overRat B) := Matrix.mul_assoc _ _ _
        _ = overRat A := by rw [hinv_mul, Matrix.mul_one]
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simpa [overRat, RingHom.mapMatrix_apply] using hij
  · intro h
    calc
      overRat Y = overRat Y * (overRat B * (overRat B)⁻¹) := by rw [hmul_inv, Matrix.mul_one]
      _ = (overRat Y * overRat B) * (overRat B)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = overRat (Y * B) * (overRat B)⁻¹ := by rw [← map_mul (Int.castRingHom ℚ).mapMatrix]
      _ = overRat A * (overRat B)⁻¹ := by rw [h]

private lemma cramer_equiv {n : ℕ} {A B : MatZ n} (hdet : B.det ≠ 0) :
    (∃ Y : MatZ n, Y * B = A) ↔ ∀ i j, B.det ∣ (A * B.adjugate) i j := by
  constructor
  · rintro ⟨Y, hYB⟩ i j
    have hmul : A * B.adjugate = B.det • Y := by
      calc
        A * B.adjugate = (Y * B) * B.adjugate := by rw [hYB]
        _ = Y * (B * B.adjugate) := Matrix.mul_assoc _ _ _
        _ = Y * (B.det • (1 : MatZ n)) := by rw [Matrix.mul_adjugate]
        _ = B.det • Y := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [hmul]
    exact ⟨Y i j, rfl⟩
  · intro hdvd
    refine ⟨(A * B.adjugate).map (fun z => z / B.det), ?_⟩
    have hsmul : B.det • (A * B.adjugate).map (fun z => z / B.det) = A * B.adjugate :=
      smul_map_ediv hdvd
    have hmul : B.det • ((A * B.adjugate).map (fun z => z / B.det) * B) = B.det • A := by
      calc
        B.det • ((A * B.adjugate).map (fun z => z / B.det) * B)
            = (B.det • (A * B.adjugate).map (fun z => z / B.det)) * B := (smul_mul_assoc _ _ _).symm
        _ = (A * B.adjugate) * B := by rw [hsmul]
        _ = A * (B.adjugate * B) := Matrix.mul_assoc _ _ _
        _ = A * (B.det • (1 : MatZ n)) := by rw [Matrix.adjugate_mul]
        _ = B.det • A := by rw [Matrix.mul_smul, Matrix.mul_one]
    ext i j
    have hij := congrFun (congrFun hmul i) j
    exact mul_left_cancel₀ hdet (by simpa [Matrix.smul_apply, smul_eq_mul] using hij)

private lemma dixonRem_mul_eq {n : ℕ} {x : ℤ} {B B₀ Y : MatZ n}
    (hx : 3 ≤ x) (hinv : MatModEq x (B * B₀) 1) :
    ∀ k : ℕ, dixonRem x B B₀ (Y * B) k = Y.map ((balQuot x)^[k]) * B
  | 0 => by
    simp [dixonRem, dixonState]
  | k + 1 => by
    have ih := dixonRem_mul_eq (Y := Y) hx hinv k
    set Y' : MatZ n := Y.map ((balQuot x)^[k])
    have hC : dixonDigit x B B₀ (Y * B) k = Y'.map (balMod x) := by
      unfold dixonDigit
      rw [ih, Matrix.mul_assoc]
      have hmod : MatModEq x (Y' * (B * B₀)) Y' := by
        simpa [Matrix.mul_one] using matModEq_mul_left Y' hinv
      exact map_balMod_eq_of_matModEq hmod
    have hsub : Y' - Y'.map (balMod x) = x • Y'.map (balQuot x) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      have h := balMod_add_mul_balQuot (x := x) (a := Y' i j)
      linarith
    have hrem : dixonRem x B B₀ (Y * B) (k + 1) = Y'.map (balQuot x) * B := by
      rw [dixonRem_succ, ih, hC, ← sub_mul, hsub, smul_mul_assoc]
      exact map_ediv_smul (by omega) (Y'.map (balQuot x) * B)
    rw [hrem]
    congr 1
    ext i j
    simp only [Y', Matrix.map_apply, Function.iterate_succ_apply']

private lemma card_perm_eval_eq {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j)).card = Nat.factorial (n - 1) := by
  let S : Fin n → Finset (Equiv.Perm (Fin n)) :=
    fun r => Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = r)
  have hsame : ∀ r : Fin n, (S r).card = (S j).card := by
    intro r
    refine Finset.card_bij (fun σ _ => Equiv.swap r j * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [Equiv.Perm.mul_apply, hσ]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      refine ⟨Equiv.swap r j * τ, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp [Equiv.Perm.mul_apply, hτ]
      · simp [← mul_assoc]
  have hsum : ∑ r : Fin n, (S r).card = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp [S]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  have h1 : n * (S j).card = Nat.factorial n := by
    calc
      n * (S j).card = ∑ _r : Fin n, (S j).card := by simp
      _ = ∑ r : Fin n, (S r).card := Finset.sum_congr rfl (fun r _ => (hsame r).symm)
      _ = Fintype.card (Equiv.Perm (Fin n)) := by rw [hsum]; rfl
      _ = Nat.factorial n := by rw [Fintype.card_perm, Fintype.card_fin]
  have h2 : n * Nat.factorial (n - 1) = Nat.factorial n := Nat.mul_factorial_pred (by omega)
  exact Nat.eq_of_mul_eq_mul_left (by omega) (h1.trans h2.symm)

private lemma abs_adjugate_le {n M_B : ℕ} (hn : 1 ≤ n) {B : MatZ n}
    (hB : MatBound M_B B) (i j : Fin n) :
    |B.adjugate i j| ≤ ((Nat.factorial (n - 1) : ℕ) : ℤ) * (M_B : ℤ) ^ (n - 1) := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  set M : MatZ n := B.updateRow j (Pi.single i 1)
  set S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j)
  have hsum_eq :
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k =
      ∑ σ ∈ S, Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro σ _ hnot
    have hne : σ i ≠ j := by simpa [S] using hnot
    have hprod0 : ∏ k : Fin n, M (σ k) k = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm j)) ?_
      have hne' : σ.symm j ≠ i := by
        intro heq
        apply hne
        rw [← heq, Equiv.apply_symm_apply]
      rw [Equiv.apply_symm_apply]
      simp [M, Matrix.updateRow_self, Pi.single_eq_of_ne hne']
    rw [hprod0, smul_zero]
  rw [hsum_eq]
  have hterm : ∀ σ ∈ S,
      |Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k| ≤ (M_B : ℤ) ^ (n - 1) := by
    intro σ hσ
    have hσi : σ i = j := by simpa [S] using hσ
    have habs_sign : |Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k| = |∏ k : Fin n, M (σ k) k| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
        simp [Units.smul_def, h1]
    rw [habs_sign, Finset.abs_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => |M (σ k) k|) (Finset.mem_univ i)]
    have hMi : |M (σ i) i| = 1 := by
      simp [M, hσi, Matrix.updateRow_self]
    rw [hMi, one_mul]
    have hprod_le : ∏ k ∈ Finset.univ.erase i, |M (σ k) k| ≤
        ∏ _k ∈ Finset.univ.erase i, (M_B : ℤ) := by
      refine Finset.prod_le_prod (fun k _ => abs_nonneg _) ?_
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hσk : σ k ≠ j := by
        intro heq
        exact hki (σ.injective (heq.trans hσi.symm))
      have hMk : M (σ k) k = B (σ k) k := by
        simp [M, Matrix.updateRow_ne hσk]
      rw [hMk]
      exact hB (σ k) k
    have hcard : (Finset.univ.erase i).card = n - 1 := by
      simp
    simpa [Finset.prod_const, hcard] using hprod_le
  calc
    |∑ σ ∈ S, Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k|
        ≤ ∑ σ ∈ S, |Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ ∈ S, (M_B : ℤ) ^ (n - 1) := Finset.sum_le_sum hterm
    _ = (S.card : ℤ) * (M_B : ℤ) ^ (n - 1) := by simp
    _ = ((Nat.factorial (n - 1) : ℕ) : ℤ) * (M_B : ℤ) ^ (n - 1) := by
        rw [card_perm_eval_eq hn i j]

private lemma abs_sol_le {n M_A M_B : ℕ} (hn : 1 ≤ n) {A B Y : MatZ n}
    (hdet : B.det ≠ 0) (hYB : Y * B = A)
    (hA : MatBound M_A A) (hB : MatBound M_B B) (i j : Fin n) :
    |Y i j| ≤ ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) := by
  have hmul : B.det • Y = A * B.adjugate := by
    calc
      B.det • Y = Y * (B.det • (1 : MatZ n)) := by
        rw [Matrix.mul_smul, Matrix.mul_one]
      _ = Y * (B * B.adjugate) := by rw [Matrix.mul_adjugate]
      _ = (Y * B) * B.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = A * B.adjugate := by rw [hYB]
  have hdet_pos : 1 ≤ |B.det| := by
    have : 0 < |B.det| := abs_pos.mpr hdet
    omega
  have h1 : |Y i j| ≤ |(A * B.adjugate) i j| := by
    have heq : B.det * Y i j = (A * B.adjugate) i j := by
      simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hmul i) j
    rw [← heq, abs_mul]
    nlinarith [abs_nonneg (Y i j)]
  have h2 : |(A * B.adjugate) i j| ≤
      ∑ _k : Fin n, (M_A : ℤ) * (((Nat.factorial (n - 1) : ℕ) : ℤ) * (M_B : ℤ) ^ (n - 1)) := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hA i k) (abs_adjugate_le hn hB k j) (abs_nonneg _) (Nat.cast_nonneg M_A)
  have h3 : ∑ _k : Fin n, (M_A : ℤ) * (((Nat.factorial (n - 1) : ℕ) : ℤ) * (M_B : ℤ) ^ (n - 1)) =
      ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  exact h1.trans (h2.trans_eq h3)

private lemma nat_lt_pow_of_ge_three {x : ℤ} (hx : 3 ≤ x) : ∀ k : ℕ, (k : ℤ) < x ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := nat_lt_pow_of_ge_three hx k
    have hx_pow_pos : (1 : ℤ) ≤ x ^ k := one_le_pow₀ (by omega)
    rw [pow_succ']
    push_cast
    nlinarith

private lemma dixonRem_abs_le {n M_A M_B : ℕ} {x : ℤ} {A B B₀ : MatZ n}
    (hx : 3 ≤ x) (hinv : MatModEq x (B * B₀) 1)
    (hA : MatBound M_A A) (hB : MatBound M_B B) :
    ∀ k : ℕ, ∀ i j : Fin n,
      |dixonRem x B B₀ A k i j| ≤ max (M_A : ℤ) ((n : ℤ) * (M_B : ℤ))
  | 0, i, j => by
    simp only [dixonRem, dixonState]
    exact (hA i j).trans (le_max_left _ _)
  | k + 1, i, j => by
    have ih := dixonRem_abs_le hx hinv hA hB k
    set M : ℤ := max (M_A : ℤ) ((n : ℤ) * (M_B : ℤ))
    have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg M_A) (le_max_left _ _)
    have hMnB : (n : ℤ) * (M_B : ℤ) ≤ M := le_max_right _ _
    have hstep : x • dixonRem x B B₀ A (k + 1) =
        dixonRem x B B₀ A k - dixonDigit x B B₀ A k * B :=
      dixon_step_exact hx hinv (dixonRem x B B₀ A k)
    have hstep_ij : x * dixonRem x B B₀ A (k + 1) i j =
        dixonRem x B B₀ A k i j - (dixonDigit x B B₀ A k * B) i j := by
      simpa [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using congrFun (congrFun hstep i) j
    have hCB : 2 * |(dixonDigit x B B₀ A k * B) i j| ≤ (n : ℤ) * x * (M_B : ℤ) :=
      matMul_two_abs_le_left (by omega)
        (fun a b => by simpa [dixonDigit, Matrix.map_apply] using two_mul_balMod_abs_le hx)
        hB i j
    have h2x : 2 * x * |dixonRem x B B₀ A (k + 1) i j| ≤ 2 * x * M := by
      have habs_eq : x * |dixonRem x B B₀ A (k + 1) i j| =
          |dixonRem x B B₀ A k i j - (dixonDigit x B B₀ A k * B) i j| := by
        rw [← hstep_ij, abs_mul, abs_of_pos (by omega : 0 < x)]
      have htri : |dixonRem x B B₀ A k i j - (dixonDigit x B B₀ A k * B) i j| ≤
          |dixonRem x B B₀ A k i j| + |(dixonDigit x B B₀ A k * B) i j| := abs_sub _ _
      have hR := ih i j
      nlinarith
    nlinarith

private lemma dixonProg_exec {n : ℕ} (x : ℤ) (A B B₀ : MatZ n) :
    ∀ k : ℕ,
      let env := execProg (initRegs A B B₀) (dixonProg x k)
      env 0 = A ∧ env 1 = B ∧ env 2 = B₀.map (fun z => z % x) ∧ env 3 = 1 ∧
      env 4 = dixonRem x B B₀ A k
  | 0 => by
    simp [dixonProg, execProg, stepInstr, writeReg, initRegs, dixonRem, dixonState]
  | k + 1 => by
    have ⟨h0, h1, h2, h3, h4⟩ := dixonProg_exec x A B B₀ k
    have hC : (dixonRem x B B₀ A k * B₀.map (fun z => z % x)).map (balMod x) =
        dixonDigit x B B₀ A k :=
      map_balMod_eq_of_matModEq (matModEq_mul_left _ (matModEq_map_emod x B₀))
    simp [dixonProg, execProg_append, dixonStepProg, execProg, stepInstr, writeReg, dixonRem_succ,
      h0, h1, h2, h3, h4, hC]

private lemma dixonProg_matMuls (x : ℤ) : ∀ k : ℕ, progMatMuls (dixonProg x k) = 2 * k
  | 0 => by simp [dixonProg, progMatMuls, instrMatMuls]
  | k + 1 => by
    rw [dixonProg, progMatMuls_append, dixonProg_matMuls x k]
    simp [dixonStepProg, progMatMuls, instrMatMuls]
    omega

private lemma dixonProg_scalarOps (n : ℕ) (x : ℤ) :
    ∀ k : ℕ, progScalarOps n (dixonProg x k) = k * (4 * n ^ 3 + 5 * n ^ 2) + n ^ 2
  | 0 => by simp [dixonProg, progScalarOps, instrScalarOps]
  | k + 1 => by
    rw [dixonProg, progScalarOps_append, dixonProg_scalarOps n x k]
    simp only [dixonStepProg, progScalarOps, instrScalarOps]
    ring

private lemma dixonProg_traceBounded {n M_A M_B : ℕ} {x : ℤ} {A B B₀ : MatZ n}
    (hn : 1 ≤ n) (hx : 3 ≤ x) (hinv : MatModEq x (B * B₀) 1)
    (hA : MatBound M_A A) (hB : MatBound M_B B) :
    ∀ k : ℕ, TraceBounded (((n * (M_A + n * M_B) + 1) * x.toNat : ℕ) : ℤ)
      (initRegs A B B₀) (dixonProg x k) := by
  set cap : ℤ := (((n * (M_A + n * M_B) + 1) * x.toNat : ℕ) : ℤ)
  have hx_cast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
  have hcap_eq : cap = (n : ℤ) * (M_A : ℤ) * x + (n : ℤ) ^ 2 * (M_B : ℤ) * x + x := by
    simp only [cap]; push_cast; rw [hx_cast]; ring
  have hnZ : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hMAZ : (0 : ℤ) ≤ (M_A : ℤ) := Nat.cast_nonneg M_A
  have hMBZ : (0 : ℤ) ≤ (M_B : ℤ) := Nat.cast_nonneg M_B
  have hnnA : (0 : ℤ) ≤ (n : ℤ) * (M_A : ℤ) * x := by positivity
  have hnnB : (0 : ℤ) ≤ (n : ℤ) ^ 2 * (M_B : ℤ) * x := by positivity
  have hx_le : x ≤ cap := by linarith
  have h0_le : (0 : ℤ) ≤ cap := by linarith
  have hMA_le : (M_A : ℤ) ≤ cap := by
    have h1 : (1 : ℤ) ≤ (n : ℤ) * x := by nlinarith only [hnZ, hx]
    have h2 : (M_A : ℤ) ≤ (M_A : ℤ) * ((n : ℤ) * x) := by nlinarith only [h1, hMAZ]
    linarith only [hcap_eq, h2, hnnB, hx]
  have hB0_bd : ∀ i j, |(B₀.map (fun z => z % x)) i j| ≤ x := fun i j => by
    simp only [Matrix.map_apply]
    have h1 := Int.emod_nonneg (B₀ i j) (by omega : x ≠ 0)
    have h2 := Int.emod_lt_of_pos (B₀ i j) (by omega : 0 < x)
    rw [abs_of_nonneg h1]; omega
  intro k
  induction k with
  | zero =>
    simp only [dixonProg, TraceBounded, stepInstr, instrParamAbs, instrDst, writeReg, initRegs]
    simp only [show (0 : ℕ) ≠ 2 by decide, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · rw [abs_of_pos (by omega : 0 < x)]; exact hx_le
    · intro i j
      exact (hB0_bd i j).trans hx_le
    · exact h0_le
    · intro i j
      exact (hA i j).trans hMA_le
  | succ k ih =>
    rw [dixonProg]
    refine traceBounded_append ih ?_
    have ⟨h0, h1, h2, h3, h4⟩ := dixonProg_exec x A B B₀ k
    set env := execProg (initRegs A B B₀) (dixonProg x k)
    have hR_le : ∀ i j, |dixonRem x B B₀ A k i j| ≤ (M_A : ℤ) + (n : ℤ) * (M_B : ℤ) := fun i j => by
      have h := dixonRem_abs_le hx hinv hA hB k i j
      have : max (M_A : ℤ) ((n : ℤ) * (M_B : ℤ)) ≤ (M_A : ℤ) + (n : ℤ) * (M_B : ℤ) :=
        max_le (by linarith [show (0 : ℤ) ≤ (n : ℤ) * (M_B : ℤ) by positivity]) (by linarith)
      exact h.trans this
    have hR'_le : ∀ i j, |dixonRem x B B₀ A (k + 1) i j| ≤ cap := fun i j => by
      have h := dixonRem_abs_le hx hinv hA hB (k + 1) i j
      have hMB_le : (n : ℤ) * (M_B : ℤ) ≤ (n : ℤ) ^ 2 * (M_B : ℤ) * x := by
        have h1 : (1 : ℤ) ≤ (n : ℤ) * x := by nlinarith only [hnZ, hx]
        have hnn : (0 : ℤ) ≤ (n : ℤ) * (M_B : ℤ) := by positivity
        have h2 : (n : ℤ) * (M_B : ℤ) ≤ ((n : ℤ) * (M_B : ℤ)) * ((n : ℤ) * x) := by
          nlinarith only [h1, hnn]
        linarith only [h2]
      have : max (M_A : ℤ) ((n : ℤ) * (M_B : ℤ)) ≤ cap := max_le hMA_le (by linarith)
      exact h.trans this
    have hC_eq : (dixonRem x B B₀ A k * B₀.map (fun z => z % x)).map (balMod x) =
        dixonDigit x B B₀ A k :=
      map_balMod_eq_of_matModEq (matModEq_mul_left _ (matModEq_map_emod x B₀))
    simp only [dixonStepProg, TraceBounded, stepInstr, instrParamAbs, instrDst, writeReg]
    simp only [show (4 : ℕ) ≠ 5 by decide, show (2 : ℕ) ≠ 5 by decide, show (1 : ℕ) ≠ 5 by decide,
      show (5 : ℕ) ≠ 6 by decide, show (4 : ℕ) ≠ 6 by decide, ↓reduceIte, h1, h2, h4, hC_eq]
    refine ⟨h0_le, ?_, ?_, ?_, h0_le, ?_, h0_le, ?_, ?_, ?_, trivial⟩
    · intro i j
      have hm := matMul_abs_le (by positivity) hR_le hB0_bd i j
      linarith
    · rw [abs_of_pos (by omega : 0 < x)]; exact hx_le
    · intro i j
      have hd : |dixonDigit x B B₀ A k i j| ≤ x / 2 := by
        simpa [dixonDigit, Matrix.map_apply] using balMod_abs_le hx
      have hhalf : x / 2 ≤ x := by omega
      linarith only [hd, hhalf, hx_le]
    · intro i j
      have h2 := matMul_two_abs_le_left (P := dixonDigit x B B₀ A k) (M_P := x) (by omega)
        (fun a b => by simpa [dixonDigit, Matrix.map_apply] using two_mul_balMod_abs_le hx) hB i j
      have hn1 : (n : ℤ) * (M_B : ℤ) * x ≤ (n : ℤ) ^ 2 * (M_B : ℤ) * x := by
        have hn2 : (n : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith only [hnZ]
        have hmbx : (0 : ℤ) ≤ (M_B : ℤ) * x := by positivity
        have := mul_le_mul_of_nonneg_right hn2 hmbx
        linarith only [this]
      have hnn := abs_nonneg ((dixonDigit x B B₀ A k * B) i j)
      linarith only [h2, hn1, hnn, hcap_eq, hnnA, hx]
    · intro i j
      have htri : |(dixonRem x B B₀ A k - dixonDigit x B B₀ A k * B) i j| ≤
          |dixonRem x B B₀ A k i j| + |(dixonDigit x B B₀ A k * B) i j| := by
        simpa [Matrix.sub_apply] using abs_sub (dixonRem x B B₀ A k i j) ((dixonDigit x B B₀ A k * B) i j)
      have hRij := hR_le i j
      have h2 := matMul_two_abs_le_left (P := dixonDigit x B B₀ A k) (M_P := x) (by omega)
        (fun a b => by simpa [dixonDigit, Matrix.map_apply] using two_mul_balMod_abs_le hx) hB i j
      have hMA2 : (M_A : ℤ) ≤ (n : ℤ) * (M_A : ℤ) * x := by
        have h1nx : (1 : ℤ) ≤ (n : ℤ) * x := by nlinarith only [hnZ, hx]
        have := mul_le_mul_of_nonneg_left h1nx hMAZ
        linarith only [this]
      have hMB2 : (2 + x) * ((n : ℤ) * (M_B : ℤ)) ≤ 2 * (n : ℤ) ^ 2 * (M_B : ℤ) * x := by
        have h2x : 2 + x ≤ 2 * x := by omega
        have hn2 : (n : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith only [hnZ]
        have hnn : (0 : ℤ) ≤ (n : ℤ) * (M_B : ℤ) := by positivity
        have hstep1 : (2 + x) * ((n : ℤ) * (M_B : ℤ)) ≤ (2 * x) * ((n : ℤ) * (M_B : ℤ)) :=
          mul_le_mul_of_nonneg_right h2x hnn
        have hstep2 : (2 * x) * ((n : ℤ) * (M_B : ℤ)) ≤ (2 * x) * ((n : ℤ) ^ 2 * (M_B : ℤ)) := by
          have : (n : ℤ) * (M_B : ℤ) ≤ (n : ℤ) ^ 2 * (M_B : ℤ) :=
            mul_le_mul_of_nonneg_right hn2 hMBZ
          exact mul_le_mul_of_nonneg_left this (by omega)
        linarith only [hstep1, hstep2]
      linarith only [htri, hRij, h2, hMA2, hMB2, hcap_eq, hx]
    · rw [abs_of_pos (by omega : 0 < x)]; exact hx_le
    · intro i j
      exact hR'_le i j

/-! Section 7: Quadratic Hensel-Newton Lifting, `henselProg`, and `quadCertProg` -/

private lemma henselInv_spec {n : ℕ} {x : ℤ} {B B₀ : MatZ n}
    (hinv : MatModEq x (B * B₀) 1) :
    ∀ d : ℕ, MatModEq (x ^ (2 ^ d)) (B * henselInv B x B₀ d) 1
  | 0 => by
    simp only [pow_zero, pow_one, henselInv]
    exact matModEq_trans (matModEq_mul_left B (matModEq_map_emod x B₀)) hinv
  | d + 1 => by
    have ih := henselInv_spec hinv d
    set m : ℤ := x ^ (2 ^ d)
    set Bd : MatZ n := henselInv B x B₀ d
    set Bd' : MatZ n := (2 : ℤ) • Bd - Bd * B * Bd
    have hm2 : x ^ (2 ^ (d + 1)) = m * m := pow_two_pow_succ x d
    have hstep_mod : MatModEq (x ^ (2 ^ (d + 1))) (henselInv B x B₀ (d + 1)) Bd' := by
      simpa [henselInv, Bd, Bd'] using matModEq_map_emod (x ^ (2 ^ (d + 1))) Bd'
    refine matModEq_trans (matModEq_mul_left B hstep_mod) ?_
    rw [hm2]
    set E : MatZ n := 1 - B * Bd
    have hE : ∀ i j, m ∣ E i j := fun i j => by
      have h := matModEq_symm ih i j
      simpa [E, Matrix.sub_apply] using h
    have hEE : E * E = 1 - B * Bd' := by
      simp only [E, Bd', Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.mul_assoc]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    intro i j
    have hdvd : m * m ∣ (E * E) i j := by
      rw [Matrix.mul_apply]
      exact Finset.dvd_sum fun k _ => mul_dvd_mul (hE i k) (hE k j)
    have hsub : (B * Bd') i j - (1 : MatZ n) i j = -((E * E) i j) := by
      rw [hEE]; simp
    rw [hsub]
    exact dvd_neg.mpr hdvd

private lemma henselInv_abs_le {n : ℕ} {x : ℤ} (hx : 1 ≤ x) (B B₀ : MatZ n) :
    ∀ (d : ℕ) (i j : Fin n), |henselInv B x B₀ d i j| ≤ x ^ (2 ^ d)
  | 0, i, j => by
    simp only [henselInv, pow_zero, pow_one, Matrix.map_apply]
    have h1 := Int.emod_nonneg (B₀ i j) (by omega : x ≠ 0)
    have h2 := Int.emod_lt_of_pos (B₀ i j) (by omega : 0 < x)
    rw [abs_of_nonneg h1]; omega
  | d + 1, i, j => by
    simp only [henselInv, Matrix.map_apply]
    have hm_pos : 0 < x ^ (2 ^ (d + 1)) := pow_pos (by omega) _
    set v : ℤ := ((2 : ℤ) • henselInv B x B₀ d - henselInv B x B₀ d * B * henselInv B x B₀ d) i j
    have h1 := Int.emod_nonneg v (ne_of_gt hm_pos)
    have h2 := Int.emod_lt_of_pos v hm_pos
    change |v % x ^ (2 ^ (d + 1))| ≤ x ^ (2 ^ (d + 1))
    rw [abs_of_nonneg h1]; omega

private lemma henselProg_exec {n : ℕ} (x : ℤ) (A B B₀ : MatZ n) :
    ∀ d : ℕ,
      let env := execProg (initRegs A B B₀) (henselProg x d)
      env 0 = A ∧ env 1 = B ∧ env 2 = henselInv B x B₀ d ∧ env 3 = 1
  | 0 => by
    simp [henselProg, execProg, stepInstr, writeReg, initRegs, henselInv]
  | d + 1 => by
    have ⟨h0, h1, h2, h3⟩ := henselProg_exec x A B B₀ d
    simp [henselProg, execProg_append, henselStepProg, execProg, stepInstr, writeReg, henselInv,
      h0, h1, h2, h3]

private lemma henselProg_matMuls (x : ℤ) : ∀ d : ℕ, progMatMuls (henselProg x d) = 2 * d
  | 0 => by simp [henselProg, progMatMuls, instrMatMuls]
  | d + 1 => by
    rw [henselProg, progMatMuls_append, henselProg_matMuls x d]
    simp [henselStepProg, progMatMuls, instrMatMuls]
    omega

private lemma henselProg_scalarOps (n : ℕ) (x : ℤ) :
    ∀ d : ℕ, progScalarOps n (henselProg x d) = d * (4 * n ^ 3 + 3 * n ^ 2) + n ^ 2
  | 0 => by simp [henselProg, progScalarOps, instrScalarOps]
  | d + 1 => by
    rw [henselProg, progScalarOps_append, henselProg_scalarOps n x d]
    simp only [henselStepProg, progScalarOps, instrScalarOps]
    ring

private lemma henselProg_traceBounded {n M_B : ℕ} {x : ℤ} {A B B₀ : MatZ n}
    (hn : 1 ≤ n) (hMB : 1 ≤ M_B) (hx : 3 ≤ x) (hB : MatBound M_B B)
    (r : ℕ) {cap : ℤ} (hcap : 2 * x ^ (2 ^ r) + (n : ℤ) ^ 2 * (M_B : ℤ) * (x ^ (2 ^ r)) ^ 2 ≤ cap) :
    ∀ d : ℕ, d ≤ r → TraceBounded cap (initRegs A B B₀) (henselProg x d) := by
  set X : ℤ := x ^ (2 ^ r)
  have hX_ge : x ≤ X := by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    simpa only [pow_one] using pow_le_pow_right₀ (a := x) (by omega) h1
  have hX_pos : 3 ≤ X := le_trans hx hX_ge
  have hnZ : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hMBZ : (1 : ℤ) ≤ (M_B : ℤ) := by exact_mod_cast hMB
  have hnn : (0 : ℤ) ≤ (n : ℤ) ^ 2 * (M_B : ℤ) * X ^ 2 := by positivity
  have hX_le : X ≤ cap := by linarith
  have h2_le : (2 : ℤ) ≤ cap := by linarith
  have h0_le : (0 : ℤ) ≤ cap := by linarith
  intro d
  induction d with
  | zero =>
    intro _
    simp only [henselProg, TraceBounded, stepInstr, instrParamAbs, instrDst, writeReg, initRegs]
    refine ⟨?_, ?_, trivial⟩
    · rw [abs_of_pos (by omega : 0 < x)]; exact hX_ge.trans hX_le
    · intro i j
      have h1 := henselInv_abs_le (x := x) (by omega) B B₀ 0 i j
      simp only [henselInv, pow_zero, pow_one] at h1
      exact h1.trans (hX_ge.trans hX_le)
  | succ d ih =>
    intro hdr
    rw [henselProg]
    refine traceBounded_append (ih (by omega)) ?_
    have ⟨_, h1, h2, _⟩ := henselProg_exec x A B B₀ d
    set Bd := henselInv B x B₀ d
    set m' := x ^ (2 ^ (d + 1))
    have hpow_le : ∀ k : ℕ, k ≤ r → x ^ (2 ^ k) ≤ X := fun k hk =>
      pow_le_pow_right₀ (by omega) (Nat.pow_le_pow_right (by decide) hk)
    have hm'_le : m' ≤ X := hpow_le (d + 1) hdr
    have hm'_pos : 0 < m' := pow_pos (by omega) _
    have hBd_le : ∀ i j, |Bd i j| ≤ X := fun i j =>
      (henselInv_abs_le (x := x) (by omega) B B₀ d i j).trans (hpow_le d (by omega))
    have hBdB : ∀ i j, |(Bd * B) i j| ≤ (n : ℤ) * X * (M_B : ℤ) := fun i j =>
      matMul_abs_le (by omega) hBd_le hB i j
    have hBdBBd : ∀ i j, |(Bd * B * Bd) i j| ≤ (n : ℤ) ^ 2 * (M_B : ℤ) * X ^ 2 := fun i j => by
      have hm := matMul_abs_le (by positivity) hBdB hBd_le i j
      linarith
    simp only [henselStepProg, TraceBounded, stepInstr, instrParamAbs, instrDst, writeReg]
    simp only [show (2 : ℕ) ≠ 5 by decide, show (5 : ℕ) ≠ 6 by decide, ↓reduceIte, h1, h2]
    refine ⟨h0_le, ?_, h0_le, ?_, ?_, ?_, h0_le, ?_, ?_, ?_, trivial⟩
    · intro i j
      have h := hBdB i j
      have hle : (n : ℤ) * X * (M_B : ℤ) ≤ (n : ℤ) ^ 2 * (M_B : ℤ) * X ^ 2 := by
        have hnx : (1 : ℤ) ≤ (n : ℤ) * X := by nlinarith only [hnZ, hX_pos]
        have h1 : (n : ℤ) * X ≤ (n : ℤ) ^ 2 * X ^ 2 := by nlinarith only [hnx]
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℤ) ≤ (M_B : ℤ))
        linarith
      linarith
    · intro i j
      exact (hBdBBd i j).trans (by linarith)
    · simpa using h2_le
    · intro i j
      have h := hBd_le i j
      simp only [Matrix.smul_apply, smul_eq_mul, abs_mul]
      have : |(2 : ℤ)| = 2 := by decide
      rw [this]; linarith
    · intro i j
      change |((2 : ℤ) • Bd) i j - (Bd * B * Bd) i j| ≤ cap
      have htri : |((2 : ℤ) • Bd) i j - (Bd * B * Bd) i j| ≤
          |((2 : ℤ) • Bd) i j| + |(Bd * B * Bd) i j| := abs_sub _ _
      have h2Bd : |((2 : ℤ) • Bd) i j| ≤ 2 * X := by
        simp only [Matrix.smul_apply, smul_eq_mul, abs_mul]
        have : |(2 : ℤ)| = 2 := by decide
        rw [this]; linarith [hBd_le i j]
      have h3 := hBdBBd i j
      linarith
    · rw [abs_of_pos hm'_pos]; exact hm'_le.trans hX_le
    · intro i j
      have h := henselInv_abs_le (x := x) (by omega) B B₀ (d + 1) i j
      exact h.trans (hm'_le.trans hX_le)

private lemma quadCertProg_exec {n : ℕ} (x : ℤ) (A B B₀ : MatZ n) (d : ℕ) :
    runProg A B B₀ (quadCertProg x d) = quadCert x B B₀ A d * B - A := by
  unfold runProg quadCertProg quadCert
  rw [execProg_append]
  have ⟨h0, h1, h2, _⟩ := henselProg_exec x A B B₀ d
  simp only [execProg, stepInstr, writeReg]
  simp only [show (0 : ℕ) ≠ 5 by decide, show (1 : ℕ) ≠ 5 by decide,
    show (0 : ℕ) ≠ 6 by decide, ↓reduceIte, h0, h1, h2]

private lemma quadCertProg_matMuls (x : ℤ) (d : ℕ) :
    progMatMuls (quadCertProg x d) = 2 * d + 2 := by
  rw [quadCertProg, progMatMuls_append, henselProg_matMuls]
  simp [progMatMuls, instrMatMuls]

private lemma quadCertProg_scalarOps (n : ℕ) (x : ℤ) (d : ℕ) :
    progScalarOps n (quadCertProg x d) = d * (4 * n ^ 3 + 3 * n ^ 2) + 4 * n ^ 3 + 5 * n ^ 2 := by
  rw [quadCertProg, progScalarOps_append, henselProg_scalarOps]
  simp only [progScalarOps, instrScalarOps]
  ring

/-! Section 8: Generalized Double-plus-One Lifting, `dpoProg`, and `dpoBootProg` -/

private lemma two_pow_succ_sub_one (i : ℕ) : 2 ^ (i + 1) - 1 = 2 * (2 ^ i - 1) + 1 := by
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  rw [pow_succ]
  omega

private lemma dpo_invariant {n : ℕ} {x : ℤ} {A B B₀ : MatZ n}
    (hx : 3 ≤ x) (hinv : MatModEq x (B * B₀) 1) :
    ∀ i : ℕ,
      dpoGhostU x B B₀ i * B + (x ^ (2 ^ i - 1)) • dpoRemB x B B₀ i = 1 ∧
      dpoGhostW x B B₀ A i * B + (x ^ (2 ^ i - 1)) • dpoRemA x B B₀ A i = A
  | 0 => by
    simp [dpoGhostU, dpoGhostW, dpoRemB, dpoRemA]
  | i + 1 => by
    have ⟨ihU, ihW⟩ := dpo_invariant (A := A) hx hinv i
    set R := dpoRemB x B B₀ i
    set S := dpoRemA x B B₀ A i
    set U := dpoGhostU x B B₀ i
    set W := dpoGhostW x B B₀ A i
    set D := ((R * R) * B₀).map (balMod x)
    set E := ((S * R) * B₀).map (balMod x)
    set e := 2 ^ i - 1
    have he_succ : 2 ^ (i + 1) - 1 = 2 * e + 1 := two_pow_succ_sub_one i
    have hR_step : x • dpoRemB x B B₀ (i + 1) = R * R - D * B :=
      dixon_step_exact hx hinv (R * R)
    have hS_step : x • dpoRemA x B B₀ A (i + 1) = S * R - E * B :=
      dixon_step_exact hx hinv (S * R)
    have hUB : U * B = 1 - (x ^ e) • R := eq_sub_of_add_eq ihU
    have hWB : W * B = A - (x ^ e) • S := eq_sub_of_add_eq ihW
    have hpow2 : x ^ e * x ^ e = x ^ (2 * e) := by rw [← pow_add, two_mul]
    constructor
    · rw [he_succ]
      change (((1 : MatZ n) + (x ^ e) • R) * U + (x ^ (2 * e)) • D) * B +
          (x ^ (2 * e + 1)) • dpoRemB x B B₀ (i + 1) = 1
      calc
        (((1 : MatZ n) + (x ^ e) • R) * U + (x ^ (2 * e)) • D) * B +
            (x ^ (2 * e + 1)) • dpoRemB x B B₀ (i + 1)
            = ((1 : MatZ n) + (x ^ e) • R) * (U * B) +
              (x ^ (2 * e)) • (D * B) + (x ^ (2 * e)) • (x • dpoRemB x B B₀ (i + 1)) := by
              rw [add_mul, Matrix.mul_assoc, smul_mul_assoc, pow_succ, smul_smul]
        _ = ((1 : MatZ n) + (x ^ e) • R) * ((1 : MatZ n) - (x ^ e) • R) +
              (x ^ (2 * e)) • (D * B + (R * R - D * B)) := by
              rw [hUB, hR_step, add_assoc, ← smul_add]
        _ = ((1 : MatZ n) - (x ^ (2 * e)) • (R * R)) +
              (x ^ (2 * e)) • (R * R) := by
              have hdiff : ((1 : MatZ n) + (x ^ e) • R) *
                  ((1 : MatZ n) - (x ^ e) • R) = 1 - (x ^ (2 * e)) • (R * R) := by
                simp only [add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
                  smul_mul_assoc, Matrix.mul_smul, smul_smul, hpow2]
                abel
              rw [hdiff, add_sub_cancel]
        _ = 1 := sub_add_cancel _ _
    · rw [he_succ]
      change (W + (x ^ e) • (S * U) + (x ^ (2 * e)) • E) * B +
          (x ^ (2 * e + 1)) • dpoRemA x B B₀ A (i + 1) = A
      calc
        (W + (x ^ e) • (S * U) + (x ^ (2 * e)) • E) * B +
            (x ^ (2 * e + 1)) • dpoRemA x B B₀ A (i + 1)
            = W * B + (x ^ e) • (S * (U * B)) + (x ^ (2 * e)) • (E * B) +
              (x ^ (2 * e)) • (x • dpoRemA x B B₀ A (i + 1)) := by
              rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.mul_assoc,
                pow_succ, smul_smul]
        _ = (A - (x ^ e) • S) + (x ^ e) • (S * ((1 : MatZ n) - (x ^ e) • R)) +
              (x ^ (2 * e)) • (E * B + (S * R - E * B)) := by
              rw [hWB, hUB, hS_step, add_assoc, ← smul_add]
        _ = (A - (x ^ (2 * e)) • (S * R)) + (x ^ (2 * e)) • (S * R) := by
              have hmid : (A - (x ^ e) • S) +
                  (x ^ e) • (S * ((1 : MatZ n) - (x ^ e) • R)) =
                  A - (x ^ (2 * e)) • (S * R) := by
                rw [mul_sub, Matrix.mul_one, Matrix.mul_smul, smul_sub, smul_smul, hpow2]
                abel
              rw [hmid, add_sub_cancel]
        _ = A := sub_add_cancel _ _

private lemma dpoRemB_abs_le {n M_B : ℕ} {x : ℤ} {B B₀ : MatZ n}
    (hn : 1 ≤ n) (hMB : 1 ≤ M_B) (hx : 3 ≤ x) (hinv : MatModEq x (B * B₀) 1)
    (hB : MatBound M_B B) (hxB : 6 * (n : ℤ) ^ 2 * (M_B : ℤ) ≤ x) :
    ∀ i : ℕ, ∀ a b : Fin n, |dpoRemB x B B₀ i a b| ≤ (n : ℤ) * (M_B : ℤ)
  | 0, a, b => by
    simp only [dpoRemB, Matrix.one_apply]
    have h1 : (1 : ℤ) ≤ (n : ℤ) * (M_B : ℤ) := by
      have hnZ : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      have hMZ : (1 : ℤ) ≤ (M_B : ℤ) := by exact_mod_cast hMB
      nlinarith
    split_ifs <;> simp <;> linarith
  | i + 1, a, b => by
    have ih := dpoRemB_abs_le hn hMB hx hinv hB hxB i
    set R := dpoRemB x B B₀ i
    set D := ((R * R) * B₀).map (balMod x)
    have hstep : x • dpoRemB x B B₀ (i + 1) = R * R - D * B :=
      dixon_step_exact hx hinv (R * R)
    have hstep_ab : x * dpoRemB x B B₀ (i + 1) a b = (R * R) a b - (D * B) a b := by
      simpa [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using congrFun (congrFun hstep a) b
    have hRR : |(R * R) a b| ≤ (n : ℤ) ^ 3 * (M_B : ℤ) ^ 2 := by
      have h1 := matMul_abs_le (by positivity) ih ih a b
      linarith
    have hDB : 2 * |(D * B) a b| ≤ (n : ℤ) * x * (M_B : ℤ) :=
      matMul_two_abs_le_left (by omega)
        (fun p q => by simpa [D, Matrix.map_apply] using two_mul_balMod_abs_le hx) hB a b
    have habs_eq : x * |dpoRemB x B B₀ (i + 1) a b| = |(R * R) a b - (D * B) a b| := by
      rw [← hstep_ab, abs_mul, abs_of_pos (by omega : 0 < x)]
    have htri : |(R * R) a b - (D * B) a b| ≤ |(R * R) a b| + |(D * B) a b| := abs_sub _ _
    have h2n : 2 * (n : ℤ) ^ 3 * (M_B : ℤ) ^ 2 ≤ (n : ℤ) * (M_B : ℤ) * x := by
      have hnn : (0 : ℤ) ≤ (n : ℤ) * (M_B : ℤ) := by positivity
      have h2x : 2 * (n : ℤ) ^ 2 * (M_B : ℤ) ≤ x := by nlinarith
      nlinarith
    nlinarith

private lemma dpoRemA_abs_le {n M_A M_B : ℕ} {x : ℤ} {A B B₀ : MatZ n}
    (hn : 1 ≤ n) (hMB : 1 ≤ M_B) (hx : 3 ≤ x) (hinv : MatModEq x (B * B₀) 1)
    (hA : MatBound M_A A) (hB : MatBound M_B B)
    (hxB : 6 * (n : ℤ) ^ 2 * (M_B : ℤ) ≤ x) (hxA : 2 * (M_A : ℤ) ≤ x) :
    ∀ i : ℕ, 1 ≤ i → ∀ a b : Fin n, |dpoRemA x B B₀ A i a b| ≤ (n : ℤ) * (M_B : ℤ)
  | 0, hi, _, _ => by omega
  | 1, _, a, b => by
    set E := ((A * 1) * B₀).map (balMod x)
    have hstep : x • dpoRemA x B B₀ A 1 = A * 1 - E * B :=
      dixon_step_exact hx hinv (A * 1)
    have hstep_ab : x * dpoRemA x B B₀ A 1 a b = A a b - (E * B) a b := by
      simpa [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_one, smul_eq_mul] using
        congrFun (congrFun hstep a) b
    have hEB : 2 * |(E * B) a b| ≤ (n : ℤ) * x * (M_B : ℤ) :=
      matMul_two_abs_le_left (by omega)
        (fun p q => by simpa [E, Matrix.map_apply] using two_mul_balMod_abs_le hx) hB a b
    have habs_eq : x * |dpoRemA x B B₀ A 1 a b| = |A a b - (E * B) a b| := by
      rw [← hstep_ab, abs_mul, abs_of_pos (by omega : 0 < x)]
    have htri : |A a b - (E * B) a b| ≤ |A a b| + |(E * B) a b| := abs_sub _ _
    have h1 : (1 : ℤ) ≤ (n : ℤ) * (M_B : ℤ) := by
      have hnZ : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      have hMZ : (1 : ℤ) ≤ (M_B : ℤ) := by exact_mod_cast hMB
      nlinarith
    have hAa := hA a b
    nlinarith
  | i + 2, _, a, b => by
    have ihS := dpoRemA_abs_le hn hMB hx hinv hA hB hxB hxA (i + 1) (by omega)
    have ihR := dpoRemB_abs_le hn hMB hx hinv hB hxB (i + 1)
    set R := dpoRemB x B B₀ (i + 1)
    set S := dpoRemA x B B₀ A (i + 1)
    set E := ((S * R) * B₀).map (balMod x)
    have hstep : x • dpoRemA x B B₀ A (i + 2) = S * R - E * B :=
      dixon_step_exact hx hinv (S * R)
    have hstep_ab : x * dpoRemA x B B₀ A (i + 2) a b = (S * R) a b - (E * B) a b := by
      simpa [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using congrFun (congrFun hstep a) b
    have hSR : |(S * R) a b| ≤ (n : ℤ) ^ 3 * (M_B : ℤ) ^ 2 := by
      have h1 := matMul_abs_le (by positivity) ihS ihR a b
      linarith
    have hEB : 2 * |(E * B) a b| ≤ (n : ℤ) * x * (M_B : ℤ) :=
      matMul_two_abs_le_left (by omega)
        (fun p q => by simpa [E, Matrix.map_apply] using two_mul_balMod_abs_le hx) hB a b
    have habs_eq : x * |dpoRemA x B B₀ A (i + 2) a b| = |(S * R) a b - (E * B) a b| := by
      rw [← hstep_ab, abs_mul, abs_of_pos (by omega : 0 < x)]
    have htri : |(S * R) a b - (E * B) a b| ≤ |(S * R) a b| + |(E * B) a b| := abs_sub _ _
    have h2n : 2 * (n : ℤ) ^ 3 * (M_B : ℤ) ^ 2 ≤ (n : ℤ) * (M_B : ℤ) * x := by
      have hnn : (0 : ℤ) ≤ (n : ℤ) * (M_B : ℤ) := by positivity
      have h2x : 2 * (n : ℤ) ^ 2 * (M_B : ℤ) ≤ x := by nlinarith
      nlinarith
    nlinarith

private lemma dpoGhost_abs_le {n M_A M_B : ℕ} {x : ℤ} {A B B₀ : MatZ n}
    (hn : 1 ≤ n) (hMB : 1 ≤ M_B) (hx : 3 ≤ x) (hinv : MatModEq x (B * B₀) 1)
    (hA : MatBound M_A A) (hB : MatBound M_B B)
    (hxB : 6 * (n : ℤ) ^ 2 * (M_B : ℤ) ≤ x) (hxA : 2 * (M_A : ℤ) ≤ x) :
    ∀ i : ℕ, 1 ≤ i → ∀ a b : Fin n,
      4 * |dpoGhostU x B B₀ i a b| ≤ 3 * x ^ (2 ^ i - 1) ∧
      4 * |dpoGhostW x B B₀ A i a b| ≤ 3 * x ^ (2 ^ i - 1)
  | 0, hi, _, _ => by omega
  | 1, _, a, b => by
    simp only [dpoGhostU, dpoGhostW, zero_add, smul_zero, pow_zero, pow_one,
      Nat.add_one_sub_one, Nat.sub_self, mul_zero, one_smul]
    have hD := two_mul_balMod_abs_le (a := (((dpoRemB x B B₀ 0 * dpoRemB x B B₀ 0) * B₀) a b)) hx
    have hE := two_mul_balMod_abs_le (a := (((dpoRemA x B B₀ A 0 * dpoRemB x B B₀ 0) * B₀) a b)) hx
    simp only [Matrix.map_apply]
    constructor <;> omega
  | i + 2, _, a, b => by
    have ih := dpoGhost_abs_le hn hMB hx hinv hA hB hxB hxA (i + 1) (by omega)
    have hR := dpoRemB_abs_le hn hMB hx hinv hB hxB (i + 1)
    have hS := dpoRemA_abs_le hn hMB hx hinv hA hB hxB hxA (i + 1) (by omega)
    set k : ℕ := i + 1
    set e : ℕ := 2 ^ k - 1
    have he1 : 1 ≤ e := by
      have hk2 : 2 ≤ 2 ^ k := by
        simpa [k] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le i))
      omega
    have he_succ : 2 ^ (k + 1) - 1 = 2 * e + 1 := two_pow_succ_sub_one k
    have hx6 : 6 ≤ x := by
      have hnZ : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      have hMZ : (1 : ℤ) ≤ (M_B : ℤ) := by exact_mod_cast hMB
      nlinarith
    have hxe_pos : 0 ≤ x ^ e := pow_nonneg (by omega) e
    have hx2e_pos : 0 ≤ x ^ (2 * e) := pow_nonneg (by omega) (2 * e)
    have hpow2 : x ^ e * x ^ e = x ^ (2 * e) := by rw [← pow_add, two_mul]
    have hxe_le : 6 * x ^ e ≤ x ^ (2 * e + 1) := by
      have h1 : 6 * x ^ e ≤ x * x ^ e := by nlinarith
      have h2 : x * x ^ e = x ^ (e + 1) := (pow_succ' x e).symm
      have h3 : x ^ (e + 1) ≤ x ^ (2 * e + 1) :=
        pow_le_pow_right₀ (by omega) (by omega)
      linarith
    have h6n2 : 6 * (n : ℤ) ^ 2 * (M_B : ℤ) * x ^ (2 * e) ≤ x ^ (2 * e + 1) := by
      rw [pow_succ' x (2 * e)]
      exact mul_le_mul_of_nonneg_right hxB hx2e_pos
    set R := dpoRemB x B B₀ k
    set S := dpoRemA x B B₀ A k
    set U := dpoGhostU x B B₀ k
    set W := dpoGhostW x B B₀ A k
    set D := ((R * R) * B₀).map (balMod x)
    set E := ((S * R) * B₀).map (balMod x)
    have hU_ih : ∀ p q, 4 * |U p q| ≤ 3 * x ^ e := fun p q => (ih p q).1
    have hW_ih : ∀ p q, 4 * |W p q| ≤ 3 * x ^ e := fun p q => (ih p q).2
    have hRU : 4 * |(R * U) a b| ≤ (n : ℤ) * ((n : ℤ) * (M_B : ℤ)) * (3 * x ^ e) :=
      matMul_four_abs_le_right (by positivity) hR hU_ih a b
    have hSU : 4 * |(S * U) a b| ≤ (n : ℤ) * ((n : ℤ) * (M_B : ℤ)) * (3 * x ^ e) :=
      matMul_four_abs_le_right (by positivity) hS hU_ih a b
    have hD : 4 * |D a b| ≤ 2 * x := by
      have := two_mul_balMod_abs_le (a := ((R * R) * B₀) a b) hx
      simp only [D, Matrix.map_apply]
      omega
    have hE : 4 * |E a b| ≤ 2 * x := by
      have := two_mul_balMod_abs_le (a := ((S * R) * B₀) a b) hx
      simp only [E, Matrix.map_apply]
      omega
    rw [he_succ]
    constructor
    · have hU_eq : dpoGhostU x B B₀ (k + 1) a b =
          U a b + x ^ e * (R * U) a b + x ^ (2 * e) * D a b := by
        change (((1 : MatZ n) + (x ^ e) • R) * U + (x ^ (2 * e)) • D) a b = _
        rw [add_mul, Matrix.one_mul, smul_mul_assoc]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hU_eq]
      have htri1 : |U a b + x ^ e * (R * U) a b + x ^ (2 * e) * D a b| ≤
          |U a b| + |x ^ e * (R * U) a b| + |x ^ (2 * e) * D a b| := by
        calc
          |U a b + x ^ e * (R * U) a b + x ^ (2 * e) * D a b|
              ≤ |U a b + x ^ e * (R * U) a b| + |x ^ (2 * e) * D a b| := abs_add_le _ _
          _ ≤ |U a b| + |x ^ e * (R * U) a b| + |x ^ (2 * e) * D a b| := by
              linarith [abs_add_le (U a b) (x ^ e * (R * U) a b)]
      rw [abs_mul, abs_mul, abs_of_nonneg hxe_pos, abs_of_nonneg hx2e_pos] at htri1
      have h1 : 4 * |U a b| ≤ 3 * x ^ e := hU_ih a b
      have h2 : 4 * (x ^ e * |(R * U) a b|) ≤ 3 * (n : ℤ) ^ 2 * (M_B : ℤ) * x ^ (2 * e) := by
        calc
          4 * (x ^ e * |(R * U) a b|) = x ^ e * (4 * |(R * U) a b|) := by ring
          _ ≤ x ^ e * ((n : ℤ) * ((n : ℤ) * (M_B : ℤ)) * (3 * x ^ e)) :=
              mul_le_mul_of_nonneg_left hRU hxe_pos
          _ = 3 * (n : ℤ) ^ 2 * (M_B : ℤ) * (x ^ e * x ^ e) := by ring
          _ = 3 * (n : ℤ) ^ 2 * (M_B : ℤ) * x ^ (2 * e) := by rw [hpow2]
      have h3 : 4 * (x ^ (2 * e) * |D a b|) ≤ 2 * x ^ (2 * e + 1) := by
        calc
          4 * (x ^ (2 * e) * |D a b|) = x ^ (2 * e) * (4 * |D a b|) := by ring
          _ ≤ x ^ (2 * e) * (2 * x) := mul_le_mul_of_nonneg_left hD hx2e_pos
          _ = 2 * (x ^ (2 * e) * x) := by ring
          _ = 2 * x ^ (2 * e + 1) := by rw [pow_succ]
      linarith
    · have hW_eq : dpoGhostW x B B₀ A (k + 1) a b =
          W a b + x ^ e * (S * U) a b + x ^ (2 * e) * E a b := by
        change (W + (x ^ e) • (S * U) + (x ^ (2 * e)) • E) a b = _
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hW_eq]
      have htri1 : |W a b + x ^ e * (S * U) a b + x ^ (2 * e) * E a b| ≤
          |W a b| + |x ^ e * (S * U) a b| + |x ^ (2 * e) * E a b| := by
        calc
          |W a b + x ^ e * (S * U) a b + x ^ (2 * e) * E a b|
              ≤ |W a b + x ^ e * (S * U) a b| + |x ^ (2 * e) * E a b| := abs_add_le _ _
          _ ≤ |W a b| + |x ^ e * (S * U) a b| + |x ^ (2 * e) * E a b| := by
              linarith [abs_add_le (W a b) (x ^ e * (S * U) a b)]
      rw [abs_mul, abs_mul, abs_of_nonneg hxe_pos, abs_of_nonneg hx2e_pos] at htri1
      have h1 : 4 * |W a b| ≤ 3 * x ^ e := hW_ih a b
      have h2 : 4 * (x ^ e * |(S * U) a b|) ≤ 3 * (n : ℤ) ^ 2 * (M_B : ℤ) * x ^ (2 * e) := by
        calc
          4 * (x ^ e * |(S * U) a b|) = x ^ e * (4 * |(S * U) a b|) := by ring
          _ ≤ x ^ e * ((n : ℤ) * ((n : ℤ) * (M_B : ℤ)) * (3 * x ^ e)) :=
              mul_le_mul_of_nonneg_left hSU hxe_pos
          _ = 3 * (n : ℤ) ^ 2 * (M_B : ℤ) * (x ^ e * x ^ e) := by ring
          _ = 3 * (n : ℤ) ^ 2 * (M_B : ℤ) * x ^ (2 * e) := by rw [hpow2]
      have h3 : 4 * (x ^ (2 * e) * |E a b|) ≤ 2 * x ^ (2 * e + 1) := by
        calc
          4 * (x ^ (2 * e) * |E a b|) = x ^ (2 * e) * (4 * |E a b|) := by ring
          _ ≤ x ^ (2 * e) * (2 * x) := mul_le_mul_of_nonneg_left hE hx2e_pos
          _ = 2 * (x ^ (2 * e) * x) := by ring
          _ = 2 * x ^ (2 * e + 1) := by rw [pow_succ]
      linarith

private lemma dpo_cert_iff {n M_A M_B : ℕ} {x : ℤ} {A B B₀ : MatZ n}
    (hn : 1 ≤ n) (hx : 3 ≤ x) (hdet : B.det ≠ 0) (hinv : MatModEq x (B * B₀) 1)
    (hA : MatBound M_A A) (hB : MatBound M_B B)
    (hxB : 6 * (n : ℤ) ^ 2 * (M_B : ℤ) ≤ x) (hxA : 2 * (M_A : ℤ) ≤ x) :
    IsIntegral A B ↔ dpoRemA x B B₀ A (dpoSteps n M_A M_B) = 0 := by
  have hMB : 1 ≤ M_B := one_le_MB_of_det_ne_zero hn hdet hB
  have hInv := dpo_invariant (A := A) hx hinv
  have hG := dpoGhost_abs_le hn hMB hx hinv hA hB hxB hxA
  set d : ℕ := dpoSteps n M_A M_B
  have hd1 : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  unfold OMA.S_mo_360988_c3.IsIntegral
  rw [exists_congr fun _ => overRat_eq_mul_inv_iff hdet]
  constructor
  · rintro ⟨Y, hYB⟩
    set W := dpoGhostW x B B₀ A d
    set S := dpoRemA x B B₀ A d
    set m : ℤ := x ^ (2 ^ d - 1)
    have hm_pos : 0 < m := pow_pos (by omega) _
    have hWB : W * B + m • S = A := (hInv d).2
    have hdiff_B : (Y - W) * B = m • S := by
      rw [sub_mul, hYB]
      exact (eq_sub_of_add_eq' hWB).symm
    have hdet_mul : B.det • (Y - W) = m • (S * B.adjugate) := by
      calc
        B.det • (Y - W) = (Y - W) * (B.det • (1 : MatZ n)) := by
          rw [Matrix.mul_smul, Matrix.mul_one]
        _ = (Y - W) * (B * B.adjugate) := by rw [Matrix.mul_adjugate]
        _ = ((Y - W) * B) * B.adjugate := (Matrix.mul_assoc _ _ _).symm
        _ = (m • S) * B.adjugate := by rw [hdiff_B]
        _ = m • (S * B.adjugate) := smul_mul_assoc _ _ _
    have hcop : IsCoprime m B.det :=
      (isCoprime_det_of_matModEq (by omega) hinv).symm.pow_left
    have hYW : Y = W := by
      ext a b
      have hdvd_mul : m ∣ B.det * (Y a b - W a b) := by
        refine ⟨(S * B.adjugate) a b, ?_⟩
        have hab := congrFun (congrFun hdet_mul a) b
        simpa [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using hab
      have hdvd : m ∣ (Y a b - W a b) := hcop.dvd_of_dvd_mul_left hdvd_mul
      have hY_lt : 4 * |Y a b| < m := by
        have hsol := abs_sol_le hn hdet hYB hA hB a b
        have h4 := four_mul_bound_lt_pow_x (M_A := M_A) (M_B := M_B) hn hx
          (dixonHorizon_le_two_pow_dpoSteps_sub_one n M_A M_B)
        linarith
      have hW_le : 4 * |W a b| ≤ 3 * m := (hG d hd1 a b).2
      have hdiff_lt : |Y a b - W a b| < m := by
        have htri : |Y a b - W a b| ≤ |Y a b| + |W a b| := abs_sub _ _
        linarith
      have hzero : Y a b - W a b = 0 := by
        by_contra hne
        have hdvd_abs : m ∣ |Y a b - W a b| := by
          rcases abs_cases (Y a b - W a b) with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1]; exact hdvd
          · rw [h1]; exact dvd_neg.mpr hdvd
        have hle := Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
        linarith
      linarith
    rw [hYW, sub_self, Matrix.zero_mul] at hdiff_B
    ext a b
    have hab := congrFun (congrFun hdiff_B.symm a) b
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hab
    exact mul_eq_zero.mp hab |>.resolve_left (ne_of_gt hm_pos)
  · intro hS0
    refine ⟨dpoGhostW x B B₀ A d, ?_⟩
    have h := (hInv d).2
    rw [hS0, smul_zero, add_zero] at h
    exact h

private lemma dpo_entryCap_bounds {n M_A M_B : ℕ} {x : ℤ} {A B B₀ : MatZ n}
    (hn : 1 ≤ n) (hMB : 1 ≤ M_B) (hx : 3 ≤ x) (hinv : MatModEq x (B * B₀) 1)
    (hA : MatBound M_A A) (hB : MatBound M_B B) (hB₀ : ∀ i j, |B₀ i j| ≤ x)
    (hxB : 6 * (n : ℤ) ^ 2 * (M_B : ℤ) ≤ x) (hxA : 2 * (M_A : ℤ) ≤ x)
    (i : ℕ) (a b : Fin n) :
    let entryCap : ℕ := n * (M_A + n ^ 3 * M_B ^ 2 + M_B) * x.toNat
    let R := dpoRemB x B B₀ i
    let S := dpoRemA x B B₀ A i
    let D := ((R * R) * B₀).map (balMod x)
    let E := ((S * R) * B₀).map (balMod x)
    |R a b| ≤ (entryCap : ℤ) ∧
    |S a b| ≤ (entryCap : ℤ) ∧
    |(R * R) a b| ≤ (entryCap : ℤ) ∧
    |(S * R) a b| ≤ (entryCap : ℤ) ∧
    |((R * R) * B₀) a b| ≤ (entryCap : ℤ) ∧
    |((S * R) * B₀) a b| ≤ (entryCap : ℤ) ∧
    |D a b| ≤ x / 2 ∧
    |E a b| ≤ x / 2 ∧
    |(D * B) a b| ≤ (entryCap : ℤ) ∧
    |(E * B) a b| ≤ (entryCap : ℤ) ∧
    |(R * R - D * B) a b| ≤ (entryCap : ℤ) ∧
    |(S * R - E * B) a b| ≤ (entryCap : ℤ) := by
  set entryCap : ℕ := n * (M_A + n ^ 3 * M_B ^ 2 + M_B) * x.toNat
  set R := dpoRemB x B B₀ i
  set S := dpoRemA x B B₀ A i
  set D := ((R * R) * B₀).map (balMod x)
  set E := ((S * R) * B₀).map (balMod x)
  have hx_cast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
  have hcap : (entryCap : ℤ) =
      (n : ℤ) * (M_A : ℤ) * x + (n : ℤ) ^ 4 * (M_B : ℤ) ^ 2 * x + (n : ℤ) * (M_B : ℤ) * x := by
    simp only [entryCap]; push_cast; rw [hx_cast]; ring
  have hR_all := dpoRemB_abs_le hn hMB hx hinv hB hxB
  have hS_pos := dpoRemA_abs_le hn hMB hx hinv hA hB hxB hxA
  have hnZ : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hMBZ : (1 : ℤ) ≤ (M_B : ℤ) := by exact_mod_cast hMB
  have hMAZ : (0 : ℤ) ≤ (M_A : ℤ) := Nat.cast_nonneg M_A
  have hRR_all : ∀ p q, |(R * R) p q| ≤ (n : ℤ) ^ 3 * (M_B : ℤ) ^ 2 := fun p q => by
    have h1 := matMul_abs_le (by positivity) (hR_all i) (hR_all i) p q
    linarith only [h1]
  have hSR_all : ∀ p q, |(S * R) p q| ≤ (M_A : ℤ) + (n : ℤ) ^ 3 * (M_B : ℤ) ^ 2 := by
    cases i with
    | zero =>
      intro p q
      simp only [S, R, dpoRemA, dpoRemB, Matrix.mul_one]
      have h1 := hA p q
      have hnn : (0 : ℤ) ≤ (n : ℤ) ^ 3 * (M_B : ℤ) ^ 2 := by positivity
      linarith only [h1, hnn]
    | succ j =>
      intro p q
      have h1 := matMul_abs_le (by positivity) (hS_pos (j + 1) (by omega)) (hR_all (j + 1)) p q
      linarith only [h1, hMAZ]
  have hS_all : ∀ p q, |S p q| ≤ (M_A : ℤ) + (n : ℤ) * (M_B : ℤ) := by
    cases i with
    | zero =>
      intro p q
      simp only [S, dpoRemA]
      have h1 := hA p q
      have hnn : (0 : ℤ) ≤ (n : ℤ) * (M_B : ℤ) := by positivity
      linarith only [h1, hnn]
    | succ j =>
      intro p q
      have h1 := hS_pos (j + 1) (by omega) p q
      linarith only [h1, hMAZ]
  have hRRB₀ : |((R * R) * B₀) a b| ≤ (n : ℤ) ^ 4 * (M_B : ℤ) ^ 2 * x := by
    have h1 := matMul_abs_le (by positivity) hRR_all hB₀ a b
    linarith only [h1]
  have hSRB₀ : |((S * R) * B₀) a b| ≤
      (n : ℤ) * (M_A : ℤ) * x + (n : ℤ) ^ 4 * (M_B : ℤ) ^ 2 * x := by
    have h1 := matMul_abs_le (by positivity) hSR_all hB₀ a b
    linarith only [h1]
  have hD_bd : |D a b| ≤ x / 2 := by simpa [D, Matrix.map_apply] using balMod_abs_le hx
  have hE_bd : |E a b| ≤ x / 2 := by simpa [E, Matrix.map_apply] using balMod_abs_le hx
  have hDB : |(D * B) a b| ≤ (n : ℤ) * (M_B : ℤ) * x := by
    have h2 := matMul_two_abs_le_left (P := D) (M_P := x) (by omega)
      (fun p q => by simpa [D, Matrix.map_apply] using two_mul_balMod_abs_le hx) hB a b
    have hnn : (0 : ℤ) ≤ (n : ℤ) * (M_B : ℤ) * x := by positivity
    have hda : 0 ≤ |(D * B) a b| := abs_nonneg _
    linarith only [h2, hnn, hda]
  have hEB : |(E * B) a b| ≤ (n : ℤ) * (M_B : ℤ) * x := by
    have h2 := matMul_two_abs_le_left (P := E) (M_P := x) (by omega)
      (fun p q => by simpa [E, Matrix.map_apply] using two_mul_balMod_abs_le hx) hB a b
    have hnn : (0 : ℤ) ≤ (n : ℤ) * (M_B : ℤ) * x := by positivity
    have hea : 0 ≤ |(E * B) a b| := abs_nonneg _
    linarith only [h2, hnn, hea]
  have hsub1 : |(R * R - D * B) a b| ≤ |(R * R) a b| + |(D * B) a b| := by
    simpa [Matrix.sub_apply] using abs_sub ((R * R) a b) ((D * B) a b)
  have hsub2 : |(S * R - E * B) a b| ≤ |(S * R) a b| + |(E * B) a b| := by
    simpa [Matrix.sub_apply] using abs_sub ((S * R) a b) ((E * B) a b)
  have hnn1 : (0 : ℤ) ≤ (n : ℤ) * (M_A : ℤ) * x := by positivity
  have hnn2 : (0 : ℤ) ≤ (n : ℤ) ^ 4 * (M_B : ℤ) ^ 2 * x := by positivity
  have hnn3 : (0 : ℤ) ≤ (n : ℤ) * (M_B : ℤ) * x := by positivity
  have h1_le_nx : (1 : ℤ) ≤ (n : ℤ) * x := by nlinarith only [hnZ, hx]
  have hM_le_nMx : (M_A : ℤ) ≤ (n : ℤ) * (M_A : ℤ) * x := by
    have := mul_le_mul_of_nonneg_left h1_le_nx hMAZ
    linarith only [this]
  have hR3_le : (n : ℤ) ^ 3 * (M_B : ℤ) ^ 2 ≤ (n : ℤ) ^ 4 * (M_B : ℤ) ^ 2 * x := by
    have hnn : (0 : ℤ) ≤ (n : ℤ) ^ 3 * (M_B : ℤ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h1_le_nx hnn
    linarith only [this]
  have hnM_le_x : (n : ℤ) * (M_B : ℤ) ≤ (n : ℤ) * (M_B : ℤ) * x := by
    have hnn : (0 : ℤ) ≤ (n : ℤ) * (M_B : ℤ) := by positivity
    have h1x : (1 : ℤ) ≤ x := by omega
    have := mul_le_mul_of_nonneg_left h1x hnn
    linarith only [this]
  have hR_ab := hR_all i a b
  have hS_ab := hS_all a b
  have hRR_ab := hRR_all a b
  have hSR_ab := hSR_all a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hD_bd, hE_bd, ?_, ?_, ?_, ?_⟩
  · linarith only [hR_ab, hnM_le_x, hnn1, hnn2, hcap]
  · linarith only [hS_ab, hM_le_nMx, hnM_le_x, hnn2, hcap]
  · linarith only [hRR_ab, hR3_le, hnn1, hnn3, hcap]
  · linarith only [hSR_ab, hM_le_nMx, hR3_le, hnn3, hcap]
  · linarith only [hRRB₀, hnn1, hnn3, hcap]
  · linarith only [hSRB₀, hnn3, hcap]
  · linarith only [hDB, hnn1, hnn2, hcap]
  · linarith only [hEB, hnn1, hnn2, hcap]
  · linarith only [hsub1, hRR_ab, hR3_le, hDB, hnn1, hcap]
  · linarith only [hsub2, hSR_ab, hM_le_nMx, hR3_le, hEB, hcap]

private lemma dpoProg_exec {n : ℕ} (x : ℤ) (A B B₀ : MatZ n) {env₀ : RegBank n}
    (he0 : env₀ 0 = A) (he1 : env₀ 1 = B) (he2 : env₀ 2 = B₀) (he3 : env₀ 3 = 1) :
    ∀ i : ℕ,
      let env := execProg env₀ (dpoProg x i)
      env 0 = A ∧ env 1 = B ∧ env 2 = B₀ ∧ env 3 = 1 ∧
      env 4 = dpoRemA x B B₀ A i ∧ env 5 = dpoRemB x B B₀ i
  | 0 => by
    simp [dpoProg, execProg, stepInstr, writeReg, dpoRemA, dpoRemB, he0, he1, he2, he3]
  | i + 1 => by
    have ⟨h0, h1, h2, h3, h4, h5⟩ := dpoProg_exec x A B B₀ he0 he1 he2 he3 i
    simp [dpoProg, execProg_append, dpoStepProg, execProg, stepInstr, writeReg,
      dpoRemA, dpoRemB, h0, h1, h2, h3, h4, h5]

private lemma dpoProg_matMuls (x : ℤ) : ∀ i : ℕ, progMatMuls (dpoProg x i) = 6 * i
  | 0 => by simp [dpoProg, progMatMuls, instrMatMuls]
  | i + 1 => by
    rw [dpoProg, progMatMuls_append, dpoProg_matMuls x i]
    simp [dpoStepProg, progMatMuls, instrMatMuls]
    omega

private lemma dpoProg_scalarOps (n : ℕ) (x : ℤ) :
    ∀ i : ℕ, progScalarOps n (dpoProg x i) = i * (12 * n ^ 3 + 10 * n ^ 2)
  | 0 => by simp [dpoProg, progScalarOps, instrScalarOps]
  | i + 1 => by
    rw [dpoProg, progScalarOps_append, dpoProg_scalarOps n x i]
    simp only [dpoStepProg, progScalarOps, instrScalarOps]
    ring

private lemma dpoProg_traceBounded {n M_A M_B : ℕ} {x : ℤ} {A B B₀ : MatZ n}
    (hn : 1 ≤ n) (hMB : 1 ≤ M_B) (hx : 3 ≤ x) (hinv : MatModEq x (B * B₀) 1)
    (hA : MatBound M_A A) (hB : MatBound M_B B) (hB₀ : ∀ i j, |B₀ i j| ≤ x)
    (hxB : 6 * (n : ℤ) ^ 2 * (M_B : ℤ) ≤ x) (hxA : 2 * (M_A : ℤ) ≤ x)
    {env₀ : RegBank n}
    (he0 : env₀ 0 = A) (he1 : env₀ 1 = B) (he2 : env₀ 2 = B₀) (he3 : env₀ 3 = 1) :
    ∀ i : ℕ, TraceBounded ((n * (M_A + n ^ 3 * M_B ^ 2 + M_B) * x.toNat : ℕ) : ℤ)
      env₀ (dpoProg x i) := by
  set entryCap : ℕ := n * (M_A + n ^ 3 * M_B ^ 2 + M_B) * x.toNat
  have hx_cast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
  have hcap_eq : (entryCap : ℤ) =
      (n : ℤ) * (M_A : ℤ) * x + (n : ℤ) ^ 4 * (M_B : ℤ) ^ 2 * x + (n : ℤ) * (M_B : ℤ) * x := by
    simp only [entryCap]; push_cast; rw [hx_cast]; ring
  have hnZ : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hMBZ : (1 : ℤ) ≤ (M_B : ℤ) := by exact_mod_cast hMB
  have hnn1 : (0 : ℤ) ≤ (n : ℤ) * (M_A : ℤ) * x := by positivity
  have hnn2 : (0 : ℤ) ≤ (n : ℤ) ^ 4 * (M_B : ℤ) ^ 2 * x := by positivity
  have hx_le : x ≤ (entryCap : ℤ) := by
    have hnm : (1 : ℤ) ≤ (n : ℤ) * (M_B : ℤ) := by nlinarith only [hnZ, hMBZ]
    have h1 : x ≤ (n : ℤ) * (M_B : ℤ) * x := by nlinarith only [hnm, hx]
    linarith only [hcap_eq, h1, hnn1, hnn2]
  have h0_le : (0 : ℤ) ≤ (entryCap : ℤ) := by linarith
  have hbd_all := dpo_entryCap_bounds hn hMB hx hinv hA hB hB₀ hxB hxA
  intro i
  induction i with
  | zero =>
    simp only [dpoProg, TraceBounded, stepInstr, instrParamAbs, instrDst, writeReg]
    simp only [show (3 : ℕ) ≠ 4 by decide, ↓reduceIte, he0, he3]
    refine ⟨h0_le, ?_, h0_le, ?_, trivial⟩
    · intro a b
      exact (hbd_all 0 a b).2.1
    · intro a b
      exact (hbd_all 0 a b).1
  | succ i ih =>
    rw [dpoProg]
    refine traceBounded_append ih ?_
    have ⟨h0, h1, h2, h3, h4, h5⟩ := dpoProg_exec x A B B₀ he0 he1 he2 he3 i
    have hx_abs : |x| ≤ (entryCap : ℤ) := by rw [abs_of_pos (by omega : 0 < x)]; exact hx_le
    simp only [dpoStepProg, TraceBounded, stepInstr, instrParamAbs, instrDst, writeReg]
    simp only [show (1 : ℕ) ≠ 6 by decide, show (1 : ℕ) ≠ 7 by decide, show (1 : ℕ) ≠ 5 by decide,
      show (2 : ℕ) ≠ 6 by decide, show (2 : ℕ) ≠ 7 by decide, show (2 : ℕ) ≠ 5 by decide,
      show (4 : ℕ) ≠ 6 by decide, show (4 : ℕ) ≠ 7 by decide,
      show (5 : ℕ) ≠ 6 by decide, show (5 : ℕ) ≠ 7 by decide, show (6 : ℕ) ≠ 7 by decide,
      show (7 : ℕ) ≠ 6 by decide, show (7 : ℕ) ≠ 5 by decide,
      ↓reduceIte, h1, h2, h4, h5]
    refine ⟨h0_le, ?_, h0_le, ?_, hx_abs, ?_, h0_le, ?_, h0_le, ?_, hx_abs, ?_,
      h0_le, ?_, h0_le, ?_, h0_le, ?_, hx_abs, ?_, h0_le, ?_, h0_le, ?_, hx_abs, ?_, trivial⟩
    · intro a b; exact (hbd_all i a b).2.2.1
    · intro a b; exact (hbd_all i a b).2.2.2.2.1
    · intro a b; have := (hbd_all i a b).2.2.2.2.2.2.1; omega
    · intro a b; exact (hbd_all i a b).2.2.2.2.2.2.2.2.1
    · intro a b; exact (hbd_all i a b).2.2.2.2.2.2.2.2.2.2.1
    · intro a b; exact (hbd_all (i + 1) a b).1
    · intro a b; exact (hbd_all i a b).2.2.2.1
    · intro a b; exact (hbd_all (i + 1) a b).1
    · intro a b; exact (hbd_all i a b).2.2.2.2.2.1
    · intro a b; have := (hbd_all i a b).2.2.2.2.2.2.2.1; omega
    · intro a b; exact (hbd_all i a b).2.2.2.2.2.2.2.2.2.1
    · intro a b; exact (hbd_all i a b).2.2.2.2.2.2.2.2.2.2.2
    · intro a b; exact (hbd_all (i + 1) a b).2.1

/-! Section 9: Unified Main Clauses (Clauses 2, 3, 4) and `OMA.solution` -/

private lemma clause2 (n : ℕ) (A B B₀ : MatZ n) (x : ℤ)
    (hx : 3 ≤ x) (hdet : B.det ≠ 0) (hinv : MatModEq x (B * B₀) 1) :
    (∀ k : ℕ, (x ^ k) • dixonRem x B B₀ A k + dixonPartial x B B₀ A k * B = A) ∧
    (∀ k : ℕ, dixonRem x B B₀ A k = 0 → dixonPartial x B B₀ A k * B = A ∧
      ∀ m : ℕ, k ≤ m → dixonRem x B B₀ A m = 0 ∧ dixonDigit x B B₀ A m = 0) ∧
    (IsIntegral A B ↔ ∀ i j, B.det ∣ (A * B.adjugate) i j) ∧
    (IsIntegral A B ↔ ∃ k : ℕ, dixonRem x B B₀ A k = 0) ∧
    (∀ d : ℕ, MatModEq (x ^ (2 ^ d)) (B * henselInv B x B₀ d) 1) ∧
    (∀ i : ℕ,
      dpoGhostU x B B₀ i * B + (x ^ (2 ^ i - 1)) • dpoRemB x B B₀ i = 1 ∧
      dpoGhostW x B B₀ A i * B + (x ^ (2 ^ i - 1)) • dpoRemA x B B₀ A i = A) ∧
    (∀ (M_A M_B : ℕ), 1 ≤ n → MatBound M_A A → MatBound M_B B →
      (∀ K : ℕ, 3 * ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) ≤ x ^ K - 1 →
        (IsIntegral A B ↔ dixonRem x B B₀ A K = 0)) ∧
      (∀ d : ℕ, 3 * ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) ≤ x ^ (2 ^ d) - 1 →
        (IsIntegral A B ↔ quadCert x B B₀ A d * B = A)) ∧
      (let K := dixonHorizon n M_A M_B
       let d := dpoSteps n M_A M_B
       let pDix := dixonProg x K
       let pQuad := quadCertProg x d
       let T : ℕ := max (6 * n ^ 2 * M_B) (2 * M_A)
       let r : ℕ := baseLiftSteps x T
       let pBoot := dpoBootProg n M_A M_B x
       let XCap : ℕ := max x.toNat (T ^ 2)
       let bootCap : ℕ := n * (M_A + n ^ 3 * M_B ^ 2 + 3 * M_B) * XCap ^ 2
       runProg A B B₀ pDix = dixonRem x B B₀ A K ∧
       (IsIntegral A B ↔ runProg A B B₀ pDix = 0) ∧
       progMatMuls pDix = 2 * K ∧
       progScalarOps n pDix = K * (4 * n ^ 3 + 5 * n ^ 2) + n ^ 2 ∧
       TraceBounded (((n * (M_A + n * M_B) + 1) * x.toNat : ℕ) : ℤ) (initRegs A B B₀) pDix ∧
       runProg A B B₀ pQuad = quadCert x B B₀ A d * B - A ∧
       (IsIntegral A B ↔ runProg A B B₀ pQuad = 0) ∧
       progMatMuls pQuad = 2 * d + 2 ∧
       progScalarOps n pQuad = d * (4 * n ^ 3 + 3 * n ^ 2) + 4 * n ^ 3 + 5 * n ^ 2 ∧
       (IsIntegral A B ↔ runProg A B B₀ pBoot = 0) ∧
       r ≤ bitLen (bitLen T) ∧
       progMatMuls pBoot = 2 * r + 6 * d ∧
       progScalarOps n pBoot =
         r * (4 * n ^ 3 + 3 * n ^ 2) + n ^ 2 + d * (12 * n ^ 3 + 10 * n ^ 2) ∧
       TraceBounded (bootCap : ℤ) (initRegs A B B₀) pBoot ∧
       bitLen bootCap ≤
         12 * bitLen n + 6 * bitLen M_B + 5 * bitLen M_A + 2 * bitLen x.toNat + 19 ∧
       ((∀ i j, |B₀ i j| ≤ x) → 6 * (n : ℤ) ^ 2 * (M_B : ℤ) ≤ x → 2 * (M_A : ℤ) ≤ x →
         let pDpo := dpoProg x d
         let entryCap : ℕ := n * (M_A + n ^ 3 * M_B ^ 2 + M_B) * x.toNat
         runProg A B B₀ pDpo = dpoRemA x B B₀ A d ∧
         (IsIntegral A B ↔ runProg A B B₀ pDpo = 0) ∧
         progMatMuls pDpo = 6 * d ∧
         progScalarOps n pDpo = d * (12 * n ^ 3 + 10 * n ^ 2) ∧
         TraceBounded (entryCap : ℤ) (initRegs A B B₀) pDpo ∧
         bitLen entryCap ≤
           4 * bitLen n + 2 * bitLen M_B + bitLen M_A + bitLen x.toNat + 2))) := by
  have hInv := dixon_invariant (A := A) hx hinv
  have hTerm : ∀ k : ℕ, dixonRem x B B₀ A k = 0 →
      dixonPartial x B B₀ A k * B = A ∧
      ∀ m : ℕ, k ≤ m → dixonRem x B B₀ A m = 0 ∧ dixonDigit x B B₀ A m = 0 := by
    intro k hk
    have hYB : dixonPartial x B B₀ A k * B = A := by
      have := hInv k
      rw [hk, smul_zero, zero_add] at this
      exact this
    exact ⟨hYB, dixon_zero_stable hx hk⟩
  have hOver : IsIntegral A B ↔ ∃ Y : MatZ n, Y * B = A :=
    exists_congr fun _ => overRat_eq_mul_inv_iff hdet
  have hHensel := henselInv_spec hinv
  refine ⟨hInv, hTerm, hOver.trans (cramer_equiv hdet), ?_, hHensel, dpo_invariant (A := A) hx hinv, ?_⟩
  · rw [hOver]
    constructor
    · rintro ⟨Y, hYB⟩
      set M : ℕ := Finset.univ.sup (fun p : Fin n × Fin n => (Y p.1 p.2).natAbs)
      set K : ℕ := 3 * M + 1
      refine ⟨K, ?_⟩
      rw [← hYB, dixonRem_mul_eq hx hinv K]
      have hmap0 : Y.map ((balQuot x)^[K]) = 0 := by
        ext i j
        simp only [Matrix.map_apply, Matrix.zero_apply]
        have habs_le : |Y i j| ≤ (M : ℤ) := by
          have hle : (Y i j).natAbs ≤ M :=
            Finset.le_sup (f := fun p : Fin n × Fin n => (Y p.1 p.2).natAbs) (Finset.mem_univ (i, j))
          rw [← Int.natCast_natAbs]
          exact Int.ofNat_le.mpr hle
        have hK : (K : ℤ) < x ^ K := nat_lt_pow_of_ge_three hx K
        have h3 : 3 * |Y i j| ≤ x ^ K - 1 := by
          have : (K : ℤ) = 3 * (M : ℤ) + 1 := by simp [K]
          linarith
        exact balQuot_iterate_eq_zero_of_three_mul_abs hx h3
      rw [hmap0, Matrix.zero_mul]
    · rintro ⟨k, hk⟩
      exact ⟨dixonPartial x B B₀ A k, (hTerm k hk).1⟩
  · intro M_A M_B hn hA hB
    have hMB : 1 ≤ M_B := one_le_MB_of_det_ne_zero hn hdet hB
    have hDixHoriz : ∀ K : ℕ,
        3 * ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) ≤ x ^ K - 1 →
        (IsIntegral A B ↔ dixonRem x B B₀ A K = 0) := by
      intro K hK
      rw [hOver]
      constructor
      · rintro ⟨Y, hYB⟩
        rw [← hYB, dixonRem_mul_eq hx hinv K]
        have hmap0 : Y.map ((balQuot x)^[K]) = 0 := by
          ext i j
          simp only [Matrix.map_apply, Matrix.zero_apply]
          have hbd := abs_sol_le hn hdet hYB hA hB i j
          exact balQuot_iterate_eq_zero_of_three_mul_abs hx (by linarith)
        rw [hmap0, Matrix.zero_mul]
      · intro hK0
        exact ⟨dixonPartial x B B₀ A K, (hTerm K hK0).1⟩
    have hQuadHoriz : ∀ d : ℕ,
        3 * ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) ≤ x ^ (2 ^ d) - 1 →
        (IsIntegral A B ↔ quadCert x B B₀ A d * B = A) := by
      intro d hd
      rw [hOver]
      constructor
      · rintro ⟨Y, hYB⟩
        set M : ℤ := x ^ (2 ^ d)
        have hM3 : 3 ≤ M := by
          have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          have h2 : x ≤ x ^ (2 ^ d) := by
            simpa only [pow_one] using pow_le_pow_right₀ (a := x) (by omega) h1
          exact le_trans hx h2
        have hAB : MatModEq M (A * henselInv B x B₀ d) Y := by
          rw [← hYB, Matrix.mul_assoc]
          simpa [Matrix.mul_one] using matModEq_mul_left Y (hHensel d)
        have hYmap : Y.map (balMod M) = Y := by
          ext i j
          simp only [Matrix.map_apply]
          have hbd := abs_sol_le hn hdet hYB hA hB i j
          exact balMod_eq_self_of_three_mul_abs hM3 (by linarith)
        have hquad : quadCert x B B₀ A d = Y := by
          unfold quadCert
          rw [map_balMod_eq_of_matModEq hAB, hYmap]
        rw [hquad, hYB]
      · intro hq
        exact ⟨quadCert x B B₀ A d, hq⟩
    refine ⟨hDixHoriz, hQuadHoriz, ?_⟩
    dsimp only
    set K := dixonHorizon n M_A M_B
    set d := dpoSteps n M_A M_B
    set T : ℕ := max (6 * n ^ 2 * M_B) (2 * M_A)
    set r : ℕ := baseLiftSteps x T
    set X : ℤ := x ^ (2 ^ r)
    set XCap : ℕ := max x.toNat (T ^ 2)
    set bootCap : ℕ := n * (M_A + n ^ 3 * M_B ^ 2 + 3 * M_B) * XCap ^ 2
    have hDix_run : runProg A B B₀ (dixonProg x K) = dixonRem x B B₀ A K :=
      (dixonProg_exec x A B B₀ K).2.2.2.2
    have hDix_bnd : 3 * ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) ≤ x ^ K - 1 := by
      have h4 := four_mul_bound_lt_pow_x (M_A := M_A) (M_B := M_B) hn hx (le_refl K)
      have hnn : (0 : ℤ) ≤ ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) :=
        Nat.cast_nonneg _
      linarith
    have hQuad_bnd : 3 * ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) ≤
        x ^ (2 ^ d) - 1 := by
      have hK_le : K ≤ 2 ^ d :=
        (dixonHorizon_le_two_pow_dpoSteps_sub_one n M_A M_B).trans (Nat.sub_le _ _)
      have h4 := four_mul_bound_lt_pow_x (M_A := M_A) (M_B := M_B) hn hx hK_le
      have hnn : (0 : ℤ) ≤ ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) :=
        Nat.cast_nonneg _
      linarith
    have hQuad_run := quadCertProg_exec x A B B₀ d
    have hQuad_iff : IsIntegral A B ↔ runProg A B B₀ (quadCertProg x d) = 0 := by
      rw [hQuad_run, sub_eq_zero]
      exact hQuadHoriz d hQuad_bnd
    -- Bootstrapped Double-plus-One properties
    have hX_ge_x : x ≤ X := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      simpa only [pow_one] using pow_le_pow_right₀ (a := x) (by omega) h1
    have hX3 : 3 ≤ X := le_trans hx hX_ge_x
    have hT_le_X : (T : ℤ) ≤ X := baseLiftSteps_lower hx T
    have hX_le_max : X ≤ max x ((T : ℤ) ^ 2) := baseLiftSteps_upper (by omega) T
    have hXCap_eq : (XCap : ℤ) = max x ((T : ℤ) ^ 2) := by
      have hx_cast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
      simp only [XCap, Nat.cast_max, Nat.cast_pow, hx_cast]
    have hX_le_XCap : X ≤ (XCap : ℤ) := by rw [hXCap_eq]; exact hX_le_max
    have hXB : 6 * (n : ℤ) ^ 2 * (M_B : ℤ) ≤ X := by
      have hle : (6 * n ^ 2 * M_B : ℕ) ≤ T := le_max_left _ _
      have hleZ : (6 * (n : ℤ) ^ 2 * (M_B : ℤ)) ≤ (T : ℤ) := by exact_mod_cast hle
      exact hleZ.trans hT_le_X
    have hXA : 2 * (M_A : ℤ) ≤ X := by
      have hle : (2 * M_A : ℕ) ≤ T := le_max_right _ _
      have hleZ : 2 * (M_A : ℤ) ≤ (T : ℤ) := by exact_mod_cast hle
      exact hleZ.trans hT_le_X
    set Br := henselInv B x B₀ r
    have hBr_inv : MatModEq X (B * Br) 1 := hHensel r
    have hBr_bd : ∀ i j, |Br i j| ≤ X := henselInv_abs_le (by omega) B B₀ r
    have hH_exec := henselProg_exec x A B B₀ r
    have hBoot_run : runProg A B B₀ (dpoBootProg n M_A M_B x) = dpoRemA X B Br A d := by
      unfold runProg dpoBootProg
      rw [execProg_append]
      exact (dpoProg_exec X A B Br hH_exec.1 hH_exec.2.1 hH_exec.2.2.1 hH_exec.2.2.2 d).2.2.2.2.1
    have hBoot_iff : IsIntegral A B ↔ runProg A B B₀ (dpoBootProg n M_A M_B x) = 0 := by
      rw [hBoot_run]
      exact dpo_cert_iff hn hX3 hdet hBr_inv hA hB hXB hXA
    have hBoot_mm : progMatMuls (dpoBootProg n M_A M_B x) = 2 * r + 6 * d := by
      unfold dpoBootProg
      rw [progMatMuls_append, henselProg_matMuls, dpoProg_matMuls]
    have hBoot_ops : progScalarOps n (dpoBootProg n M_A M_B x) =
        r * (4 * n ^ 3 + 3 * n ^ 2) + n ^ 2 + d * (12 * n ^ 3 + 10 * n ^ 2) := by
      unfold dpoBootProg
      rw [progScalarOps_append, henselProg_scalarOps, dpoProg_scalarOps]
    have hBoot_trace : TraceBounded (bootCap : ℤ) (initRegs A B B₀) (dpoBootProg n M_A M_B x) := by
      unfold dpoBootProg
      have hnZ : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      have hMBZ : (1 : ℤ) ≤ (M_B : ℤ) := by exact_mod_cast hMB
      have hMAZ : (0 : ℤ) ≤ (M_A : ℤ) := Nat.cast_nonneg M_A
      have hXCap3 : (3 : ℤ) ≤ (XCap : ℤ) := le_trans hX3 hX_le_XCap
      have hboot_eq : (bootCap : ℤ) =
          (n : ℤ) * (M_A : ℤ) * (XCap : ℤ) ^ 2 +
          (n : ℤ) ^ 4 * (M_B : ℤ) ^ 2 * (XCap : ℤ) ^ 2 +
          3 * (n : ℤ) * (M_B : ℤ) * (XCap : ℤ) ^ 2 := by
        simp only [bootCap]; push_cast; ring
      have hX_le2 : X ≤ (XCap : ℤ) ^ 2 := by nlinarith only [hX_le_XCap, hXCap3]
      have hX2 : X ^ 2 ≤ (XCap : ℤ) ^ 2 := by nlinarith only [hX3, hX_le_XCap]
      have hcap1 : 2 * X + (n : ℤ) ^ 2 * (M_B : ℤ) * X ^ 2 ≤ (bootCap : ℤ) := by
        have h1b : (1 : ℤ) ≤ (n : ℤ) * (M_B : ℤ) := by nlinarith only [hnZ, hMBZ]
        have h1 : 2 * X ≤ 3 * (n : ℤ) * (M_B : ℤ) * (XCap : ℤ) ^ 2 := by
          nlinarith only [hX_le2, h1b, hX3]
        have hn24 : (n : ℤ) ^ 2 ≤ (n : ℤ) ^ 4 := by
          have hnsq : (1 : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith only [hnZ]
          nlinarith only [hnsq]
        have hmb12 : (M_B : ℤ) ≤ (M_B : ℤ) ^ 2 := by nlinarith only [hMBZ]
        have hn2 : (n : ℤ) ^ 2 * (M_B : ℤ) ≤ (n : ℤ) ^ 4 * (M_B : ℤ) ^ 2 :=
          mul_le_mul hn24 hmb12 (by positivity) (by positivity)
        have h2 : (n : ℤ) ^ 2 * (M_B : ℤ) * X ^ 2 ≤
            (n : ℤ) ^ 4 * (M_B : ℤ) ^ 2 * (XCap : ℤ) ^ 2 :=
          mul_le_mul hn2 hX2 (by positivity) (by positivity)
        have hnn : (0 : ℤ) ≤ (n : ℤ) * (M_A : ℤ) * (XCap : ℤ) ^ 2 := by positivity
        linarith only [hboot_eq, h1, h2, hnn]
      have hcap2 : ((n * (M_A + n ^ 3 * M_B ^ 2 + M_B) * X.toNat : ℕ) : ℤ) ≤ (bootCap : ℤ) := by
        have hX_cast : (X.toNat : ℤ) = X := Int.toNat_of_nonneg (by omega)
        have h1 : ((n * (M_A + n ^ 3 * M_B ^ 2 + M_B) * X.toNat : ℕ) : ℤ) =
            (n : ℤ) * ((M_A : ℤ) + (n : ℤ) ^ 3 * (M_B : ℤ) ^ 2 + (M_B : ℤ)) * X := by
          push_cast; rw [hX_cast]
        rw [h1]
        have hcoeff : (n : ℤ) * ((M_A : ℤ) + (n : ℤ) ^ 3 * (M_B : ℤ) ^ 2 + (M_B : ℤ)) ≤
            (n : ℤ) * ((M_A : ℤ) + (n : ℤ) ^ 3 * (M_B : ℤ) ^ 2 + 3 * (M_B : ℤ)) := by
          have : (0 : ℤ) ≤ (n : ℤ) * (M_B : ℤ) := by positivity
          linarith only [this]
        have hprod := mul_le_mul hcoeff hX_le2 (by omega) (by positivity)
        linarith only [hboot_eq, hprod]
      have htr1 := henselProg_traceBounded (A := A) (B₀ := B₀) hn hMB hx hB r hcap1 r (le_refl r)
      have htr2 := dpoProg_traceBounded hn hMB hX3 hBr_inv hA hB hBr_bd hXB hXA
        hH_exec.1 hH_exec.2.1 hH_exec.2.2.1 hH_exec.2.2.2 d
      exact traceBounded_append htr1 (traceBounded_mono hcap2 htr2)
    refine ⟨hDix_run, by rw [hDix_run]; exact hDixHoriz K hDix_bnd,
      dixonProg_matMuls x K, dixonProg_scalarOps n x K,
      dixonProg_traceBounded hn hx hinv hA hB K,
      hQuad_run, hQuad_iff, quadCertProg_matMuls x d, quadCertProg_scalarOps n x d,
      hBoot_iff, baseLiftSteps_le x T, hBoot_mm, hBoot_ops, hBoot_trace,
      bootCap_log_bound n M_A M_B x.toNat, ?_⟩
    intro hB₀ hxB hxA
    have hDpo_run : runProg A B B₀ (dpoProg x d) = dpoRemA x B B₀ A d :=
      (dpoProg_exec x A B B₀ rfl rfl rfl rfl d).2.2.2.2.1
    refine ⟨hDpo_run, by rw [hDpo_run]; exact dpo_cert_iff hn hx hdet hinv hA hB hxB hxA,
      dpoProg_matMuls x d, dpoProg_scalarOps n x d,
      dpoProg_traceBounded hn hMB hx hinv hA hB hB₀ hxB hxA rfl rfl rfl rfl d,
      entryCap_log_bound n M_A M_B x.toNat⟩

private lemma exists_left_inv_iff_isUnit_det {n : ℕ} (B : MatZ n) :
    (∃ Y : MatZ n, Y * B = 1) ↔ IsUnit B.det := by
  constructor
  · rintro ⟨Y, hYB⟩
    have hdet : Y.det * B.det = 1 := by
      rw [← Matrix.det_mul, hYB, Matrix.det_one]
    exact ⟨⟨B.det, Y.det, by rw [mul_comm]; exact hdet, hdet⟩, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨((u⁻¹ : ℤˣ) : ℤ) • B.adjugate, ?_⟩
    rw [smul_mul_assoc, Matrix.adjugate_mul, smul_smul, ← hu]
    have h1 : ((u⁻¹ : ℤˣ) : ℤ) * (u : ℤ) = 1 := by
      exact_mod_cast Units.inv_mul u
    rw [h1, one_smul]

private lemma clause3 (n : ℕ) (B B₀ : MatZ n) (x : ℤ)
    (_hn : 1 ≤ n) (hx : 3 ≤ x) (hdet : B.det ≠ 0) (hinv : MatModEq x (B * B₀) 1) :
    ((∃ k : ℕ, dixonRem x B B₀ 1 k = 0) ↔ IsUnit B.det) ∧
    (¬ IsUnit B.det → ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ dixonDigit x B B₀ 1 m ≠ 0) ∧
    (¬ IsUnit B.det → ∀ d : ℕ, dpoRemB x B B₀ d ≠ 0) ∧
    (∀ k : ℕ, (posDixonState x B B₀ (-B) k).1 = -B ∧
      ((posDixonState x B B₀ (-B) k).1 * B₀).map (fun z => z % x) = (x - 1) • (1 : MatZ n)) := by
  have hc2 := clause2 n 1 B B₀ x hx hdet hinv
  have h1 : (∃ k : ℕ, dixonRem x B B₀ 1 k = 0) ↔ IsUnit B.det := by
    rw [← hc2.2.2.2.1]
    unfold OMA.S_mo_360988_c3.IsIntegral
    rw [exists_congr fun _ => overRat_eq_mul_inv_iff hdet]
    exact exists_left_inv_iff_isUnit_det B
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro hnot k
    by_contra h
    push Not at h
    have hpart_const : ∀ t : ℕ, dixonPartial x B B₀ 1 (k + t) = dixonPartial x B B₀ 1 k := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [← add_assoc, dixonPart_succ, h (k + t) (Nat.le_add_right k t), smul_zero, add_zero, ih]
    set Y : MatZ n := dixonPartial x B B₀ 1 k
    have hYB : Y * B = 1 := by
      ext i j
      set d : ℤ := (1 : MatZ n) i j - (Y * B) i j
      have hdvd : ∀ t : ℕ, x ^ (k + t) ∣ d := by
        intro t
        have hinv_t := hc2.1 (k + t)
        rw [hpart_const t] at hinv_t
        have hij := congrFun (congrFun hinv_t i) j
        refine ⟨dixonRem x B B₀ 1 (k + t) i j, ?_⟩
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
        linarith
      have hd0 : d = 0 := by
        by_contra hne
        set t : ℕ := d.natAbs + 1
        have hle : x ^ (k + t) ≤ |d| := by
          have hdvd_abs : x ^ (k + t) ∣ |d| := by
            rcases abs_cases d with ⟨habs, _⟩ | ⟨habs, _⟩
            · rw [habs]; exact hdvd t
            · rw [habs]; exact dvd_neg.mpr (hdvd t)
          exact Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
        have hlt : ((k + t : ℕ) : ℤ) < x ^ (k + t) := nat_lt_pow_of_ge_three hx (k + t)
        have hd_eq : |d| = (d.natAbs : ℤ) := (Int.natCast_natAbs d).symm
        have hkt : (d.natAbs : ℤ) < ((k + t : ℕ) : ℤ) := by
          push_cast [t]
          omega
        omega
      have : (1 : MatZ n) i j - (Y * B) i j = 0 := hd0
      linarith
    exact hnot ((exists_left_inv_iff_isUnit_det B).mp ⟨Y, hYB⟩)
  · intro hnot d hzero
    have hinv_d := (dpo_invariant (A := 1) hx hinv d).1
    rw [hzero, smul_zero, add_zero] at hinv_d
    exact hnot ((exists_left_inv_iff_isUnit_det B).mp ⟨dpoGhostU x B B₀ d, hinv_d⟩)
  · have hC : ((-B) * B₀).map (fun z => z % x) = (x - 1) • (1 : MatZ n) := by
      have hmod : MatModEq x ((-B) * B₀) (-1) := by
        rw [Matrix.neg_mul]
        exact matModEq_neg hinv
      rw [map_emod_eq_of_matModEq hmod]
      ext i j
      simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul]
      split_ifs
      · have hshift : (-1 : ℤ) % x = (-1 + x) % x := (Int.add_emod_right (-1) x).symm
        rw [hshift, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      · simp
    have hrem : ∀ k : ℕ, (posDixonState x B B₀ (-B) k).1 = -B := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change (((posDixonState x B B₀ (-B) k).1 -
            ((posDixonState x B B₀ (-B) k).1 * B₀).map (fun z => z % x) * B).map
              (fun z => z / x)) = -B
        rw [ih, hC]
        have hsub : -B - ((x - 1) • (1 : MatZ n)) * B = x • (-B) := by
          ext i j
          simp only [Matrix.sub_apply, smul_mul_assoc, Matrix.one_mul, Matrix.neg_apply,
            Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hsub]
        exact map_ediv_smul (by omega) (-B)
    intro k
    exact ⟨hrem k, by rw [hrem k, hC]⟩

private lemma clause4 (n : ℕ) (hn : 1 ≤ n) :
    let B : MatZ n := (2 : ℤ) • (1 : MatZ n)
    let B₀ : MatZ n := (2 : ℤ) • (1 : MatZ n)
    let a₀_bal : MatZ n := B.map (balMod 3)
    let a₀_pos : MatZ n := B.map (fun z => z % 3)
    B.det ≠ 0 ∧ ¬ IsUnit B.det ∧ MatModEq 3 (B * B₀) 1 ∧
    dixonRem 3 B B₀ B 1 = 0 ∧ dixonPartial 3 B B₀ B 1 = 1 ∧
    dpoRemA 3 B B₀ B 1 = 0 ∧ (∀ d : ℕ, dpoRemB 3 B B₀ d ≠ 0) ∧
    ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ dixonDigit 3 B B₀ 1 m ≠ 0 ∧
      a₀_bal * dixonDigit 3 B B₀ 1 m ≠ 0 ∧ a₀_pos * dixonDigit 3 B B₀ 1 m ≠ 0 := by
  dsimp only
  set B : MatZ n := (2 : ℤ) • (1 : MatZ n)
  have hdet_eq : B.det = (2 : ℤ) ^ n := by
    change ((2 : ℤ) • (1 : MatZ n)).det = (2 : ℤ) ^ n
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hdet_ne : B.det ≠ 0 := by
    rw [hdet_eq]
    exact pow_ne_zero n (by decide)
  have hnot_unit : ¬ IsUnit B.det := by
    rw [hdet_eq, Int.isUnit_iff]
    have h2le : (2 : ℤ) ≤ (2 : ℤ) ^ n := by
      simpa using pow_le_pow_right₀ (a := (2 : ℤ)) (by omega) hn
    omega
  have hBB : B * B = (4 : ℤ) • (1 : MatZ n) := by
    change ((2 : ℤ) • (1 : MatZ n)) * ((2 : ℤ) • (1 : MatZ n)) = (4 : ℤ) • 1
    rw [smul_mul_assoc, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    norm_num
  have hinv : MatModEq 3 (B * B) 1 := by
    rw [hBB]
    intro i j
    refine ⟨(1 : MatZ n) i j, ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have hdig0 : dixonDigit 3 B B B 0 = 1 := by
    unfold dixonDigit
    change (B * B).map (balMod 3) = 1
    rw [hBB]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> decide
  have hrem1 : dixonRem 3 B B B 1 = 0 := by
    rw [dixonRem_succ, hdig0]
    change (B - 1 * B).map (fun z => z / 3) = 0
    rw [Matrix.one_mul, sub_self]
    ext i j
    simp
  have hpart1 : dixonPartial 3 B B B 1 = 1 := by
    rw [dixonPart_succ, hdig0]
    simp [dixonPartial, dixonState]
  have hdpoA1 : dpoRemA 3 B B B 1 = 0 := by
    change (B * (1 : MatZ n) - ((B * (1 : MatZ n)) * B).map (balMod 3) * B).map (fun z => z / 3) = 0
    simp only [Matrix.mul_one]
    have hE0 : (B * B).map (balMod 3) = 1 := hdig0
    rw [hE0, Matrix.one_mul, sub_self]
    ext i j
    simp
  have hc3 := clause3 n B B 3 hn (by omega) hdet_ne hinv
  have hdpoB_ne : ∀ d : ℕ, dpoRemB 3 B B d ≠ 0 := hc3.2.2.1 hnot_unit
  have ha_bal : B.map (balMod 3) = (-1 : ℤ) • (1 : MatZ n) := by
    ext i j
    simp only [B, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> decide
  have ha_pos : B.map (fun z => z % 3) = (2 : ℤ) • (1 : MatZ n) := by
    ext i j
    simp only [B, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> decide
  refine ⟨hdet_ne, hnot_unit, hinv, hrem1, hpart1, hdpoA1, hdpoB_ne, ?_⟩
  intro k
  obtain ⟨m, hkm, hdm⟩ := hc3.2.1 hnot_unit k
  refine ⟨m, hkm, hdm, ?_, ?_⟩
  · rw [ha_bal, smul_mul_assoc, Matrix.one_mul, neg_one_smul]
    intro hneg
    exact hdm (neg_eq_zero.mp hneg)
  · rw [ha_pos, smul_mul_assoc, Matrix.one_mul]
    intro h2
    apply hdm
    ext i j
    have hij := congrFun (congrFun h2 i) j
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij ⊢
    omega

end OMA.P_mo_360988_c3

theorem OMA.solution : type_of% @OMA.S_mo_360988_c3.main := by
  exact ⟨OMA.P_mo_360988_c3.clause1, OMA.P_mo_360988_c3.clause2,
    OMA.P_mo_360988_c3.clause3, OMA.P_mo_360988_c3.clause4⟩
