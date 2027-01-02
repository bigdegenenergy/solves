import OMAStatements.S_oeis_a034950_c2

open OMA.S_oeis_a034950_c2 Polynomial
open scoped BigOperators

private noncomputable def prodPart (N : ℕ) : ℤ[X] :=
  ∏ m ∈ Finset.Icc 1 N, (1 - X ^ (8 * m)) * (1 - X ^ (16 * m))

private noncomputable def sumPart (N : ℕ) : ℤ[X] :=
  ∑ m ∈ Finset.Icc 1 N, X ^ (2 * m ^ 2)

private theorem cutStep (N : ℕ) :
    Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private def agree (k : ℕ) (p q : ℤ[X]) : Prop :=
  ∀ i ≤ k, p.coeff i = q.coeff i

private theorem agree_mul {k : ℕ} {p q r s : ℤ[X]}
    (hp : agree k p q) (hr : agree k r s) : agree k (p * r) (q * s) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [hp _ (by omega), hr _ (by omega)]

private theorem high_pow {k e : ℕ} (h : k < e) : agree k (X ^ e : ℤ[X]) 0 := by
  intro i hi
  simp [coeff_X_pow, show e ≠ i by omega, show i ≠ e by omega]

private theorem factor_high {k e : ℕ} (h : k < e) :
    agree k (1 - X ^ e : ℤ[X]) 1 := by
  intro i hi
  rw [coeff_sub, high_pow h i hi, coeff_zero, sub_zero]

private theorem trunc_agree_step (k N : ℕ) (h8 : k < 8 * (N + 1))
    (hs : k < 2 * (N + 1) ^ 2) : agree k (trunc (N + 1)) (trunc N) := by
  have hn : N + 1 ∉ Finset.Icc 1 N := by simp
  have h16 : k < 16 * (N + 1) := by omega
  have hp : agree k (prodPart (N + 1)) (prodPart N) := by
    simp only [prodPart, cutStep, Finset.prod_insert hn]
    simpa only [one_mul, prodPart] using
      agree_mul (agree_mul (factor_high h8) (factor_high h16))
        (p := _) (q := _) (r := _) (s := _) (fun _ _ => rfl : agree k (prodPart N) (prodPart N))
  have ht : agree k (1 + 2 * sumPart (N + 1)) (1 + 2 * sumPart N) := by
    have hsum : agree k (sumPart (N + 1)) (sumPart N) := by
      intro i hi
      simp only [sumPart, cutStep, Finset.sum_insert hn, coeff_add]
      rw [high_pow hs i hi, coeff_zero, zero_add]
    intro i hi
    simp only [coeff_add]
    rw [agree_mul (fun _ _ => rfl : agree k (2 : ℤ[X]) 2) hsum i hi]
  exact agree_mul (agree_mul (fun _ _ => rfl : agree k (X : ℤ[X]) X) hp) ht

private theorem stable (n N : ℕ) (h : 2 * n + 1 ≤ N) :
    (trunc N).coeff (2 * n + 1) = a n := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N h ih =>
    have hs : 2 * n + 1 < 2 * (N + 1) ^ 2 := by nlinarith
    exact (trunc_agree_step _ N (by omega) hs _ le_rfl).trans ih

private theorem smallStable (N : ℕ) (h : 3 ≤ N) : agree 25 (trunc N) (trunc 3) := by
  induction N, h using Nat.le_induction with
  | base => intro i hi; rfl
  | succ N h ih =>
    have hs : 25 < 2 * (N + 1) ^ 2 := by nlinarith
    intro i hi
    exact (trunc_agree_step 25 N (by omega) hs i hi).trans (ih i hi)

private theorem smallA (n : ℕ) (hn : n < 13) : a n = (trunc 3).coeff (2 * n + 1) := by
  exact (stable n (max 3 (2 * n + 1)) (le_max_right _ _)).symm.trans
    (smallStable _ (le_max_left _ _) _ (by omega))

private theorem support_mul {A B : ℕ → Prop} {p q : ℤ[X]}
    (hp : ∀ i, ¬ A i → p.coeff i = 0) (hq : ∀ i, ¬ B i → q.coeff i = 0)
    {k : ℕ} (hk : ∀ i j, i + j = k → A i → B j → False) :
    (p * q).coeff k = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  by_cases hi : A x.1
  · rw [hq _ (fun hj => hk _ _ (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) hi hj), mul_zero]
  · rw [hp _ hi, zero_mul]

private theorem support_prod (N i : ℕ) (hi : i % 8 ≠ 0) : (prodPart N).coeff i = 0 := by
  unfold prodPart
  have hf (m e : ℕ) (he : e = 8 * m) (j : ℕ) (hj : j % 8 ≠ 0) :
      (1 - X ^ e : ℤ[X]).coeff j = 0 := by
    have h0 : j ≠ 0 := by omega
    have h1 : e ≠ j := by omega
    simp [coeff_sub, coeff_one, coeff_X_pow, h0, h1, Ne.symm h1]
  have hm {p q : ℤ[X]} (hp : ∀ j, j % 8 ≠ 0 → p.coeff j = 0)
      (hq : ∀ j, j % 8 ≠ 0 → q.coeff j = 0) :
      ∀ j, j % 8 ≠ 0 → (p * q).coeff j = 0 := by
    intro j hj
    exact support_mul hp hq (by omega)
  generalize Finset.Icc 1 N = S
  revert i
  induction S using Finset.induction_on with
  | empty =>
    intro i hi
    simp [coeff_one, show i ≠ 0 by omega]
  | insert m S hmS ih =>
    rw [Finset.prod_insert hmS]
    exact hm (hm (hf m _ rfl) (hf (2 * m) _ (by omega))) ih

private theorem support_theta (N i : ℕ) (hi : ¬ (i % 8 = 0 ∨ i % 8 = 2)) :
    (1 + 2 * sumPart N).coeff i = 0 := by
  rw [coeff_add]
  have h0 : i ≠ 0 := by omega
  simp only [coeff_one, if_neg h0, zero_add]
  have hsum : (sumPart N).coeff i = 0 := by
    rw [sumPart, finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro m _
    have hm : (2 * m ^ 2) % 8 = 0 ∨ (2 * m ^ 2) % 8 = 2 := by
      have he : 2 * m ^ 2 =
          8 * ((m / 2) * (m / 2) + (m / 2) * (m % 2)) + 2 * (m % 2) ^ 2 := by
        have heq : m = 2 * (m / 2) + m % 2 := by omega
        conv_lhs => rw [heq]
        ring
      rw [he]
      have hr : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hr with hr | hr <;> rw [hr] <;> norm_num <;> omega
    have hne : 2 * m ^ 2 ≠ i := by omega
    simp [coeff_X_pow, hne, Ne.symm hne]
  rw [show (2 : ℤ[X]) = C (2 : ℤ) by norm_num, coeff_C_mul, hsum, mul_zero]

private theorem vanish (N i : ℕ) (hi : i % 8 = 5 ∨ i % 8 = 7) :
    (trunc N).coeff i = 0 := by
  change ((X * prodPart N) * (1 + 2 * sumPart N)).coeff i = 0
  apply support_mul (A := fun j => j % 8 = 1) (B := fun j => j % 8 = 0 ∨ j % 8 = 2)
  · intro j hj
    apply support_mul (A := fun l => l = 1) (B := fun l => l % 8 = 0)
    · intro l hl
      simp [coeff_X, hl, Ne.symm hl]
    · exact support_prod N
    · omega
  · exact support_theta N
  · omega

private theorem expansion : trunc 3 =
      X
       + C (2 : ℤ) * X ^ 3 + X ^ 9 - C (2 : ℤ) * X ^ 11 - C (4 : ℤ) * X ^ 17
       - C (2 : ℤ) * X ^ 19 - C (3 : ℤ) * X ^ 25 + C (3 : ℤ) * X ^ 33 - C (2 : ℤ) * X ^ 35
       + C (4 : ℤ) * X ^ 41 + C (6 : ℤ) * X ^ 43 + C (3 : ℤ) * X ^ 49 - C (3 : ℤ) * X ^ 57
       + C (2 : ℤ) * X ^ 59 - X ^ 65 - C (6 : ℤ) * X ^ 75 - C (3 : ℤ) * X ^ 81
       + C (4 : ℤ) * X ^ 83 + X ^ 89 - C (6 : ℤ) * X ^ 91 - C (3 : ℤ) * X ^ 97
       + C (2 : ℤ) * X ^ 107 + C (5 : ℤ) * X ^ 113 + C (3 : ℤ) * X ^ 121 + C (6 : ℤ) * X ^ 123
       - C (2 : ℤ) * X ^ 131 - C (5 : ℤ) * X ^ 137 - X ^ 145 - C (2 : ℤ) * X ^ 147
       + C (2 : ℤ) * X ^ 153 - C (2 : ℤ) * X ^ 155 + C (2 : ℤ) * X ^ 163 := by
  have hc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  norm_num [trunc, hc, Finset.prod_insert, Finset.sum_insert] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a034950_c2.main := by
  refine ⟨stable, ?_, ?_⟩
  · norm_num [List.range_succ, smallA, expansion, coeff_add, coeff_sub, coeff_X,
      coeff_C_mul, coeff_X_pow]
  · intro n
    exact ⟨vanish _ _ (Or.inl (by omega)), vanish _ _ (Or.inr (by omega))⟩
