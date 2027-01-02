import OMAStatements.S_mo_121302_c3

open OMA.S_mo_121302_c3

/-!
Proof of `OMA.S_mo_121302_c3.main`.
The general variation-of-parameters identity and the Chebyshev energy lemmas
(`energy`, `energy_proj`, `energy_step`) are adapted from `mo-121302-c2`.
-/

namespace OMA.P_mo_121302_c3

noncomputable section

/-! Section 1: Chebyshev energy and continuity -/

def energy (x a b : ℝ) : ℝ := a ^ 2 + b ^ 2 - 2 * x * a * b

lemma energy_le_add_sq (x a b : ℝ) (hx : |x| ≤ 1) :
    energy x a b ≤ (|a| + |b|) ^ 2 := by
  have h1 : -(x * a * b) ≤ |a| * |b| := by
    have hxa : |x * a * b| ≤ |a| * |b| := by
      rw [abs_mul, abs_mul]
      calc |x| * |a| * |b| ≤ 1 * |a| * |b| := by gcongr
        _ = |a| * |b| := by ring
    exact (neg_le_abs _).trans hxa
  unfold energy
  nlinarith [sq_abs a, sq_abs b]

lemma energy_proj (x a b L : ℝ) (hx : |x| ≤ 1) (hl : 0 ≤ L)
    (he : energy x a b ≤ L ^ 2) : |a - x * b| ≤ L := by
  have hh : 0 ≤ 1 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  unfold energy at he
  nlinarith only [hl, he, mul_nonneg hh (sq_nonneg b), sq_abs (a - x * b)]

lemma energy_abs_le (x a b L : ℝ) (hx : |x| ≤ 1) (hl : 0 ≤ L)
    (he : energy x a b ≤ L ^ 2) : |a| ≤ |b| + L := by
  have hp := energy_proj x a b L hx hl he
  have hm : |x * b| ≤ |b| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right hx (abs_nonneg b)
  have ht := abs_add_le (a - x * b) (x * b)
  rw [sub_add_cancel] at ht
  linarith

lemma energy_interior (x a b L : ℝ) (hx : |x| < 1) (hl : 0 ≤ L)
    (he : energy x a b ≤ L ^ 2) :
    |a| ≤ L / Real.sqrt (1 - x ^ 2) ∧ |b| ≤ L / Real.sqrt (1 - x ^ 2) := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have hspos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hpos.le
  unfold energy at he
  have hb2 : (Real.sqrt (1 - x ^ 2) * |b|) ^ 2 ≤ L ^ 2 := by
    calc (Real.sqrt (1 - x ^ 2) * |b|) ^ 2
        = (1 - x ^ 2) * b ^ 2 := by rw [mul_pow, hsq, sq_abs]
      _ ≤ (a - x * b) ^ 2 + (1 - x ^ 2) * b ^ 2 := by nlinarith [sq_nonneg (a - x * b)]
      _ = a ^ 2 + b ^ 2 - 2 * x * a * b := by ring
      _ ≤ L ^ 2 := he
  have ha2 : (Real.sqrt (1 - x ^ 2) * |a|) ^ 2 ≤ L ^ 2 := by
    calc (Real.sqrt (1 - x ^ 2) * |a|) ^ 2
        = (1 - x ^ 2) * a ^ 2 := by rw [mul_pow, hsq, sq_abs]
      _ ≤ (b - x * a) ^ 2 + (1 - x ^ 2) * a ^ 2 := by nlinarith [sq_nonneg (b - x * a)]
      _ = a ^ 2 + b ^ 2 - 2 * x * a * b := by ring
      _ ≤ L ^ 2 := he
  have hb : Real.sqrt (1 - x ^ 2) * |b| ≤ L := by
    nlinarith [mul_nonneg hspos.le (abs_nonneg b)]
  have ha : Real.sqrt (1 - x ^ 2) * |a| ≤ L := by
    nlinarith [mul_nonneg hspos.le (abs_nonneg a)]
  exact ⟨(le_div_iff₀ hspos).mpr (by linarith), (le_div_iff₀ hspos).mpr (by linarith)⟩

lemma energy_step (x a b L r R : ℝ) (hx : |x| ≤ 1) (hl : 0 ≤ L)
    (he : energy x a b ≤ L ^ 2) (hr : |r| ≤ R) :
    energy x (2 * x * a - b + r) a ≤ (L + R) ^ 2 := by
  have hp := energy_proj x b a L hx hl (by unfold energy at *; linarith)
  have hc : r * (x * a - b) ≤ R * L := (le_abs_self (r * (x * a - b))).trans (by
    rw [abs_mul, abs_sub_comm (x * a)]
    exact mul_le_mul hr hp (abs_nonneg _) ((abs_nonneg _).trans hr))
  have hs := sq_le_sq.mpr (hr.trans (le_abs_self R))
  unfold energy at *
  nlinarith only [he, hc, hs]

lemma cont_recSeq (A B C : ℕ → ℝ) (g₀ g₁ a₁ : ℝ) (n : ℕ) :
    Continuous (fun x => recSeq A B C g₀ g₁ a₁ x n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [recSeq]; exact continuous_const
  | one => simp only [recSeq]; fun_prop
  | more k h₀ h₁ =>
    simp only [recSeq]
    exact (((continuous_const.add (continuous_const.mul continuous_id)).mul h₁).add
      (continuous_const.mul h₀))

/-! Section 2: Elementary telescoping and product bounds -/

lemma sum_inv_mul_succ_le (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤ 1 := by
  have h : ∑ j ∈ Finset.range n, (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
      1 - 1 / ((n : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      push_cast
      field_simp
      ring
  rw [h]
  have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

lemma sum_inv_sq_from_le (K n : ℕ) :
    ∑ j ∈ Finset.Ico K n, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 ≤ 1 / ((K : ℝ) + 1) := by
  by_cases hKn : K ≤ n
  · have hle : ∑ j ∈ Finset.Ico K n, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 ≤
        ∑ j ∈ Finset.Ico K n, (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
      apply Finset.sum_le_sum
      intro j _
      have h1 : (0 : ℝ) < ((j : ℝ) + 1) * ((j : ℝ) + 2) := by positivity
      have h2 : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ ((j : ℝ) + 2) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le h1 h2
    have htel : ∑ j ∈ Finset.Ico K n, (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
        1 / ((K : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKn
      clear hle hKn
      induction d with
      | zero => simp
      | succ m ih =>
        rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
        have h1 : (0 : ℝ) < ((K + m : ℕ) : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < ((K + m : ℕ) : ℝ) + 2 := by positivity
        push_cast at h1 h2 ⊢
        field_simp
        ring
    have hnonneg : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · rw [Finset.Ico_eq_empty (by omega)]
    simp only [Finset.sum_empty]
    positivity

lemma prod_one_add_le_exp {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, (1 + f i) ≤ Real.exp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h1 : 1 + f a ≤ Real.exp (f a) := by linarith [Real.add_one_le_exp (f a)]
    have h2 : ∏ i ∈ s, (1 + f i) ≤ Real.exp (∑ i ∈ s, f i) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h3 : 0 ≤ ∏ i ∈ s, (1 + f i) :=
      Finset.prod_nonneg (fun i hi => by linarith [hf i (Finset.mem_insert_of_mem hi)])
    exact mul_le_mul h1 h2 h3 (Real.exp_pos _).le

/-! Section 3: Orthonormal rescaling of standard Jacobi polynomials -/

lemma jacobiDen_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    0 < jacobiDen α β k := by
  unfold jacobiDen
  have h1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have h2 : (0 : ℝ) < (k : ℝ) + α + β + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h3 : (0 : ℝ) < 2 * (k : ℝ) + α + β + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  positivity

lemma jacobiB_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    0 < jacobiB α β k := by
  unfold jacobiB
  have hd := jacobiDen_pos hα hβ k
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : (0 : ℝ) < 2 * (k : ℝ) + α + β + 3 := by linarith
  have h2 : (0 : ℝ) < 2 * (k : ℝ) + α + β + 4 := by linarith
  have h3 : (0 : ℝ) < 2 * (k : ℝ) + α + β + 2 := by linarith
  positivity

lemma jacobiC_neg {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    jacobiC α β k < 0 := by
  unfold jacobiC
  have hd := jacobiDen_pos hα hβ k
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : (0 : ℝ) < (k : ℝ) + 1 + α := by linarith
  have h2 : (0 : ℝ) < (k : ℝ) + 1 + β := by linarith
  have h3 : (0 : ℝ) < 2 * (k : ℝ) + α + β + 4 := by linarith
  have hnum : -2 * ((k : ℝ) + 1 + α) * ((k : ℝ) + 1 + β) * (2 * (k : ℝ) + α + β + 4) < 0 := by
    nlinarith [mul_pos (mul_pos h1 h2) h3]
  exact div_neg_of_neg_of_pos hnum hd

def cSq (α β : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    (1 + α) * (1 + β) / (2 * ((n : ℝ) + 1) + α + β + 1) *
      ∏ j ∈ Finset.range n,
        (((j : ℝ) + 2 + α) * ((j : ℝ) + 2 + β)) /
          (((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β))

def cScale (α β : ℝ) (n : ℕ) : ℝ := Real.sqrt (cSq α β n)

lemma cSq_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < cSq α β n := by
  cases n with
  | zero => simp [cSq]
  | succ m =>
    unfold cSq
    have h1 : 0 < 1 + α := by linarith
    have h2 : 0 < 1 + β := by linarith
    have h3 : 0 < 2 * ((m : ℝ) + 1) + α + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hprod : 0 < ∏ j ∈ Finset.range m,
        (((j : ℝ) + 2 + α) * ((j : ℝ) + 2 + β)) /
          (((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β)) := by
      apply Finset.prod_pos
      intro j _
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have ha : 0 < (j : ℝ) + 2 + α := by linarith
      have hb : 0 < (j : ℝ) + 2 + β := by linarith
      have hc : 0 < (j : ℝ) + 2 := by linarith
      have hd : 0 < (j : ℝ) + 2 + α + β := by linarith
      positivity
    positivity

lemma cScale_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < cScale α β n := Real.sqrt_pos.mpr (cSq_pos hα hβ n)

lemma cScale_zero (α β : ℝ) : cScale α β 0 = 1 := by simp [cScale, cSq]

lemma cScale_le_inv_sqrt {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, cScale α β n ≤ C / Real.sqrt ((n : ℝ) + 1) := by
  let s : ℝ := min 1 (α + β + 2)
  have hs : 0 < s := lt_min zero_lt_one (by linarith)
  have hprod_le : ∀ m : ℕ,
      ∏ j ∈ Finset.range m,
        (((j : ℝ) + 2 + α) * ((j : ℝ) + 2 + β)) /
          (((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β)) ≤
      Real.exp (|α * β| / s) := by
    intro m
    have hstep : ∀ j ∈ Finset.range m,
        (((j : ℝ) + 2 + α) * ((j : ℝ) + 2 + β)) /
          (((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β)) ≤
        1 + (|α * β| / s) * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
      intro j _
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hd1 : 0 < (j : ℝ) + 2 := by linarith
      have hd2 : 0 < (j : ℝ) + 2 + α + β := by linarith
      have hd : 0 < ((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β) := mul_pos hd1 hd2
      have hrewrite :
          (((j : ℝ) + 2 + α) * ((j : ℝ) + 2 + β)) /
            (((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β)) =
          1 + (α * β) / (((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β)) := by
        field_simp
        ring
      rw [hrewrite]
      have hjs : s * ((j : ℝ) + 1) ≤ (j : ℝ) + 2 + α + β := by
        have hs1 : s ≤ 1 := min_le_left _ _
        have hs2 : s ≤ α + β + 2 := min_le_right _ _
        nlinarith
      have hden : s * (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤
          ((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β) := by nlinarith
      have hdiv : |α * β| / (((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β)) ≤
          |α * β| / (s * (((j : ℝ) + 1) * ((j : ℝ) + 2))) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
      have h1 : α * β / (((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β)) ≤
          |α * β| / (((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β)) :=
        div_le_div_of_nonneg_right (le_abs_self _) hd.le
      calc 1 + α * β / (((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β))
          ≤ 1 + |α * β| / (s * (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by linarith
        _ = 1 + (|α * β| / s) * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by field_simp
    calc ∏ j ∈ Finset.range m,
          (((j : ℝ) + 2 + α) * ((j : ℝ) + 2 + β)) /
            (((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β))
        ≤ ∏ j ∈ Finset.range m,
          (1 + (|α * β| / s) * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)))) := by
            apply Finset.prod_le_prod
            · intro j _
              have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
              have ha : 0 < (j : ℝ) + 2 + α := by linarith
              have hb : 0 < (j : ℝ) + 2 + β := by linarith
              have hd : 0 < ((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β) := by
                apply mul_pos <;> linarith
              positivity
            · exact hstep
      _ ≤ Real.exp (∑ j ∈ Finset.range m,
            (|α * β| / s) * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)))) :=
            prod_one_add_le_exp _ _ (fun j _ => by positivity)
      _ ≤ Real.exp (|α * β| / s) := by
            apply Real.exp_le_exp.mpr
            rw [← Finset.mul_sum]
            calc (|α * β| / s) * ∑ j ∈ Finset.range m,
                  (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2))
                ≤ (|α * β| / s) * 1 := by
                  gcongr
                  exact sum_inv_mul_succ_le m
              _ = |α * β| / s := by ring
  let M : ℝ := max 1 ((1 + α) * (1 + β) * Real.exp (|α * β| / s) / min 1 ((α + β + 3) / 2))
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Real.sqrt M, Real.sqrt_pos.mpr hMpos, fun n => ?_⟩
  cases n with
  | zero =>
    rw [cScale_zero]
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, div_one]
    exact Real.one_le_sqrt.mpr (le_max_left _ _)
  | succ m =>
    have hden_lb : min 1 ((α + β + 3) / 2) * ((m : ℝ) + 2) ≤
        2 * ((m : ℝ) + 1) + α + β + 1 := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : min 1 ((α + β + 3) / 2) ≤ 1 := min_le_left _ _
      have h2 : min 1 ((α + β + 3) / 2) ≤ (α + β + 3) / 2 := min_le_right _ _
      nlinarith
    have hmin_pos : 0 < min 1 ((α + β + 3) / 2) := lt_min zero_lt_one (by linarith)
    have hcsq : cSq α β (m + 1) ≤ M / ((m : ℝ) + 2) := by
      unfold cSq
      have h1 : 0 < (1 + α) * (1 + β) := mul_pos (by linarith) (by linarith)
      have h2 : 0 < 2 * ((m : ℝ) + 1) + α + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hdiv : (1 + α) * (1 + β) / (2 * ((m : ℝ) + 1) + α + β + 1) ≤
          (1 + α) * (1 + β) / (min 1 ((α + β + 3) / 2) * ((m : ℝ) + 2)) :=
        div_le_div_of_nonneg_left h1.le (by positivity) hden_lb
      calc (1 + α) * (1 + β) / (2 * ((m : ℝ) + 1) + α + β + 1) *
            ∏ j ∈ Finset.range m,
              (((j : ℝ) + 2 + α) * ((j : ℝ) + 2 + β)) /
                (((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β))
          ≤ ((1 + α) * (1 + β) / (min 1 ((α + β + 3) / 2) * ((m : ℝ) + 2))) *
              Real.exp (|α * β| / s) := by
            apply mul_le_mul hdiv (hprod_le m)
            · apply Finset.prod_nonneg
              intro j _
              have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
              have ha : 0 < (j : ℝ) + 2 + α := by linarith
              have hb : 0 < (j : ℝ) + 2 + β := by linarith
              have hd : 0 < ((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β) := by
                apply mul_pos <;> linarith
              positivity
            · positivity
        _ = ((1 + α) * (1 + β) * Real.exp (|α * β| / s) / min 1 ((α + β + 3) / 2)) /
              ((m : ℝ) + 2) := by field_simp
        _ ≤ M / ((m : ℝ) + 2) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    unfold cScale
    push_cast
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring, ← Real.sqrt_div hMpos.le]
    exact Real.sqrt_le_sqrt hcsq

def orthoA (α β : ℝ) (k : ℕ) : ℝ :=
  jacobiA α β k * (cScale α β (k + 1) / cScale α β (k + 2))

def orthoB (α β : ℝ) (k : ℕ) : ℝ :=
  jacobiB α β k * (cScale α β (k + 1) / cScale α β (k + 2))

def orthoC (α β : ℝ) (k : ℕ) : ℝ :=
  jacobiC α β k * (cScale α β k / cScale α β (k + 2))

def orthoP (α β x : ℝ) : ℕ → ℝ :=
  recSeq (orthoA α β) (orthoB α β) (orthoC α β)
    1 (((α + β + 2) / 2) / cScale α β 1) (((α - β) / 2) / cScale α β 1) x

lemma recSeq_rescale {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (A' B' C' : ℕ → ℝ) (g₀ g₁ a₁ x : ℝ) (n : ℕ) :
    recSeq A' B' C' g₀ g₁ a₁ x n =
      cScale α β n *
        recSeq (fun k => A' k * (cScale α β (k + 1) / cScale α β (k + 2)))
               (fun k => B' k * (cScale α β (k + 1) / cScale α β (k + 2)))
               (fun k => C' k * (cScale α β k / cScale α β (k + 2)))
               g₀ (g₁ / cScale α β 1) (a₁ / cScale α β 1) x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [recSeq, cScale_zero]
  | one =>
    simp only [recSeq]
    have hc1 : cScale α β 1 ≠ 0 := (cScale_pos hα hβ 1).ne'
    field_simp
  | more k h₀ h₁ =>
    simp only [recSeq]
    rw [h₀, h₁]
    have hc2 : cScale α β (k + 2) ≠ 0 := (cScale_pos hα hβ (k + 2)).ne'
    field_simp

lemma jacobiP_eq_cScale_mul_orthoP {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (x : ℝ) (n : ℕ) :
    jacobiP α β x n = cScale α β n * orthoP α β x n := by
  unfold jacobiP orthoP orthoA orthoB orthoC
  exact recSeq_rescale hα hβ (jacobiA α β) (jacobiB α β) (jacobiC α β)
    1 ((α + β + 2) / 2) ((α - β) / 2) x n

/-! Section 4: Explicit formulas and asymptotics for `orthoA, orthoB, orthoC` -/

def jacobiOffSq (α β : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 4 * (1 + α) * (1 + β) / ((α + β + 2) ^ 2 * (α + β + 3))
  | m + 2 =>
    let r : ℝ := (m : ℝ) + 2
    4 * r * (r + α) * (r + β) * (r + α + β) /
      ((2 * r + α + β) ^ 2 * (2 * r + α + β + 1) * (2 * r + α + β - 1))

def jacobiOff (α β : ℝ) (m : ℕ) : ℝ := Real.sqrt (jacobiOffSq α β m)

lemma jacobiOffSq_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m : ℕ) :
    0 < jacobiOffSq α β (m + 1) := by
  cases m with
  | zero =>
    unfold jacobiOffSq
    have h1 : 0 < 1 + α := by linarith
    have h2 : 0 < 1 + β := by linarith
    have h3 : 0 < α + β + 2 := by linarith
    have h4 : 0 < α + β + 3 := by linarith
    positivity
  | succ k =>
    unfold jacobiOffSq
    dsimp only
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : 0 < (k : ℝ) + 2 := by linarith
    have h2 : 0 < (k : ℝ) + 2 + α := by linarith
    have h3 : 0 < (k : ℝ) + 2 + β := by linarith
    have h4 : 0 < (k : ℝ) + 2 + α + β := by linarith
    have h5 : 0 < 2 * ((k : ℝ) + 2) + α + β := by linarith
    have h6 : 0 < 2 * ((k : ℝ) + 2) + α + β + 1 := by linarith
    have h7 : 0 < 2 * ((k : ℝ) + 2) + α + β - 1 := by linarith
    positivity

lemma jacobiOff_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m : ℕ) :
    0 < jacobiOff α β (m + 1) := Real.sqrt_pos.mpr (jacobiOffSq_pos hα hβ m)

lemma cSq_succ_div_cSq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    cSq α β (k + 1) / cSq α β (k + 2) =
      (2 * (k : ℝ) + α + β + 5) / (2 * (k : ℝ) + α + β + 3) *
        ((((k : ℝ) + 2) * ((k : ℝ) + 2 + α + β)) /
          (((k : ℝ) + 2 + α) * ((k : ℝ) + 2 + β))) := by
  simp only [cSq, Finset.prod_range_succ]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1a : 1 + α ≠ 0 := by linarith
  have h1b : 1 + β ≠ 0 := by linarith
  have h1 : (1 + α) * (1 + β) ≠ 0 := mul_ne_zero h1a h1b
  have h2 : 2 * (k : ℝ) + α + β + 3 ≠ 0 := by linarith
  have h3 : 2 * (k : ℝ) + α + β + 5 ≠ 0 := by linarith
  have h4 : ((k : ℝ) + 2 + α) ≠ 0 := by linarith
  have h5 : ((k : ℝ) + 2 + β) ≠ 0 := by linarith
  have h6 : ((k : ℝ) + 2) ≠ 0 := by linarith
  have h7 : ((k : ℝ) + 2 + α + β) ≠ 0 := by linarith
  have hprod : ∏ j ∈ Finset.range k,
      (((j : ℝ) + 2 + α) * ((j : ℝ) + 2 + β)) /
        (((j : ℝ) + 2) * ((j : ℝ) + 2 + α + β)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have ha : (j : ℝ) + 2 + α ≠ 0 := by linarith
    have hb : (j : ℝ) + 2 + β ≠ 0 := by linarith
    have hc : (j : ℝ) + 2 ≠ 0 := by linarith
    have hd : (j : ℝ) + 2 + α + β ≠ 0 := by linarith
    exact div_ne_zero (mul_ne_zero ha hb) (mul_ne_zero hc hd)
  push_cast
  rw [show 2 * ((k : ℝ) + 1) + α + β + 1 = 2 * (k : ℝ) + α + β + 3 by ring,
    show 2 * ((k : ℝ) + 1 + 1) + α + β + 1 = 2 * (k : ℝ) + α + β + 5 by ring]
  field_simp <;> ring

lemma orthoB_eq_inv_off {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    orthoB α β k = 1 / jacobiOff α β (k + 2) := by
  have hposL : 0 < orthoB α β k :=
    mul_pos (jacobiB_pos hα hβ k) (div_pos (cScale_pos hα hβ (k + 1)) (cScale_pos hα hβ (k + 2)))
  have hposR : 0 < 1 / jacobiOff α β (k + 2) := one_div_pos.mpr (jacobiOff_pos hα hβ (k + 1))
  have hsq : (orthoB α β k) ^ 2 = (1 / jacobiOff α β (k + 2)) ^ 2 := by
    unfold orthoB cScale jacobiOff
    rw [mul_pow, div_pow, Real.sq_sqrt (cSq_pos hα hβ (k + 1)).le,
      Real.sq_sqrt (cSq_pos hα hβ (k + 2)).le,
      one_div, inv_pow, Real.sq_sqrt (jacobiOffSq_pos hα hβ (k + 1)).le,
      cSq_succ_div_cSq hα hβ k]
    unfold jacobiB jacobiDen jacobiOffSq
    dsimp only
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (k : ℝ) + 2 ≠ 0 := by linarith
    have h2 : (k : ℝ) + α + β + 2 ≠ 0 := by linarith
    have h3 : 2 * (k : ℝ) + α + β + 2 ≠ 0 := by linarith
    have h4 : 2 * (k : ℝ) + α + β + 3 ≠ 0 := by linarith
    have h5 : 2 * (k : ℝ) + α + β + 4 ≠ 0 := by linarith
    have h6 : 2 * (k : ℝ) + α + β + 5 ≠ 0 := by linarith
    have h7 : (k : ℝ) + 2 + α ≠ 0 := by linarith
    have h8 : (k : ℝ) + 2 + β ≠ 0 := by linarith
    have h9 : (k : ℝ) + 2 + α + β ≠ 0 := by linarith
    have h10 : 2 * ((k : ℝ) + 2) + α + β ≠ 0 := by linarith
    have h11 : 2 * ((k : ℝ) + 2) + α + β + 1 ≠ 0 := by linarith
    have h12 : 2 * ((k : ℝ) + 2) + α + β - 1 ≠ 0 := by linarith
    field_simp
    ring
  nlinarith

lemma orthoA_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    orthoA α β k =
      ((α ^ 2 - β ^ 2) / ((2 * (k : ℝ) + α + β + 2) * (2 * (k : ℝ) + α + β + 4))) *
        orthoB α β k := by
  unfold orthoA orthoB jacobiA jacobiB
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : 2 * (k : ℝ) + α + β + 2 ≠ 0 := by linarith
  have h2 : 2 * (k : ℝ) + α + β + 4 ≠ 0 := by linarith
  have h3 : 2 * (k : ℝ) + α + β + 3 ≠ 0 := by linarith
  have hd : jacobiDen α β k ≠ 0 := (jacobiDen_pos hα hβ k).ne'
  field_simp

lemma orthoC_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    orthoC α β k = -(jacobiOff α β (k + 1) / jacobiOff α β (k + 2)) := by
  have hnegL : orthoC α β k < 0 :=
    mul_neg_of_neg_of_pos (jacobiC_neg hα hβ k)
      (div_pos (cScale_pos hα hβ k) (cScale_pos hα hβ (k + 2)))
  have hnegR : -(jacobiOff α β (k + 1) / jacobiOff α β (k + 2)) < 0 :=
    neg_neg_of_pos (div_pos (jacobiOff_pos hα hβ k) (jacobiOff_pos hα hβ (k + 1)))
  have hsq : (orthoC α β k) ^ 2 = (jacobiOff α β (k + 1) / jacobiOff α β (k + 2)) ^ 2 := by
    unfold orthoC cScale jacobiOff
    rw [mul_pow, div_pow, div_pow,
      Real.sq_sqrt (cSq_pos hα hβ k).le, Real.sq_sqrt (cSq_pos hα hβ (k + 2)).le,
      Real.sq_sqrt (jacobiOffSq_pos hα hβ k).le, Real.sq_sqrt (jacobiOffSq_pos hα hβ (k + 1)).le]
    have hsplit : cSq α β k / cSq α β (k + 2) =
        (cSq α β k / cSq α β (k + 1)) * (cSq α β (k + 1) / cSq α β (k + 2)) := by
      have hne : cSq α β (k + 1) ≠ 0 := (cSq_pos hα hβ (k + 1)).ne'
      field_simp
    rw [hsplit, cSq_succ_div_cSq hα hβ k]
    cases k with
    | zero =>
      have hc01 : cSq α β 0 / cSq α β 1 = (α + β + 3) / ((1 + α) * (1 + β)) := by
        unfold cSq
        have h1 : (1 + α) * (1 + β) ≠ 0 := by nlinarith
        have h2 : α + β + 3 ≠ 0 := by linarith
        simp only [Nat.cast_zero, zero_add, Finset.range_zero, Finset.prod_empty, mul_one]
        field_simp
        ring
      rw [hc01]
      unfold jacobiC jacobiDen jacobiOffSq
      dsimp only
      have h1 : (1 + α) ≠ 0 := by linarith
      have h2 : (1 + β) ≠ 0 := by linarith
      have h3 : α + β + 2 ≠ 0 := by linarith
      have h4 : α + β + 3 ≠ 0 := by linarith
      have h5 : α + β + 4 ≠ 0 := by linarith
      have h6 : α + β + 5 ≠ 0 := by linarith
      have h7 : 2 + α ≠ 0 := by linarith
      have h8 : 2 + β ≠ 0 := by linarith
      have h9 : 2 + α + β ≠ 0 := by linarith
      have h10 : 4 + α + β ≠ 0 := by linarith
      have h11 : 5 + α + β ≠ 0 := by linarith
      have h12 : 3 + α + β ≠ 0 := by linarith
      simp only [Nat.cast_zero, zero_add, mul_zero]
      rw [show (2 : ℝ) * 2 + α + β = 4 + α + β by ring,
        show 4 + α + β + 1 = 5 + α + β by ring,
        show 4 + α + β - 1 = 3 + α + β by ring]
      field_simp
      ring
    | succ m =>
      rw [cSq_succ_div_cSq hα hβ m]
      unfold jacobiC jacobiDen jacobiOffSq
      dsimp only
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast
      have h1 : (m : ℝ) + 2 ≠ 0 := by linarith
      have h2 : (m : ℝ) + 3 ≠ 0 := by linarith
      have h3 : (m : ℝ) + 2 + α ≠ 0 := by linarith
      have h4 : (m : ℝ) + 2 + β ≠ 0 := by linarith
      have h5 : (m : ℝ) + 3 + α ≠ 0 := by linarith
      have h6 : (m : ℝ) + 3 + β ≠ 0 := by linarith
      have h7 : (m : ℝ) + 2 + α + β ≠ 0 := by linarith
      have h8 : (m : ℝ) + 3 + α + β ≠ 0 := by linarith
      have h9 : 2 * (m : ℝ) + α + β + 3 ≠ 0 := by linarith
      have h10 : 2 * (m : ℝ) + α + β + 4 ≠ 0 := by linarith
      have h11 : 2 * (m : ℝ) + α + β + 5 ≠ 0 := by linarith
      have h12 : 2 * (m : ℝ) + α + β + 6 ≠ 0 := by linarith
      have h13 : 2 * (m : ℝ) + α + β + 7 ≠ 0 := by linarith
      have h14 : (m : ℝ) + 1 + 2 ≠ 0 := by linarith
      have h15 : (m : ℝ) + 1 + α + β + 2 ≠ 0 := by linarith
      have h16 : 2 * ((m : ℝ) + 1) + α + β + 2 ≠ 0 := by linarith
      have h17 : 2 * ((m : ℝ) + 1) + α + β + 3 ≠ 0 := by linarith
      have h18 : 2 * ((m : ℝ) + 1) + α + β + 5 ≠ 0 := by linarith
      have h19 : (m : ℝ) + 1 + 2 + α ≠ 0 := by linarith
      have h20 : (m : ℝ) + 1 + 2 + β ≠ 0 := by linarith
      have h21 : (m : ℝ) + 1 + 2 + α + β ≠ 0 := by linarith
      have h22 : 2 * ((m : ℝ) + 1 + 2) + α + β ≠ 0 := by linarith
      have h23 : 2 * ((m : ℝ) + 1 + 2) + α + β + 1 ≠ 0 := by linarith
      have h24 : 2 * ((m : ℝ) + 1 + 2) + α + β - 1 ≠ 0 := by linarith
      have h25 : 2 * ((m : ℝ) + 2) + α + β ≠ 0 := by linarith
      have h26 : 2 * ((m : ℝ) + 2) + α + β + 1 ≠ 0 := by linarith
      have h27 : 2 * ((m : ℝ) + 2) + α + β - 1 ≠ 0 := by linarith
      field_simp
      ring
  nlinarith

lemma one_sub_four_jacobiOffSq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    let u : ℝ := 2 * ((k : ℝ) + 2) + α + β
    1 - 4 * jacobiOffSq α β (k + 2) =
      ((2 * α ^ 2 + 2 * β ^ 2 - 1) * u ^ 2 - (α ^ 2 - β ^ 2) ^ 2) /
        (u ^ 2 * (u ^ 2 - 1)) := by
  intro u
  unfold jacobiOffSq
  dsimp only
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hu : 2 < u := by dsimp only [u]; linarith
  have h1 : u ≠ 0 := by linarith
  have h2 : u + 1 ≠ 0 := by linarith
  have h3 : u - 1 ≠ 0 := by linarith
  have h4 : u ^ 2 - 1 ≠ 0 := by nlinarith
  have h5 : 2 * ((k : ℝ) + 2) + α + β = u := rfl
  rw [h5]
  field_simp
  dsimp only [u]
  ring

private lemma ortho_off_asymp {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    let s : ℝ := α + β
    let C_num : ℝ := |2 * α ^ 2 + 2 * β ^ 2 - 1| + (α ^ 2 - β ^ 2) ^ 2
    let K₀ : ℕ := Nat.ceil (|s| + C_num + 10)
    ∀ k : ℕ, K₀ ≤ k →
      let t : ℝ := (k : ℝ) + 2
      let u : ℝ := 2 * t + s
      t ≤ u ∧ u ≤ 3 * t ∧ (1 : ℝ) / 2 ≤ 4 * jacobiOffSq α β (k + 2) ∧
      4 * jacobiOffSq α β (k + 2) ≤ 2 ∧
      |1 - 4 * jacobiOffSq α β (k + 2)| ≤ 2 * C_num / t ^ 2 := by
  intro s C_num K₀ k hk t u
  have hK : |s| + C_num + 10 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have htu1 : t ≤ u := by
    dsimp only [t, u]
    linarith [neg_abs_le s, show (0 : ℝ) ≤ C_num by positivity]
  have htu2 : u ≤ 3 * t := by
    dsimp only [t, u]
    linarith [le_abs_self s, show (0 : ℝ) ≤ C_num by positivity]
  have ht : 10 ≤ t := by
    dsimp only [t]
    linarith [abs_nonneg s, show (0 : ℝ) ≤ C_num by positivity]
  have hu : 10 ≤ u := by linarith
  have hid := one_sub_four_jacobiOffSq hα hβ k
  dsimp only at hid
  have hbound : |1 - 4 * jacobiOffSq α β (k + 2)| ≤ 2 * C_num / t ^ 2 := by
    rw [show 2 * ((k : ℝ) + 2) + α + β = u by dsimp only [u, t, s]; ring] at hid
    rw [hid, abs_div]
    have hden_pos : 0 < u ^ 2 * (u ^ 2 - 1) :=
      mul_pos (by nlinarith only [hu]) (by nlinarith only [hu])
    rw [abs_of_pos hden_pos]
    have hnum : |(2 * α ^ 2 + 2 * β ^ 2 - 1) * u ^ 2 - (α ^ 2 - β ^ 2) ^ 2| ≤
        C_num * u ^ 2 := by
      have h1 := abs_sub ((2 * α ^ 2 + 2 * β ^ 2 - 1) * u ^ 2) ((α ^ 2 - β ^ 2) ^ 2)
      rw [abs_mul, abs_of_pos (by nlinarith only [hu] : 0 < u ^ 2),
        abs_of_nonneg (sq_nonneg (α ^ 2 - β ^ 2))] at h1
      have hq : (α ^ 2 - β ^ 2) ^ 2 ≤ (α ^ 2 - β ^ 2) ^ 2 * u ^ 2 :=
        le_mul_of_one_le_right (sq_nonneg _) (by nlinarith only [hu])
      dsimp only [C_num]
      linarith only [h1, hq]
    have hden_lb : (1 / 2) * u ^ 2 * t ^ 2 ≤ u ^ 2 * (u ^ 2 - 1) := by
      have hu2m1 : (1 / 2) * t ^ 2 ≤ u ^ 2 - 1 := by nlinarith only [htu1, ht]
      have hmul := mul_le_mul_of_nonneg_left hu2m1 (sq_nonneg u)
      linarith only [hmul]
    calc |(2 * α ^ 2 + 2 * β ^ 2 - 1) * u ^ 2 - (α ^ 2 - β ^ 2) ^ 2| / (u ^ 2 * (u ^ 2 - 1))
        ≤ (C_num * u ^ 2) / ((1 / 2) * u ^ 2 * t ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_lb
      _ = 2 * C_num / t ^ 2 := by
          have hu2 : u ^ 2 ≠ 0 := by nlinarith only [hu]
          field_simp
  have hsmall : 2 * C_num / t ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : C_num ≤ t := by dsimp only [t]; linarith [abs_nonneg s]
    nlinarith only [this, ht]
  have habs := abs_le.mp (hbound.trans hsmall)
  exact ⟨htu1, htu2, by linarith, by linarith, hbound⟩

private lemma ortho_asymp_C_tail {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    let s : ℝ := α + β
    let C_num : ℝ := |2 * α ^ 2 + 2 * β ^ 2 - 1| + (α ^ 2 - β ^ 2) ^ 2
    let K₀ : ℕ := Nat.ceil (|s| + C_num + 10)
    let P : ℝ := 2 * α ^ 2 + 2 * β ^ 2 - 1
    let Q : ℝ := α ^ 2 - β ^ 2
    let L₂' : ℝ := 200 * (1 + C_num) ^ 2 * (1 + |s| + |P| + |Q| + Q ^ 2)
    ∀ k : ℕ, K₀ + 1 ≤ k → |orthoC α β k + 1| ≤ L₂' / ((k : ℝ) + 2) ^ 3 := by
  intro s C_num K₀ P Q L₂' k hk
  let t : ℝ := (k : ℝ) + 2
  have hk0 : K₀ ≤ k := by omega
  have hkm : K₀ ≤ k - 1 := by omega
  have h_off_asymp := ortho_off_asymp hα hβ
  obtain ⟨htu1, htu2, ha_lb, ha_ub, _⟩ := h_off_asymp k hk0
  have ht : 10 ≤ t := by
    have hK : |s| + C_num + 10 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk0)
    dsimp only [t]; linarith [abs_nonneg s, show (0 : ℝ) ≤ C_num by positivity]
  have ht_nz : t ≠ 0 := by linarith
  have ha_pos : 0 < jacobiOff α β (k + 2) := jacobiOff_pos hα hβ (k + 1)
  have ha_sq : (jacobiOff α β (k + 2)) ^ 2 = jacobiOffSq α β (k + 2) :=
    Real.sq_sqrt (jacobiOffSq_pos hα hβ (k + 1)).le
  have ha_ge : (1 : ℝ) / 3 ≤ jacobiOff α β (k + 2) := by nlinarith only [ha_lb, ha_sq, ha_pos]
  have ha_prev_pos : 0 < jacobiOff α β (k + 1) := jacobiOff_pos hα hβ k
  have hC_eq := orthoC_eq hα hβ k
  rw [hC_eq]
  have hC_id : -(jacobiOff α β (k + 1) / jacobiOff α β (k + 2)) + 1 =
      ((1 - 4 * jacobiOffSq α β (k + 1)) - (1 - 4 * jacobiOffSq α β (k + 2))) /
        (4 * jacobiOff α β (k + 2) * (jacobiOff α β (k + 2) + jacobiOff α β (k + 1))) := by
    have hsq1 : (jacobiOff α β (k + 1)) ^ 2 = jacobiOffSq α β (k + 1) :=
      Real.sq_sqrt (jacobiOffSq_pos hα hβ k).le
    rw [← ha_sq, ← hsq1]
    have h1 : jacobiOff α β (k + 2) ≠ 0 := ha_pos.ne'
    have h2 : jacobiOff α β (k + 2) + jacobiOff α β (k + 1) ≠ 0 := by linarith only [ha_pos, ha_prev_pos]
    field_simp <;> ring
  rw [hC_id, abs_div]
  have hprev := h_off_asymp (k - 1) hkm
  have hk1 : k - 1 + 2 = k + 1 := by omega
  have hprev_ge : (1 : ℝ) / 3 ≤ jacobiOff α β (k + 1) := by
    rw [hk1] at hprev
    have hsqp : (jacobiOff α β (k + 1)) ^ 2 = jacobiOffSq α β (k + 1) :=
      Real.sq_sqrt (jacobiOffSq_pos hα hβ k).le
    nlinarith only [hprev.2.2.1, hsqp, ha_prev_pos]
  have hdenC : (1 : ℝ) / 2 ≤
      4 * jacobiOff α β (k + 2) * (jacobiOff α β (k + 2) + jacobiOff α β (k + 1)) := by
    nlinarith only [ha_ge, hprev_ge]
  rw [abs_of_pos (by linarith only [hdenC] :
    0 < 4 * jacobiOff α β (k + 2) * (jacobiOff α β (k + 2) + jacobiOff α β (k + 1)))]
  let u : ℝ := 2 * t + s
  let u1 : ℝ := 2 * (t - 1) + s
  have hid1 : 1 - 4 * jacobiOffSq α β (k + 1) = (P * u1 ^ 2 - Q ^ 2) / (u1 ^ 2 * (u1 ^ 2 - 1)) := by
    have h' := one_sub_four_jacobiOffSq hα hβ (k - 1)
    dsimp only at h'
    rw [hk1] at h'
    have hcast : (((k - 1 : ℕ) : ℝ) + 2) = t - 1 := by
      have : 1 ≤ k := by omega
      rw [Nat.cast_sub this]; dsimp only [t]; push_cast; ring
    rw [hcast, show 2 * (t - 1) + α + β = u1 by dsimp only [u1, s]; ring] at h'
    exact h'
  have hid2 : 1 - 4 * jacobiOffSq α β (k + 2) = (P * u ^ 2 - Q ^ 2) / (u ^ 2 * (u ^ 2 - 1)) := by
    have h' := one_sub_four_jacobiOffSq hα hβ k
    dsimp only at h'
    rw [show 2 * ((k : ℝ) + 2) + α + β = u by dsimp only [u, t, s]; ring] at h'
    exact h'
  have hu1_ge : t / 2 ≤ u1 := by dsimp only [u1]; linarith only [htu1, ht]
  have hnumC : |(1 - 4 * jacobiOffSq α β (k + 1)) - (1 - 4 * jacobiOffSq α β (k + 2))| ≤
      (100 * |P| + 32 * Q ^ 2) / t ^ 3 := by
    rw [hid1, hid2]
    have hu1_nz : u1 ≠ 0 := by linarith only [hu1_ge, ht]
    have hu_nz : u ≠ 0 := by linarith only [htu1, ht]
    have h1 : u1 ^ 2 - 1 ≠ 0 := by nlinarith only [hu1_ge, ht]
    have h2 : u ^ 2 - 1 ≠ 0 := by nlinarith only [htu1, ht]
    have hrew : (P * u1 ^ 2 - Q ^ 2) / (u1 ^ 2 * (u1 ^ 2 - 1)) -
        (P * u ^ 2 - Q ^ 2) / (u ^ 2 * (u ^ 2 - 1)) =
        P * (u ^ 2 - u1 ^ 2) / ((u1 ^ 2 - 1) * (u ^ 2 - 1)) -
        Q ^ 2 / (u1 ^ 2 * (u1 ^ 2 - 1)) + Q ^ 2 / (u ^ 2 * (u ^ 2 - 1)) := by
      field_simp <;> ring
    rw [hrew]
    have hterm1 : |P * (u ^ 2 - u1 ^ 2) / ((u1 ^ 2 - 1) * (u ^ 2 - 1))| ≤ 96 * |P| / t ^ 3 := by
      have hu1_sq1 : 0 < u1 ^ 2 - 1 := by nlinarith only [hu1_ge, ht]
      have hu_sq1 : 0 < u ^ 2 - 1 := by nlinarith only [htu1, ht]
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hu1_sq1 hu_sq1)]
      have hdu : |u ^ 2 - u1 ^ 2| ≤ 12 * t := by
        have : u ^ 2 - u1 ^ 2 = 4 * (u - 1) := by dsimp only [u, u1]; ring
        rw [this, abs_of_pos (by linarith only [htu1, ht])]; linarith only [htu2, ht]
      have hden_lb : (1 / 8) * t ^ 4 ≤ (u1 ^ 2 - 1) * (u ^ 2 - 1) := by
        have ha : (1 / 5) * t ^ 2 ≤ u1 ^ 2 - 1 := by nlinarith only [hu1_ge, ht]
        have hb : (4 / 5) * t ^ 2 ≤ u ^ 2 - 1 := by nlinarith only [htu1, ht]
        have hmul := mul_le_mul ha hb (by positivity) (by positivity)
        have ht4 : 0 ≤ t ^ 4 := by positivity
        nlinarith only [hmul, ht4]
      calc |P| * |u ^ 2 - u1 ^ 2| / ((u1 ^ 2 - 1) * (u ^ 2 - 1))
          ≤ (12 * |P| * t) / ((1 / 8) * t ^ 4) :=
            div_le_div₀ (by positivity) (by nlinarith only [hdu, abs_nonneg P]) (by positivity) hden_lb
        _ = 96 * |P| / t ^ 3 := by field_simp <;> ring
    have hterm2 : |Q ^ 2 / (u1 ^ 2 * (u1 ^ 2 - 1))| ≤ 16 * Q ^ 2 / t ^ 3 := by
      have hu1_sq1 : 0 < u1 ^ 2 - 1 := by nlinarith only [hu1_ge, ht]
      rw [abs_of_nonneg (div_nonneg (sq_nonneg Q) (mul_nonneg (sq_nonneg u1) hu1_sq1.le))]
      have hden_lb : (1 / 16) * t ^ 3 ≤ u1 ^ 2 * (u1 ^ 2 - 1) := by
        have ha : (1 / 4) * t ^ 2 ≤ u1 ^ 2 := by nlinarith only [hu1_ge, ht]
        have hb : (1 / 4) * t ≤ u1 ^ 2 - 1 := by nlinarith only [hu1_ge, ht]
        have hmul := mul_le_mul ha hb (by positivity) (by positivity)
        linarith only [hmul]
      calc Q ^ 2 / (u1 ^ 2 * (u1 ^ 2 - 1))
          ≤ Q ^ 2 / ((1 / 16) * t ^ 3) :=
            div_le_div_of_nonneg_left (sq_nonneg Q) (by positivity) hden_lb
        _ = 16 * Q ^ 2 / t ^ 3 := by ring
    have hterm3 : |Q ^ 2 / (u ^ 2 * (u ^ 2 - 1))| ≤ 16 * Q ^ 2 / t ^ 3 := by
      have hu_sq1 : 0 < u ^ 2 - 1 := by nlinarith only [htu1, ht]
      rw [abs_of_nonneg (div_nonneg (sq_nonneg Q) (mul_nonneg (sq_nonneg u) hu_sq1.le))]
      have hden_lb : (1 / 16) * t ^ 3 ≤ u ^ 2 * (u ^ 2 - 1) := by
        have ha : t ^ 2 ≤ u ^ 2 := by nlinarith only [htu1, ht]
        have hb : (1 / 16) * t ≤ u ^ 2 - 1 := by nlinarith only [htu1, ht]
        have hmul := mul_le_mul ha hb (by positivity) (by positivity)
        linarith only [hmul]
      calc Q ^ 2 / (u ^ 2 * (u ^ 2 - 1))
          ≤ Q ^ 2 / ((1 / 16) * t ^ 3) :=
            div_le_div_of_nonneg_left (sq_nonneg Q) (by positivity) hden_lb
        _ = 16 * Q ^ 2 / t ^ 3 := by ring
    have htri := abs_add_le
      (P * (u ^ 2 - u1 ^ 2) / ((u1 ^ 2 - 1) * (u ^ 2 - 1)) - Q ^ 2 / (u1 ^ 2 * (u1 ^ 2 - 1)))
      (Q ^ 2 / (u ^ 2 * (u ^ 2 - 1)))
    have htri2 := abs_sub
      (P * (u ^ 2 - u1 ^ 2) / ((u1 ^ 2 - 1) * (u ^ 2 - 1)))
      (Q ^ 2 / (u1 ^ 2 * (u1 ^ 2 - 1)))
    calc |(P * (u ^ 2 - u1 ^ 2) / ((u1 ^ 2 - 1) * (u ^ 2 - 1)) -
            Q ^ 2 / (u1 ^ 2 * (u1 ^ 2 - 1))) + Q ^ 2 / (u ^ 2 * (u ^ 2 - 1))|
        ≤ 96 * |P| / t ^ 3 + 16 * Q ^ 2 / t ^ 3 + 16 * Q ^ 2 / t ^ 3 := by linarith only [htri, htri2, hterm1, hterm2, hterm3]
      _ = (96 * |P| + 32 * Q ^ 2) / t ^ 3 := by ring
      _ ≤ (100 * |P| + 32 * Q ^ 2) / t ^ 3 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith only [abs_nonneg P]
  calc |(1 - 4 * jacobiOffSq α β (k + 1)) - (1 - 4 * jacobiOffSq α β (k + 2))| /
        (4 * jacobiOff α β (k + 2) * (jacobiOff α β (k + 2) + jacobiOff α β (k + 1)))
      ≤ ((100 * |P| + 32 * Q ^ 2) / t ^ 3) / (1 / 2) :=
        div_le_div₀ (by positivity) hnumC (by positivity) hdenC
    _ = (200 * |P| + 64 * Q ^ 2) / t ^ 3 := by ring
    _ ≤ L₂' / t ^ 3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp only [L₂']
        have hC0 : 0 ≤ C_num := by positivity
        have hC1 : 1 ≤ (1 + C_num) ^ 2 := by nlinarith only [hC0]
        have h200 : 200 * |P| + 64 * Q ^ 2 ≤ 200 * (1 + |s| + |P| + |Q| + Q ^ 2) := by
          linarith only [abs_nonneg s, abs_nonneg P, abs_nonneg Q, sq_nonneg Q]
        calc 200 * |P| + 64 * Q ^ 2
            ≤ 200 * (1 + |s| + |P| + |Q| + Q ^ 2) := h200
          _ = 200 * 1 * (1 + |s| + |P| + |Q| + Q ^ 2) := by ring
          _ ≤ 200 * (1 + C_num) ^ 2 * (1 + |s| + |P| + |Q| + Q ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC1 (by norm_num)) (by positivity)

private lemma ortho_asymp_sum_le (s P Q : ℝ) :
    let C_num : ℝ := |P| + Q ^ 2
    (16 * C_num ^ 2 + 12 * |P| * (1 + |s|) + 4 * Q ^ 2) +
      (16 * |Q| * (1 + |s|) + 8 * |Q| * C_num) ≤
      200 * (1 + C_num) ^ 2 * (1 + |s| + |P| + |Q| + Q ^ 2) := by
  intro C_num
  let A : ℝ := (1 + C_num) ^ 2
  let B : ℝ := 1 + |s| + |P| + |Q| + Q ^ 2
  have hC0 : 0 ≤ C_num := by positivity
  have hA1 : 1 ≤ A := by dsimp only [A]; nlinarith only [hC0]
  have hCA : C_num ≤ A := by dsimp only [A]; nlinarith only [hC0]
  have hC2A : C_num ^ 2 ≤ A := by dsimp only [A]; nlinarith only [hC0]
  have hPA : |P| ≤ A := by
    have : |P| ≤ C_num := by dsimp only [C_num]; linarith only [sq_nonneg Q]
    linarith only [this, hCA]
  have hQA : |Q| ≤ A := by
    have h1 : |Q| ≤ 1 + Q ^ 2 := by nlinarith only [sq_nonneg (|Q| - 1), sq_abs Q]
    have h2 : Q ^ 2 ≤ C_num := by dsimp only [C_num]; linarith only [abs_nonneg P]
    dsimp only [A]; nlinarith only [h1, h2, hC0]
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith only [abs_nonneg s, abs_nonneg P, abs_nonneg Q, sq_nonneg Q]
  have hsB : 1 + |s| ≤ B := by dsimp only [B]; linarith only [abs_nonneg P, abs_nonneg Q, sq_nonneg Q]
  have hQB : |Q| ≤ B := by dsimp only [B]; linarith only [abs_nonneg s, abs_nonneg P, sq_nonneg Q]
  have hQ2B : Q ^ 2 ≤ B := by dsimp only [B]; linarith only [abs_nonneg s, abs_nonneg P, abs_nonneg Q]
  have ht1 : C_num ^ 2 ≤ A * B := (hC2A).trans (le_mul_of_one_le_right (by linarith only [hA1]) hB1)
  have ht2 : |P| * (1 + |s|) ≤ A * B := mul_le_mul hPA hsB (by positivity) (by linarith only [hA1])
  have ht3 : Q ^ 2 ≤ A * B := (le_mul_of_one_le_left (sq_nonneg Q) hA1).trans (mul_le_mul_of_nonneg_left hQ2B (by linarith only [hA1]))
  have ht4 : |Q| * (1 + |s|) ≤ A * B := mul_le_mul hQA hsB (by positivity) (by linarith only [hA1])
  have ht5 : |Q| * C_num ≤ A * B := by
    rw [mul_comm]
    exact mul_le_mul hCA hQB (abs_nonneg Q) (by linarith only [hA1])
  have hAB_nn : 0 ≤ A * B := mul_nonneg (by linarith only [hA1]) (by linarith only [hB1])
  change (16 * C_num ^ 2 + 12 * |P| * (1 + |s|) + 4 * Q ^ 2) +
    (16 * |Q| * (1 + |s|) + 8 * |Q| * C_num) ≤ 200 * A * B
  linarith only [ht1, ht2, ht3, ht4, ht5, hAB_nn]

private lemma ortho_asymp_A_lead {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (k : ℕ) (hk0 : Nat.ceil (|α + β| + (|2 * α ^ 2 + 2 * β ^ 2 - 1| + (α ^ 2 - β ^ 2) ^ 2) + 10) ≤ k)
    (hBm2 : |orthoB α β k - 2| ≤ 8 * (|2 * α ^ 2 + 2 * β ^ 2 - 1| + (α ^ 2 - β ^ 2) ^ 2) / ((k : ℝ) + 2) ^ 2) :
    let s : ℝ := α + β
    let C_num : ℝ := |2 * α ^ 2 + 2 * β ^ 2 - 1| + (α ^ 2 - β ^ 2) ^ 2
    let Q : ℝ := α ^ 2 - β ^ 2
    let t : ℝ := (k : ℝ) + 2
    |orthoA α β k - Q / (2 * t ^ 2)| ≤
      (16 * |Q| * (1 + |s|) + 8 * |Q| * C_num) / t ^ 3 := by
  intro s C_num Q t
  have hK : |s| + C_num + 10 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk0)
  have ht : 10 ≤ t := by dsimp only [t]; linarith [abs_nonneg s, show (0 : ℝ) ≤ C_num by positivity]
  have ht_nz : t ≠ 0 := by linarith
  let u : ℝ := 2 * t + s
  have htu1 : t ≤ u := by dsimp only [t, u]; linarith [neg_abs_le s, show (0 : ℝ) ≤ C_num by positivity]
  rw [orthoA_eq hα hβ k]
  let D : ℝ := (2 * (k : ℝ) + α + β + 2) * (2 * (k : ℝ) + α + β + 4)
  have hD_eq : D = (u - 2) * u := by dsimp only [D, u, t, s]; ring
  have hD_ge : (1 / 2) * t ^ 2 ≤ D := by rw [hD_eq]; nlinarith only [htu1, ht]
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  have hsplit : (Q / D) * orthoB α β k - Q / (2 * t ^ 2) =
      (Q / D) * (orthoB α β k - 2) + 2 * Q * (4 * t ^ 2 - D) / (4 * t ^ 2 * D) := by
    have hD_nz : D ≠ 0 := hD_pos.ne'
    field_simp <;> ring
  rw [show ((α ^ 2 - β ^ 2) / ((2 * (k : ℝ) + α + β + 2) * (2 * (k : ℝ) + α + β + 4))) *
      orthoB α β k - Q / (2 * t ^ 2) = (Q / D) * orthoB α β k - Q / (2 * t ^ 2) from rfl,
    hsplit]
  have h1 : |(Q / D) * (orthoB α β k - 2)| ≤ 8 * |Q| * C_num / t ^ 3 := by
    rw [abs_mul, abs_div, abs_of_pos hD_pos]
    have hQD : |Q| / D ≤ 2 * |Q| / t ^ 2 := by
      calc |Q| / D ≤ |Q| / ((1 / 2) * t ^ 2) :=
            div_le_div_of_nonneg_left (abs_nonneg Q) (by positivity) hD_ge
        _ = 2 * |Q| / t ^ 2 := by ring
    calc |Q| / D * |orthoB α β k - 2|
        ≤ (2 * |Q| / t ^ 2) * (8 * C_num / t ^ 2) :=
          mul_le_mul hQD hBm2 (abs_nonneg _) (by positivity)
      _ = 16 * |Q| * C_num / t ^ 4 := by ring
      _ ≤ 8 * |Q| * C_num / t ^ 3 := by
          have : 16 * |Q| * C_num / t ^ 4 = (16 / t) * (|Q| * C_num / t ^ 3) := by ring
          rw [this]
          have h16t : 16 / t ≤ 8 := by rw [div_le_iff₀ (by linarith)]; linarith
          have hnn : 0 ≤ |Q| * C_num / t ^ 3 := by positivity
          calc (16 / t) * (|Q| * C_num / t ^ 3) ≤ 8 * (|Q| * C_num / t ^ 3) :=
                mul_le_mul_of_nonneg_right h16t hnn
            _ = 8 * |Q| * C_num / t ^ 3 := by ring
  have h2 : |2 * Q * (4 * t ^ 2 - D) / (4 * t ^ 2 * D)| ≤ 16 * |Q| * (1 + |s|) / t ^ 3 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (mul_pos (by positivity) hD_pos)]
    have hdiff : |4 * t ^ 2 - D| ≤ 16 * (1 + |s|) * t := by
      have hs_le : |s| ≤ t := by dsimp only [t]; linarith [show (0 : ℝ) ≤ C_num by positivity]
      have : 4 * t ^ 2 - D = -(4 * t * s + s ^ 2 - 4 * t - 2 * s) := by
        rw [hD_eq]; dsimp only [u]; ring
      rw [this, abs_neg]
      have ha1 := abs_sub (4 * t * s + s ^ 2) (4 * t + 2 * s)
      have ha2 := abs_add_le (4 * t * s) (s ^ 2)
      have ha3 := abs_add_le (4 * t) (2 * s)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by linarith : 0 < t), abs_pow] at ha2
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith : 0 < t)] at ha3
      have heq : 4 * t * s + s ^ 2 - 4 * t - 2 * s = (4 * t * s + s ^ 2) - (4 * t + 2 * s) := by ring
      rw [heq]
      nlinarith only [ha1, ha2, ha3, hs_le, ht, abs_nonneg s]
    have hden_lb : 2 * t ^ 4 ≤ 4 * t ^ 2 * D := by
      have hmul := mul_le_mul_of_nonneg_left hD_ge (by positivity : 0 ≤ 4 * t ^ 2)
      linarith only [hmul]
    calc 2 * |Q| * |4 * t ^ 2 - D| / (4 * t ^ 2 * D)
        ≤ (2 * |Q| * (16 * (1 + |s|) * t)) / (2 * t ^ 4) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdiff (by positivity))
            (by positivity) hden_lb
      _ = 16 * |Q| * (1 + |s|) / t ^ 3 := by field_simp <;> ring
  have htri := abs_add_le ((Q / D) * (orthoB α β k - 2))
    (2 * Q * (4 * t ^ 2 - D) / (4 * t ^ 2 * D))
  rw [add_div]
  linarith only [htri, h1, h2]

private lemma ortho_asymp_large {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ (K₀ : ℕ) (L₁' L₂' M' : ℝ), 0 ≤ L₁' ∧ 0 ≤ L₂' ∧ 0 < M' ∧
      ∀ k : ℕ, K₀ + 1 ≤ k →
        let t : ℝ := (k : ℝ) + 2
        (|orthoA α β k| + |orthoB α β k| + |orthoC α β k| ≤ M') ∧
        (|orthoB α β k - 2| ≤ L₁' / t ^ 2) ∧
        (|orthoC α β k + 1| ≤ L₂' / t ^ 3) ∧
        (|orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / t ^ 2| ≤ L₂' / t ^ 3) ∧
        (|-(orthoB α β k - 2) + orthoA α β k + (β ^ 2 - 1 / 4) / t ^ 2| ≤ L₂' / t ^ 3) := by
  let s : ℝ := α + β
  let C_num : ℝ := |2 * α ^ 2 + 2 * β ^ 2 - 1| + (α ^ 2 - β ^ 2) ^ 2
  let K₀ : ℕ := Nat.ceil (|s| + C_num + 10)
  have h_off_asymp := ortho_off_asymp hα hβ
  have h_C_tail := ortho_asymp_C_tail hα hβ
  let P : ℝ := 2 * α ^ 2 + 2 * β ^ 2 - 1
  let Q : ℝ := α ^ 2 - β ^ 2
  let L₁' : ℝ := 8 * C_num
  let L₂' : ℝ := 200 * (1 + C_num) ^ 2 * (1 + |s| + |P| + |Q| + Q ^ 2)
  refine ⟨K₀, L₁', L₂', 20 + 2 * |Q|, by positivity, by positivity, by positivity, ?_⟩
  intro k hk t
  have hk0 : K₀ ≤ k := by omega
  have hkm : K₀ ≤ k - 1 := by omega
  obtain ⟨htu1, htu2, ha_lb, ha_ub, h1m4⟩ := h_off_asymp k hk0
  have ht : 10 ≤ t := by
    have hK : |s| + C_num + 10 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk0)
    dsimp only [t]; linarith [abs_nonneg s, show (0 : ℝ) ≤ C_num by positivity]
  have ht_nz : t ≠ 0 := by linarith
  have ha_pos : 0 < jacobiOff α β (k + 2) := jacobiOff_pos hα hβ (k + 1)
  have ha_sq : (jacobiOff α β (k + 2)) ^ 2 = jacobiOffSq α β (k + 2) :=
    Real.sq_sqrt (jacobiOffSq_pos hα hβ (k + 1)).le
  have ha_ge : (1 : ℝ) / 3 ≤ jacobiOff α β (k + 2) := by nlinarith only [ha_lb, ha_sq, ha_pos]
  have ha_le : jacobiOff α β (k + 2) ≤ 1 := by nlinarith only [ha_ub, ha_sq, ha_pos]
  have ha_prev_pos : 0 < jacobiOff α β (k + 1) := jacobiOff_pos hα hβ k
  have ha_prev_le : jacobiOff α β (k + 1) ≤ 1 := by
    have hprev := h_off_asymp (k - 1) hkm
    have hk1 : k - 1 + 2 = k + 1 := by omega
    rw [hk1] at hprev
    have hsqp : (jacobiOff α β (k + 1)) ^ 2 = jacobiOffSq α β (k + 1) :=
      Real.sq_sqrt (jacobiOffSq_pos hα hβ k).le
    nlinarith only [hprev.2.2.2.1, hsqp, ha_prev_pos]
  have hB_eq := orthoB_eq_inv_off hα hβ k
  have hA_eq := orthoA_eq hα hβ k
  have hC_eq := orthoC_eq hα hβ k
  have hBm2_id : orthoB α β k - 2 =
      (1 - 4 * jacobiOffSq α β (k + 2)) /
        (jacobiOff α β (k + 2) * (1 + 2 * jacobiOff α β (k + 2))) := by
    rw [hB_eq, ← ha_sq]
    have h1 : jacobiOff α β (k + 2) ≠ 0 := ha_pos.ne'
    have h2 : 1 + 2 * jacobiOff α β (k + 2) ≠ 0 := by linarith only [ha_pos]
    field_simp <;> ring
  have hden_B : (1 : ℝ) / 2 ≤ jacobiOff α β (k + 2) * (1 + 2 * jacobiOff α β (k + 2)) := by
    nlinarith only [ha_ge]
  have hBm2 : |orthoB α β k - 2| ≤ L₁' / t ^ 2 := by
    rw [hBm2_id, abs_div,
      abs_of_pos (by linarith only [hden_B] : 0 < jacobiOff α β (k + 2) * (1 + 2 * jacobiOff α β (k + 2)))]
    calc |1 - 4 * jacobiOffSq α β (k + 2)| /
          (jacobiOff α β (k + 2) * (1 + 2 * jacobiOff α β (k + 2)))
        ≤ (2 * C_num / t ^ 2) / (1 / 2) :=
          div_le_div₀ (by positivity) h1m4 (by positivity) hden_B
      _ = 4 * C_num / t ^ 2 := by ring
      _ ≤ L₁' / t ^ 2 := by
          dsimp only [L₁']
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith [show (0 : ℝ) ≤ C_num by positivity]
  have hB_le : |orthoB α β k| ≤ 3 := by
    rw [hB_eq, abs_of_pos (one_div_pos.mpr ha_pos), one_div]
    exact (inv_le_comm₀ ha_pos (by norm_num)).mpr (by linarith only [ha_ge])
  have hC_le : |orthoC α β k| ≤ 3 := by
    rw [hC_eq, abs_neg, abs_of_pos (div_pos ha_prev_pos ha_pos)]
    rw [div_le_iff₀ ha_pos]
    linarith only [ha_prev_le, ha_ge]
  have hu_ge : t ≤ 2 * (k : ℝ) + α + β + 2 := by
    have hK : |s| + C_num + 10 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk0)
    dsimp only [t, s] at *
    linarith [neg_abs_le (α + β), show (0 : ℝ) ≤ C_num by positivity]
  have hA_le : |orthoA α β k| ≤ |Q| := by
    rw [hA_eq, abs_mul, abs_div,
      abs_of_pos (by nlinarith only [hu_ge, ht] : 0 < (2 * (k : ℝ) + α + β + 2) * (2 * (k : ℝ) + α + β + 4))]
    have h1 : |Q| / ((2 * (k : ℝ) + α + β + 2) * (2 * (k : ℝ) + α + β + 4)) ≤ |Q| / 3 := by
      apply div_le_div_of_nonneg_left (abs_nonneg Q) (by norm_num)
      nlinarith only [hu_ge, ht]
    calc |Q| / ((2 * (k : ℝ) + α + β + 2) * (2 * (k : ℝ) + α + β + 4)) * |orthoB α β k|
        ≤ (|Q| / 3) * 3 := mul_le_mul h1 hB_le (abs_nonneg _) (by positivity)
      _ = |Q| := by ring
  have hC_bound : |orthoC α β k + 1| ≤ L₂' / t ^ 3 := h_C_tail k hk
  let u : ℝ := 2 * t + s
  have hB_lead : |orthoB α β k - 2 - P / (4 * t ^ 2)| ≤
      (16 * C_num ^ 2 + 12 * |P| * (1 + |s|) + 4 * Q ^ 2) / t ^ 3 := by
    have h1 : |orthoB α β k - 2 - (1 - 4 * jacobiOffSq α β (k + 2))| ≤ 16 * C_num ^ 2 / t ^ 3 := by
      have hrew : orthoB α β k - 2 - (1 - 4 * jacobiOffSq α β (k + 2)) =
          (1 - 4 * jacobiOffSq α β (k + 2)) ^ 2 * (1 + jacobiOff α β (k + 2)) /
            (jacobiOff α β (k + 2) * (1 + 2 * jacobiOff α β (k + 2)) ^ 2) := by
        rw [hBm2_id, ← ha_sq]
        have ha1 : jacobiOff α β (k + 2) ≠ 0 := ha_pos.ne'
        have ha2 : 1 + 2 * jacobiOff α β (k + 2) ≠ 0 := by linarith
        field_simp <;> ring
      rw [hrew, abs_div, abs_mul, abs_pow,
        abs_of_pos (by linarith : 0 < 1 + jacobiOff α β (k + 2)),
        abs_of_pos (by positivity : 0 < jacobiOff α β (k + 2) * (1 + 2 * jacobiOff α β (k + 2)) ^ 2)]
      have hden_lb : (1 : ℝ) / 2 ≤ jacobiOff α β (k + 2) * (1 + 2 * jacobiOff α β (k + 2)) ^ 2 := by
        have h12 : (5 / 3 : ℝ) ^ 2 ≤ (1 + 2 * jacobiOff α β (k + 2)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [ha_ge]) 2
        have hmul := mul_le_mul ha_ge h12 (by positivity) ha_pos.le
        linarith only [hmul]
      have hnum_le : |1 - 4 * jacobiOffSq α β (k + 2)| ^ 2 * (1 + jacobiOff α β (k + 2)) ≤
          (2 * C_num / t ^ 2) ^ 2 * 2 := by
        apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1m4 2) (by linarith) (by linarith) (by positivity)
      calc |1 - 4 * jacobiOffSq α β (k + 2)| ^ 2 * (1 + jacobiOff α β (k + 2)) /
            (jacobiOff α β (k + 2) * (1 + 2 * jacobiOff α β (k + 2)) ^ 2)
          ≤ ((2 * C_num / t ^ 2) ^ 2 * 2) / (1 / 2) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_lb
        _ = 16 * C_num ^ 2 / t ^ 4 := by ring
        _ ≤ 16 * C_num ^ 2 / t ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_right₀ (by linarith only [ht]) (by norm_num))
    have h2 : |(1 - 4 * jacobiOffSq α β (k + 2)) - P / (4 * t ^ 2)| ≤
        (12 * |P| * (1 + |s|) + 4 * Q ^ 2) / t ^ 3 := by
      have hid := one_sub_four_jacobiOffSq hα hβ k
      dsimp only at hid
      rw [show 2 * ((k : ℝ) + 2) + α + β = u by dsimp only [u, t, s]; ring] at hid
      rw [hid]
      have hu_nz : u ≠ 0 := by linarith
      have hu1_nz : u ^ 2 - 1 ≠ 0 := by nlinarith only [htu1, ht]
      have ht_nz : t ≠ 0 := by linarith
      have hrew : (P * u ^ 2 - Q ^ 2) / (u ^ 2 * (u ^ 2 - 1)) - P / (4 * t ^ 2) =
          P * (4 * t ^ 2 - u ^ 2 + 1) / (4 * t ^ 2 * (u ^ 2 - 1)) -
          Q ^ 2 / (u ^ 2 * (u ^ 2 - 1)) := by
        dsimp only [P, Q]
        field_simp <;> ring
      rw [hrew]
      have htri := abs_sub
        (P * (4 * t ^ 2 - u ^ 2 + 1) / (4 * t ^ 2 * (u ^ 2 - 1)))
        (Q ^ 2 / (u ^ 2 * (u ^ 2 - 1)))
      have hp1 : |P * (4 * t ^ 2 - u ^ 2 + 1) / (4 * t ^ 2 * (u ^ 2 - 1))| ≤
          12 * |P| * (1 + |s|) / t ^ 3 := by
        have hu_sq1 : 0 < u ^ 2 - 1 := by nlinarith only [htu1, ht]
        rw [abs_div, abs_mul, abs_of_pos (mul_pos (by positivity) hu_sq1)]
        have hdiff : |4 * t ^ 2 - u ^ 2 + 1| ≤ 6 * (1 + |s|) * t := by
          have hK : |s| + C_num + 10 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk0)
          have hs_le : |s| ≤ t := by dsimp only [t]; linarith [show (0 : ℝ) ≤ C_num by positivity]
          have : 4 * t ^ 2 - u ^ 2 + 1 = -(4 * t * s + s ^ 2 - 1) := by dsimp only [u]; ring
          rw [this, abs_neg]
          have h1 := abs_sub (4 * t * s + s ^ 2) 1
          have h2 := abs_add_le (4 * t * s) (s ^ 2)
          rw [abs_one] at h1
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos (by linarith : 0 < t), abs_pow] at h2
          have hsq : |s| ^ 2 ≤ t * |s| := by nlinarith only [hs_le, abs_nonneg s]
          have hts : 0 ≤ t * |s| := mul_nonneg (by linarith only [ht]) (abs_nonneg s)
          linarith only [h1, h2, hsq, hts, ht]
        have hden_lb : (1 / 2) * t ^ 4 ≤ 4 * t ^ 2 * (u ^ 2 - 1) := by
          have hb : (1 / 8) * t ^ 2 ≤ u ^ 2 - 1 := by nlinarith only [htu1, ht]
          have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4 * t ^ 2)
          linarith only [hmul]
        calc |P| * |4 * t ^ 2 - u ^ 2 + 1| / (4 * t ^ 2 * (u ^ 2 - 1))
            ≤ (|P| * (6 * (1 + |s|) * t)) / ((1 / 2) * t ^ 4) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdiff (abs_nonneg P))
                (by positivity) hden_lb
          _ = 12 * |P| * (1 + |s|) / t ^ 3 := by field_simp <;> ring
      have hp2 : |Q ^ 2 / (u ^ 2 * (u ^ 2 - 1))| ≤ 4 * Q ^ 2 / t ^ 3 := by
        have hu_sq1 : 0 < u ^ 2 - 1 := by nlinarith only [htu1, ht]
        rw [abs_of_nonneg (div_nonneg (sq_nonneg Q) (mul_nonneg (sq_nonneg u) hu_sq1.le))]
        have hden_lb : (1 / 4) * t ^ 3 ≤ u ^ 2 * (u ^ 2 - 1) := by
          have ha : t ^ 2 ≤ u ^ 2 := by nlinarith only [htu1, ht]
          have hb : (1 / 4) * t ≤ u ^ 2 - 1 := by nlinarith only [htu1, ht]
          have hmul := mul_le_mul ha hb (by positivity) (by positivity)
          linarith only [hmul]
        calc Q ^ 2 / (u ^ 2 * (u ^ 2 - 1))
            ≤ Q ^ 2 / ((1 / 4) * t ^ 3) :=
              div_le_div_of_nonneg_left (sq_nonneg Q) (by positivity) hden_lb
          _ = 4 * Q ^ 2 / t ^ 3 := by field_simp <;> ring
      calc |P * (4 * t ^ 2 - u ^ 2 + 1) / (4 * t ^ 2 * (u ^ 2 - 1)) -
            Q ^ 2 / (u ^ 2 * (u ^ 2 - 1))|
          ≤ 12 * |P| * (1 + |s|) / t ^ 3 + 4 * Q ^ 2 / t ^ 3 := by linarith only [htri, hp1, hp2]
        _ = (12 * |P| * (1 + |s|) + 4 * Q ^ 2) / t ^ 3 := (add_div _ _ _).symm
    have htri := abs_add_le
      (orthoB α β k - 2 - (1 - 4 * jacobiOffSq α β (k + 2)))
      ((1 - 4 * jacobiOffSq α β (k + 2)) - P / (4 * t ^ 2))
    rw [show (orthoB α β k - 2 - (1 - 4 * jacobiOffSq α β (k + 2))) +
        ((1 - 4 * jacobiOffSq α β (k + 2)) - P / (4 * t ^ 2)) =
        orthoB α β k - 2 - P / (4 * t ^ 2) by ring] at htri
    rw [add_assoc, add_div]
    linarith only [htri, h1, h2]
  have hA_lead : |orthoA α β k - Q / (2 * t ^ 2)| ≤
      (16 * |Q| * (1 + |s|) + 8 * |Q| * C_num) / t ^ 3 :=
    ortho_asymp_A_lead hα hβ k hk0 hBm2
  have hsum_le : (16 * C_num ^ 2 + 12 * |P| * (1 + |s|) + 4 * Q ^ 2) +
      (16 * |Q| * (1 + |s|) + 8 * |Q| * C_num) ≤ L₂' :=
    ortho_asymp_sum_le s P Q
  have hplus : |orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / t ^ 2| ≤ L₂' / t ^ 3 := by
    have hid : orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / t ^ 2 =
        (orthoB α β k - 2 - P / (4 * t ^ 2)) + (orthoA α β k - Q / (2 * t ^ 2)) := by
      dsimp only [P, Q]; field_simp <;> ring
    rw [hid]
    calc |(orthoB α β k - 2 - P / (4 * t ^ 2)) + (orthoA α β k - Q / (2 * t ^ 2))|
        ≤ |orthoB α β k - 2 - P / (4 * t ^ 2)| + |orthoA α β k - Q / (2 * t ^ 2)| :=
          abs_add_le _ _
      _ ≤ ((16 * C_num ^ 2 + 12 * |P| * (1 + |s|) + 4 * Q ^ 2) +
            (16 * |Q| * (1 + |s|) + 8 * |Q| * C_num)) / t ^ 3 := by
          rw [add_div]; linarith only [hB_lead, hA_lead]
      _ ≤ L₂' / t ^ 3 := div_le_div_of_nonneg_right hsum_le (by positivity)
  have hminus : |-(orthoB α β k - 2) + orthoA α β k + (β ^ 2 - 1 / 4) / t ^ 2| ≤ L₂' / t ^ 3 := by
    have hid : -(orthoB α β k - 2) + orthoA α β k + (β ^ 2 - 1 / 4) / t ^ 2 =
        -(orthoB α β k - 2 - P / (4 * t ^ 2)) + (orthoA α β k - Q / (2 * t ^ 2)) := by
      dsimp only [P, Q]; field_simp <;> ring
    rw [hid]
    calc |-(orthoB α β k - 2 - P / (4 * t ^ 2)) + (orthoA α β k - Q / (2 * t ^ 2))|
        ≤ |-(orthoB α β k - 2 - P / (4 * t ^ 2))| + |orthoA α β k - Q / (2 * t ^ 2)| :=
          abs_add_le _ _
      _ = |orthoB α β k - 2 - P / (4 * t ^ 2)| + |orthoA α β k - Q / (2 * t ^ 2)| := by
          rw [abs_neg]
      _ ≤ ((16 * C_num ^ 2 + 12 * |P| * (1 + |s|) + 4 * Q ^ 2) +
            (16 * |Q| * (1 + |s|) + 8 * |Q| * C_num)) / t ^ 3 := by
          rw [add_div]; linarith only [hB_lead, hA_lead]
      _ ≤ L₂' / t ^ 3 := div_le_div_of_nonneg_right hsum_le (by positivity)
  exact ⟨by linarith only [hA_le, hB_le, hC_le, abs_nonneg Q], hBm2, hC_bound, hplus, hminus⟩

lemma ortho_asymp {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ (L₁ L₂ M_coeff : ℝ), 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ 0 < M_coeff ∧
      (∀ k : ℕ, |orthoA α β k| + |orthoB α β k| + |orthoC α β k| ≤ M_coeff) ∧
      (∀ k : ℕ, |orthoB α β k - 2| ≤ L₁ / ((k : ℝ) + 2) ^ 2) ∧
      (∀ k : ℕ, |orthoC α β k + 1| ≤ L₂ / ((k : ℝ) + 2) ^ 3) ∧
      (∀ k : ℕ, |orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2| ≤
        L₂ / ((k : ℝ) + 2) ^ 3) ∧
      (∀ k : ℕ, |-(orthoB α β k - 2) + orthoA α β k + (β ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2| ≤
        L₂ / ((k : ℝ) + 2) ^ 3) := by
  obtain ⟨K₀, L₁', L₂', M', hL1', hL2', hM', htail⟩ := ortho_asymp_large hα hβ
  let S : Finset ℕ := Finset.range (K₀ + 1)
  let M_coeff : ℝ := M' + ∑ k ∈ S, (|orthoA α β k| + |orthoB α β k| + |orthoC α β k|)
  let L₁ : ℝ := L₁' + ∑ k ∈ S, |orthoB α β k - 2| * ((k : ℝ) + 2) ^ 2
  let L₂ : ℝ := L₂' + ∑ k ∈ S,
    (|orthoC α β k + 1| +
     |orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2| +
     |-(orthoB α β k - 2) + orthoA α β k + (β ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2|) *
      ((k : ℝ) + 2) ^ 3
  have hS_M : 0 ≤ ∑ k ∈ S, (|orthoA α β k| + |orthoB α β k| + |orthoC α β k|) :=
    Finset.sum_nonneg (fun k _ => by positivity)
  have hS_L1 : 0 ≤ ∑ k ∈ S, |orthoB α β k - 2| * ((k : ℝ) + 2) ^ 2 :=
    Finset.sum_nonneg (fun k _ => by positivity)
  have hS_L2 : 0 ≤ ∑ k ∈ S,
    (|orthoC α β k + 1| +
     |orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2| +
     |-(orthoB α β k - 2) + orthoA α β k + (β ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2|) *
      ((k : ℝ) + 2) ^ 3 :=
    Finset.sum_nonneg (fun k _ => by positivity)
  refine ⟨L₁, L₂, M_coeff, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : K₀ + 1 ≤ k
    · linarith only [(htail k hk).1, hS_M]
    · have hmem : k ∈ S := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun j => |orthoA α β j| + |orthoB α β j| + |orthoC α β j|)
        (fun j _ => by positivity) hmem
      linarith only [hle, hM']
  · intro k
    by_cases hk : K₀ + 1 ≤ k
    · exact (htail k hk).2.1.trans (div_le_div_of_nonneg_right (by linarith only [hS_L1]) (by positivity))
    · have hmem : k ∈ S := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun j => |orthoB α β j - 2| * ((j : ℝ) + 2) ^ 2)
        (fun j _ => by positivity) hmem
      rw [le_div_iff₀ (by positivity)]
      linarith only [hle, hL1']
  · intro k
    by_cases hk : K₀ + 1 ≤ k
    · exact (htail k hk).2.2.1.trans (div_le_div_of_nonneg_right (by linarith only [hS_L2]) (by positivity))
    · have hmem : k ∈ S := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (f := fun j => (|orthoC α β j + 1| +
          |orthoB α β j - 2 + orthoA α β j - (α ^ 2 - 1 / 4) / ((j : ℝ) + 2) ^ 2| +
          |-(orthoB α β j - 2) + orthoA α β j + (β ^ 2 - 1 / 4) / ((j : ℝ) + 2) ^ 2|) * ((j : ℝ) + 2) ^ 3)
        (fun j _ => by positivity) hmem
      rw [le_div_iff₀ (by positivity)]
      have h1 : |orthoC α β k + 1| * ((k : ℝ) + 2) ^ 3 ≤
          (|orthoC α β k + 1| +
            |orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2| +
            |-(orthoB α β k - 2) + orthoA α β k + (β ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2|) * ((k : ℝ) + 2) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg (orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2), abs_nonneg (-(orthoB α β k - 2) + orthoA α β k + (β ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2)]) (by positivity)
      linarith only [h1, hle, hL2']
  · intro k
    by_cases hk : K₀ + 1 ≤ k
    · exact (htail k hk).2.2.2.1.trans (div_le_div_of_nonneg_right (by linarith only [hS_L2]) (by positivity))
    · have hmem : k ∈ S := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (f := fun j => (|orthoC α β j + 1| +
          |orthoB α β j - 2 + orthoA α β j - (α ^ 2 - 1 / 4) / ((j : ℝ) + 2) ^ 2| +
          |-(orthoB α β j - 2) + orthoA α β j + (β ^ 2 - 1 / 4) / ((j : ℝ) + 2) ^ 2|) * ((j : ℝ) + 2) ^ 3)
        (fun j _ => by positivity) hmem
      rw [le_div_iff₀ (by positivity)]
      have h1 : |orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2| * ((k : ℝ) + 2) ^ 3 ≤
          (|orthoC α β k + 1| +
            |orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2| +
            |-(orthoB α β k - 2) + orthoA α β k + (β ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2|) * ((k : ℝ) + 2) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg (orthoC α β k + 1), abs_nonneg (-(orthoB α β k - 2) + orthoA α β k + (β ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2)]) (by positivity)
      linarith only [h1, hle, hL2']
  · intro k
    by_cases hk : K₀ + 1 ≤ k
    · exact (htail k hk).2.2.2.2.trans (div_le_div_of_nonneg_right (by linarith only [hS_L2]) (by positivity))
    · have hmem : k ∈ S := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (f := fun j => (|orthoC α β j + 1| +
          |orthoB α β j - 2 + orthoA α β j - (α ^ 2 - 1 / 4) / ((j : ℝ) + 2) ^ 2| +
          |-(orthoB α β j - 2) + orthoA α β j + (β ^ 2 - 1 / 4) / ((j : ℝ) + 2) ^ 2|) * ((j : ℝ) + 2) ^ 3)
        (fun j _ => by positivity) hmem
      rw [le_div_iff₀ (by positivity)]
      have h1 : |-(orthoB α β k - 2) + orthoA α β k + (β ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2| * ((k : ℝ) + 2) ^ 3 ≤
          (|orthoC α β k + 1| +
            |orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2| +
            |-(orthoB α β k - 2) + orthoA α β k + (β ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2|) * ((k : ℝ) + 2) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg (orthoC α β k + 1), abs_nonneg (orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2)]) (by positivity)
      linarith only [h1, hle, hL2']

/-! Section 5: Abstract Chebyshev-energy polynomial barriers -/

lemma rpow_first_diff_bounds {r : ℝ} (hr : 1 ≤ r) (t : ℝ) (ht : 0 < t) :
    r * t ^ (r - 1) ≤ (t + 1) ^ r - t ^ r ∧ (t + 1) ^ r - t ^ r ≤ r * (t + 1) ^ (r - 1) := by
  have hcont : ContinuousOn (fun s : ℝ => s ^ r) (Set.Icc t (t + 1)) := by
    apply ContinuousOn.rpow_const continuousOn_id
    intro s hs; left; change s ≠ 0; linarith [hs.1]
  have hderiv : ∀ s ∈ Set.Ioo t (t + 1), HasDerivAt (fun z : ℝ => z ^ r) (r * s ^ (r - 1)) s := by
    intro s hs
    exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [hs.1]))
  obtain ⟨ξ, ⟨hξ1, hξ2⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ r)
    (fun s => r * s ^ (r - 1)) (by linarith) hcont hderiv
  have heq : (t + 1) ^ r - t ^ r = r * ξ ^ (r - 1) := by
    rw [show (t + 1) - t = (1 : ℝ) by ring, div_one] at hslope
    exact hslope.symm
  rw [heq]
  have hr1 : 0 ≤ r - 1 := by linarith
  exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hξ1.le hr1) (by linarith),
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hξ2.le hr1) (by linarith)⟩

lemma rpow_second_diff_lb {r : ℝ} (hr : 1 ≤ r) (k : ℕ) :
    let f : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ r
    let g : ℕ → ℝ := fun j => f (j + 1) - f j
    r * (r - 1) * ((k : ℝ) + 2) ^ (r - 2) ≤
      (g (k + 1) - g k) + 2 * r * (r - 1) * |r - 2| * ((k : ℝ) + 2) ^ (r - 3) := by
  intro f g
  let t : ℝ := (k : ℝ) + 1
  have ht : 1 ≤ t := by dsimp only [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let h : ℝ → ℝ := fun s => (s + 1) ^ r - s ^ r
  have hcont : ContinuousOn h (Set.Icc t (t + 1)) := by
    apply ContinuousOn.sub
    · apply ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const)
      intro s hs; left; change s + 1 ≠ 0; linarith [hs.1]
    · apply ContinuousOn.rpow_const continuousOn_id
      intro s hs; left; change s ≠ 0; linarith [hs.1]
  have hderiv : ∀ s ∈ Set.Ioo t (t + 1),
      HasDerivAt h (r * (s + 1) ^ (r - 1) - r * s ^ (r - 1)) s := by
    intro s hs
    have h1 : HasDerivAt (fun z : ℝ => (z + 1) ^ r) (r * (s + 1) ^ (r - 1) * 1) s :=
      (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hs.1]))).comp s
        ((hasDerivAt_id s).add_const 1)
    rw [mul_one] at h1
    exact h1.sub (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hs.1])))
  obtain ⟨ξ, ⟨hξ1, hξ2⟩, hslope1⟩ := exists_hasDerivAt_eq_slope h
    (fun s => r * (s + 1) ^ (r - 1) - r * s ^ (r - 1)) (by linarith) hcont hderiv
  have hgdiff : g (k + 1) - g k = r * ((ξ + 1) ^ (r - 1) - ξ ^ (r - 1)) := by
    have hLHS : h (t + 1) - h t = g (k + 1) - g k := by
      dsimp only [h, g, f, t]; push_cast
      ring_nf
    rw [show (t + 1) - t = (1 : ℝ) by ring, div_one] at hslope1
    linarith
  have hcont2 : ContinuousOn (fun s : ℝ => s ^ (r - 1)) (Set.Icc ξ (ξ + 1)) := by
    apply ContinuousOn.rpow_const continuousOn_id
    intro s hs; left; change s ≠ 0; linarith [hs.1]
  have hderiv2 : ∀ s ∈ Set.Ioo ξ (ξ + 1),
      HasDerivAt (fun z : ℝ => z ^ (r - 1)) ((r - 1) * s ^ (r - 2)) s := by
    intro s hs
    have hd := Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl (by linarith [hs.1] : s ≠ 0))
    rwa [show r - 1 - 1 = r - 2 by ring] at hd
  obtain ⟨ζ, ⟨hζ1, hζ2⟩, hslope2⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ (r - 1))
    (fun s => (r - 1) * s ^ (r - 2)) (by linarith) hcont2 hderiv2
  rw [show (ξ + 1) - ξ = (1 : ℝ) by ring, div_one] at hslope2
  have hgd : g (k + 1) - g k = r * (r - 1) * ζ ^ (r - 2) := by
    rw [hgdiff, ← hslope2]; ring
  rw [hgd]
  have hrr : 0 ≤ r * (r - 1) := mul_nonneg (by linarith) (by linarith)
  suffices hmain : (t + 1) ^ (r - 2) - ζ ^ (r - 2) ≤ 2 * |r - 2| * (t + 1) ^ (r - 3) by
    have ht1 : (k : ℝ) + 2 = t + 1 := by dsimp only [t]; ring
    rw [ht1]
    nlinarith
  have hζ_lb : t < ζ := by linarith
  have hζ_ub : ζ < t + 2 := by linarith
  by_cases hrc : r < 2
  · by_cases hζc : ζ ≤ t + 1
    · have hle : (t + 1) ^ (r - 2) ≤ ζ ^ (r - 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hζc (by linarith)
      have hnn : 0 ≤ 2 * |r - 2| * (t + 1) ^ (r - 3) := by positivity
      linarith
    · push_neg at hζc
      have hcont3 : ContinuousOn (fun s : ℝ => s ^ (r - 2)) (Set.Icc (t + 1) ζ) := by
        apply ContinuousOn.rpow_const continuousOn_id
        intro s hs; left; change s ≠ 0; linarith [hs.1]
      have hderiv3 : ∀ s ∈ Set.Ioo (t + 1) ζ,
          HasDerivAt (fun z : ℝ => z ^ (r - 2)) ((r - 2) * s ^ (r - 3)) s := by
        intro s hs
        have hd := Real.hasDerivAt_rpow_const (p := r - 2) (Or.inl (by linarith [hs.1] : s ≠ 0))
        rwa [show r - 2 - 1 = r - 3 by ring] at hd
      obtain ⟨η, ⟨hη1, _⟩, hslope3⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ (r - 2))
        (fun s => (r - 2) * s ^ (r - 3)) hζc hcont3 hderiv3
      have heq3 : (t + 1) ^ (r - 2) - ζ ^ (r - 2) = (ζ - (t + 1)) * ((2 - r) * η ^ (r - 3)) := by
        have hnz : ζ - (t + 1) ≠ 0 := by linarith
        rw [eq_div_iff hnz] at hslope3
        linarith
      rw [heq3, abs_of_neg (by linarith : r - 2 < 0)]
      have hη_le : η ^ (r - 3) ≤ (t + 1) ^ (r - 3) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hη1.le (by linarith)
      have hgap : ζ - (t + 1) ≤ 1 := by linarith
      have h2r : 0 ≤ 2 - r := by linarith
      have hη_nn : 0 ≤ η ^ (r - 3) := Real.rpow_nonneg (by linarith) _
      have ht1_nn : 0 ≤ (t + 1) ^ (r - 3) := Real.rpow_nonneg (by linarith) _
      have hmul : (ζ - (t + 1)) * ((2 - r) * η ^ (r - 3)) ≤ 1 * ((2 - r) * (t + 1) ^ (r - 3)) :=
        mul_le_mul hgap (mul_le_mul_of_nonneg_left hη_le h2r) (mul_nonneg h2r hη_nn) zero_le_one
      linarith [mul_nonneg h2r ht1_nn]
  · push_neg at hrc
    by_cases hζc : t + 1 ≤ ζ
    · have hle : (t + 1) ^ (r - 2) ≤ ζ ^ (r - 2) :=
        Real.rpow_le_rpow (by linarith) hζc (by linarith)
      have hnn : 0 ≤ 2 * |r - 2| * (t + 1) ^ (r - 3) := by positivity
      linarith
    · push_neg at hζc
      have hcont3 : ContinuousOn (fun s : ℝ => s ^ (r - 2)) (Set.Icc ζ (t + 1)) := by
        apply ContinuousOn.rpow_const continuousOn_id
        intro s hs; left; change s ≠ 0; linarith [hs.1]
      have hderiv3 : ∀ s ∈ Set.Ioo ζ (t + 1),
          HasDerivAt (fun z : ℝ => z ^ (r - 2)) ((r - 2) * s ^ (r - 3)) s := by
        intro s hs
        have hd := Real.hasDerivAt_rpow_const (p := r - 2) (Or.inl (by linarith [hs.1] : s ≠ 0))
        rwa [show r - 2 - 1 = r - 3 by ring] at hd
      obtain ⟨η, ⟨hη1, hη2⟩, hslope3⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ (r - 2))
        (fun s => (r - 2) * s ^ (r - 3)) hζc hcont3 hderiv3
      have heq3 : (t + 1) ^ (r - 2) - ζ ^ (r - 2) = ((t + 1) - ζ) * ((r - 2) * η ^ (r - 3)) := by
        have hnz : (t + 1) - ζ ≠ 0 := by linarith
        rw [eq_div_iff hnz] at hslope3
        linarith
      rw [heq3, abs_of_nonneg (by linarith : 0 ≤ r - 2)]
      have hη_bound : η ^ (r - 3) ≤ 2 * (t + 1) ^ (r - 3) := by
        by_cases hr3 : 3 ≤ r
        · have hle := Real.rpow_le_rpow (by linarith) hη2.le (by linarith : 0 ≤ r - 3)
          linarith [Real.rpow_pos_of_pos (by linarith : 0 < t + 1) (r - 3)]
        · push_neg at hr3
          have hle1 : η ^ (r - 3) ≤ t ^ (r - 3) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
          have hratio : t / (t + 1) ≥ 1 / 2 := by
            rw [ge_iff_le, le_div_iff₀ (by linarith)]; linarith
          have hpow : (t / (t + 1)) ^ (r - 3) ≤ (1 / 2 : ℝ) ^ (r - 3) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hratio (by linarith)
          have h2 : (1 / 2 : ℝ) ^ (r - 3) ≤ 2 := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
              ← Real.rpow_neg (by norm_num)]
            calc (2 : ℝ) ^ (-(r - 3)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := Real.rpow_one 2
          have hmul : t ^ (r - 3) = (t / (t + 1)) ^ (r - 3) * (t + 1) ^ (r - 3) := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            congr 1; field_simp
          rw [hmul] at hle1
          nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < t + 1) (r - 3)]
      have hgap : (t + 1) - ζ ≤ 1 := by linarith
      have hη_nn : 0 ≤ η ^ (r - 3) := Real.rpow_nonneg (by linarith) _
      have hnn : 0 ≤ (r - 2) * η ^ (r - 3) := mul_nonneg (by linarith) hη_nn
      nlinarith

lemma barrier_hom {x M L r : ℝ} (hx : |x| ≤ 1) (hM : 0 ≤ M) (hL : 0 ≤ L) (hr : 1 ≤ r)
    (hMr : M ≤ r * (r - 1)) (u η : ℕ → ℝ) (N : ℕ)
    (hrec : ∀ k < N, u (k + 2) = 2 * x * u (k + 1) - u k + η k)
    (hη : ∀ k < N, |η k| ≤ (M / ((k : ℝ) + 2) ^ 2 + L / ((k : ℝ) + 2) ^ 3) *
      max |u (k + 1)| |u k|) :
    let Ltot : ℝ := (2 * r * (r - 1) * |r - 2| + L) / r
    let C : ℝ := |u 0| + |u 1|
    let W : ℕ → ℝ := fun k => ∏ j ∈ Finset.range k, (1 + Ltot / ((j : ℝ) + 2) ^ 2)
    ∀ k ≤ N,
      |u k| ≤ C * W k * ((k : ℝ) + 1) ^ r ∧
      |u (k + 1)| ≤ C * W k * ((k : ℝ) + 2) ^ r ∧
      energy x (u (k + 1)) (u k) ≤
        (C * W k * (((k : ℝ) + 2) ^ r - ((k : ℝ) + 1) ^ r)) ^ 2 := by
  intro Ltot C W
  have hLtot : 0 ≤ Ltot := by
    dsimp only [Ltot]
    have h1 : 0 ≤ r * (r - 1) := mul_nonneg (by linarith) (by linarith)
    positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hW_ge : ∀ k, 1 ≤ W k := by
    intro k
    induction k with
    | zero => simp [W]
    | succ m ih =>
      dsimp only [W] at ih ⊢
      rw [Finset.prod_range_succ]
      have : 0 ≤ Ltot / ((m : ℝ) + 2) ^ 2 := by positivity
      nlinarith
  have hW_pos : ∀ k, 0 < W k := fun k => lt_of_lt_of_le zero_lt_one (hW_ge k)
  intro k hk
  induction k with
  | zero =>
    have hW0 : W 0 = 1 := by simp [W]
    rw [hW0, mul_one]
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
    have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ r := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
    refine ⟨by dsimp only [C]; linarith [abs_nonneg (u 1)], ?_, ?_⟩
    · have : |u 1| ≤ C := by dsimp only [C]; linarith [abs_nonneg (u 0)]
      nlinarith
    · calc energy x (u 1) (u 0) ≤ (|u 1| + |u 0|) ^ 2 := energy_le_add_sq x (u 1) (u 0) hx
        _ = C ^ 2 := by dsimp only [C]; ring
        _ ≤ (C * ((2 : ℝ) ^ r - 1)) ^ 2 := by
            have : C ≤ C * ((2 : ℝ) ^ r - 1) := by nlinarith
            nlinarith
  | succ k ih =>
    obtain ⟨huk, huk1, hek⟩ := ih (by omega)
    let g : ℕ → ℝ := fun j => ((j : ℝ) + 2) ^ r - ((j : ℝ) + 1) ^ r
    have hgk_nn : 0 ≤ g k := by
      dsimp only [g]
      have h1 := (rpow_first_diff_bounds hr ((k : ℝ) + 1) (by positivity)).1
      rw [show ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 by ring] at h1
      linarith [mul_nonneg (by linarith : 0 ≤ r) (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (r - 1))]
    have hgk1_lb : r * ((k : ℝ) + 2) ^ (r - 1) ≤ g (k + 1) := by
      have h := (rpow_first_diff_bounds hr ((k : ℝ) + 2) (by positivity)).1
      dsimp only [g]; push_cast
      rw [show (k : ℝ) + 1 + 2 = (k : ℝ) + 2 + 1 by ring, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      exact h
    have hmax : max |u (k + 1)| |u k| ≤ C * W k * ((k : ℝ) + 2) ^ r := by
      apply max_le huk1
      exact huk.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
        (mul_nonneg hC (hW_pos k).le))
    have hη_le : |η k| ≤ C * W k * (M * ((k : ℝ) + 2) ^ (r - 2) + L * ((k : ℝ) + 2) ^ (r - 3)) := by
      calc |η k| ≤ (M / ((k : ℝ) + 2) ^ 2 + L / ((k : ℝ) + 2) ^ 3) * max |u (k + 1)| |u k| :=
            hη k (by omega)
        _ ≤ (M / ((k : ℝ) + 2) ^ 2 + L / ((k : ℝ) + 2) ^ 3) * (C * W k * ((k : ℝ) + 2) ^ r) :=
            mul_le_mul_of_nonneg_left hmax (by positivity)
        _ = C * W k * (M * (((k : ℝ) + 2) ^ r / ((k : ℝ) + 2) ^ 2) +
              L * (((k : ℝ) + 2) ^ r / ((k : ℝ) + 2) ^ 3)) := by ring
        _ = C * W k * (M * ((k : ℝ) + 2) ^ (r - 2) + L * ((k : ℝ) + 2) ^ (r - 3)) := by
            have ht : (0 : ℝ) < (k : ℝ) + 2 := by positivity
            rw [show ((k : ℝ) + 2) ^ (2 : ℕ) = ((k : ℝ) + 2) ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
              show ((k : ℝ) + 2) ^ (3 : ℕ) = ((k : ℝ) + 2) ^ (3 : ℝ) from (Real.rpow_natCast _ 3).symm,
              ← Real.rpow_sub ht, ← Real.rpow_sub ht]
    have hsd := rpow_second_diff_lb hr k
    dsimp only at hsd
    have hstep_sum : g k + (M * ((k : ℝ) + 2) ^ (r - 2) + L * ((k : ℝ) + 2) ^ (r - 3)) ≤
        (1 + Ltot / ((k : ℝ) + 2) ^ 2) * g (k + 1) := by
      have h1 : M * ((k : ℝ) + 2) ^ (r - 2) ≤ r * (r - 1) * ((k : ℝ) + 2) ^ (r - 2) :=
        mul_le_mul_of_nonneg_right hMr (by positivity)
      have h2 : ((k : ℝ) + 2) ^ (r - 3) ≤ g (k + 1) / (r * ((k : ℝ) + 2) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have ht : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have heq : ((k : ℝ) + 2) ^ (r - 3) * (r * ((k : ℝ) + 2) ^ 2) =
            r * ((k : ℝ) + 2) ^ (r - 1) := by
          rw [mul_comm r, ← mul_assoc,
            show ((k : ℝ) + 2) ^ (2 : ℕ) = ((k : ℝ) + 2) ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
            ← Real.rpow_add ht]
          ring_nf
        linarith
      have h3 : (2 * r * (r - 1) * |r - 2| + L) * ((k : ℝ) + 2) ^ (r - 3) ≤
          (Ltot / ((k : ℝ) + 2) ^ 2) * g (k + 1) := by
        have hnn : 0 ≤ 2 * r * (r - 1) * |r - 2| + L := by
          have : 0 ≤ r * (r - 1) := mul_nonneg (by linarith) (by linarith)
          positivity
        calc (2 * r * (r - 1) * |r - 2| + L) * ((k : ℝ) + 2) ^ (r - 3)
            ≤ (2 * r * (r - 1) * |r - 2| + L) * (g (k + 1) / (r * ((k : ℝ) + 2) ^ 2)) :=
              mul_le_mul_of_nonneg_left h2 hnn
          _ = (Ltot / ((k : ℝ) + 2) ^ 2) * g (k + 1) := by dsimp only [Ltot]; field_simp
      have hsd' : r * (r - 1) * ((k : ℝ) + 2) ^ (r - 2) ≤
          (g (k + 1) - g k) + 2 * r * (r - 1) * |r - 2| * ((k : ℝ) + 2) ^ (r - 3) := by
        have hgg1 : ((k + 1 + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 := by push_cast; ring
        have hgg2 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
        rw [hgg1, hgg2] at hsd
        have hgg3 : g (k + 1) - g k =
            ((k : ℝ) + 3) ^ r - ((k : ℝ) + 2) ^ r - (((k : ℝ) + 2) ^ r - ((k : ℝ) + 1) ^ r) := by
          dsimp only [g]; push_cast
          rw [show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
        rw [hgg3]
        exact hsd
      linarith
    have hWsucc : W (k + 1) = W k * (1 + Ltot / ((k : ℝ) + 2) ^ 2) := by
      dsimp only [W]; rw [Finset.prod_range_succ]
    have hR : C * W k * g k + (C * W k * (M * ((k : ℝ) + 2) ^ (r - 2) + L * ((k : ℝ) + 2) ^ (r - 3))) ≤
        C * W (k + 1) * g (k + 1) := by
      rw [hWsucc]
      have : C * W k * g k + C * W k * (M * ((k : ℝ) + 2) ^ (r - 2) + L * ((k : ℝ) + 2) ^ (r - 3)) =
          C * W k * (g k + (M * ((k : ℝ) + 2) ^ (r - 2) + L * ((k : ℝ) + 2) ^ (r - 3))) := by ring
      rw [this]
      calc C * W k * (g k + (M * ((k : ℝ) + 2) ^ (r - 2) + L * ((k : ℝ) + 2) ^ (r - 3)))
          ≤ C * W k * ((1 + Ltot / ((k : ℝ) + 2) ^ 2) * g (k + 1)) :=
            mul_le_mul_of_nonneg_left hstep_sum (mul_nonneg hC (hW_pos k).le)
        _ = C * (W k * (1 + Ltot / ((k : ℝ) + 2) ^ 2)) * g (k + 1) := by ring
    have he_next : energy x (u (k + 2)) (u (k + 1)) ≤ (C * W (k + 1) * g (k + 1)) ^ 2 := by
      have hs := energy_step x (u (k + 1)) (u k) (C * W k * g k) (η k)
        (C * W k * (M * ((k : ℝ) + 2) ^ (r - 2) + L * ((k : ℝ) + 2) ^ (r - 3)))
        hx (mul_nonneg (mul_nonneg hC (hW_pos k).le) hgk_nn) hek hη_le
      rw [← hrec k (by omega)] at hs
      have hnn1 : 0 ≤ C * W k * g k +
          C * W k * (M * ((k : ℝ) + 2) ^ (r - 2) + L * ((k : ℝ) + 2) ^ (r - 3)) := by
        have : 0 ≤ M * ((k : ℝ) + 2) ^ (r - 2) + L * ((k : ℝ) + 2) ^ (r - 3) := by positivity
        exact add_nonneg (mul_nonneg (mul_nonneg hC (hW_pos k).le) hgk_nn)
          (mul_nonneg (mul_nonneg hC (hW_pos k).le) this)
      exact hs.trans (pow_le_pow_left₀ hnn1 hR 2)
    have hW_mono : W k ≤ W (k + 1) := by
      rw [hWsucc]
      have : 0 ≤ Ltot / ((k : ℝ) + 2) ^ 2 := by positivity
      nlinarith [hW_pos k]
    have huk1' : |u (k + 1)| ≤ C * W (k + 1) * (((k + 1 : ℕ) : ℝ) + 1) ^ r := by
      push_cast
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      exact huk1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hW_mono hC) (by positivity))
    have hgk1_nn : 0 ≤ g (k + 1) := le_trans (by positivity) hgk1_lb
    have huk2 : |u (k + 2)| ≤ C * W (k + 1) * (((k + 1 : ℕ) : ℝ) + 2) ^ r := by
      have habs := energy_abs_le x (u (k + 2)) (u (k + 1)) (C * W (k + 1) * g (k + 1))
        hx (mul_nonneg (mul_nonneg hC (hW_pos (k + 1)).le) hgk1_nn) he_next
      have hsum : C * W (k + 1) * (((k + 1 : ℕ) : ℝ) + 1) ^ r + C * W (k + 1) * g (k + 1) =
          C * W (k + 1) * (((k + 1 : ℕ) : ℝ) + 2) ^ r := by
        dsimp only [g]; push_cast; ring
      linarith
    exact ⟨huk1', huk2, he_next⟩

lemma barrier_pert {x M L r ε C_p C_0 : ℝ} (hx : |x| ≤ 1) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hr : 1 ≤ r) (hMr : M ≤ r * (r - 1)) (hε : 0 ≤ ε) (hCp : 0 ≤ C_p) (hC0 : 0 < C_0)
    (d η : ℕ → ℝ) (N : ℕ) (hsmall : C_0 * ε * ((N : ℝ) + 2) ^ 2 ≤ 1)
    (hrec : ∀ k < N, d (k + 2) = 2 * x * d (k + 1) - d k + η k)
    (hη : ∀ k < N, |η k| ≤ (M / ((k : ℝ) + 2) ^ 2 + L / ((k : ℝ) + 2) ^ 3 + C_0 * ε) *
      max |d (k + 1)| |d k| + C_p * ε * ((k : ℝ) + 2) ^ r)
    (A : ℝ) (hA0 : |d 0| + |d 1| ≤ A * ε) (hAp : C_p ≤ A) :
    let r' : ℝ := r + 2
    let Ltot : ℝ := (2 * r' * (r' - 1) * |r' - 2| + L) / r'
    let W : ℕ → ℝ := fun k => ∏ j ∈ Finset.range k, (1 + Ltot / ((j : ℝ) + 2) ^ 2)
    ∀ k ≤ N,
      |d k| ≤ A * ε * W k * ((k : ℝ) + 1) ^ r' ∧
      |d (k + 1)| ≤ A * ε * W k * ((k : ℝ) + 2) ^ r' ∧
      energy x (d (k + 1)) (d k) ≤
        (A * ε * W k * (((k : ℝ) + 2) ^ r' - ((k : ℝ) + 1) ^ r')) ^ 2 := by
  intro r' Ltot W
  have hr' : 1 ≤ r' := by dsimp only [r']; linarith
  have hA : 0 ≤ A := le_trans hCp hAp
  have hAε : 0 ≤ A * ε := mul_nonneg hA hε
  have hLtot : 0 ≤ Ltot := by
    dsimp only [Ltot]
    have h1 : 0 ≤ r' * (r' - 1) := mul_nonneg (by linarith) (by linarith)
    positivity
  have hW_ge : ∀ k, 1 ≤ W k := by
    intro k
    induction k with
    | zero => simp [W]
    | succ m ih =>
      dsimp only [W] at ih ⊢
      rw [Finset.prod_range_succ]
      have : 0 ≤ Ltot / ((m : ℝ) + 2) ^ 2 := by positivity
      nlinarith
  have hW_pos : ∀ k, 0 < W k := fun k => lt_of_lt_of_le zero_lt_one (hW_ge k)
  intro k hk
  induction k with
  | zero =>
    have hW0 : W 0 = 1 := by simp [W]
    rw [hW0, mul_one]
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
    have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r' := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ r' := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr'
    refine ⟨by linarith [abs_nonneg (d 1)], ?_, ?_⟩
    · have : |d 1| ≤ A * ε := by linarith [abs_nonneg (d 0)]
      nlinarith
    · calc energy x (d 1) (d 0) ≤ (|d 1| + |d 0|) ^ 2 := energy_le_add_sq x (d 1) (d 0) hx
        _ ≤ (A * ε) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ ≤ (A * ε * ((2 : ℝ) ^ r' - 1)) ^ 2 := by
            have : A * ε ≤ A * ε * ((2 : ℝ) ^ r' - 1) := by nlinarith
            nlinarith
  | succ k ih =>
    obtain ⟨hdk, hdk1, hek⟩ := ih (by omega)
    let g : ℕ → ℝ := fun j => ((j : ℝ) + 2) ^ r' - ((j : ℝ) + 1) ^ r'
    have hgk_nn : 0 ≤ g k := by
      dsimp only [g]
      have h1 := (rpow_first_diff_bounds hr' ((k : ℝ) + 1) (by positivity)).1
      rw [show ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 by ring] at h1
      linarith [mul_nonneg (by linarith : 0 ≤ r') (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (r' - 1))]
    have hgk1_lb : r' * ((k : ℝ) + 2) ^ (r' - 1) ≤ g (k + 1) := by
      have h := (rpow_first_diff_bounds hr' ((k : ℝ) + 2) (by positivity)).1
      dsimp only [g]; push_cast
      rw [show (k : ℝ) + 1 + 2 = (k : ℝ) + 2 + 1 by ring, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      exact h
    have hmax : max |d (k + 1)| |d k| ≤ A * ε * W k * ((k : ℝ) + 2) ^ r' := by
      apply max_le hdk1
      exact hdk.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
        (mul_nonneg hAε (hW_pos k).le))
    have hsm_k : C_0 * ε * ((k : ℝ) + 2) ^ 2 ≤ 1 := by
      have hkn : (k : ℝ) + 2 ≤ (N : ℝ) + 2 := by
        have : k ≤ N := by omega
        exact_mod_cast Nat.add_le_add_right this 2
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkn 2)
        (mul_nonneg hC0.le hε)).trans hsmall
    have ht : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hr'm2 : r' - 2 = r := by dsimp only [r']; ring
    have hη_le : |η k| ≤ A * ε * W k *
        ((M + 2) * ((k : ℝ) + 2) ^ (r' - 2) + L * ((k : ℝ) + 2) ^ (r' - 3)) := by
      have h1 : (M / ((k : ℝ) + 2) ^ 2 + L / ((k : ℝ) + 2) ^ 3 + C_0 * ε) *
          max |d (k + 1)| |d k| ≤
          A * ε * W k * ((M + 1) * ((k : ℝ) + 2) ^ (r' - 2) + L * ((k : ℝ) + 2) ^ (r' - 3)) := by
        calc (M / ((k : ℝ) + 2) ^ 2 + L / ((k : ℝ) + 2) ^ 3 + C_0 * ε) * max |d (k + 1)| |d k|
            ≤ (M / ((k : ℝ) + 2) ^ 2 + L / ((k : ℝ) + 2) ^ 3 + C_0 * ε) *
                (A * ε * W k * ((k : ℝ) + 2) ^ r') :=
              mul_le_mul_of_nonneg_left hmax (by positivity)
          _ = A * ε * W k * (M * (((k : ℝ) + 2) ^ r' / ((k : ℝ) + 2) ^ 2) +
                L * (((k : ℝ) + 2) ^ r' / ((k : ℝ) + 2) ^ 3) +
                (C_0 * ε * ((k : ℝ) + 2) ^ 2) * (((k : ℝ) + 2) ^ r' / ((k : ℝ) + 2) ^ 2)) := by
              field_simp
          _ ≤ A * ε * W k * (M * (((k : ℝ) + 2) ^ r' / ((k : ℝ) + 2) ^ 2) +
                L * (((k : ℝ) + 2) ^ r' / ((k : ℝ) + 2) ^ 3) +
                1 * (((k : ℝ) + 2) ^ r' / ((k : ℝ) + 2) ^ 2)) := by
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg hAε (hW_pos k).le)
              gcongr
          _ = A * ε * W k * ((M + 1) * ((k : ℝ) + 2) ^ (r' - 2) + L * ((k : ℝ) + 2) ^ (r' - 3)) := by
              rw [show ((k : ℝ) + 2) ^ (2 : ℕ) = ((k : ℝ) + 2) ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
                show ((k : ℝ) + 2) ^ (3 : ℕ) = ((k : ℝ) + 2) ^ (3 : ℝ) from (Real.rpow_natCast _ 3).symm,
                ← Real.rpow_sub ht, ← Real.rpow_sub ht]
              ring
      have h2 : C_p * ε * ((k : ℝ) + 2) ^ r ≤ A * ε * W k * ((k : ℝ) + 2) ^ (r' - 2) := by
        rw [hr'm2]
        have hAW : C_p * ε ≤ A * ε * W k := by
          have h1 : C_p * ε ≤ A * ε := mul_le_mul_of_nonneg_right hAp hε
          exact h1.trans (le_mul_of_one_le_right hAε (hW_ge k))
        exact mul_le_mul_of_nonneg_right hAW (by positivity)
      calc |η k| ≤ (M / ((k : ℝ) + 2) ^ 2 + L / ((k : ℝ) + 2) ^ 3 + C_0 * ε) *
            max |d (k + 1)| |d k| + C_p * ε * ((k : ℝ) + 2) ^ r := hη k (by omega)
        _ ≤ A * ε * W k * ((M + 1) * ((k : ℝ) + 2) ^ (r' - 2) + L * ((k : ℝ) + 2) ^ (r' - 3)) +
            A * ε * W k * ((k : ℝ) + 2) ^ (r' - 2) := by linarith
        _ = A * ε * W k * ((M + 2) * ((k : ℝ) + 2) ^ (r' - 2) + L * ((k : ℝ) + 2) ^ (r' - 3)) := by ring
    have hM2 : M + 2 ≤ r' * (r' - 1) := by dsimp only [r']; nlinarith
    have hsd := rpow_second_diff_lb hr' k
    dsimp only at hsd
    have hstep_sum : g k + ((M + 2) * ((k : ℝ) + 2) ^ (r' - 2) + L * ((k : ℝ) + 2) ^ (r' - 3)) ≤
        (1 + Ltot / ((k : ℝ) + 2) ^ 2) * g (k + 1) := by
      have h1 : (M + 2) * ((k : ℝ) + 2) ^ (r' - 2) ≤ r' * (r' - 1) * ((k : ℝ) + 2) ^ (r' - 2) :=
        mul_le_mul_of_nonneg_right hM2 (by positivity)
      have h2 : ((k : ℝ) + 2) ^ (r' - 3) ≤ g (k + 1) / (r' * ((k : ℝ) + 2) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have heq : ((k : ℝ) + 2) ^ (r' - 3) * (r' * ((k : ℝ) + 2) ^ 2) =
            r' * ((k : ℝ) + 2) ^ (r' - 1) := by
          rw [mul_comm r', ← mul_assoc,
            show ((k : ℝ) + 2) ^ (2 : ℕ) = ((k : ℝ) + 2) ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
            ← Real.rpow_add ht]
          ring_nf
        linarith
      have h3 : (2 * r' * (r' - 1) * |r' - 2| + L) * ((k : ℝ) + 2) ^ (r' - 3) ≤
          (Ltot / ((k : ℝ) + 2) ^ 2) * g (k + 1) := by
        have hnn : 0 ≤ 2 * r' * (r' - 1) * |r' - 2| + L := by
          have : 0 ≤ r' * (r' - 1) := mul_nonneg (by linarith) (by linarith)
          positivity
        calc (2 * r' * (r' - 1) * |r' - 2| + L) * ((k : ℝ) + 2) ^ (r' - 3)
            ≤ (2 * r' * (r' - 1) * |r' - 2| + L) * (g (k + 1) / (r' * ((k : ℝ) + 2) ^ 2)) :=
              mul_le_mul_of_nonneg_left h2 hnn
          _ = (Ltot / ((k : ℝ) + 2) ^ 2) * g (k + 1) := by dsimp only [Ltot]; field_simp
      have hsd' : r' * (r' - 1) * ((k : ℝ) + 2) ^ (r' - 2) ≤
          (g (k + 1) - g k) + 2 * r' * (r' - 1) * |r' - 2| * ((k : ℝ) + 2) ^ (r' - 3) := by
        have hgg1 : ((k + 1 + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 := by push_cast; ring
        have hgg2 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
        rw [hgg1, hgg2] at hsd
        have hgg3 : g (k + 1) - g k =
            ((k : ℝ) + 3) ^ r' - ((k : ℝ) + 2) ^ r' - (((k : ℝ) + 2) ^ r' - ((k : ℝ) + 1) ^ r') := by
          dsimp only [g]; push_cast
          rw [show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
        rw [hgg3]
        exact hsd
      linarith
    have hWsucc : W (k + 1) = W k * (1 + Ltot / ((k : ℝ) + 2) ^ 2) := by
      dsimp only [W]; rw [Finset.prod_range_succ]
    have hR : A * ε * W k * g k +
        A * ε * W k * ((M + 2) * ((k : ℝ) + 2) ^ (r' - 2) + L * ((k : ℝ) + 2) ^ (r' - 3)) ≤
        A * ε * W (k + 1) * g (k + 1) := by
      rw [hWsucc]
      have : A * ε * W k * g k +
          A * ε * W k * ((M + 2) * ((k : ℝ) + 2) ^ (r' - 2) + L * ((k : ℝ) + 2) ^ (r' - 3)) =
          A * ε * W k * (g k + ((M + 2) * ((k : ℝ) + 2) ^ (r' - 2) + L * ((k : ℝ) + 2) ^ (r' - 3))) := by ring
      rw [this]
      calc A * ε * W k * (g k + ((M + 2) * ((k : ℝ) + 2) ^ (r' - 2) + L * ((k : ℝ) + 2) ^ (r' - 3)))
          ≤ A * ε * W k * ((1 + Ltot / ((k : ℝ) + 2) ^ 2) * g (k + 1)) :=
            mul_le_mul_of_nonneg_left hstep_sum (mul_nonneg hAε (hW_pos k).le)
        _ = A * ε * (W k * (1 + Ltot / ((k : ℝ) + 2) ^ 2)) * g (k + 1) := by ring
    have he_next : energy x (d (k + 2)) (d (k + 1)) ≤ (A * ε * W (k + 1) * g (k + 1)) ^ 2 := by
      have hs := energy_step x (d (k + 1)) (d k) (A * ε * W k * g k) (η k)
        (A * ε * W k * ((M + 2) * ((k : ℝ) + 2) ^ (r' - 2) + L * ((k : ℝ) + 2) ^ (r' - 3)))
        hx (mul_nonneg (mul_nonneg hAε (hW_pos k).le) hgk_nn) hek hη_le
      rw [← hrec k (by omega)] at hs
      have hnn1 : 0 ≤ A * ε * W k * g k +
          A * ε * W k * ((M + 2) * ((k : ℝ) + 2) ^ (r' - 2) + L * ((k : ℝ) + 2) ^ (r' - 3)) := by
        have : 0 ≤ (M + 2) * ((k : ℝ) + 2) ^ (r' - 2) + L * ((k : ℝ) + 2) ^ (r' - 3) := by positivity
        exact add_nonneg (mul_nonneg (mul_nonneg hAε (hW_pos k).le) hgk_nn)
          (mul_nonneg (mul_nonneg hAε (hW_pos k).le) this)
      exact hs.trans (pow_le_pow_left₀ hnn1 hR 2)
    have hW_mono : W k ≤ W (k + 1) := by
      rw [hWsucc]
      have : 0 ≤ Ltot / ((k : ℝ) + 2) ^ 2 := by positivity
      exact le_mul_of_one_le_right (hW_pos k).le (by linarith only [this])
    have hdk1' : |d (k + 1)| ≤ A * ε * W (k + 1) * (((k + 1 : ℕ) : ℝ) + 1) ^ r' := by
      push_cast
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      exact hdk1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hW_mono hAε) (by positivity))
    have hgk1_nn : 0 ≤ g (k + 1) :=
      le_trans (mul_nonneg (by linarith only [hr']) (Real.rpow_nonneg (by positivity) _)) hgk1_lb
    have hdk2 : |d (k + 2)| ≤ A * ε * W (k + 1) * (((k + 1 : ℕ) : ℝ) + 2) ^ r' := by
      have habs := energy_abs_le x (d (k + 2)) (d (k + 1)) (A * ε * W (k + 1) * g (k + 1))
        hx (mul_nonneg (mul_nonneg hAε (hW_pos (k + 1)).le) hgk1_nn) he_next
      have hsum : A * ε * W (k + 1) * (((k + 1 : ℕ) : ℝ) + 1) ^ r' + A * ε * W (k + 1) * g (k + 1) =
          A * ε * W (k + 1) * (((k + 1 : ℕ) : ℝ) + 2) ^ r' := by
        dsimp only [g]; push_cast; ring
      linarith only [habs, hdk1', hsum]
    exact ⟨hdk1', hdk2, he_next⟩

lemma interior_energy_hom {x M_all : ℝ} (hx : |x| < 1) (hM : 0 ≤ M_all)
    (u η : ℕ → ℝ) (K N : ℕ) (L₀ : ℝ) (hL0 : 0 ≤ L₀)
    (heK : energy x (u (K + 1)) (u K) ≤ L₀ ^ 2)
    (hrec : ∀ k, K ≤ k → k < N → u (k + 2) = 2 * x * u (k + 1) - u k + η k)
    (hη : ∀ k, K ≤ k → k < N →
      |η k| ≤ (M_all / ((k : ℝ) + 2) ^ 2) * max |u (k + 1)| |u k|) :
    let s : ℝ := Real.sqrt (1 - x ^ 2)
    ∀ k, K ≤ k → k ≤ N →
      energy x (u (k + 1)) (u k) ≤
        (L₀ * ∏ j ∈ Finset.Ico K k, (1 + M_all / (s * ((j : ℝ) + 2) ^ 2))) ^ 2 := by
  intro s k hk1 hk2
  have hs : 0 < s := Real.sqrt_pos.mpr (by nlinarith [sq_abs x, abs_nonneg x])
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
  induction d with
  | zero => simpa using heK
  | succ m ih =>
    have he_m := ih (by omega) (by omega)
    let P : ℝ := ∏ j ∈ Finset.Ico K (K + m), (1 + M_all / (s * ((j : ℝ) + 2) ^ 2))
    have hP : 0 ≤ P := Finset.prod_nonneg (fun j _ => by positivity)
    have hint := energy_interior x (u (K + m + 1)) (u (K + m)) (L₀ * P) hx
      (mul_nonneg hL0 hP) he_m
    have hmax : max |u (K + m + 1)| |u (K + m)| ≤ L₀ * P / s := max_le hint.1 hint.2
    have hη_le : |η (K + m)| ≤ (L₀ * P) * (M_all / (s * (((K + m : ℕ) : ℝ) + 2) ^ 2)) := by
      calc |η (K + m)| ≤ (M_all / (((K + m : ℕ) : ℝ) + 2) ^ 2) * max |u (K + m + 1)| |u (K + m)| :=
            hη (K + m) (by omega) (by omega)
        _ ≤ (M_all / (((K + m : ℕ) : ℝ) + 2) ^ 2) * (L₀ * P / s) :=
            mul_le_mul_of_nonneg_left hmax (by positivity)
        _ = (L₀ * P) * (M_all / (s * (((K + m : ℕ) : ℝ) + 2) ^ 2)) := by field_simp
    have hstep := energy_step x (u (K + m + 1)) (u (K + m)) (L₀ * P) (η (K + m))
      ((L₀ * P) * (M_all / (s * (((K + m : ℕ) : ℝ) + 2) ^ 2)))
      hx.le (mul_nonneg hL0 hP) he_m hη_le
    have hrec' : u (K + (m + 1) + 1) = 2 * x * u (K + m + 1) - u (K + m) + η (K + m) := by
      have := hrec (K + m) (by omega) (by omega)
      convert this using 2 <;> omega
    rw [← hrec'] at hstep
    rw [show K + (m + 1) = K + m + 1 by omega] at hstep ⊢
    rw [Finset.prod_Ico_succ_top (by omega)]
    change energy x (u (K + m + 1 + 1)) (u (K + m + 1)) ≤
      (L₀ * (P * (1 + M_all / (s * (((K + m : ℕ) : ℝ) + 2) ^ 2)))) ^ 2
    have heq : L₀ * (P * (1 + M_all / (s * (((K + m : ℕ) : ℝ) + 2) ^ 2))) =
        L₀ * P + L₀ * P * (M_all / (s * (((K + m : ℕ) : ℝ) + 2) ^ 2)) := by
      rw [mul_add, mul_one, mul_add, ← mul_assoc]
    rw [heq]
    exact hstep

lemma interior_energy_pert {x M_all C_0 ε F : ℝ} (hx : |x| < 1) (hM : 0 ≤ M_all)
    (hC0 : 0 ≤ C_0) (hε : 0 ≤ ε) (hF : 0 ≤ F)
    (d η : ℕ → ℝ) (K N : ℕ) (L₀ : ℝ) (hL0 : 0 ≤ L₀)
    (heK : energy x (d (K + 1)) (d K) ≤ L₀ ^ 2)
    (hrec : ∀ k, K ≤ k → k < N → d (k + 2) = 2 * x * d (k + 1) - d k + η k)
    (hη : ∀ k, K ≤ k → k < N →
      |η k| ≤ (M_all / ((k : ℝ) + 2) ^ 2 + C_0 * ε) * max |d (k + 1)| |d k| + F) :
    let s : ℝ := Real.sqrt (1 - x ^ 2)
    ∀ k, K ≤ k → k ≤ N →
      energy x (d (k + 1)) (d k) ≤
        ((L₀ + ((k - K : ℕ) : ℝ) * F) *
          ∏ j ∈ Finset.Ico K k, (1 + M_all / (s * ((j : ℝ) + 2) ^ 2) + C_0 * ε / s)) ^ 2 := by
  intro s k hk1 hk2
  have hs : 0 < s := Real.sqrt_pos.mpr (by nlinarith [sq_abs x, abs_nonneg x])
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
  induction m with
  | zero => simpa using heK
  | succ m ih =>
    have he_m := ih (by omega) (by omega)
    let P : ℝ := ∏ j ∈ Finset.Ico K (K + m), (1 + M_all / (s * ((j : ℝ) + 2) ^ 2) + C_0 * ε / s)
    have hP1 : 1 ≤ P := by
      dsimp only [P]
      refine Finset.induction_on (Finset.Ico K (K + m)) (by simp) ?_
      intro a t ha iht
      rw [Finset.prod_insert ha]
      have h1 : 1 ≤ 1 + M_all / (s * ((a : ℝ) + 2) ^ 2) + C_0 * ε / s := by
        have : 0 ≤ M_all / (s * ((a : ℝ) + 2) ^ 2) + C_0 * ε / s := by positivity
        linarith
      exact one_le_mul_of_one_le_of_one_le h1 iht
    have hP : 0 ≤ P := by linarith
    let Lm : ℝ := (L₀ + (m : ℝ) * F) * P
    have hLm : 0 ≤ Lm := mul_nonneg (by positivity) hP
    have he_m' : energy x (d (K + m + 1)) (d (K + m)) ≤ Lm ^ 2 := by
      simpa [Lm, P] using he_m
    have hint := energy_interior x (d (K + m + 1)) (d (K + m)) Lm hx hLm he_m'
    have hmax : max |d (K + m + 1)| |d (K + m)| ≤ Lm / s := max_le hint.1 hint.2
    let γ : ℝ := M_all / (s * (((K + m : ℕ) : ℝ) + 2) ^ 2) + C_0 * ε / s
    have hγ : 0 ≤ γ := by positivity
    have hη_le : |η (K + m)| ≤ Lm * γ + F := by
      calc |η (K + m)| ≤ (M_all / (((K + m : ℕ) : ℝ) + 2) ^ 2 + C_0 * ε) *
            max |d (K + m + 1)| |d (K + m)| + F := hη (K + m) (by omega) (by omega)
        _ ≤ (M_all / (((K + m : ℕ) : ℝ) + 2) ^ 2 + C_0 * ε) * (Lm / s) + F := by gcongr
        _ = Lm * γ + F := by dsimp only [γ]; field_simp
    have hstep := energy_step x (d (K + m + 1)) (d (K + m)) Lm (η (K + m)) (Lm * γ + F)
      hx.le hLm he_m' hη_le
    have hrec' : d (K + (m + 1) + 1) = 2 * x * d (K + m + 1) - d (K + m) + η (K + m) := by
      have := hrec (K + m) (by omega) (by omega)
      convert this using 2 <;> omega
    rw [← hrec'] at hstep
    have hR : Lm + (Lm * γ + F) ≤ (L₀ + ((m + 1 : ℕ) : ℝ) * F) * (P * (1 + γ)) := by
      dsimp only [Lm]
      push_cast
      have hP1g : 1 ≤ P * (1 + γ) := one_le_mul_of_one_le_of_one_le hP1 (by linarith)
      have h1 : F ≤ F * (P * (1 + γ)) := le_mul_of_one_le_right hF hP1g
      linarith only [h1]
    have hprod_eq : ∏ j ∈ Finset.Ico K (K + (m + 1)),
        (1 + M_all / (s * ((j : ℝ) + 2) ^ 2) + C_0 * ε / s) = P * (1 + γ) := by
      rw [show K + (m + 1) = K + m + 1 by omega, Finset.prod_Ico_succ_top (by omega)]
      dsimp only [P, γ]
      ring_nf
    rw [show K + (m + 1) - K = m + 1 by omega, hprod_eq]
    exact hstep.trans (pow_le_pow_left₀ (by positivity) hR 2)

/-! Section 6: Jacobi pointwise, interior, and weighted L2 upper bounds -/

def expPlus (α : ℝ) : ℝ := (1 + Real.sqrt (1 + 4 * |α ^ 2 - 1 / 4|)) / 2

lemma expPlus_ge_one (α : ℝ) : 1 ≤ expPlus α := by
  unfold expPlus
  have h : (1 : ℝ) ≤ Real.sqrt (1 + 4 * |α ^ 2 - 1 / 4|) := by
    rw [Real.one_le_sqrt]; linarith [abs_nonneg (α ^ 2 - 1 / 4)]
  linarith

lemma expPlus_mul_sub_one (α : ℝ) :
    expPlus α * (expPlus α - 1) = |α ^ 2 - 1 / 4| := by
  unfold expPlus
  have hnn : 0 ≤ 1 + 4 * |α ^ 2 - 1 / 4| := by linarith [abs_nonneg (α ^ 2 - 1 / 4)]
  have hsq : (Real.sqrt (1 + 4 * |α ^ 2 - 1 / 4|)) ^ 2 = 1 + 4 * |α ^ 2 - 1 / 4| :=
    Real.sq_sqrt hnn
  nlinarith

lemma expPlus_le_jacobiExp (α β : ℝ) : expPlus α ≤ jacobiExp α β := by
  unfold expPlus jacobiExp
  have : 1 + 4 * |α ^ 2 - 1 / 4| ≤ 1 + 4 * max |α ^ 2 - 1 / 4| |β ^ 2 - 1 / 4| := by
    linarith [le_max_left |α ^ 2 - 1 / 4| |β ^ 2 - 1 / 4|]
  linarith [Real.sqrt_le_sqrt this]

lemma expPlus_gt_self (α : ℝ) : α < expPlus α := by
  unfold expPlus
  by_cases h : α ≤ 1 / 2
  · have h1 : (1 : ℝ) ≤ Real.sqrt (1 + 4 * |α ^ 2 - 1 / 4|) := by
      rw [Real.one_le_sqrt]; linarith [abs_nonneg (α ^ 2 - 1 / 4)]
    linarith
  · push_neg at h
    have habs : |α ^ 2 - 1 / 4| = α ^ 2 - 1 / 4 := abs_of_nonneg (by nlinarith)
    rw [habs]
    have hsq : 1 + 4 * (α ^ 2 - 1 / 4) = (2 * α) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith)]
    linarith

lemma weighted_exp_le_four {α : ℝ} (hα : -1 / 2 ≤ α) :
    2 * expPlus α + 1 - 2 * α ≤ 4 := by
  unfold expPlus
  have hsq : Real.sqrt (1 + 4 * |α ^ 2 - 1 / 4|) ≤ 2 + 2 * α := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    by_cases h : 1 / 2 ≤ α
    · rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · push_neg at h
      rw [abs_of_nonpos (by nlinarith)]
      nlinarith [sq_nonneg (2 * α + 1)]
  linarith

lemma weighted_exp_le_six {α : ℝ} (hα : -1 < α) :
    2 * expPlus α + 1 - 2 * α ≤ 6 := by
  by_cases h : -1 / 2 ≤ α
  · linarith [weighted_exp_le_four h]
  · push_neg at h
    unfold expPlus
    rw [abs_of_nonneg (by nlinarith : 0 ≤ α ^ 2 - 1 / 4)]
    have hsq : 1 + 4 * (α ^ 2 - 1 / 4) = (-2 * α) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith)]
    linarith

lemma orthoP_right_half_bounds {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ C_p_int L_eff M_all M_coeff : ℝ,
      0 < C_p_int ∧ 0 ≤ L_eff ∧ 0 ≤ M_all ∧ 0 < M_coeff ∧
      (∀ k : ℕ, |orthoA α β k| + |orthoB α β k| + |orthoC α β k| ≤ M_coeff) ∧
      (∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ k : ℕ,
        (1 - x) * ((k : ℝ) + 2) ^ 2 ≤ 4 →
        |(orthoB α β k - 2) * x + orthoA α β k| + |orthoC α β k + 1| ≤
          |α ^ 2 - 1 / 4| / ((k : ℝ) + 2) ^ 2 + L_eff / ((k : ℝ) + 2) ^ 3) ∧
      (∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ k : ℕ,
        |(orthoB α β k - 2) * x + orthoA α β k| + |orthoC α β k + 1| ≤
          M_all / ((k : ℝ) + 2) ^ 2) ∧
      (∀ (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ∀ k : ℕ,
        |orthoP α β x k| ≤ C_p_int * (1 - x) ^ (-expPlus α / 2)) ∧
      (∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ k : ℕ,
        |orthoP α β x k| ≤ C_p_int * ((k : ℝ) + 1) ^ (expPlus α)) := by
  obtain ⟨L₁, L₂, M_coeff, hL1, hL2, hMc, hcoeff, hBm2, hCp1, hplus, _⟩ := ortho_asymp hα hβ
  let r : ℝ := expPlus α
  have hr : 1 ≤ r := expPlus_ge_one α
  have hMr : |α ^ 2 - 1 / 4| ≤ r * (r - 1) := (expPlus_mul_sub_one α).ge
  let M : ℝ := |α ^ 2 - 1 / 4|
  let L_eff : ℝ := 4 * L₁ + 2 * L₂
  let M_all : ℝ := M + L_eff
  have hM : 0 ≤ M := abs_nonneg _
  have hLeff : 0 ≤ L_eff := by dsimp only [L_eff]; linarith
  have hMall : 0 ≤ M_all := by dsimp only [M_all]; linarith
  let og₁ : ℝ := ((α + β + 2) / 2) / cScale α β 1
  let oa₁ : ℝ := ((α - β) / 2) / cScale α β 1
  let C_init : ℝ := 1 + |og₁| + |oa₁|
  have hCinit : 1 ≤ C_init := by dsimp only [C_init]; linarith [abs_nonneg og₁, abs_nonneg oa₁]
  let Ltot_h4 : ℝ := (2 * r * (r - 1) * |r - 2| + L_eff) / r
  have hLtot_h4_nn : 0 ≤ Ltot_h4 := by
    dsimp only [Ltot_h4]
    have : 0 ≤ r * (r - 1) := mul_nonneg (by linarith) (by linarith)
    positivity
  let Wh4 : ℝ := Real.exp Ltot_h4
  have hWh4_le : ∀ k : ℕ, ∏ j ∈ Finset.range k, (1 + Ltot_h4 / ((j : ℝ) + 2) ^ 2) ≤ Wh4 := by
    intro k
    calc ∏ j ∈ Finset.range k, (1 + Ltot_h4 / ((j : ℝ) + 2) ^ 2)
        ≤ Real.exp (∑ j ∈ Finset.range k, Ltot_h4 / ((j : ℝ) + 2) ^ 2) :=
          prod_one_add_le_exp _ _ (fun j _ => by positivity)
      _ ≤ Real.exp Ltot_h4 := by
          apply Real.exp_le_exp.mpr
          have hsum : ∑ j ∈ Finset.range k, Ltot_h4 / ((j : ℝ) + 2) ^ 2 =
              Ltot_h4 * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 := by
            rw [Finset.mul_sum]; congr 1; ext j; ring
          rw [hsum]
          have hs2 : ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 ≤ 1 := by
            simpa using sum_inv_sq_from_le 0 k
          nlinarith
  let C_p4 : ℝ := C_init * Wh4
  have hCp4_pos : 0 < C_p4 := mul_pos (by linarith) (Real.exp_pos _)
  have hdev_near4 : ∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ k : ℕ,
      (1 - x) * ((k : ℝ) + 2) ^ 2 ≤ 4 →
      |(orthoB α β k - 2) * x + orthoA α β k| + |orthoC α β k + 1| ≤
        M / ((k : ℝ) + 2) ^ 2 + L_eff / ((k : ℝ) + 2) ^ 3 := by
    intro x hx k hkx
    have hsplit : (orthoB α β k - 2) * x + orthoA α β k =
        (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2 +
        (orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2) -
        (1 - x) * (orthoB α β k - 2) := by ring
    rw [hsplit]
    have ht1 := abs_sub
      ((α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2 +
        (orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2))
      ((1 - x) * (orthoB α β k - 2))
    have ht2 := abs_add_le
      ((α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2)
      (orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2)
    have h1 : |(α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2| = M / ((k : ℝ) + 2) ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 2) ^ 2)]
    have h2 : |(1 - x) * (orthoB α β k - 2)| ≤ 4 * L₁ / ((k : ℝ) + 2) ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by linarith [hx.2])]
      calc (1 - x) * |orthoB α β k - 2|
          ≤ (1 - x) * (L₁ / ((k : ℝ) + 2) ^ 2) := mul_le_mul_of_nonneg_left (hBm2 k) (by linarith [hx.2])
        _ = ((1 - x) * ((k : ℝ) + 2) ^ 2) * (L₁ / ((k : ℝ) + 2) ^ 4) := by field_simp
        _ ≤ 4 * (L₁ / ((k : ℝ) + 2) ^ 4) := mul_le_mul_of_nonneg_right hkx (by positivity)
        _ = 4 * L₁ / ((k : ℝ) + 2) ^ 4 := by ring
        _ ≤ 4 * L₁ / ((k : ℝ) + 2) ^ 3 := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
    have h3 := hplus k
    have h4 := hCp1 k
    dsimp only [L_eff]
    calc |(α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2 +
            (orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2) -
            (1 - x) * (orthoB α β k - 2)| + |orthoC α β k + 1|
        ≤ M / ((k : ℝ) + 2) ^ 2 + L₂ / ((k : ℝ) + 2) ^ 3 +
          4 * L₁ / ((k : ℝ) + 2) ^ 3 + L₂ / ((k : ℝ) + 2) ^ 3 := by linarith
      _ = M / ((k : ℝ) + 2) ^ 2 + (4 * L₁ + 2 * L₂) / ((k : ℝ) + 2) ^ 3 := by ring
  have hdev_all : ∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ k : ℕ,
      |(orthoB α β k - 2) * x + orthoA α β k| + |orthoC α β k + 1| ≤
        M_all / ((k : ℝ) + 2) ^ 2 := by
    intro x hx k
    have hsplit : (orthoB α β k - 2) * x + orthoA α β k =
        (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2 +
        (orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2) -
        (1 - x) * (orthoB α β k - 2) := by ring
    rw [hsplit]
    have ht1 := abs_sub
      ((α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2 +
        (orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2))
      ((1 - x) * (orthoB α β k - 2))
    have ht2 := abs_add_le
      ((α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2)
      (orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2)
    have h1 : |(α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2| = M / ((k : ℝ) + 2) ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 2) ^ 2)]
    have h2 : |(1 - x) * (orthoB α β k - 2)| ≤ 4 * L₁ / ((k : ℝ) + 2) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith [hx.2])]
      calc (1 - x) * |orthoB α β k - 2|
          ≤ 1 * (L₁ / ((k : ℝ) + 2) ^ 2) :=
            mul_le_mul (by linarith [hx.1]) (hBm2 k) (abs_nonneg _) zero_le_one
        _ ≤ 4 * L₁ / ((k : ℝ) + 2) ^ 2 := by
            have hnn : 0 ≤ L₁ / ((k : ℝ) + 2) ^ 2 := by positivity
            rw [mul_div_assoc]
            linarith only [hnn]
    have h3 : L₂ / ((k : ℝ) + 2) ^ 3 ≤ L₂ / ((k : ℝ) + 2) ^ 2 := by
      apply div_le_div_of_nonneg_left hL2 (by positivity)
      exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
    have h4 := hplus k
    have h5 := hCp1 k
    dsimp only [M_all, L_eff]
    calc |(α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2 +
            (orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2) -
            (1 - x) * (orthoB α β k - 2)| + |orthoC α β k + 1|
        ≤ M / ((k : ℝ) + 2) ^ 2 + L₂ / ((k : ℝ) + 2) ^ 2 +
          4 * L₁ / ((k : ℝ) + 2) ^ 2 + L₂ / ((k : ℝ) + 2) ^ 2 := by
            linarith only [ht1, ht2, h1, h2, h3, h4, h5]
      _ = (M + (4 * L₁ + 2 * L₂)) / ((k : ℝ) + 2) ^ 2 := by ring
  have horthoP_near : ∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ K : ℕ,
      (1 - x) * ((K : ℝ) + 1) ^ 2 ≤ 4 →
      ∀ k ≤ K, |orthoP α β x k| ≤ C_p4 * ((k : ℝ) + 1) ^ r ∧
        energy x (orthoP α β x (k + 1)) (orthoP α β x k) ≤
          (C_p4 * (((k : ℝ) + 2) ^ r - ((k : ℝ) + 1) ^ r)) ^ 2 := by
    intro x hx K hKx k hk
    have habsx : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    let η : ℕ → ℝ := fun j =>
      ((orthoB α β j - 2) * x + orthoA α β j) * orthoP α β x (j + 1) +
        (orthoC α β j + 1) * orthoP α β x j
    have hrec : ∀ j < K, orthoP α β x (j + 2) =
        2 * x * orthoP α β x (j + 1) - orthoP α β x j + η j := by
      intro j _; dsimp only [orthoP, recSeq, η]; ring
    have hη : ∀ j < K, |η j| ≤ (M / ((j : ℝ) + 2) ^ 2 + L_eff / ((j : ℝ) + 2) ^ 3) *
        max |orthoP α β x (j + 1)| |orthoP α β x j| := by
      intro j hj
      have hjK : ((j : ℝ) + 2) ≤ (K : ℝ) + 1 := by
        have : j + 1 ≤ K := by omega
        exact_mod_cast Nat.add_le_add_right this 1
      have h1x : (1 - x) * ((j : ℝ) + 2) ^ 2 ≤ 4 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjK 2)
          (by linarith [hx.2])).trans hKx
      have hd := hdev_near4 x hx j h1x
      dsimp only [η]
      calc |((orthoB α β j - 2) * x + orthoA α β j) * orthoP α β x (j + 1) +
              (orthoC α β j + 1) * orthoP α β x j|
          ≤ |(orthoB α β j - 2) * x + orthoA α β j| * |orthoP α β x (j + 1)| +
            |orthoC α β j + 1| * |orthoP α β x j| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (|(orthoB α β j - 2) * x + orthoA α β j| + |orthoC α β j + 1|) *
              max |orthoP α β x (j + 1)| |orthoP α β x j| := by
              have h1 := le_max_left |orthoP α β x (j + 1)| |orthoP α β x j|
              have h2 := le_max_right |orthoP α β x (j + 1)| |orthoP α β x j|
              nlinarith only [h1, h2, abs_nonneg ((orthoB α β j - 2) * x + orthoA α β j),
                abs_nonneg (orthoC α β j + 1)]
        _ ≤ (M / ((j : ℝ) + 2) ^ 2 + L_eff / ((j : ℝ) + 2) ^ 3) *
              max |orthoP α β x (j + 1)| |orthoP α β x j| :=
              mul_le_mul_of_nonneg_right hd (le_trans (abs_nonneg _) (le_max_left _ _))
    have hb := barrier_hom habsx hM hLeff hr hMr (orthoP α β x) η K hrec hη k hk
    have hC01 : |orthoP α β x 0| + |orthoP α β x 1| ≤ C_init := by
      have h0 : |orthoP α β x 0| = 1 := by simp [orthoP, recSeq]
      have h1 : |orthoP α β x 1| ≤ |og₁| + |oa₁| := by
        change |og₁ * x + oa₁| ≤ |og₁| + |oa₁|
        calc |og₁ * x + oa₁| ≤ |og₁| * |x| + |oa₁| := by rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ |og₁| * 1 + |oa₁| := by linarith only [mul_le_mul_of_nonneg_left habsx (abs_nonneg og₁)]
          _ = |og₁| + |oa₁| := by ring
      dsimp only [C_init]; linarith
    have hCW : (|orthoP α β x 0| + |orthoP α β x 1|) *
        ∏ j ∈ Finset.range k, (1 + Ltot_h4 / ((j : ℝ) + 2) ^ 2) ≤ C_p4 := by
      dsimp only [C_p4]
      exact mul_le_mul hC01 (hWh4_le k)
        (Finset.prod_nonneg (fun j _ => by positivity)) (by linarith)
    refine ⟨hb.1.trans (mul_le_mul_of_nonneg_right hCW (by positivity)), ?_⟩
    have hgd : 0 ≤ ((k : ℝ) + 2) ^ r - ((k : ℝ) + 1) ^ r := by
      have h1 := (rpow_first_diff_bounds hr ((k : ℝ) + 1) (by positivity)).1
      rw [show ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 by ring] at h1
      linarith [mul_nonneg (by linarith : 0 ≤ r) (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (r - 1))]
    exact hb.2.2.trans (pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun j _ => by positivity))) hgd)
      (mul_le_mul_of_nonneg_right hCW hgd) 2)
  let E_int : ℝ := Real.exp M_all
  let C_p_int : ℝ := C_p4 * r * (3 : ℝ) ^ r * E_int
  have hCp_int_pos : 0 < C_p_int := by
    have : 0 < (3 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hCp4_le_int : C_p4 ≤ C_p_int := by
    dsimp only [C_p_int, E_int]
    have h1 : C_p4 ≤ C_p4 * r := le_mul_of_one_le_right hCp4_pos.le hr
    have h2 : C_p4 * r ≤ C_p4 * r * (3 : ℝ) ^ r :=
      le_mul_of_one_le_right (mul_nonneg hCp4_pos.le (by linarith)) (Real.one_le_rpow (by norm_num) (by linarith))
    exact (h1.trans h2).trans
      (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hCp4_pos.le (by linarith)) (by positivity)) (Real.one_le_exp hMall))
  have horthoP_split : ∀ (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ∀ k : ℕ,
      |orthoP α β x k| ≤ C_p_int * (1 - x) ^ (-r / 2) ∧
      |orthoP α β x k| ≤ C_p_int * ((k : ℝ) + 1) ^ r := by
    intro x hx k
    have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have h1x_pos : 0 < 1 - x := by linarith [hx.2]
    have h1x2_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    let s : ℝ := Real.sqrt (1 - x ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1x2_pos
    have hs_le1 : s ≤ 1 := by dsimp only [s]; rw [Real.sqrt_le_one]; nlinarith [hx.1, hx.2]
    have hs_ge : Real.sqrt (1 - x) ≤ s := Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
    have h1_le_invs : 1 ≤ 1 / s := (one_le_div hs_pos).mpr hs_le1
    let K : ℕ := Nat.floor (1 / s)
    have hK_le : (K : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
    have hK_gt : 1 / s < (K : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
    have hKx : (1 - x) * ((K : ℝ) + 1) ^ 2 ≤ 4 := by
      have h1 : (K : ℝ) + 1 ≤ 2 / s := by
        have h2s : 1 / s + 1 / s = 2 / s := by ring
        linarith only [hK_le, h1_le_invs, h2s]
      have hsq : ((K : ℝ) + 1) ^ 2 ≤ 4 / (1 - x ^ 2) := by
        calc ((K : ℝ) + 1) ^ 2 ≤ (2 / s) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ = 4 / s ^ 2 := by ring
          _ = 4 / (1 - x ^ 2) := by rw [Real.sq_sqrt h1x2_pos.le]
      calc (1 - x) * ((K : ℝ) + 1) ^ 2 ≤ (1 - x) * (4 / (1 - x ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq h1x_pos.le
        _ = 4 / (1 + x) := by
            have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
            rw [this]; field_simp
        _ ≤ 4 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one (by linarith [hx.1])
        _ = 4 := by ring
    have h1x_r : (1 / s) ^ r ≤ (1 - x) ^ (-r / 2) := by
      have h1 : 1 / s ≤ (1 - x) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg h1x_pos.le, ← Real.sqrt_eq_rpow, one_div]
        exact inv_anti₀ (Real.sqrt_pos.mpr h1x_pos) hs_ge
      calc (1 / s) ^ r ≤ ((1 - x) ^ (-(1 / 2 : ℝ))) ^ r :=
            Real.rpow_le_rpow (by positivity) h1 (by linarith)
        _ = (1 - x) ^ (-r / 2) := by rw [← Real.rpow_mul h1x_pos.le]; congr 1; ring
    by_cases hkK : k ≤ K
    · have hb := (horthoP_near x hx_icc K hKx k hkK).1
      have hk1 : (k : ℝ) + 1 ≤ 3 * (1 / s) := by
        have : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hkK
        linarith
      have h3r : ((k : ℝ) + 1) ^ r ≤ (3 : ℝ) ^ r * (1 / s) ^ r := by
        calc ((k : ℝ) + 1) ^ r ≤ (3 * (1 / s)) ^ r :=
              Real.rpow_le_rpow (by positivity) hk1 (by linarith)
          _ = (3 : ℝ) ^ r * (1 / s) ^ r := Real.mul_rpow (by norm_num) (by positivity)
      have hC3 : C_p4 * (3 : ℝ) ^ r ≤ C_p_int := by
        dsimp only [C_p_int, E_int]
        have h1 : C_p4 * (3 : ℝ) ^ r ≤ C_p4 * (3 : ℝ) ^ r * r :=
          le_mul_of_one_le_right (by positivity) hr
        have h2 : C_p4 * (3 : ℝ) ^ r * r ≤ C_p4 * (3 : ℝ) ^ r * r * Real.exp M_all :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_exp hMall)
        linarith only [h1, h2]
      refine ⟨?_, hb.trans (mul_le_mul_of_nonneg_right hCp4_le_int (by positivity))⟩
      calc |orthoP α β x k| ≤ C_p4 * ((k : ℝ) + 1) ^ r := hb
        _ ≤ C_p4 * ((3 : ℝ) ^ r * (1 / s) ^ r) := mul_le_mul_of_nonneg_left h3r hCp4_pos.le
        _ = (C_p4 * (3 : ℝ) ^ r) * (1 / s) ^ r := by ring
        _ ≤ C_p_int * (1 - x) ^ (-r / 2) :=
            mul_le_mul hC3 h1x_r (by positivity) hCp_int_pos.le
    · have hkK' := not_le.mp hkK
      have heK := (horthoP_near x hx_icc K hKx K le_rfl).2
      have hdiff_le : ((K : ℝ) + 2) ^ r - ((K : ℝ) + 1) ^ r ≤ r * (3 * (1 / s)) ^ (r - 1) := by
        have h1 := (rpow_first_diff_bounds hr ((K : ℝ) + 1) (by positivity)).2
        have hK2 : (K : ℝ) + 2 ≤ 3 * (1 / s) := by linarith
        have h2 := Real.rpow_le_rpow (by positivity) hK2 (by linarith : 0 ≤ r - 1)
        have : ((K : ℝ) + 1 + 1) = (K : ℝ) + 2 := by ring
        rw [this] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith only [hr]))
      let L₀ : ℝ := C_p4 * r * (3 * (1 / s)) ^ (r - 1)
      have hL0_nn : 0 ≤ L₀ := by positivity
      have heK' : energy x (orthoP α β x (K + 1)) (orthoP α β x K) ≤ L₀ ^ 2 := by
        have hgd : 0 ≤ ((K : ℝ) + 2) ^ r - ((K : ℝ) + 1) ^ r := by
          have h1 := (rpow_first_diff_bounds hr ((K : ℝ) + 1) (by positivity)).1
          rw [show ((K : ℝ) + 1) + 1 = (K : ℝ) + 2 by ring] at h1
          linarith [mul_nonneg (by linarith : 0 ≤ r) (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1) (r - 1))]
        have hmul_le : C_p4 * (((K : ℝ) + 2) ^ r - ((K : ℝ) + 1) ^ r) ≤ L₀ := by
          calc C_p4 * (((K : ℝ) + 2) ^ r - ((K : ℝ) + 1) ^ r)
              ≤ C_p4 * (r * (3 * (1 / s)) ^ (r - 1)) := mul_le_mul_of_nonneg_left hdiff_le hCp4_pos.le
            _ = L₀ := by dsimp only [L₀]; ring
        exact heK.trans (pow_le_pow_left₀ (mul_nonneg hCp4_pos.le hgd) hmul_le 2)
      let η : ℕ → ℝ := fun j =>
        ((orthoB α β j - 2) * x + orthoA α β j) * orthoP α β x (j + 1) +
          (orthoC α β j + 1) * orthoP α β x j
      have hrec : ∀ j, K ≤ j → j < k →
          orthoP α β x (j + 2) = 2 * x * orthoP α β x (j + 1) - orthoP α β x j + η j := by
        intro j _ _; dsimp only [orthoP, recSeq, η]; ring
      have hη : ∀ j, K ≤ j → j < k →
          |η j| ≤ (M_all / ((j : ℝ) + 2) ^ 2) * max |orthoP α β x (j + 1)| |orthoP α β x j| := by
        intro j _ _
        have hd := hdev_all x hx_icc j
        dsimp only [η]
        calc |((orthoB α β j - 2) * x + orthoA α β j) * orthoP α β x (j + 1) +
                (orthoC α β j + 1) * orthoP α β x j|
            ≤ |(orthoB α β j - 2) * x + orthoA α β j| * |orthoP α β x (j + 1)| +
              |orthoC α β j + 1| * |orthoP α β x j| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (|(orthoB α β j - 2) * x + orthoA α β j| + |orthoC α β j + 1|) *
                max |orthoP α β x (j + 1)| |orthoP α β x j| := by
                have h1 := le_max_left |orthoP α β x (j + 1)| |orthoP α β x j|
                have h2 := le_max_right |orthoP α β x (j + 1)| |orthoP α β x j|
                nlinarith only [h1, h2, abs_nonneg ((orthoB α β j - 2) * x + orthoA α β j),
                  abs_nonneg (orthoC α β j + 1)]
          _ ≤ (M_all / ((j : ℝ) + 2) ^ 2) * max |orthoP α β x (j + 1)| |orthoP α β x j| :=
                mul_le_mul_of_nonneg_right hd (le_trans (abs_nonneg _) (le_max_left _ _))
      have habsx : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
      have hek := interior_energy_hom habsx hMall (orthoP α β x) η K k L₀ hL0_nn heK' hrec hη k hkK'.le le_rfl
      have hprod_le : ∏ j ∈ Finset.Ico K k, (1 + M_all / (s * ((j : ℝ) + 2) ^ 2)) ≤ E_int := by
        calc ∏ j ∈ Finset.Ico K k, (1 + M_all / (s * ((j : ℝ) + 2) ^ 2))
            ≤ Real.exp (∑ j ∈ Finset.Ico K k, M_all / (s * ((j : ℝ) + 2) ^ 2)) :=
              prod_one_add_le_exp _ _ (fun j _ => by positivity)
          _ ≤ Real.exp M_all := by
              apply Real.exp_le_exp.mpr
              have hsum : ∑ j ∈ Finset.Ico K k, M_all / (s * ((j : ℝ) + 2) ^ 2) =
                  (M_all / s) * ∑ j ∈ Finset.Ico K k, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [div_mul_div_comm, mul_one]
              rw [hsum]
              have hsK : (1 : ℝ) / ((K : ℝ) + 1) ≤ s := by
                rw [div_le_iff₀ (by positivity)]
                have := (div_lt_iff₀ hs_pos).mp hK_gt
                linarith
              calc (M_all / s) * ∑ j ∈ Finset.Ico K k, (1 : ℝ) / ((j : ℝ) + 2) ^ 2
                  ≤ (M_all / s) * (1 / ((K : ℝ) + 1)) :=
                    mul_le_mul_of_nonneg_left (sum_inv_sq_from_le K k) (by positivity)
                _ ≤ (M_all / s) * s := mul_le_mul_of_nonneg_left hsK (by positivity)
                _ = M_all := div_mul_cancel₀ M_all hs_pos.ne'
      have hint := (energy_interior x (orthoP α β x (k + 1)) (orthoP α β x k) (L₀ * E_int)
        habsx (mul_nonneg hL0_nn (Real.exp_pos _).le)
        (hek.trans (pow_le_pow_left₀ (mul_nonneg hL0_nn (Finset.prod_nonneg (fun j _ => by positivity)))
          (mul_le_mul_of_nonneg_left hprod_le hL0_nn) 2))).2
      have hL0_div : L₀ * E_int / s ≤ C_p_int * (1 / s) ^ r := by
        dsimp only [L₀, C_p_int]
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        have h3_le : (3 : ℝ) ^ (r - 1) ≤ (3 : ℝ) ^ r :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hspow : (1 / s) ^ (r - 1) / s = (1 / s) ^ r := by
          rw [div_eq_mul_inv, show s⁻¹ = (1 / s) ^ (1 : ℝ) by rw [Real.rpow_one, one_div],
            ← Real.rpow_add (by positivity)]
          ring_nf
        calc C_p4 * r * ((3 : ℝ) ^ (r - 1) * (1 / s) ^ (r - 1)) * E_int / s
            = C_p4 * r * (3 : ℝ) ^ (r - 1) * E_int * ((1 / s) ^ (r - 1) / s) := by ring
          _ = C_p4 * r * (3 : ℝ) ^ (r - 1) * E_int * (1 / s) ^ r := by rw [hspow]
          _ ≤ C_p4 * r * (3 : ℝ) ^ r * E_int * (1 / s) ^ r := by gcongr
      have hinvs_le_k : (1 / s) ^ r ≤ ((k : ℝ) + 1) ^ r := by
        apply Real.rpow_le_rpow (by positivity) _ (by linarith)
        have : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkK'.le 1
        linarith only [hK_gt, this]
      refine ⟨hint.trans (hL0_div.trans (mul_le_mul_of_nonneg_left h1x_r hCp_int_pos.le)),
        hint.trans (hL0_div.trans (mul_le_mul_of_nonneg_left hinvs_le_k hCp_int_pos.le))⟩
  -- Uniform unperturbed bound on ALL of `[0, 1]`
  have horthoP_unif : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ k : ℕ,
      |orthoP α β x k| ≤ C_p_int * ((k : ℝ) + 1) ^ r := by
    intro x hx k
    rcases hx.2.eq_or_lt with rfl | hlt
    · have hKx : (1 - (1 : ℝ)) * ((k : ℝ) + 1) ^ 2 ≤ 4 := by norm_num
      exact (horthoP_near 1 ⟨by norm_num, le_rfl⟩ k hKx k le_rfl).1.trans
        (mul_le_mul_of_nonneg_right hCp4_le_int (by positivity))
    · exact (horthoP_split x ⟨hx.1, hlt⟩ k).2
  exact ⟨C_p_int, L_eff, M_all, M_coeff, hCp_int_pos, hLeff, hMall, hMc, hcoeff, hdev_near4, hdev_all,
    fun x hx k => (horthoP_split x hx k).1, horthoP_unif⟩

private lemma jacobi_right_half_near {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {C_p_int L_eff M_coeff : ℝ} (hCp_int_pos : 0 < C_p_int) (hLeff : 0 ≤ L_eff) (hMc : 0 < M_coeff)
    (hcoeff : ∀ k : ℕ, |orthoA α β k| + |orthoB α β k| + |orthoC α β k| ≤ M_coeff)
    (hdev_near4 : ∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ k : ℕ,
      (1 - x) * ((k : ℝ) + 2) ^ 2 ≤ 4 →
      |(orthoB α β k - 2) * x + orthoA α β k| + |orthoC α β k + 1| ≤
        |α ^ 2 - 1 / 4| / ((k : ℝ) + 2) ^ 2 + L_eff / ((k : ℝ) + 2) ^ 3)
    (horthoP_unif : ∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ k : ℕ,
      |orthoP α β x k| ≤ C_p_int * ((k : ℝ) + 1) ^ (expPlus α))
    {ε : ℝ} {A' B' C' : ℕ → ℝ} {g₀ g₁ a₁ : ℝ} {n : ℕ}
    (hε : 0 ≤ ε) (hrel : jacobiRel α β ε A' B' C' g₀ g₁ a₁)
    (hsm_n2 : (M_coeff + 1) * ε * ((n : ℝ) + 2) ^ 2 ≤ 1) :
    let r : ℝ := expPlus α
    let r' : ℝ := r + 2
    let og₁ : ℝ := ((α + β + 2) / 2) / cScale α β 1
    let oa₁ : ℝ := ((α - β) / 2) / cScale α β 1
    let A : ℝ := max (1 + |og₁| + |oa₁|) (M_coeff * C_p_int)
    let Ltot_p : ℝ := (2 * r' * (r' - 1) * |r' - 2| + L_eff) / r'
    let C_d_near : ℝ := A * Real.exp Ltot_p
    let pA' : ℕ → ℝ := fun k => A' k * (cScale α β (k + 1) / cScale α β (k + 2))
    let pB' : ℕ → ℝ := fun k => B' k * (cScale α β (k + 1) / cScale α β (k + 2))
    let pC' : ℕ → ℝ := fun k => C' k * (cScale α β k / cScale α β (k + 2))
    let ptilde : ℝ → ℕ → ℝ := fun x => recSeq pA' pB' pC' g₀ (g₁ / cScale α β 1) (a₁ / cScale α β 1) x
    ∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ K ≤ n,
      (1 - x) * ((K : ℝ) + 1) ^ 2 ≤ 4 →
      ∀ k ≤ K,
        |ptilde x k - orthoP α β x k| ≤ C_d_near * ε * ((k : ℝ) + 1) ^ r' ∧
        energy x (ptilde x (k + 1) - orthoP α β x (k + 1)) (ptilde x k - orthoP α β x k) ≤
          (C_d_near * ε * (((k : ℝ) + 2) ^ r' - ((k : ℝ) + 1) ^ r')) ^ 2 := by
  intro r r' og₁ oa₁ A Ltot_p C_d_near pA' pB' pC' ptilde x hx K hKn hKx k hk
  have hr : 1 ≤ r := expPlus_ge_one α
  have hMr : |α ^ 2 - 1 / 4| ≤ r * (r - 1) := (expPlus_mul_sub_one α).ge
  let M : ℝ := |α ^ 2 - 1 / 4|
  have hM : 0 ≤ M := abs_nonneg _
  let C_init : ℝ := 1 + |og₁| + |oa₁|
  have hCinit : 1 ≤ C_init := by dsimp only [C_init]; linarith [abs_nonneg og₁, abs_nonneg oa₁]
  let C_0 : ℝ := M_coeff + 1
  have hC0_pos : 0 < C_0 := by dsimp only [C_0]; linarith only [hMc]
  have hA_pos : 0 < A := lt_of_lt_of_le (by linarith only [hCinit]) (le_max_left _ _)
  have hLtot_p_nn : 0 ≤ Ltot_p := by
    dsimp only [Ltot_p, r']
    have h1 : 0 ≤ 2 * (r + 2) * (r + 2 - 1) * |r + 2 - 2| := by
      have : 0 ≤ (r + 2) * (r + 2 - 1) := mul_nonneg (by linarith only [hr]) (by linarith only [hr])
      have h2 : 0 ≤ 2 * (r + 2) * (r + 2 - 1) := by linarith only [this]
      exact mul_nonneg h2 (abs_nonneg _)
    exact div_nonneg (add_nonneg h1 hLeff) (by linarith only [hr])
  let Wp : ℝ := Real.exp Ltot_p
  have hWp_le : ∏ j ∈ Finset.range k, (1 + Ltot_p / ((j : ℝ) + 2) ^ 2) ≤ Wp := by
    calc ∏ j ∈ Finset.range k, (1 + Ltot_p / ((j : ℝ) + 2) ^ 2)
        ≤ Real.exp (∑ j ∈ Finset.range k, Ltot_p / ((j : ℝ) + 2) ^ 2) :=
          prod_one_add_le_exp _ _ (fun j _ => by positivity)
      _ ≤ Real.exp Ltot_p := by
          apply Real.exp_le_exp.mpr
          have hsum : ∑ j ∈ Finset.range k, Ltot_p / ((j : ℝ) + 2) ^ 2 =
              Ltot_p * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 := by
            rw [Finset.mul_sum]; congr 1; ext j; ring
          rw [hsum]
          have hs2 : ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 ≤ 1 := by
            simpa using sum_inv_sq_from_le 0 k
          exact (mul_le_mul_of_nonneg_left hs2 hLtot_p_nn).trans (mul_one _).le
  let pg₁ : ℝ := g₁ / cScale α β 1
  let pa₁ : ℝ := a₁ / cScale α β 1
  have hrel_p : |g₀ - 1| ≤ ε ∧ |pg₁ - og₁| ≤ ε * |og₁| ∧ |pa₁ - oa₁| ≤ ε * |oa₁| ∧
      ∀ j, |pA' j - orthoA α β j| ≤ ε * |orthoA α β j| ∧
           |pB' j - orthoB α β j| ≤ ε * |orthoB α β j| ∧
           |pC' j - orthoC α β j| ≤ ε * |orthoC α β j| := by
    have hc1 : 0 < cScale α β 1 := cScale_pos hα hβ 1
    refine ⟨hrel.1, ?_, ?_, fun j => ?_⟩
    · dsimp only [pg₁, og₁]
      rw [← sub_div, abs_div, abs_div, abs_of_pos hc1, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hrel.2.1 hc1.le
    · dsimp only [pa₁, oa₁]
      rw [← sub_div, abs_div, abs_div, abs_of_pos hc1, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hrel.2.2.1 hc1.le
    · have hr1 : 0 < cScale α β (j + 1) / cScale α β (j + 2) :=
        div_pos (cScale_pos hα hβ (j + 1)) (cScale_pos hα hβ (j + 2))
      have hr2 : 0 < cScale α β j / cScale α β (j + 2) :=
        div_pos (cScale_pos hα hβ j) (cScale_pos hα hβ (j + 2))
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [pA', orthoA]
        rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hr1, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hrel.2.2.2 j).1 hr1.le
      · dsimp only [pB', orthoB]
        rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hr1, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hrel.2.2.2 j).2.1 hr1.le
      · dsimp only [pC', orthoC]
        rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hr2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hrel.2.2.2 j).2.2 hr2.le
  have habsx : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  let d : ℕ → ℝ := fun j => ptilde x j - orthoP α β x j
  let η : ℕ → ℝ := fun j =>
    ((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) + (orthoC α β j + 1) * d j +
    ((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde x (j + 1) +
    (pC' j - orthoC α β j) * ptilde x j
  have hrec : ∀ j < K, d (j + 2) = 2 * x * d (j + 1) - d j + η j := by
    intro j _; dsimp only [d, η, ptilde, orthoP, recSeq]; ring
  have hη : ∀ j < K, |η j| ≤
      (M / ((j : ℝ) + 2) ^ 2 + L_eff / ((j : ℝ) + 2) ^ 3 + C_0 * ε) * max |d (j + 1)| |d j| +
      (M_coeff * C_p_int) * ε * ((j : ℝ) + 2) ^ r := by
    intro j hj
    have hjK : ((j : ℝ) + 2) ≤ (K : ℝ) + 1 := by
      have : j + 1 ≤ K := by omega
      exact_mod_cast Nat.add_le_add_right this 1
    have h1x : (1 - x) * ((j : ℝ) + 2) ^ 2 ≤ 4 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjK 2)
        (by linarith [hx.2])).trans hKx
    have hd_dev := hdev_near4 x hx j h1x
    have hp_max : max |orthoP α β x (j + 1)| |orthoP α β x j| ≤ C_p_int * ((j : ℝ) + 2) ^ r := by
      apply max_le
      · have h1 := horthoP_unif x hx (j + 1)
        rw [Nat.cast_add, Nat.cast_one, show ((j : ℝ) + 1) + 1 = (j : ℝ) + 2 by ring] at h1
        exact h1
      · exact (horthoP_unif x hx j).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) hCp_int_pos.le)
    have hpt1 : |ptilde x (j + 1)| ≤ |orthoP α β x (j + 1)| + |d (j + 1)| := by
      rw [show ptilde x (j + 1) = orthoP α β x (j + 1) + d (j + 1) by dsimp only [d]; ring]
      exact abs_add_le _ _
    have hpt0 : |ptilde x j| ≤ |orthoP α β x j| + |d j| := by
      rw [show ptilde x j = orthoP α β x j + d j by dsimp only [d]; ring]
      exact abs_add_le _ _
    have hpt_max : max |ptilde x (j + 1)| |ptilde x j| ≤
        C_p_int * ((j : ℝ) + 2) ^ r + max |d (j + 1)| |d j| := by
      apply max_le
      · linarith only [hpt1, hp_max, le_max_left |orthoP α β x (j + 1)| |orthoP α β x j|,
          le_max_left |d (j + 1)| |d j|]
      · linarith only [hpt0, hp_max, le_max_right |orthoP α β x (j + 1)| |orthoP α β x j|,
          le_max_right |d (j + 1)| |d j|]
    have hpart1 : |((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) +
        (orthoC α β j + 1) * d j| ≤
        (M / ((j : ℝ) + 2) ^ 2 + L_eff / ((j : ℝ) + 2) ^ 3) * max |d (j + 1)| |d j| := by
      calc |((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) + (orthoC α β j + 1) * d j|
          ≤ |(orthoB α β j - 2) * x + orthoA α β j| * |d (j + 1)| +
            |orthoC α β j + 1| * |d j| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (|(orthoB α β j - 2) * x + orthoA α β j| + |orthoC α β j + 1|) *
              max |d (j + 1)| |d j| := by
            have h1 := le_max_left |d (j + 1)| |d j|
            have h2 := le_max_right |d (j + 1)| |d j|
            nlinarith only [h1, h2, abs_nonneg ((orthoB α β j - 2) * x + orthoA α β j),
              abs_nonneg (orthoC α β j + 1)]
        _ ≤ (M / ((j : ℝ) + 2) ^ 2 + L_eff / ((j : ℝ) + 2) ^ 3) * max |d (j + 1)| |d j| :=
            mul_le_mul_of_nonneg_right hd_dev (le_trans (abs_nonneg _) (le_max_left _ _))
    have hpart2 : |((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde x (j + 1) +
        (pC' j - orthoC α β j) * ptilde x j| ≤
        M_coeff * ε * (C_p_int * ((j : ℝ) + 2) ^ r + max |d (j + 1)| |d j|) := by
      have hab : |(pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x| ≤
          ε * (|orthoA α β j| + |orthoB α β j|) := by
        calc |(pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x|
            ≤ |pA' j - orthoA α β j| + |pB' j - orthoB α β j| * |x| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ ε * |orthoA α β j| + (ε * |orthoB α β j|) * 1 :=
              add_le_add (hrel_p.2.2.2 j).1
                (mul_le_mul (hrel_p.2.2.2 j).2.1 habsx (abs_nonneg _) (by positivity))
          _ = ε * (|orthoA α β j| + |orthoB α β j|) := by ring
      have hc' : |pC' j - orthoC α β j| ≤ ε * |orthoC α β j| := (hrel_p.2.2.2 j).2.2
      calc |((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde x (j + 1) +
            (pC' j - orthoC α β j) * ptilde x j|
          ≤ |(pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x| * |ptilde x (j + 1)| +
            |pC' j - orthoC α β j| * |ptilde x j| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (ε * (|orthoA α β j| + |orthoB α β j|) + ε * |orthoC α β j|) *
              max |ptilde x (j + 1)| |ptilde x j| := by
            have h1 := le_max_left |ptilde x (j + 1)| |ptilde x j|
            have h2 := le_max_right |ptilde x (j + 1)| |ptilde x j|
            have h3 : |(pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x| * |ptilde x (j + 1)| ≤
                ε * (|orthoA α β j| + |orthoB α β j|) * max |ptilde x (j + 1)| |ptilde x j| :=
              mul_le_mul hab h1 (abs_nonneg _) (by positivity)
            have h4 : |pC' j - orthoC α β j| * |ptilde x j| ≤
                ε * |orthoC α β j| * max |ptilde x (j + 1)| |ptilde x j| :=
              mul_le_mul hc' h2 (abs_nonneg _) (by positivity)
            have h5 : ε * (|orthoA α β j| + |orthoB α β j|) * max |ptilde x (j + 1)| |ptilde x j| +
                ε * |orthoC α β j| * max |ptilde x (j + 1)| |ptilde x j| =
                (ε * (|orthoA α β j| + |orthoB α β j|) + ε * |orthoC α β j|) *
                  max |ptilde x (j + 1)| |ptilde x j| := by ring
            linarith only [h3, h4, h5]
        _ = (|orthoA α β j| + |orthoB α β j| + |orthoC α β j|) * ε *
              max |ptilde x (j + 1)| |ptilde x j| := by ring
        _ ≤ M_coeff * ε * (C_p_int * ((j : ℝ) + 2) ^ r + max |d (j + 1)| |d j|) := by
            have h1 := hcoeff j
            have h2 : 0 ≤ max |ptilde x (j + 1)| |ptilde x j| :=
              le_trans (abs_nonneg _) (le_max_left _ _)
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hε) hpt_max h2 (by positivity)
    have htri : |η j| ≤ |((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) +
        (orthoC α β j + 1) * d j| +
        |((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde x (j + 1) +
        (pC' j - orthoC α β j) * ptilde x j| := by
      dsimp only [η]
      rw [show ((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) + (orthoC α β j + 1) * d j +
          ((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde x (j + 1) +
          (pC' j - orthoC α β j) * ptilde x j =
          (((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) + (orthoC α β j + 1) * d j) +
          (((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde x (j + 1) +
          (pC' j - orthoC α β j) * ptilde x j) by ring]
      exact abs_add_le _ _
    have hM_le_C0 : M_coeff * ε * max |d (j + 1)| |d j| ≤ C_0 * ε * max |d (j + 1)| |d j| := by
      have hnn : 0 ≤ ε * max |d (j + 1)| |d j| :=
        mul_nonneg hε (le_trans (abs_nonneg _) (le_max_left _ _))
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp only [C_0]; linarith) hnn
    have hF : M_coeff * ε * (C_p_int * ((j : ℝ) + 2) ^ r + max |d (j + 1)| |d j|) =
        M_coeff * ε * max |d (j + 1)| |d j| + (M_coeff * C_p_int) * ε * ((j : ℝ) + 2) ^ r := by ring
    have hadd : (M / ((j : ℝ) + 2) ^ 2 + L_eff / ((j : ℝ) + 2) ^ 3) * max |d (j + 1)| |d j| +
        C_0 * ε * max |d (j + 1)| |d j| =
        (M / ((j : ℝ) + 2) ^ 2 + L_eff / ((j : ℝ) + 2) ^ 3 + C_0 * ε) * max |d (j + 1)| |d j| := by ring
    linarith only [htri, hpart1, hpart2, hF, hM_le_C0, hadd]
  have hA0 : |d 0| + |d 1| ≤ A * ε := by
    have hd0 : |d 0| ≤ ε := by simpa [d, ptilde, orthoP, recSeq] using hrel_p.1
    have hd1 : |d 1| ≤ ε * (|og₁| + |oa₁|) := by
      have heq : d 1 = (pg₁ - og₁) * x + (pa₁ - oa₁) := by
        dsimp only [d, ptilde, orthoP, recSeq, pg₁, pa₁]; ring
      rw [heq]
      calc |(pg₁ - og₁) * x + (pa₁ - oa₁)|
          ≤ |pg₁ - og₁| * |x| + |pa₁ - oa₁| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ (ε * |og₁|) * 1 + ε * |oa₁| :=
            add_le_add (mul_le_mul hrel_p.2.1 habsx (abs_nonneg _) (by positivity)) hrel_p.2.2.1
        _ = ε * (|og₁| + |oa₁|) := by ring
    have hC_le_A : C_init ≤ A := le_max_left _ _
    dsimp only [C_init] at hC_le_A
    nlinarith only [hd0, hd1, hC_le_A, hε]
  have hsm_K : C_0 * ε * ((K : ℝ) + 2) ^ 2 ≤ 1 := by
    have hKn' : (K : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hKn 2
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hKn' 2)
      (mul_nonneg hC0_pos.le hε)).trans hsm_n2
  have hb := barrier_pert habsx hM hLeff hr hMr hε (by positivity) hC0_pos d η K hsm_K hrec hη
    A hA0 (le_max_right _ _) k hk
  have hAW : A * ε * ∏ j ∈ Finset.range k, (1 + Ltot_p / ((j : ℝ) + 2) ^ 2) ≤ C_d_near * ε := by
    dsimp only [C_d_near]
    calc A * ε * ∏ j ∈ Finset.range k, (1 + Ltot_p / ((j : ℝ) + 2) ^ 2)
        ≤ A * ε * Wp := mul_le_mul_of_nonneg_left hWp_le (mul_nonneg hA_pos.le hε)
      _ = A * Wp * ε := by ring
  refine ⟨hb.1.trans (mul_le_mul_of_nonneg_right hAW (by positivity)), ?_⟩
  have hgd : 0 ≤ ((k : ℝ) + 2) ^ r' - ((k : ℝ) + 1) ^ r' := by
    have hr' : 1 ≤ r' := by dsimp only [r']; linarith
    have h1 := (rpow_first_diff_bounds hr' ((k : ℝ) + 1) (by positivity)).1
    rw [show ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 by ring] at h1
    linarith [mul_nonneg (by linarith : 0 ≤ r') (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (r' - 1))]
  exact hb.2.2.trans (pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (mul_nonneg hA_pos.le hε) (Finset.prod_nonneg (fun j _ => by positivity))) hgd)
    (mul_le_mul_of_nonneg_right hAW hgd) 2)

private lemma jacobi_right_half_int {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {C_p_int L_eff M_all M_coeff : ℝ} (hCp_int_pos : 0 < C_p_int) (hLeff : 0 ≤ L_eff)
    (hMall : 0 ≤ M_all) (hMc : 0 < M_coeff)
    (hcoeff : ∀ k : ℕ, |orthoA α β k| + |orthoB α β k| + |orthoC α β k| ≤ M_coeff)
    (hdev_near4 : ∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ k : ℕ,
      (1 - x) * ((k : ℝ) + 2) ^ 2 ≤ 4 →
      |(orthoB α β k - 2) * x + orthoA α β k| + |orthoC α β k + 1| ≤
        |α ^ 2 - 1 / 4| / ((k : ℝ) + 2) ^ 2 + L_eff / ((k : ℝ) + 2) ^ 3)
    (hdev_all : ∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ k : ℕ,
      |(orthoB α β k - 2) * x + orthoA α β k| + |orthoC α β k + 1| ≤ M_all / ((k : ℝ) + 2) ^ 2)
    (horthoP_ico : ∀ (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ∀ k : ℕ,
      |orthoP α β x k| ≤ C_p_int * (1 - x) ^ (-expPlus α / 2))
    (horthoP_unif : ∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ k : ℕ,
      |orthoP α β x k| ≤ C_p_int * ((k : ℝ) + 1) ^ (expPlus α))
    {ε : ℝ} {A' B' C' : ℕ → ℝ} {g₀ g₁ a₁ : ℝ} {n : ℕ}
    (hε : 0 ≤ ε) (hrel : jacobiRel α β ε A' B' C' g₀ g₁ a₁)
    (hsm_n2 : (M_coeff + 1) * ε * ((n : ℝ) + 2) ^ 2 ≤ 1) :
    let r : ℝ := expPlus α
    let r' : ℝ := r + 2
    let og₁ : ℝ := ((α + β + 2) / 2) / cScale α β 1
    let oa₁ : ℝ := ((α - β) / 2) / cScale α β 1
    let A : ℝ := max (1 + |og₁| + |oa₁|) (M_coeff * C_p_int)
    let Ltot_p : ℝ := (2 * r' * (r' - 1) * |r' - 2| + L_eff) / r'
    let C_d_int : ℝ := (A * Real.exp Ltot_p * r' * (3 : ℝ) ^ (r' - 1) + M_coeff * C_p_int) * Real.exp (M_all + 1)
    let pA' : ℕ → ℝ := fun k => A' k * (cScale α β (k + 1) / cScale α β (k + 2))
    let pB' : ℕ → ℝ := fun k => B' k * (cScale α β (k + 1) / cScale α β (k + 2))
    let pC' : ℕ → ℝ := fun k => C' k * (cScale α β k / cScale α β (k + 2))
    let ptilde : ℝ → ℕ → ℝ := fun x => recSeq pA' pB' pC' g₀ (g₁ / cScale α β 1) (a₁ / cScale α β 1) x
    ∀ x ∈ Set.Ico (0 : ℝ) (1 - 1 / ((n : ℝ) + 1) ^ 2),
      |ptilde x n - orthoP α β x n| ≤ C_d_int * ε * ((n : ℝ) + 1) * (1 - x) ^ (-(r + 1) / 2) := by
  intro r r' og₁ oa₁ A Ltot_p C_d_int pA' pB' pC' ptilde x hx
  have hr : 1 ≤ r := expPlus_ge_one α
  let C_init : ℝ := 1 + |og₁| + |oa₁|
  have hCinit : 1 ≤ C_init := by dsimp only [C_init]; linarith [abs_nonneg og₁, abs_nonneg oa₁]
  let C_0 : ℝ := M_coeff + 1
  have hC0_pos : 0 < C_0 := by dsimp only [C_0]; linarith only [hMc]
  have hA_pos : 0 < A := lt_of_lt_of_le (by linarith only [hCinit]) (le_max_left _ _)
  let Wp : ℝ := Real.exp Ltot_p
  let E_int1 : ℝ := Real.exp (M_all + 1)
  let C_d_near : ℝ := A * Wp
  have hCdi_pre_nn : 0 ≤ A * Wp * r' * (3 : ℝ) ^ (r' - 1) + M_coeff * C_p_int :=
    add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hA_pos.le (Real.exp_pos _).le) (by dsimp only [r']; linarith only [hr]))
        (Real.rpow_nonneg (by norm_num) _))
      (mul_nonneg hMc.le hCp_int_pos.le)
  have hCd_int_nn : 0 ≤ C_d_int := mul_nonneg hCdi_pre_nn (Real.exp_pos _).le
  have hrel_p : ∀ j, |pA' j - orthoA α β j| ≤ ε * |orthoA α β j| ∧
      |pB' j - orthoB α β j| ≤ ε * |orthoB α β j| ∧
      |pC' j - orthoC α β j| ≤ ε * |orthoC α β j| := by
    intro j
    have hr1 : 0 < cScale α β (j + 1) / cScale α β (j + 2) :=
      div_pos (cScale_pos hα hβ (j + 1)) (cScale_pos hα hβ (j + 2))
    have hr2 : 0 < cScale α β j / cScale α β (j + 2) :=
      div_pos (cScale_pos hα hβ j) (cScale_pos hα hβ (j + 2))
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [pA', orthoA]
      rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hr1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hrel.2.2.2 j).1 hr1.le
    · dsimp only [pB', orthoB]
      rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hr1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hrel.2.2.2 j).2.1 hr1.le
    · dsimp only [pC', orthoC]
      rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hr2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hrel.2.2.2 j).2.2 hr2.le
  have hd_near := jacobi_right_half_near hα hβ hCp_int_pos hLeff hMc hcoeff hdev_near4 horthoP_unif hε hrel hsm_n2
  have hx_lt1 : x < 1 := lt_of_lt_of_le hx.2 (by
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by positivity
    linarith)
  have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx_lt1.le⟩
  have hx_ico : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1, hx_lt1⟩
  have h1x_pos : 0 < 1 - x := by linarith
  have h1x_gt : 1 / ((n : ℝ) + 1) ^ 2 < 1 - x := by linarith [hx.2]
  have h1x2_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx_lt1]
  let s : ℝ := Real.sqrt (1 - x ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1x2_pos
  have hs_le1 : s ≤ 1 := by dsimp only [s]; rw [Real.sqrt_le_one]; nlinarith [hx.1, hx_lt1]
  have hs_ge : Real.sqrt (1 - x) ≤ s := Real.sqrt_le_sqrt (by nlinarith [hx.1, hx_lt1])
  have h1_le_invs : 1 ≤ 1 / s := (one_le_div hs_pos).mpr hs_le1
  have hs_gt_invn : 1 / ((n : ℝ) + 1) < s := by
    calc 1 / ((n : ℝ) + 1) = Real.sqrt (1 / ((n : ℝ) + 1) ^ 2) := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
      _ < Real.sqrt (1 - x) := Real.sqrt_lt_sqrt (by positivity) h1x_gt
      _ ≤ s := hs_ge
  have hinvs_lt : 1 / s < (n : ℝ) + 1 := by
    rw [div_lt_iff₀ hs_pos]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hs_gt_invn
    linarith
  let K : ℕ := Nat.floor (1 / s)
  have hK_le : (K : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
  have hK_gt : 1 / s < (K : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
  have hKn : K ≤ n := by
    have hlt : (K : ℝ) < (n : ℝ) + 1 := lt_of_le_of_lt hK_le hinvs_lt
    have : K < n + 1 := by exact_mod_cast hlt
    omega
  have hKx : (1 - x) * ((K : ℝ) + 1) ^ 2 ≤ 4 := by
    have h1 : (K : ℝ) + 1 ≤ 2 / s := by
      have h2s : 1 / s + 1 / s = 2 / s := by ring
      linarith only [hK_le, h1_le_invs, h2s]
    have hsq : ((K : ℝ) + 1) ^ 2 ≤ 4 / (1 - x ^ 2) := by
      calc ((K : ℝ) + 1) ^ 2 ≤ (2 / s) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 4 / s ^ 2 := by ring
        _ = 4 / (1 - x ^ 2) := by rw [Real.sq_sqrt h1x2_pos.le]
    calc (1 - x) * ((K : ℝ) + 1) ^ 2 ≤ (1 - x) * (4 / (1 - x ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq h1x_pos.le
      _ = 4 / (1 + x) := by
          have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
          rw [this]; field_simp
      _ ≤ 4 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one (by linarith [hx.1])
      _ = 4 := by ring
  have heK := (hd_near x hx_icc K hKn hKx K le_rfl).2
  have hdiff_le : ((K : ℝ) + 2) ^ r' - ((K : ℝ) + 1) ^ r' ≤ r' * (3 * (1 / s)) ^ (r' - 1) := by
    have hr'1 : 1 ≤ r' := by dsimp only [r']; linarith
    have h1 := (rpow_first_diff_bounds hr'1 ((K : ℝ) + 1) (by positivity)).2
    have hK2 : (K : ℝ) + 2 ≤ 3 * (1 / s) := by linarith
    have h2 := Real.rpow_le_rpow (by positivity) hK2 (by linarith : 0 ≤ r' - 1)
    have : ((K : ℝ) + 1 + 1) = (K : ℝ) + 2 := by ring
    rw [this] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith only [hr'1]))
  let L₀ : ℝ := C_d_near * ε * r' * (3 * (1 / s)) ^ (r' - 1)
  have hCdn_nn : 0 ≤ C_d_near * ε := mul_nonneg (mul_nonneg hA_pos.le (Real.exp_pos _).le) hε
  have hL0_nn : 0 ≤ L₀ :=
    mul_nonneg (mul_nonneg hCdn_nn (by dsimp only [r']; linarith only [hr]))
      (Real.rpow_nonneg (by positivity) _)
  have heK' : energy x (ptilde x (K + 1) - orthoP α β x (K + 1)) (ptilde x K - orthoP α β x K) ≤ L₀ ^ 2 := by
    have hr'1 : 1 ≤ r' := by dsimp only [r']; linarith
    have hgd : 0 ≤ ((K : ℝ) + 2) ^ r' - ((K : ℝ) + 1) ^ r' := by
      have h1 := (rpow_first_diff_bounds hr'1 ((K : ℝ) + 1) (by positivity)).1
      rw [show ((K : ℝ) + 1) + 1 = (K : ℝ) + 2 by ring] at h1
      linarith [mul_nonneg (by linarith : 0 ≤ r') (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1) (r' - 1))]
    have hmul_le : C_d_near * ε * (((K : ℝ) + 2) ^ r' - ((K : ℝ) + 1) ^ r') ≤ L₀ := by
      calc C_d_near * ε * (((K : ℝ) + 2) ^ r' - ((K : ℝ) + 1) ^ r')
          ≤ C_d_near * ε * (r' * (3 * (1 / s)) ^ (r' - 1)) := mul_le_mul_of_nonneg_left hdiff_le hCdn_nn
        _ = L₀ := by dsimp only [L₀]; ring
    exact heK.trans (pow_le_pow_left₀ (mul_nonneg hCdn_nn hgd) hmul_le 2)
  let d : ℕ → ℝ := fun j => ptilde x j - orthoP α β x j
  let η : ℕ → ℝ := fun j =>
    ((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) + (orthoC α β j + 1) * d j +
    ((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde x (j + 1) +
    (pC' j - orthoC α β j) * ptilde x j
  let F : ℝ := M_coeff * C_p_int * ε * (1 - x) ^ (-r / 2)
  have hF_nn : 0 ≤ F :=
    mul_nonneg (mul_nonneg (mul_nonneg hMc.le hCp_int_pos.le) hε) (Real.rpow_nonneg h1x_pos.le _)
  have hrec : ∀ j, K ≤ j → j < n → d (j + 2) = 2 * x * d (j + 1) - d j + η j := by
    intro j _ _; dsimp only [d, η, ptilde, orthoP, recSeq]; ring
  have hη : ∀ j, K ≤ j → j < n →
      |η j| ≤ (M_all / ((j : ℝ) + 2) ^ 2 + C_0 * ε) * max |d (j + 1)| |d j| + F := by
    intro j _ _
    have hd_dev := hdev_all x hx_icc j
    have hp_max : max |orthoP α β x (j + 1)| |orthoP α β x j| ≤ C_p_int * (1 - x) ^ (-r / 2) :=
      max_le (horthoP_ico x hx_ico (j + 1)) (horthoP_ico x hx_ico j)
    have hpt1 : |ptilde x (j + 1)| ≤ |orthoP α β x (j + 1)| + |d (j + 1)| := by
      rw [show ptilde x (j + 1) = orthoP α β x (j + 1) + d (j + 1) by dsimp only [d]; ring]
      exact abs_add_le _ _
    have hpt0 : |ptilde x j| ≤ |orthoP α β x j| + |d j| := by
      rw [show ptilde x j = orthoP α β x j + d j by dsimp only [d]; ring]
      exact abs_add_le _ _
    have hpt_max : max |ptilde x (j + 1)| |ptilde x j| ≤
        C_p_int * (1 - x) ^ (-r / 2) + max |d (j + 1)| |d j| := by
      apply max_le
      · linarith only [hpt1, hp_max, le_max_left |orthoP α β x (j + 1)| |orthoP α β x j|,
          le_max_left |d (j + 1)| |d j|]
      · linarith only [hpt0, hp_max, le_max_right |orthoP α β x (j + 1)| |orthoP α β x j|,
          le_max_right |d (j + 1)| |d j|]
    have hpart1 : |((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) +
        (orthoC α β j + 1) * d j| ≤
        (M_all / ((j : ℝ) + 2) ^ 2) * max |d (j + 1)| |d j| := by
      calc |((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) + (orthoC α β j + 1) * d j|
          ≤ |(orthoB α β j - 2) * x + orthoA α β j| * |d (j + 1)| +
            |orthoC α β j + 1| * |d j| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (|(orthoB α β j - 2) * x + orthoA α β j| + |orthoC α β j + 1|) *
              max |d (j + 1)| |d j| := by
            have h1 := le_max_left |d (j + 1)| |d j|
            have h2 := le_max_right |d (j + 1)| |d j|
            nlinarith only [h1, h2, abs_nonneg ((orthoB α β j - 2) * x + orthoA α β j),
              abs_nonneg (orthoC α β j + 1)]
        _ ≤ (M_all / ((j : ℝ) + 2) ^ 2) * max |d (j + 1)| |d j| :=
            mul_le_mul_of_nonneg_right hd_dev (le_trans (abs_nonneg _) (le_max_left _ _))
    have hpart2 : |((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde x (j + 1) +
        (pC' j - orthoC α β j) * ptilde x j| ≤
        M_coeff * ε * (C_p_int * (1 - x) ^ (-r / 2) + max |d (j + 1)| |d j|) := by
      have hab : |(pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x| ≤
          ε * (|orthoA α β j| + |orthoB α β j|) := by
        have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx_lt1.le⟩
        calc |(pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x|
            ≤ |pA' j - orthoA α β j| + |pB' j - orthoB α β j| * |x| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ ε * |orthoA α β j| + (ε * |orthoB α β j|) * 1 :=
              add_le_add (hrel_p j).1
                (mul_le_mul (hrel_p j).2.1 hx_abs (abs_nonneg _) (by positivity))
          _ = ε * (|orthoA α β j| + |orthoB α β j|) := by ring
      have hc' : |pC' j - orthoC α β j| ≤ ε * |orthoC α β j| := (hrel_p j).2.2
      calc |((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde x (j + 1) +
            (pC' j - orthoC α β j) * ptilde x j|
          ≤ |(pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x| * |ptilde x (j + 1)| +
            |pC' j - orthoC α β j| * |ptilde x j| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (ε * (|orthoA α β j| + |orthoB α β j|) + ε * |orthoC α β j|) *
              max |ptilde x (j + 1)| |ptilde x j| := by
            have h1 := le_max_left |ptilde x (j + 1)| |ptilde x j|
            have h2 := le_max_right |ptilde x (j + 1)| |ptilde x j|
            have h3 : |(pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x| * |ptilde x (j + 1)| ≤
                ε * (|orthoA α β j| + |orthoB α β j|) * max |ptilde x (j + 1)| |ptilde x j| :=
              mul_le_mul hab h1 (abs_nonneg _) (by positivity)
            have h4 : |pC' j - orthoC α β j| * |ptilde x j| ≤
                ε * |orthoC α β j| * max |ptilde x (j + 1)| |ptilde x j| :=
              mul_le_mul hc' h2 (abs_nonneg _) (by positivity)
            have h5 : ε * (|orthoA α β j| + |orthoB α β j|) * max |ptilde x (j + 1)| |ptilde x j| +
                ε * |orthoC α β j| * max |ptilde x (j + 1)| |ptilde x j| =
                (ε * (|orthoA α β j| + |orthoB α β j|) + ε * |orthoC α β j|) *
                  max |ptilde x (j + 1)| |ptilde x j| := by ring
            linarith only [h3, h4, h5]
        _ = (|orthoA α β j| + |orthoB α β j| + |orthoC α β j|) * ε *
              max |ptilde x (j + 1)| |ptilde x j| := by ring
        _ ≤ M_coeff * ε * (C_p_int * (1 - x) ^ (-r / 2) + max |d (j + 1)| |d j|) := by
            have h1 := hcoeff j
            have h2 : 0 ≤ max |ptilde x (j + 1)| |ptilde x j| :=
              le_trans (abs_nonneg _) (le_max_left _ _)
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hε) hpt_max h2 (by positivity)
    have htri : |η j| ≤ |((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) +
        (orthoC α β j + 1) * d j| +
        |((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde x (j + 1) +
        (pC' j - orthoC α β j) * ptilde x j| := by
      dsimp only [η]
      rw [show ((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) + (orthoC α β j + 1) * d j +
          ((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde x (j + 1) +
          (pC' j - orthoC α β j) * ptilde x j =
          (((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) + (orthoC α β j + 1) * d j) +
          (((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde x (j + 1) +
          (pC' j - orthoC α β j) * ptilde x j) by ring]
      exact abs_add_le _ _
    have hM_le_C0 : M_coeff * ε * max |d (j + 1)| |d j| ≤ C_0 * ε * max |d (j + 1)| |d j| := by
      have hnn : 0 ≤ ε * max |d (j + 1)| |d j| :=
        mul_nonneg hε (le_trans (abs_nonneg _) (le_max_left _ _))
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp only [C_0]; linarith) hnn
    have hF : M_coeff * ε * (C_p_int * (1 - x) ^ (-r / 2) + max |d (j + 1)| |d j|) =
        M_coeff * ε * max |d (j + 1)| |d j| + F := by dsimp only [F]; ring
    have hadd : (M_all / ((j : ℝ) + 2) ^ 2) * max |d (j + 1)| |d j| + C_0 * ε * max |d (j + 1)| |d j| =
        (M_all / ((j : ℝ) + 2) ^ 2 + C_0 * ε) * max |d (j + 1)| |d j| := by ring
    linarith only [htri, hpart1, hpart2, hF, hM_le_C0, hadd]
  have habsx : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx_lt1⟩
  have hen := interior_energy_pert habsx hMall hC0_pos.le hε hF_nn d η K n L₀ hL0_nn heK' hrec hη n hKn le_rfl
  have hprod_le : ∏ j ∈ Finset.Ico K n,
      (1 + M_all / (s * ((j : ℝ) + 2) ^ 2) + C_0 * ε / s) ≤ E_int1 := by
    have hrew : ∀ j ∈ Finset.Ico K n,
        1 + M_all / (s * ((j : ℝ) + 2) ^ 2) + C_0 * ε / s =
        1 + (M_all / (s * ((j : ℝ) + 2) ^ 2) + C_0 * ε / s) := fun _ _ => by ring
    rw [Finset.prod_congr rfl hrew]
    calc ∏ j ∈ Finset.Ico K n, (1 + (M_all / (s * ((j : ℝ) + 2) ^ 2) + C_0 * ε / s))
        ≤ Real.exp (∑ j ∈ Finset.Ico K n, (M_all / (s * ((j : ℝ) + 2) ^ 2) + C_0 * ε / s)) :=
          prod_one_add_le_exp _ _ (fun j _ => by positivity)
      _ ≤ Real.exp (M_all + 1) := by
          apply Real.exp_le_exp.mpr
          rw [Finset.sum_add_distrib]
          have hs1 : ∑ j ∈ Finset.Ico K n, M_all / (s * ((j : ℝ) + 2) ^ 2) ≤ M_all := by
            have hsum : ∑ j ∈ Finset.Ico K n, M_all / (s * ((j : ℝ) + 2) ^ 2) =
                (M_all / s) * ∑ j ∈ Finset.Ico K n, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [div_mul_div_comm, mul_one]
            rw [hsum]
            have hsK : (1 : ℝ) / ((K : ℝ) + 1) ≤ s := by
              rw [div_le_iff₀ (by positivity)]
              have := (div_lt_iff₀ hs_pos).mp hK_gt
              linarith
            calc (M_all / s) * ∑ j ∈ Finset.Ico K n, (1 : ℝ) / ((j : ℝ) + 2) ^ 2
                ≤ (M_all / s) * (1 / ((K : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left (sum_inv_sq_from_le K n) (by positivity)
              _ ≤ (M_all / s) * s := mul_le_mul_of_nonneg_left hsK (by positivity)
              _ = M_all := div_mul_cancel₀ M_all hs_pos.ne'
          have hs2 : ∑ _j ∈ Finset.Ico K n, C_0 * ε / s ≤ 1 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.Ico K n).card : ℝ) ≤ (n : ℝ) + 1 := by
              have : (Finset.Ico K n).card ≤ n + 1 := by simpa using Nat.le_succ_of_le (Nat.sub_le n K)
              exact_mod_cast this
            calc ((Finset.Ico K n).card : ℝ) * (C_0 * ε / s)
                = ((Finset.Ico K n).card : ℝ) * (C_0 * ε) * (1 / s) := by ring
              _ ≤ ((n : ℝ) + 1) * (C_0 * ε) * ((n : ℝ) + 1) := by
                  apply mul_le_mul (mul_le_mul_of_nonneg_right hcard (by positivity))
                    hinvs_lt.le (by positivity) (by positivity)
              _ = C_0 * ε * ((n : ℝ) + 1) ^ 2 := by ring
              _ ≤ C_0 * ε * ((n : ℝ) + 2) ^ 2 := by
                  gcongr; linarith
              _ ≤ 1 := hsm_n2
          linarith only [hs1, hs2]
  have h1x_r : (1 / s) ^ r ≤ (1 - x) ^ (-r / 2) := by
    have h1 : 1 / s ≤ (1 - x) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg h1x_pos.le, ← Real.sqrt_eq_rpow, one_div]
      exact inv_anti₀ (Real.sqrt_pos.mpr h1x_pos) hs_ge
    calc (1 / s) ^ r ≤ ((1 - x) ^ (-(1 / 2 : ℝ))) ^ r :=
          Real.rpow_le_rpow (by positivity) h1 (by linarith)
      _ = (1 - x) ^ (-r / 2) := by rw [← Real.rpow_mul h1x_pos.le]; congr 1; ring
  have hL0_bound : L₀ ≤ A * Wp * r' * (3 : ℝ) ^ (r' - 1) * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2) := by
    dsimp only [L₀, C_d_near]
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have hpow_split : (1 / s) ^ (r' - 1) = (1 / s) * (1 / s) ^ r := by
      rw [show r' - 1 = 1 + r by dsimp only [r']; ring,
        Real.rpow_add (by positivity), Real.rpow_one]
    rw [hpow_split]
    have hprod : (1 / s) * (1 / s) ^ r ≤ ((n : ℝ) + 1) * (1 - x) ^ (-r / 2) :=
      mul_le_mul hinvs_lt.le h1x_r (by positivity) (by positivity)
    have hnn : 0 ≤ A * Wp * r' * (3 : ℝ) ^ (r' - 1) * ε :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA_pos.le (Real.exp_pos _).le)
        (by dsimp only [r']; linarith only [hr])) (Real.rpow_nonneg (by norm_num) _)) hε
    calc A * Wp * ε * r' * ((3 : ℝ) ^ (r' - 1) * ((1 / s) * (1 / s) ^ r))
        = (A * Wp * r' * (3 : ℝ) ^ (r' - 1) * ε) * ((1 / s) * (1 / s) ^ r) := by ring
      _ ≤ (A * Wp * r' * (3 : ℝ) ^ (r' - 1) * ε) * (((n : ℝ) + 1) * (1 - x) ^ (-r / 2)) :=
          mul_le_mul_of_nonneg_left hprod hnn
      _ = A * Wp * r' * (3 : ℝ) ^ (r' - 1) * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2) := by ring
  have hnF_bound : ((n - K : ℕ) : ℝ) * F ≤ M_coeff * C_p_int * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2) := by
    have hcard : ((n - K : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      have : n - K ≤ n + 1 := by omega
      exact_mod_cast this
    dsimp only [F]
    calc ((n - K : ℕ) : ℝ) * (M_coeff * C_p_int * ε * (1 - x) ^ (-r / 2))
        ≤ ((n : ℝ) + 1) * (M_coeff * C_p_int * ε * (1 - x) ^ (-r / 2)) :=
          mul_le_mul_of_nonneg_right hcard hF_nn
      _ = M_coeff * C_p_int * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2) := by ring
  have hP_nn : 0 ≤ ∏ j ∈ Finset.Ico K n, (1 + M_all / (s * ((j : ℝ) + 2) ^ 2) + C_0 * ε / s) :=
    Finset.prod_nonneg (fun j _ => by positivity)
  have htot_L : (L₀ + ((n - K : ℕ) : ℝ) * F) *
      ∏ j ∈ Finset.Ico K n, (1 + M_all / (s * ((j : ℝ) + 2) ^ 2) + C_0 * ε / s) ≤
      C_d_int * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2) := by
    have hsum : L₀ + ((n - K : ℕ) : ℝ) * F ≤
        (A * Wp * r' * (3 : ℝ) ^ (r' - 1) + M_coeff * C_p_int) * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2) := by
      have heq : A * Wp * r' * (3 : ℝ) ^ (r' - 1) * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2) +
          M_coeff * C_p_int * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2) =
          (A * Wp * r' * (3 : ℝ) ^ (r' - 1) + M_coeff * C_p_int) * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2) := by ring
      linarith only [hL0_bound, hnF_bound, heq]
    have hfac_nn : 0 ≤ (A * Wp * r' * (3 : ℝ) ^ (r' - 1) + M_coeff * C_p_int) * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCdi_pre_nn hε) (by positivity)) (Real.rpow_nonneg h1x_pos.le _)
    dsimp only [C_d_int]
    calc (L₀ + ((n - K : ℕ) : ℝ) * F) *
          ∏ j ∈ Finset.Ico K n, (1 + M_all / (s * ((j : ℝ) + 2) ^ 2) + C_0 * ε / s)
        ≤ ((A * Wp * r' * (3 : ℝ) ^ (r' - 1) + M_coeff * C_p_int) * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2)) *
            E_int1 := mul_le_mul hsum hprod_le hP_nn hfac_nn
      _ = (A * Wp * r' * (3 : ℝ) ^ (r' - 1) + M_coeff * C_p_int) * E_int1 * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2) := by ring
  have hCd_nn : 0 ≤ C_d_int * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCd_int_nn hε) (by positivity)) (Real.rpow_nonneg h1x_pos.le _)
  have hLF_nn : 0 ≤ L₀ + ((n - K : ℕ) : ℝ) * F := add_nonneg hL0_nn (mul_nonneg (Nat.cast_nonneg _) hF_nn)
  have hint := (energy_interior x (d (n + 1)) (d n)
    (C_d_int * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2)) habsx hCd_nn
    (hen.trans (pow_le_pow_left₀ (mul_nonneg hLF_nn hP_nn) htot_L 2))).2
  calc |d n| ≤ (C_d_int * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2)) / s := hint
    _ ≤ (C_d_int * ε * ((n : ℝ) + 1) * (1 - x) ^ (-r / 2)) / Real.sqrt (1 - x) :=
        div_le_div_of_nonneg_left hCd_nn (Real.sqrt_pos.mpr h1x_pos) hs_ge
    _ = C_d_int * ε * ((n : ℝ) + 1) * ((1 - x) ^ (-r / 2) / (1 - x) ^ (1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow]; ring
    _ = C_d_int * ε * ((n : ℝ) + 1) * (1 - x) ^ (-(r + 1) / 2) := by
        rw [← Real.rpow_sub h1x_pos]; congr 2; ring

lemma jacobi_right_half_bounds {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → ∀ n : ℕ,
        |jacobiP α β x n| ≤ C * ((n : ℝ) + 1) ^ (expPlus α - 1 / 2)) ∧
      (∀ (ε : ℝ) (A' B' C' : ℕ → ℝ) (g₀ g₁ a₁ : ℝ) (n : ℕ),
        0 ≤ ε → jacobiRel α β ε A' B' C' g₀ g₁ a₁ →
        ε * ((n : ℝ) + 1) ^ 2 ≤ c →
        (∀ x ∈ Set.Icc (0 : ℝ) 1,
          |recSeq A' B' C' g₀ g₁ a₁ x n - jacobiP α β x n| ≤
            C * ε * ((n : ℝ) + 1) ^ (expPlus α + 3 / 2)) ∧
        (∀ x ∈ Set.Ico (0 : ℝ) (1 - 1 / ((n : ℝ) + 1) ^ 2),
          |recSeq A' B' C' g₀ g₁ a₁ x n - jacobiP α β x n| ≤
            C * ε * Real.sqrt ((n : ℝ) + 1) * (1 - x) ^ (-(expPlus α + 1) / 2))) := by
  obtain ⟨C_p_int, L_eff, M_all, M_coeff, hCp_int_pos, hLeff, hMall, hMc,
    hcoeff, hdev_near4, hdev_all, horthoP_ico, horthoP_unif⟩ := orthoP_right_half_bounds hα hβ
  obtain ⟨C_c, hCc, hcScale⟩ := cScale_le_inv_sqrt hα hβ
  let r : ℝ := expPlus α
  have hr : 1 ≤ r := expPlus_ge_one α
  let og₁ : ℝ := ((α + β + 2) / 2) / cScale α β 1
  let oa₁ : ℝ := ((α - β) / 2) / cScale α β 1
  let C_init : ℝ := 1 + |og₁| + |oa₁|
  have hCinit : 1 ≤ C_init := by dsimp only [C_init]; linarith [abs_nonneg og₁, abs_nonneg oa₁]
  let r' : ℝ := r + 2
  let C_0 : ℝ := M_coeff + 1
  have hC0_pos : 0 < C_0 := by dsimp only [C_0]; linarith only [hMc]
  let c : ℝ := 1 / (4 * C_0)
  have hc_pos : 0 < c := by positivity
  let A : ℝ := max C_init (M_coeff * C_p_int)
  have hA_pos : 0 < A := lt_of_lt_of_le (by linarith only [hCinit]) (le_max_left _ _)
  let Ltot_p : ℝ := (2 * r' * (r' - 1) * |r' - 2| + L_eff) / r'
  let Wp : ℝ := Real.exp Ltot_p
  let E_int1 : ℝ := Real.exp (M_all + 1)
  let C_d_near : ℝ := A * Wp
  let C_d_int : ℝ := (A * Wp * r' * (3 : ℝ) ^ (r' - 1) + M_coeff * C_p_int) * E_int1
  have hCdi_pre_nn : 0 ≤ A * Wp * r' * (3 : ℝ) ^ (r' - 1) + M_coeff * C_p_int :=
    add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hA_pos.le (Real.exp_pos _).le) (by dsimp only [r']; linarith only [hr]))
        (Real.rpow_nonneg (by norm_num) _))
      (mul_nonneg hMc.le hCp_int_pos.le)
  have hCd_int_nn : 0 ≤ C_d_int := mul_nonneg hCdi_pre_nn (Real.exp_pos _).le
  have hCd_near_le : C_d_near ≤ C_d_int := by
    dsimp only [C_d_near, C_d_int, E_int1, r']
    have hAW_nn : 0 ≤ A * Wp := mul_nonneg hA_pos.le (Real.exp_pos _).le
    have h1 : A * Wp ≤ A * Wp * (r + 2) := le_mul_of_one_le_right hAW_nn (by linarith only [hr])
    have h2 : A * Wp * (r + 2) ≤ A * Wp * (r + 2) * (3 : ℝ) ^ (r + 2 - 1) :=
      le_mul_of_one_le_right (mul_nonneg hAW_nn (by linarith only [hr]))
        (Real.one_le_rpow (by norm_num) (by linarith only [hr]))
    have h3 : A * Wp ≤ A * Wp * (r + 2) * (3 : ℝ) ^ (r + 2 - 1) + M_coeff * C_p_int := by
      linarith only [h1, h2, mul_nonneg hMc.le hCp_int_pos.le]
    exact h3.trans (le_mul_of_one_le_right (by linarith only [hAW_nn, h3]) (Real.one_le_exp (by linarith only [hMall])))
  let C_final : ℝ := max (C_c * C_p_int) (C_c * C_d_int)
  have hCfinal_pos : 0 < C_final := lt_of_lt_of_le (mul_pos hCc hCp_int_pos) (le_max_left _ _)
  refine ⟨C_final, c, hCfinal_pos, hc_pos, ?_, ?_⟩
  · -- Unperturbed jacobiP bound on `[0, 1]`
    intro x hx n
    rw [jacobiP_eq_cScale_mul_orthoP hα hβ x n, abs_mul, abs_of_pos (cScale_pos hα hβ n)]
    have h1 := hcScale n
    have h2 := horthoP_unif x hx n
    have hpow : ((n : ℝ) + 1) ^ r / Real.sqrt ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (r - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (by positivity)]
    calc cScale α β n * |orthoP α β x n|
        ≤ (C_c / Real.sqrt ((n : ℝ) + 1)) * (C_p_int * ((n : ℝ) + 1) ^ r) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (C_c * C_p_int) * (((n : ℝ) + 1) ^ r / Real.sqrt ((n : ℝ) + 1)) := by ring
      _ = (C_c * C_p_int) * ((n : ℝ) + 1) ^ (r - 1 / 2) := by rw [hpow]
      _ ≤ C_final * ((n : ℝ) + 1) ^ (r - 1 / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- Perturbed bounds on `[0, 1]`
    intro ε A' B' C' g₀ g₁ a₁ n hε hrel hsmall
    let pA' : ℕ → ℝ := fun k => A' k * (cScale α β (k + 1) / cScale α β (k + 2))
    let pB' : ℕ → ℝ := fun k => B' k * (cScale α β (k + 1) / cScale α β (k + 2))
    let pC' : ℕ → ℝ := fun k => C' k * (cScale α β k / cScale α β (k + 2))
    let pg₁ : ℝ := g₁ / cScale α β 1
    let pa₁ : ℝ := a₁ / cScale α β 1
    let ptilde : ℝ → ℕ → ℝ := fun x => recSeq pA' pB' pC' g₀ pg₁ pa₁ x
    have hrel_p : |g₀ - 1| ≤ ε ∧ |pg₁ - og₁| ≤ ε * |og₁| ∧ |pa₁ - oa₁| ≤ ε * |oa₁| ∧
        ∀ k, |pA' k - orthoA α β k| ≤ ε * |orthoA α β k| ∧
             |pB' k - orthoB α β k| ≤ ε * |orthoB α β k| ∧
             |pC' k - orthoC α β k| ≤ ε * |orthoC α β k| := by
      have hc1 : 0 < cScale α β 1 := cScale_pos hα hβ 1
      refine ⟨hrel.1, ?_, ?_, fun k => ?_⟩
      · dsimp only [pg₁, og₁]
        rw [← sub_div, abs_div, abs_div, abs_of_pos hc1, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hrel.2.1 hc1.le
      · dsimp only [pa₁, oa₁]
        rw [← sub_div, abs_div, abs_div, abs_of_pos hc1, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hrel.2.2.1 hc1.le
      · have hr1 : 0 < cScale α β (k + 1) / cScale α β (k + 2) :=
          div_pos (cScale_pos hα hβ (k + 1)) (cScale_pos hα hβ (k + 2))
        have hr2 : 0 < cScale α β k / cScale α β (k + 2) :=
          div_pos (cScale_pos hα hβ k) (cScale_pos hα hβ (k + 2))
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [pA', orthoA]
          rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hr1, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hrel.2.2.2 k).1 hr1.le
        · dsimp only [pB', orthoB]
          rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hr1, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hrel.2.2.2 k).2.1 hr1.le
        · dsimp only [pC', orthoC]
          rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hr2, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hrel.2.2.2 k).2.2 hr2.le
    have hsm_n2 : C_0 * ε * ((n : ℝ) + 2) ^ 2 ≤ 1 := by
      have hsq4 : ((n : ℝ) + 2) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc C_0 * ε * ((n : ℝ) + 2) ^ 2 ≤ C_0 * ε * (4 * ((n : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq4 (mul_nonneg hC0_pos.le hε)
        _ = (4 * C_0) * (ε * ((n : ℝ) + 1) ^ 2) := by ring
        _ ≤ (4 * C_0) * c := mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = 1 := by dsimp only [c]; field_simp
    have hd_near := jacobi_right_half_near hα hβ hCp_int_pos hLeff hMc hcoeff hdev_near4 horthoP_unif hε hrel hsm_n2
    have hd_int := jacobi_right_half_int hα hβ hCp_int_pos hLeff hMall hMc hcoeff hdev_near4 hdev_all horthoP_ico horthoP_unif hε hrel hsm_n2
    refine ⟨?_, ?_⟩
    · intro x hx
      have hrescale : recSeq A' B' C' g₀ g₁ a₁ x n - jacobiP α β x n =
          cScale α β n * (ptilde x n - orthoP α β x n) := by
        rw [recSeq_rescale hα hβ A' B' C' g₀ g₁ a₁ x n, jacobiP_eq_cScale_mul_orthoP hα hβ x n]
        ring
      rw [hrescale, abs_mul, abs_of_pos (cScale_pos hα hβ n)]
      have hdn : |ptilde x n - orthoP α β x n| ≤ C_d_int * ε * ((n : ℝ) + 1) ^ r' := by
        by_cases hlt : x < 1 - 1 / ((n : ℝ) + 1) ^ 2
        · have h1 := hd_int x ⟨hx.1, hlt⟩
          have h1x_gt : 1 / ((n : ℝ) + 1) ^ 2 < 1 - x := by linarith
          have h1x_pos : 0 < 1 - x := lt_trans (by positivity) h1x_gt
          have hpow : (1 - x) ^ (-(r + 1) / 2) ≤ ((n : ℝ) + 1) ^ (r + 1) := by
            have hinv : (1 - x)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 := by
              rw [inv_le_comm₀ h1x_pos (by positivity)]
              simpa [one_div] using h1x_gt.le
            calc (1 - x) ^ (-(r + 1) / 2)
                = ((1 - x)⁻¹) ^ ((r + 1) / 2) := by
                  rw [Real.inv_rpow h1x_pos.le, ← Real.rpow_neg h1x_pos.le]; congr 1; ring
              _ ≤ (((n : ℝ) + 1) ^ (2 : ℕ)) ^ ((r + 1) / 2) :=
                  Real.rpow_le_rpow (by positivity) hinv (by linarith)
              _ = ((n : ℝ) + 1) ^ (r + 1) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
          have hCdi_nn : 0 ≤ C_d_int * ε * ((n : ℝ) + 1) :=
            mul_nonneg (mul_nonneg hCd_int_nn hε) (by positivity)
          calc |ptilde x n - orthoP α β x n|
              ≤ C_d_int * ε * ((n : ℝ) + 1) * (1 - x) ^ (-(r + 1) / 2) := h1
            _ ≤ C_d_int * ε * ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (r + 1) :=
                mul_le_mul_of_nonneg_left hpow hCdi_nn
            _ = C_d_int * ε * ((n : ℝ) + 1) ^ r' := by
                have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                have hmul : ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (r + 1) = ((n : ℝ) + 1) ^ r' := by
                  calc ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (r + 1)
                      = ((n : ℝ) + 1) ^ (1 : ℝ) * ((n : ℝ) + 1) ^ (r + 1) := by rw [Real.rpow_one]
                    _ = ((n : ℝ) + 1) ^ (1 + (r + 1)) := (Real.rpow_add hn1 _ _).symm
                    _ = ((n : ℝ) + 1) ^ r' := by dsimp only [r']; congr 1; ring
                rw [mul_assoc, hmul]
        · have hlt' := not_lt.mp hlt
          have h1x : (1 - x) * ((n : ℝ) + 1) ^ 2 ≤ 4 := by
            have hle1 : (1 - x) * ((n : ℝ) + 1) ^ 2 ≤ 1 := by
              rw [← le_div_iff₀ (by positivity)]
              linarith only [hlt']
            linarith only [hle1]
          have h1 := (hd_near x hx n le_rfl h1x n le_rfl).1
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCd_near_le hε) (by positivity))
      have hpow : ((n : ℝ) + 1) ^ r' / Real.sqrt ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (r + 3 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (by positivity)]
        dsimp only [r']; congr 1; ring
      calc cScale α β n * |ptilde x n - orthoP α β x n|
          ≤ (C_c / Real.sqrt ((n : ℝ) + 1)) * (C_d_int * ε * ((n : ℝ) + 1) ^ r') :=
            mul_le_mul (hcScale n) hdn (abs_nonneg _) (by positivity)
        _ = (C_c * C_d_int) * ε * (((n : ℝ) + 1) ^ r' / Real.sqrt ((n : ℝ) + 1)) := by ring
        _ = (C_c * C_d_int) * ε * ((n : ℝ) + 1) ^ (r + 3 / 2) := by rw [hpow]
        _ ≤ C_final * ε * ((n : ℝ) + 1) ^ (r + 3 / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hε) (by positivity)
    · intro x hx
      have hrescale : recSeq A' B' C' g₀ g₁ a₁ x n - jacobiP α β x n =
          cScale α β n * (ptilde x n - orthoP α β x n) := by
        rw [recSeq_rescale hα hβ A' B' C' g₀ g₁ a₁ x n, jacobiP_eq_cScale_mul_orthoP hα hβ x n]
        ring
      rw [hrescale, abs_mul, abs_of_pos (cScale_pos hα hβ n)]
      have hdn := hd_int x hx
      have hsqrt : ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) = Real.sqrt ((n : ℝ) + 1) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne', Real.mul_self_sqrt (by positivity)]
      calc cScale α β n * |ptilde x n - orthoP α β x n|
          ≤ (C_c / Real.sqrt ((n : ℝ) + 1)) *
              (C_d_int * ε * ((n : ℝ) + 1) * (1 - x) ^ (-(r + 1) / 2)) :=
            mul_le_mul (hcScale n) hdn (abs_nonneg _) (by positivity)
        _ = (C_c * C_d_int) * ε * (((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1)) * (1 - x) ^ (-(r + 1) / 2) := by ring
        _ = (C_c * C_d_int) * ε * Real.sqrt ((n : ℝ) + 1) * (1 - x) ^ (-(r + 1) / 2) := by rw [hsqrt]
        _ ≤ C_final * ε * Real.sqrt ((n : ℝ) + 1) * (1 - x) ^ (-(r + 1) / 2) := by
            have h1x_pos : 0 < 1 - x := by
              have : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
              linarith [hx.2]
            have hnn : 0 ≤ ε * Real.sqrt ((n : ℝ) + 1) * (1 - x) ^ (-(r + 1) / 2) := by positivity
            calc (C_c * C_d_int) * ε * Real.sqrt ((n : ℝ) + 1) * (1 - x) ^ (-(r + 1) / 2)
                = (C_c * C_d_int) * (ε * Real.sqrt ((n : ℝ) + 1) * (1 - x) ^ (-(r + 1) / 2)) := by ring
              _ ≤ C_final * (ε * Real.sqrt ((n : ℝ) + 1) * (1 - x) ^ (-(r + 1) / 2)) :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) hnn
              _ = C_final * ε * Real.sqrt ((n : ℝ) + 1) * (1 - x) ^ (-(r + 1) / 2) := by ring

/-! Section 7: Symmetry `x ↦ -x` swapping `α` and `β` -/

lemma jacobiDen_swap (α β : ℝ) (k : ℕ) : jacobiDen β α k = jacobiDen α β k := by
  unfold jacobiDen; ring

lemma jacobiA_swap (α β : ℝ) (k : ℕ) : jacobiA β α k = -jacobiA α β k := by
  unfold jacobiA; rw [jacobiDen_swap]; ring

lemma jacobiB_swap (α β : ℝ) (k : ℕ) : jacobiB β α k = jacobiB α β k := by
  unfold jacobiB; rw [jacobiDen_swap]; ring

lemma jacobiC_swap (α β : ℝ) (k : ℕ) : jacobiC β α k = jacobiC α β k := by
  unfold jacobiC; rw [jacobiDen_swap]; ring

lemma recSeq_neg (A B C : ℕ → ℝ) (g₀ g₁ a₁ x : ℝ) (n : ℕ) :
    recSeq (fun k => -A k) B C g₀ g₁ (-a₁) (-x) n =
      (-1 : ℝ) ^ n * recSeq A B C g₀ g₁ a₁ x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [recSeq]
  | one => simp [recSeq]; ring
  | more k h₀ h₁ =>
    simp only [recSeq]
    rw [h₀, h₁]
    rw [pow_succ, pow_succ]
    ring

lemma jacobiP_neg (α β x : ℝ) (n : ℕ) :
    jacobiP β α (-x) n = (-1 : ℝ) ^ n * jacobiP α β x n := by
  unfold jacobiP
  have h1 : jacobiA β α = fun k => -jacobiA α β k := funext (jacobiA_swap α β)
  have h2 : jacobiB β α = jacobiB α β := funext (jacobiB_swap α β)
  have h3 : jacobiC β α = jacobiC α β := funext (jacobiC_swap α β)
  have h4 : (β + α + 2) / 2 = (α + β + 2) / 2 := by ring
  have h5 : (β - α) / 2 = -((α - β) / 2) := by ring
  rw [h1, h2, h3, h4, h5]
  exact recSeq_neg (jacobiA α β) (jacobiB α β) (jacobiC α β) 1 ((α + β + 2) / 2) ((α - β) / 2) x n

lemma jacobiRel_swap {α β ε : ℝ} {A' B' C' : ℕ → ℝ} {g₀ g₁ a₁ : ℝ}
    (h : jacobiRel α β ε A' B' C' g₀ g₁ a₁) :
    jacobiRel β α ε (fun k => -A' k) B' C' g₀ g₁ (-a₁) := by
  refine ⟨h.1, ?_, ?_, fun k => ⟨?_, ?_, ?_⟩⟩
  · simpa [add_comm] using h.2.1
  · have : -a₁ - (β - α) / 2 = -(a₁ - (α - β) / 2) := by ring
    have h2 : (β - α) / 2 = -((α - β) / 2) := by ring
    rw [this, h2, abs_neg, abs_neg]
    exact h.2.2.1
  · rw [jacobiA_swap, show -A' k - -jacobiA α β k = -(A' k - jacobiA α β k) by ring,
      abs_neg, abs_neg]
    exact (h.2.2.2 k).1
  · rw [jacobiB_swap]; exact (h.2.2.2 k).2.1
  · rw [jacobiC_swap]; exact (h.2.2.2 k).2.2

/-! Section 8: Weighted L2 integrability and integration -/

lemma intervalIntegrable_jacobiWeight_right {α β : ℝ} (hα : -1 < α)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x => f x * jacobiWeight α β x) MeasureTheory.volume 0 1 := by
  have hrpow : IntervalIntegrable (fun x : ℝ => (1 - x) ^ α) MeasureTheory.volume 0 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hα).comp_sub_left 1
    rw [sub_zero, sub_self] at h
    exact h.symm
  have hcont : ContinuousOn (fun x : ℝ => f x * (1 + x) ^ β) (Set.uIcc 0 1) := by
    apply hf.continuousOn.mul
    apply ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    left; show (1 : ℝ) + x ≠ 0; linarith [hx.1]
  have hmul : IntervalIntegrable (fun x => (1 - x) ^ α * (f x * (1 + x) ^ β)) MeasureTheory.volume 0 1 :=
    hrpow.mul_continuousOn hcont
  have heq : (fun x => (1 - x) ^ α * (f x * (1 + x) ^ β)) = (fun x => f x * jacobiWeight α β x) :=
    funext (fun x => by unfold jacobiWeight; ring)
  rwa [← heq]

lemma intervalIntegrable_jacobiWeight_left {α β : ℝ} (hβ : -1 < β)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x => f x * jacobiWeight α β x) MeasureTheory.volume (-1) 0 := by
  have hr := intervalIntegrable_jacobiWeight_right (α := β) (β := α) hβ (hf.comp continuous_neg)
  have hneg : IntervalIntegrable (fun x => (fun t => f (-t) * jacobiWeight β α t) (0 - x))
      MeasureTheory.volume (-1) 0 := by
    have h := hr.comp_sub_left 0
    rw [sub_zero, zero_sub] at h
    exact h.symm
  have heq : (fun x => (fun t => f (-t) * jacobiWeight β α t) (0 - x)) =
      (fun x => f x * jacobiWeight α β x) := by
    ext x
    dsimp only
    unfold jacobiWeight
    have h1 : 1 - (0 - x) = 1 + x := by ring
    have h2 : 1 + (0 - x) = 1 - x := by ring
    have h3 : -(0 - x) = x := by ring
    rw [h1, h2, h3]
    ring
  rwa [← heq]

lemma intervalIntegrable_jacobiWeight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x => f x * jacobiWeight α β x) MeasureTheory.volume (-1) 1 :=
  (intervalIntegrable_jacobiWeight_left hβ hf).trans (intervalIntegrable_jacobiWeight_right hα hf)

lemma weighted_integral_right_half {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (C ε : ℝ) (hC : 0 < C) (hε : 0 ≤ ε) (n : ℕ) (f : ℝ → ℝ) (hf : Continuous f)
    (hunif : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ C * ε * ((n : ℝ) + 1) ^ (expPlus α + 3 / 2))
    (hint : ∀ x ∈ Set.Ico (0 : ℝ) (1 - 1 / ((n : ℝ) + 1) ^ 2),
      |f x| ≤ C * ε * Real.sqrt ((n : ℝ) + 1) * (1 - x) ^ (-(expPlus α + 1) / 2)) :
    let W₀ : ℝ := max 1 ((2 : ℝ) ^ β)
    let r : ℝ := expPlus α
    (∫ x in (0 : ℝ)..1, (f x) ^ 2 * jacobiWeight α β x) ≤
      W₀ * C ^ 2 * (1 / (α + 1) + 1 / (r - α)) * ε ^ 2 * ((n : ℝ) + 1) ^ (2 * r + 1 - 2 * α) := by
  intro W₀ r
  have hW0_pos : 0 < W₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hra : 0 < r - α := sub_pos.mpr (expPlus_gt_self α)
  let x₀ : ℝ := 1 - 1 / ((n : ℝ) + 1) ^ 2
  have hx0_ge : 0 ≤ x₀ := by
    dsimp only [x₀]
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  have hx0_lt : x₀ < 1 := by
    dsimp only [x₀]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
    linarith
  have hIntAll := intervalIntegrable_jacobiWeight_right (β := β) hα (hf.pow 2)
  have hInt1 : IntervalIntegrable (fun x => (f x) ^ 2 * jacobiWeight α β x) MeasureTheory.volume 0 x₀ :=
    hIntAll.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
      (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact ⟨hx0_ge, hx0_lt.le⟩))
  have hInt2 : IntervalIntegrable (fun x => (f x) ^ 2 * jacobiWeight α β x) MeasureTheory.volume x₀ 1 :=
    hIntAll.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact ⟨hx0_ge, hx0_lt.le⟩)
      Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
  have h1pb_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, (1 + x) ^ β ≤ W₀ := by
    intro x hx
    by_cases hβ0 : 0 ≤ β
    · exact (Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) hβ0).trans (le_max_right _ _)
    · push_neg at hβ0
      calc (1 + x) ^ β ≤ (1 : ℝ) ^ β := Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hx.1]) hβ0.le
        _ = 1 := Real.one_rpow β
        _ ≤ W₀ := le_max_left _ _
  -- Part 2: `[x₀, 1]`
  have hpart2 : (∫ x in x₀..1, (f x) ^ 2 * jacobiWeight α β x) ≤
      W₀ * C ^ 2 * (1 / (α + 1)) * ε ^ 2 * ((n : ℝ) + 1) ^ (2 * r + 1 - 2 * α) := by
    let E : ℝ := C * ε * ((n : ℝ) + 1) ^ (r + 3 / 2)
    have hE_nn : 0 ≤ E := by positivity
    have hIntR : IntervalIntegrable (fun x : ℝ => W₀ * E ^ 2 * (1 - x) ^ α) MeasureTheory.volume x₀ 1 := by
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - x₀) hα).comp_sub_left 1
      rw [sub_zero, sub_sub_cancel] at h
      exact h.symm.const_mul (W₀ * E ^ 2)
    calc ∫ x in x₀..1, (f x) ^ 2 * jacobiWeight α β x
        ≤ ∫ x in x₀..1, W₀ * E ^ 2 * (1 - x) ^ α := by
          apply intervalIntegral.integral_mono_on hx0_lt.le hInt2 hIntR
          intro x hx
          have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0_ge.trans hx.1, hx.2⟩
          have hf2 : (f x) ^ 2 ≤ E ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hunif x hx01) 2
          have h1x_nn : 0 ≤ (1 - x) ^ α := Real.rpow_nonneg (by linarith [hx.2]) α
          have h1pb_nn : 0 ≤ (1 + x) ^ β := Real.rpow_nonneg (by linarith [hx01.1]) β
          unfold jacobiWeight
          calc (f x) ^ 2 * ((1 - x) ^ α * (1 + x) ^ β)
              = (1 + x) ^ β * (f x) ^ 2 * (1 - x) ^ α := by ring
            _ ≤ W₀ * E ^ 2 * (1 - x) ^ α := by
                apply mul_le_mul_of_nonneg_right _ h1x_nn
                exact mul_le_mul (h1pb_le x hx01) hf2 (sq_nonneg _) hW0_pos.le
      _ = W₀ * E ^ 2 * ∫ x in x₀..1, (1 - x) ^ α := intervalIntegral.integral_const_mul _ _
      _ = W₀ * E ^ 2 * ∫ u in (0 : ℝ)..(1 / ((n : ℝ) + 1) ^ 2), u ^ α := by
          congr 1
          have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ α) (1 : ℝ) (a := x₀) (b := 1)
          rw [show (1 : ℝ) - 1 = 0 by ring, show (1 : ℝ) - x₀ = 1 / ((n : ℝ) + 1) ^ 2 by dsimp only [x₀]; ring] at hsub
          exact hsub
      _ = W₀ * E ^ 2 * ((1 / ((n : ℝ) + 1) ^ 2) ^ (α + 1) / (α + 1)) := by
          rw [integral_rpow (Or.inl hα), Real.zero_rpow (by linarith : α + 1 ≠ 0), sub_zero]
      _ = W₀ * C ^ 2 * (1 / (α + 1)) * ε ^ 2 * ((n : ℝ) + 1) ^ (2 * r + 1 - 2 * α) := by
          dsimp only [E]
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hp1 : (((n : ℝ) + 1) ^ (r + 3 / 2)) ^ (2 : ℕ) = ((n : ℝ) + 1) ^ (2 * r + 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn1.le]; congr 1; ring
          have hp2 : (1 / ((n : ℝ) + 1) ^ 2) ^ (α + 1) = ((n : ℝ) + 1) ^ (-2 * α - 2) := by
            rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
              ← Real.rpow_natCast, ← Real.rpow_mul hn1.le]
            congr 1; ring
          rw [mul_pow, mul_pow, hp1, hp2]
          have hp3 : ((n : ℝ) + 1) ^ (2 * r + 3) * ((n : ℝ) + 1) ^ (-2 * α - 2) =
              ((n : ℝ) + 1) ^ (2 * r + 1 - 2 * α) := by
            rw [← Real.rpow_add hn1]; congr 1; ring
          calc W₀ * (C ^ 2 * ε ^ 2 * ((n : ℝ) + 1) ^ (2 * r + 3)) *
                (((n : ℝ) + 1) ^ (-2 * α - 2) / (α + 1))
              = W₀ * C ^ 2 * (1 / (α + 1)) * ε ^ 2 *
                  (((n : ℝ) + 1) ^ (2 * r + 3) * ((n : ℝ) + 1) ^ (-2 * α - 2)) := by ring
            _ = W₀ * C ^ 2 * (1 / (α + 1)) * ε ^ 2 * ((n : ℝ) + 1) ^ (2 * r + 1 - 2 * α) := by
                rw [hp3]
  -- Part 1: `[0, x₀]`
  have hpart1 : (∫ x in (0 : ℝ)..x₀, (f x) ^ 2 * jacobiWeight α β x) ≤
      W₀ * C ^ 2 * (1 / (r - α)) * ε ^ 2 * ((n : ℝ) + 1) ^ (2 * r + 1 - 2 * α) := by
    by_cases hx0_eq : x₀ = 0
    · rw [hx0_eq, intervalIntegral.integral_same]
      positivity
    · have hx0_pos : 0 < x₀ := lt_of_le_of_ne hx0_ge (Ne.symm hx0_eq)
      let p : ℝ := α - r - 1
      have hp_ne : p ≠ -1 := by dsimp only [p]; linarith
      have hIntR : IntervalIntegrable
          (fun x : ℝ => W₀ * C ^ 2 * ε ^ 2 * ((n : ℝ) + 1) * (1 - x) ^ p) MeasureTheory.volume 0 x₀ := by
        have hcont : ContinuousOn (fun x : ℝ => W₀ * C ^ 2 * ε ^ 2 * ((n : ℝ) + 1) * (1 - x) ^ p)
            (Set.uIcc 0 x₀) := by
          apply continuousOn_const.mul
          apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          intro x hx
          rw [Set.uIcc_of_le hx0_ge] at hx
          left; show (1 : ℝ) - x ≠ 0; linarith [hx.2]
        exact hcont.intervalIntegrable
      have hmono' : (∫ x in (0 : ℝ)..x₀, (f x) ^ 2 * jacobiWeight α β x) ≤
          ∫ x in (0 : ℝ)..x₀, W₀ * C ^ 2 * ε ^ 2 * ((n : ℝ) + 1) * (1 - x) ^ p := by
        refine intervalIntegral.integral_mono_ae_restrict hx0_ge hInt1 hIntR ?_
        change ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc 0 x₀)), _
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        have hne : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ x₀ := by
          rw [MeasureTheory.ae_iff]; simp
        filter_upwards [hne] with x hne_x hx_icc
        have hx : x ∈ Set.Ico (0 : ℝ) x₀ := ⟨hx_icc.1, lt_of_le_of_ne hx_icc.2 hne_x⟩
        have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le.trans hx0_lt.le⟩
        have h1x_pos : 0 < 1 - x := by linarith [hx01.2, hx.2]
        have hf_bd := hint x hx
        have hf2 : (f x) ^ 2 ≤ C ^ 2 * ε ^ 2 * ((n : ℝ) + 1) * (1 - x) ^ (-(r + 1)) := by
          rw [← sq_abs]
          calc |f x| ^ 2 ≤ (C * ε * Real.sqrt ((n : ℝ) + 1) * (1 - x) ^ (-(r + 1) / 2)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hf_bd 2
            _ = C ^ 2 * ε ^ 2 * (Real.sqrt ((n : ℝ) + 1)) ^ 2 * ((1 - x) ^ (-(r + 1) / 2)) ^ 2 := by ring
            _ = C ^ 2 * ε ^ 2 * ((n : ℝ) + 1) * (1 - x) ^ (-(r + 1)) := by
                rw [Real.sq_sqrt (by positivity),
                  ← Real.rpow_natCast ((1 - x) ^ (-(r + 1) / 2)) 2,
                  ← Real.rpow_mul h1x_pos.le]
                congr 2; ring
        have h1x_nn : 0 ≤ (1 - x) ^ α := Real.rpow_nonneg h1x_pos.le α
        unfold jacobiWeight
        calc (f x) ^ 2 * ((1 - x) ^ α * (1 + x) ^ β)
            = (1 + x) ^ β * (f x) ^ 2 * (1 - x) ^ α := by ring
          _ ≤ W₀ * (C ^ 2 * ε ^ 2 * ((n : ℝ) + 1) * (1 - x) ^ (-(r + 1))) * (1 - x) ^ α := by
              apply mul_le_mul_of_nonneg_right _ h1x_nn
              exact mul_le_mul (h1pb_le x hx01) hf2 (sq_nonneg _) hW0_pos.le
          _ = W₀ * C ^ 2 * ε ^ 2 * ((n : ℝ) + 1) * ((1 - x) ^ (-(r + 1)) * (1 - x) ^ α) := by ring
          _ = W₀ * C ^ 2 * ε ^ 2 * ((n : ℝ) + 1) * (1 - x) ^ p := by
              rw [← Real.rpow_add h1x_pos]; dsimp only [p]; congr 2; ring
      have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ p) (1 : ℝ) (a := 0) (b := x₀)
      rw [show (1 : ℝ) - x₀ = 1 / ((n : ℝ) + 1) ^ 2 by dsimp only [x₀]; ring,
        show (1 : ℝ) - 0 = 1 by ring] at hsub
      have h0not : (0 : ℝ) ∉ Set.uIcc (1 / ((n : ℝ) + 1) ^ 2) 1 := by
        rw [Set.uIcc_of_le (by
          have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          exact div_le_one_of_le₀ h1 (by positivity))]
        intro hmem
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
        linarith [hmem.1]
      have hint_u : ∫ u in (1 / ((n : ℝ) + 1) ^ 2)..(1 : ℝ), u ^ p =
          (1 - (1 / ((n : ℝ) + 1) ^ 2) ^ (p + 1)) / (p + 1) := by
        rw [integral_rpow (Or.inr ⟨hp_ne, h0not⟩), Real.one_rpow]
      have hval_le : (1 - (1 / ((n : ℝ) + 1) ^ 2) ^ (p + 1)) / (p + 1) ≤
          ((n : ℝ) + 1) ^ (2 * (r - α)) / (r - α) := by
        have hp1 : p + 1 = -(r - α) := by dsimp only [p]; ring
        rw [hp1]
        have hrew : (1 - (1 / ((n : ℝ) + 1) ^ 2) ^ (-(r - α))) / -(r - α) =
            ((1 / ((n : ℝ) + 1) ^ 2) ^ (-(r - α)) - 1) / (r - α) := by
          have : r - α ≠ 0 := hra.ne'
          field_simp; ring
        rw [hrew]
        have hpow : (1 / ((n : ℝ) + 1) ^ 2) ^ (-(r - α)) = ((n : ℝ) + 1) ^ (2 * (r - α)) := by
          rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
            ← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [hpow]
        apply div_le_div_of_nonneg_right (by linarith) hra.le
      calc ∫ x in (0 : ℝ)..x₀, (f x) ^ 2 * jacobiWeight α β x
          ≤ ∫ x in (0 : ℝ)..x₀, W₀ * C ^ 2 * ε ^ 2 * ((n : ℝ) + 1) * (1 - x) ^ p := hmono'
        _ = W₀ * C ^ 2 * ε ^ 2 * ((n : ℝ) + 1) * ∫ x in (0 : ℝ)..x₀, (1 - x) ^ p :=
            intervalIntegral.integral_const_mul _ _
        _ = W₀ * C ^ 2 * ε ^ 2 * ((n : ℝ) + 1) * ((1 - (1 / ((n : ℝ) + 1) ^ 2) ^ (p + 1)) / (p + 1)) := by
            rw [hsub, hint_u]
        _ ≤ W₀ * C ^ 2 * ε ^ 2 * ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ (2 * (r - α)) / (r - α)) :=
            mul_le_mul_of_nonneg_left hval_le (by positivity)
        _ = W₀ * C ^ 2 * (1 / (r - α)) * ε ^ 2 * (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (2 * (r - α))) := by ring
        _ = W₀ * C ^ 2 * (1 / (r - α)) * ε ^ 2 * ((n : ℝ) + 1) ^ (2 * r + 1 - 2 * α) := by
            have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have hmul : ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (2 * (r - α)) =
                ((n : ℝ) + 1) ^ (2 * r + 1 - 2 * α) := by
              calc ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (2 * (r - α))
                  = ((n : ℝ) + 1) ^ (1 : ℝ) * ((n : ℝ) + 1) ^ (2 * (r - α)) := by rw [Real.rpow_one]
                _ = ((n : ℝ) + 1) ^ (1 + 2 * (r - α)) := (Real.rpow_add hn1 _ _).symm
                _ = ((n : ℝ) + 1) ^ (2 * r + 1 - 2 * α) := by congr 1; ring
            rw [hmul]
  calc (∫ x in (0 : ℝ)..x₀, (f x) ^ 2 * jacobiWeight α β x) +
        (∫ x in x₀..1, (f x) ^ 2 * jacobiWeight α β x)
      ≤ W₀ * C ^ 2 * (1 / (r - α)) * ε ^ 2 * ((n : ℝ) + 1) ^ (2 * r + 1 - 2 * α) +
        W₀ * C ^ 2 * (1 / (α + 1)) * ε ^ 2 * ((n : ℝ) + 1) ^ (2 * r + 1 - 2 * α) := add_le_add hpart1 hpart2
    _ = W₀ * C ^ 2 * (1 / (α + 1) + 1 / (r - α)) * ε ^ 2 * ((n : ℝ) + 1) ^ (2 * r + 1 - 2 * α) := by ring

/-! Section 9: Interior bound on `[-1 + δ, 1 - δ]` -/

lemma jacobi_interior_bound {α β δ : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (ε : ℝ) (A' B' C' : ℕ → ℝ) (g₀ g₁ a₁ : ℝ) (n : ℕ),
        0 ≤ ε → jacobiRel α β ε A' B' C' g₀ g₁ a₁ →
        ε * ((n : ℝ) + 1) ≤ c →
        let err := fun x => recSeq A' B' C' g₀ g₁ a₁ x n - jacobiP α β x n
        (∀ x ∈ Set.Icc (-1 + δ) (1 - δ), |err x| ≤ C * ε * Real.sqrt ((n : ℝ) + 1)) ∧
        (∫ x in (-1 + δ)..(1 - δ), (err x) ^ 2) ≤ 2 * C ^ 2 * ε ^ 2 * ((n : ℝ) + 1) := by
  obtain ⟨L₁, L₂, M_coeff, hL1, hL2, hMc, hcoeff, hBm2, hCp1, hplus, _⟩ := ortho_asymp hα hβ
  obtain ⟨C_c, hCc, hcScale⟩ := cScale_le_inv_sqrt hα hβ
  let M_all : ℝ := |α ^ 2 - 1 / 4| + 2 * L₁ + 2 * L₂
  have hMall : 0 ≤ M_all := by dsimp only [M_all]; linarith [abs_nonneg (α ^ 2 - 1 / 4)]
  -- For any `x ∈ [-1, 1]` and `k : ℕ`, `|(orthoB k - 2) * x + orthoA k| + |orthoC k + 1| ≤ M_all / (k + 2)^2`
  have hdev_all : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ k : ℕ,
      |(orthoB α β k - 2) * x + orthoA α β k| + |orthoC α β k + 1| ≤
        M_all / ((k : ℝ) + 2) ^ 2 := by
    intro x hx k
    have hsplit : (orthoB α β k - 2) * x + orthoA α β k =
        (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2 +
        (orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2) -
        (1 - x) * (orthoB α β k - 2) := by ring
    rw [hsplit]
    have ht1 := abs_sub
      ((α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2 +
        (orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2))
      ((1 - x) * (orthoB α β k - 2))
    have ht2 := abs_add_le
      ((α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2)
      (orthoB α β k - 2 + orthoA α β k - (α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2)
    have h1 : |(α ^ 2 - 1 / 4) / ((k : ℝ) + 2) ^ 2| = |α ^ 2 - 1 / 4| / ((k : ℝ) + 2) ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 2) ^ 2)]
    have h2 : |(1 - x) * (orthoB α β k - 2)| ≤ 2 * L₁ / ((k : ℝ) + 2) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith [hx.2])]
      calc (1 - x) * |orthoB α β k - 2|
          ≤ 2 * (L₁ / ((k : ℝ) + 2) ^ 2) :=
            mul_le_mul (by linarith [hx.1]) (hBm2 k) (abs_nonneg _) (by norm_num)
        _ = 2 * L₁ / ((k : ℝ) + 2) ^ 2 := by ring
    have h3 : L₂ / ((k : ℝ) + 2) ^ 3 ≤ L₂ / ((k : ℝ) + 2) ^ 2 := by
      apply div_le_div_of_nonneg_left hL2 (by positivity)
      have : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [sq_nonneg ((k : ℝ) + 2)]
    have h4 := hplus k
    have h5 := hCp1 k
    dsimp only [M_all]
    rw [add_div, add_div]
    have h6 : 2 * L₂ / ((k : ℝ) + 2) ^ 2 = L₂ / ((k : ℝ) + 2) ^ 2 + L₂ / ((k : ℝ) + 2) ^ 2 := by ring
    linarith only [ht1, ht2, h1, h2, h3, h4, h5, h6]
  let og₁ : ℝ := ((α + β + 2) / 2) / cScale α β 1
  let oa₁ : ℝ := ((α - β) / 2) / cScale α β 1
  let C_init : ℝ := 1 + |og₁| + |oa₁|
  have hCinit : 1 ≤ C_init := by dsimp only [C_init]; linarith [abs_nonneg og₁, abs_nonneg oa₁]
  let s₀ : ℝ := Real.sqrt δ
  have hs0 : 0 < s₀ := Real.sqrt_pos.mpr hδ0
  let C_p : ℝ := C_init * Real.exp (M_all / s₀) / s₀
  have hCp_pos : 0 < C_p := by positivity
  let C_0 : ℝ := M_coeff + 1
  have hC0_pos : 0 < C_0 := by dsimp only [C_0]; linarith
  let c : ℝ := s₀ / C_0
  have hc_pos : 0 < c := div_pos hs0 hC0_pos
  let C_d : ℝ := (C_init + M_coeff * C_p) * Real.exp (M_all / s₀ + 1) / s₀
  have hCd_pos : 0 < C_d := by positivity
  let C : ℝ := C_c * C_d
  have hC_pos : 0 < C := mul_pos hCc hCd_pos
  refine ⟨C, c, hC_pos, hc_pos, ?_⟩
  intro ε A' B' C' g₀ g₁ a₁ n hε hrel hsmall
  dsimp only
  let err : ℝ → ℝ := fun x => recSeq A' B' C' g₀ g₁ a₁ x n - jacobiP α β x n
  have hpt : ∀ x ∈ Set.Icc (-1 + δ) (1 - δ), |err x| ≤ C * ε * Real.sqrt ((n : ℝ) + 1) := by
    intro x hx
    have habsx : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hs_ge : s₀ ≤ Real.sqrt (1 - x ^ 2) := by
      apply Real.sqrt_le_sqrt
      have h1 : δ ≤ 1 - x := by linarith [hx.2]
      have h2 : δ ≤ 1 + x := by linarith [hx.1]
      have h3 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
      rw [h3]
      nlinarith only [h1, h2, hδ0, hδ1]
    have hs_pos : 0 < Real.sqrt (1 - x ^ 2) := lt_of_lt_of_le hs0 hs_ge
    -- First bound unperturbed `orthoP α β x k` for all `k`
    have horthoP_bd : ∀ k : ℕ, |orthoP α β x k| ≤ C_p := by
      intro k
      let η : ℕ → ℝ := fun j =>
        ((orthoB α β j - 2) * x + orthoA α β j) * orthoP α β x (j + 1) +
          (orthoC α β j + 1) * orthoP α β x j
      have he0 : energy x (orthoP α β x 1) (orthoP α β x 0) ≤ C_init ^ 2 := by
        have h0 : |orthoP α β x 0| = 1 := by simp [orthoP, recSeq]
        have h1 : |orthoP α β x 1| ≤ |og₁| + |oa₁| := by
          change |og₁ * x + oa₁| ≤ |og₁| + |oa₁|
          calc |og₁ * x + oa₁| ≤ |og₁| * |x| + |oa₁| := by rw [← abs_mul]; exact abs_add_le _ _
            _ ≤ |og₁| * 1 + |oa₁| := by linarith only [mul_le_mul_of_nonneg_left habsx.le (abs_nonneg og₁)]
            _ = |og₁| + |oa₁| := by ring
        calc energy x (orthoP α β x 1) (orthoP α β x 0)
            ≤ (|orthoP α β x 1| + |orthoP α β x 0|) ^ 2 := energy_le_add_sq _ _ _ habsx.le
          _ ≤ C_init ^ 2 := pow_le_pow_left₀ (by positivity) (by dsimp only [C_init]; linarith) 2
      have hrec : ∀ j, 0 ≤ j → j < k →
          orthoP α β x (j + 2) = 2 * x * orthoP α β x (j + 1) - orthoP α β x j + η j := by
        intro j _ _; dsimp only [orthoP, recSeq, η]; ring
      have hη : ∀ j, 0 ≤ j → j < k →
          |η j| ≤ (M_all / ((j : ℝ) + 2) ^ 2) * max |orthoP α β x (j + 1)| |orthoP α β x j| := by
        intro j _ _
        have hd := hdev_all x hx_icc j
        dsimp only [η]
        calc |((orthoB α β j - 2) * x + orthoA α β j) * orthoP α β x (j + 1) +
                (orthoC α β j + 1) * orthoP α β x j|
            ≤ |(orthoB α β j - 2) * x + orthoA α β j| * |orthoP α β x (j + 1)| +
              |orthoC α β j + 1| * |orthoP α β x j| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (|(orthoB α β j - 2) * x + orthoA α β j| + |orthoC α β j + 1|) *
                max |orthoP α β x (j + 1)| |orthoP α β x j| := by
              have h1 := le_max_left |orthoP α β x (j + 1)| |orthoP α β x j|
              have h2 := le_max_right |orthoP α β x (j + 1)| |orthoP α β x j|
              nlinarith only [h1, h2, abs_nonneg ((orthoB α β j - 2) * x + orthoA α β j),
                abs_nonneg (orthoC α β j + 1)]
          _ ≤ (M_all / ((j : ℝ) + 2) ^ 2) * max |orthoP α β x (j + 1)| |orthoP α β x j| :=
              mul_le_mul_of_nonneg_right hd (le_trans (abs_nonneg _) (le_max_left _ _))
      have hek := interior_energy_hom habsx hMall (orthoP α β x) η 0 k C_init (by linarith) he0 hrec hη k (Nat.zero_le k) le_rfl
      have hprod : ∏ j ∈ Finset.Ico 0 k, (1 + M_all / (Real.sqrt (1 - x ^ 2) * ((j : ℝ) + 2) ^ 2)) ≤
          Real.exp (M_all / s₀) := by
        calc ∏ j ∈ Finset.Ico 0 k, (1 + M_all / (Real.sqrt (1 - x ^ 2) * ((j : ℝ) + 2) ^ 2))
            ≤ Real.exp (∑ j ∈ Finset.Ico 0 k, M_all / (Real.sqrt (1 - x ^ 2) * ((j : ℝ) + 2) ^ 2)) :=
              prod_one_add_le_exp _ _ (fun j _ => by positivity)
          _ ≤ Real.exp (M_all / s₀) := by
              apply Real.exp_le_exp.mpr
              have hsum : ∑ j ∈ Finset.Ico 0 k, M_all / (Real.sqrt (1 - x ^ 2) * ((j : ℝ) + 2) ^ 2) =
                  (M_all / Real.sqrt (1 - x ^ 2)) * ∑ j ∈ Finset.Ico 0 k, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [div_mul_div_comm, mul_one]
              rw [hsum]
              have h1 := sum_inv_sq_from_le 0 k
              simp only [Nat.cast_zero, zero_add, div_one] at h1
              calc (M_all / Real.sqrt (1 - x ^ 2)) * ∑ j ∈ Finset.Ico 0 k, (1 : ℝ) / ((j : ℝ) + 2) ^ 2
                  ≤ (M_all / s₀) * 1 :=
                    mul_le_mul (div_le_div_of_nonneg_left hMall hs0 hs_ge) h1
                      (Finset.sum_nonneg (fun j _ => by positivity)) (by positivity)
                _ = M_all / s₀ := mul_one _
      have hint := (energy_interior x (orthoP α β x (k + 1)) (orthoP α β x k)
        (C_init * Real.exp (M_all / s₀)) habsx (by positivity)
        (hek.trans (pow_le_pow_left₀ (mul_nonneg (by linarith) (Finset.prod_nonneg (fun j _ => by positivity)))
          (mul_le_mul_of_nonneg_left hprod (by linarith)) 2))).2
      exact hint.trans (div_le_div_of_nonneg_left (by positivity) hs0 hs_ge)
    -- Now bound perturbed error `d k = ptilde x k - orthoP α β x k`
    let pA' : ℕ → ℝ := fun k => A' k * (cScale α β (k + 1) / cScale α β (k + 2))
    let pB' : ℕ → ℝ := fun k => B' k * (cScale α β (k + 1) / cScale α β (k + 2))
    let pC' : ℕ → ℝ := fun k => C' k * (cScale α β k / cScale α β (k + 2))
    let pg₁ : ℝ := g₁ / cScale α β 1
    let pa₁ : ℝ := a₁ / cScale α β 1
    let ptilde : ℕ → ℝ := recSeq pA' pB' pC' g₀ pg₁ pa₁ x
    let d : ℕ → ℝ := fun k => ptilde k - orthoP α β x k
    have hrel_p : |g₀ - 1| ≤ ε ∧ |pg₁ - og₁| ≤ ε * |og₁| ∧ |pa₁ - oa₁| ≤ ε * |oa₁| ∧
        ∀ k, |pA' k - orthoA α β k| ≤ ε * |orthoA α β k| ∧
             |pB' k - orthoB α β k| ≤ ε * |orthoB α β k| ∧
             |pC' k - orthoC α β k| ≤ ε * |orthoC α β k| := by
      have hc1 : 0 < cScale α β 1 := cScale_pos hα hβ 1
      refine ⟨hrel.1, ?_, ?_, fun k => ?_⟩
      · dsimp only [pg₁, og₁]
        rw [← sub_div, abs_div, abs_div, abs_of_pos hc1, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hrel.2.1 hc1.le
      · dsimp only [pa₁, oa₁]
        rw [← sub_div, abs_div, abs_div, abs_of_pos hc1, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hrel.2.2.1 hc1.le
      · have hr1 : 0 < cScale α β (k + 1) / cScale α β (k + 2) :=
          div_pos (cScale_pos hα hβ (k + 1)) (cScale_pos hα hβ (k + 2))
        have hr2 : 0 < cScale α β k / cScale α β (k + 2) :=
          div_pos (cScale_pos hα hβ k) (cScale_pos hα hβ (k + 2))
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [pA', orthoA]
          rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hr1, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hrel.2.2.2 k).1 hr1.le
        · dsimp only [pB', orthoB]
          rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hr1, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hrel.2.2.2 k).2.1 hr1.le
        · dsimp only [pC', orthoC]
          rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hr2, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hrel.2.2.2 k).2.2 hr2.le
    have he0 : energy x (d 1) (d 0) ≤ (C_init * ε) ^ 2 := by
      have hd0 : |d 0| ≤ ε := by simpa [d, ptilde, orthoP, recSeq] using hrel_p.1
      have hd1 : |d 1| ≤ ε * (|og₁| + |oa₁|) := by
        have heq : d 1 = (pg₁ - og₁) * x + (pa₁ - oa₁) := by dsimp only [d, ptilde, orthoP, recSeq]; ring
        rw [heq]
        calc |(pg₁ - og₁) * x + (pa₁ - oa₁)|
            ≤ |pg₁ - og₁| * |x| + |pa₁ - oa₁| := by rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ (ε * |og₁|) * 1 + ε * |oa₁| :=
              add_le_add (mul_le_mul hrel_p.2.1 habsx.le (abs_nonneg _) (by positivity)) hrel_p.2.2.1
          _ = ε * (|og₁| + |oa₁|) := by ring
      calc energy x (d 1) (d 0) ≤ (|d 1| + |d 0|) ^ 2 := energy_le_add_sq _ _ _ habsx.le
        _ ≤ (C_init * ε) ^ 2 := pow_le_pow_left₀ (by positivity) (by dsimp only [C_init]; linarith) 2
    let η : ℕ → ℝ := fun j =>
      ((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) + (orthoC α β j + 1) * d j +
      ((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde (j + 1) +
      (pC' j - orthoC α β j) * ptilde j
    let F : ℝ := M_coeff * C_p * ε
    have hrec : ∀ j, 0 ≤ j → j < n → d (j + 2) = 2 * x * d (j + 1) - d j + η j := by
      intro j _ _; dsimp only [d, η, ptilde, orthoP, recSeq]; ring
    have hη : ∀ j, 0 ≤ j → j < n →
        |η j| ≤ (M_all / ((j : ℝ) + 2) ^ 2 + C_0 * ε) * max |d (j + 1)| |d j| + F := by
      intro j _ _
      have hd_dev := hdev_all x hx_icc j
      have hpt_max : max |ptilde (j + 1)| |ptilde j| ≤ C_p + max |d (j + 1)| |d j| := by
        have hpt1 : |ptilde (j + 1)| ≤ |orthoP α β x (j + 1)| + |d (j + 1)| := by
          rw [show ptilde (j + 1) = orthoP α β x (j + 1) + d (j + 1) by dsimp only [d]; ring]
          exact abs_add_le _ _
        have hpt0 : |ptilde j| ≤ |orthoP α β x j| + |d j| := by
          rw [show ptilde j = orthoP α β x j + d j by dsimp only [d]; ring]
          exact abs_add_le _ _
        apply max_le
        · linarith [horthoP_bd (j + 1), le_max_left |d (j + 1)| |d j|]
        · linarith [horthoP_bd j, le_max_right |d (j + 1)| |d j|]
      have hpart1 : |((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) + (orthoC α β j + 1) * d j| ≤
          (M_all / ((j : ℝ) + 2) ^ 2) * max |d (j + 1)| |d j| := by
        calc |((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) + (orthoC α β j + 1) * d j|
            ≤ |(orthoB α β j - 2) * x + orthoA α β j| * |d (j + 1)| + |orthoC α β j + 1| * |d j| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (|(orthoB α β j - 2) * x + orthoA α β j| + |orthoC α β j + 1|) * max |d (j + 1)| |d j| := by
              have h1 := le_max_left |d (j + 1)| |d j|
              have h2 := le_max_right |d (j + 1)| |d j|
              nlinarith only [h1, h2, abs_nonneg ((orthoB α β j - 2) * x + orthoA α β j),
                abs_nonneg (orthoC α β j + 1)]
          _ ≤ (M_all / ((j : ℝ) + 2) ^ 2) * max |d (j + 1)| |d j| :=
              mul_le_mul_of_nonneg_right hd_dev (le_trans (abs_nonneg _) (le_max_left _ _))
      have hpart2 : |((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde (j + 1) +
          (pC' j - orthoC α β j) * ptilde j| ≤ M_coeff * ε * (C_p + max |d (j + 1)| |d j|) := by
        have hab : |(pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x| ≤
            ε * (|orthoA α β j| + |orthoB α β j|) := by
          calc |(pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x|
              ≤ |pA' j - orthoA α β j| + |pB' j - orthoB α β j| * |x| := by
                rw [← abs_mul]; exact abs_add_le _ _
            _ ≤ ε * |orthoA α β j| + (ε * |orthoB α β j|) * 1 :=
                add_le_add (hrel_p.2.2.2 j).1
                  (mul_le_mul (hrel_p.2.2.2 j).2.1 habsx.le (abs_nonneg _) (by positivity))
            _ = ε * (|orthoA α β j| + |orthoB α β j|) := by ring
        have hc' : |pC' j - orthoC α β j| ≤ ε * |orthoC α β j| := (hrel_p.2.2.2 j).2.2
        calc |((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde (j + 1) +
              (pC' j - orthoC α β j) * ptilde j|
            ≤ |(pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x| * |ptilde (j + 1)| +
              |pC' j - orthoC α β j| * |ptilde j| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (ε * (|orthoA α β j| + |orthoB α β j|) + ε * |orthoC α β j|) *
                max |ptilde (j + 1)| |ptilde j| := by
              have h1 := le_max_left |ptilde (j + 1)| |ptilde j|
              have h2 := le_max_right |ptilde (j + 1)| |ptilde j|
              have h3 : |(pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x| * |ptilde (j + 1)| ≤
                  ε * (|orthoA α β j| + |orthoB α β j|) * max |ptilde (j + 1)| |ptilde j| :=
                mul_le_mul hab h1 (abs_nonneg _) (by positivity)
              have h4 : |pC' j - orthoC α β j| * |ptilde j| ≤
                  ε * |orthoC α β j| * max |ptilde (j + 1)| |ptilde j| :=
                mul_le_mul hc' h2 (abs_nonneg _) (by positivity)
              have h5 : ε * (|orthoA α β j| + |orthoB α β j|) * max |ptilde (j + 1)| |ptilde j| +
                  ε * |orthoC α β j| * max |ptilde (j + 1)| |ptilde j| =
                  (ε * (|orthoA α β j| + |orthoB α β j|) + ε * |orthoC α β j|) *
                    max |ptilde (j + 1)| |ptilde j| := by ring
              linarith only [h3, h4, h5]
          _ = (|orthoA α β j| + |orthoB α β j| + |orthoC α β j|) * ε * max |ptilde (j + 1)| |ptilde j| := by ring
          _ ≤ M_coeff * ε * (C_p + max |d (j + 1)| |d j|) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hcoeff j) hε) hpt_max
                (le_trans (abs_nonneg _) (le_max_left _ _)) (by positivity)
      have htri : |η j| ≤ |((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) + (orthoC α β j + 1) * d j| +
          |((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde (j + 1) +
          (pC' j - orthoC α β j) * ptilde j| := by
        dsimp only [η]
        rw [show ((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) + (orthoC α β j + 1) * d j +
            ((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde (j + 1) +
            (pC' j - orthoC α β j) * ptilde j =
            (((orthoB α β j - 2) * x + orthoA α β j) * d (j + 1) + (orthoC α β j + 1) * d j) +
            (((pA' j - orthoA α β j) + (pB' j - orthoB α β j) * x) * ptilde (j + 1) +
            (pC' j - orthoC α β j) * ptilde j) by ring]
        exact abs_add_le _ _
      have hM_le_C0 : M_coeff * ε * max |d (j + 1)| |d j| ≤ C_0 * ε * max |d (j + 1)| |d j| := by
        have hnn : 0 ≤ ε * max |d (j + 1)| |d j| := mul_nonneg hε (le_trans (abs_nonneg _) (le_max_left _ _))
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp only [C_0]; linarith) hnn
      have hF : M_coeff * ε * (C_p + max |d (j + 1)| |d j|) = M_coeff * ε * max |d (j + 1)| |d j| + F := by
        dsimp only [F]; ring
      have hadd : (M_all / ((j : ℝ) + 2) ^ 2) * max |d (j + 1)| |d j| + C_0 * ε * max |d (j + 1)| |d j| =
          (M_all / ((j : ℝ) + 2) ^ 2 + C_0 * ε) * max |d (j + 1)| |d j| := by ring
      linarith only [htri, hpart1, hpart2, hF, hM_le_C0, hadd]
    have hen := interior_energy_pert habsx hMall hC0_pos.le hε (by positivity) d η 0 n
      (C_init * ε) (by positivity) he0 hrec hη n (Nat.zero_le n) le_rfl
    have hprod_le : ∏ j ∈ Finset.Ico 0 n,
        (1 + M_all / (Real.sqrt (1 - x ^ 2) * ((j : ℝ) + 2) ^ 2) + C_0 * ε / Real.sqrt (1 - x ^ 2)) ≤
        Real.exp (M_all / s₀ + 1) := by
      have hrew : ∀ j ∈ Finset.Ico 0 n,
          1 + M_all / (Real.sqrt (1 - x ^ 2) * ((j : ℝ) + 2) ^ 2) + C_0 * ε / Real.sqrt (1 - x ^ 2) =
          1 + (M_all / (Real.sqrt (1 - x ^ 2) * ((j : ℝ) + 2) ^ 2) + C_0 * ε / Real.sqrt (1 - x ^ 2)) :=
        fun _ _ => by ring
      rw [Finset.prod_congr rfl hrew]
      calc ∏ j ∈ Finset.Ico 0 n,
            (1 + (M_all / (Real.sqrt (1 - x ^ 2) * ((j : ℝ) + 2) ^ 2) + C_0 * ε / Real.sqrt (1 - x ^ 2)))
          ≤ Real.exp (∑ j ∈ Finset.Ico 0 n,
              (M_all / (Real.sqrt (1 - x ^ 2) * ((j : ℝ) + 2) ^ 2) + C_0 * ε / Real.sqrt (1 - x ^ 2))) :=
            prod_one_add_le_exp _ _ (fun j _ => by positivity)
        _ ≤ Real.exp (M_all / s₀ + 1) := by
            apply Real.exp_le_exp.mpr
            rw [Finset.sum_add_distrib]
            have hs1 : ∑ j ∈ Finset.Ico 0 n, M_all / (Real.sqrt (1 - x ^ 2) * ((j : ℝ) + 2) ^ 2) ≤ M_all / s₀ := by
              have hsum : ∑ j ∈ Finset.Ico 0 n, M_all / (Real.sqrt (1 - x ^ 2) * ((j : ℝ) + 2) ^ 2) =
                  (M_all / Real.sqrt (1 - x ^ 2)) * ∑ j ∈ Finset.Ico 0 n, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [div_mul_div_comm, mul_one]
              rw [hsum]
              have h1 := sum_inv_sq_from_le 0 n
              simp only [Nat.cast_zero, zero_add, div_one] at h1
              calc (M_all / Real.sqrt (1 - x ^ 2)) * ∑ j ∈ Finset.Ico 0 n, (1 : ℝ) / ((j : ℝ) + 2) ^ 2
                  ≤ (M_all / s₀) * 1 :=
                    mul_le_mul (div_le_div_of_nonneg_left hMall hs0 hs_ge) h1
                      (Finset.sum_nonneg (fun j _ => by positivity)) (by positivity)
                _ = M_all / s₀ := mul_one _
            have hs2 : ∑ _j ∈ Finset.Ico 0 n, C_0 * ε / Real.sqrt (1 - x ^ 2) ≤ 1 := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : ((Finset.Ico 0 n).card : ℝ) ≤ (n : ℝ) + 1 := by
                have : (Finset.Ico 0 n).card ≤ n + 1 := by simpa using Nat.le_succ_of_le (Nat.sub_le n 0)
                exact_mod_cast this
              calc ((Finset.Ico 0 n).card : ℝ) * (C_0 * ε / Real.sqrt (1 - x ^ 2))
                  ≤ ((n : ℝ) + 1) * (C_0 * ε / s₀) :=
                    mul_le_mul hcard (div_le_div_of_nonneg_left (by positivity) hs0 hs_ge)
                      (by positivity) (by positivity)
                _ = (C_0 / s₀) * (ε * ((n : ℝ) + 1)) := by ring
                _ ≤ (C_0 / s₀) * c := mul_le_mul_of_nonneg_left hsmall (by positivity)
                _ = 1 := by dsimp only [c]; field_simp
            linarith only [hs1, hs2]
    have hL_bd : (C_init * ε + ((n - 0 : ℕ) : ℝ) * F) *
        ∏ j ∈ Finset.Ico 0 n,
          (1 + M_all / (Real.sqrt (1 - x ^ 2) * ((j : ℝ) + 2) ^ 2) + C_0 * ε / Real.sqrt (1 - x ^ 2)) ≤
        (C_init + M_coeff * C_p) * Real.exp (M_all / s₀ + 1) * ε * ((n : ℝ) + 1) := by
      have h1 : C_init * ε + ((n - 0 : ℕ) : ℝ) * F ≤ (C_init + M_coeff * C_p) * ε * ((n : ℝ) + 1) := by
        simp only [Nat.sub_zero]
        dsimp only [F]
        have hnn : 0 ≤ C_init * ε := by positivity
        have hnn2 : 0 ≤ M_coeff * C_p * ε := by positivity
        nlinarith only [hnn, hnn2, Nat.cast_nonneg (α := ℝ) n]
      calc (C_init * ε + ((n - 0 : ℕ) : ℝ) * F) *
            ∏ j ∈ Finset.Ico 0 n,
              (1 + M_all / (Real.sqrt (1 - x ^ 2) * ((j : ℝ) + 2) ^ 2) + C_0 * ε / Real.sqrt (1 - x ^ 2))
          ≤ ((C_init + M_coeff * C_p) * ε * ((n : ℝ) + 1)) * Real.exp (M_all / s₀ + 1) :=
            mul_le_mul h1 hprod_le (Finset.prod_nonneg (fun j _ => by positivity)) (by positivity)
        _ = (C_init + M_coeff * C_p) * Real.exp (M_all / s₀ + 1) * ε * ((n : ℝ) + 1) := by ring
    have hdn : |d n| ≤ C_d * ε * ((n : ℝ) + 1) := by
      have hint := (energy_interior x (d (n + 1)) (d n)
        ((C_init + M_coeff * C_p) * Real.exp (M_all / s₀ + 1) * ε * ((n : ℝ) + 1)) habsx (by positivity)
        (hen.trans (pow_le_pow_left₀ (mul_nonneg (by positivity) (Finset.prod_nonneg (fun j _ => by positivity)))
          hL_bd 2))).2
      calc |d n| ≤ ((C_init + M_coeff * C_p) * Real.exp (M_all / s₀ + 1) * ε * ((n : ℝ) + 1)) /
            Real.sqrt (1 - x ^ 2) := hint
        _ ≤ ((C_init + M_coeff * C_p) * Real.exp (M_all / s₀ + 1) * ε * ((n : ℝ) + 1)) / s₀ :=
            div_le_div_of_nonneg_left (by positivity) hs0 hs_ge
        _ = C_d * ε * ((n : ℝ) + 1) := by dsimp only [C_d]; ring
    have hrescale : err x = cScale α β n * d n := by
      dsimp only [err, d, ptilde]
      rw [recSeq_rescale hα hβ A' B' C' g₀ g₁ a₁ x n, jacobiP_eq_cScale_mul_orthoP hα hβ x n]
      ring
    rw [hrescale, abs_mul, abs_of_pos (cScale_pos hα hβ n)]
    have hsqrt : ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) = Real.sqrt ((n : ℝ) + 1) := by
      rw [div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne', Real.mul_self_sqrt (by positivity)]
    calc cScale α β n * |d n|
        ≤ (C_c / Real.sqrt ((n : ℝ) + 1)) * (C_d * ε * ((n : ℝ) + 1)) :=
          mul_le_mul (hcScale n) hdn (abs_nonneg _) (by positivity)
      _ = C * ε * (((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1)) := by dsimp only [C]; ring
      _ = C * ε * Real.sqrt ((n : ℝ) + 1) := by rw [hsqrt]
  refine ⟨hpt, ?_⟩
  have hcont : Continuous (fun x => (err x) ^ 2) :=
    ((cont_recSeq A' B' C' g₀ g₁ a₁ n).sub
      (cont_recSeq (jacobiA α β) (jacobiB α β) (jacobiC α β) 1 ((α + β + 2) / 2) ((α - β) / 2) n)).pow 2
  calc ∫ x in (-1 + δ)..(1 - δ), (err x) ^ 2
      ≤ ∫ _x in (-1 + δ)..(1 - δ), (C * ε * Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
        apply intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
          intervalIntegrable_const
        intro x hx
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpt x hx) 2
    _ = ((1 - δ) - (-1 + δ)) * (C * ε * Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = (2 - 2 * δ) * (C ^ 2 * ε ^ 2 * ((n : ℝ) + 1)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    _ ≤ 2 * (C ^ 2 * ε ^ 2 * ((n : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 * C ^ 2 * ε ^ 2 * ((n : ℝ) + 1) := by ring

/-! Section 10: General Jacobi lower bounds for all `α > -1, β > -1` -/

lemma jacobiP_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    jacobiP α β 1 n = ∏ j ∈ Finset.range n, ((j : ℝ) + 1 + α) / ((j : ℝ) + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [jacobiP, recSeq]
  | one =>
    simp only [jacobiP, recSeq, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, zero_add, div_one]
    ring
  | more k h₀ h₁ =>
    have hrec : jacobiP α β 1 (k + 2) =
        (jacobiA α β k + jacobiB α β k * 1) * jacobiP α β 1 (k + 1) + jacobiC α β k * jacobiP α β 1 k := rfl
    rw [hrec, h₀, h₁, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    unfold jacobiA jacobiB jacobiC jacobiDen
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (k : ℝ) + 1 ≠ 0 := by linarith
    have h2 : (k : ℝ) + 2 ≠ 0 := by linarith
    have h3 : (k : ℝ) + α + β + 2 ≠ 0 := by linarith
    have h4 : 2 * (k : ℝ) + α + β + 2 ≠ 0 := by linarith
    push_cast
    rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
    field_simp
    ring

lemma jacobiP_one_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < jacobiP α β 1 n := by
  rw [jacobiP_one hα hβ n]
  apply Finset.prod_pos
  intro j _
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h1 : 0 < (j : ℝ) + 1 + α := by linarith
  have h2 : 0 < (j : ℝ) + 1 := by linarith
  positivity

lemma jacobiP_one_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    jacobiP α β 1 (n + 1) = (((n : ℝ) + 1 + α) / ((n : ℝ) + 1)) * jacobiP α β 1 n := by
  rw [jacobiP_one hα hβ (n + 1), jacobiP_one hα hβ n, Finset.prod_range_succ, mul_comm]

private lemma lower_ratio_step_alg {a b c p0 p1 p2 y0 y1 y2 ε : ℝ}
    (hp0 : p0 ≠ 0) (hp1 : p1 ≠ 0) (hp2 : p2 ≠ 0)
    (hprec : p2 = (a + b) * p1 + c * p0) :
    y2 / p2 - (y1 / p1 + (-c * p0 / p2) * (y1 / p1 - y0 / p0) +
      ε * (b * p1 / p2) * (y1 / p1)) =
    (y2 - ((a + b) * y1 + c * y0 + ε * b * y1)) / p2 := by
  field_simp
  rw [hprec]
  ring

private lemma jacobi_bk_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    jacobiB α β k * jacobiP α β 1 (k + 1) / jacobiP α β 1 (k + 2) =
      (2 * (k : ℝ) + α + β + 3) * (2 * (k : ℝ) + α + β + 4) /
        (2 * ((k : ℝ) + 2 + α) * ((k : ℝ) + α + β + 2)) := by
  rw [jacobiP_one_succ hα hβ (k + 1)]
  have hP1 : jacobiP α β 1 (k + 1) ≠ 0 := (jacobiP_one_pos hα hβ (k + 1)).ne'
  unfold jacobiB jacobiDen
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : (k : ℝ) + 2 ≠ 0 := by linarith
  have h2 : (k : ℝ) + α + β + 2 ≠ 0 := by linarith
  have h3 : 2 * (k : ℝ) + α + β + 2 ≠ 0 := by linarith
  have h4 : (k : ℝ) + 2 + α ≠ 0 := by linarith
  push_cast
  rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
  field_simp

private lemma jacobi_lower_coeff_lim {α β ε : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K₁ : ℕ, ∀ k ≥ K₁,
      |jacobiA α β k| ≤ ε / 32 ∧ 2 - ε / 32 ≤ jacobiB α β k ∧
      -1 - ε / 32 ≤ jacobiC α β k ∧
      1 ≤ jacobiB α β k * jacobiP α β 1 (k + 1) / jacobiP α β 1 (k + 2) := by
  let s : ℝ := α + β + 2
  have hs : 0 < s := by dsimp only [s]; linarith
  let Bsum : ℝ := 1 + |α| + |β| + α ^ 2 + β ^ 2 + |α| ^ 3 + |β| ^ 3
  have hBsum_nn : 0 ≤ Bsum := by
    dsimp only [Bsum]
    have h1 := pow_nonneg (abs_nonneg α) 3
    have h2 := pow_nonneg (abs_nonneg β) 3
    nlinarith only [abs_nonneg α, abs_nonneg β, sq_nonneg α, sq_nonneg β, h1, h2]
  let M₁ : ℝ := 4096 * Bsum / min 1 s
  let K₁ : ℕ := Nat.ceil (M₁ / ε + 10 + |α| + |β| + s)
  refine ⟨K₁, fun k hk => ?_⟩
  have hK : M₁ / ε + 10 + |α| + |β| + s ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have hM1_nn : 0 ≤ M₁ := by
    dsimp only [M₁]
    have : 0 < min 1 s := lt_min zero_lt_one hs
    positivity
  have hk_pos : 10 ≤ (k : ℝ) := by
    have : 0 ≤ M₁ / ε := by positivity
    linarith [abs_nonneg α, abs_nonneg β]
  have hd_lb : 2 * (k : ℝ) ^ 3 ≤ jacobiDen α β k := by
    unfold jacobiDen
    have h1 : (k : ℝ) ≤ (k : ℝ) + 2 := by linarith
    have h2 : (k : ℝ) ≤ (k : ℝ) + α + β + 2 := by linarith
    have h3 : 2 * (k : ℝ) ≤ 2 * (k : ℝ) + α + β + 2 := by linarith
    have h12 : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 2) * ((k : ℝ) + α + β + 2) := by nlinarith only [h1, h2, hk_pos]
    have h12_nn : 0 ≤ ((k : ℝ) + 2) * ((k : ℝ) + α + β + 2) := mul_nonneg (by linarith) (by linarith)
    have h3_nn : 0 ≤ 2 * (k : ℝ) + α + β + 2 := by linarith
    have h123 : (k : ℝ) ^ 2 * (2 * (k : ℝ)) ≤ (((k : ℝ) + 2) * ((k : ℝ) + α + β + 2)) * (2 * (k : ℝ) + α + β + 2) :=
      mul_le_mul h12 h3 (by positivity) h12_nn
    have hprod_nn : 0 ≤ (((k : ℝ) + 2) * ((k : ℝ) + α + β + 2)) * (2 * (k : ℝ) + α + β + 2) :=
      mul_nonneg h12_nn h3_nn
    linarith only [h123, hprod_nn]
  have h4096 : 4096 * Bsum ≤ ε * (k : ℝ) := by
    have hM1_div : M₁ / ε ≤ (k : ℝ) := by linarith only [hK, hs, abs_nonneg α, abs_nonneg β]
    have hM1_k : M₁ ≤ ε * (k : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hε).mp hM1_div
    have hmp : 0 < min 1 s := lt_min zero_lt_one hs
    have hmin_le : min 1 s ≤ 1 := min_le_left _ _
    have h1 : 4096 * Bsum ≤ M₁ := (le_div_iff₀ hmp).mpr (by nlinarith only [hmin_le, hBsum_nn])
    linarith only [h1, hM1_k]
  have hs_le : s ≤ (k : ℝ) := by
    have : 0 ≤ M₁ / ε := by positivity
    linarith [abs_nonneg α, abs_nonneg β]
  have ha1 : α ≤ |α| := le_abs_self α
  have ha2 : -|α| ≤ α := neg_abs_le α
  have hb1 : β ≤ |β| := le_abs_self β
  have hb2 : -|β| ≤ β := neg_abs_le β
  have hA3 : 0 ≤ |α| ^ 3 := pow_nonneg (abs_nonneg α) 3
  have hB3 : 0 ≤ |β| ^ 3 := pow_nonneg (abs_nonneg β) 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `|jacobiA α β k| ≤ ε / 32`
    unfold jacobiA
    rw [abs_div, abs_mul, abs_of_pos (jacobiDen_pos hα hβ k),
      abs_of_pos (by linarith : 0 < 2 * (k : ℝ) + α + β + 3)]
    have hnum : (2 * (k : ℝ) + α + β + 3) * |α ^ 2 - β ^ 2| ≤ 4 * (k : ℝ) * Bsum := by
      have h1 : 2 * (k : ℝ) + α + β + 3 ≤ 4 * (k : ℝ) := by dsimp only [s] at hs_le; linarith
      have h2 : |α ^ 2 - β ^ 2| ≤ Bsum := by
        have hsub := abs_sub (α ^ 2) (β ^ 2)
        rw [abs_of_nonneg (sq_nonneg α), abs_of_nonneg (sq_nonneg β)] at hsub
        dsimp only [Bsum]
        linarith only [hsub, abs_nonneg α, abs_nonneg β, hA3, hB3]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
    rw [div_le_iff₀ (jacobiDen_pos hα hβ k)]
    have hstep : 4 * (k : ℝ) * Bsum ≤ (ε / 32) * (2 * (k : ℝ) ^ 3) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
      have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
        have : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
        nlinarith only [hk1, this]
      calc 4 * (k : ℝ) * Bsum
          = (k : ℝ) / 1024 * (4096 * Bsum) := by ring
        _ ≤ (k : ℝ) / 1024 * (ε * (k : ℝ)) := mul_le_mul_of_nonneg_left h4096 (by positivity)
        _ = (ε / 1024) * (k : ℝ) ^ 2 := by ring
        _ ≤ (ε / 16) * (k : ℝ) ^ 3 := by nlinarith only [hε, hk2, sq_nonneg (k : ℝ)]
        _ = (ε / 32) * (2 * (k : ℝ) ^ 3) := by ring
    have hden_mul : (ε / 32) * (2 * (k : ℝ) ^ 3) ≤ (ε / 32) * jacobiDen α β k :=
      mul_le_mul_of_nonneg_left hd_lb (by positivity)
    linarith only [hnum, hstep, hden_mul]
  · -- `2 - ε / 32 ≤ jacobiB α β k`
    unfold jacobiB
    rw [le_div_iff₀ (jacobiDen_pos hα hβ k)]
    have hdiff : 2 * jacobiDen α β k -
        (2 * (k : ℝ) + α + β + 3) * (2 * (k : ℝ) + α + β + 4) * (2 * (k : ℝ) + α + β + 2) =
        (2 * (k : ℝ) + α + β + 2) *
          (2 * (k : ℝ) - (α + β) ^ 2 + (α + β) + 4) := by
      unfold jacobiDen; ring
    have hfac : 2 * (k : ℝ) + α + β + 2 ≤ 4 * (k : ℝ) := by dsimp only [s] at hs_le; linarith
    have hfac_nn : 0 ≤ 2 * (k : ℝ) + α + β + 2 := by linarith
    have hinner : 2 * (k : ℝ) - (α + β) ^ 2 + (α + β) + 4 ≤ 16 * Bsum * (k : ℝ) := by
      have hsq : 0 ≤ (α + β) ^ 2 := sq_nonneg _
      have hB1 : 1 ≤ Bsum := by
        dsimp only [Bsum]; linarith only [abs_nonneg α, abs_nonneg β, sq_nonneg α, sq_nonneg β, hA3, hB3]
      have hc2 : α + β + 4 ≤ 4 * Bsum := by
        dsimp only [Bsum]; linarith only [ha1, hb1, abs_nonneg α, abs_nonneg β, sq_nonneg α, sq_nonneg β, hA3, hB3]
      have hc3 : 4 * Bsum ≤ 4 * Bsum * (k : ℝ) := le_mul_of_one_le_right (by positivity) (by linarith only [hk_pos])
      have hc4 : 2 * (k : ℝ) ≤ 2 * Bsum * (k : ℝ) := by nlinarith only [hB1, hk_pos]
      nlinarith only [hsq, hc2, hc3, hc4, hBsum_nn, hk_pos]
    have hprod : (2 * (k : ℝ) + α + β + 2) *
        (2 * (k : ℝ) - (α + β) ^ 2 + (α + β) + 4) ≤ 64 * Bsum * (k : ℝ) ^ 2 := by
      by_cases hneg : 0 ≤ 2 * (k : ℝ) - (α + β) ^ 2 + (α + β) + 4
      · calc (2 * (k : ℝ) + α + β + 2) * (2 * (k : ℝ) - (α + β) ^ 2 + (α + β) + 4)
            ≤ (4 * (k : ℝ)) * (16 * Bsum * (k : ℝ)) := mul_le_mul hfac hinner hneg (by positivity)
          _ = 64 * Bsum * (k : ℝ) ^ 2 := by ring
      · have hneg' := not_le.mp hneg
        have hL : (2 * (k : ℝ) + α + β + 2) *
            (2 * (k : ℝ) - (α + β) ^ 2 + (α + β) + 4) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hfac_nn hneg'.le
        have hR : 0 ≤ 64 * Bsum * (k : ℝ) ^ 2 := by positivity
        linarith only [hL, hR]
    have hstep : 64 * Bsum * (k : ℝ) ^ 2 ≤ (ε / 32) * (2 * (k : ℝ) ^ 3) := by
      calc 64 * Bsum * (k : ℝ) ^ 2
          = (k : ℝ) ^ 2 / 64 * (4096 * Bsum) := by ring
        _ ≤ (k : ℝ) ^ 2 / 64 * (ε * (k : ℝ)) := mul_le_mul_of_nonneg_left h4096 (by positivity)
        _ = (ε / 64) * (k : ℝ) ^ 3 := by ring
        _ ≤ (ε / 32) * (2 * (k : ℝ) ^ 3) := by
            have hk3 : 0 ≤ (k : ℝ) ^ 3 := by positivity
            nlinarith only [hε, hk3]
    have hden_mul : (ε / 32) * (2 * (k : ℝ) ^ 3) ≤ (ε / 32) * jacobiDen α β k :=
      mul_le_mul_of_nonneg_left hd_lb (by positivity)
    linarith only [hdiff, hprod, hstep, hden_mul]
  · -- `-1 - ε / 32 ≤ jacobiC α β k`
    unfold jacobiC
    rw [le_div_iff₀ (jacobiDen_pos hα hβ k)]
    have hexp : 2 * ((k : ℝ) + 1 + α) * ((k : ℝ) + 1 + β) * (2 * (k : ℝ) + α + β + 4) -
        jacobiDen α β k =
        -4 * (k : ℝ) ^ 2 + 4 * (α * β - α - β - 3) * (k : ℝ) +
          (-2 * (α + β) ^ 2 - 6 * (α + β) - 8 + 2 * α * β * (α + β) + 8 * α * β) := by
      unfold jacobiDen; ring
    have hab : α * β ≤ (α ^ 2 + β ^ 2) / 2 := by nlinarith only [sq_nonneg (α - β)]
    have h3_ab : α * β * (α + β) ≤ |α| ^ 3 + |β| ^ 3 := by
      have h1 : |α * β * (α + β)| = |α| * |β| * |α + β| := by rw [abs_mul, abs_mul]
      have h2 : |α + β| ≤ |α| + |β| := abs_add_le α β
      have h3 : |α| * |β| * (|α| + |β|) ≤ |α| ^ 3 + |β| ^ 3 := by
        nlinarith only [sq_nonneg (|α| - |β|), abs_nonneg α, abs_nonneg β]
      have h4 : |α| * |β| * |α + β| ≤ |α| * |β| * (|α| + |β|) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg α) (abs_nonneg β))
      linarith only [le_abs_self (α * β * (α + β)), h1, h3, h4]
    have hlin : 4 * (α * β - α - β - 3) ≤ 16 * Bsum := by
      dsimp only [Bsum]
      linarith only [hab, ha2, hb2, abs_nonneg α, abs_nonneg β, sq_nonneg α, sq_nonneg β, hA3, hB3]
    have hconst : -2 * (α + β) ^ 2 - 6 * (α + β) - 8 + 2 * α * β * (α + β) + 8 * α * β ≤ 32 * Bsum := by
      have hsq : 0 ≤ (α + β) ^ 2 := sq_nonneg _
      dsimp only [Bsum]
      linarith only [hsq, ha2, hb2, h3_ab, hab, abs_nonneg α, abs_nonneg β, sq_nonneg α, sq_nonneg β, hA3, hB3]
    have hdiff_ub : 2 * ((k : ℝ) + 1 + α) * ((k : ℝ) + 1 + β) * (2 * (k : ℝ) + α + β + 4) -
        jacobiDen α β k ≤ 64 * Bsum * (k : ℝ) ^ 2 := by
      rw [hexp]
      have hk2_nn : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
      have h1 : 4 * (α * β - α - β - 3) * (k : ℝ) ≤ 16 * Bsum * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hlin (by linarith)
      have h2 : 16 * Bsum * (k : ℝ) ≤ 16 * Bsum * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hk_pos]) (by positivity)
      have h3 : 32 * Bsum ≤ 32 * Bsum * (k : ℝ) ^ 2 :=
        le_mul_of_one_le_right (by positivity) (by nlinarith only [hk_pos])
      linarith only [hk2_nn, h1, h2, hconst, h3, hBsum_nn]
    have hstep : 64 * Bsum * (k : ℝ) ^ 2 ≤ (ε / 32) * (2 * (k : ℝ) ^ 3) := by
      calc 64 * Bsum * (k : ℝ) ^ 2
          = (k : ℝ) ^ 2 / 64 * (4096 * Bsum) := by ring
        _ ≤ (k : ℝ) ^ 2 / 64 * (ε * (k : ℝ)) := mul_le_mul_of_nonneg_left h4096 (by positivity)
        _ = (ε / 64) * (k : ℝ) ^ 3 := by ring
        _ ≤ (ε / 32) * (2 * (k : ℝ) ^ 3) := by
            have hk3 : 0 ≤ (k : ℝ) ^ 3 := by positivity
            nlinarith only [hε, hk3]
    have hden_mul : (ε / 32) * (2 * (k : ℝ) ^ 3) ≤ (ε / 32) * jacobiDen α β k :=
      mul_le_mul_of_nonneg_left hd_lb (by positivity)
    linarith only [hdiff_ub, hstep, hden_mul]
  · -- `1 ≤ bk k`
    rw [jacobi_bk_eq hα hβ k]
    have hden_pos : 0 < 2 * ((k : ℝ) + 2 + α) * ((k : ℝ) + α + β + 2) :=
      mul_pos (mul_pos zero_lt_two (by linarith)) (by linarith)
    rw [one_le_div hden_pos]
    have hdiff : (2 * (k : ℝ) + α + β + 3) * (2 * (k : ℝ) + α + β + 4) -
        2 * ((k : ℝ) + 2 + α) * ((k : ℝ) + α + β + 2) =
        2 * (k : ℝ) ^ 2 + (2 * β + 6) * (k : ℝ) + (-α ^ 2 + β ^ 2 - α + 3 * β + 4) := by ring
    have hconst : -(4 * Bsum) ≤ -α ^ 2 + β ^ 2 - α + 3 * β + 4 := by
      dsimp only [Bsum]
      linarith only [ha1, hb2, abs_nonneg α, abs_nonneg β, sq_nonneg α, sq_nonneg β, hA3, hB3]
    have hbig : 4 * Bsum ≤ (k : ℝ) := by
      have : ε * (k : ℝ) ≤ (k : ℝ) := by nlinarith only [hε1, hk_pos]
      linarith only [h4096, this, hBsum_nn]
    have hlin : 0 ≤ (2 * β + 6) * (k : ℝ) := mul_nonneg (by linarith) (by linarith)
    have hquad_nn : 0 ≤ 2 * (k : ℝ) ^ 2 - (k : ℝ) := by nlinarith only [hk_pos]
    linarith only [hdiff, hconst, hbig, hlin, hquad_nn]

private lemma jacobi_lower_ratio_bounds {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let A' : ℕ → ℝ := fun k => jacobiA α β k + ε * |jacobiA α β k|
        let B' : ℕ → ℝ := fun k => jacobiB α β k + ε * |jacobiB α β k|
        let C' : ℕ → ℝ := fun k => jacobiC α β k + ε * |jacobiC α β k|
        let g₀ : ℝ := 1
        let g₁ : ℝ := (1 + ε) * ((α + β + 2) / 2)
        let a₁ : ℝ := (α - β) / 2 + ε * |(α - β) / 2|
        jacobiRel α β ε A' B' C' g₀ g₁ a₁ ∧
        (∀ n : ℕ, c₁ * ε * (n : ℝ) ^ 2 * jacobiP α β 1 n ≤
          recSeq A' B' C' g₀ g₁ a₁ 1 n - jacobiP α β 1 n) ∧
        (∀ K₁ : ℕ,
          (∀ k ≥ K₁, 1 ≤ jacobiB α β k * jacobiP α β 1 (k + 1) / jacobiP α β 1 (k + 2)) →
          ∃ K₀ : ℕ, K₁ ≤ K₀ ∧ 0 < recSeq A' B' C' g₀ g₁ a₁ 1 K₀ ∧
            recSeq A' B' C' g₀ g₁ a₁ 1 K₀ < recSeq A' B' C' g₀ g₁ a₁ 1 (K₀ + 1)) := by
  let s : ℝ := α + β + 2
  have hs : 0 < s := by dsimp only [s]; linarith
  let c_b : ℝ := 1 / ((2 + |α|) * (s + 1))
  have hcb_pos : 0 < c_b := by
    dsimp only [c_b]
    have h1 : 0 < 2 + |α| := by linarith [abs_nonneg α]
    have h2 : 0 < s + 1 := by linarith
    positivity
  let d₀ : ℝ := min 1 (2 + α) * min 1 s
  have hd0_pos : 0 < d₀ :=
    mul_pos (lt_min zero_lt_one (by linarith)) (lt_min zero_lt_one hs)
  let N₀ : ℝ := 20 + 10 * (|α| + |β| + α ^ 2 + β ^ 2)
  have hN0_pos : 0 < N₀ := by
    dsimp only [N₀]
    nlinarith only [abs_nonneg α, abs_nonneg β, sq_nonneg α, sq_nonneg β]
  let D_v : ℝ := N₀ / d₀
  have hDv_pos : 0 < D_v := div_pos hN0_pos hd0_pos
  let c_step : ℝ := min 1 (c_b / D_v)
  have hcstep_pos : 0 < c_step := lt_min zero_lt_one (div_pos hcb_pos hDv_pos)
  refine ⟨c_step / 2, by positivity, fun ε hε hε1 => ?_⟩
  dsimp only
  let A' : ℕ → ℝ := fun k => jacobiA α β k + ε * |jacobiA α β k|
  let B' : ℕ → ℝ := fun k => jacobiB α β k + ε * |jacobiB α β k|
  let C' : ℕ → ℝ := fun k => jacobiC α β k + ε * |jacobiC α β k|
  let g₀ : ℝ := 1
  let g₁ : ℝ := (1 + ε) * ((α + β + 2) / 2)
  let a₁ : ℝ := (α - β) / 2 + ε * |(α - β) / 2|
  have hrel : jacobiRel α β ε A' B' C' g₀ g₁ a₁ := by
    refine ⟨by simp [g₀, hε.le], ?_, ?_, fun k => ⟨?_, ?_, ?_⟩⟩
    · dsimp only [g₁]
      rw [show (1 + ε) * ((α + β + 2) / 2) - (α + β + 2) / 2 = ε * ((α + β + 2) / 2) by ring,
        abs_mul, abs_of_pos hε]
    · dsimp only [a₁]
      rw [show (α - β) / 2 + ε * |(α - β) / 2| - (α - β) / 2 = ε * |(α - β) / 2| by ring,
        abs_mul, abs_of_pos hε, abs_abs]
    · dsimp only [A']; rw [add_sub_cancel_left, abs_mul, abs_of_pos hε, abs_abs]
    · dsimp only [B']; rw [add_sub_cancel_left, abs_mul, abs_of_pos hε, abs_abs]
    · dsimp only [C']; rw [add_sub_cancel_left, abs_mul, abs_of_pos hε, abs_abs]
  let y : ℝ → ℕ → ℝ := recSeq A' B' C' g₀ g₁ a₁
  let R : ℕ → ℝ := fun n => y 1 n / jacobiP α β 1 n
  let Δ : ℕ → ℝ := fun k => R (k + 1) - R k
  have hR0 : R 0 = 1 := by simp [R, y, jacobiP, recSeq, g₀]
  have hR1 : 1 + ε ≤ R 1 := by
    dsimp only [R, y, jacobiP, recSeq, g₁, a₁]
    have hP1_eq : (α + β + 2) / 2 * 1 + (α - β) / 2 = 1 + α := by ring
    rw [hP1_eq, le_div_iff₀ (by linarith : 0 < 1 + α)]
    have habs : (α - β) / 2 ≤ |(α - β) / 2| := le_abs_self _
    nlinarith only [habs, hε]
  have hΔ0 : ε ≤ Δ 0 := by dsimp only [Δ]; linarith only [hR0, hR1]
  let v : ℕ → ℝ := fun k => -jacobiC α β k * jacobiP α β 1 k / jacobiP α β 1 (k + 2)
  let bk : ℕ → ℝ := fun k => jacobiB α β k * jacobiP α β 1 (k + 1) / jacobiP α β 1 (k + 2)
  have hv_pos : ∀ k : ℕ, 0 < v k := fun k => by
    dsimp only [v]
    have hC := jacobiC_neg hα hβ k
    have hP0 := jacobiP_one_pos hα hβ k
    have hP2 := jacobiP_one_pos hα hβ (k + 2)
    have hneg : 0 < -jacobiC α β k := by linarith
    positivity
  have hv_eq : ∀ k : ℕ, v k =
      ((k : ℝ) + 1) * ((k : ℝ) + 1 + β) * (2 * (k : ℝ) + α + β + 4) /
        (((k : ℝ) + 2 + α) * ((k : ℝ) + α + β + 2) * (2 * (k : ℝ) + α + β + 2)) := by
    intro k
    dsimp only [v]
    rw [jacobiP_one_succ hα hβ (k + 1), jacobiP_one_succ hα hβ k]
    have hP0 : jacobiP α β 1 k ≠ 0 := (jacobiP_one_pos hα hβ k).ne'
    unfold jacobiC jacobiDen
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (k : ℝ) + 1 ≠ 0 := by linarith
    have h2 : (k : ℝ) + 2 ≠ 0 := by linarith
    have h3 : (k : ℝ) + 1 + α ≠ 0 := by linarith
    have h4 : (k : ℝ) + 2 + α ≠ 0 := by linarith
    have h5 : (k : ℝ) + α + β + 2 ≠ 0 := by linarith
    have h6 : 2 * (k : ℝ) + α + β + 2 ≠ 0 := by linarith
    push_cast
    rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
    field_simp
  have hbk_lb : ∀ k : ℕ, c_b ≤ bk k := by
    intro k
    dsimp only [bk]
    rw [jacobi_bk_eq hα hβ k]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hnum : 2 * ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + α + β + 3) * (2 * (k : ℝ) + α + β + 4) := by
      have h1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + α + β + 3 := by linarith
      have h2 : 2 * ((k : ℝ) + 1) ≤ 2 * (k : ℝ) + α + β + 4 := by linarith
      nlinarith only [h1, h2, hk]
    have hden : 2 * ((k : ℝ) + 2 + α) * ((k : ℝ) + α + β + 2) ≤
        2 * (2 + |α|) * (s + 1) * ((k : ℝ) + 1) ^ 2 := by
      have h1 : (k : ℝ) + 2 + α ≤ (2 + |α|) * ((k : ℝ) + 1) := by
        nlinarith only [le_abs_self α, abs_nonneg α, hk]
      have h2 : (k : ℝ) + α + β + 2 ≤ (s + 1) * ((k : ℝ) + 1) := by
        dsimp only [s]; nlinarith only [hs, hk, hα, hβ]
      have h3 : 0 < (k : ℝ) + 2 + α := by linarith
      have h4 : 0 < (k : ℝ) + α + β + 2 := by linarith
      nlinarith only [h1, h2, h3, h4]
    have hden_pos : 0 < 2 * ((k : ℝ) + 2 + α) * ((k : ℝ) + α + β + 2) :=
      mul_pos (mul_pos zero_lt_two (by linarith)) (by linarith)
    calc c_b = 2 * ((k : ℝ) + 1) ^ 2 / (2 * (2 + |α|) * (s + 1) * ((k : ℝ) + 1) ^ 2) := by
          dsimp only [c_b]
          have h1 : (k : ℝ) + 1 ≠ 0 := by linarith
          have h2 : 2 + |α| ≠ 0 := by linarith [abs_nonneg α]
          have h3 : s + 1 ≠ 0 := by linarith
          field_simp
      _ ≤ (2 * (k : ℝ) + α + β + 3) * (2 * (k : ℝ) + α + β + 4) /
            (2 * ((k : ℝ) + 2 + α) * ((k : ℝ) + α + β + 2)) :=
          div_le_div₀ (mul_nonneg (by linarith) (by linarith)) hnum hden_pos hden
  have hv_gap : ∀ k : ℕ, ((k : ℝ) + 2) - v k * ((k : ℝ) + 1) ≤ D_v := by
    intro k
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hv_lb : ((k : ℝ) + 1) * ((k : ℝ) + 1 + β) / (((k : ℝ) + 2 + α) * ((k : ℝ) + s)) ≤ v k := by
      rw [hv_eq k]
      have h1 : 0 < 2 * (k : ℝ) + α + β + 2 := by linarith
      have h2 : 2 * (k : ℝ) + α + β + 2 ≤ 2 * (k : ℝ) + α + β + 4 := by linarith
      have h3 : 0 < ((k : ℝ) + 2 + α) * ((k : ℝ) + α + β + 2) := mul_pos (by linarith) (by linarith)
      have h4 : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 1 + β) := mul_pos (by linarith) (by linarith)
      dsimp only [s]
      rw [show (k : ℝ) + (α + β + 2) = (k : ℝ) + α + β + 2 by ring,
        div_le_div_iff₀ h3 (mul_pos h3 h1)]
      nlinarith only [h2, h3, h4]
    have hden_lb : d₀ * ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 2 + α) * ((k : ℝ) + s) := by
      have h1 : min 1 (2 + α) * ((k : ℝ) + 1) ≤ (k : ℝ) + 2 + α := by
        have ha1 : min 1 (2 + α) ≤ 1 := min_le_left _ _
        have ha2 : min 1 (2 + α) ≤ 2 + α := min_le_right _ _
        nlinarith only [ha1, ha2, hk]
      have h2 : min 1 s * ((k : ℝ) + 1) ≤ (k : ℝ) + s := by
        have hs1 : min 1 s ≤ 1 := min_le_left _ _
        have hs2 : min 1 s ≤ s := min_le_right _ _
        nlinarith only [hs1, hs2, hk]
      have h1p : 0 < min 1 (2 + α) * ((k : ℝ) + 1) :=
        mul_pos (lt_min zero_lt_one (by linarith)) (by linarith)
      have h2p : 0 < min 1 s * ((k : ℝ) + 1) :=
        mul_pos (lt_min zero_lt_one hs) (by linarith)
      dsimp only [d₀]
      nlinarith only [h1, h2, h1p, h2p]
    have hnum_ub : ((k : ℝ) + 2) * (((k : ℝ) + 2 + α) * ((k : ℝ) + s)) -
        ((k : ℝ) + 1) * ((k : ℝ) + 1 + β) * ((k : ℝ) + 1) ≤ N₀ * ((k : ℝ) + 1) ^ 2 := by
      dsimp only [s, N₀]
      have ha1 : α ≤ |α| := le_abs_self α
      have ha2 : -|α| ≤ α := neg_abs_le α
      have hb1 : β ≤ |β| := le_abs_self β
      have hb2 : -|β| ≤ β := neg_abs_le β
      have hab : α * β ≤ (α ^ 2 + β ^ 2) / 2 := by nlinarith only [sq_nonneg (α - β)]
      nlinarith only [hk, ha1, ha2, hb1, hb2, hab, sq_nonneg (k : ℝ),
        abs_nonneg α, abs_nonneg β, sq_nonneg α, sq_nonneg β]
    calc ((k : ℝ) + 2) - v k * ((k : ℝ) + 1)
        ≤ ((k : ℝ) + 2) - (((k : ℝ) + 1) * ((k : ℝ) + 1 + β) / (((k : ℝ) + 2 + α) * ((k : ℝ) + s))) * ((k : ℝ) + 1) := by
          linarith only [mul_le_mul_of_nonneg_right hv_lb (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      _ = (((k : ℝ) + 2) * (((k : ℝ) + 2 + α) * ((k : ℝ) + s)) -
            ((k : ℝ) + 1) * ((k : ℝ) + 1 + β) * ((k : ℝ) + 1)) / (((k : ℝ) + 2 + α) * ((k : ℝ) + s)) := by
          have ha : (k : ℝ) + 2 + α ≠ 0 := by linarith
          have hb : (k : ℝ) + s ≠ 0 := by linarith
          field_simp [ha, hb]
      _ ≤ (N₀ * ((k : ℝ) + 1) ^ 2) / (d₀ * ((k : ℝ) + 1) ^ 2) :=
          div_le_div₀ (by positivity) hnum_ub (by positivity) hden_lb
      _ = D_v := by
          dsimp only [D_v]
          have : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          field_simp
  have hΔ_rec : ∀ k : ℕ, 0 ≤ R k → 0 ≤ R (k + 1) →
      v k * Δ k + ε * bk k * R (k + 1) ≤ Δ (k + 1) := by
    intro k hRk hRk1
    have hP0 := jacobiP_one_pos hα hβ k
    have hP1 := jacobiP_one_pos hα hβ (k + 1)
    have hP2 := jacobiP_one_pos hα hβ (k + 2)
    have hP_rec : jacobiP α β 1 (k + 2) =
        (jacobiA α β k + jacobiB α β k) * jacobiP α β 1 (k + 1) + jacobiC α β k * jacobiP α β 1 k := by
      have : jacobiP α β 1 (k + 2) =
          (jacobiA α β k + jacobiB α β k * 1) * jacobiP α β 1 (k + 1) + jacobiC α β k * jacobiP α β 1 k := rfl
      linarith only [this]
    have hy_rec : y 1 (k + 2) = (A' k + B' k) * y 1 (k + 1) + C' k * y 1 k := by
      have : y 1 (k + 2) = (A' k + B' k * 1) * y 1 (k + 1) + C' k * y 1 k := rfl
      linarith only [this]
    have hy1 : y 1 (k + 1) = R (k + 1) * jacobiP α β 1 (k + 1) :=
      (div_mul_cancel₀ (y 1 (k + 1)) hP1.ne').symm
    have hy0 : y 1 k = R k * jacobiP α β 1 k :=
      (div_mul_cancel₀ (y 1 k) hP0.ne').symm
    have hBpos := jacobiB_pos hα hβ k
    have hA_ge : jacobiA α β k ≤ A' k := by dsimp only [A']; linarith only [mul_nonneg hε.le (abs_nonneg (jacobiA α β k))]
    have hB_eq : B' k = jacobiB α β k + ε * jacobiB α β k := by dsimp only [B']; rw [abs_of_pos hBpos]
    have hC_ge : jacobiC α β k ≤ C' k := by dsimp only [C']; linarith only [mul_nonneg hε.le (abs_nonneg (jacobiC α β k))]
    have hy2_ge : (jacobiA α β k + jacobiB α β k) * y 1 (k + 1) + jacobiC α β k * y 1 k +
        ε * jacobiB α β k * y 1 (k + 1) ≤ y 1 (k + 2) := by
      rw [hy_rec, hB_eq]
      have hy1_nn : 0 ≤ y 1 (k + 1) := by rw [hy1]; exact mul_nonneg hRk1 hP1.le
      have hy0_nn : 0 ≤ y 1 k := by rw [hy0]; exact mul_nonneg hRk hP0.le
      nlinarith only [hA_ge, hC_ge, hy1_nn, hy0_nn]
    have hdiv : 0 ≤ (y 1 (k + 2) - ((jacobiA α β k + jacobiB α β k) * y 1 (k + 1) +
        jacobiC α β k * y 1 k + ε * jacobiB α β k * y 1 (k + 1))) / jacobiP α β 1 (k + 2) :=
      div_nonneg (sub_nonneg.mpr hy2_ge) hP2.le
    have halg := lower_ratio_step_alg hP0.ne' hP1.ne' hP2.ne' hP_rec (y0 := y 1 k) (y1 := y 1 (k + 1)) (y2 := y 1 (k + 2)) (ε := ε)
    have hR2_sub : 0 ≤ R (k + 2) - (R (k + 1) + v k * Δ k + ε * bk k * R (k + 1)) := by
      change 0 ≤ y 1 (k + 2) / jacobiP α β 1 (k + 2) -
        (y 1 (k + 1) / jacobiP α β 1 (k + 1) +
          (-jacobiC α β k * jacobiP α β 1 k / jacobiP α β 1 (k + 2)) *
            (y 1 (k + 1) / jacobiP α β 1 (k + 1) - y 1 k / jacobiP α β 1 k) +
          ε * (jacobiB α β k * jacobiP α β 1 (k + 1) / jacobiP α β 1 (k + 2)) *
            (y 1 (k + 1) / jacobiP α β 1 (k + 1)))
      rw [halg]
      exact hdiv
    change v k * Δ k + ε * bk k * R (k + 1) ≤ R (k + 2) - R (k + 1)
    linarith only [hR2_sub]
  have hR_Δ : ∀ k : ℕ, 1 ≤ R k ∧ c_step * ε * ((k : ℝ) + 1) ≤ Δ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨by linarith only [hR0], ?_⟩
      simp only [Nat.cast_zero, zero_add, mul_one]
      have h1 : c_step ≤ 1 := min_le_left _ _
      nlinarith only [h1, hΔ0, hε]
    | succ k ih =>
      obtain ⟨hRk, hΔk⟩ := ih
      have hRk1 : 1 ≤ R (k + 1) := by
        have hnn : 0 ≤ Δ k := le_trans (by positivity) hΔk
        dsimp only [Δ] at hnn; linarith only [hRk, hnn]
      refine ⟨hRk1, ?_⟩
      have hrec := hΔ_rec k (by linarith only [hRk]) (by linarith only [hRk1])
      have hstep : v k * (c_step * ε * ((k : ℝ) + 1)) + ε * c_b ≤ Δ (k + 1) := by
        have h1 : v k * (c_step * ε * ((k : ℝ) + 1)) ≤ v k * Δ k :=
          mul_le_mul_of_nonneg_left hΔk (hv_pos k).le
        have h2 : ε * c_b ≤ ε * bk k * R (k + 1) := by
          have : c_b ≤ bk k * R (k + 1) := by nlinarith only [hbk_lb k, hRk1, hcb_pos]
          nlinarith only [this, hε]
        linarith only [hrec, h1, h2]
      have hcb_ge : c_step * D_v ≤ c_b := (le_div_iff₀ hDv_pos).mp (min_le_right _ _)
      have hgap := hv_gap k
      have hg1 : (c_step * ε) * (((k : ℝ) + 2) - v k * ((k : ℝ) + 1)) ≤ (c_step * ε) * D_v :=
        mul_le_mul_of_nonneg_left hgap (mul_nonneg hcstep_pos.le hε.le)
      have hg2 : (c_step * ε) * D_v ≤ ε * c_b := by
        rw [show (c_step * ε) * D_v = ε * (c_step * D_v) by ring]
        exact mul_le_mul_of_nonneg_left hcb_ge hε.le
      have hg3 : (c_step * ε) * (((k : ℝ) + 2) - v k * ((k : ℝ) + 1)) =
          c_step * ε * ((k : ℝ) + 1 + 1) - v k * (c_step * ε * ((k : ℝ) + 1)) := by ring
      push_cast
      linarith only [hstep, hg1, hg2, hg3]
  have hquad : ∀ n : ℕ, c_step / 2 * ε * (n : ℝ) ^ 2 * jacobiP α β 1 n ≤ y 1 n - jacobiP α β 1 n := by
    intro n
    have hsum_Δ : R n - 1 = ∑ k ∈ Finset.range n, Δ k := by
      induction n with
      | zero => simp [hR0]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        dsimp only [Δ]; ring
    have hsum_lb : c_step * ε * (((n : ℝ) * ((n : ℝ) + 1)) / 2) ≤ R n - 1 := by
      rw [hsum_Δ]
      have hnat : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((k : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      rw [← hnat n, Finset.mul_sum]
      exact Finset.sum_le_sum (fun k _ => (hR_Δ k).2)
    have hRn : c_step / 2 * ε * (n : ℝ) ^ 2 ≤ R n - 1 := by
      have : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) n]
      nlinarith only [this, hsum_lb, mul_nonneg hcstep_pos.le hε.le]
    have hPpos := jacobiP_one_pos hα hβ n
    have hy_eq : y 1 n - jacobiP α β 1 n = (R n - 1) * jacobiP α β 1 n := by
      dsimp only [R]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hPpos.ne']
    rw [hy_eq]
    exact mul_le_mul_of_nonneg_right hRn hPpos.le
  refine ⟨hrel, hquad, fun K₁ hbk1_ge => ?_⟩
  let K₀ : ℕ := max (K₁ + 1) (Nat.ceil (4 / ε) + 1)
  have hK0_ge : K₁ ≤ K₀ := by omega
  have hK0_gt1 : K₁ ≤ K₀ - 1 := by omega
  have hRK0_step : (1 + ε) * R K₀ ≤ R (K₀ + 1) := by
    have hk_eq : K₀ - 1 + 1 = K₀ := by omega
    have hrec := hΔ_rec (K₀ - 1) (by linarith only [(hR_Δ (K₀ - 1)).1]) (by rw [hk_eq]; linarith only [(hR_Δ K₀).1])
    rw [hk_eq] at hrec
    have hv_nn : 0 ≤ v (K₀ - 1) * Δ (K₀ - 1) :=
      mul_nonneg (hv_pos _).le (le_trans (by positivity) (hR_Δ (K₀ - 1)).2)
    have hbk1 : 1 ≤ bk (K₀ - 1) := hbk1_ge (K₀ - 1) hK0_gt1
    have hRK0_nn : 0 ≤ R K₀ := by linarith only [(hR_Δ K₀).1]
    have hΔK0 : ε * R K₀ ≤ Δ K₀ := by
      have h1 : ε ≤ ε * bk (K₀ - 1) := by nlinarith only [hbk1, hε]
      have h2 : ε * R K₀ ≤ ε * bk (K₀ - 1) * R K₀ := mul_le_mul_of_nonneg_right h1 hRK0_nn
      linarith only [hrec, hv_nn, h2]
    dsimp only [Δ] at hΔK0
    linarith only [hΔK0]
  have hyK0_pos : 0 < y 1 K₀ := by
    have h1 : 1 ≤ R K₀ := (hR_Δ K₀).1
    have h2 : 0 < jacobiP α β 1 K₀ := jacobiP_one_pos hα hβ K₀
    have heq : y 1 K₀ = R K₀ * jacobiP α β 1 K₀ := (div_mul_cancel₀ (y 1 K₀) h2.ne').symm
    rw [heq]; positivity
  have hyK0_lt : y 1 K₀ < y 1 (K₀ + 1) := by
    have hP0 := jacobiP_one_pos hα hβ K₀
    have hP1 : jacobiP α β 1 (K₀ + 1) = (((K₀ : ℝ) + 1 + α) / ((K₀ : ℝ) + 1)) * jacobiP α β 1 K₀ :=
      jacobiP_one_succ hα hβ K₀
    have hy0 : y 1 K₀ = R K₀ * jacobiP α β 1 K₀ := (div_mul_cancel₀ (y 1 K₀) hP0.ne').symm
    have hy1 : y 1 (K₀ + 1) = R (K₀ + 1) * jacobiP α β 1 (K₀ + 1) :=
      (div_mul_cancel₀ (y 1 (K₀ + 1)) (jacobiP_one_pos hα hβ (K₀ + 1)).ne').symm
    have hK0_big : 4 / ε ≤ (K₀ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hfrac : 1 - ε / 4 ≤ ((K₀ : ℝ) + 1 + α) / ((K₀ : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 4 ≤ (K₀ : ℝ) * ε := (div_le_iff₀ hε).mp hK0_big
      nlinarith only [h1, hα, hε]
    have hprod : 1 < (1 + ε) * (1 - ε / 4) := by nlinarith only [hε, hε1]
    have hRK0_pos : 0 < R K₀ := by linarith only [(hR_Δ K₀).1]
    rw [hy0, hy1, hP1]
    have h2 : (1 + ε) * R K₀ * ((1 - ε / 4) * jacobiP α β 1 K₀) ≤
        R (K₀ + 1) * ((((K₀ : ℝ) + 1 + α) / ((K₀ : ℝ) + 1)) * jacobiP α β 1 K₀) :=
      mul_le_mul hRK0_step (mul_le_mul_of_nonneg_right hfrac hP0.le) (by nlinarith only [hε1, hP0])
        (by linarith only [(hR_Δ (K₀ + 1)).1])
    have h3 : (1 + ε) * R K₀ * ((1 - ε / 4) * jacobiP α β 1 K₀) =
        (1 + ε) * (1 - ε / 4) * (R K₀ * jacobiP α β 1 K₀) := by ring
    nlinarith only [h2, h3, hprod, mul_pos hRK0_pos hP0]
  exact ⟨K₀, hK0_ge, hyK0_pos, hyK0_lt⟩

lemma jacobi_lower_bounds {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (A' B' C' : ℕ → ℝ) (g₀ g₁ a₁ : ℝ) (c₂ : ℝ) (K : ℕ),
          0 < c₂ ∧ jacobiRel α β ε A' B' C' g₀ g₁ a₁ ∧
          (∀ n : ℕ, c₁ * ε * (n : ℝ) ^ 2 * jacobiP α β 1 n ≤
            recSeq A' B' C' g₀ g₁ a₁ 1 n - jacobiP α β 1 n) ∧
          (∀ n : ℕ, K ≤ n →
            let err := fun x => recSeq A' B' C' g₀ g₁ a₁ x n - jacobiP α β x n
            c₂ * (1 + ε / 8) ^ (2 * n) ≤ (∫ x in (-1 : ℝ)..1, (err x) ^ 2) ∧
            c₂ * (1 + ε / 8) ^ (2 * n) ≤
              (∫ x in (-1 : ℝ)..1, (err x) ^ 2 * jacobiWeight α β x)) := by
  obtain ⟨c₁, hc1_pos, hratio⟩ := jacobi_lower_ratio_bounds hα hβ
  obtain ⟨C_P, _, hCP_pos, _, hP_unif_right, _⟩ := jacobi_right_half_bounds hα hβ
  refine ⟨c₁, hc1_pos, fun ε hε hε1 => ?_⟩
  let A' : ℕ → ℝ := fun k => jacobiA α β k + ε * |jacobiA α β k|
  let B' : ℕ → ℝ := fun k => jacobiB α β k + ε * |jacobiB α β k|
  let C' : ℕ → ℝ := fun k => jacobiC α β k + ε * |jacobiC α β k|
  let g₀ : ℝ := 1
  let g₁ : ℝ := (1 + ε) * ((α + β + 2) / 2)
  let a₁ : ℝ := (α - β) / 2 + ε * |(α - β) / 2|
  obtain ⟨hrel, hquad, hK0_fn⟩ := hratio ε hε hε1
  obtain ⟨K₁, hK₁⟩ := jacobi_lower_coeff_lim hα hβ hε hε1
  obtain ⟨K₀, hK1_le_K0, hyK0_pos, hyK0_lt⟩ := hK0_fn K₁ (fun k hk => (hK₁ k hk).2.2.2)
  let y : ℝ → ℕ → ℝ := recSeq A' B' C' g₀ g₁ a₁
  -- By continuity at `x = 1`, get `η ∈ (0, min (ε / 32) (1 / 2))` where `y x K₀ ≥ y 1 K₀ / 2` and `y x (K₀ + 1) ≥ y x K₀`
  have hcont_K0 : ContinuousAt (fun x => y x K₀) 1 := (cont_recSeq A' B' C' g₀ g₁ a₁ K₀).continuousAt
  have hcont_diff : ContinuousAt (fun x => y x (K₀ + 1) - y x K₀) 1 :=
    ((cont_recSeq A' B' C' g₀ g₁ a₁ (K₀ + 1)).sub (cont_recSeq A' B' C' g₀ g₁ a₁ K₀)).continuousAt
  obtain ⟨η₁, hη1_pos, hη1⟩ := Metric.continuousAt_iff.mp hcont_K0 (y 1 K₀ / 2) (by linarith)
  obtain ⟨η₂, hη2_pos, hη2⟩ := Metric.continuousAt_iff.mp hcont_diff ((y 1 (K₀ + 1) - y 1 K₀) / 2) (by linarith)
  let η : ℝ := min (min (η₁ / 2) (η₂ / 2)) (min (ε / 32) (1 / 2))
  have hη_pos : 0 < η := by
    dsimp only [η]
    exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by norm_num))
  have hη_le_eps : η ≤ ε / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_half : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hη_lt1 : η < η₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hη_lt2 : η < η₂ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hy_grow' : ∀ x ∈ Set.Icc (1 - η) 1, ∀ m : ℕ,
      (1 + ε / 4) ^ m * (y 1 K₀ / 2) ≤ y x (K₀ + 1 + m) ∧
      y x (K₀ + m) ≤ y x (K₀ + 1 + m) ∧
      0 ≤ y x (K₀ + m) := by
    intro x hx m
    have hdist : dist x 1 < η₁ ∧ dist x 1 < η₂ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]
      exact ⟨by linarith [hx.1], by linarith [hx.1]⟩
    have hbase0 : y 1 K₀ / 2 ≤ y x K₀ := by
      have h := hη1 hdist.1; rw [Real.dist_eq, abs_lt] at h; linarith
    have hbase1 : y x K₀ ≤ y x (K₀ + 1) := by
      have h := hη2 hdist.2; rw [Real.dist_eq, abs_lt] at h; linarith
    induction m with
    | zero => simpa using ⟨hbase0.trans hbase1, hbase1, by linarith only [hbase0, hyK0_pos]⟩
    | succ m ih =>
      obtain ⟨hym, hmono, hym0_nn⟩ := ih
      have hym1_pos : 0 < y x (K₀ + 1 + m) := lt_of_lt_of_le (by positivity) hym
      have hk1 : K₁ ≤ K₀ + m := by omega
      obtain ⟨hA_sm, hB_ge, hC_ge, _⟩ := hK₁ (K₀ + m) hk1
      have hAB_ge : 2 + 3 * ε / 2 ≤ A' (K₀ + m) + B' (K₀ + m) * x := by
        have hA' : -(ε / 32) ≤ A' (K₀ + m) := by
          dsimp only [A']; have := neg_abs_le (jacobiA α β (K₀ + m))
          nlinarith only [this, hA_sm, hε, abs_nonneg (jacobiA α β (K₀ + m))]
        have hB' : (1 + ε) * (2 - ε / 32) ≤ B' (K₀ + m) := by
          dsimp only [B']; rw [abs_of_pos (jacobiB_pos hα hβ (K₀ + m))]; nlinarith only [hB_ge, hε]
        have hx_ge : 1 - ε / 32 ≤ x := by linarith only [hx.1, hη_le_eps]
        have hBx1 : (1 + ε) * (2 - ε / 32) * (1 - ε / 32) ≤ B' (K₀ + m) * x :=
          mul_le_mul hB' hx_ge (by linarith only [hε1]) (by nlinarith only [hε, hε1, hB'])
        have hBx2 : 2 - 3 * ε / 32 ≤ (2 - ε / 32) * (1 - ε / 32) := by nlinarith only [sq_nonneg ε]
        have hBx3 : (1 + ε) * (2 - 3 * ε / 32) ≤ (1 + ε) * ((2 - ε / 32) * (1 - ε / 32)) :=
          mul_le_mul_of_nonneg_left hBx2 (by linarith only [hε])
        have hBx4 : 2 + 3 * ε / 2 + ε / 32 ≤ (1 + ε) * (2 - 3 * ε / 32) := by nlinarith only [hε, hε1]
        linarith only [hA', hBx1, hBx3, hBx4]
      have hC'_ge : -1 + 3 * ε / 4 ≤ C' (K₀ + m) := by
        dsimp only [C']; rw [abs_of_neg (jacobiC_neg hα hβ (K₀ + m))]; nlinarith only [hC_ge, hε, hε1]
      have hrec : y x (K₀ + 1 + (m + 1)) =
          (A' (K₀ + m) + B' (K₀ + m) * x) * y x (K₀ + 1 + m) + C' (K₀ + m) * y x (K₀ + m) := by
        have h1 : K₀ + 1 + (m + 1) = (K₀ + m) + 2 := by omega
        have h2 : K₀ + 1 + m = (K₀ + m) + 1 := by omega
        rw [h1, h2]; rfl
      have hstep_ge : (1 + ε / 4) * y x (K₀ + 1 + m) ≤ y x (K₀ + 1 + (m + 1)) := by
        rw [hrec]
        have hC_neg : -1 + 3 * ε / 4 ≤ 0 := by linarith only [hε1]
        have hterm1 : (2 + 3 * ε / 2) * y x (K₀ + 1 + m) ≤
            (A' (K₀ + m) + B' (K₀ + m) * x) * y x (K₀ + 1 + m) :=
          mul_le_mul_of_nonneg_right hAB_ge hym1_pos.le
        have hterm2 : (-1 + 3 * ε / 4) * y x (K₀ + m) ≤ C' (K₀ + m) * y x (K₀ + m) :=
          mul_le_mul_of_nonneg_right hC'_ge hym0_nn
        have hterm3 : (-1 + 3 * ε / 4) * y x (K₀ + 1 + m) ≤ (-1 + 3 * ε / 4) * y x (K₀ + m) := by
          nlinarith only [hC_neg, hmono]
        nlinarith only [hterm1, hterm2, hterm3, hε, hym1_pos]
      refine ⟨?_, ?_, ?_⟩
      · rw [pow_succ']
        calc (1 + ε / 4) * (1 + ε / 4) ^ m * (y 1 K₀ / 2)
            = (1 + ε / 4) * ((1 + ε / 4) ^ m * (y 1 K₀ / 2)) := by ring
          _ ≤ (1 + ε / 4) * y x (K₀ + 1 + m) := mul_le_mul_of_nonneg_left hym (by linarith only [hε])
          _ ≤ y x (K₀ + 1 + (m + 1)) := hstep_ge
      · rw [show K₀ + (m + 1) = K₀ + 1 + m by omega]
        nlinarith only [hstep_ge, hε, hym1_pos]
      · rw [show K₀ + (m + 1) = K₀ + 1 + m by omega]
        exact hym1_pos.le
  -- Find `K₂ ≥ K₀ + 1` where `(1 + ε / 4) ^ (n - (K₀ + 1)) * (y 1 K₀ / 2)` dominates BOTH `2 * |jacobiP|` and `2 * (1 + ε / 8)^n`!
  let mdeg : ℕ := Nat.ceil (expPlus α) + 1
  let ρ : ℝ := (1 + ε / 4) / (1 + ε / 8)
  have hρ_gt1 : 1 < ρ := by dsimp only [ρ]; rw [one_lt_div (by linarith)]; linarith
  have htend := tendsto_pow_const_div_const_pow_of_one_lt mdeg hρ_gt1
  let thresh : ℝ := (y 1 K₀ / 4) / ((1 + ε / 4) ^ (K₀ + 1) * (C_P * (2 : ℝ) ^ mdeg + 1))
  have hthresh_pos : 0 < thresh := by positivity
  obtain ⟨K_lim, hKlim⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hthresh_pos))
  let K : ℕ := max (K₀ + 1) (max K_lim 1)
  -- Lower bound on weight on `[1 - η, 1 - η / 2]`
  let w_min : ℝ := min ((η / 2) ^ α) (η ^ α) * min 1 ((2 : ℝ) ^ β)
  have hwmin_pos : 0 < w_min := by
    dsimp only [w_min]
    exact mul_pos (lt_min (Real.rpow_pos_of_pos (by linarith) α) (Real.rpow_pos_of_pos hη_pos α))
      (lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) β))
  let c₂ : ℝ := (η / 2) * min 1 w_min * ((y 1 K₀ / (4 * (1 + ε / 4) ^ (K₀ + 1))) ^ 2)
  have hc2_pos : 0 < c₂ := by
    dsimp only [c₂]
    have h1 : 0 < min 1 w_min := lt_min zero_lt_one hwmin_pos
    have h2 : 0 < y 1 K₀ / (4 * (1 + ε / 4) ^ (K₀ + 1)) := by positivity
    positivity
  refine ⟨A', B', C', g₀, g₁, a₁, c₂, K, hc2_pos, hrel, hquad, ?_⟩
  intro n hn
  let err : ℝ → ℝ := fun x => recSeq A' B' C' g₀ g₁ a₁ x n - jacobiP α β x n
  have hK0n : K₀ + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hKlimn : K_lim ≤ n := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn
  have hpt_lb : ∀ x ∈ Set.Icc (1 - η) (1 - η / 2),
      (y 1 K₀ / (4 * (1 + ε / 4) ^ (K₀ + 1))) * (1 + ε / 8) ^ n ≤ err x := by
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, hη_le_half], by linarith [hx.2, hη_pos]⟩
    have hxη : x ∈ Set.Icc (1 - η) 1 := ⟨hx.1, by linarith [hx.2, hη_pos]⟩
    have hy_lb : (1 + ε / 4) ^ (n - (K₀ + 1)) * (y 1 K₀ / 2) ≤ y x n := by
      have h := (hy_grow' x hxη (n - (K₀ + 1))).1
      rwa [show K₀ + 1 + (n - (K₀ + 1)) = n by omega] at h
    have hpow_split : (1 + ε / 4) ^ (n - (K₀ + 1)) = (1 + ε / 4) ^ n / (1 + ε / 4) ^ (K₀ + 1) := by
      rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hK0n]
    rw [hpow_split] at hy_lb
    have hP_ub : |jacobiP α β x n| ≤ C_P * (2 : ℝ) ^ mdeg * (n : ℝ) ^ mdeg := by
      have h1 := hP_unif_right x hx01 n
      have h2 : ((n : ℝ) + 1) ^ (expPlus α - 1 / 2) ≤ ((n : ℝ) + 1) ^ (mdeg : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have : expPlus α ≤ (Nat.ceil (expPlus α) : ℝ) := Nat.le_ceil _
        dsimp only [mdeg]; push_cast; linarith
      have h3 : ((n : ℝ) + 1) ^ mdeg ≤ (2 * (n : ℝ)) ^ mdeg := by
        apply pow_le_pow_left₀ (by positivity)
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      rw [Real.rpow_natCast] at h2
      rw [mul_pow] at h3
      calc |jacobiP α β x n| ≤ C_P * ((n : ℝ) + 1) ^ (expPlus α - 1 / 2) := h1
        _ ≤ C_P * ((n : ℝ) + 1) ^ mdeg := mul_le_mul_of_nonneg_left h2 hCP_pos.le
        _ ≤ C_P * ((2 : ℝ) ^ mdeg * (n : ℝ) ^ mdeg) := mul_le_mul_of_nonneg_left h3 hCP_pos.le
        _ = C_P * (2 : ℝ) ^ mdeg * (n : ℝ) ^ mdeg := by ring
    have hdom : C_P * (2 : ℝ) ^ mdeg * (n : ℝ) ^ mdeg ≤
        (y 1 K₀ / (4 * (1 + ε / 4) ^ (K₀ + 1))) * (1 + ε / 4) ^ n := by
      have hlim := hKlim n hKlimn
      have hρ_pow : ρ ^ n = (1 + ε / 4) ^ n / (1 + ε / 8) ^ n := by dsimp only [ρ]; rw [div_pow]
      rw [hρ_pow, div_div_eq_mul_div, div_lt_iff₀ (by positivity)] at hlim
      have hge1 : (1 : ℝ) ≤ (1 + ε / 8) ^ n := one_le_pow₀ (by linarith)
      have hnum : (n : ℝ) ^ mdeg ≤ thresh * (1 + ε / 4) ^ n := by
        have h1 : (n : ℝ) ^ mdeg * (1 + ε / 8) ^ n < thresh * (1 + ε / 4) ^ n := by linarith
        have h2 : (n : ℝ) ^ mdeg ≤ (n : ℝ) ^ mdeg * (1 + ε / 8) ^ n := by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) mdeg]
        linarith
      have hmul : (C_P * (2 : ℝ) ^ mdeg) * thresh ≤ y 1 K₀ / (4 * (1 + ε / 4) ^ (K₀ + 1)) := by
        dsimp only [thresh]
        have hden_pos : 0 < (1 + ε / 4) ^ (K₀ + 1) * (C_P * (2 : ℝ) ^ mdeg + 1) := by positivity
        have h1 : C_P * (2 : ℝ) ^ mdeg ≤ C_P * (2 : ℝ) ^ mdeg + 1 := by linarith
        calc (C_P * (2 : ℝ) ^ mdeg) * ((y 1 K₀ / 4) / ((1 + ε / 4) ^ (K₀ + 1) * (C_P * (2 : ℝ) ^ mdeg + 1)))
            ≤ (C_P * (2 : ℝ) ^ mdeg + 1) * ((y 1 K₀ / 4) / ((1 + ε / 4) ^ (K₀ + 1) * (C_P * (2 : ℝ) ^ mdeg + 1))) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = y 1 K₀ / (4 * (1 + ε / 4) ^ (K₀ + 1)) := by
              have hne1 : (1 + ε / 4) ^ (K₀ + 1) ≠ 0 := by positivity
              have hne2 : C_P * (2 : ℝ) ^ mdeg + 1 ≠ 0 := by positivity
              field_simp
      calc C_P * (2 : ℝ) ^ mdeg * (n : ℝ) ^ mdeg
          ≤ C_P * (2 : ℝ) ^ mdeg * (thresh * (1 + ε / 4) ^ n) := mul_le_mul_of_nonneg_left hnum (by positivity)
        _ = (C_P * (2 : ℝ) ^ mdeg * thresh) * (1 + ε / 4) ^ n := by ring
        _ ≤ (y 1 K₀ / (4 * (1 + ε / 4) ^ (K₀ + 1))) * (1 + ε / 4) ^ n :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
    have hpow_mono : (1 + ε / 8) ^ n ≤ (1 + ε / 4) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have hP_le : jacobiP α β x n ≤ C_P * (2 : ℝ) ^ mdeg * (n : ℝ) ^ mdeg :=
      (le_abs_self _).trans hP_ub
    dsimp only [err]
    have hhalf : (1 + ε / 4) ^ n / (1 + ε / 4) ^ (K₀ + 1) * (y 1 K₀ / 2) =
        2 * ((y 1 K₀ / (4 * (1 + ε / 4) ^ (K₀ + 1))) * (1 + ε / 4) ^ n) := by
      have hne : (1 + ε / 4) ^ (K₀ + 1) ≠ 0 := by positivity
      field_simp; ring
    have hnn : 0 ≤ y 1 K₀ / (4 * (1 + ε / 4) ^ (K₀ + 1)) := by positivity
    nlinarith only [hy_lb, hhalf, hdom, hP_le, hpow_mono, hnn]
  have hcont_err : Continuous err :=
    (cont_recSeq A' B' C' g₀ g₁ a₁ n).sub
      (cont_recSeq (jacobiA α β) (jacobiB α β) (jacobiC α β) 1 ((α + β + 2) / 2) ((α - β) / 2) n)
  have hcont_sq : Continuous (fun x => (err x) ^ 2) := hcont_err.pow 2
  have hsub_le : 1 - η ≤ 1 - η / 2 := by linarith
  have h1mη_ge : (-1 : ℝ) ≤ 1 - η := by linarith [hη_le_half]
  have h1mη2_le : 1 - η / 2 ≤ 1 := by linarith [hη_pos]
  let B₀ : ℝ := y 1 K₀ / (4 * (1 + ε / 4) ^ (K₀ + 1))
  have hB0_pos : 0 < B₀ := by dsimp only [B₀]; positivity
  refine ⟨?_, ?_⟩
  · -- Unweighted L2 lower bound
    calc c₂ * (1 + ε / 8) ^ (2 * n)
        ≤ (η / 2) * (B₀ * (1 + ε / 8) ^ n) ^ 2 := by
          dsimp only [c₂, B₀]
          rw [mul_pow, ← pow_mul, mul_comm n 2]
          have h1 : min 1 w_min ≤ 1 := min_le_left _ _
          have hnn : 0 ≤ (η / 2) * ((y 1 K₀ / (4 * (1 + ε / 4) ^ (K₀ + 1))) ^ 2 * (1 + ε / 8) ^ (2 * n)) := by positivity
          nlinarith
      _ = ∫ _x in (1 - η)..(1 - η / 2), (B₀ * (1 + ε / 8) ^ n) ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ x in (1 - η)..(1 - η / 2), (err x) ^ 2 := by
          apply intervalIntegral.integral_mono_on hsub_le intervalIntegrable_const (hcont_sq.intervalIntegrable _ _)
          intro x hx
          exact pow_le_pow_left₀ (by positivity) (hpt_lb x hx) 2
      _ ≤ ∫ x in (-1 : ℝ)..1, (err x) ^ 2 :=
          intervalIntegral.integral_mono_interval h1mη_ge hsub_le h1mη2_le
            (Filter.Eventually.of_forall (fun x => sq_nonneg (err x))) (hcont_sq.intervalIntegrable _ _)
  · -- Weighted L2 lower bound
    have hIntW := intervalIntegrable_jacobiWeight hα hβ hcont_sq
    have hIntW_sub : IntervalIntegrable (fun x => (err x) ^ 2 * jacobiWeight α β x)
        MeasureTheory.volume (1 - η) (1 - η / 2) :=
      hIntW.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact ⟨h1mη_ge, by linarith⟩)
        (by rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact ⟨by linarith, h1mη2_le⟩))
    have hw_lb : ∀ x ∈ Set.Icc (1 - η) (1 - η / 2), w_min ≤ jacobiWeight α β x := by
      intro x hx
      unfold jacobiWeight
      have h1x_ge : η / 2 ≤ 1 - x := by linarith [hx.2]
      have h1x_le : 1 - x ≤ η := by linarith [hx.1]
      have h1px_ge : 1 ≤ 1 + x := by linarith [hx.1, hη_le_half]
      have h1px_le : 1 + x ≤ 2 := by linarith [hx.2, hη_pos]
      have ha_lb : min ((η / 2) ^ α) (η ^ α) ≤ (1 - x) ^ α := by
        by_cases hα0 : 0 ≤ α
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by linarith) h1x_ge hα0)
        · have hα0' := not_le.mp hα0
          exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith) h1x_le hα0'.le)
      have hb_lb : min 1 ((2 : ℝ) ^ β) ≤ (1 + x) ^ β := by
        by_cases hβ0 : 0 ≤ β
        · calc min 1 ((2 : ℝ) ^ β) ≤ 1 := min_le_left _ _
            _ = (1 : ℝ) ^ β := (Real.one_rpow β).symm
            _ ≤ (1 + x) ^ β := Real.rpow_le_rpow zero_le_one h1px_ge hβ0
        · have hβ0' := not_le.mp hβ0
          exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith) h1px_le hβ0'.le)
      exact mul_le_mul ha_lb hb_lb (lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) β)).le
        (Real.rpow_nonneg (by linarith) α)
    have hnn_ae : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)]
        (fun x => (err x) ^ 2 * jacobiWeight α β x) := by
      change ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)),
        0 ≤ (err x) ^ 2 * jacobiWeight α β x
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      apply Filter.Eventually.of_forall
      intro x hx
      unfold jacobiWeight
      have h1 : 0 ≤ (1 - x) ^ α := Real.rpow_nonneg (by linarith [hx.2]) α
      have h2 : 0 ≤ (1 + x) ^ β := Real.rpow_nonneg (by linarith [hx.1]) β
      positivity
    calc c₂ * (1 + ε / 8) ^ (2 * n)
        ≤ (η / 2) * (w_min * (B₀ * (1 + ε / 8) ^ n) ^ 2) := by
          dsimp only [c₂, B₀]
          rw [mul_pow, ← pow_mul, mul_comm n 2]
          have h1 : min 1 w_min ≤ w_min := min_le_right _ _
          have hnn : 0 ≤ (η / 2) * ((y 1 K₀ / (4 * (1 + ε / 4) ^ (K₀ + 1))) ^ 2 * (1 + ε / 8) ^ (2 * n)) := by positivity
          nlinarith
      _ = ∫ _x in (1 - η)..(1 - η / 2), w_min * (B₀ * (1 + ε / 8) ^ n) ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ x in (1 - η)..(1 - η / 2), (err x) ^ 2 * jacobiWeight α β x := by
          apply intervalIntegral.integral_mono_on hsub_le intervalIntegrable_const hIntW_sub
          intro x hx
          have h1 : (B₀ * (1 + ε / 8) ^ n) ^ 2 ≤ (err x) ^ 2 := pow_le_pow_left₀ (by positivity) (hpt_lb x hx) 2
          have h2 : w_min ≤ jacobiWeight α β x := hw_lb x hx
          rw [mul_comm (err x ^ 2)]
          exact mul_le_mul h2 h1 (by positivity) (le_trans hwmin_pos.le h2)
      _ ≤ ∫ x in (-1 : ℝ)..1, (err x) ^ 2 * jacobiWeight α β x :=
          intervalIntegral.integral_mono_interval h1mη_ge hsub_le h1mη2_le hnn_ae hIntW

end

end OMA.P_mo_121302_c3

open OMA.P_mo_121302_c3

theorem OMA.solution : type_of% @OMA.S_mo_121302_c3.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: General variation-of-parameters identity (adapted from `mo-121302-c2`)
    intro A B C A' B' C' J J' x N hj hj' w r
    let D : ℕ → ℝ := fun k => J' k - J k
    have aux (m : ℕ) (hm : m ≤ N) :
        D (N + 1) = (w m).1 * D (N - m + 1) + (w m).2 * D (N - m) +
          ∑ i ∈ Finset.range m, (w i).1 * r (N - 1 - i) := by
      induction m with
      | zero => simp [w, weights]
      | succ m ih =>
        let k := N - 1 - m
        have hw : w (m + 1) = ((w m).1 * (A k + B k * x) + (w m).2, (w m).1 * C k) := by
          unfold w; rw [weights]
        have hd : D (k + 2) = (A k + B k * x) * D (k + 1) + C k * D k + r k := by
          unfold D r; rw [hj, hj']; ring
        rw [ih (by omega), Finset.sum_range_succ, hw,
          show N - m + 1 = k + 2 by unfold k; omega,
          show N - m = k + 1 by unfold k; omega,
          show N - (m + 1) = k by unfold k; omega, hd]
        change _ = _ + (_ + (w m).1 * r k)
        ring
    simpa only [Nat.sub_self, Nat.zero_add, D] using aux N le_rfl
  · -- Part 2: Global pointwise, unweighted L2, and Jacobi-weighted L2 upper bounds
    intro α β hα hβ
    obtain ⟨C₁, c₁, hC1, hc1, _, hright⟩ := jacobi_right_half_bounds hα hβ
    obtain ⟨C₂, c₂, hC2, hc2, _, hleft⟩ := jacobi_right_half_bounds hβ hα
    let W₁ : ℝ := max 1 ((2 : ℝ) ^ β)
    let W₂ : ℝ := max 1 ((2 : ℝ) ^ α)
    let K_w1 : ℝ := W₁ * C₁ ^ 2 * (1 / (α + 1) + 1 / (expPlus α - α))
    let K_w2 : ℝ := W₂ * C₂ ^ 2 * (1 / (β + 1) + 1 / (expPlus β - β))
    let C : ℝ := max (max C₁ C₂) (K_w1 + K_w2)
    let c : ℝ := min c₁ c₂
    have hC_pos : 0 < C := lt_of_lt_of_le (lt_of_lt_of_le hC1 (le_max_left _ _)) (le_max_left _ _)
    have hc_pos : 0 < c := lt_min hc1 hc2
    refine ⟨C, c, hC_pos, hc_pos, ?_⟩
    intro ε A' B' C' g₀ g₁ a₁ n hε hrel hsmall
    dsimp only
    let err : ℝ → ℝ := fun x => recSeq A' B' C' g₀ g₁ a₁ x n - jacobiP α β x n
    let E : ℝ := C * ε * ((n : ℝ) + 1) ^ (jacobiExp α β + 3 / 2)
    have hsmall1 : ε * ((n : ℝ) + 1) ^ 2 ≤ c₁ := hsmall.trans (min_le_left _ _)
    have hsmall2 : ε * ((n : ℝ) + 1) ^ 2 ≤ c₂ := hsmall.trans (min_le_right _ _)
    obtain ⟨hr_unif, hr_int⟩ := hright ε A' B' C' g₀ g₁ a₁ n hε hrel hsmall1
    have hrel_sw := jacobiRel_swap hrel
    obtain ⟨hl_unif, hl_int⟩ := hleft ε (fun k => -A' k) B' C' g₀ g₁ (-a₁) n hε hrel_sw hsmall2
    have hpt : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |err x| ≤ E := by
      intro x hx
      by_cases hx0 : 0 ≤ x
      · have h1 := hr_unif x ⟨hx0, hx.2⟩
        have hexp : expPlus α + 3 / 2 ≤ jacobiExp α β + 3 / 2 := by
          linarith [expPlus_le_jacobiExp α β]
        have hpow : ((n : ℝ) + 1) ^ (expPlus α + 3 / 2) ≤ ((n : ℝ) + 1) ^ (jacobiExp α β + 3 / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hexp
        have hC1_le : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
        dsimp only [err, E]
        calc |recSeq A' B' C' g₀ g₁ a₁ x n - jacobiP α β x n|
            ≤ C₁ * ε * ((n : ℝ) + 1) ^ (expPlus α + 3 / 2) := h1
          _ ≤ C * ε * ((n : ℝ) + 1) ^ (jacobiExp α β + 3 / 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hC1_le hε) hpow (by positivity) (by positivity)
      · have hx0' := not_le.mp hx0
        have hmx : -x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hx0'], by linarith only [hx.1]⟩
        have h1 := hl_unif (-x) hmx
        have hsymm : |recSeq (fun k => -A' k) B' C' g₀ g₁ (-a₁) (-x) n - jacobiP β α (-x) n| = |err x| := by
          rw [recSeq_neg, jacobiP_neg, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rw [hsymm] at h1
        have hexp : expPlus β + 3 / 2 ≤ jacobiExp α β + 3 / 2 := by
          have : jacobiExp α β = jacobiExp β α := by unfold jacobiExp; rw [max_comm]
          rw [this]; linarith [expPlus_le_jacobiExp β α]
        have hpow : ((n : ℝ) + 1) ^ (expPlus β + 3 / 2) ≤ ((n : ℝ) + 1) ^ (jacobiExp α β + 3 / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hexp
        have hC2_le : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
        dsimp only [E]
        calc |err x| ≤ C₂ * ε * ((n : ℝ) + 1) ^ (expPlus β + 3 / 2) := h1
          _ ≤ C * ε * ((n : ℝ) + 1) ^ (jacobiExp α β + 3 / 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hC2_le hε) hpow (by positivity) (by positivity)
    have hcont_err : Continuous err :=
      (cont_recSeq A' B' C' g₀ g₁ a₁ n).sub
        (cont_recSeq (jacobiA α β) (jacobiB α β) (jacobiC α β) 1 ((α + β + 2) / 2) ((α - β) / 2) n)
    have hunw : (∫ x in (-1 : ℝ)..1, (err x) ^ 2) ≤ 2 * E ^ 2 := by
      have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
      calc ∫ x in (-1 : ℝ)..1, (err x) ^ 2
          ≤ ∫ _x in (-1 : ℝ)..1, E ^ 2 := by
            apply intervalIntegral.integral_mono_on (by norm_num)
              ((hcont_err.pow 2).intervalIntegrable _ _) intervalIntegrable_const
            intro x hx
            change (err x) ^ 2 ≤ E ^ 2
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hpt x hx) 2
        _ = 2 * E ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    -- Weighted L2 split at `0`: `∫_{-1}^1 = ∫_{-1}^0 + ∫_0^1`
    have hIntL := intervalIntegrable_jacobiWeight_left (α := α) hβ (hcont_err.pow 2)
    have hIntR := intervalIntegrable_jacobiWeight_right (β := β) hα (hcont_err.pow 2)
    have hsplit_int : (∫ x in (-1 : ℝ)..1, (err x) ^ 2 * jacobiWeight α β x) =
        (∫ x in (-1 : ℝ)..0, (err x) ^ 2 * jacobiWeight α β x) +
        (∫ x in (0 : ℝ)..1, (err x) ^ 2 * jacobiWeight α β x) :=
      (intervalIntegral.integral_add_adjacent_intervals hIntL hIntR).symm
    have hR_bd := weighted_integral_right_half hα hβ C₁ ε hC1 hε n err hcont_err hr_unif hr_int
    let errL : ℝ → ℝ := fun x => recSeq (fun k => -A' k) B' C' g₀ g₁ (-a₁) x n - jacobiP β α x n
    have hcont_errL : Continuous errL :=
      (cont_recSeq (fun k => -A' k) B' C' g₀ g₁ (-a₁) n).sub
        (cont_recSeq (jacobiA β α) (jacobiB β α) (jacobiC β α) 1 ((β + α + 2) / 2) ((β - α) / 2) n)
    have hL_eq : (∫ x in (-1 : ℝ)..0, (err x) ^ 2 * jacobiWeight α β x) =
        ∫ x in (0 : ℝ)..1, (errL x) ^ 2 * jacobiWeight β α x := by
      have hneg := intervalIntegral.integral_comp_neg (f := fun x => (err x) ^ 2 * jacobiWeight α β x) (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero] at hneg
      rw [← hneg]
      apply intervalIntegral.integral_congr
      intro x _
      have heq1 : (err (-x)) ^ 2 = (errL x) ^ 2 := by
        have h1 : errL x = (-1 : ℝ) ^ n * err (-x) := by
          dsimp only [errL, err]
          have h2 := recSeq_neg A' B' C' g₀ g₁ a₁ (-x) n
          have h3 := jacobiP_neg α β (-x) n
          rw [neg_neg] at h2 h3
          rw [h2, h3]; ring
        rw [h1, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      have heq2 : jacobiWeight α β (-x) = jacobiWeight β α x := by
        unfold jacobiWeight
        rw [show 1 - -x = 1 + x by ring, show 1 + -x = 1 - x by ring, mul_comm]
      dsimp only
      rw [heq1, heq2]
    have hL_bd := weighted_integral_right_half hβ hα C₂ ε hC2 hε n errL hcont_errL hl_unif hl_int
    have hKw1_nn : 0 ≤ K_w1 := by
      dsimp only [K_w1, W₁]
      have h1 : 0 < max 1 ((2 : ℝ) ^ β) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h2 : 0 < expPlus α - α := sub_pos.mpr (expPlus_gt_self α)
      have h3 : 0 < α + 1 := by linarith
      positivity
    have hKw2_nn : 0 ≤ K_w2 := by
      dsimp only [K_w2, W₂]
      have h1 : 0 < max 1 ((2 : ℝ) ^ α) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h2 : 0 < expPlus β - β := sub_pos.mpr (expPlus_gt_self β)
      have h3 : 0 < β + 1 := by linarith
      positivity
    have hKw_le : K_w1 + K_w2 ≤ C := le_max_right _ _
    refine ⟨hpt, hunw, ?_, ?_⟩
    · rw [hsplit_int, hL_eq]
      have hp1 : ((n : ℝ) + 1) ^ (2 * expPlus α + 1 - 2 * α) ≤ ((n : ℝ) + 1) ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (weighted_exp_le_six hα)
      have hp2 : ((n : ℝ) + 1) ^ (2 * expPlus β + 1 - 2 * β) ≤ ((n : ℝ) + 1) ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (weighted_exp_le_six hβ)
      have h1 : (∫ x in (0 : ℝ)..1, (err x) ^ 2 * jacobiWeight α β x) ≤ K_w1 * ε ^ 2 * ((n : ℝ) + 1) ^ 6 :=
        hR_bd.trans (mul_le_mul_of_nonneg_left hp1 (by positivity))
      have h2 : (∫ x in (0 : ℝ)..1, (errL x) ^ 2 * jacobiWeight β α x) ≤ K_w2 * ε ^ 2 * ((n : ℝ) + 1) ^ 6 :=
        hL_bd.trans (mul_le_mul_of_nonneg_left hp2 (by positivity))
      have hnn : 0 ≤ ε ^ 2 * ((n : ℝ) + 1) ^ 6 := by positivity
      calc (∫ x in (0 : ℝ)..1, (errL x) ^ 2 * jacobiWeight β α x) +
            (∫ x in (0 : ℝ)..1, (err x) ^ 2 * jacobiWeight α β x)
          ≤ (K_w1 + K_w2) * (ε ^ 2 * ((n : ℝ) + 1) ^ 6) := by linarith
        _ ≤ C * (ε ^ 2 * ((n : ℝ) + 1) ^ 6) := mul_le_mul_of_nonneg_right hKw_le hnn
        _ = C * ε ^ 2 * ((n : ℝ) + 1) ^ 6 := by ring
    · intro hαh hβh
      rw [hsplit_int, hL_eq]
      have hp1 : ((n : ℝ) + 1) ^ (2 * expPlus α + 1 - 2 * α) ≤ ((n : ℝ) + 1) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (weighted_exp_le_four hαh)
      have hp2 : ((n : ℝ) + 1) ^ (2 * expPlus β + 1 - 2 * β) ≤ ((n : ℝ) + 1) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (weighted_exp_le_four hβh)
      have h1 : (∫ x in (0 : ℝ)..1, (err x) ^ 2 * jacobiWeight α β x) ≤ K_w1 * ε ^ 2 * ((n : ℝ) + 1) ^ 4 :=
        hR_bd.trans (mul_le_mul_of_nonneg_left hp1 (by positivity))
      have h2 : (∫ x in (0 : ℝ)..1, (errL x) ^ 2 * jacobiWeight β α x) ≤ K_w2 * ε ^ 2 * ((n : ℝ) + 1) ^ 4 :=
        hL_bd.trans (mul_le_mul_of_nonneg_left hp2 (by positivity))
      have hnn : 0 ≤ ε ^ 2 * ((n : ℝ) + 1) ^ 4 := by positivity
      calc (∫ x in (0 : ℝ)..1, (errL x) ^ 2 * jacobiWeight β α x) +
            (∫ x in (0 : ℝ)..1, (err x) ^ 2 * jacobiWeight α β x)
          ≤ (K_w1 + K_w2) * (ε ^ 2 * ((n : ℝ) + 1) ^ 4) := by linarith
        _ ≤ C * (ε ^ 2 * ((n : ℝ) + 1) ^ 4) := mul_le_mul_of_nonneg_right hKw_le hnn
        _ = C * ε ^ 2 * ((n : ℝ) + 1) ^ 4 := by ring
  · -- Part 3: Interior bound on `[-1 + δ, 1 - δ]`
    intro α β δ hα hβ hδ0 hδ1
    exact jacobi_interior_bound hα hβ hδ0 hδ1
  · -- Part 4: Lower bounds for all `α, β > -1`
    intro α β hα hβ
    exact jacobi_lower_bounds hα hβ
