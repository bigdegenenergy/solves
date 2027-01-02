import OMAStatements.S_mo_107013_c3

/-!
Proof of `OMA.S_mo_107013_c3.main`.
Reuses the Hermite sign-obstruction method and truncated-path continued-fraction technique
from `mo-107013-c2`, generalizing the uniformizable framework to Motzkin walks and Laplace
continued fractions and proving the general reconstruction theorem, general Jacobi
orthogonality and spectral representation, and generalized Laguerre theory.
-/

open OMA.S_mo_107013_c3 MeasureTheory Filter
open scoped Topology

noncomputable section

namespace OMA.P_mo_107013_c3

/-!  Section 0: Generalized binomial and Gamma helpers -/

lemma gBinom_zero (r : ℝ) : gBinom r 0 = 1 := by
  simp [gBinom]

lemma gBinom_one (r : ℝ) : gBinom r 1 = r := by
  simp [gBinom]

lemma gBinom_pos {α : ℝ} (hα : -1 < α) (n k : ℕ) (hk : k ≤ n) :
    0 < gBinom ((n : ℝ) + α) k := by
  unfold gBinom
  apply div_pos
  · apply Finset.prod_pos
    intro j hj
    rw [Finset.mem_range] at hj
    have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show j + 1 ≤ n by omega)
    linarith
  · positivity

lemma gBinom_mul_Gamma {α : ℝ} (hα : -1 < α) (n k : ℕ) (hk : k ≤ n) :
    gBinom ((n : ℝ) + α) (n - k) * Real.Gamma ((k : ℝ) + α + 1) =
      Real.Gamma ((n : ℝ) + α + 1) / ((n - k).factorial : ℝ) := by
  have hprod : ∀ m : ℕ,
      (∏ j ∈ Finset.range m, (((k + m : ℕ) : ℝ) + α - (j : ℝ))) * Real.Gamma ((k : ℝ) + α + 1) =
        Real.Gamma (((k + m : ℕ) : ℝ) + α + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hrew : (∏ j ∈ Finset.range (m + 1), (((k + (m + 1) : ℕ) : ℝ) + α - (j : ℝ))) =
          (((k + m : ℕ) : ℝ) + α + 1) *
            ∏ j ∈ Finset.range m, (((k + m : ℕ) : ℝ) + α - (j : ℝ)) := by
        rw [Finset.prod_range_succ']
        simp only [Nat.cast_zero, sub_zero, Nat.cast_succ]
        rw [mul_comm]
        congr 1
        · push_cast; ring
        · apply Finset.prod_congr rfl
          intro j _
          push_cast; ring
      rw [hrew, mul_assoc, ih]
      have hg := Real.Gamma_add_one (show (((k + m : ℕ) : ℝ) + α + 1) ≠ 0 by
        linarith [Nat.cast_nonneg (α := ℝ) (k + m)])
      rw [show (((k + (m + 1) : ℕ) : ℝ) + α + 1) = (((k + m : ℕ) : ℝ) + α + 1) + 1 by
        push_cast; ring, hg]
  have hm := hprod (n - k)
  rw [Nat.add_sub_of_le hk] at hm
  unfold gBinom
  rw [div_mul_eq_mul_div, hm]

lemma gBinom_eq_Gamma_div {α : ℝ} (hα : -1 < α) (n k : ℕ) (hk : k ≤ n) :
    gBinom ((n : ℝ) + α) (n - k) =
      Real.Gamma ((n : ℝ) + α + 1) / (((n - k).factorial : ℝ) * Real.Gamma ((k : ℝ) + α + 1)) := by
  have hg : Real.Gamma ((k : ℝ) + α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hg)]
  have h := gBinom_mul_Gamma hα n k hk
  field_simp at h ⊢
  linarith

lemma gBinom_eq_Ring_choose (r : ℝ) (k : ℕ) : gBinom r k = Ring.choose r k := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose (R := ℝ) r k
  have hdesc : ∀ m : ℕ, (descPochhammer ℤ m).smeval r =
      ∏ j ∈ Finset.range m, (r - (j : ℝ)) := by
    intro m
    induction m with
    | zero => simp [descPochhammer]
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
      simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
  rw [hdesc, nsmul_eq_mul] at h
  unfold gBinom
  rw [h]
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

lemma gBinom_self_succ {α : ℝ} (hα : -1 < α) (n : ℕ) :
    gBinom ((n + 1 : ℝ) + α) (n + 1) =
      gBinom ((n : ℝ) + α) n * (((n : ℝ) + α + 1) / ((n : ℝ) + 1)) := by
  have h1 := gBinom_eq_Gamma_div hα (n + 1) 0 (Nat.zero_le _)
  have h0 := gBinom_eq_Gamma_div hα n 0 (Nat.zero_le _)
  simp only [Nat.sub_zero, Nat.cast_zero, zero_add] at h1 h0
  rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring] at h1
  rw [h1, h0, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hg := Real.Gamma_add_one (show (n : ℝ) + α + 1 ≠ 0 by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [show (n : ℝ) + 1 + α + 1 = ((n : ℝ) + α + 1) + 1 by ring, hg]
  have hga : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

lemma gBinom_le_two_pow {α : ℝ} (hα : -1 < α) (n k : ℕ) (hk : k ≤ n) :
    gBinom ((n : ℝ) + α) k ≤ (2 : ℝ) ^ (n + Nat.ceil (max 0 α)) := by
  let A : ℕ := Nat.ceil (max 0 α)
  have hαA : α ≤ (A : ℝ) := (le_max_right 0 α).trans (Nat.le_ceil _)
  have hprod_le : (∏ j ∈ Finset.range k, ((n : ℝ) + α - (j : ℝ))) ≤
      ∏ j ∈ Finset.range k, (((n + A : ℕ) : ℝ) - (j : ℝ)) := by
    apply Finset.prod_le_prod
    · intro j hj
      rw [Finset.mem_range] at hj
      have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show j + 1 ≤ n by omega)
      linarith
    · intro j _
      push_cast; linarith
  have hdesc : ∀ k ≤ n + A, (∏ j ∈ Finset.range k, (((n + A : ℕ) : ℝ) - (j : ℝ))) =
      (((n + A).descFactorial k : ℕ) : ℝ) := by
    intro k hkA
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul,
        ih (by omega), Nat.cast_sub (by omega)]
      ring
  have hdiv : gBinom ((n : ℝ) + α) k ≤ (((n + A).choose k : ℕ) : ℝ) := by
    unfold gBinom
    have hch : (((n + A).choose k : ℕ) : ℝ) * (k.factorial : ℝ) =
        (((n + A).descFactorial k : ℕ) : ℝ) := by
      have hnat : (n + A).choose k * k.factorial = (n + A).descFactorial k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast hnat
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), hch, ← hdesc k (by omega)]
    exact hprod_le
  have htwo : ((n + A).choose k : ℝ) ≤ (2 : ℝ) ^ (n + A) := by
    have hle : (n + A).choose k ≤ 2 ^ (n + A) := by
      calc (n + A).choose k
          ≤ ∑ j ∈ Finset.range (n + A + 1), (n + A).choose j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (by omega))
        _ = 2 ^ (n + A) := Nat.sum_range_choose (n + A)
    exact_mod_cast hle
  exact hdiv.trans htwo

lemma piCoeff_pos {lam mu : ℕ → ℝ} (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1))
    (n : ℕ) : 0 < piCoeff lam mu n := by
  induction n with
  | zero => simp [piCoeff]
  | succ n ih =>
    rw [piCoeff]
    exact mul_pos ih (div_pos (hlam n) (hmu n))

lemma piCoeff_balance {lam mu : ℕ → ℝ} (hmu : ∀ n, 0 < mu (n + 1)) (n : ℕ) :
    piCoeff lam mu n * lam n = piCoeff lam mu (n + 1) * mu (n + 1) := by
  rw [piCoeff, mul_assoc, div_mul_cancel₀ _ (hmu n).ne']

/-!  Section 1: General Reconstruction Theorem -/

def polyOfTTR (a b c : ℕ → ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => (Polynomial.X - Polynomial.C (b 0)) * Polynomial.C (a 0)⁻¹
  | n + 2 =>
    ((Polynomial.X - Polynomial.C (b (n + 1))) * polyOfTTR a b c (n + 1) -
      Polynomial.C (c (n + 1)) * polyOfTTR a b c n) * Polynomial.C (a (n + 1))⁻¹

lemma polyOfTTR_eval {P : ℕ → ℝ → ℝ} {a b c : ℕ → ℝ} (hT : ThreeTermRec P a b c)
    (n : ℕ) (y : ℝ) : (polyOfTTR a b c n).eval y = P n y := by
  obtain ⟨h0, hc0, ha, _, hrec⟩ := hT
  induction n using Nat.twoStepInduction with
  | zero => simp [polyOfTTR, h0]
  | one =>
    have r := hrec 0 y
    rw [h0, hc0] at r
    simp only [polyOfTTR, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_mul, add_zero] at r ⊢
    have ha0 := ha 0
    field_simp
    linarith
  | more n ih0 ih1 =>
    have r := hrec (n + 1) y
    simp only [Nat.add_sub_cancel] at r
    simp only [polyOfTTR, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih0, ih1]
    have han := ha (n + 1)
    field_simp
    linarith

lemma polyOfTTR_natDegree {a b c : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (n : ℕ) :
    (polyOfTTR a b c n).natDegree = n ∧ polyOfTTR a b c n ≠ 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [polyOfTTR]
  | one =>
    have h1 : Polynomial.X - Polynomial.C (b 0) ≠ 0 := Polynomial.X_sub_C_ne_zero (b 0)
    have h2 : Polynomial.C (a 0)⁻¹ ≠ 0 := Polynomial.C_ne_zero.mpr (inv_ne_zero (ha 0))
    refine ⟨?_, mul_ne_zero h1 h2⟩
    rw [polyOfTTR, Polynomial.natDegree_mul h1 h2, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_C, add_zero]
  | more n ih0 ih1 =>
    have hX : Polynomial.X - Polynomial.C (b (n + 1)) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero (b (n + 1))
    have hA : (Polynomial.X - Polynomial.C (b (n + 1))) * polyOfTTR a b c (n + 1) ≠ 0 :=
      mul_ne_zero hX ih1.2
    have hdA : ((Polynomial.X - Polynomial.C (b (n + 1))) *
        polyOfTTR a b c (n + 1)).natDegree = n + 2 := by
      rw [Polynomial.natDegree_mul hX ih1.2, Polynomial.natDegree_X_sub_C, ih1.1]
      omega
    have hdB : (Polynomial.C (c (n + 1)) * polyOfTTR a b c n).natDegree < n + 2 := by
      calc (Polynomial.C (c (n + 1)) * polyOfTTR a b c n).natDegree
          ≤ (Polynomial.C (c (n + 1))).natDegree + (polyOfTTR a b c n).natDegree :=
            Polynomial.natDegree_mul_le
        _ = 0 + n := by rw [Polynomial.natDegree_C, ih0.1]
        _ < n + 2 := by omega
    have hdSub : ((Polynomial.X - Polynomial.C (b (n + 1))) * polyOfTTR a b c (n + 1) -
        Polynomial.C (c (n + 1)) * polyOfTTR a b c n).natDegree = n + 2 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (hdA.symm ▸ hdB), hdA]
    have hSub : (Polynomial.X - Polynomial.C (b (n + 1))) * polyOfTTR a b c (n + 1) -
        Polynomial.C (c (n + 1)) * polyOfTTR a b c n ≠ 0 := by
      intro hzero
      rw [hzero, Polynomial.natDegree_zero] at hdSub
      omega
    have hC : Polynomial.C (a (n + 1))⁻¹ ≠ 0 :=
      Polynomial.C_ne_zero.mpr (inv_ne_zero (ha (n + 1)))
    refine ⟨?_, mul_ne_zero hSub hC⟩
    rw [polyOfTTR, Polynomial.natDegree_mul hSub hC, hdSub, Polynomial.natDegree_C, add_zero]

lemma km_eval_zero {Q : ℕ → ℝ → ℝ} {lam mu : ℕ → ℝ} (hKM : KM Q lam mu) (n : ℕ) :
    Q n 0 = 1 := by
  obtain ⟨h0, hmu0, hlam, _, hrec⟩ := hKM
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [h0]
    | succ n =>
      have r := hrec n 0
      have h1 : Q n 0 = 1 := ih n (by omega)
      have h2 : mu n * Q (n - 1) 0 = mu n := by
        cases n with
        | zero => simp [hmu0]
        | succ m =>
          simp only [Nat.add_sub_cancel]
          rw [ih m (by omega), mul_one]
      rw [h1, h2] at r
      have h3 : lam n * Q (n + 1) 0 = lam n := by linarith
      exact mul_left_cancel₀ (hlam n).ne' (by linarith)

lemma part1_unique {P : ℕ → ℝ → ℝ} {a b c : ℕ → ℝ} (hT : ThreeTermRec P a b c)
    {a₀ s : ℝ} (hs : s ≠ 0) {scale lam mu : ℕ → ℝ}
    (hKM : KM (fun n x => scale n * P n (a₀ - s * x)) lam mu) :
    ∀ n, P n a₀ ≠ 0 ∧
      scale n = 1 / P n a₀ ∧
      lam n = a n * P (n + 1) a₀ / (s * P n a₀) ∧
      mu n = c n * P (n - 1) a₀ / (s * P n a₀) ∧
      piCoeff lam mu n = (P n a₀) ^ 2 * ∏ k ∈ Finset.range n, (a k / c (k + 1)) := by
  obtain ⟨hP0, hc0, ha, hac, hTrec⟩ := hT
  have hQ0 : ∀ k, scale k * P k a₀ = 1 := by
    intro k
    have h := km_eval_zero hKM k
    simpa using h
  have hPa : ∀ k, P k a₀ ≠ 0 := fun k h => by
    have := hQ0 k; rw [h, mul_zero] at this; exact zero_ne_one this
  have hscale : ∀ k, scale k = 1 / P k a₀ := fun k => by
    have := hQ0 k; field_simp [hPa k]; linarith
  have hscale_ne : ∀ k, scale k ≠ 0 := fun k => by
    rw [hscale k]; exact one_div_ne_zero (hPa k)
  let Qpoly : ℕ → Polynomial ℝ := fun k =>
    Polynomial.C (scale k) *
      (polyOfTTR a b c k).comp (Polynomial.C a₀ - Polynomial.C s * Polynomial.X)
  have hQeval : ∀ k x, (Qpoly k).eval x = scale k * P k (a₀ - s * x) := by
    intro k x
    simp [Qpoly, Polynomial.eval_comp, polyOfTTR_eval ⟨hP0, hc0, ha, hac, hTrec⟩]
  have hlin_deg : (Polynomial.C a₀ - Polynomial.C s * Polynomial.X).natDegree = 1 := by
    have h1 : Polynomial.C a₀ - Polynomial.C s * Polynomial.X =
        Polynomial.C (-s) * Polynomial.X + Polynomial.C a₀ := by
      simp [Polynomial.C_neg]; ring
    rw [h1]
    have hcx : (Polynomial.C (-s) * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X (-s) (neg_ne_zero.mpr hs)
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C, hcx]; omega), hcx]
  have hQdeg : ∀ k, (Qpoly k).natDegree = k ∧ Qpoly k ≠ 0 := by
    intro k
    have hpk := polyOfTTR_natDegree (b := b) (c := c) ha k
    have hcomp_deg : ((polyOfTTR a b c k).comp
        (Polynomial.C a₀ - Polynomial.C s * Polynomial.X)).natDegree = k := by
      rw [Polynomial.natDegree_comp, hpk.1, hlin_deg, mul_one]
    have hcomp_ne : (polyOfTTR a b c k).comp
        (Polynomial.C a₀ - Polynomial.C s * Polynomial.X) ≠ 0 := by
      intro hz
      cases k with
      | zero =>
        have := congrArg (Polynomial.eval 0) hz
        simp [polyOfTTR] at this
      | succ k =>
        rw [hz, Polynomial.natDegree_zero] at hcomp_deg
        omega
    have hCs : Polynomial.C (scale k) ≠ 0 := Polynomial.C_ne_zero.mpr (hscale_ne k)
    refine ⟨?_, mul_ne_zero hCs hcomp_ne⟩
    rw [Polynomial.natDegree_mul hCs hcomp_ne, Polynomial.natDegree_C, zero_add, hcomp_deg]
  have hrates : ∀ n,
      lam n = a n * P (n + 1) a₀ / (s * P n a₀) ∧
      mu n = c n * P (n - 1) a₀ / (s * P n a₀) := by
    intro n
    let lam' := a n * P (n + 1) a₀ / (s * P n a₀)
    let mu' := c n * P (n - 1) a₀ / (s * P n a₀)
    have hdiff_eval : ∀ x,
        (lam n - lam') * (scale (n + 1) * P (n + 1) (a₀ - s * x) - scale n * P n (a₀ - s * x)) +
        (mu n - mu') * (scale (n - 1) * P (n - 1) (a₀ - s * x) - scale n * P n (a₀ - s * x)) = 0 := by
      intro x
      have rKM := hKM.2.2.2.2 n x
      have r1 := hTrec n (a₀ - s * x)
      have r2 := hTrec n a₀
      have hpa := hPa n
      have hpa1 := hPa (n + 1)
      have hpa0 := hPa (n - 1)
      have hs1 := hscale (n + 1)
      have hs0 := hscale n
      have hsm := hscale (n - 1)
      dsimp only [lam', mu'] at rKM ⊢
      rw [hs1, hs0, hsm] at rKM ⊢
      have heq : lam' * (1 / P (n + 1) a₀ * P (n + 1) (a₀ - s * x) - 1 / P n a₀ * P n (a₀ - s * x)) +
          mu' * (1 / P (n - 1) a₀ * P (n - 1) (a₀ - s * x) - 1 / P n a₀ * P n (a₀ - s * x)) =
          -x * (1 / P n a₀ * P n (a₀ - s * x)) := by
        dsimp only [lam', mu']
        field_simp
        linear_combination -P n a₀ * r1 + P n (a₀ - s * x) * r2
      dsimp only [lam', mu'] at heq
      linear_combination rKM - heq
    let R : Polynomial ℝ :=
      Polynomial.C (lam n - lam') * (Qpoly (n + 1) - Qpoly n) +
      Polynomial.C (mu n - mu') * (Qpoly (n - 1) - Qpoly n)
    have hR0 : R = 0 := by
      apply Polynomial.zero_of_eval_zero
      intro x
      simpa [R, hQeval] using hdiff_eval x
    have hcoeff_top : R.coeff (n + 1) = (lam n - lam') * (Qpoly (n + 1)).leadingCoeff := by
      have hlt1 : (Qpoly n).natDegree < n + 1 := by rw [(hQdeg n).1]; omega
      have hlt2 : (Qpoly (n - 1)).natDegree < n + 1 := by rw [(hQdeg (n - 1)).1]; omega
      simp only [R, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt1,
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt2, sub_zero, sub_self, mul_zero, add_zero,
        Polynomial.leadingCoeff, (hQdeg (n + 1)).1]
    rw [hR0, Polynomial.coeff_zero] at hcoeff_top
    have hlc1 : (Qpoly (n + 1)).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (hQdeg (n + 1)).2
    have hlam_eq : lam n = lam' := sub_eq_zero.mp ((mul_eq_zero.mp hcoeff_top.symm).resolve_right hlc1)
    refine ⟨hlam_eq, ?_⟩
    cases n with
    | zero =>
      rw [hKM.2.1, hc0, zero_mul, zero_div]
    | succ m =>
      have hR1 : Polynomial.C (mu (m + 1) - mu') * (Qpoly m - Qpoly (m + 1)) = 0 := by
        simpa [R, hlam_eq] using hR0
      have hcoeff_m : (Polynomial.C (mu (m + 1) - mu') * (Qpoly m - Qpoly (m + 1))).coeff (m + 1) =
          -(mu (m + 1) - mu') * (Qpoly (m + 1)).leadingCoeff := by
        have hlt : (Qpoly m).natDegree < m + 1 := by rw [(hQdeg m).1]; omega
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_sub,
          Polynomial.leadingCoeff, (hQdeg (m + 1)).1]
        ring
      rw [hR1, Polynomial.coeff_zero] at hcoeff_m
      have hlc : (Qpoly (m + 1)).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (hQdeg (m + 1)).2
      have hsub : -(mu (m + 1) - mu') = 0 := (mul_eq_zero.mp hcoeff_m.symm).resolve_right hlc
      linarith
  have hpi : ∀ n, piCoeff lam mu n = (P n a₀) ^ 2 * ∏ k ∈ Finset.range n, (a k / c (k + 1)) := by
    intro n
    induction n with
    | zero => simp [piCoeff, hP0]
    | succ n ih =>
      rw [piCoeff, ih, Finset.prod_range_succ, (hrates n).1, (hrates (n + 1)).2]
      simp only [Nat.add_sub_cancel]
      have hpa := hPa n
      have hpa1 := hPa (n + 1)
      have hc1 : c (n + 1) ≠ 0 := by
        intro hz
        have := hac n
        rw [hz, mul_zero] at this
        exact lt_irrefl 0 this
      field_simp
  intro n
  exact ⟨hPa n, hscale n, (hrates n).1, (hrates n).2, hpi n⟩

lemma part1 :
    ∀ (P : ℕ → ℝ → ℝ) (a b c : ℕ → ℝ), ThreeTermRec P a b c →
      ∀ (a₀ s : ℝ), s ≠ 0 →
        ((∃ (scale lam mu : ℕ → ℝ), KM (fun n x => scale n * P n (a₀ - s * x)) lam mu) ↔
          (∀ n, P n a₀ ≠ 0 ∧ 0 < a n * P (n + 1) a₀ / (s * P n a₀))) ∧
        (∀ (scale lam mu : ℕ → ℝ), KM (fun n x => scale n * P n (a₀ - s * x)) lam mu →
          ∀ n, P n a₀ ≠ 0 ∧
            scale n = 1 / P n a₀ ∧
            lam n = a n * P (n + 1) a₀ / (s * P n a₀) ∧
            mu n = c n * P (n - 1) a₀ / (s * P n a₀) ∧
            piCoeff lam mu n = (P n a₀) ^ 2 * ∏ k ∈ Finset.range n, (a k / c (k + 1))) := by
  intro P a b c hT a₀ s hs
  refine ⟨⟨?_, ?_⟩, fun scale lam mu hKM => part1_unique hT hs hKM⟩
  · rintro ⟨scale, lam, mu, hKM⟩ n
    have hu := part1_unique hT hs hKM n
    exact ⟨hu.1, hu.2.2.1 ▸ hKM.2.2.1 n⟩
  · intro hcond
    obtain ⟨hP0, hc0, ha, hac, hTrec⟩ := hT
    refine ⟨fun n => 1 / P n a₀,
      fun n => a n * P (n + 1) a₀ / (s * P n a₀),
      fun n => c n * P (n - 1) a₀ / (s * P n a₀), ?_⟩
    refine ⟨?_, ?_, fun n => (hcond n).2, ?_, ?_⟩
    · funext x; simp [hP0]
    · simp [hc0]
    · intro n
      have hprod : (a n * P (n + 1) a₀ / (s * P n a₀)) *
          (c (n + 1) * P n a₀ / (s * P (n + 1) a₀)) = a n * c (n + 1) / s ^ 2 := by
        have h1 := (hcond n).1
        have h2 := (hcond (n + 1)).1
        field_simp
      have hpos : 0 < a n * c (n + 1) / s ^ 2 := div_pos (hac n) (sq_pos_of_ne_zero hs)
      rw [← hprod] at hpos
      have hmu := pos_of_mul_pos_right hpos (hcond n).2.le
      simpa [Nat.add_sub_cancel] using hmu
    · intro n x
      have h1 := (hcond n).1
      have h2 := (hcond (n + 1)).1
      have h3 := (hcond (n - 1)).1
      have r1 := hTrec n (a₀ - s * x)
      have r2 := hTrec n a₀
      field_simp
      linear_combination -P n a₀ * r1 + P n (a₀ - s * x) * r2

/-!  Section 2: General Uniformizable Four-Way Bridge -/

section Uniformizable
variable {lam mu : ℕ → ℝ} {M : ℝ}

lemma mu_nonneg (hmu0 : mu 0 = 0) (hmu : ∀ n, 0 < mu (n + 1)) (n : ℕ) : 0 ≤ mu n := by
  cases n with
  | zero => exact hmu0.ge
  | succ n => exact (hmu n).le

lemma stay_nonneg (hM : 0 < M) (hbdd : ∀ n, lam n + mu n ≤ M) (n : ℕ) : 0 ≤ 1 - (lam n + mu n) / M := by
  rw [sub_nonneg, div_le_one hM]
  exact hbdd n

lemma walk_nonneg (hmu0 : mu 0 = 0) (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1))
    (hM : 0 < M) (hbdd : ∀ n, lam n + mu n ≤ M) (k m n : ℕ) : 0 ≤ walk lam mu M k m n := by
  induction k generalizing m with
  | zero => rw [walk]; split <;> norm_num
  | succ k ih =>
    rw [walk]
    exact add_nonneg
      (add_nonneg (mul_nonneg (div_nonneg (hlam m).le hM.le) (ih _))
        (mul_nonneg (stay_nonneg hM hbdd m) (ih _)))
      (mul_nonneg (div_nonneg (mu_nonneg hmu0 hmu m) hM.le) (ih _))

lemma walk_hasSum_one (hM : 0 < M) (k m : ℕ) : HasSum (walk lam mu M k m) 1 := by
  induction k generalizing m with
  | zero =>
    rw [show walk lam mu M 0 m = fun n => if n = m then (1 : ℝ) else 0 by
      funext n; simp only [walk, eq_comm (a := m) (b := n)]]
    exact hasSum_ite_eq m (1 : ℝ)
  | succ k ih =>
    have h := (((ih (m + 1)).mul_left (lam m / M)).add
      ((ih m).mul_left (1 - (lam m + mu m) / M))).add
      ((ih (m - 1)).mul_left (mu m / M))
    have hsum : lam m / M * 1 + (1 - (lam m + mu m) / M) * 1 + mu m / M * 1 = 1 := by
      field_simp [hM.ne']; ring
    rw [hsum] at h
    exact h

lemma walk_le_one (hmu0 : mu 0 = 0) (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1))
    (hM : 0 < M) (hbdd : ∀ n, lam n + mu n ≤ M) (k m n : ℕ) : walk lam mu M k m n ≤ 1 := by
  have h := (walk_hasSum_one (lam := lam) (mu := mu) hM k m).tsum_eq
  rw [← h]
  exact (walk_hasSum_one (lam := lam) (mu := mu) hM k m).summable.le_tsum n
    (fun j _ => walk_nonneg hmu0 hlam hmu hM hbdd k m j)

lemma walk_reversibility (hmu0 : mu 0 = 0) (hmu : ∀ n, 0 < mu (n + 1)) (hM : 0 < M) (k m n : ℕ) :
    piCoeff lam mu m * walk lam mu M k m n = piCoeff lam mu n * walk lam mu M k n m := by
  induction k generalizing m n with
  | zero =>
    rw [walk, walk]
    by_cases h : m = n
    · subst h; simp
    · simp [h, Ne.symm h]
  | succ k ih =>
    have hstep : ∀ a b, walk lam mu M (k + 1) a b =
        walk lam mu M k a (b + 1) * (mu (b + 1) / M) +
        walk lam mu M k a b * (1 - (lam b + mu b) / M) +
        (if b = 0 then 0 else walk lam mu M k a (b - 1) * (lam (b - 1) / M)) := by
      intro a b
      clear m n ih
      induction k generalizing a with
      | zero =>
        rw [walk]
        simp only [walk]
        cases b with
        | zero =>
          by_cases h0 : a = 0
          · subst h0; simp [hmu0]
          · by_cases h1 : a = 1
            · subst h1; simp
            · simp [h0, h1, show a + 1 ≠ 0 by omega, show a - 1 ≠ 0 by omega]
        | succ b =>
          by_cases h1 : a = b + 2
          · rw [h1]; simp [show b + 2 ≠ b + 1 by omega]
          · by_cases h2 : a = b + 1
            · rw [h2]; simp
            · by_cases h3 : a = b
              · rw [h3]; simp [show b ≠ b + 1 by omega, show b ≠ b + 2 by omega,
                  show b - 1 ≠ b + 1 by omega]
              · simp [h1, h2, h3, show a + 1 ≠ b + 1 by omega, show a - 1 ≠ b + 1 by omega]
      | succ k ihk =>
        conv_lhs => rw [walk, ihk (a + 1), ihk a, ihk (a - 1)]
        cases b with
        | zero =>
          simp only [↓reduceIte, add_zero, hmu0, zero_div, zero_mul]
          have hw1 : walk lam mu M (k + 1) a 1 =
              (lam a / M) * walk lam mu M k (a + 1) 1 +
              (1 - (lam a + mu a) / M) * walk lam mu M k a 1 +
              (mu a / M) * walk lam mu M k (a - 1) 1 := rfl
          have hw0 : walk lam mu M (k + 1) a 0 =
              (lam a / M) * walk lam mu M k (a + 1) 0 +
              (1 - (lam a + mu a) / M) * walk lam mu M k a 0 +
              (mu a / M) * walk lam mu M k (a - 1) 0 := rfl
          rw [hw1, hw0]
          ring
        | succ b =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hw2 : walk lam mu M (k + 1) a (b + 2) =
              (lam a / M) * walk lam mu M k (a + 1) (b + 2) +
              (1 - (lam a + mu a) / M) * walk lam mu M k a (b + 2) +
              (mu a / M) * walk lam mu M k (a - 1) (b + 2) := rfl
          have hw1 : walk lam mu M (k + 1) a (b + 1) =
              (lam a / M) * walk lam mu M k (a + 1) (b + 1) +
              (1 - (lam a + mu a) / M) * walk lam mu M k a (b + 1) +
              (mu a / M) * walk lam mu M k (a - 1) (b + 1) := rfl
          have hw0 : walk lam mu M (k + 1) a b =
              (lam a / M) * walk lam mu M k (a + 1) b +
              (1 - (lam a + mu a) / M) * walk lam mu M k a b +
              (mu a / M) * walk lam mu M k (a - 1) b := rfl
          rw [hw2, hw1, hw0]
          ring
    rw [walk, hstep n m]
    have h1 := ih (m + 1) n
    have h2 := ih m n
    have h3 := ih (m - 1) n
    have hb1 := piCoeff_balance (lam := lam) hmu m
    cases m with
    | zero =>
      simp only [hmu0, zero_div, zero_mul, add_zero, ↓reduceIte]
      have hbal : piCoeff lam mu 0 * (lam 0 / M) = piCoeff lam mu 1 * (mu 1 / M) := by
        rw [← mul_div_assoc, ← mul_div_assoc, hb1]
      linear_combination (mu 1 / M) * h1 + (1 - lam 0 / M) * h2 +
        walk lam mu M k 1 n * hbal
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      simp only [Nat.add_sub_cancel] at h3
      have hb0 := piCoeff_balance (lam := lam) hmu m
      have hbal1 : piCoeff lam mu (m + 1) * (lam (m + 1) / M) =
          piCoeff lam mu (m + 2) * (mu (m + 2) / M) := by
        rw [← mul_div_assoc, ← mul_div_assoc, hb1]
      have hbal0 : piCoeff lam mu (m + 1) * (mu (m + 1) / M) =
          piCoeff lam mu m * (lam m / M) := by
        rw [← mul_div_assoc, ← mul_div_assoc, hb0]
      linear_combination (mu (m + 2) / M) * h1 + (1 - (lam (m + 1) + mu (m + 1)) / M) * h2 +
        (lam m / M) * h3 + walk lam mu M k (m + 2) n * hbal1 +
        walk lam mu M k m n * hbal0

lemma walk_chapman (j l m n : ℕ) :
    HasSum (fun i => walk lam mu M j m i * walk lam mu M l i n)
      (walk lam mu M (j + l) m n) := by
  induction j generalizing m with
  | zero =>
    rw [zero_add]
    convert! hasSum_ite_eq m (walk lam mu M l m n) using 1
    funext i
    by_cases h : i = m
    · subst h; simp [walk]
    · simp [walk, h, Ne.symm h]
  | succ j ih =>
    rw [Nat.succ_add, walk]
    have h := (((ih (m + 1)).mul_left (lam m / M)).add
      ((ih m).mul_left (1 - (lam m + mu m) / M))).add
      ((ih (m - 1)).mul_left (mu m / M))
    convert! h using 1
    funext i
    rw [walk]
    ring

def poisU (M t : ℝ) (k : ℕ) : ℝ := Real.exp (-(M * t)) * ((M * t) ^ k / (k.factorial : ℝ))

lemma expSumU (x : ℝ) : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma poisU_hasSum_one (M t : ℝ) : HasSum (poisU M t) 1 := by
  have h := (expSumU (M * t)).mul_left (Real.exp (-(M * t)))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

lemma poisU_nonneg (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ poisU M t k := by
  unfold poisU
  have : 0 ≤ M * t := mul_nonneg hM.le ht
  positivity

lemma transition_nonneg (hmu0 : mu 0 = 0) (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1))
    (hM : 0 < M) (hbdd : ∀ n, lam n + mu n ≤ M) {t : ℝ} (ht : 0 ≤ t) (m n : ℕ) :
    0 ≤ transition lam mu M t m n :=
  tsum_nonneg fun k => mul_nonneg (poisU_nonneg hM ht k) (walk_nonneg hmu0 hlam hmu hM hbdd k m n)

lemma transition_hasSum_one (hmu0 : mu 0 = 0) (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1))
    (hM : 0 < M) (hbdd : ∀ n, lam n + mu n ≤ M) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    HasSum (transition lam mu M t m) 1 := by
  let f := fun k n => poisU M t k * walk lam mu M k m n
  have hs (k : ℕ) : HasSum (f k) (poisU M t k) := by
    simpa only [mul_one] using (walk_hasSum_one hM k m).mul_left (poisU M t k)
  have h : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (poisU_nonneg hM ht p.1)
      (walk_nonneg hmu0 hlam hmu hM hbdd p.1 m p.2))).mpr ⟨fun k => (hs k).summable, ?_⟩
    change Summable (fun k => ∑' n, f k n)
    simp_rw [fun k => (hs k).tsum_eq]
    exact (poisU_hasSum_one M t).summable
  have hx : (∑' n, ∑' k, f k n) = 1 := by
    rw [Summable.tsum_comm h]
    simp_rw [fun k => (hs k).tsum_eq]
    exact (poisU_hasSum_one M t).tsum_eq
  rw [← hx]
  exact h.prod_symm.prod.hasSum

lemma transition_zero (m n : ℕ) :
    transition lam mu M 0 m n = if m = n then 1 else 0 := by
  unfold transition
  have h : (fun k : ℕ => Real.exp (-(M * 0)) * ((M * 0) ^ k / (k.factorial : ℝ)) *
      walk lam mu M k m n) = fun k => if k = 0 then (if m = n then 1 else 0) else 0 := by
    funext k
    cases k with
    | zero => simp [walk]
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  rw [h, tsum_ite_eq]

lemma transition_reversibility (hmu0 : mu 0 = 0) (hmu : ∀ n, 0 < mu (n + 1)) (hM : 0 < M)
    (t : ℝ) (m n : ℕ) :
    piCoeff lam mu m * transition lam mu M t m n =
      piCoeff lam mu n * transition lam mu M t n m := by
  unfold transition
  rw [← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro k
  have h := walk_reversibility (lam := lam) hmu0 hmu hM k m n
  linear_combination (Real.exp (-(M * t)) * ((M * t) ^ k / (k.factorial : ℝ))) * h

lemma transition_chapman (hmu0 : mu 0 = 0) (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1))
    (hM : 0 < M) (hbdd : ∀ n, lam n + mu n ≤ M) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (m n : ℕ) :
    HasSum (fun i => transition lam mu M s m i * transition lam mu M t i n)
      (transition lam mu M (s + t) m n) := by
  have hwalk_summ (u : ℝ) (hu : 0 ≤ u) (a b : ℕ) :
      Summable (fun k => poisU M u k * walk lam mu M k a b) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (poisU_nonneg hM hu k) (walk_nonneg hmu0 hlam hmu hM hbdd k a b))
      (fun k => mul_le_of_le_one_right (poisU_nonneg hM hu k) (walk_le_one hmu0 hlam hmu hM hbdd k a b))
      (poisU_hasSum_one M u).summable
  have hprod_eq (i : ℕ) :
      transition lam mu M s m i * transition lam mu M t i n =
        ∑' p : ℕ × ℕ, poisU M s p.1 * poisU M t p.2 *
          (walk lam mu M p.1 m i * walk lam mu M p.2 i n) := by
    have hsum_prod : Summable (fun p : ℕ × ℕ =>
        (poisU M s p.1 * walk lam mu M p.1 m i) * (poisU M t p.2 * walk lam mu M p.2 i n)) :=
      (hwalk_summ s hs m i).mul_of_nonneg (hwalk_summ t ht i n)
        (fun k => mul_nonneg (poisU_nonneg hM hs k) (walk_nonneg hmu0 hlam hmu hM hbdd k m i))
        (fun k => mul_nonneg (poisU_nonneg hM ht k) (walk_nonneg hmu0 hlam hmu hM hbdd k i n))
    have heq := (hwalk_summ s hs m i).tsum_mul_tsum (hwalk_summ t ht i n) hsum_prod
    change (∑' j, poisU M s j * walk lam mu M j m i) *
      (∑' l, poisU M t l * walk lam mu M l i n) = _
    rw [heq]
    apply tsum_congr
    intro p; ring
  let g : (ℕ × ℕ) → ℕ → ℝ := fun p i =>
    poisU M s p.1 * poisU M t p.2 * (walk lam mu M p.1 m i * walk lam mu M p.2 i n)
  have hgi (p : ℕ × ℕ) : HasSum (g p) (poisU M s p.1 * poisU M t p.2 * walk lam mu M (p.1 + p.2) m n) :=
    (walk_chapman p.1 p.2 m n).mul_left (poisU M s p.1 * poisU M t p.2)
  have hpois_prod : Summable (fun p : ℕ × ℕ => poisU M s p.1 * poisU M t p.2) :=
    (poisU_hasSum_one M s).summable.mul_of_nonneg (poisU_hasSum_one M t).summable
      (poisU_nonneg hM hs) (poisU_nonneg hM ht)
  have hg_nn : ∀ q : (ℕ × ℕ) × ℕ, 0 ≤ Function.uncurry g q := fun q =>
    mul_nonneg (mul_nonneg (poisU_nonneg hM hs q.1.1) (poisU_nonneg hM ht q.1.2))
      (mul_nonneg (walk_nonneg hmu0 hlam hmu hM hbdd q.1.1 m q.2)
        (walk_nonneg hmu0 hlam hmu hM hbdd q.1.2 q.2 n))
  have hg_summ : Summable (Function.uncurry g) := by
    refine (summable_prod_of_nonneg hg_nn).mpr ⟨fun p => (hgi p).summable, ?_⟩
    change Summable (fun p : ℕ × ℕ => ∑' i, g p i)
    simp_rw [fun p => (hgi p).tsum_eq]
    exact Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (poisU_nonneg hM hs p.1) (poisU_nonneg hM ht p.2))
        (walk_nonneg hmu0 hlam hmu hM hbdd (p.1 + p.2) m n))
      (fun p => mul_le_of_le_one_right (mul_nonneg (poisU_nonneg hM hs p.1) (poisU_nonneg hM ht p.2))
        (walk_le_one hmu0 hlam hmu hM hbdd (p.1 + p.2) m n))
      hpois_prod
  have hsum_val : (∑' i, ∑' p, g p i) = transition lam mu M (s + t) m n := by
    rw [Summable.tsum_comm hg_summ]
    simp_rw [fun p => (hgi p).tsum_eq]
    let e : (Σ k : ℕ, Fin (k + 1)) ≃ (ℕ × ℕ) :=
      { toFun := fun q => (q.2.1, q.1 - q.2.1)
        invFun := fun p => ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
        left_inv := fun ⟨k, ⟨j, hj⟩⟩ => by
          refine Sigma.ext ?_ ?_
          · simp [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
          · exact (Fin.heq_ext_iff (by simp [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)])).mpr rfl
        right_inv := fun ⟨j, l⟩ => by simp }
    have hsub : Summable (fun p : ℕ × ℕ =>
        poisU M s p.1 * poisU M t p.2 * walk lam mu M (p.1 + p.2) m n) :=
      Summable.of_nonneg_of_le
        (fun p => mul_nonneg (mul_nonneg (poisU_nonneg hM hs p.1) (poisU_nonneg hM ht p.2))
          (walk_nonneg hmu0 hlam hmu hM hbdd (p.1 + p.2) m n))
        (fun p => mul_le_of_le_one_right (mul_nonneg (poisU_nonneg hM hs p.1) (poisU_nonneg hM ht p.2))
          (walk_le_one hmu0 hlam hmu hM hbdd (p.1 + p.2) m n))
        hpois_prod
    have hsigma : Summable (fun q : Σ k : ℕ, Fin (k + 1) =>
        poisU M s q.2.1 * poisU M t (q.1 - q.2.1) * walk lam mu M q.1 m n) := by
      have heq := e.summable_iff.mpr hsub
      convert heq using 1
      funext ⟨k, ⟨j, hj⟩⟩
      simp [e, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
    have hreidx : (∑' p : ℕ × ℕ, poisU M s p.1 * poisU M t p.2 * walk lam mu M (p.1 + p.2) m n) =
        ∑' k : ℕ, ∑ j : Fin (k + 1),
          poisU M s j.1 * poisU M t (k - j.1) * walk lam mu M k m n := by
      rw [← e.tsum_eq]
      have hts := hsigma.tsum_sigma
      have hcongr : (∑' q : Σ k : ℕ, Fin (k + 1),
            poisU M s (e q).1 * poisU M t (e q).2 * walk lam mu M ((e q).1 + (e q).2) m n) =
          ∑' q : Σ k : ℕ, Fin (k + 1),
            poisU M s q.2.1 * poisU M t (q.1 - q.2.1) * walk lam mu M q.1 m n := by
        apply tsum_congr
        intro ⟨k, ⟨j, hj⟩⟩
        simp [e, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
      rw [hcongr, hts]
      apply tsum_congr
      intro k
      rw [tsum_fintype]
    rw [hreidx]
    unfold transition
    apply tsum_congr
    intro k
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => poisU M s j * poisU M t (k - j))]
    congr 1
    have hbin : (M * (s + t)) ^ k / (k.factorial : ℝ) =
        ∑ j ∈ Finset.range (k + 1),
          ((M * s) ^ j / (j.factorial : ℝ)) * ((M * t) ^ (k - j) / ((k - j).factorial : ℝ)) := by
      rw [mul_add, add_pow, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp hj)
      have hch' : ((k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ)) =
          (k.factorial : ℝ) := by exact_mod_cast hch
      have hf1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hf2 : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
      have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
      rw [← hch']
      ring
    calc ∑ j ∈ Finset.range (k + 1), poisU M s j * poisU M t (k - j)
        = Real.exp (-(M * (s + t))) *
            ∑ j ∈ Finset.range (k + 1),
              ((M * s) ^ j / (j.factorial : ℝ)) *
                ((M * t) ^ (k - j) / ((k - j).factorial : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          unfold poisU
          rw [show -(M * (s + t)) = -(M * s) + -(M * t) by ring, Real.exp_add]
          ring
      _ = Real.exp (-(M * (s + t))) * ((M * (s + t)) ^ k / (k.factorial : ℝ)) := by rw [← hbin]
  rw [show (fun i => transition lam mu M s m i * transition lam mu M t i n) =
      fun i => ∑' p, g p i by funext i; exact hprod_eq i]
  rw [← hsum_val]
  exact hg_summ.prod_symm.prod.hasSum

lemma transition_backward (hmu0 : mu 0 = 0) (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1))
    (hM : 0 < M) (hbdd : ∀ n, lam n + mu n ≤ M) {t : ℝ} (ht : 0 ≤ t) (m n : ℕ) :
    HasDerivWithinAt (fun u => transition lam mu M u m n)
      (lam m * (transition lam mu M t (m + 1) n - transition lam mu M t m n) +
        mu m * (transition lam mu M t (m - 1) n - transition lam mu M t m n))
      (Set.Ici 0) t := by
  let R : ℝ := t + 1
  have hR : 0 < R := by linarith
  let F : ℝ → ℝ := fun u => ∑' k : ℕ, ((M * u) ^ k / (k.factorial : ℝ)) * walk lam mu M k m n
  let F' : ℝ → ℝ := fun u =>
    ∑' k : ℕ, M * (((M * u) ^ k / (k.factorial : ℝ)) * walk lam mu M (k + 1) m n)
  let g : ℕ → ℝ → ℝ := fun k u => ((M * u) ^ k / (k.factorial : ℝ)) * walk lam mu M k m n
  let g' : ℕ → ℝ → ℝ := fun k u =>
    match k with
    | 0 => 0
    | k + 1 => M * (((M * u) ^ k / (k.factorial : ℝ)) * walk lam mu M (k + 1) m n)
  let bound : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | k + 1 => M * ((M * R) ^ k / (k.factorial : ℝ))
  have hbound : Summable bound := by
    rw [← summable_nat_add_iff 1]
    exact (expSumU (M * R)).summable.mul_left M
  have hg_deriv : ∀ k u, HasDerivAt (g k) (g' k u) u := by
    intro k u
    cases k with
    | zero =>
      simp only [g, g', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      exact hasDerivAt_const u (walk lam mu M 0 m n)
    | succ k =>
      have h0 := ((hasDerivAt_id' u).const_mul M).fun_pow (k + 1)
      have h1 : HasDerivAt (fun u => (M * u) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (M * u) ^ k * M) u :=
        h0.congr_deriv (by simp only [Nat.add_sub_cancel, mul_one])
      have h2 := (h1.div_const (((k + 1).factorial : ℝ))).mul_const (walk lam mu M (k + 1) m n)
      refine h2.congr_deriv ?_
      change _ = M * ((M * u) ^ k / (k.factorial : ℝ) * walk lam mu M (k + 1) m n)
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
  have hg'_le : ∀ k u, u ∈ Set.Ioo (-R) R → ‖g' k u‖ ≤ bound k := by
    intro k u hu
    cases k with
    | zero => simp [g', bound]
    | succ k =>
      dsimp only [g', bound]
      have huR : |u| ≤ R := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
      have hwalk0 := walk_nonneg hmu0 hlam hmu hM hbdd (k + 1) m n
      have hwalk1 := walk_le_one hmu0 hlam hmu hM hbdd (k + 1) m n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_mul,
        abs_of_pos hM, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial), abs_of_nonneg hwalk0]
      apply mul_le_mul_of_nonneg_left _ hM.le
      calc (M * |u|) ^ k / (k.factorial : ℝ) * walk lam mu M (k + 1) m n
          ≤ (M * |u|) ^ k / (k.factorial : ℝ) :=
            mul_le_of_le_one_right (by positivity) hwalk1
        _ ≤ (M * R) ^ k / (k.factorial : ℝ) := by
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            exact pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left huR hM.le) k
  have hg0 : Summable (fun k => g k 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    simp only [Finset.mem_singleton] at hk
    cases k with
    | zero => exact absurd rfl hk
    | succ k => simp [g, zero_pow (Nat.succ_ne_zero k)]
  have hF_deriv : HasDerivAt F (∑' k, g' k t) t :=
    hasDerivAt_tsum_of_isPreconnected hbound isOpen_Ioo isPreconnected_Ioo
      (fun k u _ => hg_deriv k u) hg'_le ⟨by linarith, by linarith⟩ hg0 ⟨by linarith, by linarith⟩
  have hF'_eq : (∑' k, g' k t) = F' t := by
    rw [(hbound.of_norm_bounded (fun k => hg'_le k t ⟨by linarith, by linarith⟩)).tsum_eq_zero_add]
    simp [g', F']
  rw [hF'_eq] at hF_deriv
  have hexp : HasDerivAt (fun u => Real.exp (-(M * u))) (-M * Real.exp (-(M * t))) t :=
    ((((hasDerivAt_id' t).const_mul M).neg).exp).congr_deriv
      (by simp only [Pi.neg_apply, id_eq, mul_one]; ring)
  have hprod := hexp.fun_mul hF_deriv
  have htrans_eq : (fun u => transition lam mu M u m n) = fun u => Real.exp (-(M * u)) * F u := by
    funext u
    unfold transition F
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k; ring
  rw [← htrans_eq] at hprod
  apply HasDerivAt.hasDerivWithinAt
  refine hprod.congr_deriv ?_
  have hs1 (a : ℕ) : Summable (fun k => poisU M t k * walk lam mu M k a n) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (poisU_nonneg hM ht k) (walk_nonneg hmu0 hlam hmu hM hbdd k a n))
      (fun k => mul_le_of_le_one_right (poisU_nonneg hM ht k) (walk_le_one hmu0 hlam hmu hM hbdd k a n))
      (poisU_hasSum_one M t).summable
  have hs_next : Summable (fun k => poisU M t k * walk lam mu M (k + 1) m n) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (poisU_nonneg hM ht k) (walk_nonneg hmu0 hlam hmu hM hbdd (k + 1) m n))
      (fun k => mul_le_of_le_one_right (poisU_nonneg hM ht k) (walk_le_one hmu0 hlam hmu hM hbdd (k + 1) m n))
      (poisU_hasSum_one M t).summable
  have hE1 : Real.exp (-(M * t)) * F' t = M * ∑' k, poisU M t k * walk lam mu M (k + 1) m n := by
    dsimp only [F']
    rw [← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr; intro k; unfold poisU; ring
  have hE2 : -M * Real.exp (-(M * t)) * F t = -M * ∑' k, poisU M t k * walk lam mu M k m n := by
    dsimp only [F]
    rw [mul_assoc]
    congr 1
    rw [← tsum_mul_left]
    apply tsum_congr; intro k; unfold poisU; ring
  rw [hE2, hE1]
  have hcomb : -M * (∑' k, poisU M t k * walk lam mu M k m n) +
      M * (∑' k, poisU M t k * walk lam mu M (k + 1) m n) =
      ∑' k, M * (poisU M t k * walk lam mu M (k + 1) m n -
        poisU M t k * walk lam mu M k m n) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add
      ((hs1 m).mul_left (-M)) (hs_next.mul_left M)]
    apply tsum_congr; intro k; ring
  rw [hcomb]
  have hrhs : lam m * (transition lam mu M t (m + 1) n - transition lam mu M t m n) +
      mu m * (transition lam mu M t (m - 1) n - transition lam mu M t m n) =
      ∑' k, (lam m * (poisU M t k * walk lam mu M k (m + 1) n - poisU M t k * walk lam mu M k m n) +
        mu m * (poisU M t k * walk lam mu M k (m - 1) n - poisU M t k * walk lam mu M k m n)) := by
    change lam m * ((∑' k, poisU M t k * walk lam mu M k (m + 1) n) -
        (∑' k, poisU M t k * walk lam mu M k m n)) +
      mu m * ((∑' k, poisU M t k * walk lam mu M k (m - 1) n) -
        (∑' k, poisU M t k * walk lam mu M k m n)) = _
    rw [← (hs1 (m + 1)).tsum_sub (hs1 m), ← (hs1 (m - 1)).tsum_sub (hs1 m),
      ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add (((hs1 (m + 1)).sub (hs1 m)).mul_left (lam m))
        (((hs1 (m - 1)).sub (hs1 m)).mul_left (mu m))]
  rw [hrhs]
  apply tsum_congr
  intro k
  rw [walk]
  field_simp [hM.ne']
  ring

lemma transition_forward (hmu0 : mu 0 = 0) (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1))
    (hM : 0 < M) (hbdd : ∀ n, lam n + mu n ≤ M) {t : ℝ} (ht : 0 ≤ t) (m n : ℕ) :
    HasDerivWithinAt (fun u => transition lam mu M u m n)
      ((if n = 0 then 0 else lam (n - 1) * transition lam mu M t m (n - 1)) -
        (lam n + mu n) * transition lam mu M t m n +
        mu (n + 1) * transition lam mu M t m (n + 1))
      (Set.Ici 0) t := by
  have hback := transition_backward hmu0 hlam hmu hM hbdd ht n m
  have hscaled := hback.const_mul (piCoeff lam mu n / piCoeff lam mu m)
  have hfun : (fun u => (piCoeff lam mu n / piCoeff lam mu m) * transition lam mu M u n m) =
      fun u => transition lam mu M u m n := by
    funext u
    have hrev := transition_reversibility (lam := lam) hmu0 hmu hM u m n
    have hpim : piCoeff lam mu m ≠ 0 := (piCoeff_pos hlam hmu m).ne'
    field_simp
    linarith
  rw [hfun] at hscaled
  refine hscaled.congr_deriv ?_
  symm
  have hpim : piCoeff lam mu m ≠ 0 := (piCoeff_pos hlam hmu m).ne'
  have hrev0 := transition_reversibility (lam := lam) hmu0 hmu hM t m n
  have hrev1 := transition_reversibility (lam := lam) hmu0 hmu hM t m (n + 1)
  have hbal1 := piCoeff_balance (lam := lam) hmu n
  cases n with
  | zero =>
    simp only [↓reduceIte, hmu0, add_zero, zero_mul, zero_sub]
    field_simp
    linear_combination -(transition lam mu M t 1 m) * hbal1 + mu 1 * hrev1 - lam 0 * hrev0
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hrevm := transition_reversibility (lam := lam) hmu0 hmu hM t m n
    have hbal0 := piCoeff_balance (lam := lam) hmu n
    field_simp
    linear_combination -(transition lam mu M t (n + 2) m) * hbal1 + mu (n + 2) * hrev1 -
      (lam (n + 1) + mu (n + 1)) * hrev0 + (transition lam mu M t n m) * hbal0 +
      lam n * hrevm

/-!  Truncated Motzkin paths and continued fractions -/

def cutU (lam mu : ℕ → ℝ) (M : ℝ) (N : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if i < N then walk lam mu M 0 i 0 else 0
  | k + 1, i => if i < N then
      (lam i / M) * cutU lam mu M N k (i + 1) +
      (1 - (lam i + mu i) / M) * cutU lam mu M N k i +
      (mu i / M) * cutU lam mu M N k (i - 1)
    else 0

lemma cutU_bound (hmu0 : mu 0 = 0) (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1))
    (hM : 0 < M) (hbdd : ∀ n, lam n + mu n ≤ M) (N k i : ℕ) :
    0 ≤ cutU lam mu M N k i ∧ cutU lam mu M N k i ≤ 1 := by
  induction k generalizing i with
  | zero => simp only [cutU, walk]; split_ifs <;> norm_num
  | succ k ih =>
    rw [cutU]
    split
    · refine ⟨add_nonneg (add_nonneg
          (mul_nonneg (div_nonneg (hlam i).le hM.le) (ih _).1)
          (mul_nonneg (stay_nonneg hM hbdd i) (ih _).1))
          (mul_nonneg (div_nonneg (mu_nonneg hmu0 hmu i) hM.le) (ih _).1), ?_⟩
      have h1 := mul_le_of_le_one_right (div_nonneg (hlam i).le hM.le) (ih (i + 1)).2
      have h2 := mul_le_of_le_one_right (stay_nonneg hM hbdd i) (ih i).2
      have h3 := mul_le_of_le_one_right (div_nonneg (mu_nonneg hmu0 hmu i) hM.le) (ih (i - 1)).2
      have htot : lam i / M + (1 - (lam i + mu i) / M) + mu i / M = 1 := by
        field_simp [hM.ne']; ring
      linarith
    · norm_num

lemma cutU_stable (N k i : ℕ) (h : i + k < N) :
    cutU lam mu M N k i = walk lam mu M k i 0 := by
  induction k generalizing i with
  | zero => rw [cutU, if_pos (by omega)]
  | succ k ih =>
    rw [cutU, if_pos (by omega), ih (i + 1) (by omega), ih i (by omega),
      ih (i - 1) (by omega), walk]

def greenU (lam mu : ℕ → ℝ) (M z : ℝ) (N i : ℕ) : ℝ :=
  ∑' k : ℕ, z ^ k * cutU lam mu M N k i

lemma greenU_hasSum (hmu0 : mu 0 = 0) (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1))
    (hM : 0 < M) (hbdd : ∀ n, lam n + mu n ≤ M) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) (N i : ℕ) :
    HasSum (fun k : ℕ => z ^ k * cutU lam mu M N k i) (greenU lam mu M z N i) :=
  (Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg hz k) (cutU_bound hmu0 hlam hmu hM hbdd N k i).1)
    (fun k => mul_le_of_le_one_right (pow_nonneg hz k) (cutU_bound hmu0 hlam hmu hM hbdd N k i).2)
    (summable_geometric_of_lt_one hz hz')).hasSum

lemma greenU_step (hmu0 : mu 0 = 0) (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1))
    (hM : 0 < M) (hbdd : ∀ n, lam n + mu n ≤ M) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) (N i : ℕ) (hi : i < N) :
    greenU lam mu M z N i = walk lam mu M 0 i 0 +
      z * ((lam i / M) * greenU lam mu M z N (i + 1) +
        (1 - (lam i + mu i) / M) * greenU lam mu M z N i +
        (mu i / M) * greenU lam mu M z N (i - 1)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (greenU_hasSum hmu0 hlam hmu hM hbdd hz hz' N i)
  simp only [Finset.sum_range_one, pow_zero, one_mul, cutU, if_pos hi, pow_succ] at h
  have h' := ((((greenU_hasSum hmu0 hlam hmu hM hbdd hz hz' N (i + 1)).mul_left (lam i / M)).add
    ((greenU_hasSum hmu0 hlam hmu hM hbdd hz hz' N i).mul_left (1 - (lam i + mu i) / M))).add
    ((greenU_hasSum hmu0 hlam hmu hM hbdd hz hz' N (i - 1)).mul_left (mu i / M))).mul_left z
  have e : greenU lam mu M z N i - walk lam mu M 0 i 0 =
      z * ((lam i / M) * greenU lam mu M z N (i + 1) +
        (1 - (lam i + mu i) / M) * greenU lam mu M z N i +
        (mu i / M) * greenU lam mu M z N (i - 1)) := by
    apply h.unique
    convert! h' using 1
    funext k; ring
  linarith

lemma walkFrac_denom (hmu0 : mu 0 = 0) (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1))
    (hM : 0 < M) (hbdd : ∀ n, lam n + mu n ≤ M) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) (h i : ℕ) :
    mu i / M < 1 - z * (1 - (lam i + mu i) / M) -
      z ^ 2 * (lam i / M) * (mu (i + 1) / M) * walkFrac lam mu M z h (i + 1) := by
  induction h generalizing i with
  | zero =>
    rw [walkFrac, mul_zero, sub_zero]
    have hstay := stay_nonneg hM hbdd i
    have hzr : z * (1 - (lam i + mu i) / M) ≤ 1 - (lam i + mu i) / M :=
      mul_le_of_le_one_left hstay hz'.le
    have hlp : 0 < lam i / M := div_pos (hlam i) hM
    have htot : lam i / M + (1 - (lam i + mu i) / M) + mu i / M = 1 := by
      field_simp [hM.ne']; ring
    linarith
  | succ h ih =>
    have hdp : 0 < mu (i + 1) / M := div_pos (hmu i) hM
    have hden_pos : 0 < 1 - z * (1 - (lam (i + 1) + mu (i + 1)) / M) -
        z ^ 2 * (lam (i + 1) / M) * (mu (i + 2) / M) * walkFrac lam mu M z h (i + 2) :=
      hdp.trans (ih (i + 1))
    have he : (mu (i + 1) / M) * walkFrac lam mu M z (h + 1) (i + 1) < 1 := by
      rw [walkFrac, ← mul_div_assoc, mul_one, div_lt_one hden_pos]
      exact ih (i + 1)
    have hz2 : z ^ 2 < 1 := by nlinarith
    have hlp : 0 < lam i / M := div_pos (hlam i) hM
    have ha := mul_le_of_le_one_right (mul_nonneg (sq_nonneg z) hlp.le) he.le
    have hb := mul_lt_of_lt_one_left hlp hz2
    have hzr : z * (1 - (lam i + mu i) / M) ≤ 1 - (lam i + mu i) / M :=
      mul_le_of_le_one_left (stay_nonneg hM hbdd i) hz'.le
    have htot : lam i / M + (1 - (lam i + mu i) / M) + mu i / M = 1 := by
      field_simp [hM.ne']; ring
    nlinarith

lemma greenU_eq_walkFrac (hmu0 : mu 0 = 0) (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1))
    (hM : 0 < M) (hbdd : ∀ n, lam n + mu n ≤ M) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) (N h i : ℕ) (hi : i + h = N) :
    greenU lam mu M z N i =
      (walk lam mu M 0 i 0 + z * (mu i / M) * greenU lam mu M z N (i - 1)) *
        walkFrac lam mu M z h i := by
  induction h generalizing i with
  | zero =>
    rw [walkFrac, mul_zero]
    unfold greenU
    rw [show (fun k : ℕ => z ^ k * cutU lam mu M N k i) = fun _ => (0 : ℝ) by
      funext k; cases k <;> rw [cutU, if_neg (by omega), mul_zero]]
    simp
  | succ h ih =>
    have e := greenU_step hmu0 hlam hmu hM hbdd hz hz' N i (by omega)
    rw [ih (i + 1) (by omega), Nat.add_sub_cancel,
      show walk lam mu M 0 (i + 1) 0 = 0 by simp [walk]] at e
    rw [walkFrac, ← mul_div_assoc, mul_one]
    have hden_pos : 0 < 1 - z * (1 - (lam i + mu i) / M) -
        z ^ 2 * (lam i / M) * (mu (i + 1) / M) * walkFrac lam mu M z h (i + 1) :=
      (div_nonneg (mu_nonneg hmu0 hmu i) hM.le).trans_lt
        (walkFrac_denom hmu0 hlam hmu hM hbdd hz hz' h i)
    apply (eq_div_iff hden_pos.ne').mpr
    linear_combination e

lemma walkFrac_tendsto (hmu0 : mu 0 = 0) (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1))
    (hM : 0 < M) (hbdd : ∀ n, lam n + mu n ≤ M) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    Tendsto (fun h => walkFrac lam mu M z h 0) atTop
      (𝓝 (∑' k : ℕ, z ^ k * walk lam mu M k 0 0)) := by
  have e : (fun h => walkFrac lam mu M z h 0) = fun h => greenU lam mu M z h 0 := by
    funext h
    rw [greenU_eq_walkFrac hmu0 hlam hmu hM hbdd hz hz' h h 0 (by omega), hmu0, walk]
    simp
  rw [e]
  unfold greenU
  refine tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one hz hz') ?_ ?_
  · intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with N hN
    rw [cutU_stable N k 0 (by omega)]
  · filter_upwards with N k
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hz k)
      (cutU_bound hmu0 hlam hmu hM hbdd N k 0).1)]
    exact mul_le_of_le_one_right (pow_nonneg hz k)
      (cutU_bound hmu0 hlam hmu hM hbdd N k 0).2

lemma jfrac_eq_walkFrac (hM : 0 < M) {s : ℝ} (hs : 0 < s) (h i : ℕ) :
    (s + M) * jfrac lam mu s h i = walkFrac lam mu M (M / (s + M)) h i := by
  have hsM : s + M ≠ 0 := (add_pos hs hM).ne'
  induction h generalizing i with
  | zero => simp [jfrac, walkFrac]
  | succ h ih =>
    rw [jfrac, walkFrac, ← ih (i + 1)]
    have hden_eq : 1 - M / (s + M) * (1 - (lam i + mu i) / M) -
        (M / (s + M)) ^ 2 * (lam i / M) * (mu (i + 1) / M) *
          ((s + M) * jfrac lam mu s h (i + 1)) =
        (s + lam i + mu i - lam i * mu (i + 1) * jfrac lam mu s h (i + 1)) / (s + M) := by
      field_simp [hM.ne', hsM]
      ring
    rw [hden_eq]
    field_simp [hsM]

lemma integral_exp_neg_mul_pow (c : ℝ) (hc : 0 < c) (k : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * (t ^ k / (k.factorial : ℝ))) =
      1 / c ^ (k + 1) := by
  have hgam := Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at hgam
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun x : ℝ => Real.exp (-x) * x ^ ((k : ℝ) + 1 - 1)) 0 hc
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hpow : ∀ t ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(c * t)) * (c * t) ^ ((k : ℝ) + 1 - 1) =
        c ^ k * (Real.exp (-c * t) * t ^ k) := by
    intro t ht
    rw [add_sub_cancel_right, Real.rpow_natCast, mul_pow]
    ring
  have heq : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t)) * (c * t) ^ ((k : ℝ) + 1 - 1)) =
      c ^ k * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ k := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpow
  rw [heq, ← hgam] at hcomp
  have hint : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ k) =
      (k.factorial : ℝ) / c ^ (k + 1) := by
    rw [pow_succ']
    field_simp [hc.ne'] at hcomp ⊢
    linarith
  have hdiv : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * (t ^ k / (k.factorial : ℝ))) =
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ k) / (k.factorial : ℝ) := by
    rw [← MeasureTheory.integral_div]
    congr 1; funext t; ring
  rw [hdiv, hint]
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hc.ne']

lemma integrableOn_exp_neg_mul_pow (c : ℝ) (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * t) * t ^ k) (Set.Ioi 0) := by
  have hg := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
  have hcomp : IntegrableOn (fun t : ℝ => Real.exp (-(c * t)) * (c * t) ^ ((k : ℝ) + 1 - 1)) (Set.Ioi 0) := by
    rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x) * x ^ ((k : ℝ) + 1 - 1)) 0 hc]
    simpa [mul_zero] using hg
  have hsmul := hcomp.const_mul (c ^ k)⁻¹
  refine IntegrableOn.congr_fun hsmul (fun t ht => ?_) measurableSet_Ioi
  simp only [add_sub_cancel_right, Real.rpow_natCast, mul_pow]
  field_simp [hc.ne']

lemma jfrac_tendsto_uniformizable (hmu0 : mu 0 = 0) (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1))
    (hM : 0 < M) (hbdd : ∀ n, lam n + mu n ≤ M) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun h => jfrac lam mu s h 0) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * transition lam mu M t 0 0)) := by
  let z : ℝ := M / (s + M)
  have hsM : 0 < s + M := add_pos hs hM
  have hz : 0 ≤ z := div_nonneg hM.le hsM.le
  have hz' : z < 1 := (div_lt_one hsM).mpr (by linarith)
  have hwalk_conv := walkFrac_tendsto hmu0 hlam hmu hM hbdd hz hz'
  have hlap : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * transition lam mu M t 0 0) =
      (1 / (s + M)) * ∑' k : ℕ, z ^ k * walk lam mu M k 0 0 := by
    let F : ℕ → ℝ → ℝ := fun k t =>
      Real.exp (-(s + M) * t) * ((M * t) ^ k / (k.factorial : ℝ)) * walk lam mu M k 0 0
    have hF_int : ∀ k, Integrable (F k) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      intro k
      have hi := (integrableOn_exp_neg_mul_pow (s + M) hsM k).const_mul
        ((M ^ k / (k.factorial : ℝ)) * walk lam mu M k 0 0)
      refine hi.congr (ae_of_all _ fun t => ?_)
      dsimp only [F]; rw [mul_pow]; ring
    have hF_val : ∀ k, ∫ t in Set.Ioi (0 : ℝ), F k t =
        (1 / (s + M)) * (z ^ k * walk lam mu M k 0 0) := by
      intro k
      have h1 : (∫ t in Set.Ioi (0 : ℝ), F k t) =
          (M ^ k * walk lam mu M k 0 0) *
            ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s + M) * t) * (t ^ k / (k.factorial : ℝ)) := by
        rw [← MeasureTheory.integral_const_mul]
        congr 1; funext t; dsimp only [F]; rw [mul_pow]; ring
      rw [h1, integral_exp_neg_mul_pow (s + M) hsM k]
      dsimp only [z]
      rw [div_pow, pow_succ']
      field_simp [hsM.ne']
    have hF_norm : ∀ k, ∫ t in Set.Ioi (0 : ℝ), ‖F k t‖ =
        (1 / (s + M)) * (z ^ k * walk lam mu M k 0 0) := by
      intro k
      rw [← hF_val k]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [Real.norm_of_nonneg]
      dsimp only [F]
      have ht' : 0 ≤ t := ht.le
      have hw := walk_nonneg hmu0 hlam hmu hM hbdd k 0 0
      positivity
    have hF_sum : Summable (fun k => ∫ t in Set.Ioi (0 : ℝ), ‖F k t‖) := by
      simp_rw [hF_norm]
      refine (Summable.of_nonneg_of_le
        (fun k => mul_nonneg (pow_nonneg hz k) (walk_nonneg hmu0 hlam hmu hM hbdd k 0 0))
        (fun k => mul_le_of_le_one_right (pow_nonneg hz k)
          (walk_le_one hmu0 hlam hmu hM hbdd k 0 0))
        (summable_geometric_of_lt_one hz hz')).mul_left (1 / (s + M))
    have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
    have hpt : (fun t => Real.exp (-s * t) * transition lam mu M t 0 0) =
        fun t => ∑' k, F k t := by
      funext t
      unfold transition
      rw [← tsum_mul_left]
      apply tsum_congr; intro k
      dsimp only [F]
      rw [show -(s + M) * t = -s * t + -(M * t) by ring, Real.exp_add]
      ring
    rw [hpt, ← hswap]
    simp_rw [hF_val]
    rw [tsum_mul_left]
  rw [hlap]
  have h1 := hwalk_conv.const_mul (1 / (s + M))
  convert h1 using 1
  funext h
  rw [← jfrac_eq_walkFrac hM hs h 0]
  field_simp [hsM.ne']

/-!  General Karlin-McGregor Spectral Integral for Uniformizable Processes -/

lemma km_continuous {Q : ℕ → ℝ → ℝ} (hKM : KM Q lam mu) (n : ℕ) : Continuous (Q n) := by
  obtain ⟨h0, _, hlam, _, hrec⟩ := hKM
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [h0]; exact continuous_const
    | succ n =>
      have heq : Q (n + 1) = fun x =>
          ((lam n + mu n - x) * Q n x - mu n * Q (n - 1) x) / lam n := by
        funext x
        have r := hrec n x
        have hl := (hlam n).ne'
        field_simp
        linarith
      rw [heq]
      have hc1 := ih n (by omega)
      have hc2 := ih (n - 1) (by omega)
      fun_prop

lemma spectral_general (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1)) (hM : 0 < M)
    {Q : ℕ → ℝ → ℝ} {ν : Measure ℝ}
    (hKM : KM Q lam mu) [IsProbabilityMeasure ν] (hsupp : ν (Set.Icc 0 M)ᶜ = 0)
    (hortho : ∀ m n, (∫ x, Q m x * Q n x ∂ν) = if m = n then 1 / piCoeff lam mu n else 0) :
    (∀ k m n, walk lam mu M k m n =
      piCoeff lam mu n * ∫ x, (1 - x / M) ^ k * (Q m x * Q n x) ∂ν) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ m n, transition lam mu M t m n =
      piCoeff lam mu n * ∫ x, Real.exp (-t * x) * (Q m x * Q n x) ∂ν) := by
  have hae : ∀ᵐ x ∂ν, x ∈ Set.Icc 0 M := by
    rw [ae_iff]; exact hsupp
  have hint_cont : ∀ g : ℝ → ℝ, Continuous g → Integrable g ν := by
    intro g hg
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn hg.continuousOn
    refine Integrable.mono' (integrable_const C) hg.aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    exact hC x hx
  have hwalk : ∀ k m n, walk lam mu M k m n =
      piCoeff lam mu n * ∫ x, (1 - x / M) ^ k * (Q m x * Q n x) ∂ν := by
    intro k
    induction k with
    | zero =>
      intro m n
      simp only [pow_zero, one_mul, hortho m n, walk]
      split_ifs with h
      · subst h
        rw [mul_one_div_cancel (piCoeff_pos hlam hmu m).ne']
      · rw [mul_zero]
    | succ k ih =>
      intro m n
      rw [walk, ih (m + 1) n, ih m n, ih (m - 1) n]
      have hc0 := km_continuous hKM m
      have hc1 := km_continuous hKM (m + 1)
      have hc2 := km_continuous hKM (m - 1)
      have hcn := km_continuous hKM n
      have hstep : ∀ x, (1 - x / M) * Q m x =
          (lam m / M) * Q (m + 1) x + (1 - (lam m + mu m) / M) * Q m x +
            (mu m / M) * Q (m - 1) x := by
        intro x
        have r := hKM.2.2.2.2 m x
        field_simp [hM.ne']
        linarith
      have hint1 : Integrable (fun x => (1 - x / M) ^ k * (Q (m + 1) x * Q n x)) ν :=
        hint_cont _ (by fun_prop)
      have hint2 : Integrable (fun x => (1 - x / M) ^ k * (Q m x * Q n x)) ν :=
        hint_cont _ (by fun_prop)
      have hint3 : Integrable (fun x => (1 - x / M) ^ k * (Q (m - 1) x * Q n x)) ν :=
        hint_cont _ (by fun_prop)
      have hcomb : (lam m / M) * (∫ x, (1 - x / M) ^ k * (Q (m + 1) x * Q n x) ∂ν) +
          (1 - (lam m + mu m) / M) * (∫ x, (1 - x / M) ^ k * (Q m x * Q n x) ∂ν) +
          (mu m / M) * (∫ x, (1 - x / M) ^ k * (Q (m - 1) x * Q n x) ∂ν) =
          ∫ x, (1 - x / M) ^ (k + 1) * (Q m x * Q n x) ∂ν := by
        have hadd1 := MeasureTheory.integral_add (hint1.const_mul (lam m / M))
          (hint2.const_mul (1 - (lam m + mu m) / M))
        have hadd2 := MeasureTheory.integral_add
          ((hint1.const_mul (lam m / M)).add (hint2.const_mul (1 - (lam m + mu m) / M)))
          (hint3.const_mul (mu m / M))
        dsimp only [Pi.add_apply] at hadd1 hadd2
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← hadd1, ← hadd2]
        congr 1; funext x
        rw [pow_succ]
        linear_combination (1 - x / M) ^ k * Q n x * (hstep x).symm
      rw [← hcomb]
      ring
  refine ⟨hwalk, ?_⟩
  intro t ht m n
  let g : ℝ → ℝ := fun x => Q m x * Q n x
  have hg : Continuous g := (km_continuous hKM m).mul (km_continuous hKM n)
  let F : ℕ → ℝ → ℝ := fun k x => poisU M t k * ((1 - x / M) ^ k * g x)
  have hsum : HasSum (fun k => ∫ x, F k x ∂ν) (∫ x, Real.exp (-t * x) * g x ∂ν) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (bound := fun k x => poisU M t k * ‖g x‖) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · exact (show Continuous (F k) by fun_prop).aestronglyMeasurable
    · filter_upwards [hae] with x hx
      have hx1 : ‖1 - x / M‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        have h0 : 0 ≤ x / M := div_nonneg hx.1 hM.le
        have h1 : x / M ≤ 1 := (div_le_one hM).mpr hx.2
        constructor <;> linarith
      dsimp only [F]
      rw [norm_mul, Real.norm_of_nonneg (poisU_nonneg hM ht k), norm_mul, norm_pow]
      apply mul_le_mul_of_nonneg_left _ (poisU_nonneg hM ht k)
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx1)
    · exact ae_of_all _ fun x => ((poisU_hasSum_one M t).mul_right ‖g x‖).summable
    · simp_rw [fun x => ((poisU_hasSum_one M t).mul_right ‖g x‖).tsum_eq, one_mul]
      exact hint_cont _ hg.norm
    · filter_upwards with x
      have h := ((expSumU (M * t * (1 - x / M))).mul_left (Real.exp (-(M * t)))).mul_right (g x)
      rw [← Real.exp_add] at h
      have hexp_eq : -(M * t) + M * t * (1 - x / M) = -t * x := by
        field_simp [hM.ne']; ring
      rw [hexp_eq] at h
      have hfun : (fun k => Real.exp (-(M * t)) * ((M * t * (1 - x / M)) ^ k / (k.factorial : ℝ)) * g x) =
          fun k => F k x := by
        funext k; dsimp only [F, poisU]; rw [mul_pow]; ring
      rwa [hfun] at h
  have hts := (hsum.mul_left (piCoeff lam mu n)).tsum_eq
  rw [← hts]
  unfold transition
  apply tsum_congr
  intro k
  rw [hwalk k m n]
  dsimp only [F, poisU, g]
  rw [integral_const_mul]
  ring

end Uniformizable

lemma part2 :
    ∀ (lam mu : ℕ → ℝ) (M : ℝ),
      mu 0 = 0 → (∀ n, 0 < lam n) → (∀ n, 0 < mu (n + 1)) →
      0 < M → (∀ n, lam n + mu n ≤ M) →
      (∀ k m, HasSum (walk lam mu M k m) 1 ∧ ∀ n, 0 ≤ walk lam mu M k m n) ∧
      (∀ k m n, piCoeff lam mu m * walk lam mu M k m n =
        piCoeff lam mu n * walk lam mu M k n m) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ m, HasSum (transition lam mu M t m) 1 ∧
        ∀ n, 0 ≤ transition lam mu M t m n) ∧
      (∀ m n, transition lam mu M 0 m n = if m = n then 1 else 0) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ m n, piCoeff lam mu m * transition lam mu M t m n =
        piCoeff lam mu n * transition lam mu M t n m) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ m n,
        HasSum (fun i => transition lam mu M s m i * transition lam mu M t i n)
          (transition lam mu M (s + t) m n)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ m n,
        HasDerivWithinAt (fun u => transition lam mu M u m n)
          (lam m * (transition lam mu M t (m + 1) n - transition lam mu M t m n) +
            mu m * (transition lam mu M t (m - 1) n - transition lam mu M t m n))
          (Set.Ici 0) t) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ m n,
        HasDerivWithinAt (fun u => transition lam mu M u m n)
          ((if n = 0 then 0 else lam (n - 1) * transition lam mu M t m (n - 1)) -
            (lam n + mu n) * transition lam mu M t m n +
            mu (n + 1) * transition lam mu M t m (n + 1))
          (Set.Ici 0) t) ∧
      (∀ z : ℝ, 0 ≤ z → z < 1 →
        Tendsto (fun h => walkFrac lam mu M z h 0) atTop
          (𝓝 (∑' k : ℕ, z ^ k * walk lam mu M k 0 0))) ∧
      (∀ s : ℝ, 0 < s →
        Tendsto (fun h => jfrac lam mu s h 0) atTop
          (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * transition lam mu M t 0 0))) ∧
      (∀ (Q : ℕ → ℝ → ℝ) (ν : Measure ℝ),
        KM Q lam mu → IsProbabilityMeasure ν → ν (Set.Icc 0 M)ᶜ = 0 →
        (∀ m n, (∫ x, Q m x * Q n x ∂ν) = if m = n then 1 / piCoeff lam mu n else 0) →
        (∀ k m n, walk lam mu M k m n =
          piCoeff lam mu n * ∫ x, (1 - x / M) ^ k * (Q m x * Q n x) ∂ν) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ m n, transition lam mu M t m n =
          piCoeff lam mu n * ∫ x, Real.exp (-t * x) * (Q m x * Q n x) ∂ν)) := by
  intro lam mu M hmu0 hlam hmu hM hbdd
  refine ⟨fun k m => ⟨walk_hasSum_one hM k m, walk_nonneg hmu0 hlam hmu hM hbdd k m⟩,
    walk_reversibility hmu0 hmu hM,
    fun t ht m => ⟨transition_hasSum_one hmu0 hlam hmu hM hbdd ht m,
      transition_nonneg hmu0 hlam hmu hM hbdd ht m⟩,
    transition_zero,
    fun t _ m n => transition_reversibility hmu0 hmu hM t m n,
    fun s t hs ht m n => transition_chapman hmu0 hlam hmu hM hbdd hs ht m n,
    fun t ht m n => transition_backward hmu0 hlam hmu hM hbdd ht m n,
    fun t ht m n => transition_forward hmu0 hlam hmu hM hbdd ht m n,
    fun z hz hz' => walkFrac_tendsto hmu0 hlam hmu hM hbdd hz hz',
    fun s hs => jfrac_tendsto_uniformizable hmu0 hlam hmu hM hbdd hs,
    fun Q ν hKM hP hsupp hortho =>
      spectral_general hlam hmu hM hKM hsupp hortho⟩

/-!  Section 3: General Jacobi and Legendre Families -/

lemma jacobi_eval_one (α β : ℝ) (n : ℕ) : jacobi α β n 1 = gBinom ((n : ℝ) + α) n := by
  unfold jacobi
  rw [Finset.sum_eq_single 0]
  · simp [gBinom_zero]
  · intro k _ hk
    simp [zero_pow hk]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h

lemma jacobi_poly_id (α β m k : ℝ)
    (hd1 : 2 * (m + 1) + α + β ≠ 0)
    (hd2 : 2 * (m + 1) + α + β + 1 ≠ 0)
    (hd3 : 2 * (m + 1) + α + β + 2 ≠ 0) :
    (2 * (m + 1 + 1) * (m + 1 + α + β + 1) / ((2 * (m + 1) + α + β + 1) * (2 * (m + 1) + α + β + 2))) *
      ((m + 1 + 1 + α) * (m + 1 + α) * (m + 1 + 1 + β) * (m + 1 + β)) +
    ((β ^ 2 - α ^ 2) / ((2 * (m + 1) + α + β) * (2 * (m + 1) + α + β + 2)) - 1) *
      ((m + 1 + α) * (m + 1 + β) * (m + 1 + 1 - k) * (m + 1 + 1 - k + β)) -
    ((β ^ 2 - α ^ 2) / ((2 * (m + 1) + α + β) * (2 * (m + 1) + α + β + 2)) + 1) *
      ((m + 1 + α) * (m + 1 + β) * k * (k + α)) +
    (2 * (m + 1 + α) * (m + 1 + β) / ((2 * (m + 1) + α + β) * (2 * (m + 1) + α + β + 1))) *
      ((m + 1 + 1 - k) * (m + 1 - k) * (m + 1 + 1 - k + β) * (m + 1 - k + β) -
        2 * (k * (m + 1 + 1 - k) * (k + α) * (m + 1 + 1 - k + β)) +
        k * (k - 1) * (k + α) * (k - 1 + α)) = 0 := by
  field_simp [hd1, hd2, hd3]
  ring

def jacobiTerm (α β : ℝ) (r k : ℕ) : ℝ :=
  if k ≤ r then gBinom ((r : ℝ) + α) (r - k) * gBinom ((r : ℝ) + β) k else 0

def jacobiC0 (α β : ℝ) (n k : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) + α) * Real.Gamma ((n : ℝ) + β) /
    ((k.factorial : ℝ) * ((n + 1 - k).factorial : ℝ) *
      Real.Gamma ((k : ℝ) + α + 1) * Real.Gamma ((n + 1 - k : ℝ) + β + 1))

lemma jacobi_coeff_012 {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m k : ℕ) (hk : k ≤ m + 1 + 1) :
    jacobiTerm α β (m + 1 + 1) k =
      jacobiC0 α β (m + 1) k * ((((m + 1 : ℕ) : ℝ) + 1 + α) * (((m + 1 : ℕ) : ℝ) + α) *
        (((m + 1 : ℕ) : ℝ) + 1 + β) * (((m + 1 : ℕ) : ℝ) + β)) ∧
    jacobiTerm α β (m + 1) k =
      jacobiC0 α β (m + 1) k * ((((m + 1 : ℕ) : ℝ) + α) * (((m + 1 : ℕ) : ℝ) + β) *
        (((m + 1 : ℕ) : ℝ) + 1 - k) * (((m + 1 : ℕ) : ℝ) + 1 - k + β)) ∧
    (if 1 ≤ k then jacobiTerm α β (m + 1) (k - 1) else 0) =
      jacobiC0 α β (m + 1) k * ((((m + 1 : ℕ) : ℝ) + α) * (((m + 1 : ℕ) : ℝ) + β) *
        (k : ℝ) * ((k : ℝ) + α)) := by
  let n : ℕ := m + 1
  let c : ℕ → ℕ → ℝ := jacobiTerm α β
  let C : ℝ := Real.Gamma ((n : ℝ) + α) * Real.Gamma ((n : ℝ) + β) /
    ((k.factorial : ℝ) * ((n + 1 - k).factorial : ℝ) *
      Real.Gamma ((k : ℝ) + α + 1) * Real.Gamma ((n + 1 - k : ℝ) + β + 1))
  have hgn_a : Real.Gamma ((n : ℝ) + α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
  have hgn_b : Real.Gamma ((n : ℝ) + β) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
  have hgk_a : Real.Gamma ((k : ℝ) + α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  have hgk_b : Real.Gamma ((n + 1 - k : ℝ) + β + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by
      have : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
      linarith)).ne'
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : ((n + 1 - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - k))
  have hGa1 : Real.Gamma ((n : ℝ) + α + 1) = ((n : ℝ) + α) * Real.Gamma ((n : ℝ) + α) :=
    Real.Gamma_add_one (by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hGa2 : Real.Gamma ((n + 1 : ℝ) + α + 1) =
      ((n : ℝ) + α + 1) * (((n : ℝ) + α) * Real.Gamma ((n : ℝ) + α)) := by
    rw [show (n + 1 : ℝ) + α + 1 = ((n : ℝ) + α + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n]), hGa1]
  have hGb1 : Real.Gamma ((n : ℝ) + β + 1) = ((n : ℝ) + β) * Real.Gamma ((n : ℝ) + β) :=
    Real.Gamma_add_one (by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hGb2 : Real.Gamma ((n + 1 : ℝ) + β + 1) =
      ((n : ℝ) + β + 1) * (((n : ℝ) + β) * Real.Gamma ((n : ℝ) + β)) := by
    rw [show (n + 1 : ℝ) + β + 1 = ((n : ℝ) + β + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n]), hGb1]
  have hc_eq : ∀ r j, j ≤ r →
      c r j = Real.Gamma ((r : ℝ) + α + 1) * Real.Gamma ((r : ℝ) + β + 1) /
        (((r - j).factorial : ℝ) * (j.factorial : ℝ) *
          Real.Gamma ((j : ℝ) + α + 1) * Real.Gamma ((r - j : ℝ) + β + 1)) := by
    intro r j hj
    simp only [c, jacobiTerm, if_pos hj]
    have h1 := gBinom_eq_Gamma_div hα r j hj
    have h2 := gBinom_eq_Gamma_div hβ r (r - j) (Nat.sub_le r j)
    rw [Nat.sub_sub_self hj] at h2
    rw [h1, h2]
    have hcast : ((r - j : ℕ) : ℝ) = (r : ℝ) - (j : ℝ) := Nat.cast_sub hj
    rw [hcast]
    ring
  have ht0 : c (n + 1) k = C * (((n : ℝ) + 1 + α) * ((n : ℝ) + α) *
      ((n : ℝ) + 1 + β) * ((n : ℝ) + β)) := by
    rw [hc_eq (n + 1) k hk]
    push_cast [Nat.cast_sub hk]
    rw [hGa2, hGb2]
    dsimp only [C]
    field_simp [hfk, hfnk, hgk_a, hgk_b]
    ring
  have ht1 : c n k = C * (((n : ℝ) + α) * ((n : ℝ) + β) *
      ((n : ℝ) + 1 - k) * ((n : ℝ) + 1 - k + β)) := by
    by_cases hkn : k ≤ n
    · rw [hc_eq n k hkn]
      have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      have hfac : ((n + 1 - k).factorial : ℝ) =
          ((n : ℝ) + 1 - k) * ((n - k).factorial : ℝ) := by
        have : n + 1 - k = (n - k) + 1 := by omega
        rw [this, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_sub hkn]
        ring
      have hgb : Real.Gamma ((n + 1 - k : ℝ) + β + 1) =
          ((n : ℝ) + 1 - k + β) * Real.Gamma ((n - k : ℝ) + β + 1) := by
        rw [show (n + 1 - k : ℝ) + β + 1 = ((n - k : ℝ) + β + 1) + 1 by ring,
          Real.Gamma_add_one (by linarith)]
        ring
      have hgb0 : Real.Gamma ((n - k : ℝ) + β + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hf0 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hdA : (n : ℝ) + 1 - k ≠ 0 := by linarith
      have hdB : (n : ℝ) + 1 - k + β ≠ 0 := by linarith
      rw [hGa1, hGb1]
      dsimp only [C]
      rw [hfac, hgb]
      field_simp [hdA, hdB, hgb0, hf0, hfk, hgk_a]
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      simp only [c, jacobiTerm, if_neg hkn]
      push_cast; ring
  have ht2 : (if 1 ≤ k then c n (k - 1) else 0) =
      C * (((n : ℝ) + α) * ((n : ℝ) + β) * (k : ℝ) * ((k : ℝ) + α)) := by
    by_cases hk1 : 1 ≤ k
    · have hkn : k - 1 ≤ n := by omega
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      rw [if_pos hk1, hc_eq n (k - 1) hkn]
      have hsub : n - (k - 1) = n + 1 - k := by omega
      have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.factorial_succ, Nat.cast_mul]
        rw [← this]
      have hga : Real.Gamma ((k : ℝ) + α + 1) =
          ((k : ℝ) + α) * Real.Gamma ((k : ℝ) + α) :=
        Real.Gamma_add_one (by linarith)
      have hga_eq : Real.Gamma (((k - 1 : ℕ) : ℝ) + α + 1) = Real.Gamma ((k : ℝ) + α) := by
        rw [Nat.cast_sub hk1, Nat.cast_one]; congr 1; ring
      have hga0 : Real.Gamma ((k : ℝ) + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hf0 : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      have hka : (k : ℝ) + α ≠ 0 := by linarith
      rw [hsub, hga_eq, Nat.cast_sub hk1, Nat.cast_one,
        show (n : ℝ) - ((k : ℝ) - 1) = (n : ℝ) + 1 - k by ring, hGa1, hGb1]
      dsimp only [C]
      rw [hfac, hga]
      field_simp [hk0, hka, hga0, hf0, hfnk, hgk_b]
    · have hk0 : k = 0 := by omega
      subst hk0
      simp
  exact ⟨ht0, ht1, ht2⟩

lemma jacobi_coeff_345 {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m k : ℕ) (hk : k ≤ m + 1 + 1) :
    jacobiTerm α β m k =
      jacobiC0 α β (m + 1) k * ((((m + 1 : ℕ) : ℝ) + 1 - k) * (((m + 1 : ℕ) : ℝ) - k) *
        (((m + 1 : ℕ) : ℝ) + 1 - k + β) * (((m + 1 : ℕ) : ℝ) - k + β)) ∧
    (if 1 ≤ k then jacobiTerm α β m (k - 1) else 0) =
      jacobiC0 α β (m + 1) k * ((k : ℝ) * (((m + 1 : ℕ) : ℝ) + 1 - k) *
        ((k : ℝ) + α) * (((m + 1 : ℕ) : ℝ) + 1 - k + β)) ∧
    (if 2 ≤ k then jacobiTerm α β m (k - 2) else 0) =
      jacobiC0 α β (m + 1) k * ((k : ℝ) * ((k : ℝ) - 1) *
        ((k : ℝ) + α) * ((k : ℝ) - 1 + α)) := by
  let n : ℕ := m + 1
  let c : ℕ → ℕ → ℝ := jacobiTerm α β
  let C : ℝ := Real.Gamma ((n : ℝ) + α) * Real.Gamma ((n : ℝ) + β) /
    ((k.factorial : ℝ) * ((n + 1 - k).factorial : ℝ) *
      Real.Gamma ((k : ℝ) + α + 1) * Real.Gamma ((n + 1 - k : ℝ) + β + 1))
  have hgn_a : Real.Gamma ((n : ℝ) + α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
  have hgn_b : Real.Gamma ((n : ℝ) + β) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
  have hgk_a : Real.Gamma ((k : ℝ) + α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  have hgk_b : Real.Gamma ((n + 1 - k : ℝ) + β + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by
      have : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
      linarith)).ne'
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : ((n + 1 - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - k))
  have hGa1 : Real.Gamma ((n : ℝ) + α + 1) = ((n : ℝ) + α) * Real.Gamma ((n : ℝ) + α) :=
    Real.Gamma_add_one (by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hGa2 : Real.Gamma ((n + 1 : ℝ) + α + 1) =
      ((n : ℝ) + α + 1) * (((n : ℝ) + α) * Real.Gamma ((n : ℝ) + α)) := by
    rw [show (n + 1 : ℝ) + α + 1 = ((n : ℝ) + α + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n]), hGa1]
  have hGb1 : Real.Gamma ((n : ℝ) + β + 1) = ((n : ℝ) + β) * Real.Gamma ((n : ℝ) + β) :=
    Real.Gamma_add_one (by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hGb2 : Real.Gamma ((n + 1 : ℝ) + β + 1) =
      ((n : ℝ) + β + 1) * (((n : ℝ) + β) * Real.Gamma ((n : ℝ) + β)) := by
    rw [show (n + 1 : ℝ) + β + 1 = ((n : ℝ) + β + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n]), hGb1]
  have hc_eq : ∀ r j, j ≤ r →
      c r j = Real.Gamma ((r : ℝ) + α + 1) * Real.Gamma ((r : ℝ) + β + 1) /
        (((r - j).factorial : ℝ) * (j.factorial : ℝ) *
          Real.Gamma ((j : ℝ) + α + 1) * Real.Gamma ((r - j : ℝ) + β + 1)) := by
    intro r j hj
    simp only [c, jacobiTerm, if_pos hj]
    have h1 := gBinom_eq_Gamma_div hα r j hj
    have h2 := gBinom_eq_Gamma_div hβ r (r - j) (Nat.sub_le r j)
    rw [Nat.sub_sub_self hj] at h2
    rw [h1, h2]
    have hcast : ((r - j : ℕ) : ℝ) = (r : ℝ) - (j : ℝ) := Nat.cast_sub hj
    rw [hcast]
    ring
  have ht3 : c m k = C * (((n : ℝ) + 1 - k) * ((n : ℝ) - k) *
      ((n : ℝ) + 1 - k + β) * ((n : ℝ) - k + β)) := by
    by_cases hkm : k ≤ m
    · rw [hc_eq m k hkm]
      have hle : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
      have hcastm : (m : ℝ) + α + 1 = (n : ℝ) + α := by dsimp [n]; push_cast; ring
      have hcastmb : (m : ℝ) + β + 1 = (n : ℝ) + β := by dsimp [n]; push_cast; ring
      have hfac : ((n + 1 - k).factorial : ℝ) =
          ((n : ℝ) + 1 - k) * (((n : ℝ) - k) * ((m - k).factorial : ℝ)) := by
        have h1 : n + 1 - k = (n - k) + 1 := by omega
        have h2 : n - k = (m - k) + 1 := by omega
        rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_succ, Nat.cast_succ, Nat.cast_sub hkm]
        dsimp [n]; push_cast; ring
      have hgb1 : Real.Gamma ((n + 1 - k : ℝ) + β + 1) =
          ((n : ℝ) + 1 - k + β) * (((n : ℝ) - k + β) * Real.Gamma ((m - k : ℝ) + β + 1)) := by
        have h1 := Real.Gamma_add_one (show (n : ℝ) - k + β + 1 ≠ 0 by
          dsimp [n]; push_cast; linarith)
        have h2 := Real.Gamma_add_one (show (m : ℝ) - k + β + 1 ≠ 0 by linarith)
        rw [show (n + 1 - k : ℝ) + β + 1 = ((n : ℝ) - k + β + 1) + 1 by ring, h1,
          show (n : ℝ) - k + β + 1 = ((m : ℝ) - k + β + 1) + 1 by dsimp [n]; push_cast; ring,
          h2]
        dsimp [n]; push_cast; ring
      have hgb0 : Real.Gamma ((m - k : ℝ) + β + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hf0 : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hdA : (n : ℝ) + 1 - k ≠ 0 := by dsimp [n]; push_cast; linarith
      have hdB : (n : ℝ) - k ≠ 0 := by dsimp [n]; push_cast; linarith
      have hdC : (n : ℝ) + 1 - k + β ≠ 0 := by dsimp [n]; push_cast; linarith
      have hdD : (n : ℝ) - k + β ≠ 0 := by dsimp [n]; push_cast; linarith
      rw [hcastm, hcastmb]
      dsimp only [C]
      rw [hfac, hgb1]
      field_simp [hdA, hdB, hdC, hdD, hgb0, hf0, hfk, hgk_a]
    · simp only [c, jacobiTerm, if_neg hkm]
      have hcases : k = n ∨ k = n + 1 := by omega
      rcases hcases with rfl | rfl <;> (push_cast; ring)
  have ht4 : (if 1 ≤ k then c m (k - 1) else 0) =
      C * ((k : ℝ) * ((n : ℝ) + 1 - k) * ((k : ℝ) + α) * ((n : ℝ) + 1 - k + β)) := by
    by_cases hk1 : 1 ≤ k
    · by_cases hkm : k - 1 ≤ m
      · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k ≤ n by omega)
        rw [if_pos hk1, hc_eq m (k - 1) hkm]
        have hcastm : (m : ℝ) + α + 1 = (n : ℝ) + α := by dsimp [n]; push_cast; ring
        have hcastmb : (m : ℝ) + β + 1 = (n : ℝ) + β := by dsimp [n]; push_cast; ring
        have hsub : m - (k - 1) = n - k := by omega
        have hfac1 : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.factorial_succ, Nat.cast_mul]
          rw [← this]
        have hfac2 : ((n + 1 - k).factorial : ℝ) =
            ((n : ℝ) + 1 - k) * ((n - k).factorial : ℝ) := by
          have : n + 1 - k = (n - k) + 1 := by omega
          rw [this, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
            Nat.cast_sub (show k ≤ n by omega)]
          ring
        have hga : Real.Gamma ((k : ℝ) + α + 1) = ((k : ℝ) + α) * Real.Gamma ((k : ℝ) + α) :=
          Real.Gamma_add_one (by linarith)
        have hga_eq : Real.Gamma (((k - 1 : ℕ) : ℝ) + α + 1) = Real.Gamma ((k : ℝ) + α) := by
          rw [Nat.cast_sub hk1, Nat.cast_one]; congr 1; ring
        have hgb : Real.Gamma ((n + 1 - k : ℝ) + β + 1) =
            ((n : ℝ) + 1 - k + β) * Real.Gamma ((n - k : ℝ) + β + 1) := by
          rw [show (n + 1 - k : ℝ) + β + 1 = ((n - k : ℝ) + β + 1) + 1 by ring,
            Real.Gamma_add_one (by linarith)]
          ring
        have hgb_eq : Real.Gamma ((m : ℝ) - ((k - 1 : ℕ) : ℝ) + β + 1) =
            Real.Gamma ((n - k : ℝ) + β + 1) := by
          rw [Nat.cast_sub hk1, Nat.cast_one]; congr 1; dsimp [n]; push_cast; ring
        have hga0 : Real.Gamma ((k : ℝ) + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
        have hgb0 : Real.Gamma ((n - k : ℝ) + β + 1) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by linarith)).ne'
        have hf1 : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hk0 : (k : ℝ) ≠ 0 := by linarith
        have hka : (k : ℝ) + α ≠ 0 := by linarith
        have hdA : (n : ℝ) + 1 - k ≠ 0 := by linarith
        have hdB : (n : ℝ) + 1 - k + β ≠ 0 := by linarith
        rw [hcastm, hcastmb, hsub, hga_eq, hgb_eq]
        dsimp only [C]
        rw [hfac1, hfac2, hga, hgb]
        field_simp [hk0, hka, hdA, hdB, hga0, hgb0, hf1, hf2]
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        simp only [if_pos hk1, c, jacobiTerm, if_neg hkm]
        push_cast; ring
    · have hk0 : k = 0 := by omega
      subst hk0
      simp
  have ht5 : (if 2 ≤ k then c m (k - 2) else 0) =
      C * ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + α) * ((k : ℝ) - 1 + α)) := by
    by_cases hk2 : 2 ≤ k
    · have hkm : k - 2 ≤ m := by omega
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      rw [if_pos hk2, hc_eq m (k - 2) hkm]
      have hcastm : (m : ℝ) + α + 1 = (n : ℝ) + α := by dsimp [n]; push_cast; ring
      have hcastmb : (m : ℝ) + β + 1 = (n : ℝ) + β := by dsimp [n]; push_cast; ring
      have hsub : m - (k - 2) = n + 1 - k := by omega
      have hsubR : (m : ℝ) - ((k - 2 : ℕ) : ℝ) = (n : ℝ) + 1 - k := by
        rw [Nat.cast_sub hk2, Nat.cast_ofNat]
        dsimp [n]; push_cast; ring
      have hfac : (k.factorial : ℝ) =
          (k : ℝ) * (((k : ℝ) - 1) * ((k - 2).factorial : ℝ)) := by
        have h1 : k = (k - 1) + 1 := by omega
        have h2 : k - 1 = (k - 2) + 1 := by omega
        conv_lhs => rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_mul]
        rw [← h2, ← h1, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
      have hga : Real.Gamma ((k : ℝ) + α + 1) =
          ((k : ℝ) + α) * (((k : ℝ) - 1 + α) * Real.Gamma ((k : ℝ) - 1 + α)) := by
        have h1 := Real.Gamma_add_one (show (k : ℝ) + α ≠ 0 by linarith)
        have h2 := Real.Gamma_add_one (show (k : ℝ) - 1 + α ≠ 0 by linarith)
        rw [h1, show (k : ℝ) + α = ((k : ℝ) - 1 + α) + 1 by ring, h2]
      have hga_eq : Real.Gamma (((k - 2 : ℕ) : ℝ) + α + 1) = Real.Gamma ((k : ℝ) - 1 + α) := by
        rw [Nat.cast_sub hk2, Nat.cast_ofNat]; congr 1; ring
      have hga0 : Real.Gamma ((k : ℝ) - 1 + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hf0 : ((k - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
      have hka0 : (k : ℝ) + α ≠ 0 := by linarith
      have hka1 : (k : ℝ) - 1 + α ≠ 0 := by linarith
      rw [hcastm, hcastmb, hsub, hsubR, hga_eq]
      dsimp only [C]
      rw [hfac, hga]
      field_simp [hk0, hk1, hka0, hka1, hga0, hf0, hfnk, hgk_b]
    · simp only [if_neg hk2]
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl <;> (push_cast; ring)
  exact ⟨ht3, ht4, ht5⟩

lemma jacobi_threeTermRec {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ThreeTermRec (jacobi α β) (jacobiA α β) (jacobiB α β) (jacobiC α β) := by
  have hab2 : 0 < α + β + 2 := by linarith
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · funext y; simp [jacobi, gBinom_zero]
  · intro n
    cases n with
    | zero => exact (div_pos two_pos hab2).ne'
    | succ n =>
      unfold jacobiA
      have h1 : (0 : ℝ) < (n + 1 : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (n + 1 : ℝ) + α + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h3 : (0 : ℝ) < 2 * (n + 1 : ℝ) + α + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h4 : (0 : ℝ) < 2 * (n + 1 : ℝ) + α + β + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      positivity
  · intro n
    have ha_pos : 0 < jacobiA α β n := by
      cases n with
      | zero => exact div_pos two_pos hab2
      | succ n =>
        unfold jacobiA
        have h1 : (0 : ℝ) < (n + 1 : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < (n + 1 : ℝ) + α + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h3 : (0 : ℝ) < 2 * (n + 1 : ℝ) + α + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h4 : (0 : ℝ) < 2 * (n + 1 : ℝ) + α + β + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        positivity
    have hc_pos : 0 < jacobiC α β (n + 1) := by
      unfold jacobiC
      have h1 : (0 : ℝ) < (n + 1 : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : (0 : ℝ) < (n + 1 : ℝ) + β := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h3 : (0 : ℝ) < 2 * (n + 1 : ℝ) + α + β := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h4 : (0 : ℝ) < 2 * (n + 1 : ℝ) + α + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      positivity
    exact mul_pos ha_pos hc_pos
  · intro n y
    cases n with
    | zero =>
      simp only [jacobi, jacobiA, jacobiB, jacobiC, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, Nat.sub_self, Nat.sub_zero, gBinom_zero, gBinom_one, pow_zero, pow_one,
        mul_one, one_mul, zero_mul, add_zero, Nat.cast_zero, Nat.cast_one]
      field_simp [hab2.ne']
      ring
    | succ m =>
      let n : ℕ := m + 1
      let A : ℝ := (y - 1) / 2
      let B : ℝ := (y + 1) / 2
      have hBA : B - A = 1 := by dsimp [A, B]; ring
      have hBAy : B + A = y := by dsimp [A, B]; ring
      let c : ℕ → ℕ → ℝ := jacobiTerm α β
      have hjac : ∀ r, jacobi α β r y = ∑ k ∈ Finset.range (r + 1), c r k * A ^ k * B ^ (r - k) := by
        intro r
        unfold jacobi
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range, Nat.lt_succ_iff] at hk
        simp only [c, jacobiTerm, if_pos hk, A, B]
      have hBmul : ∀ r, B * jacobi α β r y =
          ∑ k ∈ Finset.range (r + 2), c r k * A ^ k * B ^ (r + 1 - k) := by
        intro r
        rw [hjac r, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_range_succ]
        have hlast : c r (r + 1) = 0 := if_neg (by omega)
        rw [hlast, zero_mul, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range, Nat.lt_succ_iff] at hk
        rw [show r + 1 - k = (r - k) + 1 by omega, pow_succ]
        ring
      have hAmul : ∀ r, A * jacobi α β r y =
          ∑ k ∈ Finset.range (r + 2),
            (if 1 ≤ k then c r (k - 1) else 0) * A ^ k * B ^ (r + 1 - k) := by
        intro r
        rw [hjac r, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_range_succ']
        have h0 : (if 1 ≤ (0 : ℕ) then c r (0 - 1) else 0) = 0 := if_neg (by omega)
        rw [h0, zero_mul, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
          Nat.succ_sub_succ, Nat.sub_zero, pow_succ]
        ring
      have hB2mul : B ^ 2 * jacobi α β m y =
          ∑ k ∈ Finset.range (n + 2), c m k * A ^ k * B ^ (n + 1 - k) := by
        rw [sq, mul_assoc, hBmul m, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_range_succ]
        have hlast : c m (n + 1) = 0 := if_neg (by omega)
        rw [hlast, zero_mul, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        by_cases hkm : k ≤ m
        · rw [show n + 1 - k = (m + 1 - k) + 1 by omega, pow_succ]; ring
        · simp [c, jacobiTerm, if_neg hkm]
      have hABmul : A * B * jacobi α β m y =
          ∑ k ∈ Finset.range (n + 2),
            (if 1 ≤ k then c m (k - 1) else 0) * A ^ k * B ^ (n + 1 - k) := by
        rw [mul_assoc, hBmul m, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_range_succ']
        have h0 : (if 1 ≤ (0 : ℕ) then c m (0 - 1) else 0) = 0 := if_neg (by omega)
        rw [h0, zero_mul, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro k _
        simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
          show n + 1 - (k + 1) = m + 1 - k by omega, pow_succ]
        ring
      have hA2mul : A ^ 2 * jacobi α β m y =
          ∑ k ∈ Finset.range (n + 2),
            (if 2 ≤ k then c m (k - 2) else 0) * A ^ k * B ^ (n + 1 - k) := by
        rw [sq, mul_assoc, hAmul m, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_range_succ']
        have h0 : (if 2 ≤ (0 : ℕ) then c m (0 - 2) else 0) = 0 := if_neg (by omega)
        rw [h0, zero_mul, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : 1 ≤ k
        · simp only [hk, show 2 ≤ k + 1 by omega, ↓reduceIte,
            show k + 1 - 2 = k - 1 by omega,
            show n + 1 - (k + 1) = m + 1 - k by omega, pow_succ]
          ring
        · simp only [hk, show ¬(2 ≤ k + 1) by omega, ↓reduceIte, zero_mul, mul_zero]
      have hGoal : jacobiA α β n * jacobi α β (n + 1) y +
          (jacobiB α β n - y) * jacobi α β n y + jacobiC α β n * jacobi α β m y = 0 := by
        have h1 : (jacobiB α β n - y) * jacobi α β n y =
            (jacobiB α β n - 1) * (B * jacobi α β n y) -
              (jacobiB α β n + 1) * (A * jacobi α β n y) := by
          linear_combination (jacobiB α β n * jacobi α β n y) * hBA.symm -
            (jacobi α β n y) * hBAy
        have h2 : jacobiC α β n * jacobi α β m y =
            jacobiC α β n * (B ^ 2 * jacobi α β m y) -
              2 * jacobiC α β n * (A * B * jacobi α β m y) +
              jacobiC α β n * (A ^ 2 * jacobi α β m y) := by
          have hsq : B ^ 2 - 2 * (A * B) + A ^ 2 = 1 := by
            linear_combination (B - A + 1) * hBA
          linear_combination -(jacobiC α β n * jacobi α β m y) * hsq
        rw [h1, h2, hjac (n + 1), hBmul n, hAmul n, hB2mul, hABmul, hA2mul]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_range, Nat.lt_succ_iff] at hk
        have hfact : jacobiA α β n * (c (n + 1) k * A ^ k * B ^ (n + 1 - k)) +
            ((jacobiB α β n - 1) * (c n k * A ^ k * B ^ (n + 1 - k)) -
              (jacobiB α β n + 1) * ((if 1 ≤ k then c n (k - 1) else 0) * A ^ k * B ^ (n + 1 - k))) +
            (jacobiC α β n * (c m k * A ^ k * B ^ (n + 1 - k)) -
              2 * jacobiC α β n * ((if 1 ≤ k then c m (k - 1) else 0) * A ^ k * B ^ (n + 1 - k)) +
              jacobiC α β n * ((if 2 ≤ k then c m (k - 2) else 0) * A ^ k * B ^ (n + 1 - k))) =
            (jacobiA α β n * c (n + 1) k +
              (jacobiB α β n - 1) * c n k -
              (jacobiB α β n + 1) * (if 1 ≤ k then c n (k - 1) else 0) +
              jacobiC α β n * (c m k - 2 * (if 1 ≤ k then c m (k - 1) else 0) +
                (if 2 ≤ k then c m (k - 2) else 0))) * (A ^ k * B ^ (n + 1 - k)) := by ring
        rw [hfact]
        suffices hcoef : jacobiA α β n * c (n + 1) k +
            (jacobiB α β n - 1) * c n k -
            (jacobiB α β n + 1) * (if 1 ≤ k then c n (k - 1) else 0) +
            jacobiC α β n * (c m k - 2 * (if 1 ≤ k then c m (k - 1) else 0) +
              (if 2 ≤ k then c m (k - 2) else 0)) = 0 by rw [hcoef, zero_mul]
        obtain ⟨ht0, ht1, ht2⟩ := jacobi_coeff_012 hα hβ m k hk
        obtain ⟨ht3, ht4, ht5⟩ := jacobi_coeff_345 hα hβ m k hk
        have hd1 : 2 * ((m : ℝ) + 1) + α + β ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hd2 : 2 * ((m : ℝ) + 1) + α + β + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hd3 : 2 * ((m : ℝ) + 1) + α + β + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hpoly := jacobi_poly_id α β (m : ℝ) (k : ℝ) hd1 hd2 hd3
        have hn_eq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        change jacobiA α β (m + 1) * jacobiTerm α β (m + 1 + 1) k +
            (jacobiB α β (m + 1) - 1) * jacobiTerm α β (m + 1) k -
            (jacobiB α β (m + 1) + 1) * (if 1 ≤ k then jacobiTerm α β (m + 1) (k - 1) else 0) +
            jacobiC α β (m + 1) * (jacobiTerm α β m k -
              2 * (if 1 ≤ k then jacobiTerm α β m (k - 1) else 0) +
              (if 2 ≤ k then jacobiTerm α β m (k - 2) else 0)) = 0
        rw [ht0, ht1, ht2, ht3, ht4, ht5, hn_eq]
        unfold jacobiA jacobiB jacobiC
        linear_combination jacobiC0 α β (m + 1) k * hpoly
      simp only [Nat.add_sub_cancel]
      linarith

lemma jacobi_KM {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    KM (jacobiQ α β) (jacobiLam α β) (jacobiMu α β) := by
  have hT := jacobi_threeTermRec hα hβ
  have hcond : ∀ n, jacobi α β n 1 ≠ 0 ∧
      0 < jacobiA α β n * jacobi α β (n + 1) 1 / (2 * jacobi α β n 1) := by
    intro n
    rw [jacobi_eval_one, jacobi_eval_one]
    have hp0 := gBinom_pos hα n n le_rfl
    have hp1 := gBinom_pos hα (n + 1) (n + 1) le_rfl
    have ha_pos : 0 < jacobiA α β n := by
      cases n with
      | zero => unfold jacobiA; exact div_pos two_pos (by linarith)
      | succ n =>
        unfold jacobiA
        have h2 : (0 : ℝ) < (n + 1 : ℝ) + α + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h3 : (0 : ℝ) < 2 * (n + 1 : ℝ) + α + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h4 : (0 : ℝ) < 2 * (n + 1 : ℝ) + α + β + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        positivity
    exact ⟨hp0.ne', div_pos (mul_pos ha_pos hp1) (by positivity)⟩
  obtain ⟨scale, lam, mu, hKM⟩ := (part1 _ _ _ _ hT 1 2 two_ne_zero).1.mpr hcond
  have hu := (part1 _ _ _ _ hT 1 2 two_ne_zero).2 scale lam mu hKM
  have hQ_eq : (fun n x => scale n * jacobi α β n (1 - 2 * x)) = jacobiQ α β := by
    funext n x
    rw [(hu n).2.1, jacobi_eval_one, jacobiQ]
    ring
  have hlam_eq : lam = jacobiLam α β := by
    funext n
    rw [(hu n).2.2.1, jacobi_eval_one, jacobi_eval_one]
    have hsucc := gBinom_self_succ hα n
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring, hsucc]
    have hp0 := (gBinom_pos hα n n le_rfl).ne'
    cases n with
    | zero =>
      unfold jacobiA jacobiLam
      simp only [Nat.cast_zero, zero_add, gBinom_zero]
      field_simp [(show α + β + 2 ≠ 0 by linarith)]
    | succ m =>
      unfold jacobiA jacobiLam
      push_cast
      have hd1 : 2 * ((m : ℝ) + 1) + α + β + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hd2 : 2 * ((m : ℝ) + 1) + α + β + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hmp : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
      have hp0' : gBinom ((m : ℝ) + 1 + α) (m + 1) ≠ 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hp0
      field_simp [hp0', hd1, hd2, hmp]
  have hmu_eq : mu = jacobiMu α β := by
    funext n
    rw [(hu n).2.2.2.1]
    cases n with
    | zero => simp [jacobiC, jacobiMu]
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [jacobi_eval_one, jacobi_eval_one]
      have hsucc := gBinom_self_succ hα m
      rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring, hsucc]
      have hp0 := (gBinom_pos hα m m le_rfl).ne'
      unfold jacobiC jacobiMu
      push_cast
      have hd1 : 2 * ((m : ℝ) + 1) + α + β ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hd2 : 2 * ((m : ℝ) + 1) + α + β + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hma : (m : ℝ) + α + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hmp : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hp0, hd1, hd2, hma, hmp]
      ring
  rwa [hQ_eq, hlam_eq, hmu_eq] at hKM

lemma jacobi_sum_le_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    jacobiLam α β n + jacobiMu α β n ≤ 1 := by
  cases n with
  | zero =>
    unfold jacobiLam jacobiMu
    rw [add_zero, div_le_one (by linarith)]
    linarith
  | succ m =>
    unfold jacobiLam jacobiMu
    have hu : 0 < α + 1 := by linarith
    have hv : 0 < β + 1 := by linarith
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hd0 : 0 < 2 * (m + 1 : ℝ) + α + β := by linarith
    have hd1 : 0 < 2 * (m + 1 : ℝ) + α + β + 1 := by linarith
    have hd2 : 0 < 2 * (m + 1 : ℝ) + α + β + 2 := by linarith
    rw [le_iff_eq_or_lt]
    right
    rw [← sub_pos]
    have hnum_pos : 0 < 2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) * ((α + 1) + (β + 1) + 1) +
        (β + 1) ^ 2 + (α + 1) * (β + 1) + 2 * (α + 1) := by positivity
    have hdiff : 1 - ((((m + 1 : ℝ) + α + 1) * ((m + 1 : ℝ) + α + β + 1)) /
          ((2 * (m + 1 : ℝ) + α + β + 1) * (2 * (m + 1 : ℝ) + α + β + 2)) +
        ((m + 1 : ℝ) * ((m + 1 : ℝ) + β)) /
          ((2 * (m + 1 : ℝ) + α + β) * (2 * (m + 1 : ℝ) + α + β + 1))) =
        (2 * (m : ℝ) ^ 2 + 2 * (m : ℝ) * ((α + 1) + (β + 1) + 1) +
          (β + 1) ^ 2 + (α + 1) * (β + 1) + 2 * (α + 1)) /
          ((2 * (m + 1 : ℝ) + α + β) * (2 * (m + 1 : ℝ) + α + β + 2)) := by
      have hne0 := hd0.ne'
      have hne1 := hd1.ne'
      have hne2 := hd2.ne'
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hne0 hne1) hne2)
      field_simp [hne0, hne1, hne2]
      ring
    rw [hdiff]
    exact div_pos hnum_pos (mul_pos hd0 hd2)

lemma real_betaIntegral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (fun x : ℝ => x ^ (u - 1) * (1 - x) ^ (v - 1)) volume 0 1 ∧
    (∫ x in (0 : ℝ)..1, x ^ (u - 1) * (1 - x) ^ (v - 1)) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  have hc := Complex.betaIntegral_convergent (u := (u : ℂ)) (v := (v : ℂ))
    (by simpa using hu) (by simpa using hv)
  have heq_ae : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ((x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)) =
        ((x ^ (u - 1) * (1 - x) ^ (v - 1) : ℝ) : ℂ) := by
    intro x hx
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow (by linarith [hx.2])]
    simp
  have hint_c : IntervalIntegrable (fun x : ℝ => ((x ^ (u - 1) * (1 - x) ^ (v - 1) : ℝ) : ℂ))
      volume 0 1 := by
    refine hc.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      MeasureTheory.ae_restrict_of_ae (show ∀ᵐ x : ℝ, x ≠ 1 by
        simp [ae_iff])] with x hx hx1
    rw [Set.uIoc_of_le zero_le_one] at hx
    exact heq_ae x ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  have hint_r : IntervalIntegrable (fun x : ℝ => x ^ (u - 1) * (1 - x) ^ (v - 1)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint_c ⊢
    exact Complex.reCLM.integrable_comp hint_c
  refine ⟨hint_r, ?_⟩
  have hval := Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ)
    (by simpa using hu) (by simpa using hv)
  have hbeta_eq : Complex.betaIntegral (u : ℂ) (v : ℂ) =
      ((∫ x in (0 : ℝ)..1, x ^ (u - 1) * (1 - x) ^ (v - 1) : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ x : ℝ, x ≠ 1 by simp [ae_iff]] with x hx1 hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    exact heq_ae x ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  rw [hbeta_eq, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div] at hval
  exact Complex.ofReal_injective hval

lemma jacobi_mean_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, jacobiQ α β n x * betaWeight α β x) =
      if n = 0 then 1 else 0 := by
  have hBpos : 0 < Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 2) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith))
  have hterm : ∀ k ∈ Finset.range (n + 1),
      IntervalIntegrable (fun x : ℝ =>
        (-1 : ℝ) ^ k * gBinom ((n : ℝ) + α) (n - k) * gBinom ((n : ℝ) + β) k *
          (x ^ ((k : ℝ) + α) * (1 - x) ^ (((n - k : ℕ) : ℝ) + β))) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1,
        (-1 : ℝ) ^ k * gBinom ((n : ℝ) + α) (n - k) * gBinom ((n : ℝ) + β) k *
          (x ^ ((k : ℝ) + α) * (1 - x) ^ (((n - k : ℕ) : ℝ) + β))) =
      (-1 : ℝ) ^ k * (n.choose k : ℝ) *
        (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
          ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + α + β + 2))) := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    have hbu := real_betaIntegral (u := (k : ℝ) + α + 1) (v := ((n - k : ℕ) : ℝ) + β + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith [Nat.cast_nonneg (α := ℝ) (n - k)])
    simp only [add_sub_cancel_right] at hbu
    refine ⟨hbu.1.const_mul _, ?_⟩
    rw [intervalIntegral.integral_const_mul, hbu.2]
    have h1 := gBinom_mul_Gamma hα n k hk
    have h2 := gBinom_mul_Gamma hβ n (n - k) (Nat.sub_le n k)
    rw [Nat.sub_sub_self hk] at h2
    have hadd : ((k : ℝ) + α + 1) + (((n - k : ℕ) : ℝ) + β + 1) = (n : ℝ) + α + β + 2 := by
      rw [Nat.cast_sub hk]; ring
    rw [hadd]
    have hch : ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
        (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have hf1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hf2 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hg : Real.Gamma ((n : ℝ) + α + β + 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
    have hmul : gBinom ((n : ℝ) + α) (n - k) * gBinom ((n : ℝ) + β) k *
        (Real.Gamma ((k : ℝ) + α + 1) * Real.Gamma (((n - k : ℕ) : ℝ) + β + 1)) =
        (Real.Gamma ((n : ℝ) + α + 1) / ((n - k).factorial : ℝ)) *
          (Real.Gamma ((n : ℝ) + β + 1) / (k.factorial : ℝ)) := by
      rw [← h1, ← h2]; ring
    have hgoal : gBinom ((n : ℝ) + α) (n - k) * gBinom ((n : ℝ) + β) k *
        (Real.Gamma ((k : ℝ) + α + 1) * Real.Gamma (((n - k : ℕ) : ℝ) + β + 1) /
          Real.Gamma ((n : ℝ) + α + β + 2)) =
        (n.choose k : ℝ) * (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
          ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + α + β + 2))) := by
      rw [mul_div_assoc', hmul]
      field_simp [hf1, hf2, hfn, hg]
      rw [← hch]; ring
    calc (-1 : ℝ) ^ k * gBinom ((n : ℝ) + α) (n - k) * gBinom ((n : ℝ) + β) k *
          (Real.Gamma ((k : ℝ) + α + 1) * Real.Gamma (((n - k : ℕ) : ℝ) + β + 1) /
            Real.Gamma ((n : ℝ) + α + β + 2))
        = (-1 : ℝ) ^ k * (gBinom ((n : ℝ) + α) (n - k) * gBinom ((n : ℝ) + β) k *
          (Real.Gamma ((k : ℝ) + α + 1) * Real.Gamma (((n - k : ℕ) : ℝ) + β + 1) /
            Real.Gamma ((n : ℝ) + α + β + 2))) := by ring
      _ = _ := by rw [hgoal]; ring
  have hjac_int : (∫ x in (0 : ℝ)..1, jacobi α β n (1 - 2 * x) * (x ^ α * (1 - x) ^ β)) =
      (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ)) *
        (Real.Gamma ((n : ℝ) + α + 1) * Real.Gamma ((n : ℝ) + β + 1) /
          ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + α + β + 2))) := by
    have hrew : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        jacobi α β n (1 - 2 * x) * (x ^ α * (1 - x) ^ β) =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * gBinom ((n : ℝ) + α) (n - k) * gBinom ((n : ℝ) + β) k *
              (x ^ ((k : ℝ) + α) * (1 - x) ^ (((n - k : ℕ) : ℝ) + β)) := by
      intro x hx
      unfold jacobi
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [show (1 - 2 * x - 1) / 2 = -x by ring, show (1 - 2 * x + 1) / 2 = 1 - x by ring,
        neg_pow, Real.rpow_add hx.1, Real.rpow_add (by linarith [hx.2]),
        Real.rpow_natCast, Real.rpow_natCast]
      ring
    have hcongr : (∫ x in (0 : ℝ)..1, jacobi α β n (1 - 2 * x) * (x ^ α * (1 - x) ^ β)) =
        ∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * gBinom ((n : ℝ) + α) (n - k) * gBinom ((n : ℝ) + β) k *
            (x ^ ((k : ℝ) + α) * (1 - x) ^ (((n - k : ℕ) : ℝ) + β)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ x : ℝ, x ≠ 1 by simp [ae_iff]] with x hx1 hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      exact hrew x ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    rw [hcongr, intervalIntegral.integral_finset_sum (fun k hk => (hterm k hk).1)]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk => (hterm k hk).2
  have hQ_rew : (∫ x in (0 : ℝ)..1, jacobiQ α β n x * betaWeight α β x) =
      (1 / (gBinom ((n : ℝ) + α) n *
        (Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 2)))) *
      (∫ x in (0 : ℝ)..1, jacobi α β n (1 - 2 * x) * (x ^ α * (1 - x) ^ β)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x
    unfold jacobiQ betaWeight
    ring
  rw [hQ_rew, hjac_int]
  have halt : ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) =
      if n = 0 then 1 else 0 := by
    have h := add_pow (-1 : ℝ) 1 n
    simp only [one_pow, mul_one, neg_add_cancel] at h
    have hsum : ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) = (0 : ℝ) ^ n := by
      rw [← h]
    rw [hsum]
    cases n with
    | zero => simp
    | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
  rw [halt]
  cases n with
  | zero =>
    simp only [↓reduceIte, Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul,
      gBinom_zero]
    have hga : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hgb : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hgab : Real.Gamma (α + β + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hga, hgb, hgab]
  | succ n => simp

lemma ortho_from_km_mean_zero {Q : ℕ → ℝ → ℝ} {lam mu : ℕ → ℝ} {ν : Measure ℝ}
    (hKM : KM Q lam mu)
    (hint : ∀ m n, Integrable (fun x => Q m x * Q n x) ν ∧
      Integrable (fun x => x * (Q m x * Q n x)) ν)
    (hmean : ∀ n, (∫ x, Q n x ∂ν) = if n = 0 then 1 else 0) :
    ∀ m n, (∫ x, Q m x * Q n x ∂ν) = if m = n then 1 / piCoeff lam mu n else 0 := by
  obtain ⟨hQ0, hmu0, hlam, hmu, hrec⟩ := hKM
  let I : ℕ → ℕ → ℝ := fun m n => ∫ x, Q m x * Q n x ∂ν
  have hsymm : ∀ m n, I m n = I n m := fun m n => by
    dsimp only [I]; congr 1; funext x; ring
  have hbal : ∀ m n,
      lam m * I (m + 1) n - (lam m + mu m) * I m n + mu m * I (m - 1) n =
      lam n * I m (n + 1) - (lam n + mu n) * I m n + mu n * I m (n - 1) := by
    intro m n
    have hside : ∀ a b,
        lam a * I (a + 1) b - (lam a + mu a) * I a b + mu a * I (a - 1) b =
        -(∫ x, x * (Q a x * Q b x) ∂ν) := by
      intro a b
      dsimp only [I]
      have hsub := MeasureTheory.integral_sub ((hint (a + 1) b).1.const_mul (lam a))
        ((hint a b).1.const_mul (lam a + mu a))
      have hadd := MeasureTheory.integral_add
        (((hint (a + 1) b).1.const_mul (lam a)).sub ((hint a b).1.const_mul (lam a + mu a)))
        ((hint (a - 1) b).1.const_mul (mu a))
      dsimp only [Pi.add_apply, Pi.sub_apply] at hsub hadd
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_neg,
        ← hsub, ← hadd]
      congr 1; funext x
      have r := hrec a x
      linear_combination Q b x * r
    rw [hside m n, hsymm m (n + 1), hsymm m n, hsymm m (n - 1), hside n m]
    congr 1; congr 1; funext x; ring
  have hortho_lt : ∀ m n, m < n → I m n = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro n hmn
      cases m with
      | zero =>
        dsimp only [I]
        rw [hQ0]
        simp only [one_mul, hmean n, if_neg (show n ≠ 0 by omega)]
      | succ m =>
        have e := hbal m n
        have h1 : I m n = 0 := ih m (by omega) n (by omega)
        have h2 : mu m * I (m - 1) n = 0 := by
          cases m with
          | zero => simp [hmu0]
          | succ k =>
            simp only [Nat.add_sub_cancel]
            rw [ih k (by omega) n (by omega), mul_zero]
        have h3 : I m (n + 1) = 0 := ih m (by omega) (n + 1) (by omega)
        have h4 : I m (n - 1) = 0 := ih m (by omega) (n - 1) (by omega)
        rw [h1, h2, h3, h4] at e
        have h0 : lam m * I (m + 1) n = 0 := by linarith
        exact (mul_eq_zero.mp h0).resolve_left (hlam m).ne'
  have hdiag : ∀ n, I n n = 1 / piCoeff lam mu n := by
    intro n
    induction n with
    | zero =>
      dsimp only [I]
      have h0 := hmean 0
      simp only [↓reduceIte] at h0
      rw [hQ0] at h0 ⊢
      simpa [piCoeff] using h0
    | succ n ih =>
      have e := hbal n (n + 1)
      have h1 : I n (n + 1) = 0 := hortho_lt n (n + 1) (by omega)
      have h2 : mu n * I (n - 1) (n + 1) = 0 := by
        cases n with
        | zero => simp [hmu0]
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [hortho_lt k (k + 2) (by omega), mul_zero]
      have h3 : I n (n + 2) = 0 := hortho_lt n (n + 2) (by omega)
      rw [h1, h2, h3, Nat.add_sub_cancel, ih] at e
      have hstep : lam n * I (n + 1) (n + 1) = mu (n + 1) * (1 / piCoeff lam mu n) := by linarith
      rw [piCoeff]
      have hl := (hlam n).ne'
      have hm := (hmu n).ne'
      have hpi := (piCoeff_pos hlam hmu n).ne'
      field_simp at hstep ⊢
      linarith
  intro m n
  change I m n = _
  rcases lt_trichotomy m n with h | rfl | h
  · rw [if_neg h.ne, hortho_lt m n h]
  · rw [if_pos rfl, hdiag m]
  · rw [if_neg h.ne', hsymm, hortho_lt n m h]

lemma part3_jacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ThreeTermRec (jacobi α β) (jacobiA α β) (jacobiB α β) (jacobiC α β) ∧
    KM (jacobiQ α β) (jacobiLam α β) (jacobiMu α β) ∧
    (∀ n, jacobiLam α β n + jacobiMu α β n ≤ 1) ∧
    (∀ k m n, walk (jacobiLam α β) (jacobiMu α β) 1 k m n =
      piCoeff (jacobiLam α β) (jacobiMu α β) n *
        ∫ x in (0 : ℝ)..1, (1 - x) ^ k * (jacobiQ α β m x * jacobiQ α β n x) *
          betaWeight α β x) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ m n, transition (jacobiLam α β) (jacobiMu α β) 1 t m n =
      piCoeff (jacobiLam α β) (jacobiMu α β) n *
        ∫ x in (0 : ℝ)..1, Real.exp (-t * x) * (jacobiQ α β m x * jacobiQ α β n x) *
          betaWeight α β x) := by
  have hT := jacobi_threeTermRec hα hβ
  have hKM := jacobi_KM hα hβ
  have hbdd := jacobi_sum_le_one hα hβ
  have hBpos : 0 < Real.Gamma (α + 1) * Real.Gamma (β + 1) / Real.Gamma (α + β + 2) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith))
  have hw_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ betaWeight α β x := fun x hx => by
    unfold betaWeight
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
      (Real.rpow_nonneg (by linarith [hx.2]) _)) hBpos.le
  have hbu := real_betaIntegral (u := α + 1) (v := β + 1) (by linarith) (by linarith)
  simp only [add_sub_cancel_right] at hbu
  have hw_int : IntegrableOn (betaWeight α β) (Set.Ioo (0 : ℝ) 1) volume := by
    have h1 : IntegrableOn (fun x : ℝ => x ^ α * (1 - x) ^ β) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hbu.1
    exact (h1.mono_set Set.Ioo_subset_Ioc_self).div_const _
  have hw_int_val : (∫ x in Set.Ioo (0 : ℝ) 1, betaWeight α β x) = 1 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have h0 := jacobi_mean_zero hα hβ 0
    simpa [jacobiQ, jacobi, gBinom_zero] using h0
  let wNN : ℝ → NNReal := fun x => Real.toNNReal (betaWeight α β x)
  let ν : Measure ℝ := (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity (fun x => (wNN x : ENNReal))
  have hw_meas : Measurable (betaWeight α β) := by
    unfold betaWeight; fun_prop
  have hwNN_meas : Measurable wNN := hw_meas.real_toNNReal
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlint : ∫⁻ x in Set.Ioo (0 : ℝ) 1, (wNN x : ENNReal) =
        ENNReal.ofReal (∫ x in Set.Ioo (0 : ℝ) 1, betaWeight α β x) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hw_int
        (ae_restrict_of_forall_mem measurableSet_Ioo hw_nonneg)]
      apply lintegral_congr
      intro x
      simp [wNN, ENNReal.ofReal]
    rw [hlint, hw_int_val, ENNReal.ofReal_one]
  have hν_supp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl]
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)ᶜ :=
      Set.disjoint_compl_right_iff_subset.mpr Set.Ioo_subset_Icc_self
    rw [Measure.restrict_restrict measurableSet_Icc.compl,
      Set.inter_comm, hdisj.inter_eq, Measure.restrict_empty]
    simp
  have hν_int : ∀ f : ℝ → ℝ,
      (∫ x, f x ∂ν) = ∫ x in (0 : ℝ)..1, f x * betaWeight α β x := by
    intro f
    rw [integral_withDensity_eq_integral_smul hwNN_meas f,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp only [NNReal.smul_def, smul_eq_mul, wNN, Real.coe_toNNReal _ (hw_nonneg x hx), mul_comm]
  have hcont_int : ∀ f : ℝ → ℝ, Continuous f → Integrable f ν := by
    intro f hf
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.mono' (integrable_const C) hf.aestronglyMeasurable ?_
    have hae : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 := by rw [ae_iff]; exact hν_supp
    filter_upwards [hae] with x hx
    exact hC x hx
  have hortho : ∀ m n, (∫ x, jacobiQ α β m x * jacobiQ α β n x ∂ν) =
      if m = n then 1 / piCoeff (jacobiLam α β) (jacobiMu α β) n else 0 := by
    refine ortho_from_km_mean_zero hKM (fun m n => ⟨?_, ?_⟩) ?_
    · exact hcont_int _ ((km_continuous hKM m).mul (km_continuous hKM n))
    · exact hcont_int _ (continuous_id.mul ((km_continuous hKM m).mul (km_continuous hKM n)))
    · intro n
      rw [hν_int]
      exact jacobi_mean_zero hα hβ n
  have hsp := spectral_general hKM.2.2.1 hKM.2.2.2.1 zero_lt_one hKM hν_supp hortho
  refine ⟨hT, hKM, hbdd, ?_, ?_⟩
  · intro k m n
    rw [hsp.1 k m n, hν_int]
    simp only [div_one]
  · intro t ht m n
    rw [hsp.2 t ht m n, hν_int]

lemma jacobi_zero_zero_eq_leg (n : ℕ) (y : ℝ) : jacobi 0 0 n y = leg n y := by
  have hT := jacobi_threeTermRec (α := 0) (β := 0) (by norm_num) (by norm_num)
  induction n using Nat.twoStepInduction with
  | zero => simp [jacobi, leg, gBinom_zero]
  | one =>
    simp only [jacobi, leg, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.cast_one, add_zero, Nat.sub_zero, Nat.sub_self, gBinom_one, gBinom_zero,
      pow_zero, pow_one, mul_one, one_mul]
    ring
  | more n ih0 ih1 =>
    have r := hT.2.2.2.2 (n + 1) y
    simp only [Nat.add_sub_cancel] at r
    rw [ih0, ih1] at r
    unfold jacobiA jacobiB jacobiC at r
    rw [leg]
    have h1 : (2 * ((n : ℝ) + 1) + 1) ≠ 0 := by positivity
    have h2 : (2 * ((n : ℝ) + 1) + 2) ≠ 0 := by positivity
    have h3 : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
    have h4 : ((n : ℝ) + 2) ≠ 0 := by positivity
    push_cast at r ⊢
    have hmul : ((n : ℝ) + 2) * jacobi 0 0 (n + 2) y =
        (2 * ((n : ℝ) + 1) + 1) * y * leg (n + 1) y - ((n : ℝ) + 1) * leg n y := by
      have hr : (2 * ((n : ℝ) + 1) + 1) * (y * leg (n + 1) y) =
          ((n : ℝ) + 2) * jacobi 0 0 (n + 2) y + ((n : ℝ) + 1) * leg n y := by
        apply mul_left_cancel₀ (show (2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1) + 2) ≠ 0 by positivity)
        field_simp [h1, h2, h3] at r
        linarith
      linarith
    rw [eq_div_iff h4, mul_comm]
    exact hmul

lemma part3_leg :
    (∀ n y, jacobi 0 0 n y = leg n y) ∧
    KM (fun n x => leg n (1 - x)) legBirth legDeath ∧
    (∀ n, legBirth n + legDeath n = 1) ∧
    (∀ k m n, walk legBirth legDeath 1 k m n =
      ((2 * (n : ℝ) + 1) / 2) * ∫ y in (-1 : ℝ)..1, y ^ k * (leg m y * leg n y)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ m n, transition legBirth legDeath 1 t m n =
      ((2 * (n : ℝ) + 1) / 2) *
        ∫ y in (-1 : ℝ)..1, Real.exp (-t * (1 - y)) * (leg m y * leg n y)) := by
  have hT := jacobi_threeTermRec (α := 0) (β := 0) (by norm_num) (by norm_num)
  have hTleg : ThreeTermRec leg (jacobiA 0 0) (jacobiB 0 0) (jacobiC 0 0) := by
    convert hT using 1
    funext n y; exact (jacobi_zero_zero_eq_leg n y).symm
  have hleg1 : ∀ n, leg n 1 = 1 := by
    intro n
    rw [← jacobi_zero_zero_eq_leg, jacobi_eval_one, add_zero]
    have h := gBinom_eq_Gamma_div (α := 0) (by norm_num) n 0 (Nat.zero_le n)
    simp only [add_zero, Nat.sub_zero, Nat.cast_zero, zero_add, Real.Gamma_one, mul_one,
      Real.Gamma_nat_eq_factorial] at h
    rw [h, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  have hcond : ∀ n, leg n 1 ≠ 0 ∧ 0 < jacobiA 0 0 n * leg (n + 1) 1 / (1 * leg n 1) := by
    intro n
    rw [hleg1, hleg1, one_mul, div_one, mul_one]
    refine ⟨one_ne_zero, ?_⟩
    cases n with
    | zero => norm_num [jacobiA]
    | succ n => unfold jacobiA; positivity
  obtain ⟨scale, lam, mu, hKM⟩ := (part1 _ _ _ _ hTleg 1 1 one_ne_zero).1.mpr hcond
  have hu := (part1 _ _ _ _ hTleg 1 1 one_ne_zero).2 scale lam mu hKM
  have hQ_eq : (fun n x => scale n * leg n (1 - 1 * x)) = fun n x => leg n (1 - x) := by
    funext n x; rw [(hu n).2.1, hleg1]; simp
  have hlam_eq : lam = legBirth := by
    funext n
    rw [(hu n).2.2.1, hleg1, hleg1]
    cases n with
    | zero => norm_num [jacobiA, legBirth]
    | succ n =>
      unfold jacobiA legBirth
      push_cast; field_simp; ring
  have hmu_eq : mu = legDeath := by
    funext n
    rw [(hu n).2.2.2.1, hleg1, hleg1]
    cases n with
    | zero => norm_num [jacobiC, legDeath]
    | succ n =>
      unfold jacobiC legDeath
      push_cast; field_simp; ring
  rw [hQ_eq, hlam_eq, hmu_eq] at hKM
  have htot : ∀ n, legBirth n + legDeath n = 1 := fun n => by
    unfold legBirth legDeath; field_simp; ring
  have hpi : ∀ n, piCoeff legBirth legDeath n = 2 * (n : ℝ) + 1 := by
    intro n
    induction n with
    | zero => simp [piCoeff]
    | succ n ih =>
      rw [piCoeff, ih]
      unfold legBirth legDeath
      push_cast; field_simp
  let ν : Measure ℝ := ((1 / 2 : ENNReal) • volume.restrict (Set.Icc (0 : ℝ) 2))
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_ofNat, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hν_supp : ν (Set.Icc (0 : ℝ) 2)ᶜ = 0 := by
    simp [ν, Measure.restrict_apply measurableSet_Icc.compl]
  have hν_int : ∀ f : ℝ → ℝ, (∫ x, f x ∂ν) = (1 / 2 : ℝ) * ∫ y in (-1 : ℝ)..1, f (1 - y) := by
    intro f
    have hsmul : (∫ x, f x ∂ν) = (1 / 2 : ℝ) * ∫ x in Set.Icc (0 : ℝ) 2, f x := by
      dsimp only [ν]
      rw [integral_smul_measure]
      simp [ENNReal.toReal_div]
    rw [hsmul, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left f (1 : ℝ) (a := (-1 : ℝ)) (b := 1)
    simpa [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - (-1) = 2 by norm_num] using hsub.symm
  have hmean : ∀ n, (∫ x, leg n (1 - x) ∂ν) = if n = 0 then 1 else 0 := by
    intro n
    rw [hν_int]
    have hsub : (∫ y in (-1 : ℝ)..1, leg n (1 - (1 - y))) = ∫ y in (-1 : ℝ)..1, leg n y := by
      congr 1; funext y; ring_nf
    rw [hsub]
    have h0 := jacobi_mean_zero (α := 0) (β := 0) (by norm_num) (by norm_num) n
    have hchg := intervalIntegral.integral_comp_sub_mul (f := fun y => leg n y) (a := (0 : ℝ))
      (b := 1) (c := 2) (by norm_num) (1 : ℝ)
    simp only [mul_zero, sub_zero, mul_one, show (1 : ℝ) - 2 = -1 by norm_num,
      smul_eq_mul, one_div] at hchg
    have hrew : (∫ x in (0 : ℝ)..1, jacobiQ 0 0 n x * betaWeight 0 0 x) =
        ∫ x in (0 : ℝ)..1, leg n (1 - 2 * x) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with x hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      unfold jacobiQ betaWeight
      rw [jacobi_zero_zero_eq_leg,
        show gBinom ((n : ℝ) + 0) n = 1 by
          have := hleg1 n; rwa [← jacobi_zero_zero_eq_leg, jacobi_eval_one] at this]
      simp [Real.rpow_zero]
    rw [hrew, hchg] at h0
    linarith
  have hcont_int : ∀ f : ℝ → ℝ, Continuous f → Integrable f ν := by
    intro f hf
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.mono' (integrable_const C) hf.aestronglyMeasurable ?_
    have hae : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 2 := by rw [ae_iff]; exact hν_supp
    filter_upwards [hae] with x hx
    exact hC x hx
  have hortho : ∀ m n, (∫ x, leg m (1 - x) * leg n (1 - x) ∂ν) =
      if m = n then 1 / piCoeff legBirth legDeath n else 0 :=
    ortho_from_km_mean_zero hKM
      (fun m n => ⟨hcont_int _ ((km_continuous hKM m).mul (km_continuous hKM n)),
        hcont_int _ (continuous_id.mul ((km_continuous hKM m).mul (km_continuous hKM n)))⟩) hmean
  have hwalk_eq : ∀ k m n, walk legBirth legDeath 1 k m n =
      ((2 * (n : ℝ) + 1) / 2) * ∫ y in (-1 : ℝ)..1, y ^ k * (leg m y * leg n y) := by
    intro k
    induction k with
    | zero =>
      intro m n
      have ho := hortho m n
      rw [hν_int, hpi n] at ho
      have hsub : (∫ y in (-1 : ℝ)..1, leg m (1 - (1 - y)) * leg n (1 - (1 - y))) =
          ∫ y in (-1 : ℝ)..1, leg m y * leg n y := by congr 1; funext y; ring_nf
      rw [hsub] at ho
      simp only [pow_zero, one_mul, walk]
      split_ifs at ho ⊢ with h
      · subst h
        have hpos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        field_simp at ho ⊢; linarith
      · have hint0 : (∫ y in (-1 : ℝ)..1, leg m y * leg n y) = 0 := by linarith
        rw [hint0, mul_zero]
    | succ k ih =>
      intro m n
      rw [walk, ih (m + 1) n, ih m n, ih (m - 1) n, htot m, div_one, div_one, div_one,
        sub_self, zero_mul, add_zero]
      have hcm_all : ∀ j, Continuous (leg j) := fun j => by
        have hc := (km_continuous hKM j).comp (continuous_const.sub continuous_id : Continuous fun y : ℝ => 1 - y)
        exact hc.congr fun y => by simp [sub_sub_cancel]
      have hcm1 := hcm_all (m + 1)
      have hcm0 := hcm_all (m - 1)
      have hcn := hcm_all n
      have hstep : ∀ y, y * leg m y = legBirth m * leg (m + 1) y + legDeath m * leg (m - 1) y := by
        intro y
        have r := hKM.2.2.2.2 m (1 - y)
        simp only [sub_sub_cancel] at r
        linear_combination -r - leg m y * htot m
      have hi1 : IntervalIntegrable (fun y : ℝ => y ^ k * (leg (m + 1) y * leg n y)) volume (-1) 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hi2 : IntervalIntegrable (fun y : ℝ => y ^ k * (leg (m - 1) y * leg n y)) volume (-1) 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hcomb : legBirth m * (∫ y in (-1 : ℝ)..1, y ^ k * (leg (m + 1) y * leg n y)) +
          legDeath m * (∫ y in (-1 : ℝ)..1, y ^ k * (leg (m - 1) y * leg n y)) =
          ∫ y in (-1 : ℝ)..1, y ^ (k + 1) * (leg m y * leg n y) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
        congr 1; funext y
        rw [pow_succ]
        linear_combination y ^ k * leg n y * (hstep y).symm
      rw [← hcomb]; ring
  refine ⟨jacobi_zero_zero_eq_leg, hKM, htot, hwalk_eq, ?_⟩
  intro t ht m n
  have hcm : Continuous (leg m) :=
    ((km_continuous hKM m).comp (continuous_const.sub continuous_id : Continuous fun y : ℝ => 1 - y)).congr
      fun y => by simp [sub_sub_cancel]
  have hcn : Continuous (leg n) :=
    ((km_continuous hKM n).comp (continuous_const.sub continuous_id : Continuous fun y : ℝ => 1 - y)).congr
      fun y => by simp [sub_sub_cancel]
  let g : ℝ → ℝ := fun y => leg m y * leg n y
  have hg : Continuous g := hcm.mul hcn
  let F : ℕ → ℝ → ℝ := fun k y => poisU 1 t k * (y ^ k * g y)
  have hsum : HasSum (fun k => ∫ y in (-1 : ℝ)..1, F k y)
      (∫ y in (-1 : ℝ)..1, Real.exp (-t * (1 - y)) * g y) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun k y => poisU 1 t k * ‖g y‖) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · exact (show Continuous (F k) by fun_prop).aestronglyMeasurable
    · filter_upwards with y hy
      have hy' := Set.uIoc_subset_uIcc hy
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy'
      have hy1 : ‖y‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; exact hy'
      dsimp only [F]
      rw [norm_mul, Real.norm_of_nonneg (poisU_nonneg zero_lt_one ht k), norm_mul, norm_pow]
      apply mul_le_mul_of_nonneg_left _ (poisU_nonneg zero_lt_one ht k)
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy1)
    · exact ae_of_all _ fun y _ => ((poisU_hasSum_one 1 t).mul_right ‖g y‖).summable
    · simp_rw [fun y => ((poisU_hasSum_one 1 t).mul_right ‖g y‖).tsum_eq, one_mul]
      exact hg.norm.intervalIntegrable _ _
    · filter_upwards with y _
      have h := ((expSumU (t * y)).mul_left (Real.exp (-t))).mul_right (g y)
      rw [← Real.exp_add, show -t + t * y = -t * (1 - y) by ring] at h
      convert! h using 1
      funext k
      dsimp only [F, poisU]
      rw [one_mul, mul_pow]; ring
  rw [← (hsum.mul_left ((2 * (n : ℝ) + 1) / 2)).tsum_eq]
  unfold transition
  apply tsum_congr
  intro k
  rw [hwalk_eq k m n]
  dsimp only [F, poisU, g]
  rw [intervalIntegral.integral_const_mul]
  ring

/-!  Section 4: Generalized Laguerre Family -/

lemma laguerre_eval_zero (α : ℝ) (n : ℕ) :
    laguerre α n 0 = gBinom ((n : ℝ) + α) n := by
  unfold laguerre
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h

lemma laguerre_threeTermRec {α : ℝ} (hα : -1 < α) :
    ThreeTermRec (laguerre α)
      (fun n => -((n : ℝ) + 1))
      (fun n => 2 * (n : ℝ) + α + 1)
      (fun n => if n = 0 then 0 else -((n : ℝ) + α)) := by
  refine ⟨?_, by simp, fun n => by linarith [Nat.cast_nonneg (α := ℝ) n], ?_, ?_⟩
  · funext x; simp [laguerre, gBinom_zero]
  · intro n
    simp only [Nat.succ_ne_zero, ↓reduceIte, neg_mul_neg]
    exact mul_pos (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  · intro n x
    cases n with
    | zero =>
      simp only [laguerre, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
        Nat.cast_one, Nat.sub_zero, Nat.sub_self, gBinom_zero, gBinom_one, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, div_one, mul_one, one_mul, ↓reduceIte, zero_mul]
      ring
    | succ m =>
      let n : ℕ := m + 1
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hGoal : ((n : ℝ) + 1) * laguerre α (n + 1) x -
          (2 * (n : ℝ) + α + 1 - x) * laguerre α n x +
          ((n : ℝ) + α) * laguerre α m x = 0 := by
        let c : ℕ → ℕ → ℝ := fun r k => if k ≤ r then gBinom ((r : ℝ) + α) (r - k) else 0
        have hlag : ∀ r, laguerre α r x =
            ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * c r k * (x ^ k / (k.factorial : ℝ)) := by
          intro r
          unfold laguerre
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range, Nat.lt_succ_iff] at hk
          simp [c, if_pos hk]
        have hxmul : x * laguerre α n x =
            ∑ k ∈ Finset.range (n + 2),
              (if 1 ≤ k then (-1 : ℝ) ^ (k - 1) * c n (k - 1) * (k : ℝ) else 0) *
                (x ^ k / (k.factorial : ℝ)) := by
          rw [hlag n, Finset.mul_sum]
          conv_rhs => rw [Finset.sum_range_succ']
          simp only [show ¬(1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_mul, add_zero]
          apply Finset.sum_congr rfl
          intro k _
          simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, pow_succ,
            Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
          have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          field_simp
        have hpad_n : laguerre α n x =
            ∑ k ∈ Finset.range (n + 2), (-1 : ℝ) ^ k * c n k * (x ^ k / (k.factorial : ℝ)) := by
          rw [hlag n]
          conv_rhs => rw [Finset.sum_range_succ]
          simp [c]
        have hpad_m : laguerre α m x =
            ∑ k ∈ Finset.range (n + 2), (-1 : ℝ) ^ k * c m k * (x ^ k / (k.factorial : ℝ)) := by
          rw [hlag m]
          have hn2 : n + 2 = (m + 1) + 1 + 1 := by omega
          conv_rhs => rw [hn2, Finset.sum_range_succ, Finset.sum_range_succ]
          simp [c]
        rw [show (2 * (n : ℝ) + α + 1 - x) * laguerre α n x =
            (2 * (n : ℝ) + α + 1) * laguerre α n x - x * laguerre α n x by ring]
        rw [hxmul, hlag (n + 1), hpad_n, hpad_m]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_range, Nat.lt_succ_iff] at hk
        have hfact : ((n : ℝ) + 1) * ((-1 : ℝ) ^ k * c (n + 1) k * (x ^ k / (k.factorial : ℝ))) -
            ((2 * (n : ℝ) + α + 1) * ((-1 : ℝ) ^ k * c n k * (x ^ k / (k.factorial : ℝ))) -
              (if 1 ≤ k then (-1 : ℝ) ^ (k - 1) * c n (k - 1) * (k : ℝ) else 0) *
                (x ^ k / (k.factorial : ℝ))) +
            ((n : ℝ) + α) * ((-1 : ℝ) ^ k * c m k * (x ^ k / (k.factorial : ℝ))) =
            (((n : ℝ) + 1) * c (n + 1) k - (2 * (n : ℝ) + α + 1) * c n k -
              (if 1 ≤ k then c n (k - 1) * (k : ℝ) else 0) +
              ((n : ℝ) + α) * c m k) * ((-1 : ℝ) ^ k * (x ^ k / (k.factorial : ℝ))) := by
          by_cases hk1 : 1 ≤ k
          · simp only [if_pos hk1]
            have hneg : (-1 : ℝ) ^ (k - 1) = -((-1 : ℝ) ^ k) := by
              have : k = (k - 1) + 1 := by omega
              conv_rhs => rw [this, pow_succ]
              ring
            rw [hneg]; ring
          · simp only [if_neg hk1]; ring
        rw [hfact]
        suffices hcoef : ((n : ℝ) + 1) * c (n + 1) k - (2 * (n : ℝ) + α + 1) * c n k -
            (if 1 ≤ k then c n (k - 1) * (k : ℝ) else 0) + ((n : ℝ) + α) * c m k = 0 by
          rw [hcoef, zero_mul]
        let C : ℝ := Real.Gamma ((n : ℝ) + α) /
          (((n + 1 - k).factorial : ℝ) * Real.Gamma ((k : ℝ) + α + 1))
        have hga : Real.Gamma ((n : ℝ) + α + 1) = ((n : ℝ) + α) * Real.Gamma ((n : ℝ) + α) :=
          Real.Gamma_add_one (by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
        have hga2 : Real.Gamma ((n + 1 : ℝ) + α + 1) =
            ((n : ℝ) + α + 1) * (((n : ℝ) + α) * Real.Gamma ((n : ℝ) + α)) := by
          rw [show (n + 1 : ℝ) + α + 1 = ((n : ℝ) + α + 1) + 1 by ring,
            Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n]), hga]
        have hgk : Real.Gamma ((k : ℝ) + α + 1) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
        have hfnk : ((n + 1 - k).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - k))
        have ht0 : c (n + 1) k = C * (((n : ℝ) + α + 1) * ((n : ℝ) + α)) := by
          simp only [c, if_pos hk]
          rw [gBinom_eq_Gamma_div hα (n + 1) k hk]
          push_cast; rw [hga2]; dsimp only [C]; field_simp
        have ht1 : c n k = C * (((n : ℝ) + α) * ((n : ℝ) + 1 - k)) := by
          by_cases hkn : k ≤ n
          · simp only [c, if_pos hkn]
            have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
            rw [gBinom_eq_Gamma_div hα n k hkn, hga]
            have hfac : ((n + 1 - k).factorial : ℝ) =
                ((n : ℝ) + 1 - k) * ((n - k).factorial : ℝ) := by
              have : n + 1 - k = (n - k) + 1 := by omega
              rw [this, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_sub hkn]; ring
            have hf0 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hdA : (n : ℝ) + 1 - k ≠ 0 := by linarith
            dsimp only [C]; rw [hfac]; field_simp [hdA, hf0, hgk]
          · have hkeq : k = n + 1 := by omega
            subst hkeq; simp only [c, if_neg hkn]; push_cast; ring
        have ht2 : (if 1 ≤ k then c n (k - 1) * (k : ℝ) else 0) =
            C * (((n : ℝ) + α) * ((k : ℝ) + α) * (k : ℝ)) := by
          by_cases hk1 : 1 ≤ k
          · have hkn : k - 1 ≤ n := by omega
            have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            simp only [if_pos hk1, c, if_pos hkn]
            rw [gBinom_eq_Gamma_div hα n (k - 1) hkn, hga,
              show n - (k - 1) = n + 1 - k by omega]
            have hgk1 : Real.Gamma ((k : ℝ) + α + 1) = ((k : ℝ) + α) * Real.Gamma ((k : ℝ) + α) :=
              Real.Gamma_add_one (by linarith)
            have hgk_eq : Real.Gamma (((k - 1 : ℕ) : ℝ) + α + 1) = Real.Gamma ((k : ℝ) + α) := by
              rw [Nat.cast_sub hk1, Nat.cast_one]; congr 1; ring
            have hg0 : Real.Gamma ((k : ℝ) + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
            have hka : (k : ℝ) + α ≠ 0 := by linarith
            rw [hgk_eq]
            dsimp only [C]; rw [hgk1]; field_simp [hka, hg0, hfnk]
          · have hk0 : k = 0 := by omega
            subst hk0; simp
        have ht3 : c m k = C * (((n : ℝ) + 1 - k) * ((n : ℝ) - k)) := by
          by_cases hkm : k ≤ m
          · simp only [c, if_pos hkm]
            have hkmR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
            rw [gBinom_eq_Gamma_div hα m k hkm,
              show (m : ℝ) + α + 1 = (n : ℝ) + α by dsimp [n]; push_cast; ring]
            have hfac : ((n + 1 - k).factorial : ℝ) =
                ((n : ℝ) + 1 - k) * (((n : ℝ) - k) * ((m - k).factorial : ℝ)) := by
              have h1 : n + 1 - k = (n - k) + 1 := by omega
              have h2 : n - k = (m - k) + 1 := by omega
              rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
                Nat.cast_succ, Nat.cast_succ, Nat.cast_sub hkm]
              dsimp [n]; push_cast; ring
            have hf0 : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hdA : (n : ℝ) + 1 - k ≠ 0 := by dsimp [n]; push_cast; linarith
            have hdB : (n : ℝ) - k ≠ 0 := by dsimp [n]; push_cast; linarith
            dsimp only [C]; rw [hfac]; field_simp [hdA, hdB, hf0, hgk]
          · simp only [c, if_neg hkm]
            have hcases : k = n ∨ k = n + 1 := by omega
            rcases hcases with rfl | rfl <;> (push_cast; ring)
        rw [ht0, ht1, ht2, ht3]
        ring
      dsimp only [n] at hGoal
      push_cast at hGoal ⊢
      linarith

lemma laguerre_KM {α : ℝ} (hα : -1 < α) :
    KM (laguerreQ α) (laguerreLam α) laguerreMu := by
  have hT := laguerre_threeTermRec hα
  have hcond : ∀ n, laguerre α n 0 ≠ 0 ∧
      0 < -((n : ℝ) + 1) * laguerre α (n + 1) 0 / ((-1) * laguerre α n 0) := by
    intro n
    rw [laguerre_eval_zero, laguerre_eval_zero]
    have hp0 := gBinom_pos hα n n le_rfl
    have hp1 := gBinom_pos hα (n + 1) (n + 1) le_rfl
    refine ⟨hp0.ne', ?_⟩
    rw [show -((n : ℝ) + 1) * gBinom ((n + 1 : ℕ) + α) (n + 1) / ((-1) * gBinom ((n : ℝ) + α) n) =
        ((n : ℝ) + 1) * gBinom ((n + 1 : ℕ) + α) (n + 1) / gBinom ((n : ℝ) + α) n by ring]
    positivity
  obtain ⟨scale, lam, mu, hKM⟩ := (part1 _ _ _ _ hT 0 (-1) (by norm_num)).1.mpr hcond
  have hu := (part1 _ _ _ _ hT 0 (-1) (by norm_num)).2 scale lam mu hKM
  have hQ_eq : (fun n x => scale n * laguerre α n (0 - (-1) * x)) = laguerreQ α := by
    funext n x
    rw [(hu n).2.1, laguerre_eval_zero, laguerreQ]
    ring_nf
  have hlam_eq : lam = laguerreLam α := by
    funext n
    rw [(hu n).2.2.1, laguerre_eval_zero, laguerre_eval_zero]
    have hsucc := gBinom_self_succ hα n
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring, hsucc]
    have hp0 := (gBinom_pos hα n n le_rfl).ne'
    unfold laguerreLam
    field_simp [hp0, (show (n : ℝ) + 1 ≠ 0 by positivity)]
  have hmu_eq : mu = laguerreMu := by
    funext n
    rw [(hu n).2.2.2.1]
    cases n with
    | zero => simp [laguerreMu]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [laguerre_eval_zero, laguerre_eval_zero]
      have hsucc := gBinom_self_succ hα m
      rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring, hsucc]
      have hp0 := (gBinom_pos hα m m le_rfl).ne'
      unfold laguerreMu
      push_cast
      have hma : (m : ℝ) + α + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      field_simp [hp0, hma, (show (m : ℝ) + 1 ≠ 0 by positivity)]
      ring
  rwa [hQ_eq, hlam_eq, hmu_eq] at hKM

lemma laguerre_piCoeff {α : ℝ} (hα : -1 < α) (n : ℕ) :
    piCoeff (laguerreLam α) laguerreMu n = gBinom ((n : ℝ) + α) n := by
  induction n with
  | zero => simp [piCoeff, gBinom_zero]
  | succ n ih =>
    rw [piCoeff, ih, show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
      gBinom_self_succ hα n]
    unfold laguerreLam laguerreMu
    push_cast; ring

lemma gamma_integral_scaled {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-c * x) * x ^ (s - 1)) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) * x ^ (s - 1)) = Real.Gamma s / c ^ s := by
  have hg := Real.GammaIntegral_convergent hs
  have hcomp : IntegrableOn (fun x : ℝ => Real.exp (-(c * x)) * (c * x) ^ (s - 1)) (Set.Ioi 0) := by
    rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) 0 hc]
    simpa [mul_zero] using hg
  have hsmul : IntegrableOn (fun x : ℝ => (c ^ (s - 1))⁻¹ * (Real.exp (-(c * x)) * (c * x) ^ (s - 1)))
      (Set.Ioi 0) := hcomp.const_mul (c ^ (s - 1))⁻¹
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-c * x) * x ^ (s - 1)) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun hsmul (fun x hx => ?_) measurableSet_Ioi
    rw [Real.mul_rpow hc.le hx.le]
    have hc1 : c ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    field_simp [hc1]
  refine ⟨hint, ?_⟩
  have hval := Real.Gamma_eq_integral hs
  have hch := MeasureTheory.integral_comp_mul_left_Ioi
    (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) 0 hc
  simp only [mul_zero, smul_eq_mul, ← hval] at hch
  have heq : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(c * x)) * (c * x) ^ (s - 1)) =
      c ^ (s - 1) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) * x ^ (s - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [Real.mul_rpow hc.le hx.le]
    ring_nf
  rw [heq] at hch
  have hc1 : c ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  rw [show c ^ s = c * c ^ (s - 1) by
    rw [Real.rpow_sub hc, Real.rpow_one, mul_div_cancel₀ _ hc.ne']]
  field_simp [hc.ne', hc1] at hch ⊢
  linarith

lemma integrableOn_exp_rpow_poly {c α : ℝ} (hc : 0 < c) (hα : -1 < α)
    (P : Polynomial ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-c * x) * x ^ α * P.eval x) (Set.Ioi 0) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    refine IntegrableOn.congr_fun (ihp.add ihq) (fun x _ => ?_) measurableSet_Ioi
    simp [Polynomial.eval_add]; ring
  | monomial k a =>
    have h1 := (gamma_integral_scaled hc (s := (k : ℝ) + α + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).1.const_mul a
    refine IntegrableOn.congr_fun h1 (fun x hx => ?_) measurableSet_Ioi
    simp only [Polynomial.eval_monomial, add_sub_cancel_right, Real.rpow_add hx, Real.rpow_natCast]
    ring

lemma laguerre_is_poly (α : ℝ) (n : ℕ) :
    ∃ P : Polynomial ℝ, ∀ x, P.eval x = laguerre α n x := by
  refine ⟨∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : ℝ) ^ k * gBinom ((n : ℝ) + α) (n - k) / (k.factorial : ℝ)) *
        Polynomial.X ^ k, fun x => ?_⟩
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, laguerre]
  apply Finset.sum_congr rfl
  intro k _; ring

lemma laguerre_laplace {α t : ℝ} (hα : -1 < α) (ht : -1 < t) (n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-t * x) * laguerre α n x * (Real.exp (-x) * x ^ α / Real.Gamma (α + 1))) =
      gBinom ((n : ℝ) + α) n * (t ^ n / (1 + t) ^ ((n : ℝ) + α + 1)) := by
  have hc : 0 < 1 + t := by linarith
  have hga : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hterm : ∀ k ∈ Finset.range (n + 1),
      IntegrableOn (fun x : ℝ =>
        ((-1 : ℝ) ^ k * gBinom ((n : ℝ) + α) (n - k) / ((k.factorial : ℝ) * Real.Gamma (α + 1))) *
          (Real.exp (-(1 + t) * x) * x ^ (((k : ℝ) + α + 1) - 1))) (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ),
        ((-1 : ℝ) ^ k * gBinom ((n : ℝ) + α) (n - k) / ((k.factorial : ℝ) * Real.Gamma (α + 1))) *
          (Real.exp (-(1 + t) * x) * x ^ (((k : ℝ) + α + 1) - 1))) =
        gBinom ((n : ℝ) + α) n / (1 + t) ^ (α + 1) *
          ((n.choose k : ℝ) * (-(1 / (1 + t))) ^ k) := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    have hg := gamma_integral_scaled hc (s := (k : ℝ) + α + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
    refine ⟨hg.1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_const_mul, hg.2]
    have h1 := gBinom_mul_Gamma hα n k hk
    have h0 := gBinom_mul_Gamma hα n 0 (Nat.zero_le n)
    simp only [Nat.sub_zero, Nat.cast_zero, zero_add] at h0
    have hch : ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
        (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have hf1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hf2 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hrpow : (1 + t) ^ ((k : ℝ) + α + 1) = (1 + t) ^ k * (1 + t) ^ (α + 1) := by
      rw [show (k : ℝ) + α + 1 = (k : ℝ) + (α + 1) by ring, Real.rpow_add hc, Real.rpow_natCast]
    have hneg : (-(1 / (1 + t))) ^ k = (-1 : ℝ) ^ k / (1 + t) ^ k := by
      rw [show -(1 / (1 + t)) = (-1 : ℝ) * (1 / (1 + t)) by ring, mul_pow, one_div, inv_pow,
        div_eq_mul_inv]
    rw [hrpow, hneg]
    have hc1 : (1 + t) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    have hck : (1 + t) ^ k ≠ 0 := (pow_pos hc k).ne'
    have hmul : gBinom ((n : ℝ) + α) (n - k) * Real.Gamma ((k : ℝ) + α + 1) /
        ((k.factorial : ℝ) * Real.Gamma (α + 1)) =
        gBinom ((n : ℝ) + α) n * (n.choose k : ℝ) := by
      rw [h1]
      have hg0 : gBinom ((n : ℝ) + α) n =
          Real.Gamma ((n : ℝ) + α + 1) / ((n.factorial : ℝ) * Real.Gamma (α + 1)) := by
        rw [eq_div_iff (mul_ne_zero hfn hga)]
        field_simp at h0 ⊢; linarith
      rw [hg0]
      field_simp [hf1, hf2, hfn, hga]
      rw [← hch]; ring
    calc (-1 : ℝ) ^ k * gBinom ((n : ℝ) + α) (n - k) / ((k.factorial : ℝ) * Real.Gamma (α + 1)) *
          (Real.Gamma ((k : ℝ) + α + 1) / ((1 + t) ^ k * (1 + t) ^ (α + 1)))
        = (gBinom ((n : ℝ) + α) (n - k) * Real.Gamma ((k : ℝ) + α + 1) /
            ((k.factorial : ℝ) * Real.Gamma (α + 1))) *
          ((-1 : ℝ) ^ k / ((1 + t) ^ k * (1 + t) ^ (α + 1))) := by ring
      _ = _ := by rw [hmul]; ring
  have hcongr : (∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-t * x) * laguerre α n x * (Real.exp (-x) * x ^ α / Real.Gamma (α + 1))) =
      ∫ x in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k * gBinom ((n : ℝ) + α) (n - k) / ((k.factorial : ℝ) * Real.Gamma (α + 1))) *
          (Real.exp (-(1 + t) * x) * x ^ (((k : ℝ) + α + 1) - 1)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    unfold laguerre
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [add_sub_cancel_right, Real.rpow_add hx, Real.rpow_natCast,
      show -(1 + t) * x = -t * x + -x by ring, Real.exp_add]
    ring
  rw [hcongr, MeasureTheory.integral_finset_sum _ (fun k hk => (hterm k hk).1)]
  rw [Finset.sum_congr rfl (fun k hk => (hterm k hk).2), ← Finset.mul_sum]
  have hbin : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-(1 / (1 + t))) ^ k =
      (1 - 1 / (1 + t)) ^ n := by
    conv_rhs => rw [sub_eq_add_neg, add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro k _; simp [mul_comm]
  rw [hbin, show 1 - 1 / (1 + t) = t / (1 + t) by field_simp [hc.ne']; ring, div_pow]
  conv_rhs => rw [show (n : ℝ) + α + 1 = (n : ℝ) + (α + 1) by ring, Real.rpow_add hc, Real.rpow_natCast]
  ring

lemma laguerre_ortho {α : ℝ} (hα : -1 < α) (m n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ),
        (laguerreQ α m x * laguerreQ α n x) * (Real.exp (-x) * x ^ α / Real.Gamma (α + 1))) =
      if m = n then 1 / piCoeff (laguerreLam α) laguerreMu n else 0 := by
  have hKM := laguerre_KM hα
  let w : ℝ → ℝ := fun x => Real.exp (-x) * x ^ α / Real.Gamma (α + 1)
  have hw_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ w x := fun x hx => by
    dsimp only [w]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _))
      (Real.Gamma_pos_of_pos (by linarith)).le
  let wNN : ℝ → NNReal := fun x => Real.toNNReal (w x)
  let ν : Measure ℝ := (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun x => (wNN x : ENNReal))
  have hwNN_meas : Measurable wNN := (show Measurable w by unfold w; fun_prop).real_toNNReal
  have hν_int : ∀ f : ℝ → ℝ, (∫ x, f x ∂ν) = ∫ x in Set.Ioi (0 : ℝ), f x * w x := by
    intro f
    rw [integral_withDensity_eq_integral_smul hwNN_meas f]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [NNReal.smul_def, smul_eq_mul, wNN, Real.coe_toNNReal _ (hw_nonneg x hx), mul_comm]
  have hpoly_int : ∀ P : Polynomial ℝ, Integrable (fun x => P.eval x) ν := by
    intro P
    rw [integrable_withDensity_iff_integrable_smul₀ hwNN_meas.aemeasurable]
    have h1 := (integrableOn_exp_rpow_poly (c := 1) zero_lt_one hα P).div_const (Real.Gamma (α + 1))
    refine IntegrableOn.congr_fun h1 (fun x hx => ?_) measurableSet_Ioi
    simp only [NNReal.smul_def, smul_eq_mul, wNN, Real.coe_toNNReal _ (hw_nonneg x hx), w,
      neg_one_mul]
    ring
  have hQ_poly : ∀ k, ∃ P : Polynomial ℝ, ∀ x, P.eval x = laguerreQ α k x := by
    intro k
    obtain ⟨P, hP⟩ := laguerre_is_poly α k
    refine ⟨Polynomial.C (gBinom ((k : ℝ) + α) k)⁻¹ * P, fun x => ?_⟩
    simp [laguerreQ, hP, div_eq_inv_mul]
  have hortho := ortho_from_km_mean_zero (ν := ν) hKM
    (fun a b => by
      obtain ⟨Pa, hPa⟩ := hQ_poly a
      obtain ⟨Pb, hPb⟩ := hQ_poly b
      constructor
      · convert hpoly_int (Pa * Pb) using 1; funext x; simp [hPa, hPb]
      · convert hpoly_int (Polynomial.X * (Pa * Pb)) using 1; funext x; simp [hPa, hPb])
    (fun k => by
      rw [hν_int]
      have hl := laguerre_laplace hα (t := 0) (by norm_num) k
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, add_zero, Real.one_rpow, div_one] at hl
      have hrew : (∫ x in Set.Ioi (0 : ℝ), laguerreQ α k x * w x) =
          (1 / gBinom ((k : ℝ) + α) k) *
            ∫ x in Set.Ioi (0 : ℝ), laguerre α k x * w x := by
        rw [← MeasureTheory.integral_const_mul]
        congr 1; funext x; unfold laguerreQ; ring
      rw [hrew, hl]
      cases k with
      | zero => simp [gBinom_zero]
      | succ k => simp [zero_pow (Nat.succ_ne_zero k)])
  simpa only [hν_int] using hortho m n

lemma laguerreTransition_backward {α t : ℝ} (hα : -1 < α) (ht : 0 ≤ t) (m n : ℕ) :
    HasDerivWithinAt (fun u => laguerreTransition α u m n)
      (laguerreLam α m * (laguerreTransition α t (m + 1) n - laguerreTransition α t m n) +
        laguerreMu m * (laguerreTransition α t (m - 1) n - laguerreTransition α t m n))
      (Set.Ici 0) t := by
  have hKM := laguerre_KM hα
  let w : ℝ → ℝ := fun x => Real.exp (-x) * x ^ α / Real.Gamma (α + 1)
  obtain ⟨Pm, hPm⟩ := laguerre_is_poly α m
  obtain ⟨Pn, hPn⟩ := laguerre_is_poly α n
  let Qm : Polynomial ℝ := Polynomial.C (gBinom ((m : ℝ) + α) m)⁻¹ * Pm
  let Qn : Polynomial ℝ := Polynomial.C (gBinom ((n : ℝ) + α) n)⁻¹ * Pn
  have hQm : ∀ x, Qm.eval x = laguerreQ α m x := fun x => by
    simp [Qm, laguerreQ, hPm, div_eq_inv_mul]
  have hQn : ∀ x, Qn.eval x = laguerreQ α n x := fun x => by
    simp [Qn, laguerreQ, hPn, div_eq_inv_mul]
  let F : ℝ → ℝ → ℝ := fun u x => Real.exp (-u * x) * (laguerreQ α m x * laguerreQ α n x) * w x
  let F' : ℝ → ℝ → ℝ := fun u x =>
    (-x) * Real.exp (-u * x) * (laguerreQ α m x * laguerreQ α n x) * w x
  let bound : ℝ → ℝ := fun x =>
    x * Real.exp (-(1 / 2 : ℝ) * x) * x ^ α * (‖(Qm * Qn).eval x‖ / Real.Gamma (α + 1))
  have hbound_int : IntegrableOn bound (Set.Ioi 0) := by
    have hP := integrableOn_exp_rpow_poly (c := 1 / 2) (by norm_num) hα (Polynomial.X * (Qm * Qn))
    have hnorm := hP.norm.div_const (Real.Gamma (α + 1))
    refine IntegrableOn.congr_fun hnorm (fun x hx => ?_) measurableSet_Ioi
    dsimp only [bound]
    rw [Polynomial.eval_mul, Polynomial.eval_X, norm_mul, norm_mul, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
      Real.norm_of_nonneg hx.le]
    ring
  have hF_int : IntegrableOn (F t) (Set.Ioi 0) := by
    have hP := (integrableOn_exp_rpow_poly (c := t + 1) (by linarith) hα (Qm * Qn)).div_const
      (Real.Gamma (α + 1))
    refine IntegrableOn.congr_fun hP (fun x _ => ?_) measurableSet_Ioi
    dsimp only [F, w]
    rw [Polynomial.eval_mul, hQm, hQn, show -(t + 1) * x = -t * x + -x by ring, Real.exp_add]
    ring
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds (show -(1 / 2 : ℝ) < t by linarith)) ?_ hF_int ?_ ?_ hbound_int ?_).2
  · apply HasDerivAt.hasDerivWithinAt
    have hsc := hderiv.const_mul (piCoeff (laguerreLam α) laguerreMu n)
    refine hsc.congr_deriv ?_
    symm
    unfold laguerreTransition
    have hstep : ∀ x, (-x) * laguerreQ α m x =
        laguerreLam α m * (laguerreQ α (m + 1) x - laguerreQ α m x) +
          laguerreMu m * (laguerreQ α (m - 1) x - laguerreQ α m x) := by
      intro x; have r := hKM.2.2.2.2 m x; linear_combination -r
    have hint_k : ∀ k, IntegrableOn
        (fun x => Real.exp (-t * x) * (laguerreQ α k x * laguerreQ α n x) * w x) (Set.Ioi 0) := by
      intro k
      obtain ⟨Pk, hPk⟩ := laguerre_is_poly α k
      let Qk : Polynomial ℝ := Polynomial.C (gBinom ((k : ℝ) + α) k)⁻¹ * Pk
      have hP := (integrableOn_exp_rpow_poly (c := t + 1) (by linarith) hα (Qk * Qn)).div_const
        (Real.Gamma (α + 1))
      refine IntegrableOn.congr_fun hP (fun x _ => ?_) measurableSet_Ioi
      dsimp only [w, Qk]
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, hPk, hQn,
        show -(t + 1) * x = -t * x + -x by ring, Real.exp_add]
      unfold laguerreQ; ring
    have hcomb : laguerreLam α m *
          ((∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * (laguerreQ α (m + 1) x * laguerreQ α n x) * w x) -
           (∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * (laguerreQ α m x * laguerreQ α n x) * w x)) +
        laguerreMu m *
          ((∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * (laguerreQ α (m - 1) x * laguerreQ α n x) * w x) -
           (∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * (laguerreQ α m x * laguerreQ α n x) * w x)) =
        ∫ x in Set.Ioi (0 : ℝ), F' t x := by
      have hs1 := MeasureTheory.integral_sub (hint_k (m + 1)) (hint_k m)
      have hs2 := MeasureTheory.integral_sub (hint_k (m - 1)) (hint_k m)
      have ha := MeasureTheory.integral_add
        (((hint_k (m + 1)).sub (hint_k m)).const_mul (laguerreLam α m))
        (((hint_k (m - 1)).sub (hint_k m)).const_mul (laguerreMu m))
      dsimp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2 ha
      rw [← hs1, ← hs2, ← integral_const_mul, ← integral_const_mul, ← ha]
      congr 1; funext x
      dsimp only [F']
      linear_combination Real.exp (-t * x) * laguerreQ α n x * w x * (hstep x).symm
    rw [← hcomb]
    ring
  · filter_upwards with u
    have hc1 := km_continuous hKM m
    have hc2 := km_continuous hKM n
    have hF_cont : ContinuousOn (F u) (Set.Ioi 0) := by
      dsimp only [F, w]
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hc1.mul hc2)).continuousOn).mul
        (((Real.continuous_exp.comp continuous_id.neg).continuousOn.mul
          (continuousOn_id.rpow_const fun x hx => Or.inl hx.ne')).div_const _)
    exact hF_cont.aestronglyMeasurable measurableSet_Ioi
  · have hc1 := km_continuous hKM m
    have hc2 := km_continuous hKM n
    have hF'_cont : ContinuousOn (F' t) (Set.Ioi 0) := by
      dsimp only [F', w]
      exact (((continuous_id.neg.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        (hc1.mul hc2)).continuousOn).mul
        (((Real.continuous_exp.comp continuous_id.neg).continuousOn.mul
          (continuousOn_id.rpow_const fun x hx => Or.inl hx.ne')).div_const _)
    exact hF'_cont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u hu
    have hx0 : 0 < x := hx
    change -(1 / 2 : ℝ) < u at hu
    dsimp only [F', w, bound]
    rw [Polynomial.eval_mul, hQm, hQn, norm_mul, norm_mul, norm_mul, norm_div,
      norm_mul (Real.exp (-x)), norm_neg, Real.norm_of_nonneg hx0.le,
      Real.norm_of_nonneg (Real.exp_pos (-u * x)).le,
      Real.norm_of_nonneg (Real.exp_pos (-x)).le, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le]
    have hexp : Real.exp (-u * x) * Real.exp (-x) ≤ Real.exp (-(1 / 2 : ℝ) * x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hgpos : 0 ≤ ‖laguerreQ α m x * laguerreQ α n x‖ / Real.Gamma (α + 1) :=
      div_nonneg (norm_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le
    have hcalc : x * Real.exp (-u * x) * ‖laguerreQ α m x * laguerreQ α n x‖ *
        (Real.exp (-x) * x ^ α / Real.Gamma (α + 1)) =
        x * (Real.exp (-u * x) * Real.exp (-x)) * x ^ α *
          (‖laguerreQ α m x * laguerreQ α n x‖ / Real.Gamma (α + 1)) := by ring
    rw [hcalc]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ u _
    have h1 := (((hasDerivAt_id' u).neg.mul_const x).exp.mul_const
      (laguerreQ α m x * laguerreQ α n x)).mul_const (w x)
    exact h1.congr_deriv (by dsimp only [F', Pi.neg_apply]; ring)

/-!  Explicit closed form, generating function, and Chapman-Kolmogorov for Laguerre -/

def lagK (α t : ℝ) (m n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (min m n + 1),
    (m.choose j : ℝ) * gBinom ((n : ℝ) + α) (n - j) *
      (t ^ (m + n - 2 * j) / (1 + t) ^ ((m + n : ℝ) + α + 1))

lemma lagK_nonneg {α t : ℝ} (hα : -1 < α) (ht : 0 ≤ t) (m n : ℕ) :
    0 ≤ lagK α t m n := by
  unfold lagK
  apply Finset.sum_nonneg
  intro j hj
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  have hgb := (gBinom_pos hα n (n - j) (Nat.sub_le n j)).le
  have h1t : 0 < 1 + t := by linarith
  positivity

lemma negBinom_hasSum (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun l : ℕ => gBinom (a + (l : ℝ) - 1) l * x ^ l) (1 / (1 - x) ^ a) := by
  have hps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_one_iff]
    exact_mod_cast hx
  have hs := hps.hasSum hmem
  rw [zero_add] at hs
  have heq : (fun l : ℕ => (FormalMultilinearSeries.ofScalars ℝ
      (fun n => Ring.choose (a + (n : ℝ) - 1) n) l) fun _ => x) =
      fun l : ℕ => gBinom (a + (l : ℝ) - 1) l * x ^ l := by
    funext l
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, gBinom_eq_Ring_choose]
  rwa [heq] at hs

lemma lagK_genfun {α t r : ℝ} (hα : -1 < α) (ht : 0 ≤ t)
    (hpr : t / (1 + t) * |r| < 1) (m : ℕ) :
    HasSum (fun n : ℕ => lagK α t m n * r ^ n)
      (((t + (1 - t) * r) / (1 + t - t * r)) ^ m * (1 / (1 + t - t * r) ^ (α + 1))) := by
  let p : ℝ := t / (1 + t)
  let q : ℝ := 1 / (1 + t)
  have h1t : 0 < 1 + t := by linarith
  have hp_nn : 0 ≤ p := div_nonneg ht h1t.le
  have hq_pos : 0 < q := div_pos one_pos h1t
  have hpr_abs : |p * r| < 1 := by rw [abs_mul, abs_of_nonneg hp_nn]; exact hpr
  have h1mpr : 0 < 1 - p * r := by
    have := (abs_lt.mp hpr_abs).2; linarith
  have hterm : ∀ j ∈ Finset.range (m + 1),
      HasSum (fun n : ℕ =>
        (if j ≤ n then (m.choose j : ℝ) * gBinom ((n : ℝ) + α) (n - j) *
          (t ^ (m + n - 2 * j) / (1 + t) ^ ((m + n : ℝ) + α + 1)) * r ^ n else 0))
        ((m.choose j : ℝ) * p ^ (m - j) * (q ^ 2 * r / (1 - p * r)) ^ j *
          (q / (1 - p * r)) ^ (α + 1)) := by
    intro j hj
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    have hnb := negBinom_hasSum ((j : ℝ) + α + 1) hpr_abs
    have hsc := hnb.mul_left ((m.choose j : ℝ) * p ^ (m - j) * q ^ (2 * j) * q ^ (α + 1) * r ^ j)
    have hshift := (hasSum_nat_add_iff' j).mp (by
      have h0 : ∑ i ∈ Finset.range j,
          (if j ≤ i then (m.choose j : ℝ) * gBinom ((i : ℝ) + α) (i - j) *
            (t ^ (m + i - 2 * j) / (1 + t) ^ ((m + i : ℝ) + α + 1)) * r ^ i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => if_neg (by rw [Finset.mem_range] at hi; omega)
      rw [h0, sub_zero]
      have hfn : (fun l : ℕ => (m.choose j : ℝ) * p ^ (m - j) * q ^ (2 * j) * q ^ (α + 1) * r ^ j *
          (gBinom ((j : ℝ) + α + 1 + (l : ℝ) - 1) l * (p * r) ^ l)) =
          fun l : ℕ => (if j ≤ l + j then (m.choose j : ℝ) * gBinom (((l + j : ℕ) : ℝ) + α) (l + j - j) *
            (t ^ (m + (l + j) - 2 * j) / (1 + t) ^ (((m + (l + j) : ℕ) : ℝ) + α + 1)) * r ^ (l + j) else 0) := by
        funext l
        simp only [show j ≤ l + j by omega, ↓reduceIte, Nat.add_sub_cancel]
        have hpow1 : m + (l + j) - 2 * j = (m - j) + l := by omega
        have hpow2 : ((m + (l + j) : ℕ) : ℝ) + α + 1 =
            ((m - j + l + 2 * j : ℕ) : ℝ) + (α + 1) := by
          have hnat : ((m + (l + j) : ℕ) : ℝ) = ((m - j + l + 2 * j : ℕ) : ℝ) := by
            exact_mod_cast (show m + (l + j) = m - j + l + 2 * j by omega)
          linarith
        rw [hpow1, hpow2, Real.rpow_add h1t, Real.rpow_natCast,
          show (j : ℝ) + α + 1 + (l : ℝ) - 1 = ((l + j : ℕ) : ℝ) + α by push_cast; ring]
        dsimp only [p, q]
        rw [div_pow, div_pow, mul_pow, div_pow, Real.div_rpow zero_le_one h1t.le, Real.one_rpow,
          pow_add, pow_add, pow_add]
        ring
      have hval : (m.choose j : ℝ) * p ^ (m - j) * q ^ (2 * j) * q ^ (α + 1) * r ^ j *
          (1 / (1 - p * r) ^ ((j : ℝ) + α + 1)) =
          (m.choose j : ℝ) * p ^ (m - j) * (q ^ 2 * r / (1 - p * r)) ^ j *
            (q / (1 - p * r)) ^ (α + 1) := by
        rw [Real.div_rpow hq_pos.le h1mpr.le, div_pow (q ^ 2 * r), mul_pow (q ^ 2) r,
          show (j : ℝ) + α + 1 = (j : ℝ) + (α + 1) by ring,
          Real.rpow_add h1mpr, Real.rpow_natCast]
        have hq2 : (q ^ 2) ^ j = q ^ (2 * j) := by rw [← pow_mul]
        rw [hq2]
        ring
      have hsc' : HasSum (fun l : ℕ => if j ≤ l + j then (m.choose j : ℝ) *
            gBinom (((l + j : ℕ) : ℝ) + α) (l + j - j) *
            (t ^ (m + (l + j) - 2 * j) / (1 + t) ^ ((m : ℝ) + ((l + j : ℕ) : ℝ) + α + 1)) * r ^ (l + j) else 0)
          ((m.choose j : ℝ) * p ^ (m - j) * (q ^ 2 * r / (1 - p * r)) ^ j *
            (q / (1 - p * r)) ^ (α + 1)) := by
        rw [hfn, hval] at hsc
        simp_rw [Nat.cast_add m] at hsc
        exact hsc
      exact hsc')
    exact hshift
  have hsum := hasSum_sum hterm
  have hfin : (∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * p ^ (m - j) * (q ^ 2 * r / (1 - p * r)) ^ j *
        (q / (1 - p * r)) ^ (α + 1)) =
      ((t + (1 - t) * r) / (1 + t - t * r)) ^ m * (1 / (1 + t - t * r) ^ (α + 1)) := by
    rw [← Finset.sum_mul]
    have hbin : (∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * p ^ (m - j) * (q ^ 2 * r / (1 - p * r)) ^ j) =
        (q ^ 2 * r / (1 - p * r) + p) ^ m := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hbin]
    have hpos_den : 0 < 1 + t - t * r := by
      have := mul_pos h1t h1mpr
      dsimp only [p] at this
      field_simp [h1t.ne'] at this; linarith
    have h1 : q ^ 2 * r / (1 - p * r) + p = (t + (1 - t) * r) / (1 + t - t * r) := by
      dsimp only [p, q]
      field_simp [h1t.ne', hpos_den.ne', h1mpr.ne']
      ring
    have h2 : q / (1 - p * r) = 1 / (1 + t - t * r) := by
      dsimp only [p, q]
      field_simp [h1t.ne', h1mpr.ne', hpos_den.ne']
    rw [h1, h2, Real.div_rpow zero_le_one hpos_den.le, Real.one_rpow]
  rw [hfin] at hsum
  have hfn_all : (fun n => ∑ j ∈ Finset.range (m + 1),
      if j ≤ n then (m.choose j : ℝ) * gBinom ((n : ℝ) + α) (n - j) *
        (t ^ (m + n - 2 * j) / (1 + t) ^ ((m + n : ℝ) + α + 1)) * r ^ n else 0) =
      fun n => lagK α t m n * r ^ n := by
    funext n
    unfold lagK
    rw [Finset.sum_mul, Finset.sum_ite]
    have hfilt : (Finset.range (m + 1)).filter (fun j => j ≤ n) = Finset.range (min m n + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.sum_const_zero, add_zero]
  rwa [hfn_all] at hsum

lemma lagK_hasSum_one {α t : ℝ} (hα : -1 < α) (ht : 0 ≤ t) (m : ℕ) :
    HasSum (lagK α t m) 1 := by
  have h1t : 0 < 1 + t := by linarith
  have h := lagK_genfun hα ht (r := 1)
    (by simp only [abs_one, mul_one]; exact (div_lt_one h1t).mpr (by linarith)) m
  simpa [show t + (1 - t) * 1 = 1 by ring, show 1 + t - t * 1 = 1 by ring] using h

lemma power_series_unique {a b : ℕ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (ha : Summable (fun n => |a n| * r₀ ^ n))
    (hb : Summable (fun n => |b n| * r₀ ^ n))
    (heq : ∀ r : ℝ, 0 ≤ r → r < r₀ → ∑' n, a n * r ^ n = ∑' n, b n * r ^ n) :
    ∀ n, a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hshift : ∀ r : ℝ, 0 < r → r < r₀ →
        ∑' k, a (n + k) * r ^ k = ∑' k, b (n + k) * r ^ k := by
      intro r hr hrr
      have hsa : Summable (fun k => a k * r ^ k) :=
        Summable.of_norm_bounded (g := fun k => |a k| * r₀ ^ k) ha fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrr.le k) (abs_nonneg _)
      have hsb : Summable (fun k => b k * r ^ k) :=
        Summable.of_norm_bounded (g := fun k => |b k| * r₀ ^ k) hb fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrr.le k) (abs_nonneg _)
      have h1 := hsa.sum_add_tsum_nat_add n
      have h2 := hsb.sum_add_tsum_nat_add n
      have hfin : ∑ i ∈ Finset.range n, a i * r ^ i = ∑ i ∈ Finset.range n, b i * r ^ i :=
        Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
      have htail : ∑' k, a (k + n) * r ^ (k + n) = ∑' k, b (k + n) * r ^ (k + n) := by
        linarith [heq r hr.le hrr]
      have hfa : (∑' k, a (k + n) * r ^ (k + n)) = r ^ n * ∑' k, a (n + k) * r ^ k := by
        rw [← tsum_mul_left]
        apply tsum_congr; intro k; rw [add_comm k n, pow_add]; ring
      have hfb : (∑' k, b (k + n) * r ^ (k + n)) = r ^ n * ∑' k, b (n + k) * r ^ k := by
        rw [← tsum_mul_left]
        apply tsum_congr; intro k; rw [add_comm k n, pow_add]; ring
      rw [hfa, hfb] at htail
      exact mul_left_cancel₀ (pow_pos hr n).ne' htail
    have hlim : ∀ (c : ℕ → ℝ), Summable (fun k => |c k| * r₀ ^ k) →
        Tendsto (fun r : ℝ => ∑' k, c (n + k) * r ^ k) (𝓝[>] 0) (𝓝 (c n)) := by
      intro c hc
      have hcs : Summable (fun k => |c (n + k)| * r₀ ^ k) := by
        have h1 := (summable_nat_add_iff n).mpr hc
        have h2 := h1.mul_left ((r₀ ^ n)⁻¹)
        refine h2.congr fun k => ?_
        rw [add_comm k n, pow_add]
        field_simp [(pow_pos hr₀ n).ne']
      have htd : Tendsto (fun r : ℝ => ∑' k, c (n + k) * r ^ k) (𝓝[>] 0)
          (𝓝 (∑' k, if k = 0 then c n else 0)) := by
        refine tendsto_tsum_of_dominated_convergence hcs ?_ ?_
        · intro k
          cases k with
          | zero => simp [tendsto_const_nhds]
          | succ k =>
            have hc' : Continuous (fun r : ℝ => c (n + (k + 1)) * r ^ (k + 1)) := by fun_prop
            have h := (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
            simpa [zero_pow (Nat.succ_ne_zero k)] using h
        · filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr k
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr.1]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2.le k) (abs_nonneg _)
      simpa [tsum_ite_eq] using htd
    have hla := hlim a ha
    have hlb := hlim b hb
    have hlb' : Tendsto (fun r : ℝ => ∑' k, a (n + k) * r ^ k) (𝓝[>] 0) (𝓝 (b n)) :=
      hlb.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
        exact (hshift r hr.1 hr.2).symm)
    exact tendsto_nhds_unique hla hlb'

lemma lagK_deriv_formula {α : ℝ} (hα : -1 < α) (m n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun u => lagK α u m n)
      (∑ j ∈ Finset.range (min m n + 1),
        (m.choose j : ℝ) * gBinom ((n : ℝ) + α) (n - j) *
          (((m + n - 2 * j : ℕ) : ℝ) * t ^ (m + n - 2 * j - 1) * (1 + t) ^ ((m + n : ℝ) + α + 1) -
            t ^ (m + n - 2 * j) * (((m + n : ℝ) + α + 1) * (1 + t) ^ ((m + n : ℝ) + α))) /
            ((1 + t) ^ ((m + n : ℝ) + α + 1)) ^ 2) t := by
  have h1t : 0 < 1 + t := by linarith
  have hdiff_one : ∀ j ∈ Finset.range (min m n + 1),
      HasDerivAt (fun v => (m.choose j : ℝ) * gBinom ((n : ℝ) + α) (n - j) *
          (v ^ (m + n - 2 * j) / (1 + v) ^ ((m + n : ℝ) + α + 1)))
        ((m.choose j : ℝ) * gBinom ((n : ℝ) + α) (n - j) *
          (((m + n - 2 * j : ℕ) : ℝ) * t ^ (m + n - 2 * j - 1) * (1 + t) ^ ((m + n : ℝ) + α + 1) -
            t ^ (m + n - 2 * j) * (((m + n : ℝ) + α + 1) * (1 + t) ^ ((m + n : ℝ) + α))) /
            ((1 + t) ^ ((m + n : ℝ) + α + 1)) ^ 2) t := by
    intro j _
    have hnum : HasDerivAt (fun v : ℝ => v ^ (m + n - 2 * j))
        (((m + n - 2 * j : ℕ) : ℝ) * t ^ (m + n - 2 * j - 1)) t :=
      hasDerivAt_pow (m + n - 2 * j) t
    have hden : HasDerivAt (fun v : ℝ => (1 + v) ^ ((m + n : ℝ) + α + 1))
        (((m + n : ℝ) + α + 1) * (1 + t) ^ ((m + n : ℝ) + α)) t := by
      have h := (((hasDerivAt_id' t).const_add (1 : ℝ)).rpow_const (p := (m + n : ℝ) + α + 1)
        (Or.inl h1t.ne'))
      exact h.congr_deriv (by simp only [add_sub_cancel_right]; ring)
    have hdiv := (hnum.div hden (Real.rpow_pos_of_pos h1t _).ne').const_mul
      ((m.choose j : ℝ) * gBinom ((n : ℝ) + α) (n - j))
    exact hdiv.congr_deriv (by ring)
  exact HasDerivAt.fun_sum (u := Finset.range (min m n + 1)) hdiff_one

lemma lagK_backward {α t : ℝ} (hα : -1 < α) (ht : 0 ≤ t) (m n : ℕ) :
    HasDerivAt (fun u => lagK α u m n)
      (laguerreLam α m * (lagK α t (m + 1) n - lagK α t m n) +
        laguerreMu m * (lagK α t (m - 1) n - lagK α t m n)) t := by
  let D : ℝ → ℕ → ℝ := fun u k =>
    ∑ j ∈ Finset.range (min m k + 1),
      (m.choose j : ℝ) * gBinom ((k : ℝ) + α) (k - j) *
        (((m + k - 2 * j : ℕ) : ℝ) * u ^ (m + k - 2 * j - 1) * (1 + u) ^ ((m + k : ℝ) + α + 1) -
          u ^ (m + k - 2 * j) * (((m + k : ℝ) + α + 1) * (1 + u) ^ ((m + k : ℝ) + α))) /
          ((1 + u) ^ ((m + k : ℝ) + α + 1)) ^ 2
  let R : ℝ → ℕ → ℝ := fun u k =>
    laguerreLam α m * (lagK α u (m + 1) k - lagK α u m k) +
      laguerreMu m * (lagK α u (m - 1) k - lagK α u m k)
  have hD_pos : ∀ u : ℝ, 0 < u → ∀ k : ℕ, D u k = R u k := by
    intro u hu
    let A : ℕ := Nat.ceil (max 0 α)
    have hD_bound : ∀ k : ℕ, ∀ v ∈ Set.Ioo (0 : ℝ) (u + 1),
        |D v k| ≤ (m + 1 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (k + A) *
          (2 * ((m + k : ℝ) + α + 2)) := by
      intro k v hv
      have hv0 : 0 < v := hv.1
      have h1v : 1 < 1 + v := by linarith
      have h1v_pos : 0 < 1 + v := by linarith
      dsimp only [D]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ j ∈ Finset.range (min m k + 1),
          |(m.choose j : ℝ) * gBinom ((k : ℝ) + α) (k - j) *
            (((m + k - 2 * j : ℕ) : ℝ) * v ^ (m + k - 2 * j - 1) * (1 + v) ^ ((m + k : ℝ) + α + 1) -
              v ^ (m + k - 2 * j) * (((m + k : ℝ) + α + 1) * (1 + v) ^ ((m + k : ℝ) + α))) /
              ((1 + v) ^ ((m + k : ℝ) + α + 1)) ^ 2| ≤
          (2 : ℝ) ^ m * (2 : ℝ) ^ (k + A) * (2 * ((m + k : ℝ) + α + 2)) := by
        intro j hj
        rw [Finset.mem_range, Nat.lt_succ_iff] at hj
        have hjm : j ≤ m := le_trans hj (min_le_left m k)
        have hjk : j ≤ k := le_trans hj (min_le_right m k)
        have hch_le : (m.choose j : ℝ) ≤ (2 : ℝ) ^ m := by
          have : m.choose j ≤ 2 ^ m :=
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose m)
          exact_mod_cast this
        have hgb_pos : 0 ≤ gBinom ((k : ℝ) + α) (k - j) := (gBinom_pos hα k (k - j) (Nat.sub_le k j)).le
        have hgb_le : gBinom ((k : ℝ) + α) (k - j) ≤ (2 : ℝ) ^ (k + A) :=
          gBinom_le_two_pow hα k (k - j) (Nat.sub_le k j)
        have hden_pos : 0 < (1 + v) ^ ((m + k : ℝ) + α + 1) := Real.rpow_pos_of_pos h1v_pos _
        have hpow_le1 : v ^ (m + k - 2 * j - 1) / (1 + v) ^ ((m + k : ℝ) + α + 1) ≤ 1 := by
          rw [div_le_one hden_pos]
          have h1 : v ^ (m + k - 2 * j - 1) ≤ (1 + v) ^ (m + k - 2 * j - 1) :=
            pow_le_pow_left₀ hv0.le (by linarith) _
          have h2 : (1 + v) ^ (m + k - 2 * j - 1) ≤ (1 + v) ^ ((m + k : ℝ) + α + 1) := by
            rw [← Real.rpow_natCast]
            apply Real.rpow_le_rpow_of_exponent_le h1v.le
            have : ((m + k - 2 * j - 1 : ℕ) : ℝ) ≤ (m + k : ℝ) := by
              exact_mod_cast (show m + k - 2 * j - 1 ≤ m + k by omega)
            linarith
          exact h1.trans h2
        have hpow_le2 : v ^ (m + k - 2 * j) * (1 + v) ^ ((m + k : ℝ) + α) /
            ((1 + v) ^ ((m + k : ℝ) + α + 1)) ^ 2 ≤ 1 := by
          have hrew : (1 + v) ^ ((m + k : ℝ) + α + 1) = (1 + v) ^ ((m + k : ℝ) + α) * (1 + v) :=
            Real.rpow_add_one h1v_pos.ne' _
          rw [div_le_one (sq_pos_of_pos hden_pos)]
          have h1 : v ^ (m + k - 2 * j) ≤ (1 + v) ^ ((m + k : ℝ) + α + 1) := by
            calc v ^ (m + k - 2 * j) ≤ (1 + v) ^ (m + k - 2 * j) :=
                  pow_le_pow_left₀ hv0.le (by linarith) _
              _ = (1 + v) ^ ((m + k - 2 * j : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
              _ ≤ (1 + v) ^ ((m + k : ℝ) + α + 1) := by
                  apply Real.rpow_le_rpow_of_exponent_le h1v.le
                  have : ((m + k - 2 * j : ℕ) : ℝ) ≤ (m + k : ℝ) := by
                    exact_mod_cast (show m + k - 2 * j ≤ m + k by omega)
                  linarith
          have h2 : (1 + v) ^ ((m + k : ℝ) + α) ≤ (1 + v) ^ ((m + k : ℝ) + α + 1) :=
            Real.rpow_le_rpow_of_exponent_le h1v.le (by linarith)
          rw [sq]
          exact mul_le_mul h1 h2 (Real.rpow_nonneg h1v_pos.le _) hden_pos.le
        have hfrac_le : |(((m + k - 2 * j : ℕ) : ℝ) * v ^ (m + k - 2 * j - 1) *
              (1 + v) ^ ((m + k : ℝ) + α + 1) -
              v ^ (m + k - 2 * j) * (((m + k : ℝ) + α + 1) * (1 + v) ^ ((m + k : ℝ) + α))) /
              ((1 + v) ^ ((m + k : ℝ) + α + 1)) ^ 2| ≤ 2 * ((m + k : ℝ) + α + 2) := by
          rw [sub_div]
          refine (abs_sub _ _).trans ?_
          have hA1 : |((m + k - 2 * j : ℕ) : ℝ) * v ^ (m + k - 2 * j - 1) *
              (1 + v) ^ ((m + k : ℝ) + α + 1) / ((1 + v) ^ ((m + k : ℝ) + α + 1)) ^ 2| ≤
              (m + k : ℝ) + α + 2 := by
            rw [abs_of_nonneg (by positivity)]
            have hsimp : ((m + k - 2 * j : ℕ) : ℝ) * v ^ (m + k - 2 * j - 1) *
                (1 + v) ^ ((m + k : ℝ) + α + 1) / ((1 + v) ^ ((m + k : ℝ) + α + 1)) ^ 2 =
                ((m + k - 2 * j : ℕ) : ℝ) * (v ^ (m + k - 2 * j - 1) / (1 + v) ^ ((m + k : ℝ) + α + 1)) := by
              rw [sq]; field_simp [hden_pos.ne']
            rw [hsimp]
            have hcoeff : ((m + k - 2 * j : ℕ) : ℝ) ≤ (m + k : ℝ) + α + 2 := by
              have : ((m + k - 2 * j : ℕ) : ℝ) ≤ (m + k : ℝ) := by
                exact_mod_cast (show m + k - 2 * j ≤ m + k by omega)
              linarith
            exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hpow_le1).trans hcoeff
          have hA2 : |v ^ (m + k - 2 * j) * (((m + k : ℝ) + α + 1) * (1 + v) ^ ((m + k : ℝ) + α)) /
              ((1 + v) ^ ((m + k : ℝ) + α + 1)) ^ 2| ≤ (m + k : ℝ) + α + 2 := by
            have hpos_coef : 0 < (m + k : ℝ) + α + 1 := by
              linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
            rw [abs_of_nonneg (by positivity)]
            have hsimp : v ^ (m + k - 2 * j) * (((m + k : ℝ) + α + 1) * (1 + v) ^ ((m + k : ℝ) + α)) /
                ((1 + v) ^ ((m + k : ℝ) + α + 1)) ^ 2 =
                ((m + k : ℝ) + α + 1) * (v ^ (m + k - 2 * j) * (1 + v) ^ ((m + k : ℝ) + α) /
                  ((1 + v) ^ ((m + k : ℝ) + α + 1)) ^ 2) := by ring
            rw [hsimp]
            exact (mul_le_of_le_one_right hpos_coef.le hpow_le2).trans (by linarith)
          linarith
        rw [mul_div_assoc, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hgb_pos]
        exact mul_le_mul (mul_le_mul hch_le hgb_le hgb_pos (by positivity)) hfrac_le
          (abs_nonneg _) (by positivity)
      calc ∑ j ∈ Finset.range (min m k + 1),
            |(m.choose j : ℝ) * gBinom ((k : ℝ) + α) (k - j) *
              (((m + k - 2 * j : ℕ) : ℝ) * v ^ (m + k - 2 * j - 1) * (1 + v) ^ ((m + k : ℝ) + α + 1) -
                v ^ (m + k - 2 * j) * (((m + k : ℝ) + α + 1) * (1 + v) ^ ((m + k : ℝ) + α))) /
                ((1 + v) ^ ((m + k : ℝ) + α + 1)) ^ 2|
          ≤ ∑ _j ∈ Finset.range (min m k + 1),
              (2 : ℝ) ^ m * (2 : ℝ) ^ (k + A) * (2 * ((m + k : ℝ) + α + 2)) :=
            Finset.sum_le_sum hterm_le
        _ = ((min m k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (k + A) * (2 * ((m + k : ℝ) + α + 2))) := by
            simp
        _ ≤ (m + 1 : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (k + A) * (2 * ((m + k : ℝ) + α + 2))) := by
            apply mul_le_mul_of_nonneg_right
            · exact_mod_cast (show min m k + 1 ≤ m + 1 by omega)
            · have : (0 : ℝ) < (m + k : ℝ) + α + 2 := by
                linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
              positivity
        _ = _ := by ring
    let r₀ : ℝ := 1 / 4
    have hr₀ : 0 < r₀ := by norm_num
    have hpoly_geom : Summable (fun k : ℕ => ((k : ℝ) + (m : ℝ) + α + 2) * (1 / 2 : ℝ) ^ k) := by
      have h1 : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
        simpa [pow_one] using
          summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
      have h2 : Summable (fun k : ℕ => ((m : ℝ) + α + 2) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine (h1.add h2).congr fun k => by ring
    have hD_summ : Summable (fun k : ℕ => |D u k| * r₀ ^ k) := by
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
        (hpoly_geom.mul_left ((m + 1 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ A * 2))
      have hb := hD_bound k u ⟨hu, by linarith⟩
      calc |D u k| * r₀ ^ k
          ≤ ((m + 1 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (k + A) * (2 * ((m + k : ℝ) + α + 2))) *
              (1 / 4 : ℝ) ^ k := mul_le_mul_of_nonneg_right hb (by positivity)
        _ = ((m + 1 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ A * 2) *
              (((k : ℝ) + (m : ℝ) + α + 2) * (1 / 2 : ℝ) ^ k) := by
            have hpow : (2 : ℝ) ^ (k + A) * (1 / 4 : ℝ) ^ k = (2 : ℝ) ^ A * (1 / 2 : ℝ) ^ k := by
              rw [pow_add, mul_right_comm, ← mul_pow, mul_comm]; norm_num
            linear_combination ((m + 1 : ℝ) * (2 : ℝ) ^ m * (2 * ((m + k : ℝ) + α + 2))) * hpow
    have hR_summ : Summable (fun k : ℕ => |R u k| * r₀ ^ k) := by
      have hlag_s (a : ℕ) : Summable (fun k : ℕ => lagK α u a k * r₀ ^ k) := by
        have h1u : 0 < 1 + u := by linarith
        exact (lagK_genfun hα hu.le (r := r₀) (by
          rw [abs_of_pos hr₀]
          have : u / (1 + u) < 1 := (div_lt_one h1u).mpr (by linarith)
          have hr₀1 : r₀ < 1 := by norm_num [r₀]
          nlinarith) a).summable
      have hcomb : Summable (fun k : ℕ =>
          (|laguerreLam α m| * (lagK α u (m + 1) k + lagK α u m k) +
           |laguerreMu m| * (lagK α u (m - 1) k + lagK α u m k)) * r₀ ^ k) := by
        have h1 := ((hlag_s (m + 1)).add (hlag_s m)).mul_left |laguerreLam α m|
        have h2 := ((hlag_s (m - 1)).add (hlag_s m)).mul_left |laguerreMu m|
        exact (h1.add h2).congr fun k => by ring
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hcomb
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp only [R]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hle1 : |lagK α u (m + 1) k - lagK α u m k| ≤ lagK α u (m + 1) k + lagK α u m k := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (lagK_nonneg hα hu.le _ _), abs_of_nonneg (lagK_nonneg hα hu.le _ _)]
      have hle2 : |lagK α u (m - 1) k - lagK α u m k| ≤ lagK α u (m - 1) k + lagK α u m k := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (lagK_nonneg hα hu.le _ _), abs_of_nonneg (lagK_nonneg hα hu.le _ _)]
      gcongr
    have heq_ps : ∀ r : ℝ, 0 ≤ r → r < r₀ → ∑' k, D u k * r ^ k = ∑' k, R u k * r ^ k := by
      intro r hr hrr
      have hrr4 : r < 1 / 4 := hrr
      have hG_deriv : HasDerivAt (fun v => ((v + (1 - v) * r) / (1 + v - v * r)) ^ m *
            (1 / (1 + v - v * r) ^ (α + 1)))
          (laguerreLam α m *
              (((u + (1 - u) * r) / (1 + u - u * r)) ^ (m + 1) * (1 / (1 + u - u * r) ^ (α + 1)) -
               ((u + (1 - u) * r) / (1 + u - u * r)) ^ m * (1 / (1 + u - u * r) ^ (α + 1))) +
            laguerreMu m *
              (((u + (1 - u) * r) / (1 + u - u * r)) ^ (m - 1) * (1 / (1 + u - u * r) ^ (α + 1)) -
               ((u + (1 - u) * r) / (1 + u - u * r)) ^ m * (1 / (1 + u - u * r) ^ (α + 1)))) u := by
        have hden : 0 < 1 + u - u * r := by nlinarith
        have hA_d : HasDerivAt (fun v => (v + (1 - v) * r) / (1 + v - v * r))
            (((1 - r) / (1 + u - u * r)) ^ 2) u := by
          have h1 : HasDerivAt (fun v => v + (1 - v) * r) (1 - r) u :=
            ((hasDerivAt_id' u).add (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).mul_const r)).congr_deriv
              (by ring)
          have h2 : HasDerivAt (fun v => 1 + v - v * r) (1 - r) u :=
            (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).sub ((hasDerivAt_id' u).mul_const r)).congr_deriv
              (by ring)
          exact (h1.div h2 hden.ne').congr_deriv (by field_simp [hden.ne']; ring)
        have hB_d : HasDerivAt (fun v => 1 / (1 + v - v * r) ^ (α + 1))
            (-(α + 1) * (1 - r) / (1 + u - u * r) * (1 / (1 + u - u * r) ^ (α + 1))) u := by
          have h2 : HasDerivAt (fun v => 1 + v - v * r) (1 - r) u :=
            (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).sub ((hasDerivAt_id' u).mul_const r)).congr_deriv
              (by ring)
          have hpos_d : HasDerivAt (fun v => (1 + v - v * r) ^ (α + 1))
              ((α + 1) * (1 + u - u * r) ^ α * (1 - r)) u :=
            (h2.rpow_const (p := α + 1) (Or.inl hden.ne')).congr_deriv
              (by simp only [add_sub_cancel_right]; ring)
          have hinv : HasDerivAt (fun v => ((1 + v - v * r) ^ (α + 1))⁻¹)
              (-(α + 1) * (1 - r) / (1 + u - u * r) * (1 / (1 + u - u * r) ^ (α + 1))) u :=
            (hpos_d.inv (Real.rpow_pos_of_pos hden _).ne').congr_deriv (by
              rw [show (1 + u - u * r) ^ (α + 1) = (1 + u - u * r) * (1 + u - u * r) ^ α by
                rw [Real.rpow_add_one hden.ne', mul_comm]]
              have hpa : (1 + u - u * r) ^ α ≠ 0 := (Real.rpow_pos_of_pos hden _).ne'
              field_simp [hden.ne', hpa])
          exact hinv.congr_of_eventuallyEq (Eventually.of_forall fun v => one_div _)
        have hprod := (hA_d.fun_pow m).fun_mul hB_d
        refine hprod.congr_deriv ?_
        let A0 : ℝ := (u + (1 - u) * r) / (1 + u - u * r)
        let B0 : ℝ := 1 / (1 + u - u * r) ^ (α + 1)
        have hAm1 : A0 - 1 = -(1 - r) / (1 + u - u * r) := by
          dsimp only [A0]; field_simp [hden.ne']; ring
        have hA_sq : ((1 - r) / (1 + u - u * r)) ^ 2 = (A0 - 1) ^ 2 := by rw [hAm1]; ring
        have hB_fac : -(α + 1) * (1 - r) / (1 + u - u * r) = (α + 1) * (A0 - 1) := by rw [hAm1]; ring
        change ((m : ℝ) * A0 ^ (m - 1) * ((1 - r) / (1 + u - u * r)) ^ 2) * B0 +
            A0 ^ m * (-(α + 1) * (1 - r) / (1 + u - u * r) * B0) =
          laguerreLam α m * (A0 ^ (m + 1) * B0 - A0 ^ m * B0) +
            laguerreMu m * (A0 ^ (m - 1) * B0 - A0 ^ m * B0)
        rw [hA_sq, hB_fac]
        unfold laguerreLam laguerreMu
        cases m with
        | zero => simp; ring
        | succ m => simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring
      have htsum_deriv : HasDerivAt (fun v => ∑' k, lagK α v m k * r ^ k)
          (∑' k, D u k * r ^ k) u := by
        have hU : Summable (fun k : ℕ => ((m + 1 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ A * 2) *
            (((k : ℝ) + (m : ℝ) + α + 2) * (1 / 2 : ℝ) ^ k)) := hpoly_geom.mul_left _
        refine hasDerivAt_tsum_of_isPreconnected
          hU isOpen_Ioo isPreconnected_Ioo
          (fun k v hv => (lagK_deriv_formula hα m k hv.1.le).mul_const (r ^ k))
          (fun k v hv => by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr]
            have hpos_coef : 0 ≤ (m + k : ℝ) + α + 2 := by
              linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
            calc |D v k| * r ^ k
                ≤ ((m + 1 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (k + A) * (2 * ((m + k : ℝ) + α + 2))) *
                    (1 / 4 : ℝ) ^ k :=
                  mul_le_mul (hD_bound k v hv) (pow_le_pow_left₀ hr hrr4.le k) (by positivity) (by positivity)
              _ = _ := by
                  have hpow : (2 : ℝ) ^ (k + A) * (1 / 4 : ℝ) ^ k = (2 : ℝ) ^ A * (1 / 2 : ℝ) ^ k := by
                    rw [pow_add, mul_right_comm, ← mul_pow, mul_comm]; norm_num
                  linear_combination ((m + 1 : ℝ) * (2 : ℝ) ^ m * (2 * ((m + k : ℝ) + α + 2))) * hpow)
          ⟨hu, by linarith⟩
          ((lagK_genfun hα hu.le (r := r) (by
            rw [abs_of_nonneg hr]
            have : u / (1 + u) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            nlinarith) m).summable)
          ⟨hu, by linarith⟩
      have hcongr : (fun v => ∑' k, lagK α v m k * r ^ k) =ᶠ[𝓝 u]
          (fun v => ((v + (1 - v) * r) / (1 + v - v * r)) ^ m *
            (1 / (1 + v - v * r) ^ (α + 1))) := by
        filter_upwards [Ioi_mem_nhds hu] with v hv
        have hv0 : 0 < v := hv
        have h1v : 0 < 1 + v := by linarith
        exact (lagK_genfun hα hv0.le (r := r) (by
          rw [abs_of_nonneg hr]
          have : v / (1 + v) < 1 := (div_lt_one h1v).mpr (by linarith)
          nlinarith) m).tsum_eq
      have hG_deriv' := hG_deriv.congr_of_eventuallyEq hcongr
      have heq_d := htsum_deriv.unique hG_deriv'
      have hR_val : HasSum (fun k => R u k * r ^ k)
          (laguerreLam α m *
              (((u + (1 - u) * r) / (1 + u - u * r)) ^ (m + 1) * (1 / (1 + u - u * r) ^ (α + 1)) -
               ((u + (1 - u) * r) / (1 + u - u * r)) ^ m * (1 / (1 + u - u * r) ^ (α + 1))) +
            laguerreMu m *
              (((u + (1 - u) * r) / (1 + u - u * r)) ^ (m - 1) * (1 / (1 + u - u * r) ^ (α + 1)) -
               ((u + (1 - u) * r) / (1 + u - u * r)) ^ m * (1 / (1 + u - u * r) ^ (α + 1)))) := by
        have hgf (a : ℕ) := lagK_genfun hα hu.le (r := r) (by
          rw [abs_of_nonneg hr]
          have : u / (1 + u) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          nlinarith) a
        have hcomb := (((hgf (m + 1)).sub (hgf m)).mul_left (laguerreLam α m)).add
          (((hgf (m - 1)).sub (hgf m)).mul_left (laguerreMu m))
        have hfn : (fun k => laguerreLam α m * (lagK α u (m + 1) k * r ^ k - lagK α u m k * r ^ k) +
            laguerreMu m * (lagK α u (m - 1) k * r ^ k - lagK α u m k * r ^ k)) =
            fun k => R u k * r ^ k := by
          funext k; dsimp only [R]; ring
        rwa [hfn] at hcomb
      rw [heq_d, ← hR_val.tsum_eq]
    exact power_series_unique hr₀ hD_summ hR_summ heq_ps
  have hDR_eq : D t n = R t n := by
    rcases ht.eq_or_lt with rfl | hpos
    · have hcontD : ContinuousAt (fun u => D u n) 0 := by
        have hcon : ContinuousOn (fun u => D u n) (Set.Ioi (-1 : ℝ)) := by
          dsimp only [D]
          refine continuousOn_finset_sum _ fun j _ => ?_
          have h1 : ContinuousOn (fun u : ℝ => (1 + u) ^ ((m + n : ℝ) + α + 1)) (Set.Ioi (-1 : ℝ)) :=
            (continuousOn_const.add continuousOn_id).rpow_const fun u hu => Or.inl (by dsimp; linarith [Set.mem_Ioi.mp hu])
          have h2 : ContinuousOn (fun u : ℝ => (1 + u) ^ ((m + n : ℝ) + α)) (Set.Ioi (-1 : ℝ)) :=
            (continuousOn_const.add continuousOn_id).rpow_const fun u hu => Or.inl (by dsimp; linarith [Set.mem_Ioi.mp hu])
          have hnum : ContinuousOn (fun u : ℝ =>
              (m.choose j : ℝ) * gBinom ((n : ℝ) + α) (n - j) *
                (((m + n - 2 * j : ℕ) : ℝ) * u ^ (m + n - 2 * j - 1) *
                  (1 + u) ^ ((m + n : ℝ) + α + 1) -
                  u ^ (m + n - 2 * j) * (((m + n : ℝ) + α + 1) * (1 + u) ^ ((m + n : ℝ) + α))))
              (Set.Ioi (-1 : ℝ)) := by
            refine continuousOn_const.mul ?_
            exact ((continuousOn_const.mul (continuous_pow _).continuousOn).mul h1).sub
              ((continuous_pow _).continuousOn.mul (continuousOn_const.mul h2))
          exact hnum.div (h1.pow 2) fun u hu =>
            (sq_pos_of_pos (Real.rpow_pos_of_pos (by linarith [Set.mem_Ioi.mp hu]) _)).ne'
        exact hcon.continuousAt (Ioi_mem_nhds (by norm_num))
      have hcontK : ∀ a, ContinuousAt (fun u => lagK α u a n) 0 := by
        intro a
        have hcon : ContinuousOn (fun u => lagK α u a n) (Set.Ioi (-1 : ℝ)) := by
          unfold lagK
          refine continuousOn_finset_sum _ fun j _ => ?_
          have h1 : ContinuousOn (fun u : ℝ => (1 + u) ^ ((a + n : ℝ) + α + 1)) (Set.Ioi (-1 : ℝ)) :=
            (continuousOn_const.add continuousOn_id).rpow_const fun u hu => Or.inl (by dsimp; linarith [Set.mem_Ioi.mp hu])
          exact continuousOn_const.mul ((continuous_pow _).continuousOn.div h1
            fun u hu => (Real.rpow_pos_of_pos (by linarith [Set.mem_Ioi.mp hu]) _).ne')
        exact hcon.continuousAt (Ioi_mem_nhds (by norm_num))
      have hcontR : ContinuousAt (fun u => R u n) 0 := by
        dsimp only [R]
        exact (continuousAt_const.mul ((hcontK (m + 1)).sub (hcontK m))).add
          (continuousAt_const.mul ((hcontK (m - 1)).sub (hcontK m)))
      have ht1 := hcontD.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have ht2 := hcontR.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have ht2' : Tendsto (fun u => D u n) (𝓝[>] (0 : ℝ)) (𝓝 (R 0 n)) :=
        ht2.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu; exact (hD_pos u hu n).symm)
      exact tendsto_nhds_unique ht1 ht2'
    · exact hD_pos t hpos n
  change HasDerivAt (fun u => lagK α u m n) (R t n) t
  rw [← hDR_eq]
  exact lagK_deriv_formula hα m n ht

lemma laguerreTransition_eq_lagK {α : ℝ} (hα : -1 < α) (m : ℕ) :
    ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → laguerreTransition α t m n = lagK α t m n := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      intro n t ht
      unfold laguerreTransition lagK
      simp only [Nat.zero_min, zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one,
        Nat.sub_zero, mul_zero, one_mul, Nat.cast_zero, zero_add]
      have hpi := laguerre_piCoeff hα n
      have hrew : piCoeff (laguerreLam α) laguerreMu n *
          (∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * (laguerreQ α 0 x * laguerreQ α n x) *
            (Real.exp (-x) * x ^ α / Real.Gamma (α + 1))) =
          ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * laguerre α n x *
            (Real.exp (-x) * x ^ α / Real.Gamma (α + 1)) := by
        rw [← MeasureTheory.integral_const_mul, hpi]
        congr 1; funext x
        have hp := (gBinom_pos hα n n le_rfl).ne'
        have hQ0 : laguerreQ α 0 x = 1 := by simp [laguerreQ, laguerre, gBinom_zero]
        rw [hQ0, one_mul]
        unfold laguerreQ
        field_simp [hp]
      rw [hrew, laguerre_laplace hα (by linarith) n]
    | succ m =>
      intro n t ht
      have h1 := laguerreTransition_backward hα ht m n
      have h2 := (lagK_backward hα ht m n).hasDerivWithinAt (s := Set.Ici 0)
      have hcongr : Set.EqOn (fun u => laguerreTransition α u m n) (fun u => lagK α u m n) (Set.Ici 0) :=
        fun u hu => ih m (by omega) n u hu
      have h2' := h2.congr hcongr (hcongr ht)
      have heq := (h1.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
        (h2'.derivWithin (uniqueDiffOn_Ici 0 t ht))
      have hm_eq : laguerreTransition α t m n = lagK α t m n := ih m (by omega) n t ht
      have hprev : laguerreMu m * (laguerreTransition α t (m - 1) n - laguerreTransition α t m n) =
          laguerreMu m * (lagK α t (m - 1) n - lagK α t m n) := by
        cases m with
        | zero => simp [laguerreMu]
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [ih k (by omega) n t ht, hm_eq]
      rw [hprev, hm_eq] at heq
      have hlam_pos : 0 < laguerreLam α m := by
        unfold laguerreLam; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hsub : laguerreLam α m * laguerreTransition α t (m + 1) n =
          laguerreLam α m * lagK α t (m + 1) n := by linarith
      exact mul_left_cancel₀ hlam_pos.ne' hsub

lemma laguerreTransition_zero {α : ℝ} (hα : -1 < α) (m n : ℕ) :
    laguerreTransition α 0 m n = if m = n then 1 else 0 := by
  unfold laguerreTransition
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, laguerre_ortho hα m n]
  split_ifs with h
  · subst h
    have hKM := laguerre_KM hα
    rw [mul_one_div_cancel (piCoeff_pos hKM.2.2.1 hKM.2.2.2.1 m).ne']
  · rw [mul_zero]

lemma laguerreTransition_reversibility {α : ℝ} (t : ℝ) (m n : ℕ) :
    piCoeff (laguerreLam α) laguerreMu m * laguerreTransition α t m n =
      piCoeff (laguerreLam α) laguerreMu n * laguerreTransition α t n m := by
  unfold laguerreTransition
  have hcomm : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * (laguerreQ α m x * laguerreQ α n x) *
      (Real.exp (-x) * x ^ α / Real.Gamma (α + 1))) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-t * x) * (laguerreQ α n x * laguerreQ α m x) *
      (Real.exp (-x) * x ^ α / Real.Gamma (α + 1)) := by
    congr 1; funext x; ring
  rw [hcomm]; ring

lemma laguerreTransition_forward {α t : ℝ} (hα : -1 < α) (ht : 0 ≤ t) (m n : ℕ) :
    HasDerivWithinAt (fun u => laguerreTransition α u m n)
      ((if n = 0 then 0 else laguerreLam α (n - 1) * laguerreTransition α t m (n - 1)) -
        (laguerreLam α n + laguerreMu n) * laguerreTransition α t m n +
        laguerreMu (n + 1) * laguerreTransition α t m (n + 1))
      (Set.Ici 0) t := by
  have hKM := laguerre_KM hα
  have hback := laguerreTransition_backward hα ht n m
  have hscaled := hback.const_mul
    (piCoeff (laguerreLam α) laguerreMu n / piCoeff (laguerreLam α) laguerreMu m)
  have hpim : piCoeff (laguerreLam α) laguerreMu m ≠ 0 :=
    (piCoeff_pos hKM.2.2.1 hKM.2.2.2.1 m).ne'
  have hfun : (fun u => (piCoeff (laguerreLam α) laguerreMu n /
      piCoeff (laguerreLam α) laguerreMu m) * laguerreTransition α u n m) =
      fun u => laguerreTransition α u m n := by
    funext u
    have hrev := laguerreTransition_reversibility (α := α) u m n
    field_simp; linarith
  rw [hfun] at hscaled
  refine hscaled.congr_deriv ?_
  symm
  have hrev0 := laguerreTransition_reversibility (α := α) t m n
  have hrev1 := laguerreTransition_reversibility (α := α) t m (n + 1)
  have hbal1 := piCoeff_balance (lam := laguerreLam α) hKM.2.2.2.1 n
  cases n with
  | zero =>
    simp only [↓reduceIte, hKM.2.1, add_zero, zero_mul, zero_sub]
    field_simp
    linear_combination -(laguerreTransition α t 1 m) * hbal1 +
      laguerreMu 1 * hrev1 - laguerreLam α 0 * hrev0
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hrevm := laguerreTransition_reversibility (α := α) t m n
    have hbal0 := piCoeff_balance (lam := laguerreLam α) hKM.2.2.2.1 n
    field_simp
    linear_combination -(laguerreTransition α t (n + 2) m) * hbal1 +
      laguerreMu (n + 2) * hrev1 -
      (laguerreLam α (n + 1) + laguerreMu (n + 1)) * hrev0 +
      (laguerreTransition α t n m) * hbal0 +
      laguerreLam α n * hrevm

lemma laguerreTransition_chapman {α s t : ℝ} (hα : -1 < α) (hs : 0 ≤ s) (ht : 0 ≤ t) (m n : ℕ) :
    HasSum (fun i => laguerreTransition α s m i * laguerreTransition α t i n)
      (laguerreTransition α (s + t) m n) := by
  simp_rw [fun i => laguerreTransition_eq_lagK hα m i s hs,
    fun i => laguerreTransition_eq_lagK hα i n t ht,
    laguerreTransition_eq_lagK hα m n (s + t) (add_nonneg hs ht)]
  have hle_one (u : ℝ) (hu : 0 ≤ u) (a b : ℕ) : lagK α u a b ≤ 1 := by
    rw [← (lagK_hasSum_one hα hu a).tsum_eq]
    exact (lagK_hasSum_one hα hu a).summable.le_tsum b (fun j _ => lagK_nonneg hα hu a j)
  have hsumm_ck (k : ℕ) : Summable (fun i => lagK α s m i * lagK α t i k) :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg (lagK_nonneg hα hs m i) (lagK_nonneg hα ht i k))
      (fun i => mul_le_of_le_one_right (lagK_nonneg hα hs m i) (hle_one t ht i k))
      (lagK_hasSum_one hα hs m).summable
  let lhs : ℕ → ℝ := fun k => ∑' i, lagK α s m i * lagK α t i k
  suffices heq : lhs n = lagK α (s + t) m n by
    rw [← heq]
    exact (hsumm_ck n).hasSum
  let r₀ : ℝ := 1 / 2
  have hr₀ : 0 < r₀ := by norm_num
  have hlhs_nn (k : ℕ) : 0 ≤ lhs k :=
    tsum_nonneg fun i => mul_nonneg (lagK_nonneg hα hs m i) (lagK_nonneg hα ht i k)
  have hlhs_le1 (k : ℕ) : lhs k ≤ 1 := by
    dsimp only [lhs]
    calc ∑' i, lagK α s m i * lagK α t i k
        ≤ ∑' i, lagK α s m i :=
          (hsumm_ck k).tsum_le_tsum (fun i => mul_le_of_le_one_right (lagK_nonneg hα hs m i)
            (hle_one t ht i k)) (lagK_hasSum_one hα hs m).summable
      _ = 1 := (lagK_hasSum_one hα hs m).tsum_eq
  have ha_summ : Summable (fun k => |lhs k| * r₀ ^ k) :=
    Summable.of_nonneg_of_le (fun k => by positivity)
      (fun k => by
        rw [abs_of_nonneg (hlhs_nn k)]
        exact mul_le_of_le_one_left (by positivity) (hlhs_le1 k))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hb_summ : Summable (fun k => |lagK α (s + t) m k| * r₀ ^ k) :=
    Summable.of_nonneg_of_le (fun k => by positivity)
      (fun k => by
        rw [abs_of_nonneg (lagK_nonneg hα (add_nonneg hs ht) m k)]
        exact mul_le_of_le_one_left (by positivity) (hle_one (s + t) (add_nonneg hs ht) m k))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine power_series_unique hr₀ ha_summ hb_summ ?_ n
  intro r hr hrr
  have hrr2 : r < 1 / 2 := hrr
  have h1t : 0 < 1 + t := by linarith
  have h1s : 0 < 1 + s := by linarith
  have h1st : 0 < 1 + (s + t) := by linarith
  have hden_t : 0 < 1 + t - t * r := by nlinarith
  let r' : ℝ := (t + (1 - t) * r) / (1 + t - t * r)
  have hr'_nn : 0 ≤ r' := div_nonneg (by nlinarith) hden_t.le
  have hr'_lt1 : r' < 1 := (div_lt_one hden_t).mpr (by linarith)
  have hpr_t : t / (1 + t) * |r| < 1 := by
    rw [abs_of_nonneg hr]
    have : t / (1 + t) < 1 := (div_lt_one h1t).mpr (by linarith)
    nlinarith
  have hpr_s : s / (1 + s) * |r'| < 1 := by
    rw [abs_of_nonneg hr'_nn]
    have : s / (1 + s) < 1 := (div_lt_one h1s).mpr (by linarith)
    nlinarith
  have hpr_st : (s + t) / (1 + (s + t)) * |r| < 1 := by
    rw [abs_of_nonneg hr]
    have : (s + t) / (1 + (s + t)) < 1 := (div_lt_one h1st).mpr (by linarith)
    nlinarith
  let f : ℕ → ℕ → ℝ := fun i k => lagK α s m i * (lagK α t i k * r ^ k)
  have hfi (i : ℕ) : HasSum (f i) (lagK α s m i * (r' ^ i * (1 / (1 + t - t * r) ^ (α + 1)))) :=
    (lagK_genfun hα ht hpr_t i).mul_left (lagK α s m i)
  have hf_prod : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (lagK_nonneg hα hs m p.1)
      (mul_nonneg (lagK_nonneg hα ht p.1 p.2) (pow_nonneg hr p.2)))).mpr
      ⟨fun i => (hfi i).summable, ?_⟩
    change Summable (fun i => ∑' k, f i k)
    simp_rw [fun i => (hfi i).tsum_eq]
    have hs_gf := (lagK_genfun hα hs hpr_s m).summable.mul_right (1 / (1 + t - t * r) ^ (α + 1))
    exact hs_gf.congr fun i => by ring
  have hlhs_eq : (∑' k, lhs k * r ^ k) = ∑' k, ∑' i, f i k := by
    apply tsum_congr; intro k
    dsimp only [lhs, f]
    rw [← tsum_mul_right]
    apply tsum_congr; intro i; ring
  rw [hlhs_eq, hf_prod.tsum_comm]
  simp_rw [fun i => (hfi i).tsum_eq]
  have houter : (∑' i, lagK α s m i * (r' ^ i * (1 / (1 + t - t * r) ^ (α + 1)))) =
      ((s + (1 - s) * r') / (1 + s - s * r')) ^ m * (1 / (1 + s - s * r') ^ (α + 1)) *
        (1 / (1 + t - t * r) ^ (α + 1)) := by
    have h1 := ((lagK_genfun hα hs hpr_s m).mul_right (1 / (1 + t - t * r) ^ (α + 1))).tsum_eq
    rw [← h1]
    apply tsum_congr; intro i; ring
  rw [houter, (lagK_genfun hα (add_nonneg hs ht) hpr_st m).tsum_eq]
  have hden_st : 0 < 1 + (s + t) - (s + t) * r := by nlinarith
  have hden_s : 0 < 1 + s - s * r' := by nlinarith
  have hmob : (s + (1 - s) * r') / (1 + s - s * r') =
      (s + t + (1 - (s + t)) * r) / (1 + (s + t) - (s + t) * r) := by
    dsimp only [r']
    field_simp [hden_t.ne', hden_s.ne', hden_st.ne']
    ring
  have hprod_den : (1 + s - s * r') * (1 + t - t * r) = 1 + (s + t) - (s + t) * r := by
    dsimp only [r']
    field_simp [hden_t.ne']
    ring
  rw [hmob, mul_assoc]
  congr 1
  rw [div_mul_div_comm, one_mul, ← Real.mul_rpow hden_s.le hden_t.le, hprod_den]

/-!  Laguerre Stieltjes-Jacobi Continued Fraction Convergence -/

lemma jfrac_pos_bound {lam mu : ℕ → ℝ} {s : ℝ}
    (hmu0 : mu 0 = 0) (hlam : ∀ n, 0 < lam n) (hmu : ∀ n, 0 < mu (n + 1)) (hs : 0 < s)
    (h i : ℕ) :
    0 ≤ jfrac lam mu s h i ∧
    0 < s + lam i + mu i - lam i * mu (i + 1) * jfrac lam mu s h (i + 1) ∧
    (1 ≤ i → mu i * jfrac lam mu s h i < 1) := by
  induction h generalizing i with
  | zero =>
    have hmu_nn : 0 ≤ mu i := by cases i with | zero => exact hmu0.ge | succ k => exact (hmu k).le
    refine ⟨le_rfl, ?_, fun _ => by simp [jfrac]⟩
    rw [jfrac, mul_zero, sub_zero]
    linarith [hlam i]
  | succ h ih =>
    have hnext := ih (i + 1)
    have hden_pos : 0 < s + lam i + mu i - lam i * mu (i + 1) * jfrac lam mu s h (i + 1) := by
      have h1 : lam i * (mu (i + 1) * jfrac lam mu s h (i + 1)) < lam i * 1 :=
        mul_lt_mul_of_pos_left (hnext.2.2 (by omega)) (hlam i)
      have hmu_nn : 0 ≤ mu i := by cases i with | zero => exact hmu0.ge | succ k => exact (hmu k).le
      linarith
    have hnext_den : 0 < s + lam (i + 1) + mu (i + 1) -
        lam (i + 1) * mu (i + 2) * jfrac lam mu s h (i + 2) := hnext.2.1
    have hval_pos : 0 < jfrac lam mu s (h + 1) i := by
      rw [jfrac]; exact div_pos one_pos hden_pos
    have hlt1 : 1 ≤ i → mu i * jfrac lam mu s (h + 1) i < 1 := by
      intro hi
      rw [jfrac, ← mul_div_assoc, mul_one, div_lt_one hden_pos]
      have h1 : lam i * (mu (i + 1) * jfrac lam mu s h (i + 1)) < lam i * 1 :=
        mul_lt_mul_of_pos_left (hnext.2.2 (by omega)) (hlam i)
      linarith
    have hnext_lt1 : mu (i + 1) * jfrac lam mu s (h + 1) (i + 1) < 1 := by
      rw [jfrac, ← mul_div_assoc, mul_one, div_lt_one hnext_den]
      have h2 := (ih (i + 2)).2.2 (by omega)
      have h1 : lam (i + 1) * (mu (i + 2) * jfrac lam mu s h (i + 2)) < lam (i + 1) * 1 :=
        mul_lt_mul_of_pos_left h2 (hlam (i + 1))
      linarith
    refine ⟨hval_pos.le, ?_, hlt1⟩
    have h1 : lam i * (mu (i + 1) * jfrac lam mu s (h + 1) (i + 1)) < lam i * 1 :=
      mul_lt_mul_of_pos_left hnext_lt1 (hlam i)
    have hmu_nn : 0 ≤ mu i := by cases i with | zero => exact hmu0.ge | succ k => exact (hmu k).le
    linarith

def cfTail (d e : ℕ → ℝ) (t : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => t
  | h + 1, i => 1 / (d i - e i * cfTail d e t h (i + 1))

lemma cfTail_succ_last (d e : ℕ → ℝ) (t : ℝ) (h i : ℕ) :
    cfTail d e t (h + 1) i = cfTail d e (1 / (d (i + h) - e (i + h) * t)) h i := by
  induction h generalizing i with
  | zero => simp [cfTail]
  | succ h ih =>
    conv_lhs => rw [cfTail]
    conv_rhs => rw [cfTail]
    rw [ih (i + 1), show i + 1 + h = i + (h + 1) by omega]

lemma jfrac_eq_cfTail (lam mu : ℕ → ℝ) (s : ℝ) (h i : ℕ) :
    jfrac lam mu s h i =
      cfTail (fun k => s + lam k + mu k) (fun k => lam k * mu (k + 1)) 0 h i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => rw [jfrac, cfTail, ih (i + 1)]

lemma jfrac_split (lam mu : ℕ → ℝ) (s : ℝ) (k m i : ℕ) :
    jfrac lam mu s (k + m) i =
      cfTail (fun j => s + lam j + mu j) (fun j => lam j * mu (j + 1))
        (jfrac lam mu s m (i + k)) k i := by
  induction k generalizing i with
  | zero => simp [cfTail]
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega, jfrac, cfTail, ih (i + 1),
      show i + 1 + k = i + (k + 1) by omega]

def cfNum (d e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => d (k + 1) * cfNum d e (k + 1) - e k * cfNum d e k

def cfDen (d e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => d 0
  | k + 2 => d (k + 1) * cfDen d e (k + 1) - e k * cfDen d e k

lemma km_positive {Q : ℕ → ℝ → ℝ} {lam mu : ℕ → ℝ} (hKM : KM Q lam mu)
    (i : ℕ) (x : ℝ) (hx : x ≤ 0) : 0 < Q i x ∧ Q (i - 1) x ≤ Q i x := by
  obtain ⟨h0, hmu0, hlam, hmu, hrec⟩ := hKM
  induction i with
  | zero => simp [h0]
  | succ i ih =>
    have hi : 0 ≤ mu i := by cases i with | zero => exact hmu0.ge | succ j => exact (hmu j).le
    have e : Q i x ≤ Q (i + 1) x := by
      apply le_of_mul_le_mul_left _ (hlam i)
      linarith [hrec i x, mul_le_mul_of_nonneg_left ih.2 hi,
        mul_nonpos_of_nonpos_of_nonneg hx ih.1.le]
    exact ⟨ih.1.trans_le e, by simpa using e⟩

def qStar (lam mu : ℕ → ℝ) (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / lam 0
  | k + 2 =>
    ((s + lam (k + 1) + mu (k + 1)) * qStar lam mu s (k + 1) -
      mu (k + 1) * qStar lam mu s k) / lam (k + 1)

lemma jfrac_eq_qStar_div {Q : ℕ → ℝ → ℝ} {lam mu : ℕ → ℝ} {s : ℝ}
    (hKM : KM Q lam mu) (hs : 0 < s) (h : ℕ) :
    jfrac lam mu s h 0 = qStar lam mu s h / Q h (-s) := by
  obtain ⟨hQ0, hmu0, hlam, hmu, hrec⟩ := hKM
  let d : ℕ → ℝ := fun k => s + lam k + mu k
  let e : ℕ → ℝ := fun k => lam k * mu (k + 1)
  have hAB : ∀ k m : ℕ,
      cfTail d e (jfrac lam mu s m (k + 1)) (k + 1) 0 =
        (cfNum d e (k + 1) - e k * cfNum d e k * jfrac lam mu s m (k + 1)) /
        (cfDen d e (k + 1) - e k * cfDen d e k * jfrac lam mu s m (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro m
      simp [cfTail, cfNum, cfDen]
    | succ k ih =>
      intro m
      have hden_pos : 0 < d (k + 1) - e (k + 1) * jfrac lam mu s m (k + 2) :=
        (jfrac_pos_bound hmu0 hlam hmu hs m (k + 1)).2.1
      have hstep : jfrac lam mu s (m + 1) (k + 1) =
          1 / (d (k + 1) - e (k + 1) * jfrac lam mu s m (k + 2)) := rfl
      have hcf := cfTail_succ_last d e (jfrac lam mu s m (k + 2)) (k + 1) 0
      rw [zero_add, ← hstep] at hcf
      rw [hcf, ih (m + 1), hstep]
      have hrecN : cfNum d e (k + 2) = d (k + 1) * cfNum d e (k + 1) - e k * cfNum d e k := rfl
      have hrecD : cfDen d e (k + 2) = d (k + 1) * cfDen d e (k + 1) - e k * cfDen d e k := rfl
      rw [hrecN, hrecD]
      have hd_ne : d (k + 1) - e (k + 1) * jfrac lam mu s m (k + 2) ≠ 0 := hden_pos.ne'
      have hnum : (cfNum d e (k + 1) - e k * cfNum d e k *
            (1 / (d (k + 1) - e (k + 1) * jfrac lam mu s m (k + 2)))) *
            (d (k + 1) - e (k + 1) * jfrac lam mu s m (k + 2)) =
          (d (k + 1) * cfNum d e (k + 1) - e k * cfNum d e k) -
            e (k + 1) * cfNum d e (k + 1) * jfrac lam mu s m (k + 2) := by
        field_simp [hd_ne]; ring
      have hden : (cfDen d e (k + 1) - e k * cfDen d e k *
            (1 / (d (k + 1) - e (k + 1) * jfrac lam mu s m (k + 2)))) *
            (d (k + 1) - e (k + 1) * jfrac lam mu s m (k + 2)) =
          (d (k + 1) * cfDen d e (k + 1) - e k * cfDen d e k) -
            e (k + 1) * cfDen d e (k + 1) * jfrac lam mu s m (k + 2) := by
        field_simp [hd_ne]; ring
      rw [← hnum, ← hden, mul_div_mul_right _ _ hd_ne]
  have hprod_ne : ∀ k, (∏ j ∈ Finset.range k, lam j) ≠ 0 := fun k =>
    (Finset.prod_pos fun j _ => hlam j).ne'
  have hnum_eq : ∀ k, cfNum d e k = (∏ j ∈ Finset.range k, lam j) * qStar lam mu s k := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp [cfNum, qStar]
    | one =>
      simp only [cfNum, qStar, Finset.prod_range_one]
      rw [mul_one_div_cancel (hlam 0).ne']
    | more k ih0 ih1 =>
      rw [cfNum, ih0, ih1, qStar, Finset.prod_range_succ _ (k + 1), Finset.prod_range_succ _ k]
      have hl1 := (hlam (k + 1)).ne'
      dsimp only [d, e]
      field_simp [hl1]
  have hden_eq : ∀ k, cfDen d e k = (∏ j ∈ Finset.range k, lam j) * Q k (-s) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp [cfDen, hQ0]
    | one =>
      simp only [cfDen, Finset.prod_range_one, d]
      have r := hrec 0 (-s)
      rw [hQ0, hmu0] at r
      simp only [zero_mul, add_zero] at r
      linarith
    | more k ih0 ih1 =>
      rw [cfDen, ih0, ih1, Finset.prod_range_succ _ (k + 1), Finset.prod_range_succ _ k]
      have r := hrec (k + 1) (-s)
      simp only [Nat.add_sub_cancel] at r
      dsimp only [d, e]
      linear_combination -((∏ j ∈ Finset.range k, lam j) * lam k) * r
  cases h with
  | zero => simp [jfrac, qStar]
  | succ h =>
    have h0 := hAB h 0
    simp only [jfrac, mul_zero, sub_zero] at h0
    rw [jfrac_eq_cfTail]
    change cfTail d e 0 (h + 1) 0 = _
    rw [h0, hnum_eq (h + 1), hden_eq (h + 1), mul_div_mul_left _ _ (hprod_ne (h + 1))]

lemma km_growth {Q : ℕ → ℝ → ℝ} {lam mu : ℕ → ℝ} {s : ℝ}
    (hKM : KM Q lam mu) (hs : 0 < s) (k : ℕ) :
    s ≤ piCoeff lam mu (k + 1) * mu (k + 1) * (Q (k + 1) (-s) - Q k (-s)) := by
  have hstep : ∀ j,
      piCoeff lam mu (j + 1) * mu (j + 1) * (Q (j + 1) (-s) - Q j (-s)) =
        s * ∑ i ∈ Finset.range (j + 1), piCoeff lam mu i * Q i (-s) := by
    intro j
    induction j with
    | zero =>
      rw [Finset.sum_range_one, ← piCoeff_balance hKM.2.2.2.1 0]
      have r := hKM.2.2.2.2 0 (-s)
      rw [hKM.1, hKM.2.1] at r
      simp only [zero_mul, add_zero, piCoeff, one_mul, hKM.1] at r ⊢
      linarith
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih, ← piCoeff_balance (lam := lam) hKM.2.2.2.1 (j + 1)]
      have r := hKM.2.2.2.2 (j + 1) (-s)
      simp only [Nat.add_sub_cancel] at r
      linear_combination piCoeff lam mu (j + 1) * r
  rw [hstep k]
  have hle : piCoeff lam mu 0 * Q 0 (-s) ≤ ∑ i ∈ Finset.range (k + 1), piCoeff lam mu i * Q i (-s) :=
    Finset.single_le_sum
      (fun i _ => mul_nonneg (piCoeff_pos hKM.2.2.1 hKM.2.2.2.1 i).le
        (km_positive hKM i (-s) (by linarith)).1.le)
      (Finset.mem_range.mpr (Nat.zero_lt_succ k))
  simp only [piCoeff, hKM.1, one_mul] at hle
  nlinarith

lemma laguerre_jfrac_tendsto {α s : ℝ} (hα : -1 < α) (hs : 0 < s) :
    Tendsto (fun h => jfrac (laguerreLam α) laguerreMu s h 0) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * laguerreTransition α t 0 0)) := by
  have hKM := laguerre_KM hα
  let w : ℝ → ℝ := fun x => Real.exp (-x) * x ^ α / Real.Gamma (α + 1)
  have hga_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hw_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ w x := fun x hx =>
    div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)) hga_pos.le
  have hw_int : IntegrableOn w (Set.Ioi 0) := by
    have h := (gamma_integral_scaled zero_lt_one (s := α + 1) (by linarith)).1.div_const
      (Real.Gamma (α + 1))
    refine IntegrableOn.congr_fun h (fun x _ => ?_) measurableSet_Ioi
    dsimp only [w]; simp
  have hw_mass : (∫ x in Set.Ioi (0 : ℝ), w x) = 1 := by
    have h := (gamma_integral_scaled zero_lt_one (s := α + 1) (by linarith)).2
    simp only [neg_one_mul, add_sub_cancel_right, Real.one_rpow, div_one] at h
    unfold w
    rw [MeasureTheory.integral_div, h, div_self hga_pos.ne']
  -- Step 1: Laplace transform of `laguerreTransition α t 0 0` equals Stieltjes transform `∫ (1/(s+x)) w x`.
  have hlap : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * laguerreTransition α t 0 0) =
      ∫ x in Set.Ioi (0 : ℝ), (1 / (s + x)) * w x := by
    let f : ℝ → ℝ → ℝ := fun t x => Real.exp (-(s + x) * t) * w x
    have hf_meas : AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hcont : ContinuousOn (Function.uncurry f) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
        dsimp only [Function.uncurry, f, w]
        refine ContinuousOn.mul ?_ ?_
        · exact (Real.continuous_exp.comp ((continuous_const.add continuous_snd).neg.mul continuous_fst)).continuousOn
        · refine (ContinuousOn.mul (Real.continuous_exp.comp continuous_snd.neg).continuousOn ?_).div_const _
          exact continuousOn_snd.rpow_const fun p hp => Or.inl hp.2.ne'
      rw [MeasureTheory.Measure.prod_restrict]
      exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
    have hf_int_t : ∀ x ∈ Set.Ioi (0 : ℝ),
        IntegrableOn (fun t => f t x) (Set.Ioi 0) ∧
        (∫ t in Set.Ioi (0 : ℝ), ‖f t x‖) = (1 / (s + x)) * w x := by
      intro x hx
      have hsx : 0 < s + x := by linarith [hx.out]
      have hi := (integrableOn_exp_neg_mul_pow (s + x) hsx 0).mul_const (w x)
      refine ⟨IntegrableOn.congr_fun hi (fun t _ => by dsimp only [f]; simp) measurableSet_Ioi, ?_⟩
      have hval := integral_exp_neg_mul_pow (s + x) hsx 0
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, zero_add, pow_one] at hval
      have hcongr : (∫ t in Set.Ioi (0 : ℝ), ‖f t x‖) =
          (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s + x) * t)) * w x := by
        rw [← MeasureTheory.integral_mul_const]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        dsimp only [f]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hw_nn x hx))]
      rw [hcongr, hval]
    have hf_prod : Integrable (Function.uncurry f)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      rw [MeasureTheory.integrable_prod_iff' hf_meas]
      refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => (hf_int_t x hx).1, ?_⟩
      have hbound : IntegrableOn (fun x => (1 / s) * w x) (Set.Ioi 0) := hw_int.const_mul (1 / s)
      refine hbound.mono' ?_ ?_
      · have hcont : ContinuousOn (fun x => (1 / (s + x)) * w x) (Set.Ioi 0) := by
          dsimp only [w]
          refine (continuousOn_const.div (continuousOn_const.add continuousOn_id)
            fun x hx => (by linarith [hx.out] : s + x ≠ 0)).mul ?_
          exact ((Real.continuous_exp.comp continuous_id.neg).continuousOn.mul
            (continuousOn_id.rpow_const fun x hx => Or.inl hx.ne')).div_const _
        exact (hcont.aestronglyMeasurable measurableSet_Ioi).congr
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => (hf_int_t x hx).2.symm)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        dsimp only [Function.uncurry]
        rw [(hf_int_t x hx).2, Real.norm_of_nonneg (mul_nonneg (div_nonneg zero_le_one
          (by linarith [hx.out])) (hw_nn x hx))]
        apply mul_le_mul_of_nonneg_right _ (hw_nn x hx)
        exact one_div_le_one_div_of_le hs (by linarith [hx.out])
    have hswap := MeasureTheory.integral_integral_swap hf_prod
    have hL : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * laguerreTransition α t 0 0) =
        ∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (0 : ℝ), f t x := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      unfold laguerreTransition
      have hpi0 : piCoeff (laguerreLam α) laguerreMu 0 = 1 := rfl
      have hQ0 : ∀ x, laguerreQ α 0 x = 1 := fun x => congrFun hKM.1 x
      simp_rw [hpi0, hQ0, one_mul]
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      dsimp only [f, w]
      rw [show -(s + x) * t = -s * t + -t * x by ring, Real.exp_add]
      ring
    have hR : (∫ x in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), f t x) =
        ∫ x in Set.Ioi (0 : ℝ), (1 / (s + x)) * w x := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have h1 := (hf_int_t x hx).2
      rw [← h1]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hw_nn x hx))]
    rw [hL, hswap, hR]
  rw [hlap]
  -- Step 2: `qStar h = ∫ ((Q h (-s) - Q h x) / (x + s)) * w x` and remainder formula.
  have hQ_int : ∀ h, IntegrableOn (fun x => laguerreQ α h x * w x) (Set.Ioi 0) ∧
      IntegrableOn (fun x => (laguerreQ α h x / (x + s)) * w x) (Set.Ioi 0) := by
    intro h
    obtain ⟨Ph, hPh⟩ := laguerre_is_poly α h
    let Qh : Polynomial ℝ := Polynomial.C (gBinom ((h : ℝ) + α) h)⁻¹ * Ph
    have h1 := (integrableOn_exp_rpow_poly (c := 1) zero_lt_one hα Qh).div_const (Real.Gamma (α + 1))
    have hi1 : IntegrableOn (fun x => laguerreQ α h x * w x) (Set.Ioi 0) := by
      refine IntegrableOn.congr_fun h1 (fun x _ => ?_) measurableSet_Ioi
      dsimp only [w, Qh, laguerreQ]
      rw [Polynomial.eval_mul, Polynomial.eval_C, hPh]; ring
    refine ⟨hi1, ?_⟩
    have hdom := hi1.norm.const_mul (1 / s)
    refine hdom.mono' ?_ ?_
    · have hc := km_continuous hKM h
      exact (show ContinuousOn (fun x => (laguerreQ α h x / (x + s)) * w x) (Set.Ioi 0) by
        dsimp only [w]
        exact (hc.continuousOn.div (continuousOn_id.add continuousOn_const)
          fun x hx => (by linarith [hx.out] : x + s ≠ 0)).mul
          (((Real.continuous_exp.comp continuous_id.neg).continuousOn.mul
            (continuousOn_id.rpow_const fun x hx => Or.inl hx.ne')).div_const _)).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_mul, norm_div, Real.norm_of_nonneg (by linarith [hx.out] : 0 ≤ x + s),
        norm_mul]
      have hdiv : ‖laguerreQ α h x‖ / (x + s) * ‖w x‖ =
          (1 / (x + s)) * (‖laguerreQ α h x‖ * ‖w x‖) := by ring
      rw [hdiv]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      exact one_div_le_one_div_of_le hs (by linarith [hx.out])
  have h1s_int : IntegrableOn (fun x => (1 / (s + x)) * w x) (Set.Ioi 0) := by
    have h := (hQ_int 0).2
    refine IntegrableOn.congr_fun h (fun x _ => ?_) measurableSet_Ioi
    simp only [hKM.1, add_comm s x]
  have hqStar_int : ∀ h,
      qStar (laguerreLam α) laguerreMu s h =
        ∫ x in Set.Ioi (0 : ℝ), ((laguerreQ α h (-s) - laguerreQ α h x) / (x + s)) * w x := by
    intro h
    induction h using Nat.twoStepInduction with
    | zero => simp [qStar, hKM.1]
    | one =>
      rw [qStar]
      have hQ1 : ∀ x, laguerreQ α 1 x = 1 - x / laguerreLam α 0 := by
        intro x
        have r := hKM.2.2.2.2 0 x
        rw [hKM.1, hKM.2.1] at r
        simp only [zero_mul, add_zero] at r
        have hl0 : laguerreLam α 0 ≠ 0 := (hKM.2.2.1 0).ne'
        field_simp [hl0]; linarith
      have hcongr : (∫ x in Set.Ioi (0 : ℝ),
          ((laguerreQ α 1 (-s) - laguerreQ α 1 x) / (x + s)) * w x) =
          (1 / laguerreLam α 0) * ∫ x in Set.Ioi (0 : ℝ), w x := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        rw [hQ1 (-s), hQ1 x]
        have hxs : x + s ≠ 0 := by linarith [hx.out]
        have hl0 : laguerreLam α 0 ≠ 0 := (hKM.2.2.1 0).ne'
        field_simp [hxs, hl0]; ring
      rw [hcongr, hw_mass, mul_one]
    | more h ih0 ih1 =>
      rw [qStar, ih0, ih1]
      have hhint (k : ℕ) : IntegrableOn
          (fun x => ((laguerreQ α k (-s) - laguerreQ α k x) / (x + s)) * w x) (Set.Ioi 0) := by
        have hA := (h1s_int.const_mul (laguerreQ α k (-s))).sub (hQ_int k).2
        refine IntegrableOn.congr_fun hA (fun x _ => ?_) measurableSet_Ioi
        dsimp only [Pi.sub_apply]; rw [add_comm s x]; ring
      have hcomb : ((s + laguerreLam α (h + 1) + laguerreMu (h + 1)) *
            (∫ x in Set.Ioi (0 : ℝ), ((laguerreQ α (h + 1) (-s) - laguerreQ α (h + 1) x) / (x + s)) * w x) -
            laguerreMu (h + 1) *
            (∫ x in Set.Ioi (0 : ℝ), ((laguerreQ α h (-s) - laguerreQ α h x) / (x + s)) * w x)) /
            laguerreLam α (h + 1) =
          ∫ x in Set.Ioi (0 : ℝ),
            ((laguerreQ α (h + 2) (-s) - laguerreQ α (h + 2) x) / (x + s) -
              (1 / laguerreLam α (h + 1)) * laguerreQ α (h + 1) x) * w x := by
        have hsub := MeasureTheory.integral_sub
          ((hhint (h + 1)).const_mul (s + laguerreLam α (h + 1) + laguerreMu (h + 1)))
          ((hhint h).const_mul (laguerreMu (h + 1)))
        rw [← integral_const_mul, ← integral_const_mul, ← hsub, ← integral_div]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have r1 := hKM.2.2.2.2 (h + 1) (-s)
        have r2 := hKM.2.2.2.2 (h + 1) x
        simp only [Nat.add_sub_cancel] at r1 r2
        have hxs : x + s ≠ 0 := by linarith [hx.out]
        have hl : laguerreLam α (h + 1) ≠ 0 := (hKM.2.2.1 (h + 1)).ne'
        field_simp [hxs, hl]
        linear_combination -w x * (r1 - r2)
      rw [hcomb]
      have hzero : (∫ x in Set.Ioi (0 : ℝ), (1 / laguerreLam α (h + 1)) * (laguerreQ α (h + 1) x * w x)) = 0 := by
        rw [MeasureTheory.integral_const_mul]
        have ho := laguerre_ortho hα 0 (h + 1)
        simp only [hKM.1, one_mul, Nat.zero_ne_add_one, ↓reduceIte] at ho
        rw [ho, mul_zero]
      have hsplit : (∫ x in Set.Ioi (0 : ℝ),
          ((laguerreQ α (h + 2) (-s) - laguerreQ α (h + 2) x) / (x + s) -
            (1 / laguerreLam α (h + 1)) * laguerreQ α (h + 1) x) * w x) =
          (∫ x in Set.Ioi (0 : ℝ),
            ((laguerreQ α (h + 2) (-s) - laguerreQ α (h + 2) x) / (x + s)) * w x) -
          (∫ x in Set.Ioi (0 : ℝ), (1 / laguerreLam α (h + 1)) * (laguerreQ α (h + 1) x * w x)) := by
        have hs' := MeasureTheory.integral_sub (hhint (h + 2))
          ((hQ_int (h + 1)).1.const_mul (1 / laguerreLam α (h + 1)))
        rw [← hs']
        congr 1; funext x; ring
      rw [hsplit, hzero, sub_zero]
  -- Step 3: Error bound via elementary quadratic Cauchy-Schwarz + lower bound on `piCoeff h * (Q h (-s))^2`.
  have herr : ∀ h : ℕ, 2 ≤ h →
      |(∫ x in Set.Ioi (0 : ℝ), (1 / (s + x)) * w x) - jfrac (laguerreLam α) laguerreMu s h 0| ^ 2 ≤
        2 * (α + 1) * (α + 2) / (s ^ 5 * ((h : ℝ) - 1)) := by
    intro h hh
    have hQh_pos : 0 < laguerreQ α h (-s) := (km_positive hKM h (-s) (by linarith)).1
    have hrem : (∫ x in Set.Ioi (0 : ℝ), (1 / (s + x)) * w x) -
        jfrac (laguerreLam α) laguerreMu s h 0 =
        (∫ x in Set.Ioi (0 : ℝ), (laguerreQ α h x / (x + s)) * w x) / laguerreQ α h (-s) := by
      rw [jfrac_eq_qStar_div hKM hs h, hqStar_int h]
      have hsub : (∫ x in Set.Ioi (0 : ℝ), ((laguerreQ α h (-s) - laguerreQ α h x) / (x + s)) * w x) =
          laguerreQ α h (-s) * (∫ x in Set.Ioi (0 : ℝ), (1 / (s + x)) * w x) -
            ∫ x in Set.Ioi (0 : ℝ), (laguerreQ α h x / (x + s)) * w x := by
        have hs' := MeasureTheory.integral_sub (h1s_int.const_mul (laguerreQ α h (-s))) (hQ_int h).2
        rw [← integral_const_mul, ← hs']
        congr 1; funext x; rw [add_comm s x]; ring
      rw [hsub]
      field_simp [hQh_pos.ne']
      ring
    -- Quadratic Cauchy-Schwarz: `(∫ (Q_h / (x + s)) * w)^2 ≤ (1 / pi_h) * (1 / s^2)`
    have hcs : (∫ x in Set.Ioi (0 : ℝ), (laguerreQ α h x / (x + s)) * w x) ^ 2 ≤
        (1 / piCoeff (laguerreLam α) laguerreMu h) * (1 / s ^ 2) := by
      let A : ℝ := ∫ x in Set.Ioi (0 : ℝ), (laguerreQ α h x * laguerreQ α h x) * w x
      let B : ℝ := ∫ x in Set.Ioi (0 : ℝ), (laguerreQ α h x / (x + s)) * w x
      let C : ℝ := ∫ x in Set.Ioi (0 : ℝ), (1 / (x + s) ^ 2) * w x
      have hA : A = 1 / piCoeff (laguerreLam α) laguerreMu h := by
        simpa [A, w] using laguerre_ortho hα h h
      have hA_pos : 0 < A := by
        rw [hA]; exact div_pos one_pos (piCoeff_pos hKM.2.2.1 hKM.2.2.2.1 h)
      have hC_int : IntegrableOn (fun x => (1 / (x + s) ^ 2) * w x) (Set.Ioi 0) := by
        refine (hw_int.const_mul (1 / s ^ 2)).mono' ?_ ?_
        · exact (show ContinuousOn (fun x => (1 / (x + s) ^ 2) * w x) (Set.Ioi 0) by
            dsimp only [w]
            exact (continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
              fun x hx => (sq_pos_of_pos (by dsimp; linarith [Set.mem_Ioi.mp hx])).ne').mul
              (((Real.continuous_exp.comp continuous_id.neg).continuousOn.mul
                (continuousOn_id.rpow_const fun x hx => Or.inl (Set.mem_Ioi.mp hx).ne')).div_const _)).aestronglyMeasurable
            measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hw_nn x hx))]
          apply mul_le_mul_of_nonneg_right _ (hw_nn x hx)
          exact one_div_le_one_div_of_le (sq_pos_of_pos hs)
            (pow_le_pow_left₀ hs.le (by linarith [hx.out]) 2)
      have hC_le : C ≤ 1 / s ^ 2 := by
        have h1 : C ≤ ∫ x in Set.Ioi (0 : ℝ), (1 / s ^ 2) * w x := by
          refine MeasureTheory.setIntegral_mono_on hC_int (hw_int.const_mul (1 / s ^ 2))
            measurableSet_Ioi fun x hx => ?_
          apply mul_le_mul_of_nonneg_right _ (hw_nn x hx)
          exact one_div_le_one_div_of_le (sq_pos_of_pos hs)
            (pow_le_pow_left₀ hs.le (by linarith [hx.out]) 2)
        rw [MeasureTheory.integral_const_mul, hw_mass, mul_one] at h1
        exact h1
      have hA_int : IntegrableOn (fun x => (laguerreQ α h x * laguerreQ α h x) * w x) (Set.Ioi 0) := by
        obtain ⟨Ph, hPh⟩ := laguerre_is_poly α h
        let Qh : Polynomial ℝ := Polynomial.C (gBinom ((h : ℝ) + α) h)⁻¹ * Ph
        have h1 := (integrableOn_exp_rpow_poly (c := 1) zero_lt_one hα (Qh * Qh)).div_const
          (Real.Gamma (α + 1))
        refine IntegrableOn.congr_fun h1 (fun x _ => ?_) measurableSet_Ioi
        dsimp only [w, Qh, laguerreQ]
        rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, hPh]; ring
      have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * A - 2 * c * B + C := by
        intro c
        have hnn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), (c * laguerreQ α h x - 1 / (x + s)) ^ 2 * w x :=
          MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun x hx =>
            mul_nonneg (sq_nonneg _) (hw_nn x hx)
        have hexp : (∫ x in Set.Ioi (0 : ℝ), (c * laguerreQ α h x - 1 / (x + s)) ^ 2 * w x) =
            c ^ 2 * A - 2 * c * B + C := by
          dsimp only [A, B, C]
          have hsub := MeasureTheory.integral_sub (hA_int.const_mul (c ^ 2))
            ((hQ_int h).2.const_mul (2 * c))
          have h12_int : IntegrableOn (fun x => c ^ 2 * (laguerreQ α h x * laguerreQ α h x * w x) -
              2 * c * (laguerreQ α h x / (x + s) * w x)) (Set.Ioi 0) :=
            (hA_int.const_mul (c ^ 2)).sub ((hQ_int h).2.const_mul (2 * c))
          have hadd := MeasureTheory.integral_add h12_int hC_int
          rw [← integral_const_mul, ← integral_const_mul, ← hsub, ← hadd]
          congr 1; funext x; rw [← one_div_pow]; ring
        linarith
      have hq := hquad (B / A)
      have hdisc : B ^ 2 ≤ A * C := by
        have h1 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
          field_simp [hA_pos.ne']; ring
        rw [h1] at hq
        have h2 : B ^ 2 / A ≤ C := by linarith
        rwa [div_le_iff₀ hA_pos, mul_comm] at h2
      rw [← hA]
      exact hdisc.trans (mul_le_mul_of_nonneg_left hC_le hA_pos.le)
    -- Lower bound on `pi_h * Q_h(-s)^2`
    have hgr := km_growth hKM hs (h - 1)
    rw [show h - 1 + 1 = h by omega] at hgr
    have hdiff_le : laguerreQ α h (-s) - laguerreQ α (h - 1) (-s) ≤ laguerreQ α h (-s) := by
      linarith [(km_positive hKM (h - 1) (-s) (by linarith)).1]
    have hpi_q : s ≤ piCoeff (laguerreLam α) laguerreMu h * (h : ℝ) * laguerreQ α h (-s) := by
      have h1 : piCoeff (laguerreLam α) laguerreMu h * laguerreMu h *
          (laguerreQ α h (-s) - laguerreQ α (h - 1) (-s)) ≤
          piCoeff (laguerreLam α) laguerreMu h * (h : ℝ) * laguerreQ α h (-s) := by
        unfold laguerreMu
        exact mul_le_mul_of_nonneg_left hdiff_le
          (mul_nonneg (piCoeff_pos hKM.2.2.1 hKM.2.2.2.1 h).le (Nat.cast_nonneg _))
      exact hgr.trans h1
    -- Lower bound on `Q_h(-s)` from the `k = 2` term of `laguerre α h (-s)`
    have hQ_lower : ((h : ℝ) * ((h : ℝ) - 1) / (2 * (α + 1) * (α + 2))) * s ^ 2 ≤
        laguerreQ α h (-s) := by
      unfold laguerreQ laguerre
      have hterm2 : gBinom ((h : ℝ) + α) (h - 2) * (s ^ 2 / 2) ≤
          ∑ k ∈ Finset.range (h + 1),
            (-1 : ℝ) ^ k * gBinom ((h : ℝ) + α) (h - k) * ((-s) ^ k / (k.factorial : ℝ)) := by
        have hmem : 2 ∈ Finset.range (h + 1) := Finset.mem_range.mpr (by omega)
        have hge := Finset.single_le_sum (f := fun k =>
            (-1 : ℝ) ^ k * gBinom ((h : ℝ) + α) (h - k) * ((-s) ^ k / (k.factorial : ℝ)))
          (fun k hk => by
            rw [Finset.mem_range, Nat.lt_succ_iff] at hk
            have hgb := (gBinom_pos hα h (h - k) (Nat.sub_le h k)).le
            have hneg : (-1 : ℝ) ^ k * (-s) ^ k = s ^ k := by rw [← mul_pow]; simp
            have hrew : (-1 : ℝ) ^ k * gBinom ((h : ℝ) + α) (h - k) * ((-s) ^ k / (k.factorial : ℝ)) =
                gBinom ((h : ℝ) + α) (h - k) * (((-1 : ℝ) ^ k * (-s) ^ k) / (k.factorial : ℝ)) := by ring
            rw [hrew, hneg]; positivity) hmem
        simpa [Nat.factorial] using hge
      have hgb_pos : 0 < gBinom ((h : ℝ) + α) h := gBinom_pos hα h h le_rfl
      have hratio : gBinom ((h : ℝ) + α) (h - 2) / gBinom ((h : ℝ) + α) h =
          (h : ℝ) * ((h : ℝ) - 1) / ((α + 1) * (α + 2)) := by
        have h1 := gBinom_eq_Gamma_div hα h 2 hh
        have h0 := gBinom_eq_Gamma_div hα h 0 (Nat.zero_le h)
        simp only [Nat.sub_zero, Nat.cast_zero, zero_add] at h0
        rw [h1, h0]
        have hfac : (h.factorial : ℝ) = (h : ℝ) * (((h : ℝ) - 1) * ((h - 2).factorial : ℝ)) := by
          have e1 : h = (h - 1) + 1 := by omega
          have e2 : h - 1 = (h - 2) + 1 := by omega
          conv_lhs => rw [e1, Nat.factorial_succ, e2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
          rw [← e2, ← e1, Nat.cast_sub (by omega), Nat.cast_one]
        have hga : Real.Gamma ((2 : ℕ) + α + 1) = (α + 2) * ((α + 1) * Real.Gamma (α + 1)) := by
          push_cast
          have g1 := Real.Gamma_add_one (show α + 2 ≠ 0 by linarith)
          have g2 := Real.Gamma_add_one (show α + 1 ≠ 0 by linarith)
          rw [show (2 : ℝ) + α + 1 = (α + 2) + 1 by ring, g1,
            show α + 2 = (α + 1) + 1 by ring, g2]
        have hg1 : Real.Gamma ((h : ℝ) + α + 1) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) h])).ne'
        have hf0 : ((h - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfac, hga]
        field_simp [hg1, hga_pos.ne', hf0, (show α + 1 ≠ 0 by linarith), (show α + 2 ≠ 0 by linarith)]
      have hdiv := div_le_div_of_nonneg_right hterm2 hgb_pos.le
      calc ((h : ℝ) * ((h : ℝ) - 1) / (2 * (α + 1) * (α + 2))) * s ^ 2
          = (gBinom ((h : ℝ) + α) (h - 2) / gBinom ((h : ℝ) + α) h) * (s ^ 2 / 2) := by
            rw [hratio]
            have h1 : 2 * (α + 1) * (α + 2) = (α + 1) * (α + 2) * 2 := by ring
            rw [h1, ← div_div]
            ring
        _ = gBinom ((h : ℝ) + α) (h - 2) * (s ^ 2 / 2) / gBinom ((h : ℝ) + α) h := by ring
        _ ≤ _ := hdiv
    have hprod_lb : s ^ 3 * ((h : ℝ) - 1) / (2 * (α + 1) * (α + 2)) ≤
        piCoeff (laguerreLam α) laguerreMu h * (laguerreQ α h (-s)) ^ 2 := by
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
      have h1 : s / (h : ℝ) * laguerreQ α h (-s) ≤
          piCoeff (laguerreLam α) laguerreMu h * (laguerreQ α h (-s)) ^ 2 := by
        have hstep1 : s / (h : ℝ) ≤ piCoeff (laguerreLam α) laguerreMu h * laguerreQ α h (-s) := by
          rw [div_le_iff₀ hh_pos]; linarith
        have hstep2 := mul_le_mul_of_nonneg_right hstep1 hQh_pos.le
        simpa [sq, mul_assoc] using hstep2
      have h2 : s ^ 3 * ((h : ℝ) - 1) / (2 * (α + 1) * (α + 2)) ≤
          s / (h : ℝ) * laguerreQ α h (-s) := by
        have hmul := mul_le_mul_of_nonneg_left hQ_lower (div_nonneg hs.le hh_pos.le)
        refine (le_of_eq ?_).trans hmul
        field_simp [hh_pos.ne', (show α + 1 ≠ 0 by linarith), (show α + 2 ≠ 0 by linarith)]
      exact h2.trans h1
    rw [hrem, sq_abs, div_pow]
    have hpi_pos : 0 < piCoeff (laguerreLam α) laguerreMu h := piCoeff_pos hKM.2.2.1 hKM.2.2.2.1 h
    have hlb_pos : 0 < s ^ 3 * ((h : ℝ) - 1) / (2 * (α + 1) * (α + 2)) := by
      have : (1 : ℝ) < (h : ℝ) := by exact_mod_cast (show 1 < h by omega)
      have h1 : 0 < α + 1 := by linarith
      have h2 : 0 < α + 2 := by linarith
      positivity
    calc (∫ x in Set.Ioi (0 : ℝ), (laguerreQ α h x / (x + s)) * w x) ^ 2 / (laguerreQ α h (-s)) ^ 2
        ≤ ((1 / piCoeff (laguerreLam α) laguerreMu h) * (1 / s ^ 2)) / (laguerreQ α h (-s)) ^ 2 :=
          div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = 1 / (s ^ 2 * (piCoeff (laguerreLam α) laguerreMu h * (laguerreQ α h (-s)) ^ 2)) := by
          field_simp [hpi_pos.ne', hs.ne', hQh_pos.ne']
      _ ≤ 1 / (s ^ 2 * (s ^ 3 * ((h : ℝ) - 1) / (2 * (α + 1) * (α + 2)))) :=
          one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hs) hlb_pos)
            (mul_le_mul_of_nonneg_left hprod_lb (sq_nonneg s))
      _ = 2 * (α + 1) * (α + 2) / (s ^ 5 * ((h : ℝ) - 1)) := by
          have : (1 : ℝ) < (h : ℝ) := by exact_mod_cast (show 1 < h by omega)
          field_simp [hs.ne', (show (h : ℝ) - 1 ≠ 0 by linarith),
            (show α + 1 ≠ 0 by linarith), (show α + 2 ≠ 0 by linarith)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (α + 1) * (α + 2) / (s ^ 5 * ε ^ 2) + 2)
  refine ⟨max N 2, fun h hh => ?_⟩
  have hh2 : 2 ≤ h := le_trans (le_max_right N 2) hh
  have hhN : N ≤ h := le_trans (le_max_left N 2) hh
  rw [Real.dist_eq, abs_sub_comm]
  have h1 := herr h hh2
  have hlt : 2 * (α + 1) * (α + 2) / (s ^ 5 * ((h : ℝ) - 1)) < ε ^ 2 := by
    have hhm1 : 0 < (h : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
      linarith
    have hNle : (N : ℝ) ≤ (h : ℝ) := by exact_mod_cast hhN
    have hbig : 2 * (α + 1) * (α + 2) / (s ^ 5 * ε ^ 2) < (h : ℝ) - 1 := by linarith
    rw [div_lt_iff₀ (by positivity)] at hbig ⊢
    nlinarith
  have hsq : |((∫ x in Set.Ioi (0 : ℝ), (1 / (s + x)) * w x) -
      jfrac (laguerreLam α) laguerreMu s h 0)| ^ 2 < ε ^ 2 := h1.trans_lt hlt
  nlinarith [abs_nonneg ((∫ x in Set.Ioi (0 : ℝ), (1 / (s + x)) * w x) -
    jfrac (laguerreLam α) laguerreMu s h 0)]

lemma part4 {α : ℝ} (hα : -1 < α) :
    ThreeTermRec (laguerre α)
      (fun n => -((n : ℝ) + 1))
      (fun n => 2 * (n : ℝ) + α + 1)
      (fun n => if n = 0 then 0 else -((n : ℝ) + α)) ∧
    KM (laguerreQ α) (laguerreLam α) laguerreMu ∧
    (∀ t : ℝ, 0 ≤ t → ∀ m n,
      laguerreTransition α t m n =
        ∑ j ∈ Finset.range (min m n + 1),
          (m.choose j : ℝ) * gBinom ((n : ℝ) + α) (n - j) *
            (t ^ (m + n - 2 * j) / (1 + t) ^ ((m + n : ℝ) + α + 1))) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ m, HasSum (laguerreTransition α t m) 1 ∧
      ∀ n, 0 ≤ laguerreTransition α t m n) ∧
    (∀ m n, laguerreTransition α 0 m n = if m = n then 1 else 0) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ m n,
      piCoeff (laguerreLam α) laguerreMu m * laguerreTransition α t m n =
        piCoeff (laguerreLam α) laguerreMu n * laguerreTransition α t n m) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ m n,
      HasSum (fun i => laguerreTransition α s m i * laguerreTransition α t i n)
        (laguerreTransition α (s + t) m n)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ m n,
      HasDerivWithinAt (fun u => laguerreTransition α u m n)
        (laguerreLam α m * (laguerreTransition α t (m + 1) n - laguerreTransition α t m n) +
          laguerreMu m * (laguerreTransition α t (m - 1) n - laguerreTransition α t m n))
        (Set.Ici 0) t) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ m n,
      HasDerivWithinAt (fun u => laguerreTransition α u m n)
        ((if n = 0 then 0 else laguerreLam α (n - 1) * laguerreTransition α t m (n - 1)) -
          (laguerreLam α n + laguerreMu n) * laguerreTransition α t m n +
          laguerreMu (n + 1) * laguerreTransition α t m (n + 1))
        (Set.Ici 0) t) ∧
    (∀ s : ℝ, 0 < s →
      Tendsto (fun h => jfrac (laguerreLam α) laguerreMu s h 0) atTop
        (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * laguerreTransition α t 0 0))) := by
  refine ⟨laguerre_threeTermRec hα, laguerre_KM hα,
    fun t ht m n => laguerreTransition_eq_lagK hα m n t ht,
    fun t ht m => ⟨by
      have h := lagK_hasSum_one hα ht m
      have hfn : lagK α t m = laguerreTransition α t m := by
        funext n; exact (laguerreTransition_eq_lagK hα m n t ht).symm
      rwa [hfn] at h,
      fun n => by rw [laguerreTransition_eq_lagK hα m n t ht]; exact lagK_nonneg hα ht m n⟩,
    laguerreTransition_zero hα,
    fun t _ m n => laguerreTransition_reversibility t m n,
    fun s t hs ht m n => laguerreTransition_chapman hα hs ht m n,
    fun t ht m n => laguerreTransition_backward hα ht m n,
    fun t ht m n => laguerreTransition_forward hα ht m n,
    fun s hs => laguerre_jfrac_tendsto hα hs⟩

/-!  Section 5: Hermite Three-Term Recurrence and Impossibility (reusing `mo-107013-c2`) -/

lemma herm_threeTermRec :
    ThreeTermRec herm (fun _ => 1) (fun _ => 0) (fun n => (n : ℝ)) := by
  refine ⟨by funext y; simp [herm], by simp, fun _ => one_ne_zero, fun n => by positivity, ?_⟩
  intro n y
  cases n with
  | zero => simp [herm]
  | succ n =>
    rw [herm]
    simp only [Nat.add_sub_cancel]
    push_cast; ring

lemma hermLarge (i : ℕ) (y : ℝ) (h : (i : ℝ) + 1 ≤ y) :
    0 < herm i y ∧ herm i y ≤ herm (i + 1) y := by
  induction i with
  | zero => simpa [herm] using h
  | succ i ih =>
    push_cast at h
    obtain ⟨hp, he⟩ := ih (by linarith)
    refine ⟨hp.trans_le he, ?_⟩
    rw [herm]
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (i : ℝ) + 1 by positivity),
      mul_le_mul_of_nonneg_right h (hp.trans_le he).le]

lemma hermObstruction (a : ℝ) (ha : ∀ i, 0 < herm i a) : False := by
  have h : 0 < a := by simpa [herm] using ha 1
  obtain ⟨n, hn⟩ := exists_nat_gt (a ^ 2)
  have e : herm (n + 1) a ≤ a * herm n a := by
    cases n with
    | zero => simp [herm]
    | succ n =>
      rw [herm]
      exact sub_le_self _ (mul_nonneg (by positivity) (ha _).le)
  have he := ha (n + 2)
  rw [herm] at he
  nlinarith [mul_le_mul_of_nonneg_left e h.le,
    mul_lt_mul_of_pos_right hn (ha n), ha n]

lemma hermImpossible (a s : ℝ) (c b d : ℕ → ℝ) (hs : 0 < s)
    (h : KM (fun i x => c i * herm i (a - s * x)) b d) : False := by
  apply hermObstruction a
  intro i
  let y := max a ((i : ℝ) + 1)
  have hy : 0 < herm i y := (hermLarge i y (le_max_right _ _)).1
  have hx : (a - y) / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (le_max_left _ _)) hs.le
  have he := (km_positive h i _ hx).1
  change 0 < c i * herm i (a - s * ((a - y) / s)) at he
  rw [show a - s * ((a - y) / s) = y by field_simp [hs.ne']; ring] at he
  have hc := pos_of_mul_pos_left he hy.le
  have h0 := (km_positive h i 0 le_rfl).1
  simp only [mul_zero, sub_zero] at h0
  exact pos_of_mul_pos_right h0 hc.le

lemma hermParity (i : ℕ) (y : ℝ) : herm i (-y) = (-1 : ℝ) ^ i * herm i y := by
  induction i using Nat.twoStepInduction with
  | zero => simp [herm]
  | one => simp [herm]
  | more i h k =>
    rw [herm, h, k, show herm (i + 2) y = y * herm (i + 1) y -
        ((i : ℝ) + 1) * herm i y by rw [herm], pow_succ, pow_succ]
    ring

lemma noHerm : ¬ ∃ (a₀ s : ℝ) (scale lam mu : ℕ → ℝ), s ≠ 0 ∧
    KM (fun n x => scale n * herm n (a₀ - s * x)) lam mu := by
  rintro ⟨a, s, c, b, d, hs, h⟩
  rcases hs.lt_or_gt with hn | hp
  · apply hermImpossible (-a) (-s) (fun i => c i * (-1 : ℝ) ^ i) b d (by linarith)
    have e : (fun i x => c i * (-1 : ℝ) ^ i * herm i (-a - -s * x)) =
        (fun i x => c i * herm i (a - s * x)) := by
      funext i x
      rw [mul_assoc, ← hermParity, show -(-a - -s * x) = a - s * x by ring]
    rw [e]
    exact h
  · exact hermImpossible a s c b d hp h

end OMA.P_mo_107013_c3

theorem OMA.solution : type_of% @OMA.S_mo_107013_c3.main :=
  ⟨OMA.P_mo_107013_c3.part1,
   OMA.P_mo_107013_c3.part2,
   fun _ _ hα hβ => OMA.P_mo_107013_c3.part3_jacobi hα hβ,
   OMA.P_mo_107013_c3.part3_leg,
   fun _ hα => OMA.P_mo_107013_c3.part4 hα,
   ⟨OMA.P_mo_107013_c3.herm_threeTermRec, OMA.P_mo_107013_c3.noHerm⟩⟩
