import OMAStatements.S_mo_421186_c3

namespace OMA.P_mo_421186_c3

open Finset Nat Real Filter BoundingSieve ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius Nat.Prime

/-!
Part 1: Selberg sieve optimal weights

Adapted from Mathlib.NumberTheory.SelbergSieve and the Selberg weight construction
in the OMA proof for Erdos950 (debruijn_erdos_turan).
-/

private lemma sum_over_dvd_ite {α : Type*} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 := by
  rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

private lemma moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0) = if l = m then (μ l : ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f := fun x y => μ x • if l = y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul, ← isMultiplicative_moebius.map_mul_of_coprime, hmul]
      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw [mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [if_neg hl, sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]
    by_contra h; rw [← h] at hd; exact hl (dvd_of_mem_divisors hd)

private lemma moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  have h1 : (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℤ) else 0) =
      if l = m then (μ l : ℤ) else 0 := by
    rw [← moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
      sum_over_dvd_ite hP.ne_zero hm]
    simp_rw [ite_and, ← sum_filter, filter_comm]
  exact_mod_cast h1

private lemma sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
    ∑ l ∈ n.divisors, f l = ∑ m ∈ n.divisors, if k * m ∣ n then f (k * m) else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [if_neg]
      rintro hm
      exact hkn ((Nat.dvd_mul_right k m).trans hm)
    · intro l hl
      exact h l (dvd_of_mem_divisors hl) (fun hkl => hkn (hkl.trans (dvd_of_mem_divisors hl)))
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l = k * m then f l else 0)
  · rw [sum_congr rfl]; intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero]
      intro m _; rw [ite_id]
    rw [sum_eq_single (l / k)]
    · rw [if_pos]; rw [Nat.mul_div_cancel' hkl]
    · intro m _ hmlk
      apply if_neg; revert hmlk; contrapose!; intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel]
      exact Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
    · contrapose!; intro _
      rw [mem_divisors]
      exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]; intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero; intro l hl
      apply if_neg
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1

noncomputable def selbergBoundingSum (s : SelbergSieve) : ℝ :=
  ∑ l ∈ divisors s.prodPrimes, if (l : ℝ) ^ 2 ≤ s.level then s.toBoundingSieve.selbergTerms l else 0

private lemma selbergBoundingSum_pos (s : SelbergSieve) : 0 < selbergBoundingSum s := by
  dsimp only [selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    exact BoundingSieve.selbergTerms_pos hl.1.1
  · refine ⟨1, mem_filter.mpr ⟨one_mem_divisors.mpr prodPrimes_ne_zero, ?_⟩⟩
    simpa using s.one_le_level

noncomputable def selbergWeights (s : SelbergSieve) : ℕ → ℝ := fun d =>
  if d ∣ s.prodPrimes then
    (s.nu d)⁻¹ * s.toBoundingSieve.selbergTerms d * μ d * (selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors s.prodPrimes,
        if ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
          s.toBoundingSieve.selbergTerms m
        else 0
  else 0

private lemma selbergWeights_eq_zero_of_not_dvd (s : SelbergSieve) {d : ℕ}
    (hd : ¬ d ∣ s.prodPrimes) : selbergWeights s d = 0 := by
  rw [selbergWeights, if_neg hd]

private lemma selbergWeights_eq_zero (s : SelbergSieve) (d : ℕ) (hd : ¬ (d : ℝ) ^ 2 ≤ s.level) :
    selbergWeights s d = 0 := by
  dsimp only [selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply Finset.sum_eq_zero
    refine fun m hm => if_neg ?_
    intro hyp
    have hle : (d : ℝ) ^ 2 ≤ ((d * m : ℕ) : ℝ) ^ 2 := by
      norm_cast
      exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)) 2
    linarith [hyp.1]
  · rfl

private lemma selbergWeights_mul_mu_nonneg (s : SelbergSieve) (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    0 ≤ selbergWeights s d * μ d := by
  dsimp only [selbergWeights]
  rw [if_pos hdP, mul_assoc]
  have h1 :
      (s.nu d)⁻¹ * s.toBoundingSieve.selbergTerms d * ↑(μ d) * (selbergBoundingSum s)⁻¹ *
          ((∑ m ∈ divisors s.prodPrimes,
              if ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
                s.toBoundingSieve.selbergTerms m
              else 0) * ↑(μ d)) =
        ((μ d : ℝ) ^ 2 * (s.nu d)⁻¹ * s.toBoundingSieve.selbergTerms d *
          (selbergBoundingSum s)⁻¹) *
        ∑ m ∈ divisors s.prodPrimes,
          if ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
            s.toBoundingSieve.selbergTerms m
          else 0 := by ring
  rw [h1]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_) ?_) ?_
  · exact inv_nonneg.mpr (le_of_lt (nu_pos_of_dvd_prodPrimes hdP))
  · exact le_of_lt (BoundingSieve.selbergTerms_pos hdP)
  · exact inv_nonneg.mpr (le_of_lt (selbergBoundingSum_pos s))
  · apply sum_nonneg; intro m hm
    split_ifs
    · exact le_of_lt (BoundingSieve.selbergTerms_pos (dvd_of_mem_divisors hm))
    · rfl

private lemma selbergWeights_eq_dvds_sum (s : SelbergSieve) (d : ℕ) :
    s.nu d * selbergWeights s d =
      (selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors s.prodPrimes,
          if d ∣ l ∧ (l : ℝ) ^ 2 ≤ s.level then s.toBoundingSieve.selbergTerms l else 0 := by
  by_cases h_dvd : d ∣ s.prodPrimes
  swap
  · dsimp only [selbergWeights]; rw [if_neg h_dvd]
    rw [sum_eq_zero]
    · ring
    intro l hl; rw [mem_divisors] at hl
    rw [if_neg]; push Not; intro h
    exact False.elim (h_dvd (dvd_trans h hl.left))
  dsimp only [selbergWeights]
  rw [if_pos h_dvd]
  repeat rw [mul_sum]
  symm
  rw [sum_mul_subst d s.prodPrimes]
  · apply sum_congr rfl
    intro m hm
    rw [mul_ite_zero, ← ite_and, mul_ite_zero, mul_ite_zero]
    apply if_ctx_congr _ _ (fun _ => rfl)
    · rw [coprime_comm]
      constructor
      · intro h
        exact ⟨h.2.2, coprime_of_squarefree_mul
          (Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree)⟩
      · intro h
        exact ⟨Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          Nat.dvd_mul_right d m, h.1⟩
    · intro h
      have hmul : s.toBoundingSieve.selbergTerms (d * m) =
          s.toBoundingSieve.selbergTerms d * s.toBoundingSieve.selbergTerms m :=
        BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime (coprime_comm.mp h.2)
      rw [hmul]
      have hnu : s.nu d * (s.nu d)⁻¹ = 1 := mul_inv_cancel₀ (nu_ne_zero h_dvd)
      calc
        (selbergBoundingSum s)⁻¹ * ↑(μ d) *
            (s.toBoundingSieve.selbergTerms d * s.toBoundingSieve.selbergTerms m) =
          (s.nu d * (s.nu d)⁻¹) * s.toBoundingSieve.selbergTerms d * ↑(μ d) *
            (selbergBoundingSum s)⁻¹ * s.toBoundingSieve.selbergTerms m := by rw [hnu]; ring
        _ = _ := by ring
  · intro l _ hdl
    rw [if_neg, mul_zero]
    push Not; intro h; exact False.elim (hdl h)

private lemma selbergWeights_diagonalisation (s : SelbergSieve) (l : ℕ)
    (hl : l ∈ divisors s.prodPrimes) :
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * selbergWeights s d else 0) =
      if (l : ℝ) ^ 2 ≤ s.level then
        s.toBoundingSieve.selbergTerms l * μ l * (selbergBoundingSum s)⁻¹
      else 0 := by
  calc
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * selbergWeights s d else 0) =
        ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
          if l ∣ d ∧ d ∣ k ∧ (k : ℝ) ^ 2 ≤ s.level then
            s.toBoundingSieve.selbergTerms k * (selbergBoundingSum s)⁻¹ * (μ d : ℝ)
          else 0 := by
      apply sum_congr rfl; intro d _
      rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl)
      intro _; ring
    _ = ∑ k ∈ divisors s.prodPrimes, if (k : ℝ) ^ 2 ≤ s.level then
            (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0) *
              s.toBoundingSieve.selbergTerms k * (selbergBoundingSum s)⁻¹
          else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _
      symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
      intro d _
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ← ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · tauto
      intro _; ring
    _ = if (l : ℝ) ^ 2 ≤ s.level then
          s.toBoundingSieve.selbergTerms l * μ l * (selbergBoundingSum s)⁻¹
        else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors s.prodPrimes) l
        (fun _ => if (l : ℝ) ^ 2 ≤ s.level then
          s.toBoundingSieve.selbergTerms l * μ l * (selbergBoundingSum s)⁻¹ else 0) hl]
      apply sum_congr rfl; intro k hk
      rw [moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
        ← ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · rw [and_comm, eq_comm]; apply and_congr_right
        intro heq; rw [heq]
      · intro h; rw [h.1]; ring

private lemma weight_one_of_selberg (s : SelbergSieve) : selbergWeights s 1 = 1 := by
  dsimp only [selbergWeights]
  rw [if_pos (one_dvd s.prodPrimes), s.nu_mult.left,
    BoundingSieve.selbergTerms_isMultiplicative.map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, _root_.pow_zero, Int.cast_one, selbergBoundingSum, one_mul,
    coprime_one_right_eq_true, and_true]
  rw [inv_mul_cancel₀]
  exact (selbergBoundingSum_pos s).ne'

private lemma selberg_bound_simple_mainSum (s : SelbergSieve) :
    s.toBoundingSieve.mainSum (lambdaSquared (selbergWeights s)) =
      (selbergBoundingSum s)⁻¹ := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  trans (∑ l ∈ divisors s.prodPrimes,
      if (l : ℝ) ^ 2 ≤ s.level then
        s.toBoundingSieve.selbergTerms l * ((selbergBoundingSum s)⁻¹) ^ 2
      else 0)
  · apply sum_congr rfl; intro l hl
    rw [selbergWeights_diagonalisation s l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    apply if_congr Iff.rfl _ rfl
    have hmu : ((μ l : ℝ)) ^ 2 = 1 := by
      exact_mod_cast moebius_sq_eq_one_of_squarefree (squarefree_of_mem_divisors_prodPrimes hl)
    have hpos : s.toBoundingSieve.selbergTerms l ≠ 0 :=
      (BoundingSieve.selbergTerms_pos (dvd_of_mem_divisors hl)).ne'
    have hcancel : (s.toBoundingSieve.selbergTerms l)⁻¹ * s.toBoundingSieve.selbergTerms l = 1 :=
      inv_mul_cancel₀ hpos
    calc
      (s.toBoundingSieve.selbergTerms l)⁻¹ *
          (s.toBoundingSieve.selbergTerms l * ↑(μ l) * (selbergBoundingSum s)⁻¹) ^ 2 =
        ((s.toBoundingSieve.selbergTerms l)⁻¹ * s.toBoundingSieve.selbergTerms l) *
          s.toBoundingSieve.selbergTerms l * (μ l : ℝ) ^ 2 * ((selbergBoundingSum s)⁻¹) ^ 2 := by
        ring
      _ = s.toBoundingSieve.selbergTerms l * ((selbergBoundingSum s)⁻¹) ^ 2 := by
        rw [hcancel, hmu]; ring
  conv => { lhs; congr; { skip }; { ext i; rw [← ite_zero_mul] } }
  rw [← sum_mul]
  change selbergBoundingSum s * ((selbergBoundingSum s)⁻¹) ^ 2 = (selbergBoundingSum s)⁻¹
  rw [sq, ← mul_assoc, mul_inv_cancel₀ (selbergBoundingSum_pos s).ne', one_mul]

private lemma eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d)
    (hk : k ≠ 0) : k = d.gcd (k * m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := ⟨k, by rw [mul_comm]; exact hr⟩
  symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
  exact Coprime.coprime_dvd_right hrdvd hmd

private lemma selberg_helper (s : SelbergSieve) {k m d : ℕ} (hkd : k ∣ d)
    (hk : k ∈ divisors s.prodPrimes) (hm : m ∈ divisors s.prodPrimes) :
    k * m ∣ s.prodPrimes ∧ k = Nat.gcd d (k * m) ∧ ((k * m : ℕ) : ℝ) ^ 2 ≤ s.level ↔
    ((k * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ Coprime m d := by
  constructor
  · intro h
    refine ⟨h.2.2, ?_⟩
    obtain ⟨r, hr⟩ := hkd
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ hk0] at h
    rw [hr, coprime_comm]
    apply Coprime.mul_left
    · exact coprime_of_squarefree_mul (Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree)
    · exact h.2.1
  · intro h
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    refine ⟨?_, eq_gcd_mul_of_dvd_of_coprime hkd h.2 hk0, h.1⟩
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_comm.mp (Coprime.coprime_dvd_right hkd h.2))
      (dvd_of_mem_divisors hk) (dvd_of_mem_divisors hm)

private lemma selbergBoundingSum_ge (s : SelbergSieve) {d : ℕ} (hdP : d ∣ s.prodPrimes) :
    selbergBoundingSum s ≥ selbergWeights s d * ↑(μ d) * selbergBoundingSum s := by
  calc
    selbergBoundingSum s =
        ∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes,
          if k = d.gcd l ∧ (l : ℝ) ^ 2 ≤ s.level then
            s.toBoundingSieve.selbergTerms l
          else 0 := by
      dsimp only [selbergBoundingSum]
      rw [sum_comm, sum_congr rfl]; intro l _
      simp_rw [ite_and]
      rw [sum_ite_eq_of_mem']
      rw [mem_divisors]
      exact ⟨(Nat.gcd_dvd_left d l).trans hdP, prodPrimes_ne_zero⟩
    _ = ∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            s.toBoundingSieve.selbergTerms k *
              ∑ m ∈ divisors s.prodPrimes,
                if ((k * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
                  s.toBoundingSieve.selbergTerms m
                else 0
          else 0 := by
      apply sum_congr rfl; intro k hk
      rw [mul_sum]
      split_ifs with hkd
      swap
      · rw [sum_eq_zero]; intro l _
        rw [if_neg]; push Not; intro h
        rw [h] at hkd
        exact False.elim (hkd (Nat.gcd_dvd_left d l))
      rw [sum_mul_subst k s.prodPrimes, sum_congr rfl]
      · intro m hm
        rw [mul_ite_zero, ← ite_and]
        apply if_ctx_congr _ _ (fun _ => rfl)
        · exact selberg_helper s hkd hk hm
        · intro h
          exact BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime
            (coprime_comm.mp (h.2.coprime_dvd_right hkd))
      · intro l _ hkl; apply if_neg
        push Not; intro h
        exact False.elim (hkl (h ▸ Nat.gcd_dvd_right d l))
    _ ≥ ∑ k ∈ divisors s.prodPrimes, if k ∣ d then
          s.toBoundingSieve.selbergTerms k *
            ∑ m ∈ divisors s.prodPrimes,
              if ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
                s.toBoundingSieve.selbergTerms m
              else 0
        else 0 := by
      apply sum_le_sum; intro k _
      split_ifs with hkd
      swap
      · rfl
      apply mul_le_mul_of_nonneg_left _ (le_of_lt (BoundingSieve.selbergTerms_pos (hkd.trans hdP)))
      apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        have hkm : ((k * m : ℕ) : ℝ) ^ 2 ≤ ((d * m : ℕ) : ℝ) ^ 2 := by
          norm_cast
          apply Nat.pow_le_pow_left
          apply Nat.mul_le_mul_right
          exact Nat.le_of_dvd (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP)) hkd
        exact hkm.trans h.1
      · exact le_of_lt (BoundingSieve.selbergTerms_pos (dvd_of_mem_divisors hm))
      · rfl
    _ = selbergWeights s d * ↑(μ d) * selbergBoundingSum s := by
      conv => enter [1, 2, k]; rw [← ite_zero_mul]
      rw [← sum_mul, BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast moebius_sq_eq_one_of_squarefree
          (Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree)
      have hsb : selbergBoundingSum s * (selbergBoundingSum s)⁻¹ = 1 :=
        mul_inv_cancel₀ (selbergBoundingSum_pos s).ne'
      dsimp only [selbergWeights]; rw [if_pos hdP]
      calc
        s.toBoundingSieve.selbergTerms d * (s.nu d)⁻¹ *
            (∑ m ∈ divisors s.prodPrimes,
              if ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
                s.toBoundingSieve.selbergTerms m
              else 0) =
          (selbergBoundingSum s * (selbergBoundingSum s)⁻¹) * (μ d : ℝ) ^ 2 *
            (s.toBoundingSieve.selbergTerms d * (s.nu d)⁻¹ *
              ∑ m ∈ divisors s.prodPrimes,
                if ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level ∧ m.Coprime d then
                  s.toBoundingSieve.selbergTerms m
                else 0) := by rw [hsb, hmu]; ring
        _ = _ := by ring

private lemma selberg_bound_weights (s : SelbergSieve) (d : ℕ) : |selbergWeights s d| ≤ 1 := by
  by_cases hdP : d ∣ s.prodPrimes
  swap
  · rw [selbergWeights_eq_zero_of_not_dvd s hdP, abs_zero]; exact zero_le_one
  have h1 : selbergWeights s d * ↑(μ d) * selbergBoundingSum s ≤ 1 * selbergBoundingSum s := by
    rw [one_mul]; exact selbergBoundingSum_ge s hdP
  have h2 : selbergWeights s d * ↑(μ d) ≤ 1 :=
    le_of_mul_le_mul_of_pos_right h1 (selbergBoundingSum_pos s)
  have h3 : |selbergWeights s d| = selbergWeights s d * ↑(μ d) := by
    rw [← abs_of_nonneg (selbergWeights_mul_mu_nonneg s d hdP), abs_mul, ← Int.cast_abs,
      abs_moebius_eq_one_of_squarefree (s.prodPrimes_squarefree.squarefree_of_dvd hdP),
      Int.cast_one, mul_one]
  linarith

private lemma siftedSum_le_selberg (s : SelbergSieve) :
    s.toBoundingSieve.siftedSum ≤
      s.totalMass / selbergBoundingSum s +
        s.toBoundingSieve.errSum (lambdaSquared (selbergWeights s)) := by
  have h := BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius (s := s.toBoundingSieve)
    (lambdaSquared (selbergWeights s))
    (BoundingSieve.upperMoebius_lambdaSquared (selbergWeights s) (weight_one_of_selberg s))
  rw [selberg_bound_simple_mainSum s, ← div_eq_mul_inv] at h
  exact h

private lemma sum_lambda_abs_mul (P : ℕ) (w f : ℕ → ℝ)
    (hf0 : ∀ d, 0 ≤ f d)
    (hflcm : ∀ a b, a ∣ P → b ∣ P → f (a.lcm b) ≤ f a * f b) :
    (∑ d ∈ P.divisors, |lambdaSquared w d| * f d) ≤
      (∑ a ∈ P.divisors, |w a| * f a) ^ 2 := by
  let term (a b d : ℕ) := if d = a.lcm b then |w a| * |w b| * f d else 0
  calc
    (∑ d ∈ P.divisors, |lambdaSquared w d| * f d) ≤
        ∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors, term a b d := by
      apply sum_le_sum; intro d _
      have hfd := hf0 d
      calc
        |lambdaSquared w d| * f d ≤
            (∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
              if d = a.lcm b then |w a| * |w b| else 0) * f d := by
          apply mul_le_mul_of_nonneg_right _ hfd
          unfold lambdaSquared
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
          by_cases he : d = a.lcm b <;> simp [he, abs_mul]
        _ = ∑ a ∈ d.divisors, ∑ b ∈ d.divisors, term a b d := by
          simp_rw [sum_mul]
          apply sum_congr rfl; intro a _
          apply sum_congr rfl; intro b _
          by_cases he : d = a.lcm b <;> simp [term, he]
    _ = ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors, term a b d := by
      apply sum_congr rfl; intro d hd
      have h := mem_divisors.mp hd
      have hiff (a b : ℕ) : (a ∣ d ∧ b ∣ d ∧ d = a.lcm b) ↔ d = a.lcm b := by
        constructor
        · tauto
        · rintro rfl; exact ⟨Nat.dvd_lcm_left .., Nat.dvd_lcm_right .., rfl⟩
      simp_rw [← Nat.divisors_filter_dvd_of_dvd h.2 h.1, sum_filter, term, ite_sum_zero,
        ← ite_and, hiff]
    _ = ∑ a ∈ P.divisors, ∑ b ∈ P.divisors, |w a| * |w b| * f (a.lcm b) := by
      rw [sum_comm]
      apply sum_congr rfl; intro a ha
      rw [sum_comm]
      apply sum_congr rfl; intro b hb
      have hl : a.lcm b ∈ P.divisors :=
        mem_divisors.mpr ⟨Nat.lcm_dvd (dvd_of_mem_divisors ha) (dvd_of_mem_divisors hb),
          (mem_divisors.mp hb).2⟩
      simp [term, hl]
    _ ≤ ∑ a ∈ P.divisors, ∑ b ∈ P.divisors, (|w a| * f a) * (|w b| * f b) := by
      apply sum_le_sum; intro a ha
      apply sum_le_sum; intro b hb
      have h1 := hflcm a b (dvd_of_mem_divisors ha) (dvd_of_mem_divisors hb)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg (w a)) (abs_nonneg (w b)))
      linarith
    _ = (∑ a ∈ P.divisors, |w a| * f a) ^ 2 := by
      rw [sq, sum_mul]
      apply sum_congr rfl; intro a _
      rw [mul_sum]

/-!
Part 2: Congruence count for `k ∣ n * (n + d)` and remainder bound
-/

def omegaD (d : ℕ) : ArithmeticFunction ℕ where
  toFun k := if k = 0 then 0 else 2 ^ (k.primeFactors.filter (fun p => ¬ p ∣ d)).card
  map_zero' := if_pos rfl

private lemma omegaD_apply {d k : ℕ} (hk : k ≠ 0) :
    omegaD d k = 2 ^ (k.primeFactors.filter (fun p => ¬ p ∣ d)).card := by
  simp [omegaD, hk]

private lemma omegaD_isMultiplicative (d : ℕ) : (omegaD d).IsMultiplicative := by
  refine ⟨by simp [omegaD], fun {a b} hcop => ?_⟩
  by_cases ha : a = 0
  · subst ha; simp [omegaD]
  by_cases hb : b = 0
  · subst hb; simp [omegaD]
  rw [omegaD_apply (mul_ne_zero ha hb), omegaD_apply ha, omegaD_apply hb, ← pow_add]
  congr 1
  rw [Nat.primeFactors_mul ha hb, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.mpr fun p hpa hpb => ?_
  have h1 := (mem_filter.mp hpa).1
  have h2 := (mem_filter.mp hpb).1
  exact (Nat.prime_of_mem_primeFactors h1).not_dvd_one
    (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h1) (Nat.dvd_of_mem_primeFactors h2))

private lemma omegaD_prime_dvd {d p : ℕ} (hp : p.Prime) (hd : p ∣ d) : omegaD d p = 1 := by
  rw [omegaD_apply hp.ne_zero, hp.primeFactors]
  simp [hd]

private lemma omegaD_prime_not_dvd {d p : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) : omegaD d p = 2 := by
  rw [omegaD_apply hp.ne_zero, hp.primeFactors]
  simp [Finset.filter_singleton, hd]

private lemma omegaD_lcm_le (d a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    omegaD d (a.lcm b) ≤ omegaD d a * omegaD d b := by
  have hlcm : a.lcm b ≠ 0 := Nat.lcm_ne_zero ha hb
  rw [omegaD_apply hlcm, omegaD_apply ha, omegaD_apply hb, ← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have hsub : (a.lcm b).primeFactors.filter (fun p => ¬ p ∣ d) ⊆
      a.primeFactors.filter (fun p => ¬ p ∣ d) ∪ b.primeFactors.filter (fun p => ¬ p ∣ d) := by
    intro p hp
    obtain ⟨hpf, hnd⟩ := mem_filter.mp hp
    obtain ⟨hpr, hpdvd, _⟩ := Nat.mem_primeFactors.mp hpf
    have hmul : p ∣ a * b := hpdvd.trans (Nat.lcm_dvd_mul a b)
    rcases hpr.dvd_mul.mp hmul with hpa | hpb
    · exact mem_union_left _ (mem_filter.mpr ⟨hpr.mem_primeFactors hpa ha, hnd⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hpr.mem_primeFactors hpb hb, hnd⟩)
  exact (card_le_card hsub).trans (card_union_le _ _)

private lemma omegaD_le_self (d k : ℕ) : omegaD d k ≤ k := by
  by_cases hk : k = 0
  · subst hk; simp [omegaD]
  rw [omegaD_apply hk]
  calc
    2 ^ (k.primeFactors.filter (fun p => ¬ p ∣ d)).card ≤ 2 ^ k.primeFactors.card :=
      Nat.pow_le_pow_right (by omega) (card_filter_le _ _)
    _ = ∏ _ ∈ k.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ k.primeFactors, p :=
      Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (Nat.prod_primeFactors_dvd k)

private lemma card_mod_mul_add_prime (d p : ℕ) (hp : p.Prime) :
    ((Finset.range p).filter (fun r => p ∣ r * (r + d))).card = omegaD d p := by
  by_cases hd : p ∣ d
  · rw [omegaD_prime_dvd hp hd]
    have heq : (Finset.range p).filter (fun r => p ∣ r * (r + d)) = {0} := by
      ext r
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hrp, hdvd⟩
        have hpr : p ∣ r := by
          rcases hp.dvd_mul.mp hdvd with h | h
          · exact h
          · exact (Nat.dvd_add_left hd).mp h
        rcases hpr with ⟨c, rfl⟩
        rcases Nat.eq_zero_or_pos c with rfl | hc
        · ring
        · exfalso; have : p ≤ p * c := Nat.le_mul_of_pos_right p hc; omega
      · rintro rfl; exact ⟨hp.pos, by simp⟩
    rw [heq, card_singleton]
  · rw [omegaD_prime_not_dvd hp hd]
    have hdm_pos : 0 < d % p := Nat.pos_of_ne_zero fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have hdm_lt : d % p < p := Nat.mod_lt d hp.pos
    let r0 := p - d % p
    have hr0_pos : 0 < r0 := by dsimp [r0]; omega
    have hr0_lt : r0 < p := by dsimp [r0]; omega
    have heq : (Finset.range p).filter (fun r => p ∣ r * (r + d)) = {0, r0} := by
      ext r
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hrp, hdvd⟩
        rcases hp.dvd_mul.mp hdvd with h | h
        · left
          rcases h with ⟨c, rfl⟩
          rcases Nat.eq_zero_or_pos c with rfl | hc
          · ring
          · exfalso; have : p ≤ p * c := Nat.le_mul_of_pos_right p hc; omega
        · right
          have hmod : (r + d) % p = 0 := Nat.mod_eq_zero_of_dvd h
          have h1 : (r + d % p) % p = 0 := by
            rw [Nat.add_mod_mod]; exact hmod
          have h2 : p ∣ r + d % p := Nat.dvd_of_mod_eq_zero h1
          rcases h2 with ⟨c, hc⟩
          have hc1 : c = 1 := by nlinarith
          subst hc1; dsimp [r0]; omega
      · rintro (rfl | rfl)
        · exact ⟨hp.pos, by simp⟩
        · refine ⟨hr0_lt, dvd_mul_of_dvd_right ?_ r0⟩
          have hdiv := Nat.div_add_mod d p
          exact ⟨d / p + 1, by dsimp [r0]; rw [mul_add, mul_one]; omega⟩
    rw [heq, card_pair (by omega)]

private lemma card_mod_mul_add_coprime (d a b : ℕ) (hcop : a.Coprime b) (ha : 0 < a) (hb : 0 < b) :
    ((Finset.range (a * b)).filter (fun r => a * b ∣ r * (r + d))).card =
      ((Finset.range a).filter (fun r => a ∣ r * (r + d))).card *
      ((Finset.range b).filter (fun r => b ∣ r * (r + d))).card := by
  let S := (Finset.range (a * b)).filter (fun r => a * b ∣ r * (r + d))
  let Sa := (Finset.range a).filter (fun r => a ∣ r * (r + d))
  let Sb := (Finset.range b).filter (fun r => b ∣ r * (r + d))
  have hcard : S.card = (Sa ×ˢ Sb).card := by
    refine Finset.card_bij (fun r _ => (r % a, r % b)) ?_ ?_ ?_
    · intro r hr
      obtain ⟨hrlt, hdvd⟩ := mem_filter.mp hr
      rw [mem_product, mem_filter, mem_filter, mem_range, mem_range]
      have ha_dvd : a ∣ r * (r + d) := (dvd_mul_right a b).trans hdvd
      have hb_dvd : b ∣ r * (r + d) := (dvd_mul_left b a).trans hdvd
      have hmoda : r * (r + d) ≡ (r % a) * (r % a + d) [MOD a] :=
        Nat.ModEq.mul (Nat.mod_modEq r a).symm (Nat.ModEq.add_right d (Nat.mod_modEq r a).symm)
      have hmodb : r * (r + d) ≡ (r % b) * (r % b + d) [MOD b] :=
        Nat.ModEq.mul (Nat.mod_modEq r b).symm (Nat.ModEq.add_right d (Nat.mod_modEq r b).symm)
      exact ⟨⟨Nat.mod_lt r ha, (Nat.ModEq.dvd_iff hmoda dvd_rfl).mp ha_dvd⟩,
        ⟨Nat.mod_lt r hb, (Nat.ModEq.dvd_iff hmodb dvd_rfl).mp hb_dvd⟩⟩
    · intro r1 hr1 r2 hr2 heq
      have h1 := mem_range.mp (mem_filter.mp hr1).1
      have h2 := mem_range.mp (mem_filter.mp hr2).1
      have heqa : r1 ≡ r2 [MOD a] := congrArg Prod.fst heq
      have heqb : r1 ≡ r2 [MOD b] := congrArg Prod.snd heq
      have hmod : r1 ≡ r2 [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨heqa, heqb⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
      exact hmod
    · rintro ⟨ra, rb⟩ hmem
      rw [mem_product, mem_filter, mem_filter, mem_range, mem_range] at hmem
      obtain ⟨⟨hra_lt, hra_dvd⟩, ⟨hrb_lt, hrb_dvd⟩⟩ := hmem
      let cr := Nat.chineseRemainder hcop ra rb
      let r := cr.1 % (a * b)
      have hr_lt : r < a * b := Nat.mod_lt cr.1 (Nat.mul_pos ha hb)
      have hrmod_a : r ≡ ra [MOD a] := by
        calc r = cr.1 % (a * b) := rfl
          _ ≡ cr.1 [MOD a] := (Nat.mod_modEq cr.1 (a * b)).of_dvd (dvd_mul_right a b)
          _ ≡ ra [MOD a] := cr.2.1
      have hrmod_b : r ≡ rb [MOD b] := by
        calc r = cr.1 % (a * b) := rfl
          _ ≡ cr.1 [MOD b] := (Nat.mod_modEq cr.1 (a * b)).of_dvd (dvd_mul_left b a)
          _ ≡ rb [MOD b] := cr.2.2
      have ha_dvd : a ∣ r * (r + d) := by
        have hm := Nat.ModEq.mul hrmod_a (Nat.ModEq.add_right d hrmod_a)
        exact (Nat.ModEq.dvd_iff hm dvd_rfl).mpr hra_dvd
      have hb_dvd : b ∣ r * (r + d) := by
        have hm := Nat.ModEq.mul hrmod_b (Nat.ModEq.add_right d hrmod_b)
        exact (Nat.ModEq.dvd_iff hm dvd_rfl).mpr hrb_dvd
      refine ⟨r, mem_filter.mpr ⟨mem_range.mpr hr_lt, hcop.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd⟩, ?_⟩
      ext
      · dsimp; rw [Nat.ModEq] at hrmod_a; rwa [Nat.mod_eq_of_lt hra_lt] at hrmod_a
      · dsimp; rw [Nat.ModEq] at hrmod_b; rwa [Nat.mod_eq_of_lt hrb_lt] at hrmod_b
  rw [hcard, Finset.card_product]

private lemma card_mod_mul_add (d k : ℕ) (hk : Squarefree k) :
    ((Finset.range k).filter (fun r => k ∣ r * (r + d))).card = omegaD d k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k ≤ 1
    · have hk_eq : k = 1 := by
        have := hk.ne_zero; omega
      subst hk_eq
      simp [omegaD]
    · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
      obtain ⟨m, rfl⟩ := hpk
      have hcop : p.Coprime m := coprime_of_squarefree_mul hk
      have hm_sq : Squarefree m := hk.squarefree_of_dvd (dvd_mul_left m p)
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_sq.ne_zero
      have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
      rw [card_mod_mul_add_coprime d p m hcop hp.pos hm_pos,
        card_mod_mul_add_prime d p hp, ih m hm_lt hm_sq,
        (omegaD_isMultiplicative d).map_mul_of_coprime hcop]

private lemma card_Icc_mod_bounds (N k r : ℕ) (hk : 0 < k) (hr : r < k) :
    N / k ≤ ((Finset.Icc 1 N).filter (fun n => n % k = r)).card ∧
    ((Finset.Icc 1 N).filter (fun n => n % k = r)).card ≤ N / k + 1 := by
  let S := (Finset.Icc 1 N).filter (fun n => n % k = r)
  by_cases hr0 : r = 0
  · subst hr0
    have hS : S = (Finset.Icc 1 (N / k)).image (fun q => q * k) := by
      ext n
      simp only [S, mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, hmod⟩
        refine ⟨n / k, ⟨?_, Nat.div_le_div_right hnN⟩, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)⟩
        have hdvd := Nat.dvd_of_mod_eq_zero hmod
        have hkn : k ≤ n := Nat.le_of_dvd (by omega) hdvd
        exact Nat.div_pos hkn hk
      · rintro ⟨q, ⟨hq1, hqN⟩, rfl⟩
        refine ⟨⟨?_, Nat.mul_le_of_le_div k q N hqN⟩, Nat.mul_mod_left q k⟩
        nlinarith
    have hcard : S.card = N / k := by
      simp [hS, Finset.card_image_of_injective _ (mul_left_injective₀ hk.ne')]
    exact ⟨le_of_eq hcard.symm, hcard ▸ Nat.le_succ (N / k)⟩
  · have hlo : (Finset.range (N / k)).image (fun q => q * k + r) ⊆ S := by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
      rw [mem_range] at hq
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
      · have h1 : (q + 1) * k ≤ (N / k) * k := Nat.mul_le_mul_right k hq
        have h2 : (N / k) * k ≤ N := Nat.div_mul_le_self N k
        nlinarith
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
    have hhi : S ⊆ (Finset.range (N / k + 1)).image (fun q => q * k + r) := by
      intro n hn
      obtain ⟨hIcc, hmod⟩ := mem_filter.mp hn
      obtain ⟨_, hnN⟩ := mem_Icc.mp hIcc
      refine mem_image.mpr ⟨n / k, mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnN)), ?_⟩
      have hdiv := Nat.div_add_mod n k
      rw [hmod] at hdiv
      linarith
    have hinj : Function.Injective (fun q => q * k + r) := fun q1 q2 h => by
      dsimp only at h
      have : q1 * k = q2 * k := by omega
      exact mul_left_injective₀ hk.ne' this
    have hc1 := card_le_card hlo
    have hc2 := card_le_card hhi
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hc1 hc2
    exact ⟨hc1, hc2⟩

private lemma card_Icc_dvd_mul_add_bounds (N d k : ℕ) (hk : Squarefree k) :
    (N / k) * omegaD d k ≤ ((Finset.Icc 1 N).filter (fun n => k ∣ n * (n + d))).card ∧
    ((Finset.Icc 1 N).filter (fun n => k ∣ n * (n + d))).card ≤ (N / k + 1) * omegaD d k := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk.ne_zero
  let R := (Finset.range k).filter (fun r => k ∣ r * (r + d))
  have hR : R.card = omegaD d k := card_mod_mul_add d k hk
  let A := (Finset.Icc 1 N).filter (fun n => k ∣ n * (n + d))
  have hmaps : ∀ n ∈ A, n % k ∈ R := by
    intro n hn
    obtain ⟨_, hdvd⟩ := mem_filter.mp hn
    have hmod : n * (n + d) ≡ (n % k) * (n % k + d) [MOD k] :=
      Nat.ModEq.mul (Nat.mod_modEq n k).symm (Nat.ModEq.add_right d (Nat.mod_modEq n k).symm)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hk_pos),
      (Nat.ModEq.dvd_iff hmod dvd_rfl).mp hdvd⟩
  have hfib : A.card = ∑ r ∈ R, (A.filter (fun n => n % k = r)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
  have hfeq : ∀ r ∈ R, A.filter (fun n => n % k = r) = (Finset.Icc 1 N).filter (fun n => n % k = r) := by
    intro r hr
    ext n
    simp only [A, mem_filter]
    constructor
    · rintro ⟨⟨hI, _⟩, hmod⟩; exact ⟨hI, hmod⟩
    · rintro ⟨hI, hmod⟩
      refine ⟨⟨hI, ?_⟩, hmod⟩
      have hrdvd := (mem_filter.mp hr).2
      have hme : n * (n + d) ≡ r * (r + d) [MOD k] := by
        have hm1 : n ≡ r [MOD k] := by rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1)]
        exact Nat.ModEq.mul hm1 (Nat.ModEq.add_right d hm1)
      exact (Nat.ModEq.dvd_iff hme dvd_rfl).mpr hrdvd
  rw [hfib]
  constructor
  · calc
      (N / k) * omegaD d k = ∑ _ ∈ R, (N / k) := by rw [Finset.sum_const, smul_eq_mul, hR, mul_comm]
      _ ≤ ∑ r ∈ R, (A.filter (fun n => n % k = r)).card := by
        apply sum_le_sum; intro r hr
        rw [hfeq r hr]
        exact (card_Icc_mod_bounds N k r hk_pos (mem_range.mp (mem_filter.mp hr).1)).1
  · calc
      ∑ r ∈ R, (A.filter (fun n => n % k = r)).card ≤ ∑ _ ∈ R, (N / k + 1) := by
        apply sum_le_sum; intro r hr
        rw [hfeq r hr]
        exact (card_Icc_mod_bounds N k r hk_pos (mem_range.mp (mem_filter.mp hr).1)).2
      _ = (N / k + 1) * omegaD d k := by rw [Finset.sum_const, smul_eq_mul, hR, mul_comm]

/-!
Part 3: The 2D Goldbach Selberg sieve and denominator lower bound
-/

private lemma prodDistinctPrimes_squarefree (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro p hp h_dvd
  by_cases hps : p ∈ s
  · rw [← Finset.mul_prod_erase s (fun x => x) hps] at h_dvd
    have h_dvd' : p ∣ ∏ x ∈ s.erase p, x := (mul_dvd_mul_iff_left hp.ne_zero).mp h_dvd
    obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd h_dvd'
    rw [Finset.mem_erase] at hq
    exact hq.1 ((Nat.prime_dvd_prime_iff_eq hp (h q hq.2)).mp hpq).symm
  · have h1 : p ∣ ∏ q ∈ s, q := (dvd_mul_right p p).trans h_dvd
    obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd h1
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (h q hq)).mp hpq
    exact hps (heq ▸ hq)

private lemma primorial_squarefree (n : ℕ) : Squarefree (primorial n) := by
  rw [primorial_eq_prod_primesLE]
  exact prodDistinctPrimes_squarefree _ (fun _ hp => (Nat.mem_primesLE.mp hp).2)

noncomputable def nuGoldbach (d : ℕ) : ArithmeticFunction ℝ :=
  ((omegaD d : ArithmeticFunction ℕ) : ArithmeticFunction ℝ).pdiv
    ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)

private lemma nuGoldbach_apply (d k : ℕ) :
    nuGoldbach d k = (omegaD d k : ℝ) / (k : ℝ) := by
  simp [nuGoldbach, ArithmeticFunction.pdiv_apply]

private lemma nuGoldbach_isMultiplicative (d : ℕ) : (nuGoldbach d).IsMultiplicative := by
  unfold nuGoldbach
  refine ArithmeticFunction.IsMultiplicative.pdiv ?_ ?_
  · exact ArithmeticFunction.IsMultiplicative.natCast (omegaD_isMultiplicative d)
  · exact ArithmeticFunction.IsMultiplicative.natCast ArithmeticFunction.isMultiplicative_id

noncomputable def goldbachSieve (N d z : ℕ) (hz : 1 ≤ z) (hd_even : Even d) : SelbergSieve where
  support := (Finset.Icc 1 N).image (fun n => n * (n + d))
  prodPrimes := primorial z
  prodPrimes_squarefree := primorial_squarefree z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (N : ℝ)
  nu := nuGoldbach d
  nu_mult := nuGoldbach_isMultiplicative d
  nu_pos_of_prime := fun p hp _ => by
    rw [nuGoldbach_apply]
    have hpos : 0 < (omegaD d p : ℝ) := by
      by_cases hpd : p ∣ d
      · rw [omegaD_prime_dvd hp hpd]; norm_num
      · rw [omegaD_prime_not_dvd hp hpd]; norm_num
    exact div_pos hpos (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp _ => by
    rw [nuGoldbach_apply, div_lt_one (by exact_mod_cast hp.pos)]
    by_cases hpd : p ∣ d
    · rw [omegaD_prime_dvd hp hpd]; exact_mod_cast hp.one_lt
    · rw [omegaD_prime_not_dvd hp hpd]
      have hp2 : p ≠ 2 := by
        rintro rfl; exact hpd (even_iff_two_dvd.mp hd_even)
      have hp3 : 2 < p := by have := hp.two_le; omega
      exact_mod_cast hp3
  level := (z : ℝ) ^ 2
  one_le_level := one_le_pow₀ (by exact_mod_cast hz)

private lemma mul_add_strictMono (d : ℕ) : StrictMono (fun n : ℕ => n * (n + d)) := by
  intro a b hab
  have h1 : a * a < b * b := Nat.mul_lt_mul'' hab hab
  have h2 : a * d ≤ b * d := Nat.mul_le_mul_right d hab.le
  nlinarith

private lemma goldbachSieve_rem_le (N d z : ℕ) (hz : 1 ≤ z) (hd_even : Even d)
    {k : ℕ} (hk : k ∈ (goldbachSieve N d z hz hd_even).prodPrimes.divisors) :
    |(goldbachSieve N d z hz hd_even).toBoundingSieve.rem k| ≤ (omegaD d k : ℝ) := by
  have hk_sq : Squarefree k :=
    (goldbachSieve N d z hz hd_even).prodPrimes_squarefree.squarefree_of_dvd (dvd_of_mem_divisors hk)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_sq.ne_zero
  have hms : (goldbachSieve N d z hz hd_even).toBoundingSieve.multSum k =
      (((Finset.Icc 1 N).filter (fun n => k ∣ n * (n + d))).card : ℝ) := by
    simp only [BoundingSieve.multSum, goldbachSieve, ← sum_filter, sum_const, nsmul_eq_mul,
      mul_one]
    congr 1
    rw [Finset.filter_image, Finset.card_image_of_injective _ (mul_add_strictMono d).injective]
  rw [BoundingSieve.rem, hms, show (goldbachSieve N d z hz hd_even).nu k = nuGoldbach d k from rfl,
    nuGoldbach_apply, show (goldbachSieve N d z hz hd_even).totalMass = (N : ℝ) from rfl]
  obtain ⟨hlo, hhi⟩ := card_Icc_dvd_mul_add_bounds N d k hk_sq
  have hloR : ((N / k : ℕ) : ℝ) * (omegaD d k : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun n => k ∣ n * (n + d))).card : ℝ) := by exact_mod_cast hlo
  have hhiR : (((Finset.Icc 1 N).filter (fun n => k ∣ n * (n + d))).card : ℝ) ≤
      (((N / k : ℕ) : ℝ) + 1) * (omegaD d k : ℝ) := by exact_mod_cast hhi
  have hf1 : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]; exact Nat.floor_le (by positivity)
  have hf2 : (N : ℝ) / (k : ℝ) < ((N / k : ℕ) : ℝ) + 1 := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]; exact Nat.lt_floor_add_one _
  have hmul_eq : (omegaD d k : ℝ) / (k : ℝ) * (N : ℝ) = ((N : ℝ) / (k : ℝ)) * (omegaD d k : ℝ) := by
    ring
  rw [hmul_eq, abs_le]
  have hw0 : (0 : ℝ) ≤ (omegaD d k : ℝ) := by positivity
  constructor
  · nlinarith
  · nlinarith

private lemma goldbachSieve_err_le (N d z : ℕ) (hz : 1 ≤ z) (hd_even : Even d) :
    (goldbachSieve N d z hz hd_even).toBoundingSieve.errSum
      (lambdaSquared (selbergWeights (goldbachSieve N d z hz hd_even))) ≤ (z : ℝ) ^ 4 := by
  let s := goldbachSieve N d z hz hd_even
  have h1 : s.toBoundingSieve.errSum (lambdaSquared (selbergWeights s)) ≤
      ∑ k ∈ s.prodPrimes.divisors, |lambdaSquared (selbergWeights s) k| * (omegaD d k : ℝ) := by
    unfold BoundingSieve.errSum
    apply sum_le_sum; intro k hk
    exact mul_le_mul_of_nonneg_left (goldbachSieve_rem_le N d z hz hd_even hk) (abs_nonneg _)
  have h2 : (∑ k ∈ s.prodPrimes.divisors, |lambdaSquared (selbergWeights s) k| * (omegaD d k : ℝ)) ≤
      (∑ a ∈ s.prodPrimes.divisors, |selbergWeights s a| * (omegaD d a : ℝ)) ^ 2 := by
    apply sum_lambda_abs_mul s.prodPrimes (selbergWeights s) (fun k => (omegaD d k : ℝ))
    · intro k; positivity
    · intro a b ha hb
      have ha0 : a ≠ 0 := ne_zero_of_dvd_ne_zero s.toBoundingSieve.prodPrimes_ne_zero ha
      have hb0 : b ≠ 0 := ne_zero_of_dvd_ne_zero s.toBoundingSieve.prodPrimes_ne_zero hb
      exact_mod_cast omegaD_lcm_le d a b ha0 hb0
  have h3 : (∑ a ∈ s.prodPrimes.divisors, |selbergWeights s a| * (omegaD d a : ℝ)) ≤ (z : ℝ) ^ 2 := by
    have heq : (∑ a ∈ s.prodPrimes.divisors, |selbergWeights s a| * (omegaD d a : ℝ)) =
        ∑ a ∈ s.prodPrimes.divisors.filter (· ≤ z), |selbergWeights s a| * (omegaD d a : ℝ) := by
      symm; apply sum_subset (filter_subset _ _)
      intro a ha hnot
      have haz : z < a := by simpa [ha] using hnot
      have hsq : ¬ (a : ℝ) ^ 2 ≤ s.level := by
        change ¬ (a : ℝ) ^ 2 ≤ (z : ℝ) ^ 2
        rw [sq_le_sq₀ (by positivity) (by positivity), Nat.cast_le]; omega
      rw [selbergWeights_eq_zero s a hsq, abs_zero, zero_mul]
    rw [heq]
    calc
      ∑ a ∈ s.prodPrimes.divisors.filter (· ≤ z), |selbergWeights s a| * (omegaD d a : ℝ) ≤
          ∑ a ∈ s.prodPrimes.divisors.filter (· ≤ z), (z : ℝ) := by
        apply sum_le_sum; intro a ha
        have hle : a ≤ z := (mem_filter.mp ha).2
        have hw := selberg_bound_weights s a
        have ho : (omegaD d a : ℝ) ≤ (z : ℝ) := by
          exact_mod_cast (omegaD_le_self d a).trans hle
        calc |selbergWeights s a| * (omegaD d a : ℝ) ≤ 1 * (omegaD d a : ℝ) :=
              mul_le_mul_of_nonneg_right hw (by positivity)
          _ = (omegaD d a : ℝ) := one_mul _
          _ ≤ (z : ℝ) := ho
      _ ≤ ∑ _ ∈ Finset.Icc 1 z, (z : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro a ha
          obtain ⟨hd, hle⟩ := mem_filter.mp ha
          exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hle⟩
        · intro _ _ _; positivity
      _ = (z : ℝ) ^ 2 := by simp [sq]
  calc
    s.toBoundingSieve.errSum (lambdaSquared (selbergWeights s)) ≤
        (∑ a ∈ s.prodPrimes.divisors, |selbergWeights s a| * (omegaD d a : ℝ)) ^ 2 := h1.trans h2
    _ ≤ ((z : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) h3 2
    _ = (z : ℝ) ^ 4 := by ring

private lemma geom_sum_inv_le (p y : ℕ) (hp : 2 ≤ p) :
    ∑ e ∈ Finset.range (y + 1), ((p : ℝ)⁻¹) ^ e ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hr_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hr_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  rw [geom_sum_eq (ne_of_lt hr_lt)]
  have hden : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  rw [show ((p : ℝ)⁻¹ ^ (y + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
      (1 - (p : ℝ)⁻¹ ^ (y + 1)) / (1 - (p : ℝ)⁻¹) by
    rw [← neg_div_neg_eq]; ring_nf]
  rw [show (1 - (p : ℝ)⁻¹)⁻¹ = 1 / (1 - (p : ℝ)⁻¹) from (one_div _).symm]
  apply div_le_div_of_nonneg_right _ hden.le
  have : 0 ≤ (p : ℝ)⁻¹ ^ (y + 1) := by positivity
  linarith

private lemma factorization_le_self {n p : ℕ} (hn : n ≠ 0) : n.factorization p ≤ n := by
  by_cases hp : p.Prime
  · have h1 : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
    have h2 : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h1
    have h3 : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
    have h4 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
      Nat.pow_le_pow_left hp.two_le _
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]; exact Nat.zero_le n

private lemma totient_div_eq_prod (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) / (d.totient : ℝ) = ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hφ : (d.totient : ℝ) = (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun a : ℚ => (a : ℝ)) (Nat.totient_eq_mul_prod_factors d)
    push_cast at h
    exact h
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hφ0 : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
  rw [Finset.prod_inv_distrib, hφ]
  field_simp

private lemma coprime_harmonic_lower (d y : ℕ) (hd : 1 ≤ d) :
    Real.log ((y : ℝ) + 1) ≤
      ((d : ℝ) / (d.totient : ℝ)) *
        ∑ a ∈ (Finset.Icc 1 y).filter (fun a => a.Coprime d), (a : ℝ)⁻¹ := by
  let S := (Finset.Icc 1 y).filter (fun u => u.primeFactors ⊆ d.primeFactors)
  let C := (Finset.Icc 1 y).filter (fun a => a.Coprime d)
  have hdecomp : ∑ n ∈ Finset.Icc 1 y, (n : ℝ)⁻¹ ≤
      (∑ u ∈ S, (u : ℝ)⁻¹) * (∑ a ∈ C, (a : ℝ)⁻¹) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    let f : ℕ → ℕ × ℕ := fun n =>
      ((n.factorization.filter (· ∈ d.primeFactors)).prod (· ^ ·),
       (n.factorization.filter (· ∉ d.primeFactors)).prod (· ^ ·))
    have hmul : ∀ n ∈ Finset.Icc 1 y, (f n).1 * (f n).2 = n := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
      exact (Finsupp.prod_filter_mul_prod_filter_not _ _ _).trans
        (Nat.prod_factorization_pow_eq_self hn0)
    have hmaps : ∀ n ∈ Finset.Icc 1 y, f n ∈ S ×ˢ C := by
      intro n hn
      obtain ⟨hn1, hny⟩ := mem_Icc.mp hn
      have hn0 : n ≠ 0 := by omega
      have hprod := hmul n hn
      have hu0 : (f n).1 ≠ 0 := fun h => hn0 (by rw [← hprod, h, zero_mul])
      have ha0 : (f n).2 ≠ 0 := fun h => hn0 (by rw [← hprod, h, mul_zero])
      have hufac : (f n).1.factorization = n.factorization.filter (· ∈ d.primeFactors) := by
        dsimp only [f]
        apply Nat.prod_pow_factorization_eq_self
        intro p hp
        rw [Finsupp.support_filter, mem_filter, Nat.support_factorization] at hp
        exact Nat.prime_of_mem_primeFactors hp.1
      have hafac : (f n).2.factorization = n.factorization.filter (· ∉ d.primeFactors) := by
        dsimp only [f]
        apply Nat.prod_pow_factorization_eq_self
        intro p hp
        rw [Finsupp.support_filter, mem_filter, Nat.support_factorization] at hp
        exact Nat.prime_of_mem_primeFactors hp.1
      have hupf : (f n).1.primeFactors ⊆ d.primeFactors := by
        intro p hp
        rw [← Nat.support_factorization, hufac, Finsupp.support_filter, mem_filter] at hp
        exact hp.2
      have hacop : (f n).2.Coprime d := by
        refine Nat.coprime_of_dvd fun p hp hpa hpd => ?_
        have hp1 : p ∈ (f n).2.primeFactors := hp.mem_primeFactors hpa ha0
        rw [← Nat.support_factorization, hafac, Finsupp.support_filter, mem_filter] at hp1
        exact hp1.2 (hp.mem_primeFactors hpd (by omega))
      have hule : (f n).1 ≤ y :=
        calc (f n).1 ≤ (f n).1 * (f n).2 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ha0)
          _ = n := hprod
          _ ≤ y := hny
      have hale : (f n).2 ≤ y :=
        calc (f n).2 ≤ (f n).1 * (f n).2 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hu0)
          _ = n := hprod
          _ ≤ y := hny
      exact mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hu0, hule⟩, hupf⟩,
         mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero ha0, hale⟩, hacop⟩⟩
    have hinj : Set.InjOn f (Finset.Icc 1 y : Set ℕ) := fun n1 hn1 n2 hn2 heq => by
      have h1 := hmul n1 hn1
      have h2 := hmul n2 hn2
      rw [heq] at h1
      exact h1.symm.trans h2
    calc
      ∑ n ∈ Finset.Icc 1 y, (n : ℝ)⁻¹ =
          ∑ n ∈ Finset.Icc 1 y, ((f n).1 : ℝ)⁻¹ * ((f n).2 : ℝ)⁻¹ := by
        apply sum_congr rfl; intro n hn
        rw [← mul_inv, ← Nat.cast_mul, hmul n hn]
      _ = ∑ ua ∈ (Finset.Icc 1 y).image f, (ua.1 : ℝ)⁻¹ * (ua.2 : ℝ)⁻¹ :=
        (Finset.sum_image (f := fun ua : ℕ × ℕ => (ua.1 : ℝ)⁻¹ * (ua.2 : ℝ)⁻¹) hinj).symm
      _ ≤ ∑ ua ∈ S ×ˢ C, (ua.1 : ℝ)⁻¹ * (ua.2 : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
  have hsmooth : ∑ u ∈ S, (u : ℝ)⁻¹ ≤ (d : ℝ) / (d.totient : ℝ) := by
    rw [totient_div_eq_prod d hd]
    let E : d.primeFactors → Finset ℕ := fun _ => Finset.range (y + 1)
    let g : ℕ → (p : d.primeFactors) → ℕ := fun u p => u.factorization p.1
    have hprod_eq : ∀ u ∈ S, ∏ p : d.primeFactors, (p.1 : ℕ) ^ (g u p) = u := by
      intro u hu
      obtain ⟨hIcc, hsub⟩ := mem_filter.mp hu
      have hu0 : u ≠ 0 := by have := (mem_Icc.mp hIcc).1; omega
      dsimp only [g]
      rw [Finset.prod_coe_sort d.primeFactors (fun p => p ^ (u.factorization p))]
      have h1 : ∏ p ∈ d.primeFactors, p ^ (u.factorization p) =
          ∏ p ∈ u.primeFactors, p ^ (u.factorization p) := by
        symm
        apply Finset.prod_subset hsub
        intro p _ hpu
        have hz : u.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        rw [hz, pow_zero]
      have h2 : ∏ p ∈ u.primeFactors, p ^ (u.factorization p) = u := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hu0
      exact h1.trans h2
    have hmaps : ∀ u ∈ S, g u ∈ Fintype.piFinset E := by
      intro u hu
      rw [Fintype.mem_piFinset]
      intro p
      have hIcc := (mem_filter.mp hu).1
      have hu0 : u ≠ 0 := by have := (mem_Icc.mp hIcc).1; omega
      exact mem_range.mpr (Nat.lt_succ_of_le ((factorization_le_self hu0).trans (mem_Icc.mp hIcc).2))
    have hinj : Set.InjOn g (S : Set ℕ) := fun u1 hu1 u2 hu2 heq => by
      have h1 := hprod_eq u1 hu1
      have h2 := hprod_eq u2 hu2
      rw [heq] at h1
      exact h1.symm.trans h2
    calc
      ∑ u ∈ S, (u : ℝ)⁻¹ =
          ∑ u ∈ S, ∏ p : d.primeFactors, ((p.1 : ℝ)⁻¹) ^ (g u p) := by
        apply sum_congr rfl; intro u hu
        have h1 := hprod_eq u hu
        conv_lhs => rw [← h1]
        push_cast
        rw [← Finset.prod_inv_distrib]
        apply prod_congr rfl; intro p _
        rw [inv_pow]
      _ = ∑ e ∈ S.image g, ∏ p : d.primeFactors, ((p.1 : ℝ)⁻¹) ^ (e p) :=
        (Finset.sum_image (f := fun e : (p : d.primeFactors) → ℕ =>
          ∏ p : d.primeFactors, ((p.1 : ℝ)⁻¹) ^ (e p)) hinj).symm
      _ ≤ ∑ e ∈ Fintype.piFinset E, ∏ p : d.primeFactors, ((p.1 : ℝ)⁻¹) ^ (e p) :=
        sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      _ = ∏ p : d.primeFactors, ∑ e ∈ Finset.range (y + 1), ((p.1 : ℝ)⁻¹) ^ e :=
        (Finset.prod_univ_sum E (fun p e => ((p.1 : ℝ)⁻¹) ^ e)).symm
      _ ≤ ∏ p : d.primeFactors, (1 - (p.1 : ℝ)⁻¹)⁻¹ := by
        apply Finset.prod_le_prod
        · intro p _; exact sum_nonneg fun _ _ => by positivity
        · intro p _
          exact geom_sum_inv_le p.1 y (Nat.prime_of_mem_primeFactors p.2).two_le
      _ = ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ :=
        Finset.prod_coe_sort d.primeFactors (fun p => (1 - (p : ℝ)⁻¹)⁻¹)
  calc
    Real.log ((y : ℝ) + 1) ≤ (harmonic y : ℝ) := by simpa using log_add_one_le_harmonic y
    _ = ∑ n ∈ Finset.Icc 1 y, (n : ℝ)⁻¹ := by simp [harmonic_eq_sum_Icc]
    _ ≤ (∑ u ∈ S, (u : ℝ)⁻¹) * (∑ a ∈ C, (a : ℝ)⁻¹) := hdecomp
    _ ≤ ((d : ℝ) / (d.totient : ℝ)) * (∑ a ∈ C, (a : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_right hsmooth (sum_nonneg fun _ _ => by positivity)

private lemma sq_fiber_le_prod (l y : ℕ) (_hl : Squarefree l)
    (h3 : ∀ p ∈ l.primeFactors, 3 ≤ p) :
    ∑ ab ∈ ((Finset.Icc 1 y) ×ˢ (Finset.Icc 1 y)).filter
        (fun ab => ∏ p ∈ (ab.1 * ab.2).primeFactors, p = l),
      ((ab.1 : ℝ) * (ab.2 : ℝ))⁻¹ ≤
      ∏ p ∈ l.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) := by
  let F := ((Finset.Icc 1 y) ×ˢ (Finset.Icc 1 y)).filter
    (fun ab => ∏ p ∈ (ab.1 * ab.2).primeFactors, p = l)
  let E0 : Finset (ℕ × ℕ) := ((Finset.range (y + 1)) ×ˢ (Finset.range (y + 1))).erase (0, 0)
  let E : l.primeFactors → Finset (ℕ × ℕ) := fun _ => E0
  let g : ℕ × ℕ → (p : l.primeFactors) → ℕ × ℕ :=
    fun ab p => (ab.1.factorization p.1, ab.2.factorization p.1)
  have hpf_eq : ∀ ab ∈ F, (ab.1 * ab.2).primeFactors = l.primeFactors := by
    intro ab hab
    have hrad := (mem_filter.mp hab).2
    rw [← hrad, Nat.primeFactors_prod_primeFactors]
  have hprod_ab : ∀ ab ∈ F,
      (∏ p : l.primeFactors, p.1 ^ (g ab p).1 = ab.1) ∧
      (∏ p : l.primeFactors, p.1 ^ (g ab p).2 = ab.2) := by
    intro ab hab
    have hI := mem_product.mp (mem_filter.mp hab).1
    have ha0 : ab.1 ≠ 0 := by have := (mem_Icc.mp hI.1).1; omega
    have hb0 : ab.2 ≠ 0 := by have := (mem_Icc.mp hI.2).1; omega
    have hpf := hpf_eq ab hab
    have hsub1 : ab.1.primeFactors ⊆ l.primeFactors := by
      rw [← hpf, Nat.primeFactors_mul ha0 hb0]; exact subset_union_left
    have hsub2 : ab.2.primeFactors ⊆ l.primeFactors := by
      rw [← hpf, Nat.primeFactors_mul ha0 hb0]; exact subset_union_right
    constructor
    · dsimp only [g]
      rw [Finset.prod_coe_sort l.primeFactors (fun p => p ^ (ab.1.factorization p))]
      have h1 : ∏ p ∈ l.primeFactors, p ^ (ab.1.factorization p) =
          ∏ p ∈ ab.1.primeFactors, p ^ (ab.1.factorization p) := by
        symm; apply Finset.prod_subset hsub1
        intro p _ hpa
        have hz : ab.1.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        rw [hz, pow_zero]
      have h2 : ∏ p ∈ ab.1.primeFactors, p ^ (ab.1.factorization p) = ab.1 := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self ha0
      exact h1.trans h2
    · dsimp only [g]
      rw [Finset.prod_coe_sort l.primeFactors (fun p => p ^ (ab.2.factorization p))]
      have h1 : ∏ p ∈ l.primeFactors, p ^ (ab.2.factorization p) =
          ∏ p ∈ ab.2.primeFactors, p ^ (ab.2.factorization p) := by
        symm; apply Finset.prod_subset hsub2
        intro p _ hpb
        have hz : ab.2.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        rw [hz, pow_zero]
      have h2 : ∏ p ∈ ab.2.primeFactors, p ^ (ab.2.factorization p) = ab.2 := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hb0
      exact h1.trans h2
  have hmaps : ∀ ab ∈ F, g ab ∈ Fintype.piFinset E := by
    intro ab hab
    rw [Fintype.mem_piFinset]
    intro p
    have hI := mem_product.mp (mem_filter.mp hab).1
    have ha0 : ab.1 ≠ 0 := by have := (mem_Icc.mp hI.1).1; omega
    have hb0 : ab.2 ≠ 0 := by have := (mem_Icc.mp hI.2).1; omega
    refine mem_erase.mpr ⟨?_, mem_product.mpr ⟨?_, ?_⟩⟩
    · intro hzero
      have h1 : ab.1.factorization p.1 = 0 := congrArg Prod.fst hzero
      have h2 : ab.2.factorization p.1 = 0 := congrArg Prod.snd hzero
      have hp_mem : p.1 ∈ (ab.1 * ab.2).primeFactors := (hpf_eq ab hab).symm ▸ p.2
      rw [← Nat.support_factorization, Finsupp.mem_support_iff,
        Nat.factorization_mul ha0 hb0, Finsupp.add_apply, h1, h2] at hp_mem
      exact hp_mem rfl
    · exact mem_range.mpr (Nat.lt_succ_of_le ((factorization_le_self ha0).trans (mem_Icc.mp hI.1).2))
    · exact mem_range.mpr (Nat.lt_succ_of_le ((factorization_le_self hb0).trans (mem_Icc.mp hI.2).2))
  have hinj : Set.InjOn g (F : Set (ℕ × ℕ)) := fun x hx y' hy' heq => by
    have hx1 := hprod_ab x hx
    have hy1 := hprod_ab y' hy'
    rw [heq] at hx1
    exact Prod.ext (hx1.1.symm.trans hy1.1) (hx1.2.symm.trans hy1.2)
  have hinner : ∀ p : l.primeFactors,
      ∑ e ∈ E0, ((p.1 : ℝ)⁻¹) ^ (e.1 + e.2) ≤ (2 : ℝ) / ((p.1 : ℝ) - 2) := by
    intro p
    have hp3 : 3 ≤ p.1 := h3 p.1 p.2
    have hp2 : 2 ≤ p.1 := by omega
    have hpR : (3 : ℝ) ≤ p.1 := by exact_mod_cast hp3
    have h00 : (0, 0) ∈ Finset.range (y + 1) ×ˢ Finset.range (y + 1) := by simp
    have hsum : ∑ e ∈ E0, ((p.1 : ℝ)⁻¹) ^ (e.1 + e.2) =
        (∑ e ∈ Finset.range (y + 1), ((p.1 : ℝ)⁻¹) ^ e) ^ 2 - 1 := by
      have h1 := Finset.add_sum_erase (Finset.range (y + 1) ×ˢ Finset.range (y + 1))
        (fun e => ((p.1 : ℝ)⁻¹) ^ (e.1 + e.2)) h00
      have h2 : ∑ e ∈ Finset.range (y + 1) ×ˢ Finset.range (y + 1), ((p.1 : ℝ)⁻¹) ^ (e.1 + e.2) =
          (∑ e ∈ Finset.range (y + 1), ((p.1 : ℝ)⁻¹) ^ e) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
        apply sum_congr rfl; intro e _; rw [pow_add]
      simp only [add_zero, pow_zero] at h1
      linarith
    rw [hsum]
    have hgs := geom_sum_inv_le p.1 y hp2
    have hgs0 : 0 ≤ ∑ e ∈ Finset.range (y + 1), ((p.1 : ℝ)⁻¹) ^ e :=
      sum_nonneg fun _ _ => by positivity
    have hsq : (∑ e ∈ Finset.range (y + 1), ((p.1 : ℝ)⁻¹) ^ e) ^ 2 ≤
        ((1 - (p.1 : ℝ)⁻¹)⁻¹) ^ 2 := pow_le_pow_left₀ hgs0 hgs 2
    have halg : ((1 - (p.1 : ℝ)⁻¹)⁻¹) ^ 2 - 1 ≤ (2 : ℝ) / ((p.1 : ℝ) - 2) := by
      have hp0 : (p.1 : ℝ) ≠ 0 := by linarith
      have hp1 : (p.1 : ℝ) - 1 ≠ 0 := by linarith
      have hp2' : (p.1 : ℝ) - 2 > 0 := by linarith
      have hinv : (1 - (p.1 : ℝ)⁻¹)⁻¹ = (p.1 : ℝ) / ((p.1 : ℝ) - 1) := by
        field_simp
      rw [hinv]
      rw [div_pow, sub_le_iff_le_add]
      have hden1 : (0 : ℝ) < ((p.1 : ℝ) - 1) ^ 2 := by positivity
      rw [div_le_iff₀ hden1]
      have hden2 : (0 : ℝ) < (p.1 : ℝ) - 2 := hp2'
      rw [← mul_le_mul_iff_of_pos_right hden2]
      have hcancel : (2 / ((p.1 : ℝ) - 2) + 1) * ((p.1 : ℝ) - 1) ^ 2 * ((p.1 : ℝ) - 2) =
          (2 + ((p.1 : ℝ) - 2)) * ((p.1 : ℝ) - 1) ^ 2 := by
        field_simp
      rw [hcancel]
      nlinarith
    linarith
  calc
    ∑ ab ∈ F, ((ab.1 : ℝ) * (ab.2 : ℝ))⁻¹ =
        ∑ ab ∈ F, ∏ p : l.primeFactors, ((p.1 : ℝ)⁻¹) ^ ((g ab p).1 + (g ab p).2) := by
      apply sum_congr rfl; intro ab hab
      obtain ⟨h1, h2⟩ := hprod_ab ab hab
      rw [← h1, ← h2]
      push_cast
      rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
      apply prod_congr rfl; intro p _
      rw [← pow_add, inv_pow]
    _ = ∑ e ∈ F.image g, ∏ p : l.primeFactors, ((p.1 : ℝ)⁻¹) ^ ((e p).1 + (e p).2) :=
      (Finset.sum_image (f := fun e : (p : l.primeFactors) → ℕ × ℕ =>
        ∏ p : l.primeFactors, ((p.1 : ℝ)⁻¹) ^ ((e p).1 + (e p).2)) hinj).symm
    _ ≤ ∑ e ∈ Fintype.piFinset E, ∏ p : l.primeFactors, ((p.1 : ℝ)⁻¹) ^ ((e p).1 + (e p).2) :=
      sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
        (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    _ = ∏ p : l.primeFactors, ∑ e ∈ E0, ((p.1 : ℝ)⁻¹) ^ (e.1 + e.2) :=
      (Finset.prod_univ_sum E (fun p e => ((p.1 : ℝ)⁻¹) ^ (e.1 + e.2))).symm
    _ ≤ ∏ p : l.primeFactors, (2 : ℝ) / ((p.1 : ℝ) - 2) := by
      apply Finset.prod_le_prod
      · intro p _; exact sum_nonneg fun _ _ => by positivity
      · intro p _; exact hinner p
    _ = ∏ p ∈ l.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) :=
      Finset.prod_coe_sort l.primeFactors (fun p => (2 : ℝ) / ((p : ℝ) - 2))

private lemma selbergTerms_goldbach_coprime (N d z : ℕ) (hz : 1 ≤ z) (hd_even : Even d)
    {l : ℕ} (hl : Squarefree l) (hcop : l.Coprime d) :
    (goldbachSieve N d z hz hd_even).toBoundingSieve.selbergTerms l =
      ∏ p ∈ l.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) := by
  let s := goldbachSieve N d z hz hd_even
  rw [BoundingSieve.selbergTerms_apply]
  have hnu : s.nu l = ∏ p ∈ l.primeFactors, s.nu p := by
    rw [← s.nu_mult.map_prod_of_subset_primeFactors _ _ subset_rfl,
      Nat.prod_primeFactors_of_squarefree hl]
  rw [hnu, ← Finset.prod_mul_distrib]
  apply prod_congr rfl; intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpdvd := Nat.dvd_of_mem_primeFactors hp
  have hnotdvd : ¬ p ∣ d := fun h => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd hpdvd h)
  change nuGoldbach d p * (1 - nuGoldbach d p)⁻¹ = (2 : ℝ) / ((p : ℝ) - 2)
  rw [nuGoldbach_apply, omegaD_prime_not_dvd hpr hnotdvd]
  have hp2 : p ≠ 2 := by rintro rfl; exact hnotdvd (even_iff_two_dvd.mp hd_even)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp2' : (p : ℝ) - 2 ≠ 0 := by linarith
  norm_num
  field_simp

private lemma goldbachSieve_boundingSum_lower (N d z : ℕ) (hz : 1 ≤ z)
    (hd1 : 1 ≤ d) (hd_even : Even d) :
    ((d.totient : ℝ) / (d : ℝ)) ^ 2 * (Real.log ((Nat.sqrt z : ℝ) + 1)) ^ 2 ≤
      selbergBoundingSum (goldbachSieve N d z hz hd_even) := by
  let s := goldbachSieve N d z hz hd_even
  let y := Nat.sqrt z
  let C := (Finset.Icc 1 y).filter (fun a => a.Coprime d)
  let L := ((Finset.Icc 1 z).filter Squarefree).filter (fun l => l.Coprime d)
  have hL_sub : L ⊆ s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ^ 2 ≤ s.level) := by
    intro l hl
    obtain ⟨hl1, _⟩ := mem_filter.mp hl
    obtain ⟨hIcc, hsq⟩ := mem_filter.mp hl1
    obtain ⟨hlpos, hlz⟩ := mem_Icc.mp hIcc
    refine mem_filter.mpr ⟨mem_divisors.mpr ⟨?_, primorial_ne_zero z⟩, ?_⟩
    · rw [← Nat.prod_primeFactors_of_squarefree hsq, show s.prodPrimes = primorial z from rfl,
        primorial_eq_prod_primesLE]
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hlz,
        Nat.prime_of_mem_primeFactors hp⟩
    · change (l : ℝ) ^ 2 ≤ (z : ℝ) ^ 2
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlz) 2
  have hmaps : ∀ ab ∈ C ×ˢ C, ∏ p ∈ (ab.1 * ab.2).primeFactors, p ∈ L := by
    intro ab hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨haI, hacop⟩ := mem_filter.mp ha
    obtain ⟨hbI, hbcop⟩ := mem_filter.mp hb
    have ha1 := (mem_Icc.mp haI).1
    have hay := (mem_Icc.mp haI).2
    have hb1 := (mem_Icc.mp hbI).1
    have hby := (mem_Icc.mp hbI).2
    have hprod_pos : 0 < ab.1 * ab.2 := Nat.mul_pos ha1 hb1
    have hrad_dvd : ∏ p ∈ (ab.1 * ab.2).primeFactors, p ∣ ab.1 * ab.2 :=
      Nat.prod_primeFactors_dvd _
    have hrad_pos : 0 < ∏ p ∈ (ab.1 * ab.2).primeFactors, p :=
      Nat.pos_of_dvd_of_pos hrad_dvd hprod_pos
    have hrad_le : ∏ p ∈ (ab.1 * ab.2).primeFactors, p ≤ z := by
      calc ∏ p ∈ (ab.1 * ab.2).primeFactors, p ≤ ab.1 * ab.2 := Nat.le_of_dvd hprod_pos hrad_dvd
        _ ≤ y * y := Nat.mul_le_mul hay hby
        _ ≤ z := Nat.sqrt_le z
    have hrad_sq : Squarefree (∏ p ∈ (ab.1 * ab.2).primeFactors, p) :=
      prodDistinctPrimes_squarefree _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    have hrad_cop : (∏ p ∈ (ab.1 * ab.2).primeFactors, p).Coprime d :=
      (hacop.mul_left hbcop).coprime_dvd_left hrad_dvd
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hrad_pos, hrad_le⟩, hrad_sq⟩, hrad_cop⟩
  have hsum_C : (∑ a ∈ C, (a : ℝ)⁻¹) ^ 2 ≤ selbergBoundingSum s := by
    calc
      (∑ a ∈ C, (a : ℝ)⁻¹) ^ 2 = ∑ ab ∈ C ×ˢ C, ((ab.1 : ℝ) * (ab.2 : ℝ))⁻¹ := by
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
        apply sum_congr rfl; intro ab _; rw [mul_inv]
      _ = ∑ l ∈ L, ∑ ab ∈ (C ×ˢ C).filter (fun ab => ∏ p ∈ (ab.1 * ab.2).primeFactors, p = l),
            ((ab.1 : ℝ) * (ab.2 : ℝ))⁻¹ := (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ l ∈ L, s.toBoundingSieve.selbergTerms l := by
        apply sum_le_sum; intro l hl
        have hsq := (mem_filter.mp (mem_filter.mp hl).1).2
        have hcop := (mem_filter.mp hl).2
        have h3 : ∀ p ∈ l.primeFactors, 3 ≤ p := by
          intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hnotdvd : ¬ p ∣ d := fun h =>
            hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
          have hp2 : p ≠ 2 := by rintro rfl; exact hnotdvd (even_iff_two_dvd.mp hd_even)
          have := hpr.two_le; omega
        rw [selbergTerms_goldbach_coprime N d z hz hd_even hsq hcop]
        refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans
          (sq_fiber_le_prod l y hsq h3)
        intro ab hab
        obtain ⟨hCC, hrad⟩ := mem_filter.mp hab
        obtain ⟨ha, hb⟩ := mem_product.mp hCC
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp hb).1⟩, hrad⟩
      _ ≤ ∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ^ 2 ≤ s.level),
            s.toBoundingSieve.selbergTerms l := by
        apply sum_le_sum_of_subset_of_nonneg hL_sub
        intro l hl _
        exact le_of_lt (BoundingSieve.selbergTerms_pos (dvd_of_mem_divisors (mem_filter.mp hl).1))
      _ = selbergBoundingSum s := by
        dsimp only [selbergBoundingSum]; rw [← sum_filter]
  have hlog : Real.log ((y : ℝ) + 1) ≤ ((d : ℝ) / (d.totient : ℝ)) * ∑ a ∈ C, (a : ℝ)⁻¹ :=
    coprime_harmonic_lower d y hd1
  have hlog0 : 0 ≤ Real.log ((y : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) y])
  have hrat0 : 0 < (d.totient : ℝ) / (d : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hd1) (by exact_mod_cast hd1)
  have hmul : ((d.totient : ℝ) / (d : ℝ)) * Real.log ((y : ℝ) + 1) ≤ ∑ a ∈ C, (a : ℝ)⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hlog hrat0.le
    have hc : ((d.totient : ℝ) / (d : ℝ)) * ((d : ℝ) / (d.totient : ℝ)) = 1 := by
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hφ0 : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd1).ne'
      field_simp
    rw [← mul_assoc, hc, one_mul] at h1
    exact h1
  calc
    ((d.totient : ℝ) / (d : ℝ)) ^ 2 * (Real.log ((y : ℝ) + 1)) ^ 2 =
        (((d.totient : ℝ) / (d : ℝ)) * Real.log ((y : ℝ) + 1)) ^ 2 := by ring
    _ ≤ (∑ a ∈ C, (a : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hrat0.le hlog0) hmul 2
    _ ≤ selbergBoundingSum s := hsum_C

/-!
Part 4: Shifted-prime upper bound `r_-(d)`
-/

private lemma shifted_prime_bound (N d : ℕ) (hN : 2 ^ 24 ≤ N) (hd1 : 1 ≤ d) (hd_even : Even d) :
    (((Finset.Icc 1 N).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ) ≤
      648 * ((d : ℝ) / (d.totient : ℝ)) ^ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  have hNR : (2 ^ 24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) < (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  let z : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / 6)⌋₊
  have hz_ge16 : 16 ≤ z := by
    apply Nat.le_floor
    have h16 : (16 : ℝ) = ((2 : ℝ) ^ (24 : ℝ)) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [show ((16 : ℕ) : ℝ) = 16 by norm_num, h16]
    exact Real.rpow_le_rpow (by positivity) (by norm_num at hNR ⊢; linarith) (by norm_num)
  have hz1 : 1 ≤ z := by omega
  have hz_le : (z : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Nat.floor_le (by positivity)
  have hz_lt : (N : ℝ) ^ ((1 : ℝ) / 6) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
  let s := goldbachSieve N d z hz1 hd_even
  let T := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ (p + d).Prime)
  let S := s.support.filter (fun m => Coprime s.prodPrimes m)
  have hS_eq : (S.card : ℝ) = s.toBoundingSieve.siftedSum := by
    simp only [BoundingSieve.siftedSum, S, s, goldbachSieve, ← sum_filter, sum_const, nsmul_eq_mul,
      mul_one]
  have hT_le : T.card ≤ z + S.card := by
    have hsplit : T = T.filter (· ≤ z) ∪ T.filter (fun p => ¬ p ≤ z) := by
      ext p; simp only [mem_union, mem_filter]; tauto
    rw [hsplit]
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · calc
        (T.filter (· ≤ z)).card ≤ (Finset.Icc 1 z).card := by
          apply card_le_card; intro p hp
          obtain ⟨hpT, hpz⟩ := mem_filter.mp hp
          exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hpT).1).1, hpz⟩
        _ = z := by simp
    · have himg : (T.filter (fun p => ¬ p ≤ z)).image (fun p => p * (p + d)) ⊆ S := by
        intro m hm
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
        obtain ⟨hpT, hpz⟩ := mem_filter.mp hp
        obtain ⟨hpI, hpp, hppd⟩ := mem_filter.mp hpT
        refine mem_filter.mpr ⟨mem_image.mpr ⟨p, hpI, rfl⟩, ?_⟩
        refine Nat.coprime_of_dvd fun q hq hqP hqm => ?_
        have hqz : q ≤ z := by
          have : q ∈ (primorial z).primeFactors := hq.mem_primeFactors hqP (primorial_ne_zero z)
          rw [primeFactors_primorial] at this
          exact (Nat.mem_primesLE.mp this).1
        rcases hq.dvd_mul.mp hqm with hqp | hqpd
        · have := (Nat.prime_dvd_prime_iff_eq hq hpp).mp hqp; omega
        · have := (Nat.prime_dvd_prime_iff_eq hq hppd).mp hqpd; omega
      calc
        (T.filter (fun p => ¬ p ≤ z)).card =
            ((T.filter (fun p => ¬ p ≤ z)).image (fun p => p * (p + d))).card :=
          (Finset.card_image_of_injective _ (mul_add_strictMono d).injective).symm
        _ ≤ S.card := card_le_card himg
  have hT_real : (T.card : ℝ) ≤ (z : ℝ) + (N : ℝ) / selbergBoundingSum s + (z : ℝ) ^ 4 := by
    have h1 : (T.card : ℝ) ≤ (z : ℝ) + (S.card : ℝ) := by exact_mod_cast hT_le
    rw [hS_eq] at h1
    have h2 := siftedSum_le_selberg s
    have h3 := goldbachSieve_err_le N d z hz1 hd_even
    change s.toBoundingSieve.siftedSum ≤ (N : ℝ) / selbergBoundingSum s + _ at h2
    linarith
  -- Lower bound log (sqrt z + 1) >= (1/24) * log N
  have hlog_y : (1 / 24 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((Nat.sqrt z : ℝ) + 1) := by
    have hN12 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 12) := by
      have h4 : (4 : ℝ) = ((2 : ℝ) ^ (24 : ℝ)) ^ ((1 : ℝ) / 12) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have hle : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 12) := by
        rw [h4]
        exact Real.rpow_le_rpow (by positivity) (by norm_num at hNR ⊢; linarith) (by norm_num)
      linarith
    have hz_gt : (N : ℝ) ^ ((1 : ℝ) / 12) < (z : ℝ) := by
      have h2z : (N : ℝ) ^ ((1 : ℝ) / 6) < 2 * (z : ℝ) := by
        have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
        linarith
      have hpow : (N : ℝ) ^ ((1 : ℝ) / 12) * (N : ℝ) ^ ((1 : ℝ) / 12) = (N : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_add hNpos]; norm_num
      nlinarith [show (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 12) by positivity]
    have hysq : (z : ℝ) < ((Nat.sqrt z : ℝ) + 1) ^ 2 := by
      have hnat : z < (Nat.sqrt z + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt z
      exact_mod_cast hnat
    have hy_gt : (N : ℝ) ^ ((1 : ℝ) / 24) < (Nat.sqrt z : ℝ) + 1 := by
      have hsq1 : ((N : ℝ) ^ ((1 : ℝ) / 24)) ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 12) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      nlinarith [show (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 24) by positivity,
        show (0 : ℝ) < (Nat.sqrt z : ℝ) + 1 by positivity]
    calc
      (1 / 24 : ℝ) * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ ((1 : ℝ) / 24)) := by
        rw [Real.log_rpow hNpos]
      _ ≤ Real.log ((Nat.sqrt z : ℝ) + 1) :=
        Real.log_le_log (by positivity) hy_gt.le
  -- Bound main term
  have hmain : (N : ℝ) / selbergBoundingSum s ≤
      576 * ((d : ℝ) / (d.totient : ℝ)) ^ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hφ_pos : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd1
    have hden : ((d.totient : ℝ) / (d : ℝ)) ^ 2 * ((1 / 24 : ℝ) * Real.log (N : ℝ)) ^ 2 ≤
        selbergBoundingSum s := by
      calc
        ((d.totient : ℝ) / (d : ℝ)) ^ 2 * ((1 / 24 : ℝ) * Real.log (N : ℝ)) ^ 2 ≤
            ((d.totient : ℝ) / (d : ℝ)) ^ 2 * (Real.log ((Nat.sqrt z : ℝ) + 1)) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact pow_le_pow_left₀ (by positivity) hlog_y 2
        _ ≤ selbergBoundingSum s := goldbachSieve_boundingSum_lower N d z hz1 hd1 hd_even
    have hden_pos : 0 < ((d.totient : ℝ) / (d : ℝ)) ^ 2 * ((1 / 24 : ℝ) * Real.log (N : ℝ)) ^ 2 := by
      positivity
    calc
      (N : ℝ) / selbergBoundingSum s ≤
          (N : ℝ) / (((d.totient : ℝ) / (d : ℝ)) ^ 2 * ((1 / 24 : ℝ) * Real.log (N : ℝ)) ^ 2) :=
        div_le_div_of_nonneg_left hNpos.le hden_pos hden
      _ = 576 * ((d : ℝ) / (d.totient : ℝ)) ^ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
        field_simp; ring
  -- Bound error term z + z^4 <= 72 * (d / phi(d))^2 * N / (log N)^2
  have herr : (z : ℝ) + (z : ℝ) ^ 4 ≤
      72 * ((d : ℝ) / (d.totient : ℝ)) ^ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hz1R : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    have hz_le_z4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := by nlinarith [sq_nonneg ((z : ℝ) - 1)]
    have hz4_le : (z : ℝ) ^ 4 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
      calc (z : ℝ) ^ 4 ≤ ((N : ℝ) ^ ((1 : ℝ) / 6)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hz_le 4
        _ = (N : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have hlog_le : Real.log (N : ℝ) ≤ 6 * (N : ℝ) ^ ((1 : ℝ) / 6) := by
      have h1 : Real.log ((N : ℝ) ^ ((1 : ℝ) / 6)) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_rpow hNpos] at h1
      linarith
    have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ 36 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
      calc (Real.log (N : ℝ)) ^ 2 ≤ (6 * (N : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 :=
            pow_le_pow_left₀ hlogN_pos.le hlog_le 2
        _ = 36 * ((N : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 := by ring
        _ = 36 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have hN23 : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ 36 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlogN_pos)]
      calc (N : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (N : ℝ)) ^ 2 ≤
            (N : ℝ) ^ ((2 : ℝ) / 3) * (36 * (N : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ = 36 * ((N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = 36 * (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    have hrat_ge : (1 : ℝ) ≤ ((d : ℝ) / (d.totient : ℝ)) ^ 2 := by
      have hφ_le : (d.totient : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
      have hφ_pos : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
      have h1 : (1 : ℝ) ≤ (d : ℝ) / (d.totient : ℝ) := (one_le_div hφ_pos).mpr hφ_le
      nlinarith
    have h72 : 72 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
        72 * ((d : ℝ) / (d.totient : ℝ)) ^ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    have h2N : 2 * (36 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        72 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    linarith
  have hsum_eq : 576 * ((d : ℝ) / (d.totient : ℝ)) ^ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
      72 * ((d : ℝ) / (d.totient : ℝ)) ^ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 =
      648 * ((d : ℝ) / (d.totient : ℝ)) ^ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  linarith

/-!
Part 5: Fourth moment of `d / φ(d)`
-/

private lemma sum_inv_sq_primesLE_le_one (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
  have hsub : Nat.primesLE N ⊆ Finset.Icc 2 N := fun p hp => by
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨hpr.two_le, hle⟩
  have htele_eq : ∀ M : ℕ, 2 ≤ M →
      ∑ n ∈ Finset.Icc 2 M, ((n : ℝ) - 1)⁻¹ - ∑ n ∈ Finset.Icc 2 M, (n : ℝ)⁻¹ =
        1 - (M : ℝ)⁻¹ := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ k hk ihk =>
      have hI : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hn : k + 1 ∉ Finset.Icc 2 k := by simp
      rw [hI, Finset.sum_insert hn, Finset.sum_insert hn]
      push_cast
      rw [add_sub_cancel_right]
      linarith
  have htele : ∀ M : ℕ, ∑ n ∈ Finset.Icc 2 M, ((n : ℝ) - 1)⁻¹ - ∑ n ∈ Finset.Icc 2 M, (n : ℝ)⁻¹ ≤ 1 := by
    intro M
    by_cases hM : 2 ≤ M
    · rw [htele_eq M hM]
      have hpos : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < M))
      linarith
    · have hempty : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty]; simp
  calc
    ∑ p ∈ Nat.primesLE N, ((p : ℝ) ^ 2)⁻¹ ≤
        ∑ n ∈ Finset.Icc 2 N, ((n : ℝ) ^ 2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ n ∈ Finset.Icc 2 N, (((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹) := by
      apply sum_le_sum; intro n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
      have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have h2 : (0 : ℝ) < (n : ℝ) := by linarith
      have hdiff : ((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹ = (((n : ℝ) - 1) * (n : ℝ))⁻¹ := by
        field_simp; ring
      rw [hdiff]
      apply inv_anti₀ (by positivity)
      nlinarith
    _ = ∑ n ∈ Finset.Icc 2 N, ((n : ℝ) - 1)⁻¹ - ∑ n ∈ Finset.Icc 2 N, (n : ℝ)⁻¹ :=
      Finset.sum_sub_distrib _ _
    _ ≤ 1 := htele N

private lemma sum_div_totient_pow_four_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, ((d : ℝ) / (d.totient : ℝ)) ^ 4 ≤ Real.exp 30 * (N : ℝ) := by
  let Sq := (Finset.Icc 1 N).filter Squarefree
  have hd_bound : ∀ d ∈ Finset.Icc 1 N,
      ((d : ℝ) / (d.totient : ℝ)) ^ 4 ≤
        ∑ k ∈ Sq, if k ∣ d then (30 : ℝ) ^ k.primeFactors.card / (k : ℝ) else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdN : d ≤ N := (mem_Icc.mp hd).2
    rw [totient_div_eq_prod d hd1, ← Finset.prod_pow]
    have hprod : ∏ p ∈ d.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) ^ 4 ≤
        ∏ p ∈ d.primeFactors, (1 + 30 / (p : ℝ)) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have h1 : 0 < 1 - (p : ℝ)⁻¹ := by
          rw [sub_pos, inv_lt_one_iff₀]; right; linarith
        positivity
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hinv : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by field_simp
        rw [hinv]
        have h1 : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 2 / (p : ℝ) := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
          have : (1 + 2 / (p : ℝ)) * ((p : ℝ) - 1) = (p : ℝ) + 1 - 2 / (p : ℝ) := by
            field_simp; ring
          rw [this]
          have : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith
        have h2 : (1 + 2 / (p : ℝ)) ^ 4 ≤ 1 + 30 / (p : ℝ) := by
          have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
          rw [← mul_le_mul_iff_of_pos_right (pow_pos hp0 4)]
          have hlhs : (1 + 2 / (p : ℝ)) ^ 4 * (p : ℝ) ^ 4 = ((p : ℝ) + 2) ^ 4 := by
            rw [← mul_pow]; field_simp
          have hrhs : (1 + 30 / (p : ℝ)) * (p : ℝ) ^ 4 = (p : ℝ) ^ 4 + 30 * (p : ℝ) ^ 3 := by
            field_simp
          rw [hlhs, hrhs]
          nlinarith [sq_nonneg ((p : ℝ) - 2)]
        exact (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h1 4).trans h2
    refine hprod.trans ?_
    rw [Finset.prod_one_add]
    let g : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
    have hmaps : ∀ S ∈ d.primeFactors.powerset, g S ∈ Sq.filter (· ∣ d) := by
      intro S hS
      have hsub : S ⊆ d.primeFactors := mem_powerset.mp hS
      have hpr : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
      have hsq : Squarefree (g S) := prodDistinctPrimes_squarefree S hpr
      have hdvd : g S ∣ d := (Finset.prod_dvd_prod_of_subset S d.primeFactors id hsub).trans
        (Nat.prod_primeFactors_dvd d)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero hsq.ne_zero, (Nat.le_of_dvd hd1 hdvd).trans hdN⟩, hsq⟩, hdvd⟩
    have hinj : Set.InjOn g (d.primeFactors.powerset : Set (Finset ℕ)) := by
      intro S1 hS1 S2 hS2 heq
      have hpr1 : ∀ p ∈ S1, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hS1 hp)
      have hpr2 : ∀ p ∈ S2, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hS2 hp)
      dsimp only [g] at heq
      rw [← Nat.primeFactors_prod hpr1, ← Nat.primeFactors_prod hpr2, heq]
    calc
      ∑ S ∈ d.primeFactors.powerset, ∏ p ∈ S, (30 / (p : ℝ)) =
          ∑ S ∈ d.primeFactors.powerset, (30 : ℝ) ^ (g S).primeFactors.card / ((g S : ℕ) : ℝ) := by
        apply sum_congr rfl; intro S hS
        have hpr : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hS hp)
        rw [Nat.primeFactors_prod hpr, Finset.prod_div_distrib, Finset.prod_const]
        simp [g]
      _ = ∑ k ∈ d.primeFactors.powerset.image g, (30 : ℝ) ^ k.primeFactors.card / (k : ℝ) :=
        (Finset.sum_image (f := fun k : ℕ => (30 : ℝ) ^ k.primeFactors.card / (k : ℝ)) hinj).symm
      _ ≤ ∑ k ∈ Sq.filter (· ∣ d), (30 : ℝ) ^ k.primeFactors.card / (k : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
      _ = ∑ k ∈ Sq, if k ∣ d then (30 : ℝ) ^ k.primeFactors.card / (k : ℝ) else 0 := by
        rw [sum_filter]
  have hsq_sum : ∑ k ∈ Sq, (30 : ℝ) ^ k.primeFactors.card / ((k : ℝ) ^ 2) ≤ Real.exp 30 := by
    let g : ℕ → Finset ℕ := fun k => k.primeFactors
    have hmaps : ∀ k ∈ Sq, g k ∈ (Nat.primesLE N).powerset := by
      intro k hk
      obtain ⟨hIcc, _⟩ := mem_filter.mp hk
      rw [mem_powerset]
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hIcc).2,
        Nat.prime_of_mem_primeFactors hp⟩
    have hinj : Set.InjOn g (Sq : Set ℕ) := fun k1 hk1 k2 hk2 heq => by
      have h1 := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hk1).2
      have h2 := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hk2).2
      rw [← h1, ← h2]; exact congrArg (fun S => ∏ p ∈ S, p) heq
    calc
      ∑ k ∈ Sq, (30 : ℝ) ^ k.primeFactors.card / ((k : ℝ) ^ 2) =
          ∑ k ∈ Sq, ∏ p ∈ g k, (30 / ((p : ℝ) ^ 2)) := by
        apply sum_congr rfl; intro k hk
        have hsq := (mem_filter.mp hk).2
        dsimp only [g]
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow]
        have hk_eq : (∏ p ∈ k.primeFactors, (p : ℝ)) = (k : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
        rw [hk_eq]
      _ = ∑ S ∈ Sq.image g, ∏ p ∈ S, (30 / ((p : ℝ) ^ 2)) :=
        (Finset.sum_image (f := fun S : Finset ℕ => ∏ p ∈ S, (30 / ((p : ℝ) ^ 2))) hinj).symm
      _ ≤ ∑ S ∈ (Nat.primesLE N).powerset, ∏ p ∈ S, (30 / ((p : ℝ) ^ 2)) :=
        sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      _ = ∏ p ∈ Nat.primesLE N, (1 + 30 / ((p : ℝ) ^ 2)) := (Finset.prod_one_add _).symm
      _ ≤ ∏ p ∈ Nat.primesLE N, Real.exp (30 / ((p : ℝ) ^ 2)) := by
        apply Finset.prod_le_prod
        · intro _ _; positivity
        · intro p _; linarith [Real.add_one_le_exp (30 / ((p : ℝ) ^ 2))]
      _ = Real.exp (∑ p ∈ Nat.primesLE N, 30 / ((p : ℝ) ^ 2)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 30 := by
        apply Real.exp_le_exp.mpr
        have h1 : ∑ p ∈ Nat.primesLE N, 30 / ((p : ℝ) ^ 2) =
            30 * ∑ p ∈ Nat.primesLE N, ((p : ℝ) ^ 2)⁻¹ := by
          rw [mul_sum]; apply sum_congr rfl; intro p _; rw [div_eq_mul_inv]
        rw [h1]
        linarith [sum_inv_sq_primesLE_le_one N]
  calc
    ∑ d ∈ Finset.Icc 1 N, ((d : ℝ) / (d.totient : ℝ)) ^ 4 ≤
        ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Sq,
          if k ∣ d then (30 : ℝ) ^ k.primeFactors.card / (k : ℝ) else 0 :=
      sum_le_sum hd_bound
    _ = ∑ k ∈ Sq, ∑ d ∈ Finset.Icc 1 N,
          if k ∣ d then (30 : ℝ) ^ k.primeFactors.card / (k : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ k ∈ Sq, ((N : ℝ) / (k : ℝ)) * ((30 : ℝ) ^ k.primeFactors.card / (k : ℝ)) := by
      apply sum_le_sum; intro k hk
      have hk1 : 1 ≤ k := (mem_Icc.mp (mem_filter.mp hk).1).1
      rw [← sum_filter, Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcard : ((Finset.Icc 1 N).filter (k ∣ ·)).card ≤ N / k := by
        have hsub : (Finset.Icc 1 N).filter (k ∣ ·) ⊆ (Finset.Icc 1 (N / k)).image (· * k) := by
          intro d hd
          obtain ⟨hIcc, hdvd⟩ := mem_filter.mp hd
          refine mem_image.mpr ⟨d / k, mem_Icc.mpr ⟨?_, Nat.div_le_div_right (mem_Icc.mp hIcc).2⟩,
            Nat.div_mul_cancel hdvd⟩
          exact Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hIcc).1 hdvd) hk1
        exact (card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
      have hdiv : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
        rw [← Nat.floor_div_eq_div (K := ℝ)]; exact Nat.floor_le (by positivity)
      exact (Nat.cast_le.mpr hcard).trans hdiv
    _ = (N : ℝ) * ∑ k ∈ Sq, (30 : ℝ) ^ k.primeFactors.card / ((k : ℝ) ^ 2) := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    _ ≤ (N : ℝ) * Real.exp 30 := mul_le_mul_of_nonneg_left hsq_sum (by positivity)
    _ = Real.exp 30 * (N : ℝ) := mul_comm _ _

/-!
Part 6: Positive Goldbach density via Cauchy-Schwarz
-/

private lemma card_quadruples_eq (P : Finset ℕ) (hodd : ∀ p ∈ P, p.Prime ∧ 2 < p) (N : ℕ)
    (hPN : ∀ p ∈ P, p ≤ N) :
    ∑ n ∈ (Finset.Icc 0 (2 * N)).filter OMA.S_mo_421186_c3.IsEvenGoldbach,
        (((P ×ˢ P).filter (fun pq => pq.1 + pq.2 = n)).card : ℝ) ^ 2 =
      (P.card : ℝ) ^ 2 +
        2 * ∑ d ∈ (Finset.Icc 1 N).filter Even,
          (((P.filter (fun p => p + d ∈ P)).card : ℝ) ^ 2) := by
  let G := (Finset.Icc 0 (2 * N)).filter OMA.S_mo_421186_c3.IsEvenGoldbach
  let Q := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  have hQ_lhs : (Q.card : ℝ) =
      ∑ n ∈ G, (((P ×ˢ P).filter (fun pq => pq.1 + pq.2 = n)).card : ℝ) ^ 2 := by
    have hmaps : ∀ q ∈ Q, q.1.1 + q.1.2 ∈ G := by
      intro q hq
      obtain ⟨hmem, _⟩ := mem_filter.mp hq
      have h1 := mem_product.mp (mem_product.mp hmem).1
      have hp1 := hodd q.1.1 h1.1
      have hp2 := hodd q.1.2 h1.2
      have ho1 : Odd q.1.1 := hp1.1.odd_of_ne_two (by omega)
      have ho2 : Odd q.1.2 := hp2.1.odd_of_ne_two (by omega)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, by have := hPN _ h1.1; have := hPN _ h1.2; omega⟩,
        ⟨ho1.add_odd ho2, q.1.1, q.1.2, hp1.1, hp2.1, rfl⟩⟩
    have hfib : Q.card = ∑ n ∈ G, (Q.filter (fun q => q.1.1 + q.1.2 = n)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have hfeq : ∀ n ∈ G, (Q.filter (fun q => q.1.1 + q.1.2 = n)).card =
        ((P ×ˢ P).filter (fun pq => pq.1 + pq.2 = n)).card ^ 2 := by
      intro n _
      rw [sq, ← Finset.card_product]
      congr 1; ext q
      simp only [Q, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hn⟩; exact ⟨⟨h1, hn⟩, ⟨h2, heq.symm.trans hn⟩⟩
      · rintro ⟨⟨h1, hn1⟩, ⟨h2, hn2⟩⟩; exact ⟨⟨⟨h1, h2⟩, hn1.trans hn2.symm⟩, hn1⟩
    rw [hfib, Nat.cast_sum]
    apply sum_congr rfl; intro n hn
    rw [hfeq n hn]; push_cast; rfl
  let Qeq := Q.filter (fun q => q.1.1 = q.2.1)
  let Qlt := Q.filter (fun q => q.1.1 < q.2.1)
  let Qgt := Q.filter (fun q => q.2.1 < q.1.1)
  have hQ_part : Q.card = Qeq.card + Qlt.card + Qgt.card := by
    have hunion : Q = Qeq ∪ (Qlt ∪ Qgt) := by
      ext q
      simp only [Qeq, Qlt, Qgt, mem_union, mem_filter]
      constructor
      · intro hq
        rcases lt_trichotomy q.1.1 q.2.1 with h | h | h
        · exact Or.inr (Or.inl ⟨hq, h⟩)
        · exact Or.inl ⟨hq, h⟩
        · exact Or.inr (Or.inr ⟨hq, h⟩)
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    have hd1 : Disjoint Qeq (Qlt ∪ Qgt) := Finset.disjoint_left.mpr fun q h1 h2 => by
      have he := (mem_filter.mp h1).2
      rcases mem_union.mp h2 with h | h <;> have := (mem_filter.mp h).2 <;> omega
    have hd2 : Disjoint Qlt Qgt := Finset.disjoint_left.mpr fun q h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [hunion, card_union_of_disjoint hd1, card_union_of_disjoint hd2, add_assoc]
  have hQeq : Qeq.card = P.card ^ 2 := by
    rw [sq, ← Finset.card_product]
    refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
    · intro q hq; exact (mem_product.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
    · intro q1 hq1 q2 hq2 heq
      have h1 := mem_filter.mp hq1
      have h2 := mem_filter.mp hq2
      have hs1 := (mem_filter.mp h1.1).2
      have hs2 := (mem_filter.mp h2.1).2
      have ha1 : q1.2.1 = q1.1.1 := h1.2.symm
      have hb1 : q1.2.2 = q1.1.2 := by omega
      have ha2 : q2.2.1 = q2.1.1 := h2.2.symm
      have hb2 : q2.2.2 = q2.1.2 := by omega
      exact Prod.ext heq (Prod.ext (by rw [ha1, ha2, heq]) (by rw [hb1, hb2, heq]))
    · intro pq hpq
      exact ⟨(pq, pq), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hpq, hpq⟩, rfl⟩, rfl⟩, rfl⟩
  have hQgt : Qgt.card = Qlt.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqQ, hgt⟩ := mem_filter.mp hq
      obtain ⟨hmem, hsum⟩ := mem_filter.mp hqQ
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hsum.symm⟩, hgt⟩
    · intro q1 _ q2 _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro q hq
      obtain ⟨hqQ, hlt⟩ := mem_filter.mp hq
      obtain ⟨hmem, hsum⟩ := mem_filter.mp hqQ
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hsum.symm⟩, hlt⟩, rfl⟩
  have hQlt : Qlt.card = ∑ d ∈ (Finset.Icc 1 N).filter Even, (P.filter (fun p => p + d ∈ P)).card ^ 2 := by
    let D := (Finset.Icc 1 N).filter Even
    have hmaps : ∀ q ∈ Qlt, q.2.1 - q.1.1 ∈ D := by
      intro q hq
      obtain ⟨hqQ, hlt⟩ := mem_filter.mp hq
      have hmem := (mem_filter.mp hqQ).1
      have hp1 := (mem_product.mp (mem_product.mp hmem).1).1
      have hp2 := (mem_product.mp (mem_product.mp hmem).2).1
      have ho1 : Odd q.1.1 := (hodd _ hp1).1.odd_of_ne_two (by have := (hodd _ hp1).2; omega)
      have ho2 : Odd q.2.1 := (hodd _ hp2).1.odd_of_ne_two (by have := (hodd _ hp2).2; omega)
      have hev : Even (q.2.1 - q.1.1) := by
        rcases ho1 with ⟨a, ha⟩; rcases ho2 with ⟨b, hb⟩
        exact ⟨b - a, by omega⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by have := hPN _ hp2; omega⟩, hev⟩
    have hfib : Qlt.card = ∑ d ∈ D, (Qlt.filter (fun q => q.2.1 - q.1.1 = d)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [hfib]
    apply sum_congr rfl; intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    rw [sq, ← Finset.card_product]
    refine Finset.card_bij (fun q _ => (q.1.1, q.2.2)) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqlt, hdiff⟩ := mem_filter.mp hq
      obtain ⟨hqQ, hlt⟩ := mem_filter.mp hqlt
      obtain ⟨hmem, hsum⟩ := mem_filter.mp hqQ
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      obtain ⟨hp1, hq1⟩ := mem_product.mp h1
      obtain ⟨hp2, hq2⟩ := mem_product.mp h2
      have h_p1d : q.1.1 + d = q.2.1 := by omega
      have h_q2d : q.2.2 + d = q.1.2 := by omega
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hp1, h_p1d ▸ hp2⟩, mem_filter.mpr ⟨hq2, h_q2d ▸ hq1⟩⟩
    · intro q1 hq1 q2 hq2 heq
      have h1 := mem_filter.mp hq1
      have h2 := mem_filter.mp hq2
      have hlt1 := (mem_filter.mp h1.1).2
      have hlt2 := (mem_filter.mp h2.1).2
      have hs1 := (mem_filter.mp (mem_filter.mp h1.1).1).2
      have hs2 := (mem_filter.mp (mem_filter.mp h2.1).1).2
      obtain ⟨ha, hb⟩ := Prod.mk.inj heq
      exact Prod.ext (Prod.ext ha (by omega)) (Prod.ext (by omega) hb)
    · rintro ⟨p1, q2⟩ hmem
      obtain ⟨hp1, hq2⟩ := mem_product.mp hmem
      obtain ⟨hp1P, hp1dP⟩ := mem_filter.mp hp1
      obtain ⟨hq2P, hq2dP⟩ := mem_filter.mp hq2
      refine ⟨((p1, q2 + d), (p1 + d, q2)), ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_product.mpr ⟨hp1P, hq2dP⟩, mem_product.mpr ⟨hp1dP, hq2P⟩⟩,
        by dsimp; omega⟩, by dsimp; omega⟩, by dsimp; omega⟩
  rw [← hQ_lhs, hQ_part, hQeq, hQgt, hQlt]
  push_cast; ring

private lemma exists_goldbach_density :
    ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      c * x ≤ (((Finset.Icc 0 ⌊x⌋₊).filter OMA.S_mo_421186_c3.IsEvenGoldbach).card : ℝ) := by
  let C1 : ℝ := 1296 + 2 * 648 ^ 2 * Real.exp 30
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  let c : ℝ := 1 / (768 * C1)
  refine ⟨c, by dsimp [c]; positivity, 2 ^ 26, fun x hx => ?_⟩
  let N : ℕ := ⌊x / 2⌋₊
  have hN_ge : 2 ^ 24 ≤ N := by
    apply Nat.le_floor
    have : (2 ^ 26 : ℝ) ≤ x := hx
    norm_num at this ⊢; linarith
  have h2N_le : 2 * N ≤ ⌊x⌋₊ := by
    apply Nat.le_floor
    have h1 : (N : ℝ) ≤ x / 2 := Nat.floor_le (by linarith)
    push_cast; linarith
  have hN_ge_x3 : x / 3 ≤ (N : ℝ) := by
    have h1 : x / 2 - 1 < (N : ℝ) := by
      have := Nat.lt_floor_add_one (x / 2)
      dsimp [N]; linarith
    have : (2 ^ 26 : ℝ) ≤ x := hx
    norm_num at this; linarith
  have hNR : (2 ^ 24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  let P := (Nat.primesLE N).filter (2 < ·)
  let G := (Finset.Icc 0 (2 * N)).filter OMA.S_mo_421186_c3.IsEvenGoldbach
  let Gx := (Finset.Icc 0 ⌊x⌋₊).filter OMA.S_mo_421186_c3.IsEvenGoldbach
  have hG_sub : G ⊆ Gx := fun n hn => by
    obtain ⟨hI, hg⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hI).1, (mem_Icc.mp hI).2.trans h2N_le⟩, hg⟩
  -- Lower bound on P.card using Chebyshev.pi_ge
  have hP_card : (N : ℝ) / (4 * Real.log (N : ℝ)) ≤ (P.card : ℝ) := by
    have hP_eq : P.card + 1 = Nat.primeCounting N := by
      have h2mem : 2 ∈ Nat.primesLE N := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
      have hP_er : P = (Nat.primesLE N).erase 2 := by
        ext p; simp only [P, mem_filter, mem_erase, Nat.mem_primesLE]
        constructor
        · rintro ⟨⟨hle, hpr⟩, h2⟩; exact ⟨by omega, hle, hpr⟩
        · rintro ⟨hne, hle, hpr⟩; exact ⟨⟨hle, hpr⟩, by have := hpr.two_le; omega⟩
      rw [hP_er, Finset.card_erase_add_one h2mem, Nat.primesLE_card_eq_primeCounting]
    have hpi := Chebyshev.pi_ge N
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogN1 : Real.log ((N : ℝ) + 1) ≤ (N : ℝ) / 10 := by
      have h1 : Real.log (((N : ℝ) + 1) / 100) ≤ ((N : ℝ) + 1) / 100 - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      have h2 : Real.log ((N : ℝ) + 1) = Real.log (((N : ℝ) + 1) / 100) + Real.log 100 := by
        rw [← Real.log_mul (by linarith) (by norm_num)]; ring_nf
      have h100 : Real.log 100 ≤ 100 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)]
      norm_num at hNR
      linarith
    have hlogN_le : Real.log (N : ℝ) ≤ (N : ℝ) / 10 := by
      calc Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log hNpos (by linarith)
        _ ≤ (N : ℝ) / 10 := hlogN1
    have hpi_cast : (P.card : ℝ) + 1 = (Nat.primeCounting N : ℝ) := by exact_mod_cast hP_eq
    rw [div_le_iff₀ (by positivity)]
    have hpi_mul : (N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1) ≤
        ((P.card : ℝ) + 1) * Real.log (N : ℝ) := by
      rw [hpi_cast]
      exact (div_le_iff₀ hlogN_pos).mp hpi
    nlinarith
  -- Sum of r(n) over G equals P.card ^ 2
  have hsum_r : ∑ n ∈ G, (((P ×ˢ P).filter (fun pq => pq.1 + pq.2 = n)).card : ℝ) =
      (P.card : ℝ) ^ 2 := by
    have hmaps : ∀ pq ∈ P ×ˢ P, pq.1 + pq.2 ∈ G := by
      intro pq hpq
      obtain ⟨hp, hq⟩ := mem_product.mp hpq
      obtain ⟨hpI, hp2⟩ := mem_filter.mp hp
      obtain ⟨hqI, hq2⟩ := mem_filter.mp hq
      obtain ⟨hpN, hpp⟩ := Nat.mem_primesLE.mp hpI
      obtain ⟨hqN, hqp⟩ := Nat.mem_primesLE.mp hqI
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
        ⟨(hpp.odd_of_ne_two (by omega)).add_odd (hqp.odd_of_ne_two (by omega)), pq.1, pq.2, hpp, hqp, rfl⟩⟩
    have hfib : (P ×ˢ P).card = ∑ n ∈ G, ((P ×ˢ P).filter (fun pq => pq.1 + pq.2 = n)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have hcast : ((P ×ˢ P).card : ℝ) = ∑ n ∈ G, (((P ×ˢ P).filter (fun pq => pq.1 + pq.2 = n)).card : ℝ) := by
      exact_mod_cast hfib
    rw [← hcast, Finset.card_product]; push_cast; ring
  -- Upper bound on sum of r(n)^2
  have hsum_r2 : ∑ n ∈ G, (((P ×ˢ P).filter (fun pq => pq.1 + pq.2 = n)).card : ℝ) ^ 2 ≤
      C1 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4 := by
    have hodd : ∀ p ∈ P, p.Prime ∧ 2 < p := fun p hp =>
      ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
    have hPN : ∀ p ∈ P, p ≤ N := fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
    rw [card_quadruples_eq P hodd N hPN]
    have hP_le_N : (P.card : ℝ) ≤ (N : ℝ) := by
      have h1 : P ⊆ Finset.Icc 1 N := fun p hp =>
        mem_Icc.mpr ⟨(hodd p hp).1.pos, hPN p hp⟩
      exact_mod_cast (card_le_card h1).trans (by simp)
    have hlog4 : (Real.log (N : ℝ)) ^ 4 ≤ 1296 * (N : ℝ) := by
      have h1 : Real.log ((N : ℝ) ^ ((1 : ℝ) / 6)) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_rpow hNpos] at h1
      have h2 : Real.log (N : ℝ) ≤ 6 * (N : ℝ) ^ ((1 : ℝ) / 6) := by linarith
      calc (Real.log (N : ℝ)) ^ 4 ≤ (6 * (N : ℝ) ^ ((1 : ℝ) / 6)) ^ 4 :=
            pow_le_pow_left₀ hlogN_pos.le h2 4
        _ = 1296 * ((N : ℝ) ^ ((1 : ℝ) / 6)) ^ 4 := by ring
        _ = 1296 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
        _ ≤ 1296 * (N : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have hle : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            simpa using hle
    have hterm1 : (P.card : ℝ) ^ 2 ≤ 1296 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4 := by
      rw [le_div_iff₀ (pow_pos hlogN_pos 4)]
      have hsq : (P.card : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hP_le_N 2
      calc (P.card : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) ^ 2 * (1296 * (N : ℝ)) :=
            mul_le_mul hsq hlog4 (by positivity) (by positivity)
        _ = 1296 * (N : ℝ) ^ 3 := by ring
    have hterm2 : ∑ d ∈ (Finset.Icc 1 N).filter Even,
        (((P.filter (fun p => p + d ∈ P)).card : ℝ) ^ 2) ≤
        648 ^ 2 * Real.exp 30 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4 := by
      calc
        ∑ d ∈ (Finset.Icc 1 N).filter Even, (((P.filter (fun p => p + d ∈ P)).card : ℝ) ^ 2) ≤
            ∑ d ∈ (Finset.Icc 1 N).filter Even,
              (648 * ((d : ℝ) / (d.totient : ℝ)) ^ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ 2 := by
          apply sum_le_sum; intro d hd
          have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
          have hdeven : Even d := (mem_filter.mp hd).2
          have hsub : P.filter (fun p => p + d ∈ P) ⊆
              (Finset.Icc 1 N).filter (fun p => p.Prime ∧ (p + d).Prime) := by
            intro p hp
            obtain ⟨hpP, hpdP⟩ := mem_filter.mp hp
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hodd p hpP).1.pos, hPN p hpP⟩,
              (hodd p hpP).1, (hodd (p + d) hpdP).1⟩
          have hc : ((P.filter (fun p => p + d ∈ P)).card : ℝ) ≤
              648 * ((d : ℝ) / (d.totient : ℝ)) ^ 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
            (Nat.cast_le.mpr (card_le_card hsub)).trans (shifted_prime_bound N d hN_ge hd1 hdeven)
          exact pow_le_pow_left₀ (by positivity) hc 2
        _ = (648 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ 2 *
              ∑ d ∈ (Finset.Icc 1 N).filter Even, ((d : ℝ) / (d.totient : ℝ)) ^ 4 := by
          rw [mul_sum]; apply sum_congr rfl; intro d _; ring
        _ ≤ (648 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ 2 *
              ∑ d ∈ Finset.Icc 1 N, ((d : ℝ) / (d.totient : ℝ)) ^ 4 := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ (648 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ 2 * (Real.exp 30 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_div_totient_pow_four_le N) (sq_nonneg _)
        _ = 648 ^ 2 * Real.exp 30 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4 := by ring
    dsimp [C1]
    have hcomb : 1296 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4 +
        2 * (648 ^ 2 * Real.exp 30 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4) =
        (1296 + 2 * 648 ^ 2 * Real.exp 30) * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4 := by ring
    linarith
  -- Apply Cauchy-Schwarz
  have hcs := sq_sum_le_card_mul_sum_sq (s := G)
    (f := fun n => (((P ×ˢ P).filter (fun pq => pq.1 + pq.2 = n)).card : ℝ))
  rw [hsum_r] at hcs
  have hlhs : (N : ℝ) ^ 4 / (256 * (Real.log (N : ℝ)) ^ 4) ≤ ((P.card : ℝ) ^ 2) ^ 2 := by
    calc (N : ℝ) ^ 4 / (256 * (Real.log (N : ℝ)) ^ 4) =
          ((N : ℝ) / (4 * Real.log (N : ℝ))) ^ 4 := by ring
      _ ≤ (P.card : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hP_card 4
      _ = ((P.card : ℝ) ^ 2) ^ 2 := by ring
  have hG_lb : (N : ℝ) / (256 * C1) ≤ (G.card : ℝ) := by
    have h1 : (N : ℝ) ^ 4 / (256 * (Real.log (N : ℝ)) ^ 4) ≤
        (G.card : ℝ) * (C1 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4) := by
      calc (N : ℝ) ^ 4 / (256 * (Real.log (N : ℝ)) ^ 4) ≤ ((P.card : ℝ) ^ 2) ^ 2 := hlhs
        _ ≤ (G.card : ℝ) * ∑ n ∈ G, (((P ×ˢ P).filter (fun pq => pq.1 + pq.2 = n)).card : ℝ) ^ 2 := hcs
        _ ≤ (G.card : ℝ) * (C1 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hsum_r2 (by positivity)
    have hpos : 0 < C1 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4 := by positivity
    rw [← mul_le_mul_iff_of_pos_right hpos]
    calc (N : ℝ) / (256 * C1) * (C1 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4) =
          (N : ℝ) ^ 4 / (256 * (Real.log (N : ℝ)) ^ 4) := by field_simp
      _ ≤ (G.card : ℝ) * (C1 * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ 4) := h1
  have hGx_ge : (G.card : ℝ) ≤ (Gx.card : ℝ) := Nat.cast_le.mpr (card_le_card hG_sub)
  calc
    c * x = (x / 3) / (256 * C1) := by dsimp [c]; ring
    _ ≤ (N : ℝ) / (256 * C1) := div_le_div_of_nonneg_right hN_ge_x3 (by positivity)
    _ ≤ (G.card : ℝ) := hG_lb
    _ ≤ (Gx.card : ℝ) := hGx_ge

/-!
Part 7: Final divergence proof via union bound and Chebyshev upper bound
-/

private lemma card_small_goldbach_le (x : ℝ) (M : ℕ) :
    (((Finset.Icc 0 ⌊x⌋₊).filter OMA.S_mo_421186_c3.IsEvenGoldbach).filter
        (fun n => OMA.S_mo_421186_c3.smallestGoldbachPrime n ≤ M)).card ≤
      Nat.primeCounting M * Nat.primeCounting ⌊x⌋₊ := by
  let S := ((Finset.Icc 0 ⌊x⌋₊).filter OMA.S_mo_421186_c3.IsEvenGoldbach).filter
    (fun n => OMA.S_mo_421186_c3.smallestGoldbachPrime n ≤ M)
  let f : ℕ → ℕ × ℕ := fun n =>
    (OMA.S_mo_421186_c3.smallestGoldbachPrime n, n - OMA.S_mo_421186_c3.smallestGoldbachPrime n)
  have hmem : ∀ n ∈ S, f n ∈ Nat.primesLE M ×ˢ Nat.primesLE ⌊x⌋₊ := by
    intro n hn
    obtain ⟨hnG, hleM⟩ := mem_filter.mp hn
    obtain ⟨hnI, _, p0, q0, hp0, hq0, hpq0⟩ := mem_filter.mp hnG
    have hspec : OMA.S_mo_421186_c3.smallestGoldbachPrime n ∈
        {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p + q = n} :=
      Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p + q = n}) ⟨p0, hp0, q0, hq0, hpq0⟩
    obtain ⟨hp, q, hq, hpq⟩ := hspec
    have hsub : n - OMA.S_mo_421186_c3.smallestGoldbachPrime n = q := by omega
    dsimp only [f]
    exact mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hleM, hp⟩,
      Nat.mem_primesLE.mpr ⟨by have := (mem_Icc.mp hnI).2; omega, hsub ▸ hq⟩⟩
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq
    have h1 : OMA.S_mo_421186_c3.smallestGoldbachPrime n1 ≤ n1 := by
      obtain ⟨_, _, p0, q0, hp0, hq0, hpq0⟩ := mem_filter.mp (mem_filter.mp hn1).1
      have hs : OMA.S_mo_421186_c3.smallestGoldbachPrime n1 ∈
          {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p + q = n1} :=
        Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p + q = n1}) ⟨p0, hp0, q0, hq0, hpq0⟩
      obtain ⟨_, q, _, hpq⟩ := hs
      omega
    have h2 : OMA.S_mo_421186_c3.smallestGoldbachPrime n2 ≤ n2 := by
      obtain ⟨_, _, p0, q0, hp0, hq0, hpq0⟩ := mem_filter.mp (mem_filter.mp hn2).1
      have hs : OMA.S_mo_421186_c3.smallestGoldbachPrime n2 ∈
          {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p + q = n2} :=
        Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p + q = n2}) ⟨p0, hp0, q0, hq0, hpq0⟩
      obtain ⟨_, q, _, hpq⟩ := hs
      omega
    have hf1 := congrArg Prod.fst heq
    have hf2 := congrArg Prod.snd heq
    dsimp [f] at hf1 hf2
    omega
  calc
    S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Nat.primesLE M ×ˢ Nat.primesLE ⌊x⌋₊).card :=
      card_le_card (Finset.image_subset_iff.mpr hmem)
    _ = Nat.primeCounting M * Nat.primeCounting ⌊x⌋₊ := by
      rw [Finset.card_product, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

theorem main_proof :
    Filter.Tendsto
      (fun x : ℝ =>
        (1 / x) * (∑ n ∈ (Finset.Icc 0 ⌊x⌋₊).filter OMA.S_mo_421186_c3.IsEvenGoldbach,
          (OMA.S_mo_421186_c3.smallestGoldbachPrime n : ℝ)) - Real.log x)
      Filter.atTop Filter.atTop := by
  obtain ⟨c, hc, X0, hG⟩ := exists_goldbach_density
  have hpi_ev : ∀ᶠ y : ℝ in atTop, (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ 3 * y / Real.log y := by
    filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1) one_pos,
      eventually_gt_atTop (1 : ℝ)] with y hy hy1
    have hlog4 : Real.log 4 < 2 := by
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_lt_d9]
    have hlog_pos : 0 < Real.log y := Real.log_pos hy1
    calc (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ (Real.log 4 + 1) * y / Real.log y := hy
      _ ≤ 3 * y / Real.log y := by
        apply div_le_div_of_nonneg_right _ hlog_pos.le
        nlinarith
  let Mfun : ℝ → ℝ := fun x => (c / 36) * Real.log x * Real.log (Real.log x)
  have hloglog : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hM_top : Tendsto Mfun atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => Real.log x * Real.log (Real.log x)) atTop atTop :=
      Real.tendsto_log_atTop.atTop_mul_atTop₀ hloglog
    have h2 : Mfun = fun x => (c / 36) * (Real.log x * Real.log (Real.log x)) := by
      ext x; dsimp [Mfun]; ring
    rw [h2]
    exact Tendsto.const_mul_atTop (by positivity) h1
  have hpiM_ev : ∀ᶠ x : ℝ in atTop,
      (Nat.primeCounting ⌊Mfun x⌋₊ : ℝ) ≤ 3 * Mfun x / Real.log (Mfun x) :=
    hM_top.eventually hpi_ev
  have hlogM_ev : ∀ᶠ x : ℝ in atTop,
      (1 / 2 : ℝ) * Real.log (Real.log x) ≤ Real.log (Mfun x) := by
    have h1 : ∀ᶠ x : ℝ in atTop, 1 ≤ (c / 36) * Real.log (Real.log x) :=
      (Tendsto.const_mul_atTop (by positivity) hloglog).eventually (eventually_ge_atTop 1)
    filter_upwards [h1, eventually_gt_atTop (Real.exp (Real.exp 1))] with x hx1 hx2
    have hlogx : Real.exp 1 < Real.log x := by
      have := Real.log_lt_log (Real.exp_pos _) hx2
      rwa [Real.log_exp] at this
    have hlogx_pos : 0 < Real.log x := lt_trans (Real.exp_pos 1) hlogx
    have hM_ge : Real.log x ≤ Mfun x := by
      dsimp [Mfun]
      nlinarith
    have hlog_ge : Real.log (Real.log x) ≤ Real.log (Mfun x) :=
      Real.log_le_log hlogx_pos hM_ge
    have hll_pos : 0 < Real.log (Real.log x) := by
      have := Real.log_lt_log (Real.exp_pos 1) hlogx
      rw [Real.log_exp] at this; linarith
    linarith
  have hdom : Tendsto (fun x : ℝ => ((c ^ 2 / 72) * Real.log (Real.log x) - 1) * Real.log x)
      atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => (c ^ 2 / 72) * Real.log (Real.log x) - 1) atTop atTop :=
      (Tendsto.const_mul_atTop (by positivity) hloglog).atTop_add tendsto_const_nhds
    exact h1.atTop_mul_atTop₀ Real.tendsto_log_atTop
  refine tendsto_atTop_mono' atTop ?_ hdom
  filter_upwards [eventually_ge_atTop (max X0 (Real.exp (Real.exp 1))),
    hpi_ev, hpiM_ev, hlogM_ev] with x hx hxpi hxpiM hlogM
  have hx0 : X0 ≤ x := (le_max_left _ _).trans hx
  have hxexp : Real.exp (Real.exp 1) ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxexp
  have hlogx : Real.exp 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxexp
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hlogx
  have hll_ge : 1 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) hlogx
    rwa [Real.log_exp] at this
  have hll_pos : 0 < Real.log (Real.log x) := by linarith
  have hlogM_pos : 0 < Real.log (Mfun x) := by linarith
  let M : ℕ := ⌊Mfun x⌋₊
  let Gx := (Finset.Icc 0 ⌊x⌋₊).filter OMA.S_mo_421186_c3.IsEvenGoldbach
  let Gle := Gx.filter (fun n => OMA.S_mo_421186_c3.smallestGoldbachPrime n ≤ M)
  let Ggt := Gx.filter (fun n => ¬ OMA.S_mo_421186_c3.smallestGoldbachPrime n ≤ M)
  have hpiM_le : (Nat.primeCounting M : ℝ) ≤ (c / 6) * Real.log x := by
    calc (Nat.primeCounting M : ℝ) ≤ 3 * Mfun x / Real.log (Mfun x) := hxpiM
      _ ≤ 3 * Mfun x / ((1 / 2 : ℝ) * Real.log (Real.log x)) := by
        apply div_le_div_of_nonneg_left _ (by positivity) hlogM
        dsimp [Mfun]; positivity
      _ = (c / 6) * Real.log x := by
        dsimp [Mfun]; field_simp; ring
  have hGle_le : (Gle.card : ℝ) ≤ (c / 2) * x := by
    have h1 : (Gle.card : ℝ) ≤ (Nat.primeCounting M : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
      exact_mod_cast card_small_goldbach_le x M
    calc (Gle.card : ℝ) ≤ ((c / 6) * Real.log x) * (3 * x / Real.log x) :=
          h1.trans (mul_le_mul hpiM_le hxpi (by positivity) (by positivity))
      _ = (c / 2) * x := by field_simp; ring
  have hGgt_ge : (c / 2) * x ≤ (Ggt.card : ℝ) := by
    have hpart : Gle.card + Ggt.card = Gx.card := Finset.card_filter_add_card_filter_not _
    have hpartR : (Gle.card : ℝ) + (Ggt.card : ℝ) = (Gx.card : ℝ) := by exact_mod_cast hpart
    have hGx := hG x hx0
    linarith
  have hsum_ge : (c / 2) * x * Mfun x ≤
      ∑ n ∈ Gx, (OMA.S_mo_421186_c3.smallestGoldbachPrime n : ℝ) := by
    calc
      (c / 2) * x * Mfun x ≤ (Ggt.card : ℝ) * Mfun x :=
        mul_le_mul_of_nonneg_right hGgt_ge (by dsimp [Mfun]; positivity)
      _ = ∑ _ ∈ Ggt, Mfun x := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Ggt, (OMA.S_mo_421186_c3.smallestGoldbachPrime n : ℝ) := by
        apply sum_le_sum; intro n hn
        have hgt : M < OMA.S_mo_421186_c3.smallestGoldbachPrime n := by
          have := (mem_filter.mp hn).2; omega
        have h1 : Mfun x < (M : ℝ) + 1 := Nat.lt_floor_add_one (Mfun x)
        have h2 : (M : ℝ) + 1 ≤ (OMA.S_mo_421186_c3.smallestGoldbachPrime n : ℝ) := by
          exact_mod_cast hgt
        linarith
      _ ≤ ∑ n ∈ Gx, (OMA.S_mo_421186_c3.smallestGoldbachPrime n : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hdiv : (c / 2) * Mfun x ≤
      (1 / x) * ∑ n ∈ Gx, (OMA.S_mo_421186_c3.smallestGoldbachPrime n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_ge (show (0 : ℝ) ≤ 1 / x by positivity)
    have heq : (1 / x) * ((c / 2) * x * Mfun x) = (c / 2) * Mfun x := by field_simp
    linarith
  have halg : (c / 2) * Mfun x - Real.log x =
      ((c ^ 2 / 72) * Real.log (Real.log x) - 1) * Real.log x := by
    dsimp [Mfun]; ring
  linarith

end OMA.P_mo_421186_c3

theorem OMA.solution : type_of% @OMA.S_mo_421186_c3.main :=
  OMA.P_mo_421186_c3.main_proof
