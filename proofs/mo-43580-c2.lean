import OMAStatements.S_mo_43580_c2

open ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_mo_43580_c2.main := by
  classical
  intro N q a
  let S := (Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q])
  let P := S.filter Nat.Prime
  let T := S.filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hP : P = (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n ≡ a [MOD q]) := by
    ext n
    simp only [P, S, Finset.mem_filter]
    tauto
  have hsplit : (∑ n ∈ S, vonMangoldt n) -
      (∑ n ∈ P, Real.log n) = ∑ n ∈ T, vonMangoldt n := by
    have hp : (∑ n ∈ P, Real.log n) = ∑ n ∈ P, vonMangoldt n := by
      apply Finset.sum_congr rfl
      intro n hn
      exact (vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2).symm
    have ht : (∑ n ∈ S.filter (fun n => ¬ n.Prime), vonMangoldt n) =
        ∑ n ∈ T, vonMangoldt n := by
      symm
      apply Finset.sum_subset
      · intro n hn
        obtain ⟨hs, hnp, _⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨hs, hnp⟩
      · intro n hn hnt
        obtain ⟨hs, hnp⟩ := Finset.mem_filter.mp hn
        have hpow : ¬ IsPrimePow n := fun h => hnt (Finset.mem_filter.mpr ⟨hs, hnp, h⟩)
        simp [vonMangoldt_apply, hpow]
    rw [hp, ← ht]
    have he := Finset.sum_filter_add_sum_filter_not S Nat.Prime (fun n => vonMangoldt n)
    dsimp [P]
    linarith
  change 0 ≤ (∑ n ∈ S, vonMangoldt n) -
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Prime ∧ n ≡ a [MOD q]), Real.log n) ∧ _
  rw [← hP, hsplit]
  constructor
  · exact Finset.sum_nonneg (fun n _ => vonMangoldt_nonneg)
  have hex : ∀ n ∈ T, ∃ x ∈ (Finset.Icc 1 (Nat.sqrt N)).product
      (Finset.Icc 1 (Nat.log 2 N)), x.1 ^ x.2 = n := by
    intro n hn
    obtain ⟨hs, hnp, hpow⟩ := Finset.mem_filter.mp hn
    have hN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    have hk2 : 2 ≤ k := by
      by_contra! h
      have : k = 1 := by omega
      exact hnp (by simpa [this] using hp)
    have hpN : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr
      (le_trans (by simpa [pow_two] using (pow_le_pow_right₀ (a := p) hp.one_lt.le hk2)) hN)
    have hkN : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide : 1 < 2)
      (le_trans (pow_le_pow_left' hp.two_le k) hN)
    exact ⟨(p, k), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.pos, hpN⟩, Finset.mem_Icc.mpr ⟨hk, hkN⟩⟩, rfl⟩
  let U := (Finset.Icc 1 (Nat.sqrt N)).product (Finset.Icc 1 (Nat.log 2 N))
  have hcard : T.card ≤ Nat.sqrt N * Nat.log 2 N := by
    have hsub : T ⊆ U.image (fun x => x.1 ^ x.2) := by
      intro n hn
      exact Finset.mem_image.mpr (hex n hn)
    calc
      T.card ≤ (U.image (fun x => x.1 ^ x.2)).card := Finset.card_le_card hsub
      _ ≤ U.card := Finset.card_image_le
      _ = _ := by simp [U, Nat.card_Icc]
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  calc
    (∑ n ∈ T, vonMangoldt n) ≤ ∑ _n ∈ T, Real.log (N : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hs, _, hpow⟩ := Finset.mem_filter.mp hn
      have hnN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
      rw [vonMangoldt_apply, if_pos hpow]
      apply Real.log_le_log (by exact_mod_cast Nat.minFac_pos n)
      exact_mod_cast (Nat.minFac_le (Nat.zero_lt_of_lt (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1)).trans hnN
    _ = (T.card : ℝ) * Real.log N := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog
