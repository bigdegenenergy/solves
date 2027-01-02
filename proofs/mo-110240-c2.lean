import OMAStatements.S_mo_110240_c2

open OMA.S_mo_110240_c2
open Set MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_110240_c2.main := by
  have correct (F : ℝ → ℝ → ℝ) : Correct F := by
    intro p hp hnon hsum
    let S (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, p j
    have hz : S 0 = 0 := by simp [S]
    have hs (n : ℕ) : S (n+1) = S n + p n := Finset.sum_range_succ p n
    have hm : Monotone S := monotone_nat_of_le_succ fun n => by
      rw [hs]
      exact le_add_of_nonneg_right (hnon n)
    have ht : Tendsto S atTop (nhds 1) := hsum.tendsto_sum_nat
    have htop (n : ℕ) : S n ≤ 1 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds ht
        ((eventually_ge_atTop n).mono fun m h => hm h)
    have hscan (u : ℝ) (k i n : ℕ) (hi : S i ≤ u) :
        scan F u k i (p i) (p (i+1)) (S i) = some n ↔
          i ≤ n ∧ n < i+k ∧ u ∈ Ico (S n) (S (n+1)) := by
      induction k generalizing i with
      | zero =>
        simp only [scan, reduceCtorEq, Nat.add_zero, false_iff]
        omega
      | succ k ih =>
        rw [scan, ← hs]
        split
        next h =>
          constructor
          · intro he
            have heq : i = n := Option.some.inj he
            subst n
            exact ⟨le_rfl, by omega, hi, h⟩
          · rintro ⟨hin, _, hu⟩
            have heq : i = n := by
              by_contra hne
              have hle : i+1 ≤ n := by omega
              exact (not_lt_of_ge ((hm hle).trans hu.1)) h
            exact congrArg some heq
        next h =>
          rw [← hp, ih (i+1) (le_of_not_gt h)]
          constructor
          · rintro ⟨hin, hk, hu⟩
            exact ⟨by omega, by omega, hu⟩
          · rintro ⟨hin, hk, hu⟩
            have hne : i ≠ n := by
              intro he
              subst n
              exact h hu.2
            exact ⟨by omega, by omega, hu⟩
    have hrun (u : ℝ) (k n : ℕ) (hu : 0 ≤ u) :
        scan F u k 0 (p 0) (p 1) 0 = some n ↔
          n < k ∧ u ∈ Ico (S n) (S (n+1)) := by
      simpa only [hz, Nat.zero_add, Nat.zero_le, true_and] using
        hscan u k 0 n (hz ▸ hu)
    dsimp only
    constructor
    · intro u hu
      have hex (t : ℕ) (hlt : u < S t) :
          ∃ n, u ∈ Ico (S n) (S (n+1)) := by
        induction t with
        | zero => exact ((not_lt_of_ge hu.1) (hz ▸ hlt)).elim
        | succ t ih =>
          by_cases h : u < S t
          · exact ih h
          · exact ⟨t, le_of_not_gt h, hlt⟩
      obtain ⟨t, ht'⟩ := ((tendsto_order.1 ht).1 u hu.2).exists
      obtain ⟨n, hn⟩ := hex t ht'
      exact ⟨n, fun k hk => (hrun u k n hu.1).2 ⟨hk, hn⟩⟩
    · intro n k
      by_cases hk : n < k
      · rw [if_pos hk]
        have heq :
            {u ∈ Ico (0 : ℝ) 1 | scan F u k 0 (p 0) (p 1) 0 = some n} =
              Ico (S n) (S (n+1)) := by
          ext u
          change (u ∈ Ico (0 : ℝ) 1 ∧ _) ↔ _
          constructor
          · rintro ⟨hu, hr⟩
            exact ((hrun u k n hu.1).1 hr).2
          · intro hu
            have h0 : 0 ≤ u := (hz ▸ hm (Nat.zero_le n)).trans hu.1
            exact ⟨⟨h0, hu.2.trans_le (htop (n+1))⟩, (hrun u k n h0).2 ⟨hk, hu⟩⟩
        rw [heq, Real.volume_Ico, hs, add_sub_cancel_left]
      · rw [if_neg hk]
        have heq :
            {u ∈ Ico (0 : ℝ) 1 | scan F u k 0 (p 0) (p 1) 0 = some n} = ∅ := by
          ext u
          change (u ∈ Ico (0 : ℝ) 1 ∧ _) ↔ u ∈ (∅ : Set ℝ)
          simp only [mem_empty_iff_false, iff_false]
          rintro ⟨hu, hr⟩
          exact hk ((hrun u k n hu.1).1 hr).1
        rw [heq, measure_empty]
  exact ⟨correct, correct _⟩
