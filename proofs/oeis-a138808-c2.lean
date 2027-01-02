import OMAStatements.S_oeis_a138808_c2

open OMA.S_oeis_a138808_c2

private def grid (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n).sigma fun k => Finset.Icc 1 (n / k)).map
    ⟨fun x => (x.1, x.2), by
      rintro ⟨x, y⟩ ⟨u, v⟩ h
      cases h
      rfl⟩

private theorem grid_mem (n x y : ℕ) :
    (x, y) ∈ grid n ↔ (1 ≤ x ∧ x ≤ n) ∧ (1 ≤ y ∧ y ≤ n / x) := by
  simp only [grid, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨u, v⟩, huv, he⟩
    change (u, v) = (x, y) at he
    cases he
    exact huv
  · intro hxy
    exact ⟨⟨x, y⟩, hxy, rfl⟩

private theorem grid_size (n : ℕ) :
    (grid n).card = ∑ k ∈ Finset.Icc 1 n, n / k := by
  rw [grid, Finset.card_map, Finset.card_sigma]
  simp [Nat.card_Icc]

private def covered (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun xy => ∃ p ∈ Nat.divisors n, xy.1 ≤ p ∧ xy.2 ≤ n / p)

private theorem covered_sub (n : ℕ) : covered n ⊆ grid n := by
  rintro ⟨x, y⟩ h
  simp only [covered, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
  obtain ⟨⟨⟨hx, hxn⟩, ⟨hy, _⟩⟩, p, _, hxp, hyp⟩ := h
  apply (grid_mem n x y).2
  refine ⟨⟨hx, hxn⟩, hy, (Nat.le_div_iff_mul_le (by omega : 0 < x)).2 ?_⟩
  calc
    y * x ≤ (n / p) * p := Nat.mul_le_mul hyp hxp
    _ ≤ n := Nat.div_mul_le_self n p

private theorem quotient_dvd (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n)
    (h : covered n = grid n) : n / k ∣ n := by
  have hq : 0 < n / k := (Nat.le_div_iff_mul_le hk).2 (by simpa using hkn)
  have hqk : (n / k) * k ≤ n := Nat.div_mul_le_self n k
  have hg' : (n / k, k) ∈ grid n := (grid_mem n _ _).2
    ⟨⟨hq, Nat.div_le_self _ _⟩, hk,
      (Nat.le_div_iff_mul_le hq).2 (by simpa [Nat.mul_comm] using hqk)⟩
  rw [← h] at hg'
  obtain ⟨p, hp, hqp, hkp⟩ := (Finset.mem_filter.mp hg').2
  have hp0 : 0 < p := lt_of_lt_of_le hq hqp
  have hpk : p ≤ n / k := (Nat.le_div_iff_mul_le hk).2 (by
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp0).1 hkp)
  have he : n / k = p := le_antisymm hqp hpk
  exact he ▸ (Nat.mem_divisors.mp hp).1

private theorem divisor_of_small_remainder (n k : ℕ)
    (h : n / k ∣ n) (hr : n % k < n / k) : k ∣ n := by
  have hh := Nat.mod_add_div n k
  have hd : n / k ∣ n - k * (n / k) := Nat.dvd_sub h (dvd_mul_left _ _)
  have hd' : n / k ∣ n % k := by
    convert hd using 1 <;> omega
  have hz : n % k = 0 := by
    by_contra hn
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd'
    omega
  exact Nat.dvd_of_mod_eq_zero hz

private theorem all_divide (n : ℕ) (hn : 25 ≤ n) (h : covered n = grid n) :
    ∀ k : ℕ, 0 < k → k ∣ n := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    suffices big : k * k ≤ n ∨ ∃ m : ℕ, k = m + 6 ∧ n = (m + 4) * (m + 5) by
      rcases big with hb | ⟨m, rfl, rfl⟩
      · have hkn : k ≤ n := le_trans (by simpa using Nat.mul_le_mul_right k hk) hb
        have hq := (Nat.le_div_iff_mul_le hk).2 hb
        exact divisor_of_small_remainder n k (quotient_dvd n k hk hkn h)
          (lt_of_lt_of_le (Nat.mod_lt _ hk) hq)
      · have hkn : m + 6 ≤ (m + 4) * (m + 5) := by nlinarith [Nat.zero_le (m * m)]
        have hh : (m + 4) * (m + 5) = (m + 3) * (m + 6) + 2 := by ring
        have hq : (m + 4) * (m + 5) / (m + 6) = m + 3 := by
          apply le_antisymm
          · have := (Nat.div_lt_iff_lt_mul hk).2
              (show (m + 4) * (m + 5) < (m + 3 + 1) * (m + 6) by nlinarith)
            omega
          · exact (Nat.le_div_iff_mul_le hk).2 (by omega)
        have hr := Nat.mod_add_div ((m + 4) * (m + 5)) (m + 6)
        rw [hq, Nat.mul_comm (m + 6)] at hr
        exact divisor_of_small_remainder _ _ (quotient_dvd _ _ hk hkn h) (by omega)
    by_cases hs : k ≤ 5
    · left
      exact le_trans (Nat.mul_le_mul hs hs) hn
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ k by omega)
      have hd₁ := ih (m + 4) (by omega) (by omega)
      have hd₂ := ih (m + 5) (by omega) (by omega)
      have hc : Nat.Coprime (m + 4) (m + 5) := by
        change Nat.Coprime (m + 4) (m + 4 + 1)
        rw [Nat.coprime_self_add_right]
        simp
      obtain ⟨t, ht⟩ := hc.mul_dvd_of_dvd_of_dvd hd₁ hd₂
      rcases t with _ | _ | t
      · simp at ht
        omega
      · right
        exact ⟨m, by omega, by simpa [Nat.add_comm] using ht⟩
      · left
        have hh := Nat.mul_le_mul_left ((m + 4) * (m + 5)) (show 2 ≤ t.succ.succ by omega)
        rw [← ht] at hh
        exact le_trans (by nlinarith [Nat.zero_le (m * m)]) hh

theorem OMA.solution : type_of% @OMA.S_oeis_a138808_c2.main := by
  intro n hn
  have hc : a n = (covered n).card := rfl
  have hs := Finset.card_le_card (covered_sub n)
  rw [grid_size, ← hc] at hs
  refine ⟨hs, ?_⟩
  by_cases hsmall : n < 25
  · interval_cases n <;> decide
  · have hn' : 25 ≤ n := by omega
    constructor
    · intro he
      have hg : covered n = grid n := Finset.eq_of_subset_of_card_le (covered_sub n) (by
        rw [grid_size, ← hc, he])
      have hd := all_divide n hn' hg (n + 1) (by omega)
      have := Nat.le_of_dvd (by omega : 0 < n) hd
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
