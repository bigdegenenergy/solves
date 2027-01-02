import OMAStatements.S_oeis_a059686_c2

open OMA.S_oeis_a059686_c2

private theorem choiceBound {n k : ℕ} (h : HasChoice n k) : k ≤ n + 1 := by
  obtain ⟨f, hf, hi⟩ := h
  have hcard := Finset.card_le_card_of_injOn (fun i => (f i + 1) / 2)
    (s := Finset.Icc 1 k) (t := Finset.Icc 1 ((n + k + 1) / 2))
    (by
      intro i hi
      have hp := (hf i hi).1.two_le
      have hd := Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hi).1; omega)
        (hf i hi).2
      have hik := (Finset.mem_Icc.mp hi).2
      change (f i + 1) / 2 ∈ Finset.Icc 1 ((n + k + 1) / 2)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (by
      intro i hi' j hj' he
      apply hi hi' hj'
      change (f i + 1) / 2 = (f j + 1) / 2 at he
      have hp := (hf i hi').1
      have hq := (hf j hj').1
      have := hp.eq_two_or_odd
      have := hq.eq_two_or_odd
      have := hp.two_le
      have := hq.two_le
      omega)
  simp only [Nat.card_Icc] at hcard
  omega

private theorem greatest (n : ℕ) : IsGreatest {k | HasChoice n k} (a n) := by
  have hb : BddAbove {k | HasChoice n k} := ⟨n + 1, fun _ h => choiceBound h⟩
  have hn : ({k | HasChoice n k} : Set ℕ).Nonempty := ⟨0, by
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro i hi
      have := Finset.mem_Icc.mp hi
      omega
    · intro i hi
      have := Finset.mem_Icc.mp hi
      omega⟩
  exact ⟨Nat.sSup_mem hn hb, fun _ h => le_csSup hb h⟩

private theorem largePower {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k)
    (h : (k - 1) ^ Nat.primeCounting (k - 1) < m) :
    ∃ p, p.Prime ∧ k ≤ p ^ m.factorization p ∧ p ^ m.factorization p ∣ m := by
  by_contra! hn
  have hsmall (p : ℕ) (hp : p ∈ m.primeFactors) : p ^ m.factorization p ≤ k - 1 := by
    have hh := hn p (Nat.prime_of_mem_primeFactors hp)
    have hnot : ¬ k ≤ p ^ m.factorization p := fun hle => hh hle (Nat.ordProj_dvd m p)
    omega
  have hsub : m.primeFactors ⊆ (Finset.range k).filter Nat.Prime := by
    intro p hp
    have hpos : 0 < m.factorization p := Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (show p ∈ m.factorization.support from hp))
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hle : p ≤ p ^ m.factorization p := by
      simpa using (Nat.pow_le_pow_right hprime.pos hpos : p ^ 1 ≤ p ^ m.factorization p)
    have hh := hsmall p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
  have hc : m.primeFactors.card ≤ Nat.primeCounting (k - 1) := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    rw [show k - 1 + 1 = k by omega]
    exact Finset.card_le_card hsub
  have hp : m ≤ (k - 1) ^ m.primeFactors.card := calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hm)).symm
    _ ≤ ∏ _p ∈ m.primeFactors, (k - 1) := Finset.prod_le_prod' hsmall
    _ = _ := by simp
  exact (not_lt_of_ge (hp.trans (Nat.pow_le_pow_right (by omega) hc))) h

private theorem largeChoice {n k : ℕ} (hk : 1 ≤ k)
    (h : (k - 1) ^ Nat.primeCounting (k - 1) ≤ n) : HasChoice n k := by
  classical
  by_cases hk2 : 2 ≤ k
  swap
  · obtain rfl : k = 1 := by omega
    have hn : n + 1 ≠ 1 := by simp [Nat.primeCounting_zero] at h; omega
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
    refine ⟨fun _ => p, ?_, ?_⟩
    · intro i hi
      have := Finset.mem_Icc.mp hi
      obtain rfl : i = 1 := by omega
      exact ⟨hp, hd⟩
    · intro i hi j hj _
      have := Finset.mem_Icc.mp hi
      have := Finset.mem_Icc.mp hj
      omega
  have H (i : ℕ) (hi : i ∈ Finset.Icc 1 k) :=
    largePower (m := n + i) (by have := (Finset.mem_Icc.mp hi).1; omega)
      hk2 (lt_of_le_of_lt h (by have := (Finset.mem_Icc.mp hi).1; omega))
  let f (i : ℕ) := if hi : i ∈ Finset.Icc 1 k then (H i hi).choose else 2
  have F (i : ℕ) (hi : i ∈ Finset.Icc 1 k) :
      (f i).Prime ∧ k ≤ f i ^ (n + i).factorization (f i) ∧
        f i ^ (n + i).factorization (f i) ∣ n + i := by
    simpa only [f, dif_pos hi] using (H i hi).choose_spec
  refine ⟨f, fun i hi => ⟨(F i hi).1, dvd_trans ?_ (F i hi).2.2⟩, ?_⟩
  · apply dvd_pow_self
    intro he
    have hh := (F i hi).2.1
    rw [he, pow_zero] at hh
    omega
  · intro i hi j hj he
    by_contra hij
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    have A := (F i hi).2
    have B := (F j hj).2
    rw [← he] at B
    have clash (d : ℕ) (hd : k ≤ d) (di : d ∣ n + i) (dj : d ∣ n + j) : False := by
      rcases lt_or_gt_of_ne hij with hl | hl
      · have hx := Nat.le_of_dvd (show 0 < n + j - (n + i) by omega) (Nat.dvd_sub dj di)
        omega
      · have hx := Nat.le_of_dvd (show 0 < n + i - (n + j) by omega) (Nat.dvd_sub di dj)
        omega
    rcases le_total ((n + i).factorization (f i)) ((n + j).factorization (f i)) with hl | hl
    · exact clash _ A.1 A.2 ((pow_dvd_pow _ hl).trans B.2)
    · exact clash _ B.1 ((pow_dvd_pow _ hl).trans A.2) B.2

private theorem smallOne : HasChoice 1 2 := by
  refine ⟨fun i => i + 1, ?_, ?_⟩
  · intro i hi
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
    interval_cases i <;> decide
  · intro i hi j hj h
    change i + 1 = j + 1 at h
    omega

private theorem smallTwo : HasChoice 2 3 := by
  refine ⟨fun i => if i = 2 then 2 else i + 2, ?_, ?_⟩
  · intro i hi
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
    interval_cases i <;> decide
  · intro i hi j hj h
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    interval_cases i <;> interval_cases j <;> norm_num at *

private theorem smallThree : HasChoice 3 4 := by
  refine ⟨fun i => if i = 1 then 2 else if i = 3 then 3 else i + 3, ?_, ?_⟩
  · intro i hi
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
    interval_cases i <;> decide
  · intro i hi j hj h
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    interval_cases i <;> interval_cases j <;> norm_num at *

private theorem smallFour : HasChoice 4 4 := by
  refine ⟨fun i => if i = 2 then 3 else if i = 4 then 2 else i + 4, ?_, ?_⟩
  · intro i hi
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
    interval_cases i <;> decide
  · intro i hi j hj h
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    interval_cases i <;> interval_cases j <;> norm_num at *

private theorem noFive : ¬ HasChoice 4 5 := by
  rintro ⟨f, hf, hi⟩
  have hd (i : ℕ) (h : i ∈ Finset.Icc 1 5) :
      (f i).Prime ∧ f i ∣ 4 + i ∧ f i ≤ 4 + i :=
    ⟨(hf i h).1, (hf i h).2, Nat.le_of_dvd (by omega) (hf i h).2⟩
  have hp (p : ℕ) (h : p.Prime ∧ p ∣ 6 ∧ p ≤ 6) : p = 2 ∨ p = 3 := by
    have := h.2.2
    interval_cases p <;> revert h <;> decide
  have hq (p : ℕ) (h : p.Prime ∧ p ∣ 8 ∧ p ≤ 8) : p = 2 := by
    have := h.2.2
    interval_cases p <;> revert h <;> decide
  have hr (p : ℕ) (h : p.Prime ∧ p ∣ 9 ∧ p ≤ 9) : p = 3 := by
    have := h.2.2
    interval_cases p <;> revert h <;> decide
  rcases hp (f 2) (hd 2 (by decide)) with h | h
  · have hh := hi (show 2 ∈ Finset.Icc 1 5 by decide)
      (show 4 ∈ Finset.Icc 1 5 by decide) (h.trans (hq (f 4) (hd 4 (by decide))).symm)
    omega
  · have hh := hi (show 2 ∈ Finset.Icc 1 5 by decide)
      (show 5 ∈ Finset.Icc 1 5 by decide) (h.trans (hr (f 5) (hd 5 (by decide))).symm)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a059686_c2.main := by
  have hb (n : ℕ) : a n ≤ n + 1 := choiceBound (greatest n).1
  have hl (n k : ℕ) (hk : 1 ≤ k)
      (h : (k - 1) ^ Nat.primeCounting (k - 1) ≤ n) : k ≤ a n :=
    (greatest n).2 (largeChoice hk h)
  refine ⟨fun n _ => ⟨greatest n, hb n⟩, fun n k _ => hl n k, ?_, ?_⟩
  · refine Filter.tendsto_atTop.mpr fun k => ?_
    filter_upwards [Filter.eventually_ge_atTop ((k - 1) ^ Nat.primeCounting (k - 1))] with n hn
    by_cases hk : 1 ≤ k
    · exact hl n k hk hn
    · omega
  have h1 := (greatest 1).2 smallOne
  have h2 := (greatest 2).2 smallTwo
  have h3 := (greatest 3).2 smallThree
  have h4 := (greatest 4).2 smallFour
  have h4' : a 4 ≠ 5 := fun he => noFive (he ▸ (greatest 4).1)
  exact ⟨by have := hb 1; omega, by have := hb 2; omega,
    by have := hb 3; omega, by have := hb 4; omega⟩
