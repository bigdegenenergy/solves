import OMAStatements.S_oeis_a007508_c2

open OMA.S_oeis_a007508_c2

private theorem range_step (x : ℕ) (hx : 1 ≤ x) :
    Finset.Icc 1 (x + 1) = insert (x + 1) (Finset.Icc 1 x) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private theorem count_step (x : ℕ) :
    Nat.primeCounting (x + 1) = Nat.primeCounting x +
      if Nat.Prime (x + 1) then 1 else 0 := by
  exact Nat.count_succ Nat.Prime (x + 1)

private theorem filtered_step (x : ℕ) (hx : 1 ≤ x) (P : ℕ → Prop)
    [DecidablePred P] :
    ((Finset.Icc 1 (x + 1)).filter P).card =
      ((Finset.Icc 1 x).filter P).card + if P (x + 1) then 1 else 0 := by
  rw [range_step x hx, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

private theorem general_count (g x : ℕ) (hg : 0 < g) (hx : 1 ≤ x) :
    (pairsUpTo g x : ℤ) = qcc g x
      - ((x : ℤ) - Nat.primeCounting x - Nat.primeCounting (x + g)
          + (Nat.primeCounting (g + 1) - 1)) := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases h : x = 0
    · subst x
      simp [pairsUpTo, qcc, Composite, Nat.not_prime_one, Finset.filter_singleton,
        Nat.add_comm 1 g]
    · have hx' : 1 ≤ x := by omega
      have ih' := ih hx'
      have he : x + 1 + g = x + g + 1 := by omega
      have hc : Composite (x + 1) ↔ ¬ (x + 1).Prime := by
        simp [Composite, show 1 < x + 1 by omega]
      have hcg : Composite (x + g + 1) ↔ ¬ (x + g + 1).Prime := by
        simp [Composite, show 1 < x + g + 1 by omega]
      unfold pairsUpTo qcc at ih' ⊢
      rw [filtered_step x hx', filtered_step x hx', he, count_step x, count_step (x + g)]
      try rw [he]
      by_cases p : (x + 1).Prime <;> by_cases q : (x + g + 1).Prime <;>
        simp only [hc, hcg, p, q, not_true_eq_false, not_false_eq_true,
          and_self, false_and, and_false, if_true, if_false, Nat.cast_add,
          Nat.cast_one, add_zero] <;> omega

private theorem twin_bound (n : ℕ) (hn : 1 ≤ n) :
    a n = pairsUpTo 2 (10 ^ n) := by
  have hten : 10 ≤ (10 : ℕ) ^ n := by
    exact Nat.le_self_pow (by omega) 10
  have htwo : (10 : ℕ) ^ n % 2 = 0 := by
    rw [Nat.pow_mod]
    simp [zero_pow (show n ≠ 0 by omega)]
  have hthree : (10 : ℕ) ^ n % 3 = 1 := by
    rw [Nat.pow_mod]
    simp
  have hlarge : ∀ k : ℕ, k.Prime → 10 ^ n - 1 ≤ k →
      k ≤ 10 ^ n → False := by
    intro k hk lo hi
    rcases (show k = 10 ^ n - 1 ∨ k = 10 ^ n by omega) with h | h
    · have hd : 3 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
      rcases (Nat.dvd_prime hk).mp hd with h' | h' <;> omega
    · have hd : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
      rcases (Nat.dvd_prime hk).mp hd with h' | h' <;> omega
  unfold a pairsUpTo
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, h, h', hh⟩
    exact ⟨⟨h.one_lt.le, hp.le⟩, h, h'⟩
  · rintro ⟨⟨_, hp⟩, h, h'⟩
    have hh : p + 2 < 10 ^ n := by
      by_contra! hg
      rcases (show p + 2 = 10 ^ n ∨ 10 ^ n - 1 ≤ p by omega) with he | he
      · exact hlarge _ h' (by omega) (by omega)
      · exact hlarge _ h he hp
    exact ⟨by omega, h, h', hh⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a007508_c2.main := by
  have hp3 : Nat.primeCounting 3 = 2 := by decide
  have hp5 : Nat.primeCounting 5 = 3 := by decide
  refine ⟨?_, general_count, ?_, by decide, by decide⟩
  · intro n hn
    rw [twin_bound n hn]
    have h := general_count 2 (10 ^ n) (by decide) (Nat.succ_le_of_lt (show 0 < (10 : ℕ) ^ n by positivity))
    simpa [hp3, Nat.cast_pow] using h
  · intro g x _ hg hx
    have h := general_count g x (by omega) hx
    have hh := Nat.monotone_primeCounting (show 5 ≤ g + 1 by omega)
    rw [hp5] at hh
    have hle : pairsBelow g x ≤ pairsUpTo g x := by
      unfold pairsBelow pairsUpTo
      apply Finset.card_le_card
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.2.1.one_lt.le, hp.1.le⟩, hp.2⟩
    constructor <;> omega
