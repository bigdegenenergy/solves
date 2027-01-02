import OMAStatements.S_oeis_a058249_c2

open OMA.S_oeis_a058249_c2
open scoped BigOperators

private theorem gap_witness (n : ℕ) (hn : 1 ≤ n) :
    ∃ p q : ℕ, IsLeast {p : ℕ | p.Prime ∧ 2 ^ n ≤ p} p ∧
      IsGreatest {q : ℕ | q.Prime ∧ q ≤ 2 ^ n} q ∧ a n = p - q := by
  have ht : 2 ≤ (2 : ℕ) ^ n := by
    calc
      2 = (2 : ℕ) ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hn
  have hp : ({p : ℕ | p.Prime ∧ 2 ^ n ≤ p} : Set ℕ).Nonempty := by
    obtain ⟨p, hle, hprime⟩ := Nat.exists_infinite_primes (2 ^ n)
    exact ⟨p, hprime, hle⟩
  have hq : ({q : ℕ | q.Prime ∧ q ≤ 2 ^ n} : Set ℕ).Nonempty :=
    ⟨2, Nat.prime_two, ht⟩
  have hb : BddAbove ({q : ℕ | q.Prime ∧ q ≤ 2 ^ n} : Set ℕ) :=
    ⟨2 ^ n, fun _ hx => hx.2⟩
  exact ⟨_, _, isLeast_csInf hp, ⟨Nat.sSup_mem hq hb, fun _ hx => le_csSup hb hx⟩, rfl⟩

private theorem gap_value (n p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hl : 2 ^ n ≤ p) (hr : q ≤ 2 ^ n)
    (hup : ∀ x, 2 ^ n ≤ x → x < p → ¬ x.Prime)
    (hdown : ∀ x, q < x → x ≤ 2 ^ n → ¬ x.Prime) :
    a n = p - q := by
  have hleast : IsLeast {x : ℕ | x.Prime ∧ 2 ^ n ≤ x} p :=
    ⟨⟨hp, hl⟩, fun x hx => le_of_not_gt fun h => hup x hx.2 h hx.1⟩
  have hgreat : IsGreatest {x : ℕ | x.Prime ∧ x ≤ 2 ^ n} q :=
    ⟨⟨hq, hr⟩, fun x hx => le_of_not_gt fun h => hdown x h hx.2 hx.1⟩
  unfold a
  rw [hleast.csInf_eq, hgreat.csSup_eq]

private theorem gap_large (K N : ℕ) : ∃ n > N, K < a n := by
  let b := N + K + 2
  let m := ∏ j ∈ Finset.range (K + 1), (2 ^ b + 2 * j + 1 : ℕ)
  have hb : 1 ≤ b := by dsimp [b]; omega
  have he : Even ((2 : ℕ) ^ b) := even_two.pow_of_ne_zero (by omega)
  have hall : ∀ l : ℕ, Odd (∏ j ∈ Finset.range l, (2 ^ b + 2 * j + 1 : ℕ)) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.prod_range_succ]
      refine ih.mul ?_
      obtain ⟨t, ht⟩ := he
      exact ⟨t + l, by omega⟩
  have hm : Odd m := hall (K + 1)
  have hc : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  let n := b + m.totient
  have hn : b < n := by
    have := Nat.totient_pos.mpr hm.pos
    dsimp [n]
    omega
  have hmod : (2 : ℕ) ^ n ≡ 2 ^ b [MOD m] := by
    dsimp [n]
    rw [pow_add]
    simpa using (Nat.ModEq.pow_totient hc).mul_left (2 ^ b)
  have hlt : (2 : ℕ) ^ b < 2 ^ n := Nat.pow_lt_pow_right (by decide) hn
  have hbase : 4 ≤ (2 : ℕ) ^ b := by
    exact Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 2 ≤ b by dsimp [b]; omega)
  obtain ⟨p, q, hp, hq, ha⟩ := gap_witness n (by omega)
  refine ⟨n, by dsimp [b] at hn; omega, ?_⟩
  by_contra! h
  have hpl : 2 ^ n ≤ p := hp.1.2
  have hql : q ≤ 2 ^ n := hq.1.2
  let j := p - 2 ^ n
  have hj : j ≤ K := by dsimp [j]; omega
  have hpeq : p = 2 ^ n + j := by dsimp [j]; omega
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.1.1.odd_of_ne_two (by omega))
  have hne : Even ((2 : ℕ) ^ n) := even_two.pow_of_ne_zero (by omega)
  obtain ⟨t, ht⟩ := hne
  have hjodd : j = 2 * (j / 2) + 1 := by omega
  let d := 2 ^ b + 2 * (j / 2) + 1
  have hdm : d ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
  have hdmod := (hmod.of_dvd hdm).add_right j
  have hdp : d ∣ p := by
    rw [hpeq]
    have heq : (2 : ℕ) ^ b + j = d := by dsimp [d]; omega
    rw [heq] at hdmod
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hdmod)
  rcases (Nat.dvd_prime hp.1.1).mp hdp with h1 | h2
  · dsimp [d] at h1
    omega
  · dsimp [d] at h2
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a058249_c2.main := by
  refine ⟨gap_witness, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · apply gap_value 1 2 2 <;>
      first
      | norm_num <;> done
      | intro x h1 h2
        norm_num at h1 h2
        first | omega | interval_cases x <;> norm_num
  · apply gap_value 2 5 3 <;>
      first
      | norm_num <;> done
      | intro x h1 h2
        norm_num at h1 h2
        first | omega | interval_cases x <;> norm_num
  · apply gap_value 3 11 7 <;>
      first
      | norm_num <;> done
      | intro x h1 h2
        norm_num at h1 h2
        first | omega | interval_cases x <;> norm_num
  · apply gap_value 9 521 509 <;>
      first
      | norm_num <;> done
      | intro x h1 h2
        norm_num at h1 h2
        first | omega | interval_cases x <;> norm_num
  · intro K
    apply Set.infinite_of_not_bddAbove
    intro hb
    obtain ⟨N, hN⟩ := hb
    obtain ⟨n, hn, hk⟩ := gap_large K N
    exact (not_le_of_gt hn) (hN hk)
  · intro n hn
    obtain ⟨p, q, hp, hq, ha⟩ := gap_witness n (by omega)
    let x := (2 : ℕ) ^ n
    have hx : 8 ≤ x := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hn
    have he : Even x := even_two.pow_of_ne_zero (by omega)
    obtain ⟨u, hu⟩ := he
    have hpge : x ≤ p := hp.1.2
    have hqle : q ≤ x := hq.1.2
    have hpt : p % 2 = 1 := Nat.odd_iff.mp (hp.1.1.odd_of_ne_two (by omega))
    have hqt : q % 2 = 1 := by
      have h3 : 3 ≤ q := hq.2 (show Nat.Prime 3 ∧ 3 ≤ x from ⟨by decide, by omega⟩)
      exact Nat.odd_iff.mp (hq.1.1.odd_of_ne_two (by omega))
    rw [ha]
    constructor
    · exact ⟨(p - q) / 2, by omega⟩
    · by_contra! h
      have hp1 : p = x + 1 := by omega
      have hq1 : q + 1 = x := by omega
      have hx3 : x % 3 ≠ 0 := by
        intro hz
        have hd : 3 ∣ (2 : ℕ) ^ n := Nat.dvd_of_mod_eq_zero hz
        have := (show Nat.Prime 3 by decide).dvd_of_dvd_pow hd
        norm_num at this
      have hd : 3 ∣ p ∨ 3 ∣ q := by
        have hbound : x % 3 < 3 := Nat.mod_lt _ (by decide)
        have hcases : x % 3 = 1 ∨ x % 3 = 2 := by omega
        simp only [Nat.dvd_iff_mod_eq_zero]
        rcases hcases with h1 | h2
        · right
          have hmod := congrArg (fun k : ℕ => k % 3) hq1
          change (q + 1) % 3 = x % 3 at hmod
          rw [Nat.add_mod q 1 3, h1] at hmod
          have hr : q % 3 < 3 := Nat.mod_lt _ (by decide)
          interval_cases (q % 3) <;> simp_all
        · left
          rw [hp1, Nat.add_mod x 1 3, h2]
      rcases hd with hd | hd
      · rcases (Nat.dvd_prime hp.1.1).mp hd with h | h <;> omega
      · rcases (Nat.dvd_prime hq.1.1).mp hd with h | h <;> omega
  · intro n hn
    obtain ⟨p, q, hp, hq, ha⟩ := gap_witness n (by omega)
    let y := (2 : ℕ) ^ (n - 1)
    have hy : 0 < y := by dsimp [y]; positivity
    have hxy : (2 : ℕ) ^ n = 2 * y := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ, mul_comm]
    obtain ⟨r, hr, hry, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul y (by omega)
    obtain ⟨s, hs, hsx, hs2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * y) (by omega)
    have hq' : r ≤ q := hq.2 ⟨hr, by omega⟩
    have hp' : p ≤ s := hp.2 ⟨hs, by omega⟩
    rw [ha]
    change p - q < 3 * y
    omega
