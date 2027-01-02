import OMAStatements.S_oeis_a051222_c2

open OMA.S_oeis_a051222_c2
open scoped Nat

private def relevant (k p : ℕ) : Prop := p.Prime ∧ ∃ d : ℕ, d ∣ k ∧ p = d + 1

private theorem relevant_iff {k p : ℕ} : relevant k p ↔ p.Prime ∧ (p - 1) ∣ k := by
  constructor
  · rintro ⟨hp, d, hd, rfl⟩
    simpa using And.intro hp hd
  · rintro ⟨hp, hd⟩
    exact ⟨hp, p - 1, hd, by have := hp.two_le; omega⟩

private def primes (k : ℕ) := (Finset.range (k + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ k

private theorem mem_primes {k p : ℕ} (hk : 0 < k) : p ∈ primes k ↔ relevant k p := by
  rw [primes, Finset.mem_filter, Finset.mem_range, ← relevant_iff]
  exact and_iff_right_of_imp (by
    rintro ⟨hp, d, hd, rfl⟩
    have := Nat.le_of_dvd hk hd
    omega)

private theorem sum_den (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, (1 : ℚ) / p).den = ∏ p ∈ s, p := by
  classical
  have hu (p : ℕ) (h : p.Prime) : ((1 : ℚ) / p).den = p := by simp [h.ne_zero]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    have hpp := hp p (Finset.mem_insert_self p s)
    have hs (q : ℕ) (hq : q ∈ s) := hp q (Finset.mem_insert_of_mem hq)
    rw [Finset.sum_insert hn, Finset.prod_insert hn]
    let a : ℚ := 1 / (p : ℚ)
    let b : ℚ := ∑ q ∈ s, (1 : ℚ) / q
    have ha : a.den = p := hu p hpp
    have hb : b.den = ∏ q ∈ s, q := ih hs
    have hc : p.Coprime b.den := by
      rw [hb]
      exact Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hpp (hs q hq)).mpr (fun h => hn (h ▸ hq))
    change (a + b).den = p * ∏ q ∈ s, q
    rw [← hb]
    apply Nat.dvd_antisymm
    · simpa [ha] using Rat.add_den_dvd a b
    · have h₁ := Rat.sub_den_dvd (a + b) b
      have h₂ := Rat.sub_den_dvd (a + b) a
      rw [add_sub_cancel_right, ha] at h₁
      rw [add_sub_cancel_left, ha] at h₂
      exact hc.mul_dvd_of_dvd_of_dvd (hc.dvd_mul_right.mp h₁) (hc.symm.dvd_mul_right.mp h₂)

private theorem den_even {k : ℕ} (he : Even k) :
    (bernoulli k).den = ∏ p ∈ primes k, p := by
  obtain ⟨t, ht⟩ := he
  have hk : k = 2 * t := by omega
  rw [hk]
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen t
  change (z : ℚ) = bernoulli (2 * t) + ∑ p ∈ primes (2 * t), (1 : ℚ) / p at hz
  rw [eq_sub_iff_add_eq.mpr hz.symm, Rat.intCast_sub_den]
  exact sum_den _ (fun p hp => (Finset.mem_filter.mp hp).2.1)

private theorem den_odd {k : ℕ} (hk : 1 < k) (ho : Odd k) : (bernoulli k).den = 1 := by
  simp [bernoulli_eq_zero_of_odd ho hk]

private theorem relevant_two (k : ℕ) : relevant k 2 := ⟨by decide, 1, one_dvd k, rfl⟩

private theorem relevant_three {k : ℕ} : relevant k 3 ↔ Even k := by
  rw [relevant_iff, even_iff_two_dvd]
  simp [Nat.prime_three]

private theorem first {k : ℕ} (hk : 1 ≤ k) :
    IsTerm k ↔ {p : ℕ | relevant k p} = {2, 3} := by
  classical
  by_cases he : Even k
  · rw [IsTerm, den_even he]
    constructor
    · intro h
      ext p
      change relevant k p ↔ p ∈ ({2, 3} : Set ℕ)
      constructor
      · intro hp
        have hd : p ∣ ∏ q ∈ primes k, q := Finset.dvd_prod_of_mem id ((mem_primes (by omega)).2 hp)
        rw [h] at hd
        change p ∣ 2 * 3 at hd
        rcases hp.1.dvd_mul.mp hd with hd | hd
        · simpa [(Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).mp hd]
        · simpa [(Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_three).mp hd]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact relevant_two k
        · exact relevant_three.mpr he
    · intro h
      have hf : primes k = {2, 3} := by
        ext p
        rw [mem_primes (by omega)]
        change p ∈ {q : ℕ | relevant k q} ↔ _
        rw [h]
        simp
      rw [hf]
      decide
  · have hn : ¬ IsTerm k := by
      rcases eq_or_lt_of_le hk with rfl | hk
      · change ¬ (bernoulli 1).den = 6
        rw [bernoulli_one, neg_div, Rat.neg_den]
        simp
      · simp [IsTerm, den_odd hk (Nat.not_even_iff_odd.mp he)]
    apply iff_of_false hn
    intro h
    apply he
    apply relevant_three.mp
    change 3 ∈ {p : ℕ | relevant k p}
    rw [h]
    simp

private theorem dvd_mul_split {n p d : ℕ} (hp : p.Prime) (hd : d ∣ n * p) :
    d ∣ n ∨ ∃ e, e ∣ n ∧ d = e * p := by
  obtain ⟨a, ha⟩ := hd
  have hb : p ∣ d * a := ha ▸ dvd_mul_left p n
  rcases hp.dvd_mul.mp hb with ⟨e, he⟩ | ⟨b, hb⟩
  · right
    refine ⟨e, ⟨a, ?_⟩, by rw [he, mul_comm]⟩
    apply mul_right_cancel₀ hp.ne_zero
    rw [ha, he]
    ac_rfl
  · left
    refine ⟨b, ?_⟩
    apply mul_right_cancel₀ hp.ne_zero
    rw [ha, hb]
    ac_rfl

private theorem same_den (n : ℕ) (hn : 2 ≤ n) :
    {m : ℕ | (bernoulli m).den = (bernoulli n).den}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro t
  by_cases he : Even n
  · obtain ⟨p, hp, hpt, hmod⟩ :=
      Nat.exists_prime_gt_modEq_one (k := (n + 1)!) t (Nat.factorial_ne_zero _)
    refine ⟨n * p, ?_, by nlinarith [hp.two_le]⟩
    change (bernoulli (n * p)).den = (bernoulli n).den
    rw [den_even (he.mul_right p), den_even he]
    congr 1
    ext q
    rw [mem_primes (Nat.mul_pos (by omega) hp.pos), mem_primes (by omega)]
    constructor
    · rintro ⟨hq, d, hd, rfl⟩
      rcases dvd_mul_split hp hd with hd | ⟨e, hed, rfl⟩
      · exact ⟨hq, d, hd, rfl⟩
      · have he0 : 0 < e := by
          by_contra h
          have : e = 0 := by omega
          subst e
          simp at hed
          omega
        have hf := Nat.dvd_factorial (Nat.succ_pos e)
          (Nat.succ_le_succ (Nat.le_of_dvd (by omega) hed))
        have hm := (hmod.mul_left e).add_right 1
        have hd' : e + 1 ∣ e * p + 1 := (hm.dvd_iff hf).mpr (by simp)
        have hlt : e + 1 < e * p + 1 := by nlinarith [hp.two_le]
        rcases (Nat.dvd_prime hq).mp hd' with h | h <;> omega
    · rintro ⟨hq, d, hd, rfl⟩
      exact ⟨hq, d, hd.trans (dvd_mul_right n p), rfl⟩
  · refine ⟨2 * t + 3, ?_, by omega⟩
    change (bernoulli (2 * t + 3)).den = (bernoulli n).den
    rw [den_odd (by omega) ⟨t + 1, by omega⟩,
      den_odd (by omega) (Nat.not_even_iff_odd.mp he)]

theorem OMA.solution : type_of% @OMA.S_oeis_a051222_c2.main := by
  refine ⟨fun k hk => first hk, same_den, ?_, ?_⟩
  · intro p hp hc
    apply (first (by have := hp.two_le; omega)).2
    ext q
    change relevant (2 * p) q ↔ q ∈ ({2, 3} : Set ℕ)
    have hp2 : p ≠ 2 := by omega
    constructor
    · rintro ⟨hq, d, hd, rfl⟩
      rcases dvd_mul_split hp hd with hd | ⟨e, he, rfl⟩
      · rcases (Nat.dvd_prime Nat.prime_two).mp hd with rfl | rfl <;> simp
      · rcases (Nat.dvd_prime Nat.prime_two).mp he with rfl | rfl
        · rw [one_mul] at *
          have ho := hp.odd_of_ne_two hp2
          have hd2 : 2 ∣ p + 1 := by obtain ⟨a, ha⟩ := ho; omega
          have := (Nat.dvd_prime hq).mp hd2
          have := hp.two_le
          omega
        · have hd3 : 3 ∣ 2 * p + 1 := by omega
          have := (Nat.dvd_prime hq).mp hd3
          have := hp.two_le
          omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact relevant_two _
      · exact relevant_three.mpr ⟨p, by omega⟩
  · intro k hk h2
    have hk0 : k ≠ 0 := by rintro rfl; simp [IsTerm, bernoulli_zero] at hk
    have hs := (first (by omega)).mp hk
    have only (p : ℕ) (hp : relevant k p) : p = 2 ∨ p = 3 := by
      have hm : p ∈ {p : ℕ | relevant k p} := hp
      simpa [hs] using hm
    have he : Even k := relevant_three.mp (show 3 ∈ {p : ℕ | relevant k p} by rw [hs]; simp)
    refine ⟨he, ?_⟩
    intro m hm
    have hm0 : m ≠ 0 := by rintro rfl; simp_all
    have h4 : ¬ 4 ∣ k := fun h => by have := only 5 ⟨by decide, 4, h, rfl⟩; omega
    have h6 : ¬ 6 ∣ k := fun h => by have := only 7 ⟨by decide, 6, h, rfl⟩; omega
    have h8 : ¬ 2 ^ 3 ∣ m := fun h => h4 (hm ▸ dvd_trans (by decide : 4 ∣ Nat.totient 8)
      (Nat.totient_dvd_of_dvd h))
    have h9 : ¬ 3 ^ 2 ∣ m := fun h => h6 (hm ▸ dvd_trans (by decide : 6 ∣ Nat.totient 9)
      (Nat.totient_dvd_of_dvd h))
    have hd : m ∣ 12 := by
      apply (Nat.factorization_le_iff_dvd hm0 (by decide : 12 ≠ 0)).mp
      intro p
      by_cases hp : p.Prime ∧ p ∣ m
      · have hr : relevant k p := relevant_iff.mpr
          ⟨hp.1, by rw [← Nat.totient_prime hp.1, ← hm]; exact Nat.totient_dvd_of_dvd hp.2⟩
        rcases only p hr with rfl | rfl
        · have hh := mt ((Nat.prime_two.pow_dvd_iff_le_factorization hm0).mpr) h8
          have hb := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 12 ≠ 0)).mp
            (by decide : 2 ^ 2 ∣ 12)
          omega
        · have hh := mt ((Nat.prime_three.pow_dvd_iff_le_factorization hm0).mpr) h9
          have hb := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 12 ≠ 0)).mp
            (by decide : 3 ^ 1 ∣ 12)
          omega
      · have hz := (Nat.factorization_eq_zero_iff m p).mpr (by tauto)
        simp [hz]
    have hle : k ≤ 4 := by
      have hd' : k ∣ 4 := by
        rw [← hm]
        exact Nat.totient_dvd_of_dvd hd
      exact Nat.le_of_dvd (by decide) hd'
    obtain ⟨a, ha⟩ := he
    have hn4 : ¬ 4 ∣ k := h4
    omega
