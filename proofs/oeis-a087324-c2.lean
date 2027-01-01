import OMAStatements.S_oeis_a087324_c2

open OMA.S_oeis_a087324_c2

private def rep : ℕ → ℕ
  | 0 => 0
  | d + 1 => 10 * rep d + 1

private theorem rep_eq (d : ℕ) : 9 * rep d + 1 = 10 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [rep, pow_succ]; omega

private theorem rep_mod (k : ℕ) :
    rep (6 * k + 1) % 2 = 1 ∧ rep (6 * k + 1) % 7 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 6 * (k + 1) + 1 = (6 * k + 1) + 6 by omega]
    have hstep (j : ℕ) : rep (j + 6) = 1000000 * rep j + 111111 := by
      simp only [rep]
      omega
    rw [hstep]
    omega

private theorem sig_mul_prime {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0)
    (hpr : ¬ p ∣ r) : sig (p * r) = 1 ::ₘ sig r := by
  classical
  have hfac := Nat.factorization_mul hp.ne_zero hr
  have hsupport : (p * r).primeFactors = insert p r.primeFactors := by
    rw [Nat.primeFactors_mul hp.ne_zero hr, hp.primeFactors]
    simp
  have hn : p ∉ r.primeFactors := fun h => hpr (Nat.dvd_of_mem_primeFactors h)
  unfold sig
  rw [hsupport, Finset.insert_val_of_notMem hn, Multiset.map_cons]
  congr 1
  · simp [hfac, hp.factorization, Nat.factorization_eq_zero_of_not_dvd hpr]
  · apply Multiset.map_congr rfl
    intro q hq
    have hpq : p ≠ q := fun h => hn (h ▸ hq)
    simp [hfac, hp.factorization, hpq, Ne.symm hpq]

private theorem square_of_sig {n : ℕ} (hn : n ≠ 0)
    (hs : sig n = {2}) : ∃ a : ℕ, n = a ^ 2 := by
  classical
  have hc : n.primeFactors.card = 1 := by
    change n.primeFactors.val.card = 1
    have h := congrArg Multiset.card hs
    simp only [sig, Multiset.card_map, Multiset.card_singleton] at h
    exact h
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
  have hp2 : n.factorization p = 2 := by
    simpa [sig, hp] using hs
  refine ⟨p, ?_⟩
  calc
    n = n.primeFactors.prod (fun q => q ^ n.factorization q) :=
      Nat.prod_primeFactors_pow_factorization hn
    _ = p ^ 2 := by simp [hp, hp2]

theorem OMA.solution : type_of% @OMA.S_oeis_a087324_c2.main := by
  constructor
  · apply Set.infinite_of_forall_exists_gt
    intro k
    let d := 6 * k + 1
    let r := rep d
    have hr : 0 < r := by simp only [r, d, rep]; omega
    have he := rep_eq d
    have hb : 10 ^ (6 * k) ≤ 2 * r := by
      change 9 * r + 1 = 10 ^ (6 * k + 1) at he
      rw [pow_succ] at he
      omega
    have hlt : 2 * r < 10 ^ d := by omega
    have hd : (Nat.digits 10 (2 * r)).length = d := by
      apply le_antisymm
      · exact (Nat.digits_length_le_iff (by decide) _).2 hlt
      · have h := (Nat.lt_digits_length_iff (by decide) _).2 hb
        dsimp [d]
        omega
    have hcomp : comp9 (2 * r) = 7 * r := by
      unfold comp9
      rw [hd]
      omega
    have hm : r % 2 = 1 ∧ r % 7 = 1 := rep_mod k
    refine ⟨2 * r, ⟨by omega, by rw [hcomp]; omega, ?_⟩, ?_⟩
    · rw [hcomp, sig_mul_prime (by decide : Nat.Prime 2) (by omega) (by omega),
        sig_mul_prime (by decide : Nat.Prime 7) (by omega) (by omega)]
    · have hpow : k < 10 ^ (6 * k) := by
        calc
          k < 2 ^ k := Nat.lt_two_pow_self
          _ ≤ 10 ^ (6 * k) := by gcongr <;> omega
      omega
  · intro h
    obtain ⟨n, ⟨hn, hc, he⟩, hs⟩ := h {2} (by simp) (by simp)
    obtain ⟨a, ha⟩ := square_of_sig (by omega : n ≠ 0) hs
    obtain ⟨b, hb⟩ := square_of_sig (by omega : comp9 n ≠ 0) (he.symm.trans hs)
    let d := (Nat.digits 10 n).length
    have hd : n < 10 ^ d := by
      exact Nat.lt_base_pow_length_digits (by decide)
    have hab : a ^ 2 + b ^ 2 = 10 ^ d - 1 := by
      change 1 ≤ 10 ^ d - 1 - n at hc
      change 10 ^ d - 1 - n = b ^ 2 at hb
      omega
    have hap : 0 < a := by by_contra! h; simp [show a = 0 by omega] at ha; omega
    have hbp : 0 < b := by by_contra! h; simp [show b = 0 by omega] at hb; omega
    have hdz : d ≠ 0 := by intro hh; rw [hh, pow_zero] at hd; omega
    by_cases h1 : d = 1
    · rw [h1] at hab
      norm_num at hab
      have bound (x : ℕ) (hx : x ^ 2 ≤ 9) : x ≤ 3 := by
        by_contra! hl
        have hh := Nat.pow_le_pow_left (show 4 ≤ x by omega) 2
        norm_num at hh
        omega
      have hal := bound a (by omega)
      have hbl := bound b (by omega)
      interval_cases a <;> interval_cases b <;> norm_num at hab
    · have hh : 2 ≤ d := by omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hh
      rw [hj, pow_add] at hab
      have hmod : (a ^ 2 + b ^ 2) % 4 = 3 := by
        have ht : 0 < 10 ^ j := by positivity
        norm_num at hab
        omega
      have sqmod (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod]
        have hx := Nat.mod_lt x (by decide : 0 < 4)
        interval_cases (x % 4) <;> decide
      rw [Nat.add_mod] at hmod
      rcases sqmod a with ha' | ha' <;> rcases sqmod b with hb' | hb' <;>
        rw [ha', hb'] at hmod <;> norm_num at hmod
