import OMAStatements.S_mse_3268475_c2

open OMA.S_mse_3268475_c2

private theorem trajectory (es : List ℕ) (n m : ℕ) (h : path es n m) :
    2 ^ es.sum * m = n * 3 ^ es.length + tcr es := by
  induction es generalizing n with
  | nil =>
    change n = m at h
    subst m
    simp [tcr]
  | cons e es ih =>
    change Odd n ∧ ∃ q, 2 ^ e * q = 3 * n + 1 ∧ path es q m at h
    obtain ⟨_, q, hq, hp⟩ := h
    simp only [List.sum_cons, List.length_cons, tcr, pow_add, pow_one]
    calc
      2 ^ e * 2 ^ es.sum * m = 2 ^ e * (2 ^ es.sum * m) := by ring
      _ = 2 ^ e * (q * 3 ^ es.length + tcr es) := by rw [ih q hp]
      _ = (2 ^ e * q) * 3 ^ es.length + 2 ^ e * tcr es := by ring
      _ = _ := by rw [hq]; ring

private theorem inverse_two (n : ℕ) (hn : Odd n) (s : ℕ) :
    2 ^ s * ((n + 1) / 2) ^ s ≡ 1 [MOD n] := by
  have h : 2 * ((n + 1) / 2) = n + 1 := by
    obtain ⟨k, hk⟩ := hn
    omega
  have hm : 2 * ((n + 1) / 2) ≡ 1 [MOD n] := by
    rw [h]
    simp [Nat.ModEq, Nat.add_mod]
  simpa only [mul_pow, one_pow] using hm.pow s

private theorem solve_congruence (n : ℕ) (hn : Odd n) (es : List ℕ) (χ : ℕ) :
    (2 ^ es.sum * χ ≡ tcr es [MOD n]) ↔
    (χ ≡ ((n + 1) / 2) ^ es.sum * tcr es [MOD n]) := by
  have hi := inverse_two n hn es.sum
  have cancel := fun x : ℕ => hi.mul (Nat.ModEq.refl x)
  constructor
  · intro h
    calc
      χ ≡ (2 ^ es.sum * ((n + 1) / 2) ^ es.sum) * χ [MOD n] := by
        simpa only [one_mul] using (cancel χ).symm
      _ = ((n + 1) / 2) ^ es.sum * (2 ^ es.sum * χ) := by ring
      _ ≡ ((n + 1) / 2) ^ es.sum * tcr es [MOD n] :=
        (Nat.ModEq.refl _).mul h
  · intro h
    calc
      2 ^ es.sum * χ ≡ 2 ^ es.sum * (((n + 1) / 2) ^ es.sum * tcr es) [MOD n] :=
        (Nat.ModEq.refl _).mul h
      _ = (2 ^ es.sum * ((n + 1) / 2) ^ es.sum) * tcr es := by ring
      _ ≡ tcr es [MOD n] := by simpa only [one_mul] using cancel (tcr es)

theorem OMA.solution : type_of% @OMA.S_mse_3268475_c2.main := by
  refine ⟨solve_congruence, ?_, ?_⟩
  · intro es n m hp
    have ht := trajectory es n m hp
    refine ⟨ht, ?_⟩
    intro hn χ
    have hm : 2 ^ es.sum * m ≡ tcr es [MOD n] := by
      rw [ht]
      simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod]
    have hs := (solve_congruence n hn es m).mp hm
    exact (solve_congruence n hn es χ).trans
      ⟨fun h => h.trans hs.symm, fun h => h.trans hs⟩
  · refine ⟨5, by decide, by decide, ?_⟩
    intro B
    let es : List ℕ := [4, 2, 2, 2, 2 + 4 * (B + 1)]
    have hl : es.length = 5 := rfl
    have hs : es.sum = 12 + 4 * (B + 1) := by
      simp [es, List.sum_cons]
      omega
    have ht : tcr es = 2881 := by
      simp [es, tcr]
    have hp : 2 ^ es.sum = 4096 * 16 ^ (B + 1) := by
      rw [hs, pow_add, pow_mul]
      rfl
    have hh : 1 ≤ 16 ^ B := Nat.one_le_pow B 16 (by decide)
    have hgt : 4096 < 2 ^ es.sum := by
      rw [hp, pow_succ]
      omega
    have hmod : 2 ^ es.sum ≡ tcr es [MOD 5] := by
      rw [hp, ht]
      have h : 16 ≡ 1 [MOD 5] := by decide
      have h' := (Nat.ModEq.refl 4096).mul (h.pow (B + 1))
      have he : 4096 ≡ 2881 [MOD 5] := by decide
      exact (by simpa only [one_pow, mul_one] using h' :
        4096 * 16 ^ (B + 1) ≡ 4096 [MOD 5]).trans he
    have hne : 2 ^ es.sum ≠ 5 * 3 ^ es.length + tcr es := by
      rw [hl, ht]
      omega
    refine ⟨es, 1, by rw [hs]; omega, ?_, hne, ?_⟩
    · refine ⟨by rw [hl]; decide, ?_, ?_, hmod, by decide, ?_, ?_⟩
      · intro e he
        simp [es] at he
        omega
      · rw [hl]
        omega
      · simpa only [mul_one] using hmod
      · rw [hl]
        decide
    · intro h
      exact hne (by simpa only [mul_one] using trajectory es 5 1 h)
