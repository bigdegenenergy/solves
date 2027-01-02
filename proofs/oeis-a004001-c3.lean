import OMAStatements.S_oeis_a004001_c3

/-!
The recurrence lemmas and equality criterion are from oeis-a004001-c2.
The additional induction proves the constant block ending at each power of two.
-/

open OMA.S_oeis_a004001_c3
namespace OMA.P_oeis_a004001_c3

lemma bounds (n : ℕ) : a n ≤ n ∧ (0 < n → 0 < a n) := (entry n).property

lemma one : a 1 = 1 := by unfold a; rw [entry]
lemma two : a 2 = 1 := by unfold a; rw [entry]

lemma recEq (n : ℕ) (h : 3 ≤ n) :
    a n = a (a (n-1)) + a (n - a (n-1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  unfold a
  rw [entry]
  rfl

lemma slow (n : ℕ) (hn : 1 ≤ n) :
    a n ≤ a (n+1) ∧ a (n+1) ≤ a n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2
    · interval_cases n
      · simp [one, two]
      · norm_num [recEq 3 (by decide), one, two]
    have hb := bounds (n-1)
    have hs := ih (n-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel hn] at hs
    have e := recEq n (by omega)
    rw [recEq (n+1) (by omega), Nat.add_sub_cancel]
    rcases show a n = a (n-1) ∨ a n = a (n-1)+1 by omega with he | he
    · have t := ih (n - a (n-1)) (by omega) (by omega)
      rw [he, show n+1-a (n-1) = n-a (n-1)+1 by omega]
      omega
    · have t := ih (a (n-1)) (by omega) (by omega)
      rw [he, Nat.add_sub_add_right]
      omega

lemma half (n : ℕ) (hn : 1 ≤ n) : n ≤ a n * 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2
    · interval_cases n <;> simp [one, two]
    have hb := bounds (n-1)
    have x := ih (a (n-1)) (by omega) (by omega)
    have y := ih (n-a (n-1)) (by omega) (by omega)
    rw [recEq n (by omega)]
    omega

lemma mono {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) : a i ≤ a j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact ih.trans (slow j (by omega)).1

lemma upper (p : ℕ) (hp : a p * 2 = p) (n : ℕ) (hn : 1 ≤ n)
    (hle : n ≤ p*2) : a n ≤ p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2
    · interval_cases n <;> simp only [one, two] <;> omega
    have hb := bounds (n-1)
    have u := ih (n-1) (by omega) (by omega) (by omega)
    have l := half (n-1) (by omega)
    have x := mono (i := a (n-1)) (by omega) u
    have y := mono (i := n-a (n-1)) (j := p) (by omega) (by omega)
    rw [recEq n (by omega)]
    omega

lemma powers (k : ℕ) (hk : 1 ≤ k) : a (2^k) * 2 = 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [two]
  | succ k hk ih =>
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^k := by positivity
    have h : 1 ≤ (2:ℕ)^k * 2 := by omega
    have u := upper _ ih _ h le_rfl
    have l := half _ h
    omega

lemma onlyPowers (n : ℕ) (hn : 1 ≤ n) (he : a n * 2 = n) : IsPowTwo n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2
    · have : n = 2 := by omega
      exact ⟨1, le_rfl, by omega⟩
    have hb := bounds (n-1)
    have hs := (slow (n-1) (by omega)).1
    rw [Nat.sub_add_cancel hn] at hs
    have l := half (n-1) (by omega)
    have e := recEq n (by omega)
    rw [show n-a (n-1) = a (n-1) by omega] at e
    obtain ⟨k, hk, ek⟩ := ih (a (n-1)) (by omega) (by omega) (by omega)
    exact ⟨k+1, by omega, by rw [pow_succ, ← ek]; omega⟩

lemma block (k n : ℕ) (hlo : 2 ^ (k + 1) - k ≤ n) (hhi : n ≤ 2 ^ (k + 1)) :
    a n = 2 ^ k := by
  induction k generalizing n with
  | zero =>
    have hn : n = 2 := by norm_num at hlo hhi; omega
    simpa [hn] using two
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      norm_num at hlo hhi ⊢
      interval_cases n
      · norm_num [recEq 3 (by decide), one, two]
      · have h := powers 2 (by omega)
        norm_num at h
        omega
    let p : ℕ := 2 ^ (k + 1)
    have hp : k + 2 ≤ p := by
      dsimp [p]
      clear ih hlo hhi hk
      induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    have he := powers (k + 1) (by omega)
    change a p * 2 = p at he
    have hend := powers (k + 1 + 1) (by omega)
    rw [pow_succ] at hend
    change a (p * 2) * 2 = p * 2 at hend
    rw [pow_succ] at hlo hhi
    change p * 2 - (k + 1) ≤ n at hlo
    change n ≤ p * 2 at hhi
    change a n = p
    let m : ℕ := p * 2 - (k + 1)
    have hm : 3 ≤ m := by dsimp [m]; omega
    have hm_eq : m + (k + 1) = p * 2 := by dsimp [m]; omega
    have hl := half (m - 1) (by omega)
    have hu : a (m - 1) ≤ p := upper p he _ (by omega) (by dsimp [m]; omega)
    have hstart : p ≤ a m := by
      by_cases hb' : a (m - 1) = p
      · have hmono := mono (i := m - 1) (j := m) (by omega) (by omega)
        omega
      · have h₁ : a (a (m - 1)) = 2 ^ k := by
          apply ih
          · change p - k ≤ a (m - 1)
            omega
          · exact hu
        have h₂ : a (m - a (m - 1)) = 2 ^ k := by
          apply ih
          · change p - k ≤ m - a (m - 1)
            omega
          · change m - a (m - 1) ≤ p
            omega
        rw [recEq m hm, h₁, h₂]
        dsimp [p]
        rw [pow_succ, Nat.mul_two]
    have hlow := mono (i := m) (j := n) (by omega) hlo
    have hhigh := mono (i := n) (j := p * 2) (by change m ≤ n at hlo; omega) hhi
    omega

end OMA.P_oeis_a004001_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a004001_c3.main := by
  constructor
  · intro n hn
    refine ⟨OMA.P_oeis_a004001_c3.onlyPowers n hn, ?_⟩
    rintro ⟨k, hk, rfl⟩
    exact OMA.P_oeis_a004001_c3.powers k hk
  · intro k hk n hlo hhi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact OMA.P_oeis_a004001_c3.block j n hlo hhi
