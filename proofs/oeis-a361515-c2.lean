import OMAStatements.S_oeis_a361515_c2
import Mathlib

open OMA.S_oeis_a361515_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a361515_c2.main := by
  have characterize (f : Nat → Nat) (n k : Nat) (hk : 1 ≤ k) :
      first f n = (k : Int) ↔ f k = n ∧ ∀ j, 1 ≤ j → j < k → f j ≠ n := by
    classical
    by_cases h : ∃ j, 1 ≤ j ∧ f j = n
    · rw [first, dif_pos h]
      constructor
      · intro he
        have he' : Nat.find h = k := by exact_mod_cast he
        subst k
        refine ⟨(Nat.find_spec h).2, ?_⟩
        intro j hj hjlt hjn
        exact Nat.find_min h hjlt ⟨hj, hjn⟩
      · rintro ⟨hkn, hmin⟩
        have hle : Nat.find h ≤ k := Nat.find_min' h ⟨hk, hkn⟩
        have hge : k ≤ Nat.find h := by
          by_contra hn
          exact hmin _ (Nat.find_spec h).1 (by omega) (Nat.find_spec h).2
        exact_mod_cast Nat.le_antisymm hle hge
    · rw [first, dif_neg h]
      constructor
      · intro he
        omega
      · rintro ⟨hkn, _⟩
        exact (h ⟨k, hk, hkn⟩).elim
  have same : source 1 = source 2 := by decide
  have missing (n : Nat) : first source n ≠ 2 := by
    intro he
    have he' : first source n = ((2 : Nat) : Int) := he
    obtain ⟨hn, hmin⟩ := (characterize source n 2 (by decide)).mp he'
    exact hmin 1 (by decide) (by decide) (same.trans hn)
  refine ⟨characterize, missing, ?_⟩
  intro hs
  obtain ⟨n, _, hn⟩ := hs 2 (by decide)
  exact missing n hn
