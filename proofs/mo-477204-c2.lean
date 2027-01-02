import OMAStatements.S_mo_477204_c2
import Mathlib.Data.Nat.GCD.Basic

open OMA.S_mo_477204_c2

theorem OMA.solution : type_of% @OMA.S_mo_477204_c2.main := by
  refine ⟨?_, by decide, ?_⟩
  · intro a b c d hb hd hab hcd
    have hp : 0 < b * d := Nat.mul_pos hb hd
    have hden : den (a * c) (b * d) = b * d ↔ Nat.gcd (a * c) (b * d) = 1 := by
      unfold den
      constructor
      · intro h
        by_contra hn
        have hg : 0 < Nat.gcd (a * c) (b * d) := Nat.gcd_pos_of_pos_right _ hp
        exact (Nat.ne_of_lt (Nat.div_lt_self hp (by omega))) h
      · intro h
        simp [h]
    rw [hden]
    change Nat.Coprime (a * c) (b * d) ↔ Nat.Coprime a d ∧ Nat.Coprime c b
    change Nat.Coprime a b at hab
    change Nat.Coprime c d at hcd
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
    tauto
  · rintro ⟨D, hD, h4, h9, h36⟩
    have h := hD 4 9 (by decide)
    change D 36 = D 4 * D 9 at h
    rw [h36, h4, h9] at h
    exact (by decide : den 1 3 ≠ den 1 2 * den 2 3) h
