import OMAStatements.S_oeis_a181123_c2
import Mathlib

-- Problem: oeis-a181123-c2: disproof (686^3 - 343^3 = 49^5)
-- Upstream: statements/oeis-a181123-c2.lean (declaration OMA.S_oeis_a181123_c2.main)
-- Credit: @taka12167
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181123_c2.main) := by
  intro h
  apply h.2.2 5 (by norm_num) (by decide) 49 (by norm_num)
  exact ⟨686, 343, by norm_num, by norm_num, by norm_num⟩
