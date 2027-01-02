import OMAStatements.S_mo_277517_c3

/-!
Disproof of the postscript integrality conjecture in `OMA.S_mo_277517_c3.main`.

For the MacMahon product `g(z) = ∏_{m ≥ 1} (1 - z^m)^{-m} = 1 + z + 3 z^2 + ...`,
we have `g(z)^2 = 1 + 2 z + 7 z^2 + ...`, giving `N_1 = 1` and
`N_2 = (1 / 2) * (2 + (1 / 2) * 7) = 11 / 4`. At `n = 2`, the Möbius sum equals
`11 / 4 - 1 / 4 = 5 / 2`, which is not an integer. The counterexample evaluation at
`n = 2` follows the structure used in `mo-277517-c2`.
-/

namespace OMA.P_mo_277517_c3

open OMA.S_mo_277517_c3

lemma mobiusCorrection_two : mobiusCorrection 2 = 5 / 2 := by
  decide +kernel

end OMA.P_mo_277517_c3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277517_c3.main) := by
  intro h
  obtain ⟨m, hm⟩ := h 2 (by decide)
  rw [OMA.P_mo_277517_c3.mobiusCorrection_two] at hm
  have h2 : (5 : ℚ) = ((2 * m : ℤ) : ℚ) := by
    push_cast
    linarith
  have h3 : (5 : ℤ) = 2 * m := by
    exact_mod_cast h2
  omega
