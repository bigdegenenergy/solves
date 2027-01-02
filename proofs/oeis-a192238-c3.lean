import OMAStatements.S_oeis_a192238_c3

/-!
The two-step coefficient calculation comes from oeis-a192238-c2.
It applies to n = m + 2 for every natural m, including m = 0.
-/

open OMA.S_oeis_a192238_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a192238_c3.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, a,
    reducedProduct, step, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring
