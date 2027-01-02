import OMAStatements.S_oeis_a387331_c2
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic

open OMA.S_oeis_a387331_c2

local instance (m : Nat) : Decidable (qualifies m) := by
  unfold qualifies
  infer_instance

local instance (n k : Nat) : Decidable (least n k) := by
  unfold least
  infer_instance

theorem OMA.solution : type_of% @OMA.S_oeis_a387331_c2.main := by
  refine ⟨by decide, ?_⟩
  intro d n k hd hdiv hk
  obtain ⟨a, ha⟩ := hdiv
  have hn : 0 < n := by
    by_contra h
    have hz : n = 0 := Nat.eq_zero_of_not_pos h
    have hp := hk.2.1.1
    simp [hz] at hp
  have haPos : 0 < a := by
    by_contra h
    have hz : a = 0 := Nat.eq_zero_of_not_pos h
    simp [ha, hz] at hn
  have he : d * (a * k) = n * k := by rw [ha, Nat.mul_assoc]
  exact ⟨a * k, Nat.mul_pos haPos hk.1, he, he.symm ▸ hk.2.1⟩
