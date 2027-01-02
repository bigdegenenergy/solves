import OMAStatements.S_mo_432381_c2
import Mathlib.NumberTheory.Padics.Hensel

open OMA.S_mo_432381_c2
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_432381_c2.main := by
  intro p hp u hu
  let f : Polynomial ℤ_[p] := X ^ p - C u
  have hf (x : ℤ_[p]) : f.aeval x = x ^ p - u := by simp [f]
  have hd : f.derivative.aeval (1 : ℤ_[p]) = (p : ℤ_[p]) := by
    simp [f, derivative_X_pow]
  have h : ‖f.aeval (1 : ℤ_[p])‖ < ‖f.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [hf, one_pow, norm_sub_rev, hd]
    exact hu
  obtain ⟨z, hz, hclose, _, hunique⟩ := hensels_lemma h
  rw [hf, sub_eq_zero] at hz
  rw [hd] at hclose hunique
  refine ⟨z, ⟨hz, hclose⟩, ?_⟩
  rintro y ⟨hy, hyclose⟩
  exact hunique y (by rw [hf, hy, sub_self]) hyclose
