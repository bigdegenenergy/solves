import OMAStatements.S_mo_374371_c2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

open OMA.S_mo_374371_c2

namespace OMA.P_mo_374371_c2

private theorem univ_four :
    (Finset.univ : Finset (Fin 4)).val = (0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 0) := by
  decide +kernel

private theorem cone_four (x : Fin 4 → ℝ) :
    x ∈ cone 3 ↔
      0 ≤ x 0 + x 1 + (x 2 + x 3) ∧
      0 ≤ x 0 * x 1 + x 2 * x 3 + (x 0 + x 1) * (x 2 + x 3) ∧
      0 ≤ x 0 * x 1 * (x 2 + x 3) + x 2 * x 3 * (x 0 + x 1) := by
  have h1 : (Finset.univ.val.map x).esymm 1 = x 0 + x 1 + (x 2 + x 3) := by
    simp only [univ_four, Multiset.map_cons, Multiset.map_zero, Multiset.esymm,
      Multiset.powersetCard_one, Multiset.prod_singleton, Multiset.sum_cons,
      Multiset.sum_zero, add_zero]
    ring
  have h2 : (Finset.univ.val.map x).esymm 2 =
      x 0 * x 1 + x 2 * x 3 + (x 0 + x 1) * (x 2 + x 3) := by
    simp only [univ_four, Multiset.map_cons, Multiset.map_zero, Multiset.esymm,
      Multiset.powersetCard_cons, Multiset.powersetCard_zero_left,
      Multiset.powersetCard_zero_right, Multiset.map_add, Multiset.map_map,
      Multiset.map_singleton, Function.comp_apply, Multiset.sum_add,
      Multiset.sum_singleton, Multiset.prod_cons, Multiset.prod_zero, Multiset.sum_zero]
    ring
  have h3 : (Finset.univ.val.map x).esymm 3 =
      x 0 * x 1 * (x 2 + x 3) + x 2 * x 3 * (x 0 + x 1) := by
    simp only [univ_four, Multiset.map_cons, Multiset.map_zero, Multiset.esymm,
      Multiset.powersetCard_cons, Multiset.powersetCard_zero_left,
      Multiset.powersetCard_zero_right, Multiset.map_add, Multiset.map_map,
      Multiset.map_singleton, Function.comp_apply, Multiset.sum_add,
      Multiset.sum_singleton, Multiset.prod_cons, Multiset.prod_zero, Multiset.sum_zero]
    ring
  change (∀ j : ℕ, 1 ≤ j → j ≤ 3 → _) ↔ _
  constructor
  · intro h
    exact ⟨h1 ▸ h 1 (by decide) (by decide), h2 ▸ h 2 (by decide) (by decide),
      h3 ▸ h 3 (by decide) (by decide)⟩
  · rintro ⟨ha, hb, hc⟩ j hj hj'
    interval_cases j
    · rwa [h1]
    · rwa [h2]
    · rwa [h3]

private theorem pair_nonneg (x : Fin 4 → ℝ) (hx : x ∈ cone 3) :
    0 ≤ x 0 + x 1 := by
  obtain ⟨h1, h2, h3⟩ := (cone_four x).mp hx
  let s := x 0 + x 1
  let t := x 2 + x 3
  let p := x 0 * x 1
  let q := x 2 * x 3
  change 0 ≤ s
  change 0 ≤ s + t at h1
  change 0 ≤ p + q + s * t at h2
  change 0 ≤ p * t + q * s at h3
  by_contra! hs
  have hq : -s * t - p ≤ q := by linarith only [h2]
  have hp : 4 * p ≤ s ^ 2 := by
    dsimp [p, s]
    nlinarith only [sq_nonneg (x 0 - x 1)]
  have hst : 0 ≤ t - s := by linarith only [h1, hs]
  have ht : 0 < s + 3 * t := by linarith only [h1, hs]
  have hq' := mul_le_mul_of_nonpos_left hq hs.le
  have hp' := mul_le_mul_of_nonneg_right hp hst
  have hpos := mul_pos (sq_pos_of_ne_zero hs.ne) ht
  nlinarith only [h3, hq', hp', hpos]

private theorem form_four (α : ℝ) (x y : Fin 4 → ℝ) :
    form α x y =
      x 0 * y 0 + (x 1 * y 1 + (x 2 * y 2 + x 3 * y 3)) +
        α * (x 0 + (x 1 + (x 2 + x 3))) * (y 0 + (y 1 + (y 2 + y 3))) := by
  simp only [form, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

end OMA.P_mo_374371_c2

open OMA.P_mo_374371_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374371_c2.main) := by
  intro h
  obtain ⟨α, _, heq⟩ := h 4 (by decide) 3 (by decide) (by decide)
  have hx : (![(-1 : ℝ), 3, 3, 3] : Fin 4 → ℝ) ∈ cone 3 := by
    norm_num [cone_four, Matrix.cons_val_two, Matrix.cons_val_three]
  have he : (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ cone 3 := by
    norm_num [cone_four, Matrix.cons_val_two, Matrix.cons_val_three]
  rw [heq] at he
  have ha := he _ hx
  norm_num [form_four, Matrix.cons_val_two, Matrix.cons_val_three] at ha
  have hα : 0 < α := by linarith
  let c := 2 * α / (1 + 4 * α)
  have hd : 0 < 1 + 4 * α := by linarith
  have hc : 0 < c := div_pos (by linarith) hd
  have hc' : c < 1 / 2 := (div_lt_iff₀ hd).2 (by linarith)
  have hcancel : α * (2 - 4 * c) = c := by
    dsimp [c]
    field_simp
    <;> ring
  let y : Fin 4 → ℝ := ![1 - c, 1 - c, -c, -c]
  have hy : y ∈ dual α (cone 3) := by
    intro x hx'
    have hyform : form α x y = x 0 + x 1 := by
      rw [form_four]
      dsimp [y]
      change x 0 * (1 - c) + (x 1 * (1 - c) + (x 2 * -c + x 3 * -c)) +
        α * (x 0 + (x 1 + (x 2 + x 3))) * ((1 - c) + ((1 - c) + (-c + -c))) = _
      linear_combination (x 0 + x 1 + x 2 + x 3) * hcancel
    rw [ge_iff_le, hyform]
    exact pair_nonneg x hx'
  rw [← heq] at hy
  have hh := ((cone_four y).mp hy).2.2
  change 0 ≤ (1 - c) * (1 - c) * (-c + -c) + -c * -c * ((1 - c) + (1 - c)) at hh
  have hneg : 0 < 2 * c * (1 - c) * (1 - 2 * c) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hc) (by linarith)) (by linarith)
  nlinarith only [hh, hneg]
