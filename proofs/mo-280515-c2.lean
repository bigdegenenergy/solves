import OMAStatements.S_mo_280515_c2

open OMA.S_mo_280515_c2

namespace CubicRace

private def coords {n : ℕ} (a b c d : ℤ) (tail : Fin n → ℤ) :
    Fin (n + 4) → ℤ :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d tail)))

private def coeff {n : ℕ} (p : ℤ) : Fin (n + 4) → ℤ := coords 1 1 2 p (fun _ => 1)

private def fourth {n : ℕ} : Fin (n + 4) := Fin.succ (Fin.succ (Fin.succ 0))

private def unit {n : ℕ} (i j : Fin n) : ℤ := if j = i then 1 else 0

private theorem period {n : ℕ} (q : ℤ) (x : Fin (n + 4) → ℤ) :
    q ∣ cubic (coeff q) (x + unit fourth) - cubic (coeff q) x := by
  unfold cubic
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single fourth]
  · have hh : coeff (n := n) q fourth = q := rfl
    simp [unit, hh, ← mul_sub]
  · intro i _ hi
    simp [unit, hi]
  · simp

private theorem second {r : ℕ} (a v : Fin r → ℤ) (i : Fin r) :
    (cubic a (unit i + v) - cubic a (unit i)) +
      (cubic a (-unit i + v) - cubic a (-unit i)) -
      2 * (cubic a v - cubic a 0) = 6 * a i * v i := by
  unfold cubic
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · simp [unit]
    ring
  · intro j _ hj
    simp [unit, hj]
    ring
  · simp

private theorem scale {n : ℕ} (p q : ℤ) (i : Fin (n + 4)) (v : ℤ)
    (h : q ∣ 6 * coeff p i * v) : q ∣ 12 * p * v := by
  refine Fin.cases (fun h => ?_) (fun i h => ?_) i h
  · change q ∣ 6 * 1 * v at h
    rw [show 12 * p * v = (6 * 1 * v) * (2 * p) by ring]
    exact dvd_mul_of_dvd_left h (2 * p)
  refine Fin.cases (fun h => ?_) (fun i h => ?_) i h
  · change q ∣ 6 * 1 * v at h
    rw [show 12 * p * v = (6 * 1 * v) * (2 * p) by ring]
    exact dvd_mul_of_dvd_left h (2 * p)
  refine Fin.cases (fun h => ?_) (fun i h => ?_) i h
  · change q ∣ 6 * 2 * v at h
    rw [show 12 * p * v = (6 * 2 * v) * p by ring]
    exact dvd_mul_of_dvd_left h p
  refine Fin.cases (fun h => ?_) (fun i h => ?_) i h
  · change q ∣ 6 * p * v at h
    rw [show 12 * p * v = (6 * p * v) * (2 : ℤ) by ring]
    exact dvd_mul_of_dvd_left h (2 : ℤ)
  · change q ∣ 6 * 1 * v at h
    rw [show 12 * p * v = (6 * 1 * v) * (2 * p) by ring]
    exact dvd_mul_of_dvd_left h (2 * p)

private theorem separated {n : ℕ} (p q : ℤ) (hp : 0 < p) (hlt : 12 * p < q)
    (e : (Fin (n + 4) → ℤ) ≃ₗ[ℤ] (Fin (n + 4) → ℤ))
    (h : ∀ x, cubic (coeff q) x = cubic (coeff p) (e x)) : False := by
  let v := e (unit fourth)
  have shift (x : Fin (n + 4) → ℤ) :
      q ∣ cubic (coeff p) (x + v) - cubic (coeff p) x := by
    have hh := period q (e.symm x)
    rwa [h, h, map_add, e.apply_symm_apply] at hh
  have hv (i : Fin (n + 4)) : q ∣ (12 * p) * v i := by
    apply scale
    rw [← second (coeff p) v i]
    apply dvd_sub (dvd_add (shift (unit i)) (shift (-unit i)))
    simpa using dvd_mul_of_dvd_right (shift 0) (2 : ℤ)
  choose w hw using hv
  have heq : (12 * p) • v = q • w := by
    ext i
    exact hw i
  have hh := congrArg e.symm heq
  change e.symm ((12 * p) • v) = e.symm (q • w) at hh
  rw [map_smul, map_smul] at hh
  have hi := congrFun hh fourth
  have hd : q ∣ 12 * p := by
    refine ⟨e.symm w fourth, ?_⟩
    simpa [v, unit, Pi.smul_apply, zsmul_eq_mul] using hi
  exact (not_le_of_gt hlt) (Int.le_of_dvd (by omega) hd)

private theorem positive {n : ℕ} (p : ℤ) (hp : 0 < p) :
    ∀ i, 0 < coeff (n := n) p i := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · change 0 < (1 : ℤ)
    decide
  refine Fin.cases ?_ (fun i => ?_) i
  · change 0 < (1 : ℤ)
    decide
  refine Fin.cases ?_ (fun i => ?_) i
  · change 0 < (2 : ℤ)
    decide
  refine Fin.cases ?_ (fun i => ?_) i
  · exact hp
  · change 0 < (1 : ℤ)
    decide

private theorem onto {n : ℕ} (p : ℤ) (hp : p % 6 = 1) :
    Function.Surjective (cubic (coeff (n := n) p)) := by
  intro z
  let r := z % 6
  have hr : r ^ 3 % 6 = r := by
    have hlo : 0 ≤ r := Int.emod_nonneg _ (by decide)
    have hhi : r < 6 := Int.emod_lt_of_pos _ (by decide)
    interval_cases r <;> decide
  have hd : (z - p * r ^ 3) % 6 = 0 := by
    rw [Int.sub_emod, Int.mul_emod, hp, hr, one_mul]
    change (r - r % 6) % 6 = 0
    simp [r]
  let t := (z - p * r ^ 3) / 6
  have ht : 6 * t + p * r ^ 3 = z := by
    have hh := Int.mul_ediv_add_emod (z - p * r ^ 3) 6
    omega
  refine ⟨coords (t + 1) (t - 1) (-t) r (fun _ => 0), ?_⟩
  simpa [cubic, coeff, coords, Fin.sum_univ_succ] using
    (show (t + 1)^3 + ((t - 1)^3 + (2 * (-t)^3 + p * r^3)) = z by
      linear_combination ht)

private theorem power_mod (m : ℕ) : (13 : ℤ)^m % 6 = 1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ, Int.mul_emod, ih]; decide

end CubicRace

open CubicRace

theorem OMA.solution : type_of% @OMA.S_mo_280515_c2.main := by
  classical
  intro n s
  suffices h : ∃ m : ℕ, ∀ f ∈ s, ∀ e : (Fin (n + 4) → ℤ) ≃ₗ[ℤ] (Fin (n + 4) → ℤ),
      ¬ ∀ x, cubic (coeff ((13 : ℤ)^m)) x = f (e x) by
    obtain ⟨m, hm⟩ := h
    exact ⟨coeff _, positive _ (by positivity), onto _ (power_mod m), hm⟩
  by_contra h
  push_neg at h
  choose f hf e he using h
  let F : ℕ → {g // g ∈ s} := fun m => ⟨f m, hf m⟩
  have no (i j : ℕ) (hij : i < j) (hfij : f i = f j) : False := by
    have hp : (0 : ℤ) < 13^i := by positivity
    have hpow : (13 : ℤ)^(i+1) ≤ 13^j := by
      exact pow_le_pow_right₀ (by decide) (by omega)
    apply separated (13^i) (13^j) hp (by rw [pow_succ] at hpow; omega)
      ((e j).trans (e i).symm)
    intro x
    rw [he j, he i, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hfij]
  obtain ⟨i, j, hij, hF⟩ := Finite.exists_ne_map_eq_of_infinite F
  have hfij : f i = f j := congrArg Subtype.val hF
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact no i j hlt hfij
  · exact no j i hlt hfij.symm

