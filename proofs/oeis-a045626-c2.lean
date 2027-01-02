import OMAStatements.S_oeis_a045626_c2

open OMA.S_oeis_a045626_c2

private noncomputable def pairing (v : Fin 5 → ℝ) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun u := contactForm u v
  map_add' u w := by unfold contactForm; simp; ring
  map_smul' a u := by unfold contactForm; simp; ring

private theorem pairing_apply (v u : Fin 5 → ℝ) :
    pairing v u = contactForm u v := rfl

private theorem contact_comm (u v : Fin 5 → ℝ) :
    contactForm u v = contactForm v u := by
  unfold contactForm
  ring

private theorem gram_basis (v : Fin 5 → Fin 5 → ℝ)
    (g : ∀ i j, contactForm (v i) (v j) = if i = j then 1 else -1) :
    Submodule.span ℝ (Set.range v) = ⊤ := by
  classical
  have li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have eq (j : Fin 5) : 2 * a j = ∑ k, a k := by
      have h := congrArg (pairing (v j)) ha
      simp only [map_sum, map_smul, map_zero, pairing_apply, g, smul_eq_mul] at h
      have he : (∑ k : Fin 5, a k * (if k = j then 1 else -1)) =
          ∑ k : Fin 5, ((if k = j then 2 * a k else 0) - a k) := by
        apply Finset.sum_congr rfl
        intro k _
        split_ifs <;> ring
      rw [he, Finset.sum_sub_distrib] at h
      simpa using sub_eq_zero.mp h
    have hs := congrArg (fun f : Fin 5 → ℝ => ∑ j, f j) (funext eq)
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] at hs
    linarith [eq i]
  apply li.span_eq_top_of_card_eq_finrank
  simp [Module.finrank_pi]

private theorem step (v : Fin 5 → Fin 5 → ℝ) (w : Fin 5 → ℝ)
    (g : ∀ i j, contactForm (v i) (v j) = if i = j then 1 else -1)
    (hw : contactForm w w = 1) (ht : ∀ j, j ≠ 0 → contactForm w (v j) = -1)
    (hne : w ≠ v 0) :
    w + v 0 = v 1 + v 2 + v 3 + v 4 := by
  classical
  have hm : w ∈ Submodule.span ℝ (Set.range v) := by rw [gram_basis v g]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  have hw' : w = ∑ i, a i • v i := ha.symm
  have pair (j : Fin 5) : contactForm w (v j) =
      2 * a j - ∑ i, a i := by
    conv_lhs => rw [hw', ← pairing_apply, map_sum]
    simp only [map_smul, pairing_apply, g, smul_eq_mul]
    have he : (∑ i : Fin 5, if i = j then 2 * a i else 0) = 2 * a j := by simp
    rw [← he, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  have e1 := (pair 1).symm.trans (ht 1 (by decide))
  have e2 := (pair 2).symm.trans (ht 2 (by decide))
  have e3 := (pair 3).symm.trans (ht 3 (by decide))
  have e4 := (pair 4).symm.trans (ht 4 (by decide))
  have hs (f : Fin 5 → ℝ) : (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
    simp [Fin.sum_univ_succ]
  simp only [hs] at e1 e2 e3 e4
  have a2 : a 2 = a 1 := by linarith
  have a3 : a 3 = a 1 := by linarith
  have a4 : a 4 = a 1 := by linarith
  have a0 : a 0 = 1 - 2 * a 1 := by linarith
  have hnorm : (∑ i, a i * contactForm w (v i)) = 1 := by
    calc
      _ = pairing w (∑ i, a i • v i) := by
        simp only [map_sum, map_smul, smul_eq_mul, pairing_apply]
        exact Finset.sum_congr rfl (fun i _ => by rw [contact_comm (v i) w])
      _ = 1 := by rw [← hw', pairing_apply, hw]
  simp only [pair, hs, a0, a2, a3, a4] at hnorm
  have hfac : a 1 * (a 1 - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with hz | ho
  · exfalso
    apply hne
    simpa [Fin.sum_univ_succ, a0, a2, a3, a4, hz] using hw'
  · have hOne : a 1 = 1 := sub_eq_zero.mp ho
    have ha0 : a 0 = -1 := by rw [a0, hOne]; norm_num
    rw [hw']
    simp [Fin.sum_univ_succ, ha0, a2, a3, a4, hOne]
    abel

theorem OMA.solution : type_of% @OMA.S_oeis_a045626_c2.main := by
  intro s hr hu ht ho h0 h1 h2 h3 h4
  have recu (n : ℕ) : s (n + 5) 0 + s n 0 =
      s (n + 1) 0 + s (n + 2) 0 + s (n + 3) 0 + s (n + 4) 0 := by
    let v (i : Fin 5) := s (n + i.val)
    have g (i j : Fin 5) :
        contactForm (v i) (v j) = if i = j then 1 else -1 := by
      split_ifs with h
      · subst j
        exact hu _
      · rcases lt_or_gt_of_ne h with hij | hji
        · exact ht _ _ (by omega) (by omega)
        · rw [contact_comm]
          exact ht _ _ (by omega) (by omega)
    have q := step v (s (n + 5)) g (hu _) (fun j hj => by
      have hj' : j.val ≠ 0 := by intro h; apply hj; exact Fin.ext h
      rw [contact_comm]
      exact ht _ _ (by omega) (by omega)) (ho n)
    have q0 := congrFun q 0
    exact q0
  have den : ((1 + PowerSeries.X) * (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 -
        2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) : PowerSeries ℝ) =
        1 - PowerSeries.X ^ 1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 -
          PowerSeries.X ^ 4 + PowerSeries.X ^ 5 := by ring
  have num : (-(1 - 3 * PowerSeries.X - 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
        2 * PowerSeries.X ^ 4) : PowerSeries ℝ) = -(1 - PowerSeries.C (3 : ℝ) *
          PowerSeries.X ^ 1 - PowerSeries.C (2 : ℝ) * PowerSeries.X ^ 2 +
          PowerSeries.X ^ 3 + PowerSeries.C (2 : ℝ) * PowerSeries.X ^ 4) := by
    simp [map_ofNat]
  rw [den, num, mul_add, mul_sub, mul_sub, mul_sub, mul_sub, mul_one]
  ext n
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_mk, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_mul_X_pow']
  rcases n with _ | n
  · norm_num [h0]
  rcases n with _ | n
  · norm_num [h0, h1]
  rcases n with _ | n
  · norm_num [h0, h1, h2]
  rcases n with _ | n
  · norm_num [h0, h1, h2, h3]
  rcases n with _ | n
  · norm_num [h0, h1, h2, h3, h4]
  norm_num [show 1 ≤ n + 5 by omega, show 2 ≤ n + 5 by omega,
    show 3 ≤ n + 5 by omega, show 4 ≤ n + 5 by omega, show 5 ≤ n + 5 by omega,
    show n + 5 ≠ 0 by omega, show n + 5 ≠ 1 by omega, show n + 5 ≠ 2 by omega,
    show n + 5 ≠ 3 by omega, show n + 5 ≠ 4 by omega,
    show n + 5 - 1 = n + 4 by omega, show n + 5 - 2 = n + 3 by omega,
    show n + 5 - 3 = n + 2 by omega, show n + 5 - 4 = n + 1 by omega]
  simp only [show n + 1 + 1 + 1 + 1 + 1 = n + 5 by omega, Nat.add_sub_cancel]
  linarith [recu n]
