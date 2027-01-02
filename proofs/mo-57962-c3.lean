import OMAStatements.S_mo_57962_c3

/-!
Proof of convergence and uniqueness of the Sinkhorn-Knopp algorithm for OMA.S_mo_57962_c3.

We measure the multiplicative spread between positive vectors u and v by
osc u v = (max_i u i / v i) / (min_i u i / v i) >= 1.
Column scaling colScale M is non-expansive for osc, and row scaling rowScale M strictly
contracts osc - 1 by a factor (1 - contrEps M) < 1 on column-scaled vectors because every
ratio of entries of colScale M u is uniformly bounded by matMax M / matMin M.
This gives both uniqueness of positive balancing factors up to a positive scalar and
geometric Cauchy convergence of the normalized Sinkhorn-Knopp iterates to the unique
balanced pair with r 0 = 1.
-/

namespace OMA.P_mo_57962_c3

open Finset Filter Topology OMA.S_mo_57962_c3

noncomputable section

variable {m n k : ℕ}

private def matMin [NeZero m] [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (univ ×ˢ univ).inf' (univ_nonempty.product univ_nonempty) (fun p => M p.1 p.2)

private def matMax [NeZero m] [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (univ ×ˢ univ).sup' (univ_nonempty.product univ_nonempty) (fun p => M p.1 p.2)

private lemma matMin_pos [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) : 0 < matMin M := by
  unfold matMin
  rw [lt_inf'_iff]
  intro p _
  exact hM p.1 p.2

private lemma matMin_le [NeZero m] [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : matMin M ≤ M i j := by
  unfold matMin
  exact inf'_le (f := fun p : Fin m × Fin n => M p.1 p.2) (b := (i, j))
    (mem_product.mpr ⟨mem_univ i, mem_univ j⟩)

private lemma le_matMax [NeZero m] [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : M i j ≤ matMax M := by
  unfold matMax
  exact le_sup' (f := fun p : Fin m × Fin n => M p.1 p.2) (b := (i, j))
    (mem_product.mpr ⟨mem_univ i, mem_univ j⟩)

private lemma matMin_le_matMax [NeZero m] [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ) :
    matMin M ≤ matMax M :=
  (matMin_le M 0 0).trans (le_matMax M 0 0)

private lemma matMax_pos [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) : 0 < matMax M :=
  (matMin_pos hM).trans_le (matMin_le_matMax M)

private def contrEps [NeZero m] [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (matMin M / matMax M) ^ 2 / (n : ℝ)

private lemma contrEps_pos [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) : 0 < contrEps M := by
  unfold contrEps
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact div_pos (sq_pos_of_pos (div_pos (matMin_pos hM) (matMax_pos hM))) hn

private lemma contrEps_le_one [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) : contrEps M ≤ 1 := by
  unfold contrEps
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hr : matMin M / matMax M ≤ 1 := (div_le_one (matMax_pos hM)).mpr (matMin_le_matMax M)
  have hr0 : 0 ≤ matMin M / matMax M := (div_pos (matMin_pos hM) (matMax_pos hM)).le
  have hsq : (matMin M / matMax M) ^ 2 ≤ 1 := by nlinarith
  exact (div_le_one (by linarith)).mpr (hsq.trans hn)

private def ratioMin [NeZero k] (u v : Fin k → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun i => u i / v i)

private def ratioMax [NeZero k] (u v : Fin k → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => u i / v i)

private def osc [NeZero k] (u v : Fin k → ℝ) : ℝ :=
  ratioMax u v / ratioMin u v

private lemma ratioMin_pos [NeZero k] {u v : Fin k → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) : 0 < ratioMin u v := by
  unfold ratioMin
  rw [lt_inf'_iff]
  intro i _
  exact div_pos (hu i) (hv i)

private lemma ratioMin_le [NeZero k] (u v : Fin k → ℝ) (i : Fin k) :
    ratioMin u v ≤ u i / v i :=
  inf'_le (f := fun j => u j / v j) (mem_univ i)

private lemma le_ratioMax [NeZero k] (u v : Fin k → ℝ) (i : Fin k) :
    u i / v i ≤ ratioMax u v :=
  le_sup' (f := fun j => u j / v j) (mem_univ i)

private lemma ratioMin_le_ratioMax [NeZero k] (u v : Fin k → ℝ) :
    ratioMin u v ≤ ratioMax u v :=
  (ratioMin_le u v 0).trans (le_ratioMax u v 0)

private lemma one_le_osc [NeZero k] {u v : Fin k → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) : 1 ≤ osc u v :=
  (one_le_div (ratioMin_pos hu hv)).mpr (ratioMin_le_ratioMax u v)

private lemma exists_ratioMin [NeZero k] (u v : Fin k → ℝ) :
    ∃ i : Fin k, u i / v i = ratioMin u v := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun j : Fin k => u j / v j)
  exact ⟨i, hi.symm⟩

private lemma exists_ratioMax [NeZero k] (u v : Fin k → ℝ) :
    ∃ i : Fin k, u i / v i = ratioMax u v := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun j : Fin k => u j / v j)
  exact ⟨i, hi.symm⟩

private lemma osc_symm [NeZero k] {u v : Fin k → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) : osc v u = osc u v := by
  have hmax : ratioMax v u = (ratioMin u v)⁻¹ := by
    apply le_antisymm
    · unfold ratioMax
      rw [sup'_le_iff]
      intro i _
      rw [← inv_div]
      exact inv_anti₀ (ratioMin_pos hu hv) (ratioMin_le u v i)
    · obtain ⟨i, hi⟩ := exists_ratioMin u v
      rw [← hi, inv_div]
      exact le_ratioMax v u i
  have hmin : ratioMin v u = (ratioMax u v)⁻¹ := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := exists_ratioMax u v
      rw [← hi, inv_div]
      exact ratioMin_le v u i
    · unfold ratioMin
      rw [le_inf'_iff]
      intro i _
      rw [← inv_div]
      exact inv_anti₀ (div_pos (hu i) (hv i)) (le_ratioMax u v i)
  unfold osc
  rw [hmax, hmin, div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]

private lemma osc_scale_left [NeZero k] {u v : Fin k → ℝ} {s : ℝ} (hs : 0 < s) :
    osc (fun i => s * u i) v = osc u v := by
  have hmin : ratioMin (fun i => s * u i) v = s * ratioMin u v := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := exists_ratioMin u v
      calc ratioMin (fun j => s * u j) v ≤ (s * u i) / v i := ratioMin_le (fun j => s * u j) v i
        _ = s * (u i / v i) := by rw [mul_div_assoc]
        _ = s * ratioMin u v := by rw [hi]
    · unfold ratioMin
      rw [le_inf'_iff]
      intro i _
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (ratioMin_le u v i) hs.le
  have hmax : ratioMax (fun i => s * u i) v = s * ratioMax u v := by
    apply le_antisymm
    · unfold ratioMax
      rw [sup'_le_iff]
      intro i _
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (le_ratioMax u v i) hs.le
    · obtain ⟨i, hi⟩ := exists_ratioMax u v
      calc s * ratioMax u v = s * (u i / v i) := by rw [hi]
        _ = (s * u i) / v i := by rw [mul_div_assoc]
        _ ≤ ratioMax (fun j => s * u j) v := le_ratioMax (fun j => s * u j) v i
  unfold osc
  rw [hmax, hmin, mul_div_mul_left _ _ hs.ne']

private lemma osc_div_left [NeZero k] {u v : Fin k → ℝ} {s : ℝ} (hs : 0 < s) :
    osc (fun i => u i / s) v = osc u v := by
  have h : (fun i => u i / s) = (fun i => s⁻¹ * u i) := by
    funext i
    rw [div_eq_mul_inv, mul_comm]
  rw [h]
  exact osc_scale_left (inv_pos.mpr hs)

private lemma osc_div_right [NeZero k] {u v : Fin k → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) {s : ℝ} (hs : 0 < s) :
    osc u (fun i => v i / s) = osc u v := by
  rw [← osc_symm hu (fun i => div_pos (hv i) hs), osc_div_left hs, osc_symm hu hv]

private lemma colScale_pos [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) {r : Fin m → ℝ} (hr : ∀ i, 0 < r i) (j : Fin n) :
    0 < colScale M r j := by
  unfold colScale
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact one_div_pos.mpr (mul_pos hn (sum_pos (fun i _ => mul_pos (hr i) (hM i j)) univ_nonempty))

private lemma rowScale_pos [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) {c : Fin n → ℝ} (hc : ∀ j, 0 < c j) (i : Fin m) :
    0 < rowScale M c i := by
  unfold rowScale
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  exact one_div_pos.mpr (mul_pos hm (sum_pos (fun j _ => mul_pos (hM i j) (hc j)) univ_nonempty))

private lemma colScale_ratio_le [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) {r : Fin m → ℝ} (hr : ∀ i, 0 < r i) (j j' : Fin n) :
    colScale M r j / colScale M r j' ≤ matMax M / matMin M := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hsum : 0 < ∑ i, r i * M i j := sum_pos (fun i _ => mul_pos (hr i) (hM i j)) univ_nonempty
  have hsum' : 0 < ∑ i, r i * M i j' := sum_pos (fun i _ => mul_pos (hr i) (hM i j')) univ_nonempty
  have heq : colScale M r j / colScale M r j' = (∑ i, r i * M i j') / (∑ i, r i * M i j) := by
    unfold colScale
    field_simp [hn.ne', hsum.ne', hsum'.ne']
  rw [heq, div_le_div_iff₀ hsum (matMin_pos hM)]
  have h1 : ∑ i, r i * M i j' ≤ (∑ i, r i) * matMax M := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_matMax M i j') (hr i).le
  have h2 : (∑ i, r i) * matMin M ≤ ∑ i, r i * M i j := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (matMin_le M i j) (hr i).le
  calc (∑ i, r i * M i j') * matMin M
      ≤ ((∑ i, r i) * matMax M) * matMin M := mul_le_mul_of_nonneg_right h1 (matMin_pos hM).le
    _ = matMax M * ((∑ i, r i) * matMin M) := by ring
    _ ≤ matMax M * (∑ i, r i * M i j) := mul_le_mul_of_nonneg_left h2 (matMax_pos hM).le

private lemma rowScale_ratio_le [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) {c : Fin n → ℝ} (hc : ∀ j, 0 < c j) (i i' : Fin m) :
    rowScale M c i / rowScale M c i' ≤ matMax M / matMin M := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hsum : 0 < ∑ j, M i j * c j := sum_pos (fun j _ => mul_pos (hM i j) (hc j)) univ_nonempty
  have hsum' : 0 < ∑ j, M i' j * c j := sum_pos (fun j _ => mul_pos (hM i' j) (hc j)) univ_nonempty
  have heq : rowScale M c i / rowScale M c i' = (∑ j, M i' j * c j) / (∑ j, M i j * c j) := by
    unfold rowScale
    field_simp [hm.ne', hsum.ne', hsum'.ne']
  rw [heq, div_le_div_iff₀ hsum (matMin_pos hM)]
  have h1 : ∑ j, M i' j * c j ≤ matMax M * ∑ j, c j := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_matMax M i' j) (hc j).le
  have h2 : matMin M * ∑ j, c j ≤ ∑ j, M i j * c j := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (matMin_le M i j) (hc j).le
  calc (∑ j, M i' j * c j) * matMin M
      ≤ (matMax M * ∑ j, c j) * matMin M := mul_le_mul_of_nonneg_right h1 (matMin_pos hM).le
    _ = matMax M * (matMin M * ∑ j, c j) := by ring
    _ ≤ matMax M * (∑ j, M i j * c j) := mul_le_mul_of_nonneg_left h2 (matMax_pos hM).le

private lemma osc_colScale_le [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) {u v : Fin m → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    osc (colScale M u) (colScale M v) ≤ osc u v := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let a := ratioMin v u
  let b := ratioMax v u
  have ha : 0 < a := ratioMin_pos hv hu
  have hlow : a ≤ ratioMin (colScale M u) (colScale M v) := by
    unfold ratioMin
    rw [le_inf'_iff]
    intro j _
    have hsu : 0 < ∑ i, u i * M i j := sum_pos (fun i _ => mul_pos (hu i) (hM i j)) univ_nonempty
    have hsv : 0 < ∑ i, v i * M i j := sum_pos (fun i _ => mul_pos (hv i) (hM i j)) univ_nonempty
    have heq : colScale M u j / colScale M v j = (∑ i, v i * M i j) / (∑ i, u i * M i j) := by
      unfold colScale
      field_simp [hn.ne', hsu.ne', hsv.ne']
    rw [heq, le_div_iff₀ hsu, mul_sum]
    apply sum_le_sum
    intro i _
    have hri : a * u i ≤ v i := (le_div_iff₀ (hu i)).mp (ratioMin_le v u i)
    calc a * (u i * M i j) = (a * u i) * M i j := by ring
      _ ≤ v i * M i j := mul_le_mul_of_nonneg_right hri (hM i j).le
  have hhigh : ratioMax (colScale M u) (colScale M v) ≤ b := by
    unfold ratioMax
    rw [sup'_le_iff]
    intro j _
    have hsu : 0 < ∑ i, u i * M i j := sum_pos (fun i _ => mul_pos (hu i) (hM i j)) univ_nonempty
    have hsv : 0 < ∑ i, v i * M i j := sum_pos (fun i _ => mul_pos (hv i) (hM i j)) univ_nonempty
    have heq : colScale M u j / colScale M v j = (∑ i, v i * M i j) / (∑ i, u i * M i j) := by
      unfold colScale
      field_simp [hn.ne', hsu.ne', hsv.ne']
    rw [heq, div_le_iff₀ hsu, mul_sum]
    apply sum_le_sum
    intro i _
    have hri : v i ≤ b * u i := (div_le_iff₀ (hu i)).mp (le_ratioMax v u i)
    calc v i * M i j ≤ (b * u i) * M i j := mul_le_mul_of_nonneg_right hri (hM i j).le
      _ = b * (u i * M i j) := by ring
  have hmin_pos : 0 < ratioMin (colScale M u) (colScale M v) :=
    ratioMin_pos (colScale_pos hM hu) (colScale_pos hM hv)
  calc osc (colScale M u) (colScale M v)
      = ratioMax (colScale M u) (colScale M v) / ratioMin (colScale M u) (colScale M v) := rfl
    _ ≤ b / a := div_le_div₀ (ha.le.trans (ratioMin_le_ratioMax v u)) hhigh ha hlow
    _ = osc v u := rfl
    _ = osc u v := osc_symm hu hv

private lemma osc_rowScale_sub_one_le [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) {y z : Fin n → ℝ}
    (hy : ∀ j, 0 < y j) (hz : ∀ j, 0 < z j)
    (hK : ∀ j j', y j / y j' ≤ matMax M / matMin M) :
    osc (rowScale M y) (rowScale M z) - 1 ≤ (1 - contrEps M) * (osc y z - 1) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let a := ratioMin z y
  let b := ratioMax z y
  let eps := contrEps M
  have ha : 0 < a := ratioMin_pos hz hy
  have hab : a ≤ b := ratioMin_le_ratioMax z y
  obtain ⟨j0, hj0⟩ := exists_ratioMin z y
  have hz0 : z j0 = a * y j0 := by
    have : z j0 / y j0 = a := hj0
    exact (div_eq_iff (hy j0).ne').mp this
  have hlow : a ≤ ratioMin (rowScale M y) (rowScale M z) := by
    unfold ratioMin
    rw [le_inf'_iff]
    intro i _
    have hsy : 0 < ∑ j, M i j * y j := sum_pos (fun j _ => mul_pos (hM i j) (hy j)) univ_nonempty
    have hsz : 0 < ∑ j, M i j * z j := sum_pos (fun j _ => mul_pos (hM i j) (hz j)) univ_nonempty
    have heq : rowScale M y i / rowScale M z i = (∑ j, M i j * z j) / (∑ j, M i j * y j) := by
      unfold rowScale
      field_simp [hm.ne', hsy.ne', hsz.ne']
    rw [heq, le_div_iff₀ hsy, mul_sum]
    apply sum_le_sum
    intro j _
    have hrj : a * y j ≤ z j := (le_div_iff₀ (hy j)).mp (ratioMin_le z y j)
    calc a * (M i j * y j) = M i j * (a * y j) := by ring
      _ ≤ M i j * z j := mul_le_mul_of_nonneg_left hrj (hM i j).le
  have hhigh : ratioMax (rowScale M y) (rowScale M z) ≤ b - eps * (b - a) := by
    unfold ratioMax
    rw [sup'_le_iff]
    intro i _
    have hsy : 0 < ∑ j, M i j * y j := sum_pos (fun j _ => mul_pos (hM i j) (hy j)) univ_nonempty
    have hsz : 0 < ∑ j, M i j * z j := sum_pos (fun j _ => mul_pos (hM i j) (hz j)) univ_nonempty
    have heq : rowScale M y i / rowScale M z i = (∑ j, M i j * z j) / (∑ j, M i j * y j) := by
      unfold rowScale
      field_simp [hm.ne', hsy.ne', hsz.ne']
    rw [heq, div_le_iff₀ hsy]
    have hweight : eps * (∑ j, M i j * y j) ≤ M i j0 * y j0 := by
      have hsy_le : ∑ j, M i j * y j ≤ (n : ℝ) * (matMax M * (matMax M / matMin M * y j0)) := by
        calc ∑ j, M i j * y j
            ≤ ∑ _j : Fin n, matMax M * (matMax M / matMin M * y j0) := by
              apply sum_le_sum
              intro j _
              have hyj : y j ≤ matMax M / matMin M * y j0 := (div_le_iff₀ (hy j0)).mp (hK j j0)
              exact mul_le_mul (le_matMax M i j) hyj (hy j).le (matMax_pos hM).le
          _ = (n : ℝ) * (matMax M * (matMax M / matMin M * y j0)) := by
              simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcalc : eps * ((n : ℝ) * (matMax M * (matMax M / matMin M * y j0))) =
          matMin M * y j0 := by
        have hmin_ne : matMin M ≠ 0 := (matMin_pos hM).ne'
        have hmax_ne : matMax M ≠ 0 := (matMax_pos hM).ne'
        dsimp [eps, contrEps]
        field_simp [hn.ne', hmin_ne, hmax_ne]
      calc eps * (∑ j, M i j * y j)
          ≤ eps * ((n : ℝ) * (matMax M * (matMax M / matMin M * y j0))) :=
            mul_le_mul_of_nonneg_left hsy_le (contrEps_pos hM).le
        _ = matMin M * y j0 := hcalc
        _ ≤ M i j0 * y j0 := mul_le_mul_of_nonneg_right (matMin_le M i j0) (hy j0).le
    have hdiff : M i j0 * y j0 * (b - a) ≤ b * (∑ j, M i j * y j) - ∑ j, M i j * z j := by
      have hterm : ∀ j : Fin n, 0 ≤ M i j * (b * y j - z j) := by
        intro j
        have hzj : z j ≤ b * y j := (div_le_iff₀ (hy j)).mp (le_ratioMax z y j)
        exact mul_nonneg (hM i j).le (sub_nonneg.mpr hzj)
      have hsum_eq : b * (∑ j, M i j * y j) - ∑ j, M i j * z j =
          ∑ j, M i j * (b * y j - z j) := by
        rw [mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        ring
      rw [hsum_eq]
      calc M i j0 * y j0 * (b - a)
          = M i j0 * (b * y j0 - z j0) := by rw [hz0]; ring
        _ ≤ ∑ j, M i j * (b * y j - z j) := single_le_sum (fun j _ => hterm j) (mem_univ j0)
    have hprod : eps * (b - a) * (∑ j, M i j * y j) ≤
        b * (∑ j, M i j * y j) - ∑ j, M i j * z j := by
      calc eps * (b - a) * (∑ j, M i j * y j)
          = (eps * (∑ j, M i j * y j)) * (b - a) := by ring
        _ ≤ (M i j0 * y j0) * (b - a) := mul_le_mul_of_nonneg_right hweight (sub_nonneg.mpr hab)
        _ ≤ b * (∑ j, M i j * y j) - ∑ j, M i j * z j := hdiff
    linarith
  let a' := ratioMin (rowScale M y) (rowScale M z)
  let b' := ratioMax (rowScale M y) (rowScale M z)
  have ha' : 0 < a' := ratioMin_pos (rowScale_pos hM hy) (rowScale_pos hM hz)
  have hab' : a' ≤ b' := ratioMin_le_ratioMax _ _
  have hsub' : b' - a' ≤ (1 - eps) * (b - a) := by
    have : b' ≤ b - eps * (b - a) := hhigh
    have : a ≤ a' := hlow
    linarith
  have hstep1 : b' / a' - 1 = (b' - a') / a' := by field_simp [ha'.ne']
  have hstep2 : (b' - a') / a' ≤ (b' - a') / a :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hab') ha hlow
  have hstep3 : (b' - a') / a ≤ ((1 - eps) * (b - a)) / a :=
    div_le_div_of_nonneg_right hsub' ha.le
  have hstep4 : ((1 - eps) * (b - a)) / a = (1 - eps) * (b / a - 1) := by
    field_simp [ha.ne']
  have hosc_eq : b / a = osc y z := by
    show osc z y = osc y z
    exact osc_symm hy hz
  calc osc (rowScale M y) (rowScale M z) - 1
      = b' / a' - 1 := rfl
    _ = (b' - a') / a' := hstep1
    _ ≤ (b' - a') / a := hstep2
    _ ≤ ((1 - eps) * (b - a)) / a := hstep3
    _ = (1 - eps) * (b / a - 1) := hstep4
    _ = (1 - eps) * (osc y z - 1) := by rw [hosc_eq]

private def sinkhornStep [NeZero m] (M : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) : Fin m → ℝ :=
  let c := colScale M u
  let r := rowScale M c
  fun i => r i / r 0

private lemma osc_sinkhornStep_sub_one_le [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) {u v : Fin m → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    osc (sinkhornStep M u) (sinkhornStep M v) - 1 ≤ (1 - contrEps M) * (osc u v - 1) := by
  have hcu := colScale_pos hM hu
  have hcv := colScale_pos hM hv
  have hru := rowScale_pos hM hcu
  have hrv := rowScale_pos hM hcv
  have heq : osc (sinkhornStep M u) (sinkhornStep M v) =
      osc (rowScale M (colScale M u)) (rowScale M (colScale M v)) := by
    unfold sinkhornStep
    rw [osc_div_left (hru 0), osc_div_right hru hrv (hrv 0)]
  rw [heq]
  have h1 : osc (rowScale M (colScale M u)) (rowScale M (colScale M v)) - 1 ≤
      (1 - contrEps M) * (osc (colScale M u) (colScale M v) - 1) :=
    osc_rowScale_sub_one_le hM hcu hcv (colScale_ratio_le hM hu)
  have h2 : osc (colScale M u) (colScale M v) - 1 ≤ osc u v - 1 :=
    sub_le_sub_right (osc_colScale_le hM hu hv) 1
  have hnonneg : 0 ≤ 1 - contrEps M := sub_nonneg.mpr (contrEps_le_one hM)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hnonneg)

private lemma sinkhornRow_succ [NeZero m] (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    sinkhornRow M (k + 1) = sinkhornStep M (sinkhornRow M k) := rfl

private lemma sinkhornRow_pos [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) : ∀ k i, 0 < sinkhornRow M k i
  | 0, _ => by simp [sinkhornRow]
  | k + 1, i => by
    have hk := sinkhornRow_pos hM k
    have hc := colScale_pos hM hk
    have hr := rowScale_pos hM hc
    exact div_pos (hr i) (hr 0)

private lemma sinkhornRow_zero_entry [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) : ∀ k, sinkhornRow M k 0 = 1
  | 0 => rfl
  | k + 1 => by
    have hr := rowScale_pos hM (colScale_pos hM (sinkhornRow_pos hM k))
    change rowScale M (colScale M (sinkhornRow M k)) 0 /
      rowScale M (colScale M (sinkhornRow M k)) 0 = 1
    exact div_self (hr 0).ne'

private lemma sinkhornRow_le [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) : ∀ k i, sinkhornRow M k i ≤ matMax M / matMin M
  | 0, _ => by
    change (1 : ℝ) ≤ matMax M / matMin M
    exact (one_le_div (matMin_pos hM)).mpr (matMin_le_matMax M)
  | k + 1, i => by
    have hc := colScale_pos hM (sinkhornRow_pos hM k)
    exact rowScale_ratio_le hM hc i 0

private lemma sinkhornRow_ge [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) : ∀ k i, matMin M / matMax M ≤ sinkhornRow M k i
  | 0, _ => by
    change matMin M / matMax M ≤ 1
    exact (div_le_one (matMax_pos hM)).mpr (matMin_le_matMax M)
  | k + 1, i => by
    have hc := colScale_pos hM (sinkhornRow_pos hM k)
    have hr := rowScale_pos hM hc
    have hinv : rowScale M (colScale M (sinkhornRow M k)) 0 /
        rowScale M (colScale M (sinkhornRow M k)) i ≤ matMax M / matMin M :=
      rowScale_ratio_le hM hc 0 i
    change matMin M / matMax M ≤
      rowScale M (colScale M (sinkhornRow M k)) i /
      rowScale M (colScale M (sinkhornRow M k)) 0
    rw [div_le_div_iff₀ (matMax_pos hM) (hr 0)]
    have hinv' := (div_le_div_iff₀ (hr i) (matMin_pos hM)).mp hinv
    linarith

private lemma osc_sinkhornRow_succ [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) :
    ∀ k, osc (sinkhornRow M (k + 1)) (sinkhornRow M k) - 1 ≤
      (1 - contrEps M) ^ k * (osc (sinkhornRow M 1) (sinkhornRow M 0) - 1)
  | 0 => by simp
  | k + 1 => by
    have ih := osc_sinkhornRow_succ hM k
    have hstep := osc_sinkhornStep_sub_one_le hM
      (sinkhornRow_pos hM (k + 1)) (sinkhornRow_pos hM k)
    have hnonneg : 0 ≤ 1 - contrEps M := sub_nonneg.mpr (contrEps_le_one hM)
    calc osc (sinkhornRow M (k + 2)) (sinkhornRow M (k + 1)) - 1
        ≤ (1 - contrEps M) * (osc (sinkhornRow M (k + 1)) (sinkhornRow M k) - 1) := hstep
      _ ≤ (1 - contrEps M) * ((1 - contrEps M) ^ k *
          (osc (sinkhornRow M 1) (sinkhornRow M 0) - 1)) :=
          mul_le_mul_of_nonneg_left ih hnonneg
      _ = (1 - contrEps M) ^ (k + 1) * (osc (sinkhornRow M 1) (sinkhornRow M 0) - 1) := by
          rw [pow_succ']; ring

private lemma abs_sub_le_of_osc [NeZero k] {u v : Fin k → ℝ} {K : ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hu0 : u 0 = 1) (hv0 : v 0 = 1)
    (huK : ∀ i, u i ≤ K) (hvK : ∀ i, v i ≤ K) (i : Fin k) :
    |u i - v i| ≤ K * (osc u v - 1) := by
  have hmin_le_one : ratioMin u v ≤ 1 := by
    calc ratioMin u v ≤ u 0 / v 0 := ratioMin_le u v 0
      _ = 1 := by rw [hu0, hv0, div_one]
  have hmin_pos : 0 < ratioMin u v := ratioMin_pos hu hv
  have hosc_ge_one : 1 ≤ osc u v := one_le_osc hu hv
  have h1 : u i - v i ≤ K * (osc u v - 1) := by
    have hrat : u i / v i ≤ osc u v := by
      have hmax : u i / v i ≤ ratioMax u v := le_ratioMax u v i
      have hdiv : ratioMax u v ≤ osc u v := by
        unfold osc
        exact (le_div_iff₀ hmin_pos).mpr (mul_le_of_le_one_right
          (hmin_pos.le.trans (ratioMin_le_ratioMax u v)) hmin_le_one)
      exact hmax.trans hdiv
    have hmul : u i ≤ osc u v * v i := (div_le_iff₀ (hv i)).mp hrat
    have hsub : u i - v i ≤ v i * (osc u v - 1) := by linarith
    exact hsub.trans (mul_le_mul_of_nonneg_right (hvK i) (sub_nonneg.mpr hosc_ge_one))
  have h2 : v i - u i ≤ K * (osc u v - 1) := by
    have hmin_le_one' : ratioMin v u ≤ 1 := by
      calc ratioMin v u ≤ v 0 / u 0 := ratioMin_le v u 0
        _ = 1 := by rw [hv0, hu0, div_one]
    have hmin_pos' : 0 < ratioMin v u := ratioMin_pos hv hu
    have hrat : v i / u i ≤ osc v u := by
      have hmax : v i / u i ≤ ratioMax v u := le_ratioMax v u i
      have hdiv : ratioMax v u ≤ osc v u := by
        unfold osc
        exact (le_div_iff₀ hmin_pos').mpr (mul_le_of_le_one_right
          (hmin_pos'.le.trans (ratioMin_le_ratioMax v u)) hmin_le_one')
      exact hmax.trans hdiv
    rw [osc_symm hu hv] at hrat
    have hmul : v i ≤ osc u v * u i := (div_le_iff₀ (hu i)).mp hrat
    have hsub : v i - u i ≤ u i * (osc u v - 1) := by linarith
    exact hsub.trans (mul_le_mul_of_nonneg_right (huK i) (sub_nonneg.mpr hosc_ge_one))
  rw [abs_le]
  exact ⟨by linarith, h1⟩

private lemma balanced_colScale [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    {r : Fin m → ℝ} {c : Fin n → ℝ}
    (hb : IsBalanced M r c) : c = colScale M r := by
  funext j
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hcol : c j * (∑ i, r i * M i j) = 1 / (n : ℝ) := by
    rw [mul_sum]
    convert hb.2.2.2 j using 1
    apply sum_congr rfl
    intro i _
    ring
  unfold colScale
  have hmul : c j * ((n : ℝ) * ∑ i, r i * M i j) = 1 := by
    calc c j * ((n : ℝ) * ∑ i, r i * M i j)
        = (n : ℝ) * (c j * ∑ i, r i * M i j) := by ring
      _ = (n : ℝ) * (1 / (n : ℝ)) := by rw [hcol]
      _ = 1 := mul_one_div_cancel hn.ne'
  exact eq_one_div_of_mul_eq_one_left hmul

private lemma balanced_rowScale [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    {r : Fin m → ℝ} {c : Fin n → ℝ}
    (hb : IsBalanced M r c) : r = rowScale M c := by
  funext i
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hrow : r i * (∑ j, M i j * c j) = 1 / (m : ℝ) := by
    rw [mul_sum]
    convert hb.2.2.1 i using 1
    apply sum_congr rfl
    intro j _
    ring
  unfold rowScale
  have hmul : r i * ((m : ℝ) * ∑ j, M i j * c j) = 1 := by
    calc r i * ((m : ℝ) * ∑ j, M i j * c j)
        = (m : ℝ) * (r i * ∑ j, M i j * c j) := by ring
      _ = (m : ℝ) * (1 / (m : ℝ)) := by rw [hrow]
      _ = 1 := mul_one_div_cancel hm.ne'
  exact eq_one_div_of_mul_eq_one_left hmul

private lemma uniqueness [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : ∀ i j, 0 < M i j) {r r' : Fin m → ℝ} {c c' : Fin n → ℝ}
    (hb : IsBalanced M r c) (hr0 : r 0 = 1) (hb' : IsBalanced M r' c') :
    ∃ t : ℝ, 0 < t ∧ (∀ i, r' i = t * r i) ∧ (∀ j, c' j = t⁻¹ * c j) := by
  have hc : c = colScale M r := balanced_colScale hb
  have hr : r = rowScale M c := balanced_rowScale hb
  have hc' : c' = colScale M r' := balanced_colScale hb'
  have hr' : r' = rowScale M c' := balanced_rowScale hb'
  have hfix : osc (sinkhornStep M r') (sinkhornStep M r) = osc r' r := by
    have hru := rowScale_pos hM (colScale_pos hM hb'.1)
    have hrv := rowScale_pos hM (colScale_pos hM hb.1)
    unfold sinkhornStep
    rw [osc_div_left (hru 0), osc_div_right hru hrv (hrv 0), ← hc', ← hc, ← hr', ← hr]
  have hcontr := osc_sinkhornStep_sub_one_le hM hb'.1 hb.1
  rw [hfix] at hcontr
  have heps : 0 < contrEps M := contrEps_pos hM
  have hge : 1 ≤ osc r' r := one_le_osc hb'.1 hb.1
  have hosc_eq : osc r' r = 1 := by nlinarith
  have hmin_pos : 0 < ratioMin r' r := ratioMin_pos hb'.1 hb.1
  have hmax_eq_min : ratioMax r' r = ratioMin r' r := by
    unfold osc at hosc_eq
    exact (div_eq_one_iff_eq hmin_pos.ne').mp hosc_eq
  have hconst : ∀ i, r' i / r i = r' 0 := by
    intro i
    have h1 : ratioMin r' r ≤ r' i / r i := ratioMin_le r' r i
    have h2 : r' i / r i ≤ ratioMax r' r := le_ratioMax r' r i
    have h3 : ratioMin r' r ≤ r' 0 / r 0 := ratioMin_le r' r 0
    have h4 : r' 0 / r 0 ≤ ratioMax r' r := le_ratioMax r' r 0
    rw [hr0, div_one] at h3 h4
    linarith
  refine ⟨r' 0, hb'.1 0, ?_, ?_⟩
  · intro i
    have := hconst i
    exact (div_eq_iff (hb.1 i).ne').mp this
  · intro j
    rw [hc', hc]
    unfold colScale
    have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hsum : 0 < ∑ i, r i * M i j :=
      sum_pos (fun i _ => mul_pos (hb.1 i) (hM i j)) univ_nonempty
    have hsum' : ∑ i, r' i * M i j = r' 0 * ∑ i, r i * M i j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      have hi : r' i = r' 0 * r i := (div_eq_iff (hb.1 i).ne').mp (hconst i)
      rw [hi]
      ring
    rw [hsum']
    field_simp [(hb'.1 0).ne', hn.ne', hsum.ne']

end

end OMA.P_mo_57962_c3

open Finset Filter Topology OMA.S_mo_57962_c3 OMA.P_mo_57962_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_57962_c3.main := by
  intro m n instm instn M hM
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let K := matMax M / matMin M
  let q := 1 - contrEps M
  let C := K * (osc (sinkhornRow M 1) (sinkhornRow M 0) - 1)
  have hq_lt : q < 1 := by
    dsimp [q]
    linarith [contrEps_pos hM]
  have h_cauchy : ∀ i : Fin m, CauchySeq (fun k => sinkhornRow M k i) := by
    intro i
    refine cauchySeq_of_le_geometric q C hq_lt fun k => ?_
    rw [Real.dist_eq, abs_sub_comm]
    have h1 := abs_sub_le_of_osc
      (sinkhornRow_pos hM (k + 1)) (sinkhornRow_pos hM k)
      (sinkhornRow_zero_entry hM (k + 1)) (sinkhornRow_zero_entry hM k)
      (sinkhornRow_le hM (k + 1)) (sinkhornRow_le hM k) i
    have h2 := osc_sinkhornRow_succ hM k
    have hK_pos : 0 ≤ K := (div_pos (matMax_pos hM) (matMin_pos hM)).le
    calc |sinkhornRow M (k + 1) i - sinkhornRow M k i|
        ≤ K * (osc (sinkhornRow M (k + 1)) (sinkhornRow M k) - 1) := h1
      _ ≤ K * (q ^ k * (osc (sinkhornRow M 1) (sinkhornRow M 0) - 1)) :=
          mul_le_mul_of_nonneg_left h2 hK_pos
      _ = C * q ^ k := by dsimp [C]; ring
  have h_exists_lim : ∀ i : Fin m, ∃ L : ℝ, Tendsto (fun k => sinkhornRow M k i) atTop (𝓝 L) :=
    fun i => cauchySeq_tendsto_of_complete (h_cauchy i)
  choose r hr_lim using h_exists_lim
  have hr_pos : ∀ i, 0 < r i := by
    intro i
    have hge : matMin M / matMax M ≤ r i :=
      ge_of_tendsto (hr_lim i) (Eventually.of_forall fun k => sinkhornRow_ge hM k i)
    exact (div_pos (matMin_pos hM) (matMax_pos hM)).trans_le hge
  have hr0 : r 0 = 1 := by
    have hconst : Tendsto (fun k => sinkhornRow M k 0) atTop (𝓝 (1 : ℝ)) := by
      simp_rw [sinkhornRow_zero_entry hM]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hr_lim 0) hconst
  let c : Fin n → ℝ := colScale M r
  have hc_pos : ∀ j, 0 < c j := colScale_pos hM hr_pos
  have hc_lim : ∀ j, Tendsto (fun k => sinkhornCol M k j) atTop (𝓝 (c j)) := by
    intro j
    have hden_pos : 0 < (n : ℝ) * ∑ i, r i * M i j :=
      mul_pos hn (sum_pos (fun i _ => mul_pos (hr_pos i) (hM i j)) univ_nonempty)
    have hsum_lim : Tendsto (fun k => ∑ i, sinkhornRow M k i * M i j) atTop
        (𝓝 (∑ i, r i * M i j)) := by
      refine tendsto_finsetSum univ fun i _ => ?_
      exact (hr_lim i).mul tendsto_const_nhds
    have hden_lim : Tendsto (fun k => (n : ℝ) * ∑ i, sinkhornRow M k i * M i j) atTop
        (𝓝 ((n : ℝ) * ∑ i, r i * M i j)) :=
      tendsto_const_nhds.mul hsum_lim
    exact tendsto_const_nhds.div hden_lim hden_pos.ne'
  have hmat_lim : ∀ i j,
      Tendsto (fun k => sinkhornMatrix M k i j) atTop (𝓝 (r i * c j * M i j)) := by
    intro i j
    exact ((hr_lim i).mul (hc_lim j)).mul tendsto_const_nhds
  have hrow_lim : ∀ i,
      Tendsto (fun k => rowScale M (sinkhornCol M k) i) atTop (𝓝 (rowScale M c i)) := by
    intro i
    have hden_pos : 0 < (m : ℝ) * ∑ j, M i j * c j :=
      mul_pos hm (sum_pos (fun j _ => mul_pos (hM i j) (hc_pos j)) univ_nonempty)
    have hsum_lim : Tendsto (fun k => ∑ j, M i j * sinkhornCol M k j) atTop
        (𝓝 (∑ j, M i j * c j)) := by
      refine tendsto_finsetSum univ fun j _ => ?_
      exact tendsto_const_nhds.mul (hc_lim j)
    have hden_lim : Tendsto (fun k => (m : ℝ) * ∑ j, M i j * sinkhornCol M k j) atTop
        (𝓝 ((m : ℝ) * ∑ j, M i j * c j)) :=
      tendsto_const_nhds.mul hsum_lim
    exact tendsto_const_nhds.div hden_lim hden_pos.ne'
  have hr_fix : ∀ i, r i = rowScale M c i / rowScale M c 0 := by
    intro i
    have h1 : Tendsto (fun k => sinkhornRow M (k + 1) i) atTop (𝓝 (r i)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (hr_lim i)
    have h2 : Tendsto (fun k => sinkhornRow M (k + 1) i) atTop
        (𝓝 (rowScale M c i / rowScale M c 0)) :=
      (hrow_lim i).div (hrow_lim 0) (rowScale_pos hM hc_pos 0).ne'
    exact tendsto_nhds_unique h1 h2
  have hcol_sum : ∀ j, (∑ i, r i * c j * M i j) = 1 / (n : ℝ) := by
    intro j
    have hsum : 0 < ∑ i, r i * M i j :=
      sum_pos (fun i _ => mul_pos (hr_pos i) (hM i j)) univ_nonempty
    have heq : (∑ i, r i * c j * M i j) = c j * (∑ i, r i * M i j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [heq]
    dsimp [c, colScale]
    field_simp [hn.ne', hsum.ne']
  have hrow_const : ∀ i, (∑ j, r i * c j * M i j) = 1 / ((m : ℝ) * rowScale M c 0) := by
    intro i
    have hsum : 0 < ∑ j, M i j * c j :=
      sum_pos (fun j _ => mul_pos (hM i j) (hc_pos j)) univ_nonempty
    have heq : (∑ j, r i * c j * M i j) = r i * (∑ j, M i j * c j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    rw [heq, hr_fix i]
    unfold rowScale
    have hd0 : 0 < ∑ j, M 0 j * c j :=
      sum_pos (fun j _ => mul_pos (hM 0 j) (hc_pos j)) univ_nonempty
    field_simp [hm.ne', hsum.ne', hd0.ne']
  have hrow_sum : ∀ i, (∑ j, r i * c j * M i j) = 1 / (m : ℝ) := by
    have htot : (∑ i, ∑ j, r i * c j * M i j) = 1 := by
      rw [sum_comm]
      simp_rw [hcol_sum]
      simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hn.ne']
    have htot' : (∑ i, ∑ j, r i * c j * M i j) = (m : ℝ) * (1 / ((m : ℝ) * rowScale M c 0)) := by
      simp_rw [hrow_const]
      simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hinv : 1 / ((m : ℝ) * rowScale M c 0) = 1 / (m : ℝ) := by
      have h1 : (m : ℝ) * (1 / ((m : ℝ) * rowScale M c 0)) = 1 := htot'.symm.trans htot
      exact (eq_div_iff hm.ne').mpr (by linarith)
    intro i
    rw [hrow_const i, hinv]
  have hbal : IsBalanced M r c := ⟨hr_pos, hc_pos, hrow_sum, hcol_sum⟩
  exact ⟨r, c, hbal, hr0, hr_lim, hc_lim, hmat_lim, fun r' c' hb' =>
    uniqueness hM hbal hr0 hb'⟩
