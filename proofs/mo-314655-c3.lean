import OMAStatements.S_mo_314655_c3

/-!
Proof of `OMA.S_mo_314655_c3.main`.

The global orbit-recursion lemmas (`down_spec`, `advance_deriv`, `up_spec`,
`floor_prev`, `globalSol_forward`, `globalSol_regular`, `globalSol_pde`)
adapt the architecture of `mo-314655-c2` to the explicit bump function `bump`
and explicit Borel-cutoff scaling `borelScale`, while adding the Laplace-domain
series convergence and functional equation, the cutoff-free inverse Laplace
series (term-by-term inversion, zero delay, lattice, and negative-time
half-plane), the explicit backward formula for `x / α < -1`, and lattice
agreement between `globalSol` and `invSol`.
-/

namespace OMA.P_mo_314655_c3

open OMA.S_mo_314655_c3
open Filter MeasureTheory Set
open scoped ContDiff Topology Polynomial

noncomputable section

/-! Section 0: Elementary properties of Φ and Ψ -/

private lemma Φ_mul_exp (x : ℝ) : Φ x * Real.exp x = (Real.exp x - 1) ^ 2 := by
  unfold Φ
  rw [Real.exp_neg]
  have h : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  field_simp
  ring

private lemma Φ_nonneg (x : ℝ) : 0 ≤ Φ x := by
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hmul : 0 ≤ Φ x * Real.exp x := by
    rw [Φ_mul_exp]
    exact sq_nonneg _
  exact nonneg_of_mul_nonneg_left hmul hpos

private lemma Φ_eq_zero_iff (x : ℝ) : Φ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : (Real.exp x - 1) ^ 2 = 0 := by
      rw [← Φ_mul_exp, h, zero_mul]
    have hexp : Real.exp x = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact (Real.exp_eq_one_iff x).mp hexp
  · rintro rfl
    norm_num [Φ]

private lemma Φ_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 0 < Φ x :=
  lt_of_le_of_ne (Φ_nonneg x) (Ne.symm (mt (Φ_eq_zero_iff x).mp hx))

private lemma Φ_neg (x : ℝ) : Φ (-x) = Φ x := by
  simp [Φ, add_comm]

private lemma Φ_le_Φ_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) : Φ x ≤ Φ y := by
  have hxy : Φ |x| ≤ Φ |y| := by
    have ha : 0 ≤ |x| := abs_nonneg x
    have h1 : Real.exp |x| ≤ Real.exp |y| := Real.exp_le_exp.mpr h
    have h2 : Real.exp (-(|x| + |y|)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [abs_nonneg y]
    have hdiff : Φ |y| - Φ |x| =
        (Real.exp |y| - Real.exp |x|) * (1 - Real.exp (-(|x| + |y|))) := by
      unfold Φ
      have hprod : Real.exp |y| * Real.exp (-(|x| + |y|)) = Real.exp (-|x|) := by
        rw [← Real.exp_add]; congr 1; ring
      have hprod2 : Real.exp |x| * Real.exp (-(|x| + |y|)) = Real.exp (-|y|) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hfx : Φ |x| = Φ x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, Φ_neg]
  have hfy : Φ |y| = Φ y := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_nonpos hy, Φ_neg]
  rwa [hfx, hfy] at hxy

private lemma Φ_add_Ψ (x : ℝ) : Φ x + Ψ x = Real.exp x - 1 := by
  unfold Φ Ψ
  ring

private lemma Φ_zero : Φ 0 = 0 := by norm_num [Φ]
private lemma Ψ_zero : Ψ 0 = 0 := by norm_num [Ψ]

private lemma Ψ_eq_zero_iff (x : ℝ) : Ψ x = 0 ↔ x = 0 := by
  unfold Ψ
  constructor
  · intro h
    have h1 : Real.exp (-x) = 1 := (sub_eq_zero.mp h).symm
    exact neg_eq_zero.mp ((Real.exp_eq_one_iff (-x)).mp h1)
  · rintro rfl
    norm_num

/-! Section 1: Uniform product bound and Laplace-domain solution -/

private lemma prod_bound_of_eventually_le_one_add {f : ℕ → ℝ} {r C : ℝ}
    (hf : ∀ j, 0 ≤ f j) (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (N : ℕ) (hN : ∀ j ≥ N, f j ≤ 1 + C * r ^ j) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ∏ j ∈ Finset.range k, f j ≤ M := by
  let P0 : ℝ := ∏ j ∈ Finset.range N, max 1 (f j)
  have hP0_ge : 1 ≤ P0 := by
    apply Finset.one_le_prod
    intro j _
    exact le_max_left 1 (f j)
  have hP0_nonneg : 0 ≤ P0 := by linarith
  refine ⟨P0 * Real.exp (C / (1 - r)), by positivity, fun k => ?_⟩
  let A := (Finset.range k).filter (fun j => j < N)
  let B := (Finset.range k).filter (fun j => ¬ j < N)
  have hsplit : ∏ j ∈ Finset.range k, f j = (∏ j ∈ A, f j) * (∏ j ∈ B, f j) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range k) (fun j => j < N)]
  rw [hsplit]
  have hA : ∏ j ∈ A, f j ≤ P0 := by
    calc
      ∏ j ∈ A, f j ≤ ∏ j ∈ A, max 1 (f j) :=
        Finset.prod_le_prod (fun j _ => hf j) (fun j _ => le_max_right 1 (f j))
      _ ≤ ∏ j ∈ Finset.range N, max 1 (f j) := by
        have hsub : A ⊆ Finset.range N := fun j hj =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        rw [← Finset.prod_sdiff hsub]
        have hge1 : 1 ≤ ∏ j ∈ Finset.range N \ A, max 1 (f j) :=
          Finset.one_le_prod (fun j _ => le_max_left 1 (f j))
        have hnn : 0 ≤ ∏ j ∈ A, max 1 (f j) :=
          Finset.prod_nonneg (fun j _ => le_trans zero_le_one (le_max_left 1 (f j)))
        nlinarith
  have hB : ∏ j ∈ B, f j ≤ Real.exp (C / (1 - r)) := by
    calc
      ∏ j ∈ B, f j ≤ ∏ j ∈ B, Real.exp (C * r ^ j) := by
        apply Finset.prod_le_prod (fun j _ => hf j)
        intro j hj
        have hge : N ≤ j := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
        exact (hN j hge).trans (by linarith [Real.add_one_le_exp (C * r ^ j)])
      _ = Real.exp (∑ j ∈ B, C * r ^ j) := (Real.exp_sum B _).symm
      _ ≤ Real.exp (C / (1 - r)) := by
        apply Real.exp_le_exp.mpr
        calc
          ∑ j ∈ B, C * r ^ j ≤ ∑ j ∈ Finset.range k, C * r ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun j _ _ => by positivity)
          _ = C * ∑ j ∈ Finset.range k, r ^ j := (Finset.mul_sum _ _ _).symm
          _ = C * ((1 - r ^ k) / (1 - r)) := by
            rw [geom_sum_eq (ne_of_lt hr1)]
            have hne1 : r - 1 ≠ 0 := by linarith
            have hne2 : 1 - r ≠ 0 := by linarith
            field_simp
            ring
          _ ≤ C * (1 / (1 - r)) := by
            apply mul_le_mul_of_nonneg_left _ hC
            apply div_le_div_of_nonneg_right _ (by linarith)
            linarith [pow_nonneg hr0 k]
          _ = C / (1 - r) := by ring
  have hA_nonneg : 0 ≤ ∏ j ∈ A, f j := Finset.prod_nonneg (fun j _ => hf j)
  have hB_nonneg : 0 ≤ ∏ j ∈ B, f j := Finset.prod_nonneg (fun j _ => hf j)
  exact mul_le_mul hA hB hB_nonneg hP0_nonneg

private lemma laplaceTerm_norm_summable {α s x : ℝ} (hα : α ≠ 0) :
    Summable (fun k => ‖laplaceTerm α s x k‖) := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · -- α < 0: x - j * α → +∞
    have hstep : 0 < -α := neg_pos.mpr hneg
    have htend : Tendsto (fun j : ℕ => x - (j : ℝ) * α) atTop atTop := by
      have : (fun j : ℕ => x - (j : ℝ) * α) = fun j : ℕ => x + (-α) * (j : ℝ) := by
        ext j; ring
      rw [this]
      exact tendsto_const_nhds.add_atTop
        (Tendsto.const_mul_atTop hstep tendsto_natCast_atTop_atTop)
    have hexp : Tendsto (fun j : ℕ => Real.exp (x - (j : ℝ) * α)) atTop atTop :=
      Real.tendsto_exp_atTop.comp htend
    obtain ⟨N1, hN1⟩ := eventually_atTop.mp (htend.eventually_ge_atTop (0 : ℝ))
    obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hexp.eventually_ge_atTop (|s| + 4))
    let N := max N1 N2
    have hbound : ∀ j ≥ N,
        |Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))| ≤ (1 / 2 : ℝ) ∧
        |1 / (s - Φ (x - (j : ℝ) * α))| ≤ (1 / 2 : ℝ) := by
      intro j hj
      have hj1 : 0 ≤ x - (j : ℝ) * α := hN1 j (le_trans (le_max_left _ _) hj)
      have hj2 : |s| + 4 ≤ Real.exp (x - (j : ℝ) * α) := hN2 j (le_trans (le_max_right _ _) hj)
      have hΦ : |s| + 2 ≤ Φ (x - (j : ℝ) * α) := by
        unfold Φ
        linarith [Real.exp_pos (-(x - (j : ℝ) * α))]
      have hden_pos : 2 ≤ Φ (x - (j : ℝ) * α) - s := by
        linarith [le_abs_self s]
      have hden : 2 ≤ |s - Φ (x - (j : ℝ) * α)| := by
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        exact hden_pos
      have hΨ0 : 0 ≤ Ψ (x - (j : ℝ) * α) := by
        unfold Ψ
        have : Real.exp (-(x - (j : ℝ) * α)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; linarith
        linarith
      have hΨ1 : Ψ (x - (j : ℝ) * α) ≤ 1 := by
        unfold Ψ
        linarith [Real.exp_pos (-(x - (j : ℝ) * α))]
      have hΨ : |Ψ (x - (j : ℝ) * α)| ≤ 1 := by
        rw [abs_of_nonneg hΨ0]; exact hΨ1
      constructor
      · rw [abs_div]
        exact (div_le_div₀ (by positivity) hΨ (by positivity) hden)
      · rw [abs_div, abs_one]
        exact (div_le_div₀ (by positivity) le_rfl (by positivity) hden)
    let P0 : ℝ := ∏ j ∈ Finset.range N,
      max 1 |Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))|
    have hP0 : 1 ≤ P0 := Finset.one_le_prod (fun j _ => le_max_left _ _)
    refine Summable.of_norm_bounded_eventually
      (g := fun k : ℕ => P0 * (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k) ?_ ?_
    · exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    · rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop N] with k hk
      rw [norm_norm, Real.norm_eq_abs]
      unfold laplaceTerm
      rw [abs_div, Finset.abs_prod]
      have hsplit : Finset.range k = Finset.range N ∪ Finset.Ico N k := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range N) (Finset.Ico N k) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
      rw [hsplit, Finset.prod_union hdisj]
      have h1 : ∏ j ∈ Finset.range N,
          |Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))| ≤ P0 :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => le_max_right _ _)
      have h2 : ∏ j ∈ Finset.Ico N k,
          |Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))| ≤ (1 / 2 : ℝ) ^ (k - N) := by
        calc
          ∏ j ∈ Finset.Ico N k, |Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))|
              ≤ ∏ _j ∈ Finset.Ico N k, (1 / 2 : ℝ) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _)
              (fun j hj => (hbound j (Finset.mem_Ico.mp hj).1).1)
          _ = (1 / 2 : ℝ) ^ (k - N) := by rw [Finset.prod_const, Nat.card_Ico]
      have h3 : 1 / |s - Φ (x - (k : ℝ) * α)| ≤ 1 / 2 := by
        simpa [abs_div, abs_one] using (hbound k hk).2
      have hprod_le : (∏ j ∈ Finset.range N, |Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))|) *
          (∏ j ∈ Finset.Ico N k, |Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))|) ≤
          P0 * (1 / 2 : ℝ) ^ (k - N) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by linarith)
      have hpow : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - N) := by
        have hkN : k = (k - N) + N := (Nat.sub_add_cancel hk).symm
        conv_lhs => rw [hkN, pow_add]
        have hmul1 : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (2 : ℝ) ^ N * ((1 / 2 : ℝ) ^ (k - N) * (1 / 2 : ℝ) ^ N)
            = (1 / 2 : ℝ) ^ (k - N) * ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N) := by ring
          _ = (1 / 2 : ℝ) ^ (k - N) := by rw [hmul1, mul_one]
      calc
        ((∏ j ∈ Finset.range N, |Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))|) *
          (∏ j ∈ Finset.Ico N k, |Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))|)) /
          |s - Φ (x - (k : ℝ) * α)|
          = ((∏ j ∈ Finset.range N, |Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))|) *
            (∏ j ∈ Finset.Ico N k, |Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))|)) *
            (1 / |s - Φ (x - (k : ℝ) * α)|) := by ring
        _ ≤ (P0 * (1 / 2 : ℝ) ^ (k - N)) * (1 / 2) :=
          mul_le_mul hprod_le h3 (by positivity) (by positivity)
        _ ≤ P0 * (1 / 2 : ℝ) ^ (k - N) := by
          have : 0 ≤ P0 * (1 / 2 : ℝ) ^ (k - N) := by positivity
          linarith
        _ = P0 * (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k := by rw [← hpow]; ring
  · -- α > 0: x - j * α → -∞
    have htend : Tendsto (fun j : ℕ => (j : ℝ) * α - x) atTop atTop := by
      have : (fun j : ℕ => (j : ℝ) * α - x) = fun j : ℕ => α * (j : ℝ) + (-x) := by
        ext j; ring
      rw [this]
      exact (Tendsto.const_mul_atTop hpos tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    have hexp : Tendsto (fun j : ℕ => Real.exp ((j : ℝ) * α - x)) atTop atTop :=
      Real.tendsto_exp_atTop.comp htend
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hexp.eventually_ge_atTop (2 * (|s| + 3)))
    have hstep : ∀ j ≥ N,
        let Mj := Real.exp ((j : ℝ) * α - x)
        |Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))| ≤
          1 + (2 * (|s| + 2) * Real.exp x) * (Real.exp (-α)) ^ j ∧
        |1 / (s - Φ (x - (j : ℝ) * α))| ≤ (2 * Real.exp x) * (Real.exp (-α)) ^ j := by
      intro j hj
      dsimp only
      set Mj := Real.exp ((j : ℝ) * α - x)
      have hMj : 2 * (|s| + 3) ≤ Mj := hN j hj
      have hMj_pos : 0 < Mj := Real.exp_pos _
      have hMj_ge6 : 6 ≤ Mj := by linarith [abs_nonneg s]
      have hMj_inv : Real.exp (x - (j : ℝ) * α) = Mj⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have hMj_pow : Mj⁻¹ = Real.exp x * (Real.exp (-α)) ^ j := by
        rw [← hMj_inv, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      have hΦ_eq : Φ (x - (j : ℝ) * α) = Mj + Mj⁻¹ - 2 := by
        unfold Φ
        rw [show -(x - (j : ℝ) * α) = (j : ℝ) * α - x by ring, hMj_inv]
      have hΨ_eq : Ψ (x - (j : ℝ) * α) = 1 - Mj := by
        unfold Ψ
        rw [show -(x - (j : ℝ) * α) = (j : ℝ) * α - x by ring]
      have hden_ge : Mj / 2 ≤ Φ (x - (j : ℝ) * α) - s := by
        rw [hΦ_eq]
        have h1 : 0 < Mj⁻¹ := inv_pos.mpr hMj_pos
        linarith [le_abs_self s]
      have hden_pos : 0 < Φ (x - (j : ℝ) * α) - s := by linarith
      have habs_den : |s - Φ (x - (j : ℝ) * α)| = Φ (x - (j : ℝ) * α) - s := by
        rw [abs_sub_comm, abs_of_pos hden_pos]
      have habs_num : |Ψ (x - (j : ℝ) * α)| = Mj - 1 := by
        rw [hΨ_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      constructor
      · rw [abs_div, habs_num, habs_den]
        have hdiff : Mj - 1 - (Φ (x - (j : ℝ) * α) - s) ≤ |s| + 2 := by
          rw [hΦ_eq]
          have h1 : 0 < Mj⁻¹ := inv_pos.mpr hMj_pos
          linarith [le_abs_self s]
        calc
          (Mj - 1) / (Φ (x - (j : ℝ) * α) - s)
            = 1 + (Mj - 1 - (Φ (x - (j : ℝ) * α) - s)) / (Φ (x - (j : ℝ) * α) - s) := by
              field_simp; ring
          _ ≤ 1 + (|s| + 2) / (Mj / 2) := by gcongr
          _ = 1 + (2 * (|s| + 2)) * Mj⁻¹ := by ring
          _ = 1 + (2 * (|s| + 2) * Real.exp x) * (Real.exp (-α)) ^ j := by rw [hMj_pow]; ring
      · rw [abs_div, abs_one, habs_den]
        calc
          1 / (Φ (x - (j : ℝ) * α) - s) ≤ 1 / (Mj / 2) :=
            one_div_le_one_div_of_le (by linarith) hden_ge
          _ = 2 * Mj⁻¹ := by ring
          _ = (2 * Real.exp x) * (Real.exp (-α)) ^ j := by rw [hMj_pow]; ring
    have hr1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
    obtain ⟨M, hM0, hM⟩ := prod_bound_of_eventually_le_one_add
      (f := fun j => |Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))|)
      (r := Real.exp (-α)) (C := 2 * (|s| + 2) * Real.exp x)
      (fun _ => abs_nonneg _) (Real.exp_pos _).le hr1 (by positivity) N
      (fun j hj => (hstep j hj).1)
    refine Summable.of_norm_bounded_eventually
      (g := fun k : ℕ => (M * (2 * Real.exp x)) * (Real.exp (-α)) ^ k) ?_ ?_
    · exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left _
    · rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop N] with k hk
      rw [norm_norm, Real.norm_eq_abs]
      unfold laplaceTerm
      rw [abs_div, Finset.abs_prod]
      have h2 : 1 / |s - Φ (x - (k : ℝ) * α)| ≤ (2 * Real.exp x) * (Real.exp (-α)) ^ k := by
        simpa [abs_div, abs_one] using (hstep k hk).2
      calc
        (∏ j ∈ Finset.range k, |Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))|) /
            |s - Φ (x - (k : ℝ) * α)|
          = (∏ j ∈ Finset.range k, |Ψ (x - (j : ℝ) * α) / (s - Φ (x - (j : ℝ) * α))|) *
            (1 / |s - Φ (x - (k : ℝ) * α)|) := by ring
        _ ≤ M * ((2 * Real.exp x) * (Real.exp (-α)) ^ k) :=
          mul_le_mul (hM k) h2 (by positivity) hM0
        _ = (M * (2 * Real.exp x)) * (Real.exp (-α)) ^ k := by ring

private lemma laplaceTerm_summable {α s x : ℝ} (hα : α ≠ 0) :
    Summable (laplaceTerm α s x) :=
  (laplaceTerm_norm_summable hα).of_norm

private lemma laplaceTerm_succ (α s x : ℝ) (k : ℕ) :
    laplaceTerm α s x (k + 1) =
      (Ψ x / (s - Φ x)) * laplaceTerm α s (x - α) k := by
  unfold laplaceTerm
  rw [Finset.prod_range_succ']
  have h0 : x - ((0 : ℕ) : ℝ) * α = x := by simp
  have hshift : ∀ j : ℕ, x - ((j + 1 : ℕ) : ℝ) * α = (x - α) - (j : ℝ) * α := by
    intro j; push_cast; ring
  simp_rw [hshift, h0]
  ring

private lemma laplaceSol_eq_zero (x s : ℝ) (hs : s ≠ Φ x + Ψ x) :
    s * laplaceSol 0 s x - 1 = Φ x * laplaceSol 0 s x + Ψ x * laplaceSol 0 s (x - 0) := by
  simp only [laplaceSol, ↓reduceIte, sub_zero]
  have hne : s - (Φ x + Ψ x) ≠ 0 := sub_ne_zero.mpr hs
  field_simp
  ring

private lemma laplaceSol_eq_nonzero {α x s : ℝ} (hα : α ≠ 0)
    (hs : ∀ k : ℕ, s ≠ Φ (x - (k : ℝ) * α)) :
    HasSum (laplaceTerm α s x) (laplaceSol α s x) ∧
    s * laplaceSol α s x - 1 = Φ x * laplaceSol α s x + Ψ x * laplaceSol α s (x - α) := by
  have hsum : Summable (laplaceTerm α s x) := laplaceTerm_summable hα
  have hsum' : Summable (laplaceTerm α s (x - α)) := laplaceTerm_summable hα
  have hval : laplaceSol α s x = ∑' k, laplaceTerm α s x k := by simp [laplaceSol, hα]
  have hval' : laplaceSol α s (x - α) = ∑' k, laplaceTerm α s (x - α) k := by simp [laplaceSol, hα]
  constructor
  · rw [hval]; exact hsum.hasSum
  · have hsplit : ∑' k, laplaceTerm α s x k =
        laplaceTerm α s x 0 + ∑' k, laplaceTerm α s x (k + 1) :=
      hsum.tsum_eq_zero_add
    have h0 : laplaceTerm α s x 0 = 1 / (s - Φ x) := by simp [laplaceTerm]
    have hrec : ∑' k, laplaceTerm α s x (k + 1) =
        (Ψ x / (s - Φ x)) * ∑' k, laplaceTerm α s (x - α) k := by
      simp_rw [laplaceTerm_succ]
      exact tsum_mul_left
    have hU : laplaceSol α s x =
        1 / (s - Φ x) + (Ψ x / (s - Φ x)) * laplaceSol α s (x - α) := by
      rw [hval, hval', hsplit, h0, hrec]
    have hne : s - Φ x ≠ 0 := by
      have := hs 0; simp at this; exact sub_ne_zero.mpr this
    rw [hU]
    field_simp
    ring

private lemma laplaceSol_at_zero (α s : ℝ) : laplaceSol α s 0 = s⁻¹ := by
  by_cases hα : α = 0
  · subst α
    simp [laplaceSol, Φ_zero, Ψ_zero]
  · simp only [laplaceSol, hα, ↓reduceIte]
    have hterm : ∀ k : ℕ, laplaceTerm α s 0 k = if k = 0 then s⁻¹ else 0 := by
      intro k
      cases k with
      | zero => simp [laplaceTerm, Φ_zero]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [laplaceTerm_succ, Ψ_zero, zero_div, zero_mul]
    simp_rw [hterm]
    exact (hasSum_ite_eq 0 s⁻¹).tsum_eq

/-! Section 2: Cutoff-free inverse Laplace series -/

private lemma invKernel_zero (α x : ℝ) (k : ℕ) :
    invKernel α x k 0 = if k = 0 then 1 else 0 := by
  cases k <;> simp [invKernel]

private lemma invKernel_succ_eq (α x : ℝ) (k : ℕ) (t : ℝ) :
    invKernel α x (k + 1) t =
      Real.exp (Φ x * t) * ∫ u in (0 : ℝ)..t, Real.exp (-(Φ x * u)) * invKernel α (x - α) k u := by
  rw [invKernel, ← intervalIntegral.integral_const_mul]
  congr 1; ext u
  rw [← mul_assoc, ← Real.exp_add]
  congr 2; ring

private lemma invKernel_hasDerivAt_and_cont (α x : ℝ) (k : ℕ) :
    Continuous (invKernel α x k) ∧
    (k = 0 → ∀ t, HasDerivAt (invKernel α x 0) (Φ x * invKernel α x 0 t) t) ∧
    (∀ m, k = m + 1 → ∀ t, HasDerivAt (invKernel α x (m + 1))
      (Φ x * invKernel α x (m + 1) t + invKernel α (x - α) m t) t) := by
  induction k generalizing x with
  | zero =>
    refine ⟨by change Continuous (fun t => Real.exp (Φ x * t)); fun_prop, fun _ t => ?_,
      fun _ h => absurd h (by omega)⟩
    have h := ((hasDerivAt_id' t).const_mul (Φ x)).exp
    simpa [invKernel, mul_comm] using h
  | succ m ih =>
    have hcont_prev : Continuous (invKernel α (x - α) m) := (ih (x - α)).1
    have hderiv : ∀ t, HasDerivAt (invKernel α x (m + 1))
        (Φ x * invKernel α x (m + 1) t + invKernel α (x - α) m t) t := by
      intro t
      have heq : invKernel α x (m + 1) = fun y =>
          Real.exp (Φ x * y) * ∫ u in (0 : ℝ)..y, Real.exp (-(Φ x * u)) * invKernel α (x - α) m u := by
        ext y; exact invKernel_succ_eq α x m y
      rw [heq]
      let w := fun u : ℝ => Real.exp (-(Φ x * u)) * invKernel α (x - α) m u
      have hw : Continuous w := by unfold w; fun_prop
      have hi := intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 t)
        (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
      have he := ((hasDerivAt_id' t).const_mul (Φ x)).exp
      convert! he.mul hi using 1
      have hcancel : Real.exp (Φ x * t) * w t = invKernel α (x - α) m t := by
        unfold w
        rw [← mul_assoc, ← Real.exp_add]
        simp
      simp only [mul_one]
      rw [← hcancel]
      dsimp only [w]
      ring
    refine ⟨continuous_iff_continuousAt.mpr (fun t => (hderiv t).continuousAt),
      fun h => absurd h (by omega), fun m' hm => ?_⟩
    cases hm
    exact hderiv

private lemma invKernel_nonneg_and_le {α x B : ℝ} {k : ℕ}
    (hB : ∀ j ≤ k, Φ (x - (j : ℝ) * α) ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ invKernel α x k t ∧ invKernel α x k t ≤ t ^ k / (k.factorial : ℝ) * Real.exp (B * t) := by
  induction k generalizing x t with
  | zero =>
    have hxB : Φ x ≤ B := by simpa using hB 0 le_rfl
    simp only [invKernel, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxB ht)⟩
  | succ m ih =>
    have hxB : Φ x ≤ B := by simpa using hB 0 (Nat.zero_le _)
    have hprev : ∀ j ≤ m, Φ ((x - α) - (j : ℝ) * α) ≤ B := by
      intro j hj
      have := hB (j + 1) (Nat.succ_le_succ hj)
      convert this using 2; push_cast; ring
    have hcont : Continuous (invKernel α (x - α) m) := (invKernel_hasDerivAt_and_cont α (x - α) m).1
    have hI1 : IntervalIntegrable (fun u => Real.exp (Φ x * (t - u)) * invKernel α (x - α) m u)
        volume 0 t := (Continuous.mul (by fun_prop) hcont).intervalIntegrable 0 t
    have hI2 : IntervalIntegrable (fun u => (u ^ m / (m.factorial : ℝ)) * Real.exp (B * t))
        volume 0 t := (by fun_prop : Continuous _).intervalIntegrable 0 t
    rw [invKernel]
    constructor
    · exact intervalIntegral.integral_nonneg ht (fun u hu =>
        mul_nonneg (Real.exp_pos _).le (ih hprev hu.1).1)
    · calc
        ∫ u in (0 : ℝ)..t, Real.exp (Φ x * (t - u)) * invKernel α (x - α) m u
          ≤ ∫ u in (0 : ℝ)..t, (u ^ m / (m.factorial : ℝ)) * Real.exp (B * t) := by
            apply intervalIntegral.integral_mono_on ht hI1 hI2
            intro u hu
            have h1 := ih hprev hu.1
            have h2 : Real.exp (Φ x * (t - u)) ≤ Real.exp (B * (t - u)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxB (sub_nonneg.mpr hu.2))
            calc
              Real.exp (Φ x * (t - u)) * invKernel α (x - α) m u
                ≤ Real.exp (B * (t - u)) * (u ^ m / (m.factorial : ℝ) * Real.exp (B * u)) :=
                  mul_le_mul h2 h1.2 h1.1 (Real.exp_pos _).le
              _ = (u ^ m / (m.factorial : ℝ)) * (Real.exp (B * (t - u)) * Real.exp (B * u)) := by ring
              _ = (u ^ m / (m.factorial : ℝ)) * Real.exp (B * t) := by
                  rw [← Real.exp_add]; congr 2; ring
        _ = (∫ u in (0 : ℝ)..t, u ^ m) / (m.factorial : ℝ) * Real.exp (B * t) := by
            simp_rw [div_eq_mul_inv, mul_assoc]
            rw [intervalIntegral.integral_mul_const]
        _ = t ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp (B * t) := by
            rw [integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.factorial_succ]
            push_cast
            field_simp

private lemma pow_mul_exp_le_exp_half {c : ℝ} (hc : 0 < c) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ k * Real.exp (-c * t) ≤
      (k.factorial : ℝ) / (c / 2) ^ k * Real.exp (-(c / 2) * t) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have h1 : ((c / 2) * t) ^ k / (k.factorial : ℝ) ≤ Real.exp ((c / 2) * t) :=
    Real.pow_div_factorial_le_exp ((c / 2) * t) (mul_nonneg hc2.le ht) k
  have h2 : t ^ k ≤ (k.factorial : ℝ) / (c / 2) ^ k * Real.exp ((c / 2) * t) := by
    rw [mul_pow] at h1
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hcp : 0 < (c / 2) ^ k := pow_pos hc2 k
    have h3 : (c / 2) ^ k * t ^ k ≤ (k.factorial : ℝ) * Real.exp ((c / 2) * t) := by
      simpa [mul_comm] using (div_le_iff₀ hfac).mp h1
    calc
      t ^ k = ((c / 2) ^ k * t ^ k) / (c / 2) ^ k := by field_simp
      _ ≤ ((k.factorial : ℝ) * Real.exp ((c / 2) * t)) / (c / 2) ^ k :=
        div_le_div_of_nonneg_right h3 hcp.le
      _ = (k.factorial : ℝ) / (c / 2) ^ k * Real.exp ((c / 2) * t) := by ring
  calc
    t ^ k * Real.exp (-c * t)
      ≤ ((k.factorial : ℝ) / (c / 2) ^ k * Real.exp ((c / 2) * t)) * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (k.factorial : ℝ) / (c / 2) ^ k * (Real.exp ((c / 2) * t) * Real.exp (-c * t)) := by ring
    _ = (k.factorial : ℝ) / (c / 2) ^ k * Real.exp (-(c / 2) * t) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma invKernel_laplace_int_tendsto {α x s : ℝ} {k : ℕ}
    (hs : ∀ j ≤ k, Φ (x - (j : ℝ) * α) < s) :
    IntegrableOn (fun t => Real.exp (-s * t) * invKernel α x k t) (Ioi 0) ∧
    Tendsto (fun t => Real.exp (-s * t) * invKernel α x k t) atTop (𝓝 0) := by
  have hne : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  let B : ℝ := (Finset.range (k + 1)).sup' hne (fun j => Φ (x - (j : ℝ) * α))
  have hB_le : ∀ j ≤ k, Φ (x - (j : ℝ) * α) ≤ B := fun j hj =>
    Finset.le_sup' (f := fun j : ℕ => Φ (x - (j : ℝ) * α))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hB_lt : B < s := by
    dsimp only [B]
    rw [Finset.sup'_lt_iff hne]
    intro j hj
    exact hs j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hc : 0 < s - B := sub_pos.mpr hB_lt
  have hdom : ∀ t ≥ 0,
      0 ≤ Real.exp (-s * t) * invKernel α x k t ∧
      Real.exp (-s * t) * invKernel α x k t ≤
        (1 / ((s - B) / 2) ^ k) * Real.exp (-((s - B) / 2) * t) := by
    intro t ht
    have hk := invKernel_nonneg_and_le hB_le ht
    refine ⟨mul_nonneg (Real.exp_pos _).le hk.1, ?_⟩
    have h1 := pow_mul_exp_le_exp_half hc k ht
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    calc
      Real.exp (-s * t) * invKernel α x k t
        ≤ Real.exp (-s * t) * (t ^ k / (k.factorial : ℝ) * Real.exp (B * t)) :=
          mul_le_mul_of_nonneg_left hk.2 (Real.exp_pos _).le
      _ = (t ^ k * Real.exp (-(s - B) * t)) / (k.factorial : ℝ) := by
          have : Real.exp (-s * t) * Real.exp (B * t) = Real.exp (-(s - B) * t) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [← this]; ring
      _ ≤ ((k.factorial : ℝ) / ((s - B) / 2) ^ k * Real.exp (-((s - B) / 2) * t)) / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = (1 / ((s - B) / 2) ^ k) * Real.exp (-((s - B) / 2) * t) := by field_simp
  have hint : IntegrableOn (fun t => Real.exp (-s * t) * invKernel α x k t) (Ioi 0) := by
    have hmaj : IntegrableOn (fun t => (1 / ((s - B) / 2) ^ k) * Real.exp (-((s - B) / 2) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -((s - B) / 2)) (by linarith) 0).const_mul _
    refine Integrable.mono' hmaj ?_ ?_
    · exact (Continuous.mul (by fun_prop) (invKernel_hasDerivAt_and_cont α x k).1).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hd := hdom t (le_of_lt ht)
      rw [Real.norm_eq_abs, abs_of_nonneg hd.1]
      exact hd.2
  have htend : Tendsto (fun t => Real.exp (-s * t) * invKernel α x k t) atTop (𝓝 0) := by
    have htop : Tendsto (fun t : ℝ => (1 / ((s - B) / 2) ^ k) * Real.exp (-((s - B) / 2) * t)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => Real.exp (-((s - B) / 2) * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
      simpa using h0.const_mul (1 / ((s - B) / 2) ^ k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hdom t ht).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hdom t ht).2
  exact ⟨hint, htend⟩

private lemma invKernel_laplace {α x s : ℝ} {k : ℕ}
    (hs : ∀ j ≤ k, Φ (x - (j : ℝ) * α) < s) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * invKernel α x k t) =
      ∏ j ∈ Finset.range (k + 1), (s - Φ (x - (j : ℝ) * α))⁻¹ := by
  induction k generalizing x with
  | zero =>
    have ⟨hint, _⟩ := invKernel_laplace_int_tendsto hs
    have h0 : Φ x < s := by simpa using hs 0 le_rfl
    have hpos : 0 < s - Φ x := sub_pos.mpr h0
    let F := fun t : ℝ => -((s - Φ x)⁻¹) * Real.exp (-(s - Φ x) * t)
    have hF_deriv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt F (Real.exp (-s * t) * invKernel α x 0 t) t := by
      intro t _
      have hd := (((hasDerivAt_id' t).const_mul (-(s - Φ x))).exp).const_mul (-((s - Φ x)⁻¹))
      convert! hd using 1
      change Real.exp (-s * t) * Real.exp (Φ x * t) = _
      rw [← Real.exp_add]
      have hne : s - Φ x ≠ 0 := hpos.ne'
      have hex : -s * t + Φ x * t = -(s - Φ x) * t := by ring
      rw [hex]
      simp only [mul_one]
      field_simp
    have hF_tend : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-(s - Φ x) * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
      simpa [F] using h1.const_mul (-((s - Φ x)⁻¹))
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint hF_tend
    simp only [F, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hval
    simpa [Finset.prod_range_one] using hval
  | succ m ih =>
    have ⟨hint, htend⟩ := invKernel_laplace_int_tendsto hs
    have hs_prev : ∀ j ≤ m, Φ ((x - α) - (j : ℝ) * α) < s := by
      intro j hj
      have := hs (j + 1) (Nat.succ_le_succ hj)
      convert this using 2; push_cast; ring
    have ⟨hint_prev, _⟩ := invKernel_laplace_int_tendsto hs_prev
    have h0 : Φ x < s := by simpa using hs 0 (Nat.zero_le _)
    have hpos : 0 < s - Φ x := sub_pos.mpr h0
    let F := fun t : ℝ => Real.exp (-s * t) * invKernel α x (m + 1) t
    let F' := fun t : ℝ =>
      (-(s - Φ x)) * (Real.exp (-s * t) * invKernel α x (m + 1) t) +
      Real.exp (-s * t) * invKernel α (x - α) m t
    have hF_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (F' t) t := by
      intro t _
      have he := ((hasDerivAt_id' t).const_mul (-s)).exp
      have hk := (invKernel_hasDerivAt_and_cont α x (m + 1)).2.2 m rfl t
      convert! he.mul hk using 1
      dsimp only [F']
      simp only [mul_one]
      ring
    have hF'_int : IntegrableOn F' (Ioi 0) :=
      (hint.const_mul (-(s - Φ x))).add hint_prev
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hF'_int htend
    have hF0 : F 0 = 0 := by simp [F, invKernel_zero]
    rw [hF0, sub_zero] at hftc
    have hlin : (∫ t in Ioi (0 : ℝ), F' t) =
        (-(s - Φ x)) * (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * invKernel α x (m + 1) t) +
        (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * invKernel α (x - α) m t) := by
      change ∫ t in Ioi (0 : ℝ),
        ((-(s - Φ x)) * (Real.exp (-s * t) * invKernel α x (m + 1) t) +
          Real.exp (-s * t) * invKernel α (x - α) m t) = _
      rw [integral_add (hint.const_mul _) hint_prev, integral_const_mul]
    rw [hlin] at hftc
    have hstep : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * invKernel α x (m + 1) t =
        (s - Φ x)⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * invKernel α (x - α) m t := by
      have hne : s - Φ x ≠ 0 := hpos.ne'
      have heq : (s - Φ x) * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * invKernel α x (m + 1) t =
          ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * invKernel α (x - α) m t := by linarith
      rw [← heq]
      field_simp
    rw [hstep, ih hs_prev]
    symm
    rw [Finset.prod_range_succ']
    have hsh : ∀ j : ℕ, x - ((j + 1 : ℕ) : ℝ) * α = (x - α) - (j : ℝ) * α := by
      intro j; push_cast; ring
    simp only [hsh, Nat.cast_zero, zero_mul, sub_zero]
    ring

private lemma invTerm_laplace (α x : ℝ) (k : ℕ) (s : ℝ)
    (hs : ∀ j ≤ k, Φ (x - (j : ℝ) * α) < s) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * invTerm α t x k) = laplaceTerm α s x k := by
  have heq : (fun t => Real.exp (-s * t) * invTerm α t x k) =
      fun t => (∏ j ∈ Finset.range k, Ψ (x - (j : ℝ) * α)) *
        (Real.exp (-s * t) * invKernel α x k t) := by
    ext t; unfold invTerm; ring
  rw [heq, integral_const_mul, invKernel_laplace hs]
  unfold laplaceTerm
  rw [Finset.prod_range_succ, Finset.prod_div_distrib, Finset.prod_inv_distrib]
  ring

private lemma invKernel_zero_alpha (x : ℝ) (k : ℕ) (t : ℝ) :
    invKernel 0 x k t = Real.exp (Φ x * t) * t ^ k / (k.factorial : ℝ) := by
  induction k generalizing t with
  | zero => simp [invKernel]
  | succ m ih =>
    rw [invKernel_succ_eq]
    simp_rw [sub_zero, ih]
    have heq : (fun u => Real.exp (-(Φ x * u)) * (Real.exp (Φ x * u) * u ^ m / (m.factorial : ℝ))) =
        fun u => u ^ m * (m.factorial : ℝ)⁻¹ := by
      ext u
      have h1 : Real.exp (-(Φ x * u)) * Real.exp (Φ x * u) = 1 := by
        rw [← Real.exp_add]; simp
      calc
        Real.exp (-(Φ x * u)) * (Real.exp (Φ x * u) * u ^ m / (m.factorial : ℝ))
          = (Real.exp (-(Φ x * u)) * Real.exp (Φ x * u)) * u ^ m * (m.factorial : ℝ)⁻¹ := by ring
        _ = u ^ m * (m.factorial : ℝ)⁻¹ := by rw [h1, one_mul]
    rw [heq, intervalIntegral.integral_mul_const, integral_pow,
      zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.factorial_succ]
    push_cast
    field_simp

private lemma invSol_zero_alpha (t x : ℝ) :
    HasSum (invTerm 0 t x) (Real.exp ((Φ x + Ψ x) * t)) ∧
    invSol 0 t x = Real.exp ((Real.exp x - 1) * t) := by
  have hterm : invTerm 0 t x = fun k => Real.exp (Φ x * t) * ((Ψ x * t) ^ k / (k.factorial : ℝ)) := by
    ext k
    unfold invTerm
    simp only [mul_zero, sub_zero, Finset.prod_const, Finset.card_range, invKernel_zero_alpha]
    rw [mul_pow]
    ring
  have hexp : HasSum (fun k : ℕ => (Ψ x * t) ^ k / (k.factorial : ℝ)) (Real.exp (Ψ x * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (Ψ x * t)
  have hsum : HasSum (invTerm 0 t x) (Real.exp ((Φ x + Ψ x) * t)) := by
    rw [hterm, add_mul, Real.exp_add]
    exact hexp.mul_left (Real.exp (Φ x * t))
  refine ⟨hsum, ?_⟩
  rw [invSol, hsum.tsum_eq, Φ_add_Ψ]

private lemma invSol_zero_alpha_laplace (x s : ℝ) (hs : Φ x + Ψ x < s) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * invSol 0 t x) = laplaceSol 0 s x := by
  have hpos : 0 < s - (Φ x + Ψ x) := sub_pos.mpr hs
  have hfun : (fun t => Real.exp (-s * t) * invSol 0 t x) =
      fun t => Real.exp (-(s - (Φ x + Ψ x)) * t) := by
    ext t
    rw [(invSol_zero_alpha t x).2, ← Φ_add_Ψ, ← Real.exp_add]
    congr 1; ring
  rw [hfun]
  let F := fun t : ℝ => -((s - (Φ x + Ψ x))⁻¹) * Real.exp (-(s - (Φ x + Ψ x)) * t)
  have hF_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-(s - (Φ x + Ψ x)) * t)) t := by
    intro t _
    have hd := (((hasDerivAt_id' t).const_mul (-(s - (Φ x + Ψ x)))).exp).const_mul
      (-((s - (Φ x + Ψ x))⁻¹))
    convert! hd using 1
    have hne : s - (Φ x + Ψ x) ≠ 0 := hpos.ne'
    simp only [mul_one]
    field_simp
  have hint : IntegrableOn (fun t => Real.exp (-(s - (Φ x + Ψ x)) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(s - (Φ x + Ψ x)) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    simpa [F] using h1.const_mul (-((s - (Φ x + Ψ x))⁻¹))
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint hF_tend
  simp only [F, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hval
  simpa [laplaceSol] using hval

private lemma invTerm_lattice_eq_zero (α t : ℝ) (n k : ℕ) (hk : n < k) :
    invTerm α t ((n : ℝ) * α) k = 0 := by
  unfold invTerm
  have hprod : ∏ j ∈ Finset.range k, Ψ ((n : ℝ) * α - (j : ℝ) * α) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hk)
    simp [Ψ_zero]
  rw [hprod, zero_mul]

private lemma laplaceTerm_lattice_eq_zero (α s : ℝ) (n k : ℕ) (hk : n < k) :
    laplaceTerm α s ((n : ℝ) * α) k = 0 := by
  unfold laplaceTerm
  have hprod : ∏ j ∈ Finset.range k,
      Ψ ((n : ℝ) * α - (j : ℝ) * α) / (s - Φ ((n : ℝ) * α - (j : ℝ) * α)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hk)
    simp [Ψ_zero]
  rw [hprod, zero_div]

private lemma invTerm_succ (α t x : ℝ) (k : ℕ) :
    HasDerivAt (fun u => invTerm α u x (k + 1))
      (Φ x * invTerm α t x (k + 1) + Ψ x * invTerm α t (x - α) k) t := by
  unfold invTerm
  have hprod : ∏ j ∈ Finset.range (k + 1), Ψ (x - (j : ℝ) * α) =
      Ψ x * ∏ j ∈ Finset.range k, Ψ ((x - α) - (j : ℝ) * α) := by
    rw [Finset.prod_range_succ']
    have h0 : x - ((0 : ℕ) : ℝ) * α = x := by simp
    have hsh : ∀ j : ℕ, x - ((j + 1 : ℕ) : ℝ) * α = (x - α) - (j : ℝ) * α := by
      intro j; push_cast; ring
    simp_rw [hsh, h0]
    ring
  have hd := ((invKernel_hasDerivAt_and_cont α x (k + 1)).2.2 k rfl t).const_mul
    (∏ j ∈ Finset.range (k + 1), Ψ (x - (j : ℝ) * α))
  convert! hd using 1
  rw [hprod]
  ring

private lemma invSol_lattice (α : ℝ) (n : ℕ) :
    (∀ t, HasSum (invTerm α t ((n : ℝ) * α)) (invSol α t ((n : ℝ) * α))) ∧
    invSol α 0 ((n : ℝ) * α) = 1 ∧
    (∀ t, HasDerivAt (fun u => invSol α u ((n : ℝ) * α))
      (Φ ((n : ℝ) * α) * invSol α t ((n : ℝ) * α) +
        Ψ ((n : ℝ) * α) * invSol α t ((n : ℝ) * α - α)) t) ∧
    (∀ s, Φ ((n : ℝ) * α) < s →
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * invSol α t ((n : ℝ) * α)) =
        laplaceSol α s ((n : ℝ) * α)) := by
  have hfin : ∀ t, HasSum (invTerm α t ((n : ℝ) * α))
      (∑ k ∈ Finset.range (n + 1), invTerm α t ((n : ℝ) * α) k) := by
    intro t
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    exact invTerm_lattice_eq_zero α t n k (by simp only [Finset.mem_range] at hk; omega)
  have heq_sum : ∀ t, invSol α t ((n : ℝ) * α) =
      ∑ k ∈ Finset.range (n + 1), invTerm α t ((n : ℝ) * α) k := fun t => (hfin t).tsum_eq
  refine ⟨fun t => by rw [heq_sum t]; exact hfin t, ?_, ?_, ?_⟩
  · rw [heq_sum 0, Finset.sum_range_succ']
    have hrest : ∀ k ∈ Finset.range n, invTerm α 0 ((n : ℝ) * α) (k + 1) = 0 := by
      intro k _; simp [invTerm, invKernel_zero]
    rw [Finset.sum_eq_zero hrest, zero_add]
    simp [invTerm, invKernel_zero]
  · intro t
    cases n with
    | zero =>
      have hc : (fun u => invSol α u ((0 : ℕ) * α)) = fun _ => (1 : ℝ) := by
        ext u
        rw [heq_sum u]
        simp [invTerm, invKernel, Φ_zero]
      rw [hc]
      simpa [Φ_zero, Ψ_zero] using hasDerivAt_const t (1 : ℝ)
    | succ m =>
      have hfun : (fun u => invSol α u (((m + 1 : ℕ) : ℝ) * α)) =
          fun u => ∑ k ∈ Finset.range (m + 2), invTerm α u (((m + 1 : ℕ) : ℝ) * α) k := by
        ext u; exact heq_sum u
      rw [hfun]
      have hd_each : ∀ k ∈ Finset.range (m + 2),
          HasDerivAt (fun u => invTerm α u (((m + 1 : ℕ) : ℝ) * α) k)
            (Φ (((m + 1 : ℕ) : ℝ) * α) * invTerm α t (((m + 1 : ℕ) : ℝ) * α) k +
              if k = 0 then 0 else Ψ (((m + 1 : ℕ) : ℝ) * α) *
                invTerm α t (((m + 1 : ℕ) : ℝ) * α - α) (k - 1)) t := by
        intro k _
        cases k with
        | zero =>
          simp only [↓reduceIte, add_zero, invTerm, Finset.range_zero, Finset.prod_empty, one_mul]
          exact (invKernel_hasDerivAt_and_cont α _ 0).2.1 rfl t
        | succ j =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          exact invTerm_succ α t _ j
      have hd_sum := HasDerivAt.fun_sum hd_each
      convert! hd_sum using 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← heq_sum t]
      congr 1
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      rw [← Finset.mul_sum]
      have hsub : ((m + 1 : ℕ) : ℝ) * α - α = (m : ℝ) * α := by push_cast; ring
      rw [hsub]
      have hfin_m : invSol α t ((m : ℝ) * α) =
          ∑ k ∈ Finset.range (m + 1), invTerm α t ((m : ℝ) * α) k := by
        apply HasSum.tsum_eq
        apply hasSum_sum_of_ne_finset_zero
        intro k hk
        exact invTerm_lattice_eq_zero α t m k (by simp only [Finset.mem_range] at hk; omega)
      rw [hfin_m]
  · intro s hs
    by_cases hα : α = 0
    · subst α
      simp only [mul_zero] at hs ⊢
      have := invSol_zero_alpha_laplace 0 s (by simpa [Φ_zero, Ψ_zero] using hs)
      exact this
    · have hlt : ∀ j ≤ n, Φ ((n : ℝ) * α - (j : ℝ) * α) < s := by
        intro j hj
        have habs : |(n : ℝ) * α - (j : ℝ) * α| ≤ |(n : ℝ) * α| := by
          rw [show (n : ℝ) * α - (j : ℝ) * α = ((n - j : ℕ) : ℝ) * α by
            rw [Nat.cast_sub hj]; ring]
          have h1 : |((n - j : ℕ) : ℝ)| = ((n - j : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
          have h2 : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
          rw [abs_mul, abs_mul, h1, h2]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n j)) (abs_nonneg α)
        exact lt_of_le_of_lt (Φ_le_Φ_of_abs_le habs) hs
      have hfun : (fun t => Real.exp (-s * t) * invSol α t ((n : ℝ) * α)) =
          fun t => ∑ k ∈ Finset.range (n + 1), Real.exp (-s * t) * invTerm α t ((n : ℝ) * α) k := by
        ext t; rw [heq_sum t, Finset.mul_sum]
      rw [hfun, integral_finsetSum]
      · have heq_terms : ∀ k ∈ Finset.range (n + 1),
            (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * invTerm α t ((n : ℝ) * α) k) =
              laplaceTerm α s ((n : ℝ) * α) k := by
          intro k hk
          exact invTerm_laplace α ((n : ℝ) * α) k s
            (fun j hj => hlt j (le_trans hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
        rw [Finset.sum_congr rfl heq_terms]
        have hlap : HasSum (laplaceTerm α s ((n : ℝ) * α))
            (∑ k ∈ Finset.range (n + 1), laplaceTerm α s ((n : ℝ) * α) k) := by
          apply hasSum_sum_of_ne_finset_zero
          intro k hk
          exact laplaceTerm_lattice_eq_zero α s n k (by simp only [Finset.mem_range] at hk; omega)
        simp only [laplaceSol, hα, ↓reduceIte, hlap.tsum_eq]
      · intro k hk
        have hlt_k : ∀ j ≤ k, Φ ((n : ℝ) * α - (j : ℝ) * α) < s :=
          fun j hj => hlt j (le_trans hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        have hint_k := (invKernel_laplace_int_tendsto hlt_k).1
        have heq_k : (fun t => Real.exp (-s * t) * invTerm α t ((n : ℝ) * α) k) =
            fun t => (∏ j ∈ Finset.range k, Ψ ((n : ℝ) * α - (j : ℝ) * α)) *
              (Real.exp (-s * t) * invKernel α ((n : ℝ) * α) k t) := by
          ext t; unfold invTerm; ring
        rw [heq_k]
        exact hint_k.const_mul _

/-! Section 2b: Half-plane `t ≤ 0` convergence and PDE for `invSol` -/

private lemma invKernel_neg_bound {α x : ℝ} {k : ℕ}
    (hΦ : ∀ j ≤ k, 0 < Φ (x - (j : ℝ) * α)) {t : ℝ} (ht : t ≤ 0) :
    0 ≤ (-1 : ℝ) ^ k * invKernel α x k t ∧
    (-1 : ℝ) ^ k * invKernel α x k t ≤
      ∏ j ∈ Finset.range k, (Φ (x - ((j + 1 : ℕ) : ℝ) * α))⁻¹ ∧
    (∫ u in t..0, (-1 : ℝ) ^ k * invKernel α x k u) ≤
      ∏ j ∈ Finset.range (k + 1), (Φ (x - (j : ℝ) * α))⁻¹ := by
  induction k generalizing x t with
  | zero =>
    have h0 : 0 < Φ x := by simpa using hΦ 0 le_rfl
    simp only [pow_zero, one_mul, invKernel, Finset.range_zero, Finset.prod_empty]
    refine ⟨(Real.exp_pos _).le, ?_, ?_⟩
    · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos h0.le ht)
    · have hftc : (∫ u in t..0, Real.exp (Φ x * u)) =
          (Φ x)⁻¹ * Real.exp (Φ x * 0) - (Φ x)⁻¹ * Real.exp (Φ x * t) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => (Φ x)⁻¹ * Real.exp (Φ x * u))
        · intro u _
          have hd := (((hasDerivAt_id' u).const_mul (Φ x)).exp).const_mul (Φ x)⁻¹
          convert! hd using 1
          have hne : Φ x ≠ 0 := h0.ne'
          simp only [mul_one]
          field_simp
        · exact (by fun_prop : Continuous _).intervalIntegrable t 0
      rw [hftc, mul_zero, Real.exp_zero, mul_one, Finset.prod_range_one]
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      have hnonneg : 0 ≤ (Φ x)⁻¹ * Real.exp (Φ x * t) :=
        mul_nonneg (inv_nonneg.mpr h0.le) (Real.exp_pos _).le
      linarith
  | succ m ih =>
    have h0 : 0 < Φ x := by simpa using hΦ 0 (Nat.zero_le _)
    have hΦ_prev : ∀ j ≤ m, 0 < Φ ((x - α) - (j : ℝ) * α) := by
      intro j hj
      have := hΦ (j + 1) (Nat.succ_le_succ hj)
      convert this using 2; push_cast; ring
    have hcont_m : Continuous (invKernel α (x - α) m) :=
      (invKernel_hasDerivAt_and_cont α (x - α) m).1
    have hrew : ∀ s : ℝ, (-1 : ℝ) ^ (m + 1) * invKernel α x (m + 1) s =
        ∫ u in s..0, Real.exp (Φ x * (s - u)) * ((-1 : ℝ) ^ m * invKernel α (x - α) m u) := by
      intro s
      rw [invKernel, intervalIntegral.integral_symm s 0, mul_neg, ← neg_mul,
          ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      ring
    have hpt_nonneg : ∀ s ≤ 0, 0 ≤ (-1 : ℝ) ^ (m + 1) * invKernel α x (m + 1) s := by
      intro s hs
      rw [hrew s]
      exact intervalIntegral.integral_nonneg hs (fun u hu =>
        mul_nonneg (Real.exp_pos _).le (ih hΦ_prev hu.2).1)
    have hpt_le : (-1 : ℝ) ^ (m + 1) * invKernel α x (m + 1) t ≤
        ∏ j ∈ Finset.range (m + 1), (Φ (x - ((j + 1 : ℕ) : ℝ) * α))⁻¹ := by
      rw [hrew t]
      have hI1 : IntervalIntegrable
          (fun u => Real.exp (Φ x * (t - u)) * ((-1 : ℝ) ^ m * invKernel α (x - α) m u))
          volume t 0 := (Continuous.mul (by fun_prop) (continuous_const.mul hcont_m)).intervalIntegrable t 0
      have hI2 : IntervalIntegrable (fun u => (-1 : ℝ) ^ m * invKernel α (x - α) m u)
          volume t 0 := (continuous_const.mul hcont_m).intervalIntegrable t 0
      calc
        ∫ u in t..0, Real.exp (Φ x * (t - u)) * ((-1 : ℝ) ^ m * invKernel α (x - α) m u)
          ≤ ∫ u in t..0, (-1 : ℝ) ^ m * invKernel α (x - α) m u := by
            apply intervalIntegral.integral_mono_on ht hI1 hI2
            intro u hu
            have he : Real.exp (Φ x * (t - u)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos h0.le (sub_nonpos.mpr hu.1))
            have hnn := (ih hΦ_prev hu.2).1
            nlinarith
        _ ≤ ∏ j ∈ Finset.range (m + 1), (Φ ((x - α) - (j : ℝ) * α))⁻¹ := (ih hΦ_prev ht).2.2
        _ = ∏ j ∈ Finset.range (m + 1), (Φ (x - ((j + 1 : ℕ) : ℝ) * α))⁻¹ := by
            refine Finset.prod_congr rfl (fun j _ => ?_)
            congr 2; push_cast; ring
    refine ⟨hpt_nonneg t ht, hpt_le, ?_⟩
    -- Integrate the ODE on [t, 0] via FTC
    have hcont_m1 : Continuous (invKernel α x (m + 1)) :=
      (invKernel_hasDerivAt_and_cont α x (m + 1)).1
    have hftc : (∫ u in t..0,
        (Φ x * ((-1 : ℝ) ^ (m + 1) * invKernel α x (m + 1) u) -
          (-1 : ℝ) ^ m * invKernel α (x - α) m u)) =
        (-1 : ℝ) ^ (m + 1) * invKernel α x (m + 1) 0 -
        (-1 : ℝ) ^ (m + 1) * invKernel α x (m + 1) t := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => (-1 : ℝ) ^ (m + 1) * invKernel α x (m + 1) u)
      · intro u _
        have hd := ((invKernel_hasDerivAt_and_cont α x (m + 1)).2.2 m rfl u).const_mul ((-1 : ℝ) ^ (m + 1))
        convert! hd using 1
        ring
      · exact ((continuous_const.mul (continuous_const.mul hcont_m1)).sub
          (continuous_const.mul hcont_m)).intervalIntegrable t 0
    rw [invKernel_zero, if_neg (Nat.succ_ne_zero m), mul_zero, zero_sub] at hftc
    have hI_a : IntervalIntegrable (fun u => Φ x * ((-1 : ℝ) ^ (m + 1) * invKernel α x (m + 1) u))
        volume t 0 := (continuous_const.mul (continuous_const.mul hcont_m1)).intervalIntegrable t 0
    have hI_b : IntervalIntegrable (fun u => (-1 : ℝ) ^ m * invKernel α (x - α) m u)
        volume t 0 := (continuous_const.mul hcont_m).intervalIntegrable t 0
    rw [intervalIntegral.integral_sub hI_a hI_b, intervalIntegral.integral_const_mul] at hftc
    have hmul_le : Φ x * (∫ u in t..0, (-1 : ℝ) ^ (m + 1) * invKernel α x (m + 1) u) ≤
        ∏ j ∈ Finset.range (m + 1), (Φ ((x - α) - (j : ℝ) * α))⁻¹ := by
      have h1 : Φ x * (∫ u in t..0, (-1 : ℝ) ^ (m + 1) * invKernel α x (m + 1) u) =
          (∫ u in t..0, (-1 : ℝ) ^ m * invKernel α (x - α) m u) -
            (-1 : ℝ) ^ (m + 1) * invKernel α x (m + 1) t := by linarith
      linarith [(ih hΦ_prev ht).2.2, hpt_nonneg t ht]
    have hdiv : ∫ u in t..0, (-1 : ℝ) ^ (m + 1) * invKernel α x (m + 1) u ≤
        (Φ x)⁻¹ * ∏ j ∈ Finset.range (m + 1), (Φ ((x - α) - (j : ℝ) * α))⁻¹ := by
      have h2 := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr h0.le)
      rwa [← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul] at h2
    calc
      ∫ u in t..0, (-1 : ℝ) ^ (m + 1) * invKernel α x (m + 1) u
        ≤ (Φ x)⁻¹ * ∏ j ∈ Finset.range (m + 1), (Φ ((x - α) - (j : ℝ) * α))⁻¹ := hdiv
      _ = ∏ j ∈ Finset.range (m + 2), (Φ (x - (j : ℝ) * α))⁻¹ := by
          symm
          rw [Finset.prod_range_succ']
          have hsh : ∀ j : ℕ, x - ((j + 1 : ℕ) : ℝ) * α = (x - α) - (j : ℝ) * α := by
            intro j; push_cast; ring
          simp only [hsh, Nat.cast_zero, zero_mul, sub_zero]
          ring

private lemma invTerm_nonpos_uniform_bound {α x : ℝ} (hα : α ≠ 0)
    (hlat : ∀ m : ℕ, x ≠ (m : ℝ) * α) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k : ℕ, ∀ t ≤ 0, ‖invTerm α t x k‖ ≤ u k := by
  have hΦ : ∀ j : ℕ, 0 < Φ (x - (j : ℝ) * α) := fun j =>
    Φ_pos_of_ne_zero (sub_ne_zero.mpr (hlat j))
  let u : ℕ → ℝ := fun k =>
    (∏ j ∈ Finset.range k, |Ψ (x - (j : ℝ) * α)|) *
    (∏ j ∈ Finset.range k, (Φ (x - ((j + 1 : ℕ) : ℝ) * α))⁻¹)
  refine ⟨u, ?_, ?_⟩
  · have hu_succ : ∀ m : ℕ, u (m + 1) = |Ψ x| * ‖laplaceTerm α 0 (x - α) m‖ := by
      intro m
      dsimp only [u]
      rw [Real.norm_eq_abs, laplaceTerm, abs_div, Finset.abs_prod]
      rw [Finset.prod_range_succ' (fun j => |Ψ (x - (j : ℝ) * α)|),
          Finset.prod_range_succ (fun j => (Φ (x - ((j + 1 : ℕ) : ℝ) * α))⁻¹)]
      have h0 : x - ((0 : ℕ) : ℝ) * α = x := by simp
      have hsh : ∀ j : ℕ, x - ((j + 1 : ℕ) : ℝ) * α = (x - α) - (j : ℝ) * α := by
        intro j; push_cast; ring
      simp_rw [hsh, h0]
      have hΦ_sh : ∀ j : ℕ, 0 < Φ ((x - α) - (j : ℝ) * α) := fun j => by
        have := hΦ (j + 1)
        convert this using 2; push_cast; ring
      have hden_m : |0 - Φ ((x - α) - (m : ℝ) * α)| = Φ ((x - α) - (m : ℝ) * α) := by
        rw [zero_sub, abs_neg, abs_of_pos (hΦ_sh m)]
      have hprod_eq : ∏ j ∈ Finset.range m, |Ψ ((x - α) - (j : ℝ) * α) / (0 - Φ ((x - α) - (j : ℝ) * α))| =
          (∏ j ∈ Finset.range m, |Ψ ((x - α) - (j : ℝ) * α)|) *
          (∏ j ∈ Finset.range m, (Φ ((x - α) - (j : ℝ) * α))⁻¹) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [abs_div, zero_sub, abs_neg, abs_of_pos (hΦ_sh j), div_eq_mul_inv]
      rw [hden_m, hprod_eq, div_eq_mul_inv]
      ring
    rw [← summable_nat_add_iff 1]
    simp_rw [hu_succ]
    exact (laplaceTerm_norm_summable (s := 0) (x := x - α) hα).mul_left |Ψ x|
  · intro k t ht
    rw [Real.norm_eq_abs, invTerm, abs_mul, Finset.abs_prod]
    have hk := invKernel_neg_bound (k := k) (fun j _ => hΦ j) ht
    have habs_k : |invKernel α x k t| = (-1 : ℝ) ^ k * invKernel α x k t := by
      have h1 : |(-1 : ℝ) ^ k * invKernel α x k t| = (-1 : ℝ) ^ k * invKernel α x k t :=
        abs_of_nonneg hk.1
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h1
      exact h1
    rw [habs_k]
    exact mul_le_mul_of_nonneg_left hk.2.1 (Finset.prod_nonneg (fun _ _ => abs_nonneg _))

private lemma invSol_nonpos (α x : ℝ) :
    (∀ t ≤ 0, HasSum (invTerm α t x) (invSol α t x)) ∧
    invSol α 0 x = 1 ∧
    (∀ t, invSol α t 0 = 1) ∧
    (∀ t < 0, HasDerivAt (fun u => invSol α u x)
      (Φ x * invSol α t x + Ψ x * invSol α t (x - α)) t) := by
  have hzero : ∀ t, invSol α t 0 = 1 := by
    intro t
    have hlat0 := invSol_lattice α 0
    have heq : invSol α t ((0 : ℕ) * α) = ∑ k ∈ Finset.range 1, invTerm α t ((0 : ℕ) * α) k := by
      apply HasSum.tsum_eq
      apply hasSum_sum_of_ne_finset_zero
      intro k hk
      exact invTerm_lattice_eq_zero α t 0 k (by simp only [Finset.mem_range] at hk; omega)
    simpa [invTerm, invKernel, Φ_zero] using heq
  by_cases hα : α = 0
  · subst α
    refine ⟨fun t _ => ?_, ?_, hzero, fun t _ => ?_⟩
    · rw [(invSol_zero_alpha t x).2, ← Φ_add_Ψ]
      exact (invSol_zero_alpha t x).1
    · rw [(invSol_zero_alpha 0 x).2]; simp
    · have hfun : (fun u => invSol 0 u x) = fun u => Real.exp ((Φ x + Ψ x) * u) := by
        ext u; rw [(invSol_zero_alpha u x).2, Φ_add_Ψ]
      have hval : invSol 0 t x = Real.exp ((Φ x + Ψ x) * t) := congrFun hfun t
      rw [hfun, sub_zero, hval]
      have hd := ((hasDerivAt_id' t).const_mul (Φ x + Ψ x)).exp
      convert! hd using 1
      ring
  · by_cases hlat : ∃ m : ℕ, x = (m : ℝ) * α
    · obtain ⟨m, rfl⟩ := hlat
      have hL := invSol_lattice α m
      exact ⟨fun t _ => hL.1 t, hL.2.1, hzero, fun t _ => hL.2.2.1 t⟩
    · push Not at hlat
      have hlat_prev : ∀ m : ℕ, x - α ≠ (m : ℝ) * α := by
        intro m hm
        exact hlat (m + 1) (by push_cast; linarith)
      obtain ⟨ux, hux_sum, hux⟩ := invTerm_nonpos_uniform_bound hα hlat
      obtain ⟨ux', hux'_sum, hux'⟩ := invTerm_nonpos_uniform_bound hα hlat_prev
      have hsum_x : ∀ t ≤ 0, Summable (invTerm α t x) := fun t ht =>
        Summable.of_norm_bounded hux_sum (fun k => hux k t ht)
      have hsum_x' : ∀ t ≤ 0, Summable (invTerm α t (x - α)) := fun t ht =>
        Summable.of_norm_bounded hux'_sum (fun k => hux' k t ht)
      refine ⟨fun t ht => (hsum_x t ht).hasSum, ?_, hzero, fun t ht => ?_⟩
      · unfold invSol
        have hterm0 : ∀ k : ℕ, invTerm α 0 x k = if k = 0 then 1 else 0 := by
          intro k
          cases k <;> simp [invTerm, invKernel_zero]
        simp_rw [hterm0]
        exact (hasSum_ite_eq 0 (1 : ℝ)).tsum_eq
      · let g' : ℕ → ℝ → ℝ := fun k u =>
          Φ x * invTerm α u x k + if k = 0 then 0 else Ψ x * invTerm α u (x - α) (k - 1)
        let w : ℕ → ℝ := fun k =>
          |Φ x| * ux k + if k = 0 then 0 else |Ψ x| * ux' (k - 1)
        have hw_sum : Summable w := by
          refine (hux_sum.mul_left |Φ x|).add ?_
          rw [← summable_nat_add_iff 1]
          simpa using hux'_sum.mul_left |Ψ x|
        have hg_deriv : ∀ k u, u ∈ Iio (0 : ℝ) →
            HasDerivAt (fun y => invTerm α y x k) (g' k u) u := by
          intro k u _
          cases k with
          | zero =>
            simp only [g', ↓reduceIte, add_zero, invTerm, Finset.range_zero, Finset.prod_empty, one_mul]
            exact (invKernel_hasDerivAt_and_cont α x 0).2.1 rfl u
          | succ m =>
            simp only [g', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            exact invTerm_succ α u x m
        have hg'_bound : ∀ k u, u ∈ Iio (0 : ℝ) → ‖g' k u‖ ≤ w k := by
          intro k u hu
          have hu0 : u ≤ 0 := le_of_lt hu
          cases k with
          | zero =>
            simp only [g', w, ↓reduceIte, add_zero, norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hux 0 u hu0) (abs_nonneg _)
          | succ m =>
            simp only [g', w, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            calc
              ‖Φ x * invTerm α u x (m + 1) + Ψ x * invTerm α u (x - α) m‖
                ≤ ‖Φ x * invTerm α u x (m + 1)‖ + ‖Ψ x * invTerm α u (x - α) m‖ := norm_add_le _ _
              _ = |Φ x| * ‖invTerm α u x (m + 1)‖ + |Ψ x| * ‖invTerm α u (x - α) m‖ := by
                  simp [norm_mul, Real.norm_eq_abs]
              _ ≤ |Φ x| * ux (m + 1) + |Ψ x| * ux' m :=
                  add_le_add
                    (mul_le_mul_of_nonneg_left (hux (m + 1) u hu0) (abs_nonneg _))
                    (mul_le_mul_of_nonneg_left (hux' m u hu0) (abs_nonneg _))
        have hd := hasDerivAt_tsum_of_isPreconnected hw_sum isOpen_Iio isPreconnected_Iio
          hg_deriv hg'_bound (y₀ := t) ht (hsum_x t (le_of_lt ht)) ht
        convert! hd using 1
        have hs1 : Summable (fun k => Φ x * invTerm α t x k) :=
          (hsum_x t (le_of_lt ht)).mul_left (Φ x)
        have hs2 : Summable (fun k => if k = 0 then (0 : ℝ) else Ψ x * invTerm α t (x - α) (k - 1)) := by
          rw [← summable_nat_add_iff 1]
          simpa using (hsum_x' t (le_of_lt ht)).mul_left (Ψ x)
        symm
        change ∑' k, (Φ x * invTerm α t x k +
            if k = 0 then 0 else Ψ x * invTerm α t (x - α) (k - 1)) = _
        rw [hs1.tsum_add hs2, tsum_mul_left, hs2.tsum_eq_zero_add]
        simp only [↓reduceIte, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel, tsum_mul_left]
        rfl

/-! Section 3: Explicit elementary bump, explicit Borel scaling, and global solution -/

private lemma expGlue_eq : expGlue = expNegInvGlue := by
  ext u
  by_cases hu : u ≤ 0
  · rw [expGlue, if_pos hu, expNegInvGlue.zero_of_nonpos hu]
  · rw [expGlue, if_neg hu]
    simp [expNegInvGlue, hu]

private lemma expGlue_contDiff : ContDiff ℝ ∞ expGlue := by
  rw [expGlue_eq]
  exact expNegInvGlue.contDiff

private lemma expGlue_nonneg (u : ℝ) : 0 ≤ expGlue u := by
  rw [expGlue_eq]
  exact expNegInvGlue.nonneg u

private lemma expGlue_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : expGlue u = 0 := by
  rw [expGlue, if_pos hu]

private def gluePoly : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => Polynomial.X ^ 2 * (gluePoly k - Polynomial.derivative (gluePoly k))

private lemma gluePoly_spec (k : ℕ) :
    (∀ x > 0, iteratedDeriv k expGlue x = (gluePoly k).eval x⁻¹ * Real.exp (-x⁻¹)) ∧
    (gluePoly k).natDegree ≤ 2 * k ∧
    (∑ j ∈ Finset.range (2 * k + 1), |(gluePoly k).coeff j|) ≤ (2 * k + 1 : ℝ) ^ k := by
  induction k with
  | zero =>
    refine ⟨fun x hx => ?_, by simp [gluePoly], by simp [gluePoly]⟩
    rw [iteratedDeriv_zero, gluePoly, Polynomial.eval_one, one_mul, expGlue, if_neg (not_le.mpr hx)]
  | succ m ih =>
    obtain ⟨heval, hdeg, hsum⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv m expGlue =ᶠ[𝓝 x]
          fun y => (gluePoly m).eval y⁻¹ * Real.exp (-y⁻¹) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact heval y hy
      rw [hev.deriv_eq]
      have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
      have hP : HasDerivAt (fun y : ℝ => (gluePoly m).eval y⁻¹)
          ((Polynomial.derivative (gluePoly m)).eval x⁻¹ * (-(x ^ 2)⁻¹)) x :=
        ((gluePoly m).hasDerivAt x⁻¹).comp x hinv
      have hE : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹))
          (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
        have hneg : HasDerivAt (fun y : ℝ => -y⁻¹) (x ^ 2)⁻¹ x := by
          convert! hinv.neg using 1
          ring
        exact hneg.exp
      have hmul := hP.mul hE
      change deriv ((fun y => (gluePoly m).eval y⁻¹) * (fun y => Real.exp (-y⁻¹))) x = _
      rw [hmul.deriv]
      simp only [gluePoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_sub]
      rw [inv_pow]
      ring
    · calc
        (gluePoly (m + 1)).natDegree
          ≤ (Polynomial.X ^ 2 : ℝ[X]).natDegree +
              (gluePoly m - Polynomial.derivative (gluePoly m)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 2 + max (gluePoly m).natDegree (Polynomial.derivative (gluePoly m)).natDegree := by
            gcongr
            · simp
            · exact Polynomial.natDegree_sub_le _ _
        _ ≤ 2 + 2 * m := by
            have hd : (Polynomial.derivative (gluePoly m)).natDegree ≤ 2 * m :=
              le_trans (Polynomial.natDegree_derivative_le (gluePoly m)) (by omega)
            have hmax : max (gluePoly m).natDegree (Polynomial.derivative (gluePoly m)).natDegree ≤ 2 * m :=
              max_le hdeg hd
            omega
        _ = 2 * (m + 1) := by omega
    · have hcoeff : ∀ j : ℕ,
          (gluePoly (m + 1)).coeff j =
            if 2 ≤ j then (gluePoly m).coeff (j - 2) - ((j - 1 : ℕ) : ℝ) * (gluePoly m).coeff (j - 1)
            else 0 := by
        intro j
        simp only [gluePoly, Polynomial.coeff_X_pow_mul']
        split_ifs with hj
        · rw [Polynomial.coeff_sub, Polynomial.coeff_derivative]
          have h1 : j - 2 + 1 = j - 1 := by omega
          have h2 : ((j - 2 : ℕ) : ℝ) + 1 = ((j - 1 : ℕ) : ℝ) := by exact_mod_cast h1
          rw [h1, h2]
          ring
        · rfl
      have hterm_le : ∀ j ∈ Finset.range (2 * (m + 1) + 1),
          |(gluePoly (m + 1)).coeff j| ≤
            (if 2 ≤ j then |(gluePoly m).coeff (j - 2)| else 0) +
            (if 2 ≤ j then ((j - 1 : ℕ) : ℝ) * |(gluePoly m).coeff (j - 1)| else 0) := by
        intro j _
        rw [hcoeff j]
        split_ifs with hj
        · calc
            |(gluePoly m).coeff (j - 2) - ((j - 1 : ℕ) : ℝ) * (gluePoly m).coeff (j - 1)|
              ≤ |(gluePoly m).coeff (j - 2)| + |((j - 1 : ℕ) : ℝ) * (gluePoly m).coeff (j - 1)| :=
                abs_sub _ _
            _ = |(gluePoly m).coeff (j - 2)| + ((j - 1 : ℕ) : ℝ) * |(gluePoly m).coeff (j - 1)| := by
                rw [abs_mul, abs_of_nonneg (show 0 ≤ ((j - 1 : ℕ) : ℝ) from Nat.cast_nonneg _)]
        · simp
      have hsum1 : ∑ j ∈ Finset.range (2 * (m + 1) + 1),
            (if 2 ≤ j then |(gluePoly m).coeff (j - 2)| else 0) =
            ∑ i ∈ Finset.range (2 * m + 1), |(gluePoly m).coeff i| := by
        have hr : 2 * (m + 1) + 1 = 2 + (2 * m + 1) := by omega
        rw [hr, Finset.sum_range_add]
        have hzero2 : ∑ x ∈ Finset.range 2, (if 2 ≤ x then |(gluePoly m).coeff (x - 2)| else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have : ¬ 2 ≤ x := by simp only [Finset.mem_range] at hx; omega
          simp [this]
        rw [hzero2, zero_add]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [show 2 ≤ 2 + i by omega]
      have hsum2 : ∑ j ∈ Finset.range (2 * (m + 1) + 1),
            (if 2 ≤ j then ((j - 1 : ℕ) : ℝ) * |(gluePoly m).coeff (j - 1)| else 0) ≤
            (2 * m : ℝ) * ∑ i ∈ Finset.range (2 * m + 1), |(gluePoly m).coeff i| := by
        have hr : 2 * (m + 1) + 1 = 1 + (2 * m + 2) := by omega
        rw [hr, Finset.sum_range_add]
        have h0 : ∑ x ∈ Finset.range 1,
            (if 2 ≤ x then ((x - 1 : ℕ) : ℝ) * |(gluePoly m).coeff (x - 1)| else 0) = 0 := by
          simp
        rw [h0, zero_add]
        have h1 : ∑ x ∈ Finset.range (2 * m + 2),
            (if 2 ≤ 1 + x then (((1 + x) - 1 : ℕ) : ℝ) * |(gluePoly m).coeff ((1 + x) - 1)| else 0) ≤
            ∑ i ∈ Finset.range (2 * m + 1), (2 * m : ℝ) * |(gluePoly m).coeff i| := by
          rw [Finset.sum_range_succ]
          have htop : (gluePoly m).coeff (2 * m + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp only [Nat.add_sub_cancel_left, htop, abs_zero, mul_zero, ite_self, add_zero]
          apply Finset.sum_le_sum
          intro i hi
          have hilt : i < 2 * m + 1 := Finset.mem_range.mp hi
          split_ifs
          · have hi_le : (i : ℝ) ≤ 2 * m := by exact_mod_cast (show i ≤ 2 * m by omega)
            exact mul_le_mul_of_nonneg_right hi_le (abs_nonneg _)
          · positivity
        rw [← Finset.mul_sum] at h1
        exact h1
      calc
        ∑ j ∈ Finset.range (2 * (m + 1) + 1), |(gluePoly (m + 1)).coeff j|
          ≤ ∑ j ∈ Finset.range (2 * (m + 1) + 1),
              ((if 2 ≤ j then |(gluePoly m).coeff (j - 2)| else 0) +
               (if 2 ≤ j then ((j - 1 : ℕ) : ℝ) * |(gluePoly m).coeff (j - 1)| else 0)) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ j ∈ Finset.range (2 * (m + 1) + 1),
              (if 2 ≤ j then |(gluePoly m).coeff (j - 2)| else 0)) +
            (∑ j ∈ Finset.range (2 * (m + 1) + 1),
              (if 2 ≤ j then ((j - 1 : ℕ) : ℝ) * |(gluePoly m).coeff (j - 1)| else 0)) :=
            Finset.sum_add_distrib
        _ ≤ (∑ i ∈ Finset.range (2 * m + 1), |(gluePoly m).coeff i|) +
            (2 * m : ℝ) * (∑ i ∈ Finset.range (2 * m + 1), |(gluePoly m).coeff i|) := by
            rw [hsum1]; linarith
        _ = (2 * m + 1 : ℝ) * (∑ i ∈ Finset.range (2 * m + 1), |(gluePoly m).coeff i|) := by ring
        _ ≤ (2 * m + 1 : ℝ) * (2 * m + 1 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (2 * m + 1 : ℝ) ^ (m + 1) := by rw [pow_succ']
        _ ≤ (2 * (m + 1 : ℕ) + 1 : ℝ) ^ (m + 1) := by
            gcongr; linarith

private lemma iteratedDeriv_expGlue_bound (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k expGlue x‖ ≤ glueBound k := by
  have hzero_neg : ∀ y < 0, iteratedDeriv k expGlue y = 0 := by
    intro y hy
    have hev : expGlue =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      exact expGlue_zero_of_nonpos (le_of_lt hz)
    rw [hev.iteratedDeriv_eq k]
    change iteratedDeriv k (0 : ℝ → ℝ) y = 0
    rw [iteratedDeriv_const_zero]
  by_cases hx : 0 < x
  · obtain ⟨heval, hdeg, hsum⟩ := gluePoly_spec k
    rw [heval x hx, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hP : (gluePoly k).eval x⁻¹ =
        ∑ j ∈ Finset.range (2 * k + 1), (gluePoly k).coeff j * (x⁻¹) ^ j :=
      Polynomial.eval_eq_sum_range' (p := gluePoly k) (n := 2 * k + 1) (by omega) x⁻¹
    rw [hP]
    have hu : 0 < x⁻¹ := inv_pos.mpr hx
    calc
      |∑ j ∈ Finset.range (2 * k + 1), (gluePoly k).coeff j * (x⁻¹) ^ j| * Real.exp (-x⁻¹)
        ≤ (∑ j ∈ Finset.range (2 * k + 1), |(gluePoly k).coeff j * (x⁻¹) ^ j|) * Real.exp (-x⁻¹) :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
      _ = ∑ j ∈ Finset.range (2 * k + 1),
            |(gluePoly k).coeff j| * ((x⁻¹) ^ j * Real.exp (-x⁻¹)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [abs_mul, abs_pow, abs_of_pos hu]; ring
      _ ≤ ∑ j ∈ Finset.range (2 * k + 1), |(gluePoly k).coeff j| * ((2 * k).factorial : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 : (x⁻¹) ^ j / (j.factorial : ℝ) ≤ Real.exp x⁻¹ :=
            Real.pow_div_factorial_le_exp x⁻¹ hu.le j
          have hfac : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos j)
          have h2 : (x⁻¹) ^ j * Real.exp (-x⁻¹) ≤ (j.factorial : ℝ) := by
            have h3 : (x⁻¹) ^ j ≤ (j.factorial : ℝ) * Real.exp x⁻¹ := by
              simpa [mul_comm] using (div_le_iff₀ hfac).mp h1
            have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-x⁻¹)).le
            rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h4
          have h3 : (j.factorial : ℝ) ≤ ((2 * k).factorial : ℝ) :=
            Nat.cast_le.mpr (Nat.factorial_le hjle)
          exact mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range (2 * k + 1), |(gluePoly k).coeff j|) * ((2 * k).factorial : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * k + 1 : ℝ) ^ k * ((2 * k).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _)
      _ = glueBound k := rfl
  · push Not at hx
    rcases lt_or_eq_of_le hx with hlt | rfl
    · rw [hzero_neg x hlt, norm_zero]
      unfold glueBound; positivity
    · have hcont : Continuous (iteratedDeriv k expGlue) :=
        expGlue_contDiff.continuous_iteratedDeriv k (mod_cast (ENat.natCast_lt_top k).le)
      have htend : Tendsto (iteratedDeriv k expGlue) (𝓝[<] (0 : ℝ)) (𝓝 (iteratedDeriv k expGlue 0)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have htend0 : Tendsto (iteratedDeriv k expGlue) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
        tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hzero_neg y hy).symm)
      have hval : iteratedDeriv k expGlue 0 = 0 := tendsto_nhds_unique htend htend0
      rw [hval, norm_zero]
      unfold glueBound; positivity

private lemma glueBound_mono {j m : ℕ} (h : j ≤ m) : glueBound j ≤ glueBound m := by
  unfold glueBound
  apply mul_le_mul
  · calc
      (2 * j + 1 : ℝ) ^ j ≤ (2 * m + 1 : ℝ) ^ j := by gcongr
      _ ≤ (2 * m + 1 : ℝ) ^ m := pow_le_pow_right₀ (by linarith) h
  · exact Nat.cast_le.mpr (Nat.factorial_le (by omega))
  · positivity
  · positivity

private lemma bumpKernel_contDiff : ContDiff ℝ ∞ bumpKernel := by
  unfold bumpKernel
  exact (expGlue_contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expGlue_contDiff.comp (contDiff_const.sub contDiff_id))

private lemma bumpKernel_nonneg (u : ℝ) : 0 ≤ bumpKernel u :=
  mul_nonneg (expGlue_nonneg _) (expGlue_nonneg _)

private lemma bumpKernel_eq_zero_of_le_one {u : ℝ} (hu : u ≤ 1) : bumpKernel u = 0 := by
  unfold bumpKernel
  rw [expGlue_zero_of_nonpos (by linarith), zero_mul]

private lemma bumpKernel_eq_zero_of_ge_two {u : ℝ} (hu : 2 ≤ u) : bumpKernel u = 0 := by
  unfold bumpKernel
  rw [expGlue_zero_of_nonpos (show 2 - u ≤ 0 by linarith), mul_zero]

private lemma iteratedDeriv_bumpKernel_bound (m : ℕ) (u : ℝ) :
    ‖iteratedDeriv m bumpKernel u‖ ≤ (2 : ℝ) ^ m * (glueBound m) ^ 2 := by
  have hf : ContDiff ℝ ∞ (fun y : ℝ => expGlue (y - 1)) :=
    expGlue_contDiff.comp (contDiff_id.sub contDiff_const)
  have hg : ContDiff ℝ ∞ (fun y : ℝ => expGlue (2 - y)) :=
    expGlue_contDiff.comp (contDiff_const.sub contDiff_id)
  have hmul : iteratedDeriv m bumpKernel u =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        iteratedDeriv i (fun y => expGlue (y - 1)) u *
        iteratedDeriv (m - i) (fun y => expGlue (2 - y)) u := by
    change iteratedDeriv m ((fun y => expGlue (y - 1)) * (fun y => expGlue (2 - y))) u = _
    rw [iteratedDeriv_mul (hf.contDiffAt.of_le (mod_cast (ENat.natCast_lt_top m).le))
      (hg.contDiffAt.of_le (mod_cast (ENat.natCast_lt_top m).le))]
  have hd1 : ∀ i : ℕ, ‖iteratedDeriv i (fun y => expGlue (y - 1)) u‖ ≤ glueBound i := by
    intro i
    have heq : (fun y : ℝ => expGlue (y - 1)) = fun y => expGlue (y + (-1)) := by ext y; ring_nf
    rw [heq, iteratedDeriv_comp_add_const]
    exact iteratedDeriv_expGlue_bound i (u + -1)
  have hd2 : ∀ i : ℕ, ‖iteratedDeriv i (fun y => expGlue (2 - y)) u‖ ≤ glueBound i := by
    intro i
    have heq : (fun y : ℝ => expGlue (2 - y)) = fun y => expGlue ((-1 : ℝ) * y + 2) := by
      ext y; ring_nf
    have hcomp : iteratedDeriv i (fun y : ℝ => expGlue (2 - y)) u =
        (-1 : ℝ) ^ i * iteratedDeriv i expGlue (2 - u) := by
      let f : ℝ → ℝ := fun z => expGlue (z + 2)
      have hf_cd : ContDiff ℝ ∞ f := expGlue_contDiff.comp (contDiff_id.add contDiff_const)
      have h1 : (fun y : ℝ => expGlue (2 - y)) = fun y => f ((-1 : ℝ) * y) := by
        ext y; dsimp only [f]; congr 1; ring
      rw [h1, iteratedDeriv_comp_const_mul (hf_cd.of_le (mod_cast (ENat.natCast_lt_top i).le))]
      have h2 : iteratedDeriv i f ((-1 : ℝ) * u) = iteratedDeriv i expGlue ((-1 : ℝ) * u + 2) :=
        congrFun (iteratedDeriv_comp_add_const i expGlue 2) ((-1 : ℝ) * u)
      dsimp only
      rw [h2]
      congr 2; ring
    rw [hcomp, norm_mul, norm_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow, one_mul]
    exact iteratedDeriv_expGlue_bound i (2 - u)
  rw [hmul]
  calc
    ‖∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        iteratedDeriv i (fun y => expGlue (y - 1)) u *
        iteratedDeriv (m - i) (fun y => expGlue (2 - y)) u‖
      ≤ ∑ i ∈ Finset.range (m + 1), ‖(m.choose i : ℝ) *
          iteratedDeriv i (fun y => expGlue (y - 1)) u *
          iteratedDeriv (m - i) (fun y => expGlue (2 - y)) u‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (glueBound m) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), sq]
        have h1 : ‖iteratedDeriv i (fun y => expGlue (y - 1)) u‖ ≤ glueBound m :=
          (hd1 i).trans (glueBound_mono him)
        have h2 : ‖iteratedDeriv (m - i) (fun y => expGlue (2 - y)) u‖ ≤ glueBound m :=
          (hd2 (m - i)).trans (glueBound_mono (Nat.sub_le m i))
        have h12 : ‖iteratedDeriv i (fun y => expGlue (y - 1)) u‖ *
            ‖iteratedDeriv (m - i) (fun y => expGlue (2 - y)) u‖ ≤ glueBound m * glueBound m :=
          mul_le_mul h1 h2 (norm_nonneg _) (by unfold glueBound; positivity)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _)
    _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (glueBound m) ^ 2 :=
        (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ m * (glueBound m) ^ 2 := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

private lemma bumpNorm_ge : Real.exp (-8) / 2 ≤ bumpNorm := by
  have hc : Continuous bumpKernel := bumpKernel_contDiff.continuous
  have h1 : ∫ u in (1 : ℝ)..2, bumpKernel u =
      (∫ u in (1 : ℝ)..(5 / 4 : ℝ), bumpKernel u) +
      (∫ u in (5 / 4 : ℝ)..(7 / 4 : ℝ), bumpKernel u) +
      (∫ u in (7 / 4 : ℝ)..2, bumpKernel u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have ha : 0 ≤ ∫ u in (1 : ℝ)..(5 / 4 : ℝ), bumpKernel u :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => bumpKernel_nonneg u)
  have hb : 0 ≤ ∫ u in (7 / 4 : ℝ)..2, bumpKernel u :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => bumpKernel_nonneg u)
  have hmid : Real.exp (-8) / 2 ≤ ∫ u in (5 / 4 : ℝ)..(7 / 4 : ℝ), bumpKernel u := by
    have hconst : ∫ _u in (5 / 4 : ℝ)..(7 / 4 : ℝ), Real.exp (-8) = Real.exp (-8) / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    apply intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
    intro u hu
    have h1u : (1 / 4 : ℝ) ≤ u - 1 := by linarith [hu.1]
    have h2u : (1 / 4 : ℝ) ≤ 2 - u := by linarith [hu.2]
    have hg1 : Real.exp (-4) ≤ expGlue (u - 1) := by
      rw [expGlue, if_neg (by linarith)]
      apply Real.exp_le_exp.mpr
      have : (u - 1)⁻¹ ≤ 4 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) h1u
        norm_num at this; exact this
      linarith
    have hg2 : Real.exp (-4) ≤ expGlue (2 - u) := by
      rw [expGlue, if_neg (by linarith)]
      apply Real.exp_le_exp.mpr
      have : (2 - u)⁻¹ ≤ 4 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) h2u
        norm_num at this; exact this
      linarith
    unfold bumpKernel
    calc
      Real.exp (-8) = Real.exp (-4) * Real.exp (-4) := by rw [← Real.exp_add]; norm_num
      _ ≤ expGlue (u - 1) * expGlue (2 - u) :=
        mul_le_mul hg1 hg2 (Real.exp_pos _).le (expGlue_nonneg _)
  unfold bumpNorm
  linarith

private lemma bumpNorm_pos : 0 < bumpNorm :=
  lt_of_lt_of_le (by positivity) bumpNorm_ge

private lemma bumpNorm_inv_le : bumpNorm⁻¹ ≤ 2 * Real.exp 8 := by
  have h1 := inv_anti₀ (by positivity : 0 < Real.exp (-8) / 2) bumpNorm_ge
  calc
    bumpNorm⁻¹ ≤ (Real.exp (-8) / 2)⁻¹ := h1
    _ = 2 * Real.exp 8 := by rw [inv_div, div_eq_mul_inv, Real.exp_neg, inv_inv]

private lemma integral_bumpKernel_of_le_one {t : ℝ} (ht : t ≤ 1) :
    (∫ u in (0 : ℝ)..t, bumpKernel u) = 0 := by
  have hzero : ∀ u ∈ Set.uIcc (0 : ℝ) t, bumpKernel u = 0 := by
    intro u hu
    rw [Set.mem_uIcc] at hu
    apply bumpKernel_eq_zero_of_le_one
    rcases hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

private lemma integral_bumpKernel_of_ge_two {t : ℝ} (ht : 2 ≤ t) :
    (∫ u in (0 : ℝ)..t, bumpKernel u) = bumpNorm := by
  have hc : Continuous bumpKernel := bumpKernel_contDiff.continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 t),
      integral_bumpKernel_of_le_one le_rfl, zero_add,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 1 2) (hc.intervalIntegrable 2 t)]
  have htail : (∫ u in (2 : ℝ)..t, bumpKernel u) = 0 := by
    have hzero : ∀ u ∈ Set.uIcc (2 : ℝ) t, bumpKernel u = 0 := by
      intro u hu
      rw [Set.uIcc_of_le ht] at hu
      exact bumpKernel_eq_zero_of_ge_two hu.1
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  rw [htail, add_zero]
  rfl

private lemma integral_bumpKernel_bounds (t : ℝ) :
    0 ≤ (∫ u in (0 : ℝ)..t, bumpKernel u) ∧ (∫ u in (0 : ℝ)..t, bumpKernel u) ≤ bumpNorm := by
  have hc : Continuous bumpKernel := bumpKernel_contDiff.continuous
  by_cases h1 : t ≤ 1
  · rw [integral_bumpKernel_of_le_one h1]
    exact ⟨le_rfl, bumpNorm_pos.le⟩
  · push Not at h1
    by_cases h2 : 2 ≤ t
    · rw [integral_bumpKernel_of_ge_two h2]
      exact ⟨bumpNorm_pos.le, le_rfl⟩
    · push Not at h2
      have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, bumpKernel u :=
        intervalIntegral.integral_nonneg (by linarith) (fun u _ => bumpKernel_nonneg u)
      have hle : ∫ u in (0 : ℝ)..t, bumpKernel u ≤ bumpNorm := by
        rw [← integral_bumpKernel_of_ge_two (t := 2) le_rfl,
            ← intervalIntegral.integral_add_adjacent_intervals
              (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t 2)]
        have hrem : 0 ≤ ∫ u in t..2, bumpKernel u :=
          intervalIntegral.integral_nonneg (le_of_lt h2) (fun u _ => bumpKernel_nonneg u)
        linarith
      exact ⟨hnn, hle⟩

private lemma bump_eq_one {t : ℝ} (ht : |t| ≤ 1) : bump t = 1 := by
  have h1 : t ≤ 1 := (abs_le.mp ht).2
  have h2 : -t ≤ 1 := by linarith [(abs_le.mp ht).1]
  unfold bump
  rw [integral_bumpKernel_of_le_one h1, integral_bumpKernel_of_le_one h2]
  norm_num

private lemma bump_eq_zero {t : ℝ} (ht : 2 ≤ |t|) : bump t = 0 := by
  unfold bump
  rcases le_abs.mp ht with hpos | hneg
  · rw [integral_bumpKernel_of_ge_two hpos, div_self bumpNorm_pos.ne']; ring
  · rw [integral_bumpKernel_of_ge_two hneg, div_self bumpNorm_pos.ne']; ring

private lemma bump_bounds (t : ℝ) : 0 ≤ bump t ∧ bump t ≤ 1 := by
  have hb1 := integral_bumpKernel_bounds t
  have hb2 := integral_bumpKernel_bounds (-t)
  have hf1_nn : 0 ≤ 1 - (∫ u in (0 : ℝ)..t, bumpKernel u) / bumpNorm := by
    have : (∫ u in (0 : ℝ)..t, bumpKernel u) / bumpNorm ≤ 1 :=
      (div_le_one bumpNorm_pos).mpr hb1.2
    linarith
  have hf1_le : 1 - (∫ u in (0 : ℝ)..t, bumpKernel u) / bumpNorm ≤ 1 := by
    have : 0 ≤ (∫ u in (0 : ℝ)..t, bumpKernel u) / bumpNorm := div_nonneg hb1.1 bumpNorm_pos.le
    linarith
  have hf2_nn : 0 ≤ 1 - (∫ u in (0 : ℝ)..(-t), bumpKernel u) / bumpNorm := by
    have : (∫ u in (0 : ℝ)..(-t), bumpKernel u) / bumpNorm ≤ 1 :=
      (div_le_one bumpNorm_pos).mpr hb2.2
    linarith
  have hf2_le : 1 - (∫ u in (0 : ℝ)..(-t), bumpKernel u) / bumpNorm ≤ 1 := by
    have : 0 ≤ (∫ u in (0 : ℝ)..(-t), bumpKernel u) / bumpNorm := div_nonneg hb2.1 bumpNorm_pos.le
    linarith
  unfold bump
  exact ⟨mul_nonneg hf1_nn hf2_nn, by nlinarith⟩

private lemma bump_eq_pos {t : ℝ} (ht : -1 < t) :
    bump t = 1 - (∫ u in (0 : ℝ)..t, bumpKernel u) / bumpNorm := by
  unfold bump
  rw [integral_bumpKernel_of_le_one (t := -t) (by linarith)]
  ring

private lemma bump_eq_neg {t : ℝ} (ht : t < 1) :
    bump t = 1 - (∫ u in (0 : ℝ)..(-t), bumpKernel u) / bumpNorm := by
  unfold bump
  rw [integral_bumpKernel_of_le_one (by linarith)]
  ring

private lemma prim_bumpKernel_contDiff :
    ContDiff ℝ ∞ (fun t : ℝ => ∫ u in (0 : ℝ)..t, bumpKernel u) := by
  have hc : Continuous bumpKernel := bumpKernel_contDiff.continuous
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).differentiableAt, ?_⟩
  have hderiv : deriv (fun t : ℝ => ∫ u in (0 : ℝ)..t, bumpKernel u) = bumpKernel := by
    ext t
    exact (intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).deriv
  rw [hderiv]
  exact bumpKernel_contDiff

private lemma bump_contDiff : ContDiff ℝ ∞ bump := by
  unfold bump
  exact (contDiff_const.sub (prim_bumpKernel_contDiff.div_const bumpNorm)).mul
    (contDiff_const.sub ((prim_bumpKernel_contDiff.comp contDiff_neg).div_const bumpNorm))

private lemma bumpBound_mono {j k : ℕ} (h : j ≤ k) : bumpBound j ≤ bumpBound k := by
  unfold bumpBound
  have hg_nn : 0 ≤ glueBound j := by unfold glueBound; positivity
  gcongr
  · norm_num
  · exact glueBound_mono h

private lemma iteratedDeriv_bump_bound (k : ℕ) (t : ℝ) :
    ‖iteratedDeriv k bump t‖ ≤ bumpBound k := by
  cases k with
  | zero =>
    rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (bump_bounds t).1]
    have h1 : (1 : ℝ) ≤ 2 * Real.exp 8 := by
      have : (1 : ℝ) ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
      linarith
    have hgb : glueBound 0 = 1 := by simp [glueBound]
    unfold bumpBound
    rw [hgb]
    linarith [(bump_bounds t).2]
  | succ m =>
    have hc : Continuous bumpKernel := bumpKernel_contDiff.continuous
    have hderiv_prim : deriv (fun y : ℝ => ∫ u in (0 : ℝ)..y, bumpKernel u) = bumpKernel := by
      ext y
      exact (intervalIntegral.integral_hasDerivAt_right
        (hc.intervalIntegrable 0 y) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).deriv
    rcases le_or_gt 0 t with ht | ht
    · have hev : bump =ᶠ[𝓝 t] fun y => 1 - (∫ u in (0 : ℝ)..y, bumpKernel u) / bumpNorm := by
        filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)] with y hy
        exact bump_eq_pos hy
      rw [hev.iteratedDeriv_eq (m + 1), iteratedDeriv_succ']
      have hd : deriv (fun y => 1 - (∫ u in (0 : ℝ)..y, bumpKernel u) / bumpNorm) =
          fun y => -(bumpKernel y / bumpNorm) := by
        ext y
        have h1 : HasDerivAt (fun z => ∫ u in (0 : ℝ)..z, bumpKernel u) (bumpKernel y) y :=
          intervalIntegral.integral_hasDerivAt_right
            (hc.intervalIntegrable 0 y) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
        exact ((h1.div_const bumpNorm).const_sub 1).deriv
      rw [hd]
      have hneg : iteratedDeriv m (fun y => -(bumpKernel y / bumpNorm)) t =
          -(iteratedDeriv m bumpKernel t / bumpNorm) := by
        change iteratedDeriv m (-(fun y => bumpKernel y / bumpNorm)) t = _
        rw [iteratedDeriv_neg, iteratedDeriv_div_const]
      rw [hneg, norm_neg, norm_div]
      have hnb : ‖bumpNorm‖ = bumpNorm := by rw [Real.norm_eq_abs, abs_of_pos bumpNorm_pos]
      rw [hnb, div_eq_mul_inv]
      calc
        ‖iteratedDeriv m bumpKernel t‖ * bumpNorm⁻¹
          ≤ ((2 : ℝ) ^ m * (glueBound m) ^ 2) * (2 * Real.exp 8) :=
            mul_le_mul (iteratedDeriv_bumpKernel_bound m t) bumpNorm_inv_le
              (inv_nonneg.mpr bumpNorm_pos.le) (by positivity)
        _ = bumpBound m := by unfold bumpBound; ring
        _ ≤ bumpBound (m + 1) := bumpBound_mono (Nat.le_succ m)
    · have hev : bump =ᶠ[𝓝 t] fun y => 1 - (∫ u in (0 : ℝ)..(-y), bumpKernel u) / bumpNorm := by
        filter_upwards [Iio_mem_nhds (by linarith : t < 1)] with y hy
        exact bump_eq_neg hy
      rw [hev.iteratedDeriv_eq (m + 1), iteratedDeriv_succ']
      have hd : deriv (fun y => 1 - (∫ u in (0 : ℝ)..(-y), bumpKernel u) / bumpNorm) =
          fun y => bumpKernel (-y) / bumpNorm := by
        ext y
        have h1 : HasDerivAt (fun z => ∫ u in (0 : ℝ)..z, bumpKernel u) (bumpKernel (-y)) (-y) :=
          intervalIntegral.integral_hasDerivAt_right
            (hc.intervalIntegrable 0 (-y)) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
        have h2 : HasDerivAt (fun z => ∫ u in (0 : ℝ)..(-z), bumpKernel u) (-bumpKernel (-y)) y := by
          convert! h1.comp y (hasDerivAt_neg y) using 1
          ring
        have h3 := (h2.div_const bumpNorm).const_sub 1
        convert h3.deriv using 1
        ring
      rw [hd]
      have hcomp : iteratedDeriv m (fun y => bumpKernel (-y) / bumpNorm) t =
          (-1 : ℝ) ^ m * iteratedDeriv m bumpKernel (-t) / bumpNorm := by
        rw [iteratedDeriv_div_const]
        have h1 : (fun y : ℝ => bumpKernel (-y)) = fun y => bumpKernel ((-1 : ℝ) * y) := by
          ext y; simp
        rw [h1, iteratedDeriv_comp_const_mul
          (bumpKernel_contDiff.of_le (mod_cast (ENat.natCast_lt_top m).le))]
        simp
      rw [hcomp, norm_div, norm_mul, norm_pow, show ‖(-1 : ℝ)‖ = 1 by simp, one_pow, one_mul]
      have hnb : ‖bumpNorm‖ = bumpNorm := by rw [Real.norm_eq_abs, abs_of_pos bumpNorm_pos]
      rw [hnb, div_eq_mul_inv]
      calc
        ‖iteratedDeriv m bumpKernel (-t)‖ * bumpNorm⁻¹
          ≤ ((2 : ℝ) ^ m * (glueBound m) ^ 2) * (2 * Real.exp 8) :=
            mul_le_mul (iteratedDeriv_bumpKernel_bound m (-t)) bumpNorm_inv_le
              (inv_nonneg.mpr bumpNorm_pos.le) (by positivity)
        _ = bumpBound m := by unfold bumpBound; ring
        _ ≤ bumpBound (m + 1) := bumpBound_mono (Nat.le_succ m)

private lemma iteratedDeriv_pow_div_factorial (n m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun y : ℝ => y ^ n / (n.factorial : ℝ)) t =
      if m ≤ n then t ^ (n - m) / ((n - m).factorial : ℝ) else 0 := by
  induction m generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun y : ℝ => y ^ n / (n.factorial : ℝ)) =
        fun y => if k ≤ n then y ^ (n - k) / ((n - k).factorial : ℝ) else 0 := by
      ext y; exact ih y
    rw [hfun]
    by_cases hkn : k + 1 ≤ n
    · have hk : k ≤ n := by omega
      simp only [hkn, hk, ↓reduceIte]
      have hd : HasDerivAt (fun y : ℝ => y ^ (n - k) / ((n - k).factorial : ℝ))
          (((n - k : ℕ) : ℝ) * t ^ (n - k - 1) / ((n - k).factorial : ℝ)) t :=
        (hasDerivAt_pow (n - k) t).div_const _
      rw [hd.deriv]
      have hpos : 0 < n - k := by omega
      have hsub : n - (k + 1) = n - k - 1 := by omega
      rw [hsub]
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hr, Nat.succ_sub_one, Nat.factorial_succ]
      push_cast
      have hrne : ((r : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    · by_cases hk : k ≤ n
      · have hkeq : k = n := by omega
        have hfun0 : (fun y : ℝ => if k ≤ n then y ^ (n - k) / ((n - k).factorial : ℝ) else 0) =
            fun _ => (1 : ℝ) := by
          ext y; simp [hkeq]
        rw [hfun0, if_neg hkn, deriv_const]
      · have hfun0 : (fun y : ℝ => if k ≤ n then y ^ (n - k) / ((n - k).factorial : ℝ) else 0) =
            fun _ => (0 : ℝ) := by
          ext y; simp [hk]
        rw [hfun0, if_neg hkn, deriv_const]

private def mono (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  a / (n.factorial : ℝ) * (bump t * t ^ n)

private lemma smoothMono (a : ℝ) (n : ℕ) : ContDiff ℝ ∞ (mono a n) :=
  contDiff_const.mul (bump_contDiff.mul (contDiff_id.pow n))

private lemma iteratedDeriv_mono_bound (a : ℝ) (n k : ℕ) (t : ℝ) :
    ‖iteratedDeriv k (mono a n) t‖ ≤ |a| * (2 : ℝ) ^ n * (2 : ℝ) ^ k * bumpBound k := by
  by_cases ht : 2 < |t|
  · have hev : mono a n =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {y : ℝ | 2 < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds ht] with y hy
      simp [mono, bump_eq_zero (le_of_lt hy)]
    rw [hev.iteratedDeriv_eq k]
    change ‖iteratedDeriv k (0 : ℝ → ℝ) t‖ ≤ _
    rw [iteratedDeriv_const_zero, norm_zero]
    unfold bumpBound glueBound; positivity
  · push Not at ht
    have hrew : mono a n = fun y => a * (bump y * (y ^ n / (n.factorial : ℝ))) := by
      ext y; unfold mono; ring
    rw [hrew, iteratedDeriv_const_mul_field, norm_mul, Real.norm_eq_abs]
    have hmul : iteratedDeriv k (fun y => bump y * (y ^ n / (n.factorial : ℝ))) t =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          iteratedDeriv i bump t *
          iteratedDeriv (k - i) (fun y : ℝ => y ^ n / (n.factorial : ℝ)) t := by
      have hp_cd : ContDiff ℝ ∞ (fun y : ℝ => y ^ n / (n.factorial : ℝ)) :=
        (contDiff_id.pow n).div_const _
      change iteratedDeriv k (bump * (fun y : ℝ => y ^ n / (n.factorial : ℝ))) t = _
      rw [iteratedDeriv_mul (bump_contDiff.contDiffAt.of_le (mod_cast (ENat.natCast_lt_top k).le))
        (hp_cd.contDiffAt.of_le (mod_cast (ENat.natCast_lt_top k).le))]
    rw [hmul]
    have hsum_le : ‖∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          iteratedDeriv i bump t *
          iteratedDeriv (k - i) (fun y : ℝ => y ^ n / (n.factorial : ℝ)) t‖ ≤
        (2 : ℝ) ^ k * bumpBound k * (2 : ℝ) ^ n := by
      calc
        ‖∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            iteratedDeriv i bump t *
            iteratedDeriv (k - i) (fun y : ℝ => y ^ n / (n.factorial : ℝ)) t‖
          ≤ ∑ i ∈ Finset.range (k + 1), ‖(k.choose i : ℝ) *
              iteratedDeriv i bump t *
              iteratedDeriv (k - i) (fun y : ℝ => y ^ n / (n.factorial : ℝ)) t‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * bumpBound k * (2 : ℝ) ^ n := by
            apply Finset.sum_le_sum
            intro i hi
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            have hb : ‖iteratedDeriv i bump t‖ ≤ bumpBound k :=
              (iteratedDeriv_bump_bound i t).trans (bumpBound_mono hik)
            have hp : ‖iteratedDeriv (k - i) (fun y : ℝ => y ^ n / (n.factorial : ℝ)) t‖ ≤ (2 : ℝ) ^ n := by
              rw [iteratedDeriv_pow_div_factorial]
              split_ifs with hle
              · have hfac_abs : |((n - (k - i)).factorial : ℝ)| = ((n - (k - i)).factorial : ℝ) :=
                  abs_of_nonneg (Nat.cast_nonneg _)
                rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, hfac_abs]
                have hfac : (1 : ℝ) ≤ ((n - (k - i)).factorial : ℝ) :=
                  Nat.one_le_cast.mpr (Nat.factorial_pos _)
                calc
                  |t| ^ (n - (k - i)) / ((n - (k - i)).factorial : ℝ)
                    ≤ |t| ^ (n - (k - i)) / 1 :=
                      div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) zero_lt_one hfac
                  _ = |t| ^ (n - (k - i)) := div_one _
                  _ ≤ (2 : ℝ) ^ (n - (k - i)) := pow_le_pow_left₀ (abs_nonneg _) ht _
                  _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
              · rw [norm_zero]; positivity
            have hbp : ‖iteratedDeriv i bump t‖ *
                ‖iteratedDeriv (k - i) (fun y : ℝ => y ^ n / (n.factorial : ℝ)) t‖ ≤
                bumpBound k * (2 : ℝ) ^ n :=
              mul_le_mul hb hp (norm_nonneg _) (by unfold bumpBound glueBound; positivity)
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left hbp (Nat.cast_nonneg _)
        _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * bumpBound k * (2 : ℝ) ^ n := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ = (2 : ℝ) ^ k * bumpBound k * (2 : ℝ) ^ n := by
            rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    calc
      |a| * ‖∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          iteratedDeriv i bump t *
          iteratedDeriv (k - i) (fun y : ℝ => y ^ n / (n.factorial : ℝ)) t‖
        ≤ |a| * ((2 : ℝ) ^ k * bumpBound k * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ = |a| * (2 : ℝ) ^ n * (2 : ℝ) ^ k * bumpBound k := by ring

private lemma derivBorelTerm (a : ℝ) (n k : ℕ) (d t : ℝ) :
    iteratedDeriv k (borelTerm a n d) t =
      d ^ k * iteratedDeriv k (mono a n) (d * t) / d ^ n := by
  change iteratedDeriv k (fun u => mono a n (d * u) / d ^ n) t = _
  rw [iteratedDeriv_div_const, iteratedDeriv_comp_const_mul
    ((smoothMono a n).of_le (mod_cast (ENat.natCast_lt_top k).le) : ContDiff ℝ k (mono a n))]

private lemma borelTerm_atZero (a : ℝ) (n k : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    iteratedDeriv k (borelTerm a n d) 0 = if k = n then a else 0 := by
  have he : mono a n =ᶠ[𝓝 (0 : ℝ)] fun t => a / (n.factorial : ℝ) * t ^ n := by
    have hopen : IsOpen (Ioo (-1 : ℝ) 1) := isOpen_Ioo
    filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)] with t ht
    have h1 : |t| ≤ 1 := abs_le.mpr ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    simp [mono, bump_eq_one h1]
  rw [derivBorelTerm, mul_zero, he.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero]
  split
  · subst k
    have hd' : 0 < d := by linarith
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · simp

private lemma borelScale_ge_one (a : ℝ) (n : ℕ) : 1 ≤ borelScale a n :=
  le_max_left 1 _

private lemma borel_bound (a : ℝ) (n : ℕ) :
    let d := borelScale a n
    let v : ℕ → ℝ := fun k => d ^ k * (|a| * (2 : ℝ) ^ n * (2 : ℝ) ^ k * bumpBound k) / d ^ n
    (∀ k t, ‖iteratedDeriv k (borelTerm a n d) t‖ ≤ v k) ∧
    (∀ k, k < n → v k ≤ (1 / 2 : ℝ) ^ n) := by
  dsimp only
  set d := borelScale a n
  have hd : 1 ≤ d := borelScale_ge_one a n
  have hd' : 0 < d := lt_of_lt_of_le zero_lt_one hd
  constructor
  · intro k t
    rw [derivBorelTerm, norm_div, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, abs_of_pos hd']
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (iteratedDeriv_mono_bound a n k _) (by positivity)) (by positivity)
  · intro k hk
    have hle : |a| * (2 : ℝ) ^ n * (2 : ℝ) ^ k * bumpBound k ≤ d * (1 / 2 : ℝ) ^ n := by
      have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (le_of_lt hk)
      have h2 : bumpBound k ≤ bumpBound n := bumpBound_mono (le_of_lt hk)
      have h3 : |a| * (8 : ℝ) ^ n * bumpBound n ≤ d := le_max_right 1 _
      have h8 : (8 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        rw [← mul_pow, ← mul_pow]; norm_num
      have h4 : |a| * (2 : ℝ) ^ n * (2 : ℝ) ^ k * bumpBound k ≤
          |a| * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * bumpBound n := by
        have hbb : 0 ≤ bumpBound k := by unfold bumpBound glueBound; positivity
        have hmul : (2 : ℝ) ^ k * bumpBound k ≤ (2 : ℝ) ^ n * bumpBound n :=
          mul_le_mul h1 h2 hbb (by positivity)
        have := mul_le_mul_of_nonneg_left hmul (show 0 ≤ |a| * (2 : ℝ) ^ n by positivity)
        linarith
      calc
        |a| * (2 : ℝ) ^ n * (2 : ℝ) ^ k * bumpBound k
          ≤ |a| * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * bumpBound n := h4
        _ = (|a| * (8 : ℝ) ^ n * bumpBound n) * (1 / 2 : ℝ) ^ n := by rw [← h8]; ring
        _ ≤ d * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right h3 (by positivity)
    apply (div_le_iff₀ (pow_pos hd' n)).mpr
    calc
      d ^ k * (|a| * (2 : ℝ) ^ n * (2 : ℝ) ^ k * bumpBound k)
        ≤ d ^ k * (d * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (1 / 2 : ℝ) ^ n * d ^ (k + 1) := by ring
      _ ≤ (1 / 2 : ℝ) ^ n * d ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hk) (by positivity)

private def Tower (a : ℕ → ℝ) (g : ℕ → ℝ → ℝ) : Prop :=
  (∀ k, g k 0 = a k) ∧ ∀ k t, HasDerivAt (g k) (g (k + 1) t) t

private lemma borelTower_spec (α x : ℝ) :
    Tower (fun k => jet α k x) (borelTower α x) ∧
    ∀ t, HasSum (fun n => borelTerm (jet α n x) n (borelScale (jet α n x) n) t)
      (borelTower α x 0 t) := by
  let a := fun n => jet α n x
  let d := fun n => borelScale (a n) n
  let v := fun n k =>
    (d n) ^ k * (|a n| * (2 : ℝ) ^ n * (2 : ℝ) ^ k * bumpBound k) / (d n) ^ n
  let F := fun k n => iteratedDeriv k (borelTerm (a n) n (d n))
  have hv : ∀ n k t, ‖F k n t‖ ≤ v n k := fun n => (borel_bound (a n) n).1
  have hsmall : ∀ n k, k < n → v n k ≤ (1 / 2 : ℝ) ^ n := fun n => (borel_bound (a n) n).2
  have hs : ∀ k : ℕ, Summable (fun n => v n k) := by
    intro k
    refine Summable.of_norm_bounded_eventually
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans (hv n k 0))]
    exact hsmall n k hn
  have hs' : ∀ k t, Summable (fun n => F k n t) := fun k t =>
    Summable.of_norm_bounded (hs k) (fun n => hv n k t)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k
    have he : ∀ n : ℕ, F k n 0 = if k = n then a k else 0 := by
      intro n
      dsimp only [F]
      rw [borelTerm_atZero _ _ _ (borelScale_ge_one _ _)]
      split <;> simp_all only
    change ∑' n, F k n 0 = a k
    simp_rw [he]
    exact (hasSum_ite_eq' k (a k)).tsum_eq
  · intro k t
    change HasDerivAt (fun z => ∑' n, F k n z) (∑' n, F (k + 1) n t) t
    apply hasDerivAt_tsum (g := F k) (g' := F (k + 1)) (hs (k + 1)) _
      (fun n y => hv n (k + 1) y) (hs' k 0) t
    intro n y
    have hf : ContDiff ℝ ∞ (borelTerm (a n) n (d n)) :=
      ((smoothMono (a n) n).comp (contDiff_const.mul contDiff_id)).div_const _
    dsimp only [F]
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv k (mod_cast ENat.natCast_lt_top k) y).hasDerivAt
  · intro t
    simpa only [borelTower, F, iteratedDeriv_zero] using (hs' 0 t).hasSum

/-! Global orbit-recursion lemmas (adapted from `mo-314655-c2`) -/

private lemma psi_ne_of_floor_neg {α x : ℝ} (h : ⌊x / α⌋ < 0) : Ψ x ≠ 0 := by
  intro he
  have hx : x = 0 := (Ψ_eq_zero_iff x).mp he
  simp [hx] at h

private lemma down_spec {α : ℝ} (ha : α ≠ 0) (n : ℕ)
    (x : ℝ) (h : ⌊x / α⌋ = Int.negSucc n) :
    Tower (fun k => jet α k x) (down α n x) := by
  induction n generalizing x with
  | zero => exact (borelTower_spec α x).1
  | succ n ih =>
    have hy : ⌊(x + α) / α⌋ = Int.negSucc n := by
      rw [add_div, div_self ha, Int.floor_add_one, h]
      omega
    have hp : Ψ (x + α) ≠ 0 := psi_ne_of_floor_neg (α := α) (by omega)
    obtain ⟨hi, hd⟩ := ih _ hy
    constructor
    · intro k
      simp only [down, hi, jet, add_sub_cancel_right]
      field_simp
      ring
    · intro k t
      exact ((hd (k + 1) t).sub ((hd k t).const_mul (Φ (x + α)))).div_const _

private lemma advance_deriv (x : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (advance x g) (Φ x * advance x g t + Ψ x * g t) t := by
  let w := fun u : ℝ => Real.exp (-(Φ x * u)) * Ψ x * g u
  have hw : Continuous w := by unfold w; fun_prop
  have hi := intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 t)
    (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  have he := ((hasDerivAt_id' t).const_mul (Φ x)).exp
  convert! he.mul (hi.const_add 1) using 1
  have cancel : Real.exp (Φ x * t) * w t = Ψ x * g t := by
    unfold w
    rw [Real.exp_neg]
    field_simp
  simp only [advance, mul_one]
  rw [← cancel]
  ring

private lemma up_spec (α : ℝ) (n : ℕ) (x : ℝ) :
    up α n x 0 = 1 ∧ Continuous (up α n x) := by
  induction n generalizing x with
  | zero =>
    rw [up]
    exact ⟨(borelTower_spec α x).1.1 0, continuous_iff_continuousAt.mpr fun t =>
      ((borelTower_spec α x).1.2 0 t).continuousAt⟩
  | succ n ih =>
    rw [up]
    exact ⟨by simp [advance], continuous_iff_continuousAt.mpr fun t =>
      (advance_deriv x (ih (x - α)).2 t).continuousAt⟩

private lemma floor_prev {α : ℝ} (ha : α ≠ 0) (x : ℝ) :
    ⌊(x - α) / α⌋ = ⌊x / α⌋ - 1 := by
  rw [sub_div, div_self ha, Int.floor_sub_one]

private lemma globalSol_forward {α : ℝ} (ha : α ≠ 0) {x : ℝ} (h : 0 ≤ x / α) :
    (fun t => globalSol α t x) = advance x (fun t => globalSol α t (x - α)) := by
  have hn : 0 ≤ ⌊x / α⌋ := Int.floor_nonneg.mpr h
  ext t
  simp only [globalSol, ha, ↓reduceIte]
  rw [floor_prev ha]
  cases he : ⌊x / α⌋ with
  | negSucc n => omega
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show Int.ofNat (n + 1) - 1 = Int.ofNat n by
        change ((↑(n + 1) : ℤ) - 1) = (n : ℤ)
        omega]
      rfl

private lemma globalSol_regular {α : ℝ} (ha : α ≠ 0) (x : ℝ) :
    globalSol α 0 x = 1 ∧ Continuous (fun t => globalSol α t x) := by
  have hfun : (fun t => globalSol α t x) = branch α x ⌊x / α⌋ := by
    ext t; simp [globalSol, ha]
  have h0 : globalSol α 0 x = branch α x ⌊x / α⌋ 0 := congrFun hfun 0
  rw [hfun, h0]
  cases he : ⌊x / α⌋ with
  | ofNat n => exact up_spec α (n + 1) x
  | negSucc n =>
    have h := down_spec ha n x he
    exact ⟨h.1 0, continuous_iff_continuousAt.mpr fun t => (h.2 0 t).continuousAt⟩

private lemma globalSol_pde (α t x : ℝ) :
    HasDerivAt (fun u => globalSol α u x)
      (Φ x * globalSol α t x + Ψ x * globalSol α t (x - α)) t := by
  by_cases ha : α = 0
  · subst α
    have hfun : (fun u => globalSol 0 u x) = fun u => Real.exp ((Φ x + Ψ x) * u) := by
      ext u; simp [globalSol]
    have hval : globalSol 0 t x = Real.exp ((Φ x + Ψ x) * t) := congrFun hfun t
    rw [hfun, sub_zero, hval]
    have hd := ((hasDerivAt_id' t).const_mul (Φ x + Ψ x)).exp
    convert! hd using 1
    ring
  · by_cases hx : 0 ≤ x / α
    · have hfwd := globalSol_forward ha hx
      have hval := congrFun hfwd t
      rw [hfwd, hval]
      exact advance_deriv x (globalSol_regular ha _).2 t
    · have hn : ⌊x / α⌋ < 0 := lt_of_not_ge (mt Int.floor_nonneg.mp hx)
      have hp := psi_ne_of_floor_neg hn
      have hfun1 : (fun u => globalSol α u x) = branch α x ⌊x / α⌋ := by
        ext u; simp [globalSol, ha]
      have hval1 : globalSol α t x = branch α x ⌊x / α⌋ t := congrFun hfun1 t
      have hval2 : globalSol α t (x - α) = branch α (x - α) (⌊x / α⌋ - 1) t := by
        simp [globalSol, ha, floor_prev ha]
      rw [hfun1, hval1, hval2]
      cases he : ⌊x / α⌋ with
      | ofNat n => exact (hn.not_ge (he.symm ▸ (Int.natCast_nonneg n))).elim
      | negSucc n =>
        rw [show Int.negSucc n - 1 = Int.negSucc (n + 1) by omega]
        have hd := (down_spec ha n x he).2 0 t
        rw [show branch α (x - α) (Int.negSucc (n + 1)) t =
            (down α n x (0 + 1) t - Φ x * down α n x 0 t) / Ψ x by
              simp only [branch, down, sub_add_cancel]]
        rw [mul_div_cancel₀ _ hp, branch, add_sub_cancel]
        exact hd

private lemma globalSol_at_zero_t (α x : ℝ) : globalSol α 0 x = 1 := by
  by_cases ha : α = 0
  · subst α; simp [globalSol]
  · exact (globalSol_regular ha x).1

private lemma globalSol_at_zero_x (α t : ℝ) : globalSol α t 0 = 1 := by
  by_cases ha : α = 0
  · subst α; simp [globalSol, Φ_zero, Ψ_zero]
  · have hfwd := congrFun (globalSol_forward ha (x := 0) (by simp)) t
    rw [hfwd]
    norm_num [advance, Φ_zero, Ψ_zero]

private lemma globalSol_backward {α x : ℝ} (ha : α ≠ 0) (hx : x / α < -1) (t : ℝ) :
    globalSol α t x =
      (deriv (fun u => globalSol α u (x + α)) t - Φ (x + α) * globalSol α t (x + α)) /
        Ψ (x + α) := by
  have hd := (globalSol_pde α t (x + α)).deriv
  rw [add_sub_cancel_right] at hd
  have hneg : (x + α) / α < 0 := by rw [add_div, div_self ha]; linarith
  have hne0 : x + α ≠ 0 := by
    intro h0; rw [h0, zero_div] at hneg; exact lt_irrefl 0 hneg
  have hpsi : Ψ (x + α) ≠ 0 := mt (Ψ_eq_zero_iff (x + α)).mp hne0
  rw [hd]
  field_simp
  ring

private lemma ode_eq_advance {x : ℝ} {f g : ℝ → ℝ} (hf0 : f 0 = 1) (hg : Continuous g)
    (hderiv : ∀ t, HasDerivAt f (Φ x * f t + Ψ x * g t) t) (t : ℝ) :
    f t = advance x g t := by
  let h := fun u : ℝ => Real.exp (-(Φ x * u)) * f u
  have hh_deriv : ∀ u, HasDerivAt h (Real.exp (-(Φ x * u)) * Ψ x * g u) u := by
    intro u
    have he := ((hasDerivAt_id' u).const_mul (-Φ x)).exp
    have he' : HasDerivAt (fun y => Real.exp (-(Φ x * y))) (Real.exp (-(Φ x * u)) * (-Φ x)) u := by
      convert! he using 1
      · ext y; rw [neg_mul]
      · rw [neg_mul, mul_one]
    convert! he'.mul (hderiv u) using 1
    ring
  have hftc : (∫ u in (0 : ℝ)..t, Real.exp (-(Φ x * u)) * Ψ x * g u) = h t - h 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hh_deriv u)
    exact (by fun_prop : Continuous _).intervalIntegrable 0 t
  have hh0 : h 0 = 1 := by simp [h, hf0]
  have hht : Real.exp (-(Φ x * t)) * f t = 1 + ∫ u in (0 : ℝ)..t, Real.exp (-(Φ x * u)) * Ψ x * g u := by
    dsimp only [h] at hftc hh0
    linarith
  unfold advance
  rw [← hht, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma globalSol_eq_invSol_lattice (α : ℝ) (n : ℕ) (t : ℝ) :
    globalSol α t ((n : ℝ) * α) = invSol α t ((n : ℝ) * α) := by
  induction n generalizing t with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    rw [globalSol_at_zero_x, (invSol_nonpos α 0).2.2.1]
  | succ m ih =>
    by_cases ha : α = 0
    · subst α
      simp only [mul_zero]
      rw [globalSol_at_zero_x, (invSol_nonpos 0 0).2.2.1]
    · have hnonneg : 0 ≤ (((m + 1 : ℕ) : ℝ) * α) / α := by
        rw [mul_div_cancel_right₀ _ ha]
        exact Nat.cast_nonneg _
      have hfwd := congrFun (globalSol_forward ha hnonneg) t
      have hsub : ((m + 1 : ℕ) : ℝ) * α - α = (m : ℝ) * α := by push_cast; ring
      rw [hfwd, hsub]
      have hg_eq : (fun u => globalSol α u ((m : ℝ) * α)) = fun u => invSol α u ((m : ℝ) * α) := by
        ext u; exact ih u
      rw [hg_eq]
      have hL := invSol_lattice α (m + 1)
      have hLm := invSol_lattice α m
      have hcont_m : Continuous (fun u => invSol α u ((m : ℝ) * α)) :=
        continuous_iff_continuousAt.mpr fun u => (hLm.2.2.1 u).continuousAt
      have hode := ode_eq_advance hL.2.1 hcont_m (fun u => by
        have := hL.2.2.1 u; rwa [hsub] at this) t
      exact hode.symm

private lemma globalSol_strip {α x : ℝ} (ha : α ≠ 0) (hl : -1 ≤ x / α) (hu : x / α < 0) (t : ℝ) :
    HasSum (fun n => borelTerm (jet α n x) n (borelScale (jet α n x) n) t) (globalSol α t x) := by
  have he : ⌊x / α⌋ = Int.negSucc 0 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨hl, hu⟩
  simp only [globalSol, ha, ↓reduceIte, he, branch, down]
  exact (borelTower_spec α x).2 t

end

end OMA.P_mo_314655_c3

open OMA.S_mo_314655_c3 OMA.P_mo_314655_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_314655_c3.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact laplaceSol_eq_zero
  · intro α x s hα hs
    exact laplaceSol_eq_nonzero hα hs
  · intro α s _
    exact laplaceSol_at_zero α s
  · exact invTerm_laplace
  · exact invSol_zero_alpha
  · exact invSol_zero_alpha_laplace
  · exact invSol_lattice
  · exact invSol_nonpos
  · exact globalSol_at_zero_t
  · exact globalSol_at_zero_x
  · exact globalSol_pde
  · intro t x
    simp [globalSol, Φ_add_Ψ]
  · intro α x ha hl hu t
    exact globalSol_strip ha hl hu t
  · intro α x ha hx t
    exact congrFun (globalSol_forward ha hx) t
  · intro α x ha hx t
    exact globalSol_backward ha hx t
  · exact globalSol_eq_invSol_lattice
