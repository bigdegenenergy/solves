import OMAStatements.S_mo_286594_c3

/-!
Proof of `mo-286594-c3`

Proves the five-part asymptotic characterization of minimum and maximum diameters of large
separated subsets of the `n`-dimensional Hamming cube `{0, 1}^n`:

1. Weighted probabilistic averaging (Chernoff bounds via `Fintype.prod_sum` on `Fin M → Cube n`)
   constructs codes with diameter `< (α + ε) n` for any `0 < α < 1/2` and `ε > 0`.
2. Rankin/Plotkin linear-algebraic bound (`|A| ≤ 2 n` when pairwise distances are `≥ n / 2`)
   rules out exponential codes for `1/2 ≤ α < 1`.
3. Kleitman's isodiametric theorem (proved via down-shifting, left-compression, and induction on
   `n`) combined with the binomial tail bound proves the entropy lower bound `H₂(δ / 2) < β ⇒
   d(A) > δ n`.
4. Gilbert-Varshamov greedy packing (following the maximal-packing structure of `mo-286594-c2`,
   extended to all `n ≥ 1` via the binomial entropy bound) at `α = 1/64, β = 1/2`, paired with
   Part 3, refutes the universal `< 4 α n` claim asymptotically.
5. Uniform random coding in the middle Hamming weight band augmented with `0^n` and `1^n` achieves
   diameter `n` for all `0 < α < 1/2`.
-/

namespace OMA.P_mo_286594_c3

open Finset OMA.S_mo_286594_c3

/-! Section 1: Elementary exponential and binary entropy bounds -/

private lemma binEntropy_rpow_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (2 : ℝ) ^ (-binEntropy p) = p ^ p * (1 - p) ^ (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [binEntropy, Real.logb, Real.logb, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos h1p, ← Real.exp_add]
  congr 1
  field_simp [hlog2]
  ring

private lemma sum_choose_le_rpow_binEntropy (n r : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hr : (r : ℝ) ≤ p * n) :
    (∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ)) ≤ (2 : ℝ) ^ (binEntropy p * n) := by
  have hp_lt1 : p < 1 := lt_of_le_of_lt hp1 (by norm_num)
  have hq0 : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hpq_le : p / (1 - p) ≤ 1 := (div_le_one hq0).mpr (by linarith)
  have hpq_pos : 0 < p / (1 - p) := div_pos hp0 hq0
  have hr_le_n : r ≤ n := by
    have h1 : (r : ℝ) ≤ (n : ℝ) := hr.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hp_lt1.le)
    exact_mod_cast h1
  have hbase_pos : 0 < (2 : ℝ) ^ (-(binEntropy p * n)) := by positivity
  have hkey : (2 : ℝ) ^ (-(binEntropy p * n)) = (p ^ p * (1 - p) ^ (1 - p)) ^ n := by
    rw [← neg_mul, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      binEntropy_rpow_neg hp0 hp_lt1]
  have hterm : ∀ i ∈ Finset.range (r + 1),
      (p ^ p * (1 - p) ^ (1 - p)) ^ n ≤ p ^ i * (1 - p) ^ (n - i) := by
    intro i hi
    have hi_le_r : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_le_n : i ≤ n := hi_le_r.trans hr_le_n
    have hi_real : (i : ℝ) ≤ p * n := (Nat.cast_le.mpr hi_le_r).trans hr
    have h1 : (p ^ p * (1 - p) ^ (1 - p)) ^ n =
        (p / (1 - p)) ^ (p * n) * (1 - p) ^ (n : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (p ^ p), ← Real.rpow_mul hp0.le,
        ← Real.rpow_natCast ((1 - p) ^ (1 - p)), ← Real.rpow_mul hq0.le,
        Real.div_rpow hp0.le hq0.le, div_mul_eq_mul_div, mul_div_assoc,
        ← Real.rpow_sub hq0]
      congr 2
      ring
    have h2 : p ^ i * (1 - p) ^ (n - i) =
        (p / (1 - p)) ^ (i : ℝ) * (1 - p) ^ (n : ℝ) := by
      rw [Real.div_rpow hp0.le hq0.le, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub hq0,
        Real.rpow_natCast, ← Nat.cast_sub hi_le_n, Real.rpow_natCast]
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hpq_pos hpq_le hi_real) (by positivity)
  have hsum : (∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ)) * (2 : ℝ) ^ (-(binEntropy p * n)) ≤ 1 := by
    rw [hkey, Finset.sum_mul]
    calc
      ∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ) * (p ^ p * (1 - p) ^ (1 - p)) ^ n
          ≤ ∑ i ∈ Finset.range (r + 1), (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i)) := by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_left (hterm i hi) (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.range_mono (Nat.succ_le_succ hr_le_n)
            · intro i _ _
              positivity
      _ = (p + (1 - p)) ^ n := by
            rw [add_pow]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = 1 := by simp
  have hmul := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (binEntropy p * n))
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero,
    mul_one, one_mul] at hmul
  exact hmul

private lemma sq_div_four_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 4 ≤ Real.exp x := by
  have h1 : x / 2 ≤ Real.exp (x / 2) := by
    have := Real.add_one_le_exp (x / 2)
    linarith
  have h2 : (x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 := by
    nlinarith
  have h3 : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  linarith

private lemma exists_two_mul_lt_rpow {β : ℝ} (hβ : 0 < β) :
    ∃ N : ℕ, ∀ n ≥ N, (2 * n : ℝ) < (2 : ℝ) ^ (β * n) := by
  have hc : 0 < β * Real.log 2 := mul_pos hβ (Real.log_pos (by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / (β * Real.log 2) ^ 2)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right N 1) hn)
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left N 1) hn)
  have hn_gt : 8 / (β * Real.log 2) ^ 2 < n := lt_of_lt_of_le hN hnN
  have hmul : 8 < (β * Real.log 2) ^ 2 * n := by
    have hc2 : 0 < (β * Real.log 2) ^ 2 := sq_pos_of_pos hc
    linarith [(div_lt_iff₀ hc2).mp hn_gt]
  have h2 : (2 * n : ℝ) < (β * Real.log 2 * n) ^ 2 / 4 := by
    nlinarith
  have hexp : (β * Real.log 2 * n) ^ 2 / 4 ≤ Real.exp (β * Real.log 2 * n) :=
    sq_div_four_le_exp (by positivity)
  have hrpow : (2 : ℝ) ^ (β * n) = Real.exp (β * Real.log 2 * n) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hrpow]
  exact lt_of_lt_of_le h2 hexp

private lemma exists_lt_rpow_of_lt {q α : ℝ} (hα0 : 0 < α) (hαq : α < q) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 1 - q + q * t < t ^ α := by
  let u : ℝ := (q - α) / (2 * α)
  have hu : 0 < u := div_pos (sub_pos.mpr hαq) (by positivity)
  let t : ℝ := Real.exp (-u)
  refine ⟨t, Real.exp_pos (-u), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu), ?_⟩
  have h1u : 0 < 1 + u := by linarith
  have hexp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have ht_le : t ≤ (1 + u)⁻¹ := by
    have : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
    rw [show t = Real.exp (-u) from rfl, this]
    exact inv_anti₀ h1u hexp
  have h1t : u / (1 + u) ≤ 1 - t := by
    have : 1 - (1 + u)⁻¹ = u / (1 + u) := by
      field_simp [h1u.ne']
      ring
    linarith
  have hqu : α * u < q * (u / (1 + u)) := by
    have hq_gt : α * (1 + u) < q := by
      have : α * (1 + u) = (α + q) / 2 := by
        dsimp [u]
        field_simp [hα0.ne']
        ring
      linarith
    have : α * u * (1 + u) < q * u := by nlinarith
    calc
      α * u < q * u / (1 + u) := (lt_div_iff₀ h1u).mpr this
      _ = q * (u / (1 + u)) := by ring
  have hq1t : α * u < q * (1 - t) := lt_of_lt_of_le hqu (mul_le_mul_of_nonneg_left h1t (by linarith))
  have hle_exp : 1 - q + q * t ≤ Real.exp (-q * (1 - t)) := by
    have := Real.add_one_le_exp (-q * (1 - t))
    linarith
  have hlt_exp : Real.exp (-q * (1 - t)) < Real.exp (-(α * u)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have htpow : t ^ α = Real.exp (-(α * u)) := by
    rw [show t = Real.exp (-u) from rfl, ← Real.exp_mul]
    congr 1
    ring
  rw [htpow]
  exact lt_of_le_of_lt hle_exp hlt_exp

private lemma exists_lt_rpow_of_gt {q γ : ℝ} (hq0 : 0 < q) (hqγ : q < γ) :
    ∃ t : ℝ, 1 < t ∧ 1 - q + q * t < t ^ γ := by
  have hγ0 : 0 < γ := hq0.trans hqγ
  let s : ℝ := (γ - q) / (2 * γ)
  have hs0 : 0 < s := div_pos (sub_pos.mpr hqγ) (by positivity)
  have hs1 : s < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  let t : ℝ := Real.exp s
  refine ⟨t, Real.one_lt_exp_iff.mpr hs0, ?_⟩
  have hexp : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have ht_le : t ≤ (1 - s)⁻¹ := by
    have hmul : (1 - s) * Real.exp s ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hexp (Real.exp_pos s).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      exact this
    rw [← one_div, le_div_iff₀ h1s]
    linarith
  have ht1 : t - 1 ≤ s / (1 - s) := by
    have : (1 - s)⁻¹ - 1 = s / (1 - s) := by
      field_simp [h1s.ne']
      ring
    linarith
  have hqs : q * (s / (1 - s)) < γ * s := by
    have hq_lt : q < γ * (1 - s) := by
      have : γ * (1 - s) = (γ + q) / 2 := by
        dsimp [s]
        field_simp [hγ0.ne']
        ring
      linarith
    have : q * s < γ * s * (1 - s) := by nlinarith
    rw [mul_div_assoc']
    exact (div_lt_iff₀ h1s).mpr this
  have hqt1 : q * (t - 1) < γ * s :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht1 hq0.le) hqs
  have hle_exp : 1 - q + q * t ≤ Real.exp (q * (t - 1)) := by
    have := Real.add_one_le_exp (q * (t - 1))
    linarith
  have hlt_exp : Real.exp (q * (t - 1)) < Real.exp (γ * s) :=
    Real.exp_lt_exp.mpr hqt1
  have htpow : t ^ γ = Real.exp (γ * s) := by
    rw [show t = Real.exp s from rfl, ← Real.exp_mul]
    congr 1
    ring
  rw [htpow]
  exact lt_of_le_of_lt hle_exp hlt_exp

/-! Section 2: Plotkin / Rankin bound for `α ≥ 1/2` -/

private def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i : Fin n, u i * v i

private lemma dot_comm {n : ℕ} (u v : Fin n → ℝ) : dot u v = dot v u := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma dot_self_pos {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < dot u u := by
  have hex : ∃ i : Fin n, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨i, hi⟩ := hex
  unfold dot
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (u j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma dot_sub_left {n : ℕ} (u v w : Fin n → ℝ) : dot (u - v) w = dot u w - dot v w := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

private lemma dot_sub_right {n : ℕ} (u v w : Fin n → ℝ) : dot u (v - w) = dot u v - dot u w := by
  rw [dot_comm, dot_sub_left, dot_comm, dot_comm w]

private lemma dot_smul_left {n : ℕ} (c : ℝ) (u v : Fin n → ℝ) : dot (c • u) v = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma dot_smul_right {n : ℕ} (c : ℝ) (u v : Fin n → ℝ) : dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

private lemma rankin_bound {n : ℕ} :
    ∀ (k : ℕ) (W : Submodule ℝ (Fin n → ℝ)), Module.finrank ℝ W = k →
      ∀ (S : Finset (Fin n → ℝ)),
        (∀ u ∈ S, u ∈ W) →
        (∀ u ∈ S, u ≠ 0) →
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → dot u v ≤ 0) →
        S.card ≤ 2 * k := by
  intro k
  induction k with
  | zero =>
    intro W hW S hSW hS0 _
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW
    have hSe : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have : u ∈ (⊥ : Submodule ℝ (Fin n → ℝ)) := hbot ▸ hSW u hu
      exact hS0 u hu ((Submodule.mem_bot ℝ).mp this)
    simp [hSe]
  | succ k ih =>
    intro W hW S hSW hS0 hSdot
    classical
    by_cases hSe : S = ∅
    · simp [hSe]
    obtain ⟨v₀, hv₀S⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
    have hv₀W : v₀ ∈ W := hSW v₀ hv₀S
    have hv₀0 : v₀ ≠ 0 := hS0 v₀ hv₀S
    have hv₀pos : 0 < dot v₀ v₀ := dot_self_pos hv₀0
    let φ : W →ₗ[ℝ] ℝ :=
      { toFun := fun x => dot x.1 v₀
        map_add' := fun x y => by
          unfold dot
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          simp only [Submodule.coe_add, Pi.add_apply]
          ring
        map_smul' := fun c x => by
          simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, smul_eq_mul]
          exact dot_smul_left c x.1 v₀ }
    have hφ_surj : LinearMap.range φ = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      refine ⟨(r / dot v₀ v₀) • ⟨v₀, hv₀W⟩, ?_⟩
      change dot ((r / dot v₀ v₀) • v₀) v₀ = r
      rw [dot_smul_left]
      field_simp [hv₀pos.ne']
    let W' : Submodule ℝ (Fin n → ℝ) := (LinearMap.ker φ).map W.subtype
    have hW'_rank : Module.finrank ℝ W' = k := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      rw [hφ_surj, finrank_top, Module.finrank_self, hW] at h1
      have h2 : Module.finrank ℝ W' = Module.finrank ℝ (LinearMap.ker φ) :=
        Submodule.finrank_map_subtype_eq W (LinearMap.ker φ)
      omega
    have hmemW' : ∀ x : Fin n → ℝ, x ∈ W' ↔ x ∈ W ∧ dot x v₀ = 0 := by
      intro x
      constructor
      · rintro ⟨⟨y, hyW⟩, hyK, rfl⟩
        exact ⟨hyW, hyK⟩
      · rintro ⟨hxW, hxdot⟩
        exact ⟨⟨x, hxW⟩, hxdot, rfl⟩
    let S' := S.erase v₀
    have hcardS : S.card = S'.card + 1 := (Finset.card_erase_add_one hv₀S).symm
    by_cases hneg : ∃ w ∈ S', ∃ c : ℝ, c < 0 ∧ w = c • v₀
    · obtain ⟨w, hwS', c, hc, rfl⟩ := hneg
      let S₂ := S'.erase (c • v₀)
      have hcardS' : S'.card = S₂.card + 1 := (Finset.card_erase_add_one hwS').symm
      have hS₂sub : S₂ ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hS₂W' : ∀ u ∈ S₂, u ∈ W' := by
        intro u hu
        rw [hmemW']
        have huS : u ∈ S := hS₂sub hu
        have hu_ne_v₀ : u ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
        have hu_ne_w : u ≠ c • v₀ := (Finset.mem_erase.mp hu).1
        have h1 : dot u v₀ ≤ 0 := hSdot u huS v₀ hv₀S hu_ne_v₀
        have h2 : c * dot u v₀ ≤ 0 := by
          rw [← dot_smul_right]
          exact hSdot u huS (c • v₀) (Finset.mem_of_mem_erase hwS') hu_ne_w
        have h3 : 0 ≤ dot u v₀ := by nlinarith
        exact ⟨hSW u huS, le_antisymm h1 h3⟩
      have hbound := ih W' hW'_rank S₂ hS₂W'
        (fun u hu => hS0 u (hS₂sub hu))
        (fun u hu v hv hne => hSdot u (hS₂sub hu) v (hS₂sub hv) hne)
      omega
    · push Not at hneg
      let π : (Fin n → ℝ) → (Fin n → ℝ) := fun u => u - (dot u v₀ / dot v₀ v₀) • v₀
      have hπW' : ∀ u ∈ S', π u ∈ W' := by
        intro u hu
        rw [hmemW']
        refine ⟨W.sub_mem (hSW u (Finset.mem_of_mem_erase hu)) (W.smul_mem _ hv₀W), ?_⟩
        dsimp [π]
        rw [dot_sub_left, dot_smul_left]
        field_simp [hv₀pos.ne']
        ring
      have hπ0 : ∀ u ∈ S', π u ≠ 0 := by
        intro u hu h0
        have huS : u ∈ S := Finset.mem_of_mem_erase hu
        have hu_ne_v₀ : u ≠ v₀ := (Finset.mem_erase.mp hu).1
        have hueq : u = (dot u v₀ / dot v₀ v₀) • v₀ := sub_eq_zero.mp h0
        have hdot_le : dot u v₀ ≤ 0 := hSdot u huS v₀ hv₀S hu_ne_v₀
        have hdot_ne : dot u v₀ ≠ 0 := by
          intro hzero
          rw [hzero, zero_div, zero_smul] at hueq
          exact hS0 u huS hueq
        have hlt : dot u v₀ / dot v₀ v₀ < 0 := div_neg_of_neg_of_pos (lt_of_le_of_ne hdot_le hdot_ne) hv₀pos
        exact hneg u hu (dot u v₀ / dot v₀ v₀) hlt hueq
      have hπdot : ∀ u ∈ S', ∀ w ∈ S', u ≠ w → dot (π u) (π w) ≤ 0 := by
        intro u hu w hw hne
        have huS : u ∈ S := Finset.mem_of_mem_erase hu
        have hwS : w ∈ S := Finset.mem_of_mem_erase hw
        have hu_ne : u ≠ v₀ := (Finset.mem_erase.mp hu).1
        have hw_ne : w ≠ v₀ := (Finset.mem_erase.mp hw).1
        have h1 : dot u w ≤ 0 := hSdot u huS w hwS hne
        have h2 : dot u v₀ ≤ 0 := hSdot u huS v₀ hv₀S hu_ne
        have h3 : dot w v₀ ≤ 0 := hSdot w hwS v₀ hv₀S hw_ne
        have hexpand : dot (π u) (π w) = dot u w - (dot u v₀ * dot w v₀) / dot v₀ v₀ := by
          dsimp [π]
          rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_smul_left, dot_smul_right,
            dot_smul_right, dot_smul_left, dot_comm v₀ w]
          field_simp [hv₀pos.ne']
          ring
        rw [hexpand]
        have hnonneg : 0 ≤ (dot u v₀ * dot w v₀) / dot v₀ v₀ :=
          div_nonneg (mul_nonneg_of_nonpos_of_nonpos h2 h3) hv₀pos.le
        linarith
      have hπinj : Set.InjOn π S' := by
        intro u hu w hw heq
        by_contra hne
        have hpos : 0 < dot (π u) (π u) := dot_self_pos (hπ0 u hu)
        have hle : dot (π u) (π w) ≤ 0 := hπdot u hu w hw hne
        rw [heq] at hpos
        rw [heq] at hle
        linarith
      let T := S'.image π
      have hTcard : T.card = S'.card := Finset.card_image_of_injOn hπinj
      have hTbound := ih W' hW'_rank T
        (by
          intro x hx
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
          exact hπW' u hu)
        (by
          intro x hx
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
          exact hπ0 u hu)
        (by
          intro x hx y hy hne
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
          exact hπdot u hu w hw (fun heq => hne (congrArg π heq)))
      omega

private lemma card_le_two_mul_of_half {n : ℕ} (hn : 0 < n) (A : Finset (Cube n))
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (1 / 2 : ℝ) * n ≤ (hammingDist x y : ℝ)) :
    A.card ≤ 2 * n := by
  classical
  let φ : Cube n → (Fin n → ℝ) := fun x i => if x i then 1 else -1
  have hφ_inj : Function.Injective φ := by
    intro x y h
    funext i
    have hi := congrFun h i
    dsimp [φ] at hi
    cases hx : x i <;> cases hy : y i <;> simp_all <;> norm_num at hi
  have hφ_dot : ∀ x y : Cube n, dot (φ x) (φ y) = (n : ℝ) - 2 * (hammingDist x y : ℝ) := by
    intro x y
    unfold dot hammingDist
    have hcard : ((Finset.univ.filter fun i : Fin n => x i ≠ y i).card : ℝ) =
        ∑ i : Fin n, if x i ≠ y i then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> norm_num
    rw [hcard, Finset.mul_sum]
    have hn_eq : (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
    rw [hn_eq, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [φ]
    cases x i <;> cases y i <;> norm_num
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) = n := by
    rw [finrank_top, Module.finrank_fin_fun]
  have hbound := rankin_bound n ⊤ htop (A.image φ)
    (fun _ _ => Submodule.mem_top)
    (by
      intro u hu h0
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      have hd := hφ_dot x x
      rw [hammingDist_self, Nat.cast_zero, mul_zero, sub_zero] at hd
      have : dot (φ x) (φ x) = 0 := by
        rw [h0]
        simp [dot]
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      linarith)
    (by
      intro u hu v hv hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      have hxy : x ≠ y := fun heq => hne (congrArg φ heq)
      have hd := hsep x hx y hy hxy
      rw [hφ_dot]
      linarith)
  rw [Finset.card_image_of_injective A hφ_inj] at hbound
  exact hbound

private lemma part2 :
    ∀ α β : ℝ, 1 / 2 ≤ α → α < 1 → 0 < β →
      ∃ N : ℕ, ∀ n ≥ N, ¬ ∃ A : Finset (Cube n), code α β A := by
  intro α β hα _ hβ
  obtain ⟨N, hN⟩ := exists_two_mul_lt_rpow hβ
  refine ⟨max N 1, fun n hn ⟨A, hcard, hsep⟩ => ?_⟩
  have hn1 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  have hsep' : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (1 / 2 : ℝ) * n ≤ (hammingDist x y : ℝ) := by
    intro x hx y hy hne
    exact le_trans (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg n)) (hsep x hx y hy hne)
  have hle : (A.card : ℝ) ≤ 2 * n := by exact_mod_cast card_le_two_mul_of_half hn1 A hsep'
  have hlt := hN n (le_trans (le_max_left N 1) hn)
  linarith

/-! Section 3: Kleitman isodiametric theorem and Part 3 -/

private def toSet {n : ℕ} (x : Cube n) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

private lemma toSet_injective {n : ℕ} : Function.Injective (@toSet n) := by
  intro x y h
  funext i
  have hi : i ∈ toSet x ↔ i ∈ toSet y := by rw [h]
  simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  cases hx : x i <;> cases hy : y i <;> simp_all

private lemma hammingDist_eq_symmDiff_card {n : ℕ} (x y : Cube n) :
    hammingDist x y = (symmDiff (toSet x) (toSet y)).card := by
  unfold hammingDist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, toSet]
  cases x i <;> cases y i <;> simp

private def IsDownSet {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ x ∈ F, ∀ y, y ⊆ x → y ∈ F

private def swapJK {n : ℕ} (j k : Fin n) (x : Finset (Fin n)) : Finset (Fin n) :=
  insert j (x.erase k)

private def IsLeftCompressed {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ x ∈ F, ∀ j k : Fin n, j < k → k ∈ x → j ∉ x → swapJK j k x ∈ F

private lemma isDownSet_of_erase {n : ℕ} {F : Finset (Finset (Fin n))}
    (h : ∀ x ∈ F, ∀ i ∈ x, x.erase i ∈ F) : IsDownSet F := by
  intro x hx y hyx
  have haux : ∀ m : ℕ, ∀ x ∈ F, ∀ y, y ⊆ x → (x \ y).card = m → y ∈ F := by
    intro m
    induction m with
    | zero =>
      intro x hx y hyx hcard
      have hs : x \ y = ∅ := Finset.card_eq_zero.mp hcard
      have hxy : x ⊆ y := Finset.sdiff_eq_empty_iff_subset.mp hs
      have : y = x := Finset.Subset.antisymm hyx hxy
      rwa [this]
    | succ m ih =>
      intro x hx y hyx hcard
      have hne : (x \ y).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      have hix : i ∈ x := (Finset.mem_sdiff.mp hi).1
      have hiy : i ∉ y := (Finset.mem_sdiff.mp hi).2
      have hx' : x.erase i ∈ F := h x hx i hix
      have hyx' : y ⊆ x.erase i := Finset.subset_erase.mpr ⟨hyx, hiy⟩
      have hdiff : x.erase i \ y = (x \ y).erase i := by
        ext a
        simp
        tauto
      have hcard' : (x.erase i \ y).card = m := by
        rw [hdiff, Finset.card_erase_of_mem hi, hcard]
        omega
      exact ih (x.erase i) hx' y hyx' hcard'
  exact haux (x \ y).card x hx y hyx rfl

private lemma exists_downSet_of_diam {n d : ℕ} (F : Finset (Finset (Fin n)))
    (hdiam : ∀ x ∈ F, ∀ y ∈ F, (symmDiff x y).card ≤ d) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ IsDownSet G ∧
      ∀ x ∈ G, ∀ y ∈ G, (symmDiff x y).card ≤ d := by
  classical
  have haux : ∀ w : ℕ, ∀ F : Finset (Finset (Fin n)),
      (∑ x ∈ F, x.card) = w →
      (∀ x ∈ F, ∀ y ∈ F, (symmDiff x y).card ≤ d) →
      ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ IsDownSet G ∧
        ∀ x ∈ G, ∀ y ∈ G, (symmDiff x y).card ≤ d := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro F hw hF
      by_cases hds : ∀ x ∈ F, ∀ i ∈ x, x.erase i ∈ F
      · exact ⟨F, rfl, isDownSet_of_erase hds, hF⟩
      · push Not at hds
        obtain ⟨x₀, hx₀F, i, hix₀, hx₀_not⟩ := hds
        let f : Finset (Fin n) → Finset (Fin n) :=
          fun x => if i ∈ x ∧ x.erase i ∉ F then x.erase i else x
        have hinj : Set.InjOn f F := by
          intro x hx y hy heq
          dsimp [f] at heq
          split_ifs at heq with h1 h2 h2
          · have : insert i (x.erase i) = insert i (y.erase i) := congrArg (insert i) heq
            rwa [Finset.insert_erase h1.1, Finset.insert_erase h2.1] at this
          · exact (h1.2 (heq ▸ hy)).elim
          · exact (h2.2 (heq.symm ▸ hx)).elim
          · exact heq
        let F' := F.image f
        have hcard : F'.card = F.card := Finset.card_image_of_injOn hinj
        have hweight : ∑ x ∈ F', x.card < w := by
          rw [← hw, Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
          apply Finset.sum_lt_sum
          · intro x _
            dsimp [f]
            split_ifs
            · exact Finset.card_erase_le
            · exact le_rfl
          · refine ⟨x₀, hx₀F, ?_⟩
            dsimp [f]
            rw [if_pos ⟨hix₀, hx₀_not⟩]
            exact Finset.card_erase_lt_of_mem hix₀
        have hF' : ∀ x' ∈ F', ∀ y' ∈ F', (symmDiff x' y').card ≤ d := by
          intro x' hx' y' hy'
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
          have hstep : ∀ a ∈ F, ∀ b ∈ F,
              i ∈ a → a.erase i ∉ F → ¬(i ∈ b ∧ b.erase i ∉ F) →
              (symmDiff (a.erase i) b).card ≤ d := by
            intro a ha b hb hia _ hnb
            by_cases hib : i ∈ b
            · have hb' : b.erase i ∈ F := by
                by_contra hc
                exact hnb ⟨hib, hc⟩
              have heq : symmDiff (a.erase i) b = symmDiff a (b.erase i) := by
                ext j
                by_cases hji : j = i
                · subst hji
                  simp [Finset.mem_symmDiff, hia, hib]
                · simp [Finset.mem_symmDiff, hji]
              rw [heq]
              exact hF a ha (b.erase i) hb'
            · have hsub : symmDiff (a.erase i) b ⊆ symmDiff a b := by
                intro j hj
                by_cases hji : j = i
                · subst hji
                  simp [Finset.mem_symmDiff, hib] at hj
                · simp only [Finset.mem_symmDiff, Finset.mem_erase, hji, ne_eq, not_false_eq_true,
                    true_and] at hj ⊢
                  exact hj
              exact (Finset.card_le_card hsub).trans (hF a ha b hb)
          dsimp [f]
          split_ifs with h1 h2 h2
          · have heq : symmDiff (x.erase i) (y.erase i) = symmDiff x y := by
              ext j
              by_cases hji : j = i
              · subst hji
                simp [Finset.mem_symmDiff, h1.1, h2.1]
              · simp [Finset.mem_symmDiff, hji]
            rw [heq]
            exact hF x hx y hy
          · exact hstep x hx y hy h1.1 h1.2 h2
          · rw [symmDiff_comm]
            exact hstep y hy x hx h2.1 h2.2 h1
          · exact hF x hx y hy
        obtain ⟨G, hGc, hGds, hGd⟩ := ih (∑ x ∈ F', x.card) hweight F' rfl hF'
        exact ⟨G, hGc.trans hcard, hGds, hGd⟩
  exact haux (∑ x ∈ F, x.card) F rfl hdiam

private lemma union_card_le_of_downSet_diam {n d : ℕ} {G : Finset (Finset (Fin n))}
    (hds : IsDownSet G) (hdiam : ∀ x ∈ G, ∀ y ∈ G, (symmDiff x y).card ≤ d) :
    ∀ x ∈ G, ∀ y ∈ G, (x ∪ y).card ≤ d := by
  intro x hx y hy
  have hy' : y \ x ∈ G := hds y hy (y \ x) Finset.sdiff_subset
  have heq : x ∪ y = symmDiff x (y \ x) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_sdiff]
    tauto
  rw [heq]
  exact hdiam x hx (y \ x) hy'

private lemma exists_leftCompressed_of_downSet {n d : ℕ} (G : Finset (Finset (Fin n)))
    (hds : IsDownSet G) (hunion : ∀ x ∈ G, ∀ y ∈ G, (x ∪ y).card ≤ d) :
    ∃ H : Finset (Finset (Fin n)), H.card = G.card ∧ IsDownSet H ∧ IsLeftCompressed H ∧
      ∀ x ∈ H, ∀ y ∈ H, (x ∪ y).card ≤ d := by
  classical
  let pot : Finset (Finset (Fin n)) → ℕ := fun F => ∑ x ∈ F, ∑ i ∈ x, (i : ℕ)
  have haux : ∀ w : ℕ, ∀ G : Finset (Finset (Fin n)),
      pot G = w → IsDownSet G → (∀ x ∈ G, ∀ y ∈ G, (x ∪ y).card ≤ d) →
      ∃ H : Finset (Finset (Fin n)), H.card = G.card ∧ IsDownSet H ∧ IsLeftCompressed H ∧
        ∀ x ∈ H, ∀ y ∈ H, (x ∪ y).card ≤ d := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro G hw hGds hGu
      by_cases hlc : IsLeftCompressed G
      · exact ⟨G, rfl, hGds, hlc, hGu⟩
      · unfold IsLeftCompressed at hlc
        push Not at hlc
        obtain ⟨x₀, hx₀G, j, k, hjk, hkx₀, hjx₀, hswap_not⟩ := hlc
        have hjk_ne : j ≠ k := ne_of_lt hjk
        let f : Finset (Fin n) → Finset (Fin n) :=
          fun x => if k ∈ x ∧ j ∉ x ∧ swapJK j k x ∉ G then swapJK j k x else x
        have hinj : Set.InjOn f G := by
          intro x hx y hy heq
          dsimp [f] at heq
          split_ifs at heq with h1 h2 h2
          · have h1e : x.erase k = y.erase k := by
              have := congrArg (fun s => Finset.erase s j) heq
              dsimp [swapJK] at this
              rwa [Finset.erase_insert (by simp [h1.2.1]),
                Finset.erase_insert (by simp [h2.2.1])] at this
            have := congrArg (insert k) h1e
            rwa [Finset.insert_erase h1.1, Finset.insert_erase h2.1] at this
          · exact (h1.2.2 (heq ▸ hy)).elim
          · exact (h2.2.2 (heq.symm ▸ hx)).elim
          · exact heq
        let G' := G.image f
        have hcard : G'.card = G.card := Finset.card_image_of_injOn hinj
        have hswap_pot : ∀ x : Finset (Fin n), k ∈ x → j ∉ x →
            ∑ i ∈ swapJK j k x, (i : ℕ) < ∑ i ∈ x, (i : ℕ) := by
          intro x hkx hjx
          have hjnot : j ∉ x.erase k := fun h => hjx (Finset.mem_of_mem_erase h)
          have h1 : ∑ i ∈ swapJK j k x, (i : ℕ) = (j : ℕ) + ∑ i ∈ x.erase k, (i : ℕ) :=
            Finset.sum_insert hjnot
          have h2 : ∑ i ∈ x, (i : ℕ) = (k : ℕ) + ∑ i ∈ x.erase k, (i : ℕ) :=
            (Finset.add_sum_erase x (fun i => (i : ℕ)) hkx).symm
          have hjk' : (j : ℕ) < (k : ℕ) := hjk
          omega
        have hpot : pot G' < w := by
          rw [← hw]
          dsimp [pot]
          rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
          apply Finset.sum_lt_sum
          · intro x _
            dsimp [f]
            split_ifs with h1
            · exact (hswap_pot x h1.1 h1.2.1).le
            · exact le_rfl
          · refine ⟨x₀, hx₀G, ?_⟩
            dsimp [f]
            rw [if_pos ⟨hkx₀, hjx₀, hswap_not⟩]
            exact hswap_pot x₀ hkx₀ hjx₀
        have hG'ds : IsDownSet G' := by
          intro x' hx' z hzx'
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
          dsimp [f] at hzx'
          split_ifs at hzx' with h1
          · by_cases hjz : j ∈ z
            · by_cases hzG : z ∈ G
              · refine Finset.mem_image.mpr ⟨z, hzG, ?_⟩
                dsimp [f]
                rw [if_neg (fun h => h.2.1 hjz)]
              · let w' := insert k (z.erase j)
                have hw'sub : w' ⊆ x := by
                  intro a ha
                  rcases Finset.mem_insert.mp ha with rfl | ha'
                  · exact h1.1
                  · have ha1 : a ∈ swapJK j k x := hzx' (Finset.mem_of_mem_erase ha')
                    have ha_ne : a ≠ j := (Finset.mem_erase.mp ha').1
                    have ha2 : a ∈ x.erase k := by
                      rcases Finset.mem_insert.mp ha1 with rfl | h
                      · exact (ha_ne rfl).elim
                      · exact h
                    exact Finset.mem_of_mem_erase ha2
                have hw'G : w' ∈ G := hGds x hx w' hw'sub
                have hkw' : k ∈ w' := Finset.mem_insert_self k _
                have hjw' : j ∉ w' := by
                  intro h
                  rcases Finset.mem_insert.mp h with heq | h'
                  · exact hjk_ne heq
                  · exact (Finset.mem_erase.mp h').1 rfl
                have hkz : k ∉ z := by
                  intro hkz
                  have := hzx' hkz
                  dsimp [swapJK] at this
                  rcases Finset.mem_insert.mp this with heq | h'
                  · exact hjk_ne heq.symm
                  · exact (Finset.mem_erase.mp h').1 rfl
                have hswap_w' : swapJK j k w' = z := by
                  ext a
                  simp only [swapJK, w', Finset.mem_insert, Finset.mem_erase]
                  by_cases haj : a = j
                  · subst haj
                    simp [hjz]
                  · by_cases hak : a = k
                    · subst hak
                      simp [hkz, hjk_ne.symm]
                    · simp [haj, hak]
                refine Finset.mem_image.mpr ⟨w', hw'G, ?_⟩
                dsimp [f]
                rw [if_pos ⟨hkw', hjw', hswap_w'.symm ▸ hzG⟩, hswap_w']
            · have hzsub : z ⊆ x.erase k := by
                intro a ha
                have ha1 := hzx' ha
                dsimp [swapJK] at ha1
                rcases Finset.mem_insert.mp ha1 with rfl | h
                · exact (hjz ha).elim
                · exact h
              have hzG : z ∈ G := hGds x hx z (hzsub.trans (Finset.erase_subset k x))
              have hkz : k ∉ z := fun h => (Finset.mem_erase.mp (hzsub h)).1 rfl
              refine Finset.mem_image.mpr ⟨z, hzG, ?_⟩
              dsimp [f]
              rw [if_neg (fun h => hkz h.1)]
          · have hzG : z ∈ G := hGds x hx z hzx'
            refine Finset.mem_image.mpr ⟨z, hzG, ?_⟩
            dsimp [f]
            rw [if_neg]
            rintro ⟨hkz, hjz, hsz⟩
            have hkx : k ∈ x := hzx' hkz
            by_cases hjx : j ∈ x
            · have hsub : swapJK j k z ⊆ x := by
                intro a ha
                rcases Finset.mem_insert.mp ha with rfl | ha'
                · exact hjx
                · exact hzx' (Finset.mem_of_mem_erase ha')
              exact hsz (hGds x hx _ hsub)
            · have hxswap : swapJK j k x ∈ G := by
                by_contra hns
                exact h1 ⟨hkx, hjx, hns⟩
              have hsub : swapJK j k z ⊆ swapJK j k x := by
                intro a ha
                rcases Finset.mem_insert.mp ha with haeq | ha'
                · rw [haeq]
                  exact Finset.mem_insert_self j _
                · exact Finset.mem_insert_of_mem
                    (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha').1,
                      hzx' (Finset.mem_of_mem_erase ha')⟩)
              exact hsz (hGds _ hxswap _ hsub)
        have hG'u : ∀ x' ∈ G', ∀ y' ∈ G', (x' ∪ y').card ≤ d := by
          intro x' hx' y' hy'
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
          have hcard_swap : ∀ s : Finset (Fin n), k ∈ s → j ∉ s →
              (insert j (s.erase k)).card = s.card := by
            intro s hks hjs
            have hjnot : j ∉ s.erase k := fun h => hjs (Finset.mem_of_mem_erase h)
            rw [Finset.card_insert_of_notMem hjnot, Finset.card_erase_of_mem hks]
            have := Finset.card_pos.mpr ⟨k, hks⟩
            omega
          have hstep : ∀ a ∈ G, ∀ b ∈ G,
              k ∈ a → j ∉ a → swapJK j k a ∉ G → ¬(k ∈ b ∧ j ∉ b ∧ swapJK j k b ∉ G) →
              (swapJK j k a ∪ b).card ≤ d := by
            intro a ha b hb hka hja _ hnb
            by_cases hjb : j ∈ b
            · have hsub : swapJK j k a ∪ b ⊆ a ∪ b := by
                intro i hi
                rcases Finset.mem_union.mp hi with hi1 | hi2
                · rcases Finset.mem_insert.mp hi1 with rfl | hi'
                  · exact Finset.mem_union_right a hjb
                  · exact Finset.mem_union_left b (Finset.mem_of_mem_erase hi')
                · exact Finset.mem_union_right a hi2
              exact (Finset.card_le_card hsub).trans (hGu a ha b hb)
            · by_cases hkb : k ∈ b
              · have hbs : swapJK j k b ∈ G := by
                  by_contra hc
                  exact hnb ⟨hkb, hjb, hc⟩
                have heq : swapJK j k a ∪ b = a ∪ swapJK j k b := by
                  ext i
                  simp only [swapJK, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                  by_cases hik : i = k
                  · subst hik
                    simp [hka, hkb]
                  · by_cases hij : i = j
                    · subst hij
                      simp
                    · simp [hik, hij]
                rw [heq]
                exact hGu a ha (swapJK j k b) hbs
              · have heq : swapJK j k a ∪ b = insert j ((a ∪ b).erase k) := by
                  ext i
                  simp only [swapJK, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                  by_cases hij : i = j
                  · subst hij
                    simp
                  · by_cases hik : i = k
                    · subst hik
                      simp [hkb, hij]
                    · simp [hij, hik]
                rw [heq, hcard_swap (a ∪ b) (Finset.mem_union_left b hka)
                  (by simp [hja, hjb])]
                exact hGu a ha b hb
          dsimp [f]
          split_ifs with h1 h2 h2
          · have heq : swapJK j k x ∪ swapJK j k y = insert j ((x ∪ y).erase k) := by
              ext i
              simp only [swapJK, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
              tauto
            rw [heq, hcard_swap (x ∪ y) (Finset.mem_union_left y h1.1)
              (by simp [h1.2.1, h2.2.1])]
            exact hGu x hx y hy
          · exact hstep x hx y hy h1.1 h1.2.1 h1.2.2 h2
          · rw [Finset.union_comm]
            exact hstep y hy x hx h2.1 h2.2.1 h2.2.2 h1
          · exact hGu x hx y hy
        obtain ⟨H, hHc, hHds, hHlc, hHu⟩ := ih (pot G') hpot G' rfl hG'ds hG'u
        exact ⟨H, hHc.trans hcard, hHds, hHlc, hHu⟩
  exact haux (pot G) G rfl hds hunion

private def kleitmanBound (n d : ℕ) : ℕ :=
  if d % 2 = 0 then ∑ i ∈ Finset.range (d / 2 + 1), n.choose i
  else 2 * ∑ i ∈ Finset.range (d / 2 + 1), (n - 1).choose i

private lemma sum_choose_pascal (m r : ℕ) :
    (∑ i ∈ Finset.range (r + 1), m.choose i) + (∑ i ∈ Finset.range r, m.choose i) =
    ∑ i ∈ Finset.range (r + 1), (m + 1).choose i := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := Finset.sum_range_succ (fun i => m.choose i) (r + 1)
    have h2 := Finset.sum_range_succ (fun i => m.choose i) r
    have h3 := Finset.sum_range_succ (fun i => (m + 1).choose i) (r + 1)
    have hpas : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) := Nat.choose_succ_succ m r
    omega

private lemma sum_choose_half_odd (r : ℕ) :
    ∑ i ∈ Finset.range (r + 1), (2 * r + 1).choose i = 2 ^ (2 * r) := by
  have h1 : 2 * ∑ i ∈ Finset.range (r + 1), (2 * r + 1).choose i =
      ∑ i ∈ Finset.range (2 * r + 2), (2 * r + 1).choose i := by
    have hsplit : ∑ i ∈ Finset.range (2 * r + 2), (2 * r + 1).choose i =
        (∑ i ∈ Finset.range (r + 1), (2 * r + 1).choose i) +
        (∑ i ∈ Finset.range (r + 1), (2 * r + 1).choose (r + 1 + i)) := by
      have : 2 * r + 2 = (r + 1) + (r + 1) := by omega
      rw [this, Finset.sum_range_add]
    have hsym : ∑ i ∈ Finset.range (r + 1), (2 * r + 1).choose (r + 1 + i) =
        ∑ i ∈ Finset.range (r + 1), (2 * r + 1).choose i := by
      rw [← Finset.sum_range_reflect (fun i => (2 * r + 1).choose i) (r + 1)]
      apply Finset.sum_congr rfl
      intro i hi
      have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : 2 * r + 1 - (r + 1 + i) = r - i := by omega
      rw [← Nat.choose_symm (by omega : r + 1 + i ≤ 2 * r + 1), hsub, Nat.add_sub_cancel]
    omega
  rw [Nat.sum_range_choose] at h1
  have hpow : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by ring
  omega

private lemma kleitmanBound_top (m : ℕ) : kleitmanBound (m + 1) m = 2 ^ m := by
  unfold kleitmanBound
  by_cases he : m % 2 = 0
  · rw [if_pos he]
    obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
    have : 2 * r / 2 = r := by omega
    rw [this]
    exact sum_choose_half_odd r
  · rw [if_neg he]
    obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
    have h1 : (2 * r + 1) / 2 = r := by omega
    have h2 : 2 * r + 1 + 1 - 1 = 2 * r + 1 := by omega
    rw [h1, h2, sum_choose_half_odd r]
    ring

private lemma kleitmanBound_step {m d : ℕ} (hd2 : 2 ≤ d) (hdm : d < m) :
    kleitmanBound m d + kleitmanBound m (d - 2) = kleitmanBound (m + 1) d := by
  unfold kleitmanBound
  have hmod : (d - 2) % 2 = d % 2 := by omega
  have hdiv : (d - 2) / 2 + 1 = d / 2 := by omega
  rw [hmod, hdiv]
  by_cases he : d % 2 = 0
  · rw [if_pos he, if_pos he, if_pos he]
    exact sum_choose_pascal m (d / 2)
  · rw [if_neg he, if_neg he, if_neg he]
    have hm1 : m - 1 + 1 = m := by omega
    have hm2 : m + 1 - 1 = m := by omega
    rw [hm2, ← mul_add]
    congr 1
    have := sum_choose_pascal (m - 1) (d / 2)
    rwa [hm1] at this

private lemma kleitman_compressed : ∀ (n d : ℕ) (H : Finset (Finset (Fin n))),
    d < n → IsDownSet H → IsLeftCompressed H →
    (∀ x ∈ H, ∀ y ∈ H, (x ∪ y).card ≤ d) →
    H.card ≤ kleitmanBound n d := by
  intro n
  induction n with
  | zero =>
    intro d _ hd
    omega
  | succ m ih =>
    intro d H hdn hds hlc hu
    classical
    by_cases hd0 : d = 0
    · subst hd0
      have hsub : H ⊆ {∅} := by
        intro x hx
        rw [Finset.mem_singleton]
        have := hu x hx x hx
        rw [Finset.union_idempotent] at this
        exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero this)
      calc
        H.card ≤ ({∅} : Finset (Finset (Fin (m + 1)))).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ = kleitmanBound (m + 1) 0 := by simp [kleitmanBound]
    by_cases hd1 : d = 1
    · subst hd1
      have hcard : H.card ≤ 2 := by
        by_contra hgt
        push Not at hgt
        have hpos : 2 ≤ (H.erase ∅).card := by
          have := Finset.card_erase_le (s := H) (a := ∅)
          by_cases h0 : (∅ : Finset (Fin (m + 1))) ∈ H
          · have := Finset.card_erase_add_one h0
            omega
          · rw [Finset.erase_eq_of_notMem h0]
            omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.erase ∅).card)
        have hxH : x ∈ H := Finset.mem_of_mem_erase hx
        have hyH : y ∈ H := Finset.mem_of_mem_erase hy
        have hxne : x ≠ ∅ := (Finset.mem_erase.mp hx).1
        have hyne : y ≠ ∅ := (Finset.mem_erase.mp hy).1
        have hxc : x.card = 1 := by
          have h1 : 1 ≤ x.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hxne)
          have h2 : x.card ≤ 1 := by simpa using hu x hxH x hxH
          omega
        have hyc : y.card = 1 := by
          have h1 : 1 ≤ y.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hyne)
          have h2 : y.card ≤ 1 := by simpa using hu y hyH y hyH
          omega
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hxc
        obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hyc
        have hab : a ≠ b := fun h => hxy (congrArg _ h)
        have hu2 : ({a} ∪ {b} : Finset (Fin (m + 1))).card = 2 := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hab)]
          simp
        have := hu {a} hxH {b} hyH
        omega
      have hkb : kleitmanBound (m + 1) 1 = 2 := by simp [kleitmanBound]
      omega
    by_cases hdm : d = m
    · subst d
      rw [kleitmanBound_top m]
      have hdisj : Disjoint H (H.image compl) := by
        rw [Finset.disjoint_left]
        intro x hx hxc
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxc
        have hu1 := hu y hy x hx
        rw [← hyx, Finset.union_compl] at hu1
        simp only [Finset.card_univ, Fintype.card_fin] at hu1
        omega
      have htot : H.card + (H.image compl).card ≤ (Finset.univ : Finset (Finset (Fin (m + 1)))).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      rw [Finset.card_image_of_injective H compl_injective, Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin] at htot
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    -- Main inductive case: 2 ≤ d and d < m
    have hd2 : 2 ≤ d := by omega
    have hdm_lt : d < m := by omega
    let last : Fin (m + 1) := Fin.last m
    let lift : Finset (Fin m) → Finset (Fin (m + 1)) := fun x => x.map Fin.castSuccEmb
    let H₀ : Finset (Finset (Fin m)) := Finset.univ.filter fun x => lift x ∈ H
    let H₁ : Finset (Finset (Fin m)) := Finset.univ.filter fun x => insert last (lift x) ∈ H
    have hnot_last : ∀ x : Finset (Fin m), last ∉ lift x := by
      intro x h
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      exact (Fin.castSucc_lt_last i).ne hi
    have hcard_split : H.card = H₀.card + H₁.card := by
      let H_no := H.filter fun s => last ∉ s
      let H_yes := H.filter fun s => last ∈ s
      have hsplit : H.card = H_no.card + H_yes.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext s
          simp only [H_no, H_yes, Finset.mem_union, Finset.mem_filter]
          tauto
        · rw [Finset.disjoint_left]
          intro s hs1 hs2
          exact (Finset.mem_filter.mp hs1).2 (Finset.mem_filter.mp hs2).2
      have h0eq : H₀.card = H_no.card := by
        apply Finset.card_bij (fun x _ => lift x)
        · intro x hx
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, hnot_last x⟩
        · intro x _ y _ heq
          exact Finset.map_injective Fin.castSuccEmb heq
        · intro s hs
          obtain ⟨hsH, hslast⟩ := Finset.mem_filter.mp hs
          let x : Finset (Fin m) := Finset.univ.filter fun i => i.castSucc ∈ s
          refine ⟨x, ?_, ?_⟩
          · have hlift : lift x = s := by
              ext a
              refine Fin.lastCases ?_ ?_ a
              · simp [lift, last, hnot_last, hslast]
              · intro i
                simp [lift, x]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift.symm ▸ hsH⟩
          · ext a
            refine Fin.lastCases ?_ ?_ a
            · simp [lift, last, hnot_last, hslast]
            · intro i
              simp [lift, x]
      have h1eq : H₁.card = H_yes.card := by
        apply Finset.card_bij (fun x _ => insert last (lift x))
        · intro x hx
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, Finset.mem_insert_self last _⟩
        · intro x _ y _ heq
          have h1 := congrArg (fun s => Finset.erase s last) heq
          rw [Finset.erase_insert (hnot_last x), Finset.erase_insert (hnot_last y)] at h1
          exact Finset.map_injective Fin.castSuccEmb h1
        · intro s hs
          obtain ⟨hsH, hslast⟩ := Finset.mem_filter.mp hs
          let x : Finset (Fin m) := Finset.univ.filter fun i => i.castSucc ∈ s
          have hlift : insert last (lift x) = s := by
            ext a
            refine Fin.lastCases ?_ ?_ a
            · simp [last, hslast]
            · intro i
              simp [lift, last, x, (Fin.castSucc_lt_last i).ne]
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift.symm ▸ hsH⟩, hlift⟩
      omega
    have hH₀_ds : IsDownSet H₀ := by
      intro x hx y hyx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hds _ hx.2 _ (Finset.map_subset_map.mpr hyx)⟩
    have hH₀_lc : IsLeftCompressed H₀ := by
      intro x hx j k hjk hkx hjx
      rw [Finset.mem_filter] at hx ⊢
      have hlift_swap : lift (swapJK j k x) = swapJK j.castSucc k.castSucc (lift x) := by
        ext a
        refine Fin.lastCases ?_ ?_ a
        · simp [lift, swapJK, last, hnot_last, (Fin.castSucc_lt_last j).ne.symm]
        · intro i
          simp [lift, swapJK]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hlift_swap]
      exact hlc _ hx.2 j.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hjk)
        (Finset.mem_map.mpr ⟨k, hkx, rfl⟩)
        (by
          intro h
          obtain ⟨i, hi, heq⟩ := Finset.mem_map.mp h
          exact hjx (Fin.castSucc_injective m heq ▸ hi))
    have hH₀_u : ∀ x ∈ H₀, ∀ y ∈ H₀, (x ∪ y).card ≤ d := by
      intro x hx y hy
      have hu1 := hu _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2
      have heq : lift x ∪ lift y = lift (x ∪ y) := by simp [lift, Finset.map_union]
      rw [heq, Finset.card_map] at hu1
      exact hu1
    have hH₁_ds : IsDownSet H₁ := by
      intro x hx y hyx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hds _ hx.2 _
        (Finset.insert_subset_insert last (Finset.map_subset_map.mpr hyx))⟩
    have hH₁_lc : IsLeftCompressed H₁ := by
      intro x hx j k hjk hkx hjx
      rw [Finset.mem_filter] at hx ⊢
      have hlift_swap : insert last (lift (swapJK j k x)) =
          swapJK j.castSucc k.castSucc (insert last (lift x)) := by
        ext a
        refine Fin.lastCases ?_ ?_ a
        · simp [swapJK, last, (Fin.castSucc_lt_last k).ne.symm]
        · intro i
          simp [lift, swapJK, last, (Fin.castSucc_lt_last i).ne]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hlift_swap]
      exact hlc _ hx.2 j.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hjk)
        (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨k, hkx, rfl⟩))
        (by
          intro h
          rcases Finset.mem_insert.mp h with heq | h'
          · exact (Fin.castSucc_lt_last j).ne heq
          · obtain ⟨i, hi, heq⟩ := Finset.mem_map.mp h'
            exact hjx (Fin.castSucc_injective m heq ▸ hi))
    have hH₁_u : ∀ x ∈ H₁, ∀ y ∈ H₁, (x ∪ y).card ≤ d - 2 := by
      intro x hx y hy
      have hxH := (Finset.mem_filter.mp hx).2
      have hyH := (Finset.mem_filter.mp hy).2
      have hle1 : (x ∪ y).card + 1 ≤ d := by
        have hu1 := hu _ hxH _ hyH
        have heq : insert last (lift x) ∪ insert last (lift y) = insert last (lift (x ∪ y)) := by
          ext a
          simp [lift, Finset.map_union]
        rw [heq, Finset.card_insert_of_notMem (hnot_last (x ∪ y)), Finset.card_map] at hu1
        exact hu1
      by_contra hgt
      have heq_d1 : (x ∪ y).card = d - 1 := by omega
      have hlt_m : (x ∪ y).card < (Finset.univ : Finset (Fin m)).card := by
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      have hex : ∃ j : Fin m, j ∉ x ∪ y := by
        by_contra hall
        push Not at hall
        have : Finset.univ ⊆ x ∪ y := fun j _ => hall j
        have := Finset.card_le_card this
        omega
      obtain ⟨j, hjxy⟩ := hex
      have hjx : j ∉ x := fun h => hjxy (Finset.mem_union_left y h)
      have hj_lift : j.castSucc ∉ insert last (lift x) := by
        intro h
        rcases Finset.mem_insert.mp h with heq | h'
        · exact (Fin.castSucc_lt_last j).ne heq
        · obtain ⟨i, hi, heq⟩ := Finset.mem_map.mp h'
          exact hjx (Fin.castSucc_injective m heq ▸ hi)
      have hsw : swapJK j.castSucc last (insert last (lift x)) ∈ H :=
        hlc _ hxH j.castSucc last (Fin.castSucc_lt_last j)
          (Finset.mem_insert_self last _) hj_lift
      have hsw_eq : swapJK j.castSucc last (insert last (lift x)) = insert j.castSucc (lift x) := by
        dsimp [swapJK]
        rw [Finset.erase_insert (hnot_last x)]
      rw [hsw_eq] at hsw
      have hu2 := hu _ hsw _ hyH
      have hunion_eq : insert j.castSucc (lift x) ∪ insert last (lift y) =
          insert j.castSucc (insert last (lift (x ∪ y))) := by
        dsimp [lift]
        rw [Finset.map_union]
        ext a
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      have hj_not_in : j.castSucc ∉ insert last (lift (x ∪ y)) := by
        intro h
        rcases Finset.mem_insert.mp h with heq | h'
        · exact (Fin.castSucc_lt_last j).ne heq
        · obtain ⟨i, hi, heq⟩ := Finset.mem_map.mp h'
          exact hjxy (Fin.castSucc_injective m heq ▸ hi)
      rw [hunion_eq, Finset.card_insert_of_notMem hj_not_in,
        Finset.card_insert_of_notMem (hnot_last (x ∪ y)), Finset.card_map] at hu2
      omega
    have h0b := ih d H₀ hdm_lt hH₀_ds hH₀_lc hH₀_u
    have h1b := ih (d - 2) H₁ (by omega) hH₁_ds hH₁_lc hH₁_u
    have hstep := kleitmanBound_step hd2 hdm_lt
    omega

private lemma kleitman_cube {n d : ℕ} (hdn : d < n) (A : Finset (Cube n))
    (hdiam : diameter A ≤ d) :
    A.card ≤ 2 * ∑ i ∈ Finset.range (d / 2 + 1), n.choose i := by
  classical
  let F : Finset (Finset (Fin n)) := A.image toSet
  have hFcard : F.card = A.card := Finset.card_image_of_injective A toSet_injective
  have hFdiam : ∀ x ∈ F, ∀ y ∈ F, (symmDiff x y).card ≤ d := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    rw [← hammingDist_eq_symmDiff_card]
    exact ((Finset.le_sup (f := fun z => hammingDist a z) hb).trans
      (Finset.le_sup (f := fun z => A.sup fun t => hammingDist z t) ha)).trans hdiam
  obtain ⟨G, hGc, hGds, hGd⟩ := exists_downSet_of_diam F hFdiam
  have hGu := union_card_le_of_downSet_diam hGds hGd
  obtain ⟨H, hHc, hHds, hHlc, hHu⟩ := exists_leftCompressed_of_downSet G hGds hGu
  have hkb := kleitman_compressed n d H hdn hHds hHlc hHu
  have hkb_le : kleitmanBound n d ≤ 2 * ∑ i ∈ Finset.range (d / 2 + 1), n.choose i := by
    unfold kleitmanBound
    split_ifs
    · omega
    · apply Nat.mul_le_mul_left
      apply Finset.sum_le_sum
      intro i _
      exact Nat.choose_le_choose i (Nat.sub_le n 1)
  omega

private lemma part3 :
    ∀ β δ : ℝ, 0 < β → β < 1 → 0 < δ → δ < 1 → binEntropy (δ / 2) < β →
      ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset (Cube n), (2 : ℝ) ^ (β * n) ≤ A.card →
        δ * n < (diameter A : ℝ) := by
  intro β δ _ _ hδ0 hδ1 hent
  have hgap : 0 < β - binEntropy (δ / 2) := sub_pos.mpr hent
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (β - binEntropy (δ / 2)))
  refine ⟨max N 1, fun n hn A hA => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_contra hle
  push Not at hle
  have hdn : diameter A < n := by
    have : (diameter A : ℝ) < n := hle.trans_lt (by nlinarith)
    exact_mod_cast this
  have hkleit := kleitman_cube hdn A le_rfl
  have hr_le : ((diameter A / 2 : ℕ) : ℝ) ≤ (δ / 2) * n := by
    have h2 : ((2 * (diameter A / 2) : ℕ) : ℝ) ≤ (diameter A : ℝ) := by
      exact_mod_cast Nat.mul_div_le (diameter A) 2
    push_cast at h2
    linarith
  have hsum := sum_choose_le_rpow_binEntropy n (diameter A / 2) (by linarith) (by linarith) hr_le
  have hcard_le : (A.card : ℝ) ≤ 2 * (2 : ℝ) ^ (binEntropy (δ / 2) * n) := by
    have h1 : (A.card : ℝ) ≤ 2 * ∑ i ∈ Finset.range (diameter A / 2 + 1), (n.choose i : ℝ) := by
      exact_mod_cast hkleit
    linarith
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left N 1) hn
  have h1lt : 1 < (β - binEntropy (δ / 2)) * n := by
    have := lt_of_lt_of_le hN hnN
    linarith [(div_lt_iff₀ hgap).mp this]
  have hexp_lt : 2 * (2 : ℝ) ^ (binEntropy (δ / 2) * n) < (2 : ℝ) ^ (β * n) := by
    have h2eq : 2 * (2 : ℝ) ^ (binEntropy (δ / 2) * n) = (2 : ℝ) ^ (1 + binEntropy (δ / 2) * n) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [h2eq]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
  linarith

/-! Section 4: Gilbert-Varshamov packing and Part 4 -/

private lemma binEntropy_lt_half_of_pow {k : ℕ} (hk : 2 ≤ k)
    (hineq : (k : ℝ) ^ (2 * k) < (2 : ℝ) ^ k * ((k - 1 : ℕ) : ℝ) ^ (2 * (k - 1))) :
    binEntropy (1 / (k : ℝ)) < 1 / 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hp0 : (0 : ℝ) < 1 / (k : ℝ) := div_pos one_pos hk_pos
  have hp1 : (1 / (k : ℝ)) < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast (by omega : 1 < k))
  have h1p : 1 - 1 / (k : ℝ) = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    field_simp [hk_pos.ne']
  have hpow_lt : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * k) <
      ((2 : ℝ) ^ (-binEntropy (1 / (k : ℝ)))) ^ (2 * k) := by
    rw [binEntropy_rpow_neg hp0 hp1]
    have hL : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * k) = 1 / (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : -(1 / 2 : ℝ) * (2 * k : ℕ) = -(k : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
    have hR : ((1 / (k : ℝ)) ^ (1 / (k : ℝ)) *
        (1 - 1 / (k : ℝ)) ^ (1 - 1 / (k : ℝ))) ^ (2 * k) =
        ((k - 1 : ℕ) : ℝ) ^ (2 * (k - 1)) / (k : ℝ) ^ (2 * k) := by
      rw [mul_pow, ← Real.rpow_natCast ((1 / (k : ℝ)) ^ _),
        ← Real.rpow_mul hp0.le,
        ← Real.rpow_natCast ((1 - 1 / (k : ℝ)) ^ _),
        ← Real.rpow_mul (sub_nonneg.mpr hp1.le)]
      have he1 : (1 / (k : ℝ)) * (2 * k : ℕ) = (2 : ℕ) := by
        push_cast
        field_simp [hk_pos.ne']
      have he2 : (1 - 1 / (k : ℝ)) * (2 * k : ℕ) = ((2 * (k - 1) : ℕ) : ℝ) := by
        rw [h1p]
        push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
        field_simp [hk_pos.ne']
      rw [he1, he2, h1p, Real.rpow_natCast, Real.rpow_natCast, div_pow, div_pow, one_pow]
      have hkp : (k : ℝ) ^ 2 * (k : ℝ) ^ (2 * (k - 1)) = (k : ℝ) ^ (2 * k) := by
        rw [← pow_add]
        congr 1
        omega
      field_simp [hk_pos.ne']
      rw [mul_comm, hkp]
      ring
    rw [hL, hR]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < (2 : ℝ) ^ (-binEntropy (1 / (k : ℝ))) := by
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (by positivity) hge (2 * k)
    linarith
  have hexp := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hlt
  linarith

private lemma card_ball_eq_sum_choose {n r : ℕ} (x : Cube n) :
    (Finset.univ.filter fun y : Cube n => hammingDist x y ≤ r).card =
    ∑ i ∈ Finset.range (r + 1), n.choose i := by
  classical
  have hbi : (Finset.univ.filter fun y : Cube n => hammingDist x y ≤ r).card =
      ∑ i ∈ Finset.range (r + 1), (Finset.univ.filter fun y : Cube n => hammingDist x y = i).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, ha, heq⟩ => heq ▸ ha⟩
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hyi hyj
      exact hij ((Finset.mem_filter.mp hyi).2.symm.trans (Finset.mem_filter.mp hyj).2)
  rw [hbi]
  apply Finset.sum_congr rfl
  intro i _
  have heq : (Finset.univ.filter fun y : Cube n => hammingDist x y = i).card =
      (Finset.powersetCard i (Finset.univ : Finset (Fin n))).card := by
    apply Finset.card_bij (fun y _ => Finset.univ.filter fun j => x j ≠ y j)
    · intro y hy
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩
    · intro y₁ _ y₂ _ heq
      funext j
      have hj : (x j ≠ y₁ j) ↔ (x j ≠ y₂ j) := by
        have := Finset.ext_iff.mp heq j
        simpa using this
      cases hx : x j <;> cases h1 : y₁ j <;> cases h2 : y₂ j <;> simp_all
    · intro s hs
      obtain ⟨_, hsc⟩ := Finset.mem_powersetCard.mp hs
      refine ⟨fun j => if j ∈ s then !(x j) else x j, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold hammingDist
        have : (Finset.univ.filter fun j : Fin n => x j ≠ if j ∈ s then !(x j) else x j) = s := by
          ext j
          by_cases hjs : j ∈ s
          · cases x j <;> simp [hjs]
          · simp [hjs]
        rw [this, hsc]
      · ext j
        by_cases hjs : j ∈ s
        · cases x j <;> simp [hjs]
        · simp [hjs]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma part4 :
    ∃ α β : ℝ, 0 < α ∧ α < 1 ∧ 0 < β ∧
      (∃ N : ℕ, ∀ n ≥ N, ∃ A : Finset (Cube n), code α β A) ∧
      (∃ N : ℕ, ∀ n ≥ N, ∀ B : Finset (Cube n), code α β B → 4 * α * n ≤ (diameter B : ℝ)) := by
  classical
  have h32 : binEntropy (1 / 32 : ℝ) < 1 / 2 := by
    have := binEntropy_lt_half_of_pow (k := 32) (by decide) (by norm_num)
    norm_num at this
    exact this
  have h64 : binEntropy (1 / 64 : ℝ) < 1 / 2 := by
    have := binEntropy_lt_half_of_pow (k := 64) (by decide) (by norm_num)
    norm_num at this
    exact this
  refine ⟨1 / 64, 1 / 2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨1, fun n hn => ?_⟩
    let P : Finset (Cube n) → Prop :=
      fun A => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (1 / 64 : ℝ) * n ≤ (hammingDist x y : ℝ)
    let S := Finset.univ.filter P
    obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image S Finset.card ⟨∅, by simp [S, P]⟩
    have hPA : P A := (Finset.mem_filter.mp hA).2
    refine ⟨A, ?_, hPA⟩
    let ball : Cube n → Finset (Cube n) :=
      fun x => Finset.univ.filter fun y => hammingDist x y ≤ n / 64
    have hcover : (Finset.univ : Finset (Cube n)) ⊆ A.biUnion ball := by
      intro z _
      by_contra hz
      have hfar : ∀ x ∈ A, (1 / 64 : ℝ) * n ≤ (hammingDist x z : ℝ) := by
        intro x hx
        by_contra hlt
        push Not at hlt
        have hnat : 64 * hammingDist x z < n := by
          have : (64 * hammingDist x z : ℝ) < n := by linarith
          exact_mod_cast this
        have hle : hammingDist x z ≤ n / 64 := by omega
        exact hz (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩)
      have hznot : z ∉ A := by
        intro hzA
        have h0 := hfar z hzA
        rw [hammingDist_self, Nat.cast_zero] at h0
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        linarith
      have hPins : P (insert z A) := by
        intro x hx y hy hne
        rcases Finset.mem_insert.mp hx with rfl | hxA <;>
          rcases Finset.mem_insert.mp hy with rfl | hyA
        · exact (hne rfl).elim
        · rw [hammingDist_comm]
          exact hfar y hyA
        · exact hfar x hxA
        · exact hPA x hxA y hyA hne
      have hle := hmax (insert z A) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPins⟩)
      rw [Finset.card_insert_of_notMem hznot] at hle
      omega
    have hball_le : ∀ x : Cube n, ((ball x).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * n) := by
      intro x
      dsimp [ball]
      rw [card_ball_eq_sum_choose, Nat.cast_sum]
      have hr : ((n / 64 : ℕ) : ℝ) ≤ (1 / 64 : ℝ) * n := by
        have h1 : ((64 * (n / 64) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 64
        push_cast at h1
        linarith
      have h1 := sum_choose_le_rpow_binEntropy n (n / 64) (by norm_num) (by norm_num) hr
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (mul_le_mul_of_nonneg_right h64.le (Nat.cast_nonneg n)))
    have htot : (2 : ℝ) ^ n ≤ (A.card : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * n) := by
      have h1 : (Finset.univ : Finset (Cube n)).card ≤ ∑ x ∈ A, (ball x).card :=
        (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      have h2 : ((Finset.univ : Finset (Cube n)).card : ℝ) ≤ ∑ x ∈ A, ((ball x).card : ℝ) := by
        exact_mod_cast h1
      have h3 : ((Finset.univ : Finset (Cube n)).card : ℝ) = (2 : ℝ) ^ n := by
        simp [Cube]
      rw [h3] at h2
      calc
        (2 : ℝ) ^ n ≤ ∑ x ∈ A, ((ball x).card : ℝ) := h2
        _ ≤ ∑ _x ∈ A, (2 : ℝ) ^ ((1 / 2 : ℝ) * n) := Finset.sum_le_sum fun x _ => hball_le x
        _ = (A.card : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * n) := by simp
    have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ ((1 / 2 : ℝ) * n) * (2 : ℝ) ^ ((1 / 2 : ℝ) * n) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast]
      congr 1
      ring
    rw [hsplit] at htot
    exact le_of_mul_le_mul_right htot (by positivity)
  · obtain ⟨N, hN⟩ := part3 (1 / 2) (1 / 16) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num; exact h32)
    refine ⟨N, fun n hn B hB => ?_⟩
    have hlt := hN n hn B hB.1
    linarith

/-! Section 5: Weighted random coding for Parts 1 and 5 -/

private def bitWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private def cubeWeight {n : ℕ} (p : ℝ) (x : Cube n) : ℝ := ∏ i : Fin n, bitWeight p (x i)

private lemma bitWeight_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) : 0 < bitWeight p b := by
  cases b <;> simp [bitWeight] <;> linarith

private lemma cubeWeight_pos {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : Cube n) :
    0 < cubeWeight p x :=
  Finset.prod_pos fun i _ => bitWeight_pos hp0 hp1 (x i)

private lemma sum_cubeWeight {n : ℕ} (p : ℝ) : ∑ x : Cube n, cubeWeight p x = 1 := by
  unfold cubeWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => bitWeight p b)]
  have h1 : (∑ b : Bool, bitWeight p b) = 1 := by
    rw [Fintype.sum_bool]
    simp [bitWeight]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1, one_pow]

private lemma sum_cubeWeight_pow_dist_const {n : ℕ} (p t : ℝ) (c : Bool) :
    ∑ x : Cube n, cubeWeight p x * t ^ hammingDist x (fun _ => c) =
    (if c then p + (1 - p) * t else (1 - p) + p * t) ^ n := by
  have hterm : ∀ x : Cube n,
      cubeWeight p x * t ^ hammingDist x (fun _ => c) =
      ∏ i : Fin n, (bitWeight p (x i) * if x i ≠ c then t else 1) := by
    intro x
    unfold cubeWeight hammingDist
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter (fun i : Fin n => x i ≠ c) (fun _ => t), Finset.prod_const]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => bitWeight p b * if b ≠ c then t else 1)]
  have h1 : (∑ b : Bool, bitWeight p b * if b ≠ c then t else 1) =
      if c then p + (1 - p) * t else (1 - p) + p * t := by
    rw [Fintype.sum_bool]
    cases c <;> simp [bitWeight] <;> ring
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]

private lemma sum_cubeWeight_pow_dist {n : ℕ} (p t : ℝ) :
    ∑ x : Cube n, ∑ y : Cube n, cubeWeight p x * cubeWeight p y * t ^ hammingDist x y =
    (1 - 2 * p * (1 - p) + 2 * p * (1 - p) * t) ^ n := by
  let e : (Cube n × Cube n) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun xy i => (xy.1 i, xy.2 i)
      invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hprod : ∑ x : Cube n, ∑ y : Cube n, cubeWeight p x * cubeWeight p y * t ^ hammingDist x y =
      ∑ z : Fin n → Bool × Bool,
        ∏ i : Fin n, (bitWeight p (z i).1 * bitWeight p (z i).2 *
          if (z i).1 ≠ (z i).2 then t else 1) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ ?_
    intro xy
    rcases xy with ⟨x, y⟩
    dsimp [e]
    unfold cubeWeight hammingDist
    have ht : t ^ (Finset.univ.filter fun i : Fin n => x i ≠ y i).card =
        ∏ i : Fin n, if x i ≠ y i then t else 1 := by
      rw [← Finset.prod_filter (fun i : Fin n => x i ≠ y i) (fun _ => t), Finset.prod_const]
    rw [ht, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [hprod]
  rw [← Fintype.prod_sum
    (fun (_ : Fin n) (ab : Bool × Bool) => bitWeight p ab.1 * bitWeight p ab.2 * if ab.1 ≠ ab.2 then t else 1)]
  have h1 : (∑ ab : Bool × Bool, bitWeight p ab.1 * bitWeight p ab.2 * if ab.1 ≠ ab.2 then t else 1) =
      1 - 2 * p * (1 - p) + 2 * p * (1 - p) * t := by
    rw [Fintype.sum_prod_type]
    simp [bitWeight]
    ring
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]

private def tupleWeight {n M : ℕ} (p : ℝ) (f : Fin M → Cube n) : ℝ :=
  ∏ j : Fin M, cubeWeight p (f j)

private lemma tupleWeight_pos {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : Fin M → Cube n) :
    0 < tupleWeight p f :=
  Finset.prod_pos fun j _ => cubeWeight_pos hp0 hp1 (f j)

private lemma sum_tupleWeight {n M : ℕ} (p : ℝ) :
    ∑ f : Fin M → Cube n, tupleWeight p f = 1 := by
  unfold tupleWeight
  rw [← Fintype.prod_sum (fun (_ : Fin M) (x : Cube n) => cubeWeight p x)]
  simp [sum_cubeWeight]

private lemma sum_tupleWeight_single {n M : ℕ} (p : ℝ) (j₀ : Fin M) (g : Cube n → ℝ) :
    ∑ f : Fin M → Cube n, tupleWeight p f * g (f j₀) =
    ∑ x : Cube n, cubeWeight p x * g x := by
  classical
  have hterm : ∀ f : Fin M → Cube n,
      tupleWeight p f * g (f j₀) =
      ∏ j : Fin M, (cubeWeight p (f j) * if j = j₀ then g (f j) else 1) := by
    intro f
    unfold tupleWeight
    rw [Finset.prod_mul_distrib]
    congr 1
    simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin M) (x : Cube n) => cubeWeight p x * if j = j₀ then g x else 1)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hrest : ∏ j ∈ Finset.univ.erase j₀,
      (∑ x : Cube n, cubeWeight p x * if j = j₀ then g x else 1) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    simp [hne, sum_cubeWeight]
  rw [hrest, mul_one]
  simp

private lemma sum_tupleWeight_pair {n M : ℕ} (p : ℝ) {j₁ j₂ : Fin M} (hne : j₁ ≠ j₂)
    (G : Cube n → Cube n → ℝ) :
    ∑ f : Fin M → Cube n, tupleWeight p f * G (f j₁) (f j₂) =
    ∑ x : Cube n, ∑ y : Cube n, cubeWeight p x * cubeWeight p y * G x y := by
  classical
  have hind : ∀ x y : Cube n,
      ∑ f : Fin M → Cube n,
        tupleWeight p f * ((if f j₁ = x then (1 : ℝ) else 0) * (if f j₂ = y then 1 else 0)) =
      cubeWeight p x * cubeWeight p y := by
    intro x y
    have hterm : ∀ f : Fin M → Cube n,
        tupleWeight p f * ((if f j₁ = x then (1 : ℝ) else 0) * (if f j₂ = y then 1 else 0)) =
        ∏ j : Fin M, (cubeWeight p (f j) *
          if j = j₁ then (if f j = x then (1 : ℝ) else 0)
          else if j = j₂ then (if f j = y then 1 else 0) else 1) := by
      intro f
      unfold tupleWeight
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase j₁) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
      have hrest : ∏ j ∈ (Finset.univ.erase j₁).erase j₂,
          (if j = j₁ then (if f j = x then (1 : ℝ) else 0)
           else if j = j₂ then (if f j = y then 1 else 0) else 1) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        have h1 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
        have h2 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
        simp [h1, h2]
      rw [hrest, mul_one, if_pos rfl, if_neg hne.symm, if_pos rfl]
    simp_rw [hterm]
    rw [← Fintype.prod_sum
      (fun (j : Fin M) (z : Cube n) => cubeWeight p z *
        if j = j₁ then (if z = x then (1 : ℝ) else 0)
        else if j = j₂ then (if z = y then 1 else 0) else 1)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase j₁) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
    have hrest : ∏ j ∈ (Finset.univ.erase j₁).erase j₂,
        (∑ z : Cube n, cubeWeight p z *
          if j = j₁ then (if z = x then (1 : ℝ) else 0)
          else if j = j₂ then (if z = y then 1 else 0) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have h1 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
      have h2 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
      simp [h1, h2, sum_cubeWeight]
    rw [hrest, mul_one]
    simp [hne.symm]
  have hrewrite : ∀ f : Fin M → Cube n,
      tupleWeight p f * G (f j₁) (f j₂) =
      ∑ x : Cube n, ∑ y : Cube n,
        G x y * (tupleWeight p f *
          ((if f j₁ = x then (1 : ℝ) else 0) * (if f j₂ = y then 1 else 0))) := by
    intro f
    simp [mul_comm]
  calc
    ∑ f : Fin M → Cube n, tupleWeight p f * G (f j₁) (f j₂)
        = ∑ f : Fin M → Cube n, ∑ x : Cube n, ∑ y : Cube n,
            G x y * (tupleWeight p f *
              ((if f j₁ = x then (1 : ℝ) else 0) * (if f j₂ = y then 1 else 0))) := by
          apply Finset.sum_congr rfl
          intro f _
          exact hrewrite f
    _ = ∑ x : Cube n, ∑ y : Cube n, G x y *
          ∑ f : Fin M → Cube n, tupleWeight p f *
            ((if f j₁ = x then (1 : ℝ) else 0) * (if f j₂ = y then 1 else 0)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
    _ = ∑ x : Cube n, ∑ y : Cube n, cubeWeight p x * cubeWeight p y * G x y := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          rw [hind x y]
          ring

private lemma pair_lower_tail {p α : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα0 : 0 < α) (hαq : α < 2 * p * (1 - p)) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ m : ℕ, ∑ x : Cube m, ∑ y : Cube m,
        cubeWeight p x * cubeWeight p y *
          (if (hammingDist x y : ℝ) < α * m then (1 : ℝ) else 0) ≤ c ^ m := by
  let q := 2 * p * (1 - p)
  obtain ⟨t, ht0, ht1, hlt⟩ := exists_lt_rpow_of_lt hα0 hαq
  let c := (1 - q + q * t) / t ^ α
  have hnum_pos : 0 < 1 - q + q * t := by
    have hq1 : q < 1 := by nlinarith
    have hq0 : 0 < q := by positivity
    nlinarith
  have hc0 : 0 < c := div_pos hnum_pos (Real.rpow_pos_of_pos ht0 α)
  have hc1 : c < 1 := (div_lt_one (Real.rpow_pos_of_pos ht0 α)).mpr hlt
  refine ⟨c, hc0, hc1, fun m => ?_⟩
  have hsum := sum_cubeWeight_pow_dist (n := m) p t
  have hle : ∑ x : Cube m, ∑ y : Cube m,
      cubeWeight p x * cubeWeight p y *
        (if (hammingDist x y : ℝ) < α * m then t ^ (α * m) else 0) ≤
      (1 - q + q * t) ^ m := by
    rw [← hsum]
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    have hw : 0 ≤ cubeWeight p x * cubeWeight p y :=
      mul_nonneg (cubeWeight_pos hp0 hp1 x).le (cubeWeight_pos hp0 hp1 y).le
    apply mul_le_mul_of_nonneg_left _ hw
    split_ifs with hd
    · rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hd.le
    · positivity
  have hfactor : ∑ x : Cube m, ∑ y : Cube m,
      cubeWeight p x * cubeWeight p y *
        (if (hammingDist x y : ℝ) < α * m then t ^ (α * m) else 0) =
      (∑ x : Cube m, ∑ y : Cube m,
        cubeWeight p x * cubeWeight p y *
          (if (hammingDist x y : ℝ) < α * m then (1 : ℝ) else 0)) * t ^ (α * m) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> ring
  rw [hfactor] at hle
  have htpow_pos : 0 < t ^ (α * m) := Real.rpow_pos_of_pos ht0 _
  have hcm : c ^ m = (1 - q + q * t) ^ m / t ^ (α * m) := by
    dsimp [c]
    rw [div_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht0.le]
  rw [hcm]
  exact (le_div_iff₀ htpow_pos).mpr hle

private lemma pair_upper_tail {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hqγ : 2 * p * (1 - p) < γ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ m : ℕ, ∑ x : Cube m, ∑ y : Cube m,
        cubeWeight p x * cubeWeight p y *
          (if γ * m ≤ (hammingDist x y : ℝ) then (1 : ℝ) else 0) ≤ c ^ m := by
  let q := 2 * p * (1 - p)
  have hq0 : 0 < q := by
    dsimp [q]
    have : 0 < 1 - p := sub_pos.mpr hp1
    positivity
  obtain ⟨t, ht1, hlt⟩ := exists_lt_rpow_of_gt hq0 hqγ
  have ht0 : 0 < t := zero_lt_one.trans ht1
  let c := (1 - q + q * t) / t ^ γ
  have hnum_pos : 0 < 1 - q + q * t := by nlinarith
  have hc0 : 0 < c := div_pos hnum_pos (Real.rpow_pos_of_pos ht0 γ)
  have hc1 : c < 1 := (div_lt_one (Real.rpow_pos_of_pos ht0 γ)).mpr hlt
  refine ⟨c, hc0, hc1, fun m => ?_⟩
  have hsum := sum_cubeWeight_pow_dist (n := m) p t
  have hle : ∑ x : Cube m, ∑ y : Cube m,
      cubeWeight p x * cubeWeight p y *
        (if γ * m ≤ (hammingDist x y : ℝ) then t ^ (γ * m) else 0) ≤
      (1 - q + q * t) ^ m := by
    rw [← hsum]
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    have hw : 0 ≤ cubeWeight p x * cubeWeight p y :=
      mul_nonneg (cubeWeight_pos hp0 hp1 x).le (cubeWeight_pos hp0 hp1 y).le
    apply mul_le_mul_of_nonneg_left _ hw
    split_ifs with hd
    · rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ht1.le hd
    · positivity
  have hfactor : ∑ x : Cube m, ∑ y : Cube m,
      cubeWeight p x * cubeWeight p y *
        (if γ * m ≤ (hammingDist x y : ℝ) then t ^ (γ * m) else 0) =
      (∑ x : Cube m, ∑ y : Cube m,
        cubeWeight p x * cubeWeight p y *
          (if γ * m ≤ (hammingDist x y : ℝ) then (1 : ℝ) else 0)) * t ^ (γ * m) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> ring
  rw [hfactor] at hle
  have htpow_pos : 0 < t ^ (γ * m) := Real.rpow_pos_of_pos ht0 _
  have hcm : c ^ m = (1 - q + q * t) ^ m / t ^ (γ * m) := by
    dsimp [c]
    rw [div_pow, ← Real.rpow_natCast (t ^ γ), ← Real.rpow_mul ht0.le]
  rw [hcm]
  exact (le_div_iff₀ htpow_pos).mpr hle

private lemma const_lower_tail {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) (c_bit : Bool) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ m : ℕ, ∑ x : Cube m,
        cubeWeight (1 / 2 : ℝ) x *
          (if (hammingDist x (fun _ => c_bit) : ℝ) < α * m then (1 : ℝ) else 0) ≤ c ^ m := by
  obtain ⟨t, ht0, ht1, hlt⟩ := exists_lt_rpow_of_lt hα0 hα
  let c := (1 / 2 + 1 / 2 * t) / t ^ α
  have hc0 : 0 < c := div_pos (by linarith) (Real.rpow_pos_of_pos ht0 α)
  have hc1 : c < 1 := (div_lt_one (Real.rpow_pos_of_pos ht0 α)).mpr (by linarith)
  refine ⟨c, hc0, hc1, fun m => ?_⟩
  have hsum := sum_cubeWeight_pow_dist_const (n := m) (1 / 2 : ℝ) t c_bit
  have hbase : (if c_bit then (1 / 2 : ℝ) + (1 - 1 / 2) * t else (1 - 1 / 2) + 1 / 2 * t) =
      1 / 2 + 1 / 2 * t := by
    cases c_bit <;> norm_num
  rw [hbase] at hsum
  have hle : ∑ x : Cube m,
      cubeWeight (1 / 2 : ℝ) x *
        (if (hammingDist x (fun _ => c_bit) : ℝ) < α * m then t ^ (α * m) else 0) ≤
      (1 / 2 + 1 / 2 * t) ^ m := by
    rw [← hsum]
    apply Finset.sum_le_sum
    intro x _
    have hw : 0 ≤ cubeWeight (1 / 2 : ℝ) x :=
      (cubeWeight_pos (by norm_num) (by norm_num) x).le
    apply mul_le_mul_of_nonneg_left _ hw
    split_ifs with hd
    · rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hd.le
    · positivity
  have hfactor : ∑ x : Cube m,
      cubeWeight (1 / 2 : ℝ) x *
        (if (hammingDist x (fun _ => c_bit) : ℝ) < α * m then t ^ (α * m) else 0) =
      (∑ x : Cube m,
        cubeWeight (1 / 2 : ℝ) x *
          (if (hammingDist x (fun _ => c_bit) : ℝ) < α * m then (1 : ℝ) else 0)) * t ^ (α * m) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> ring
  rw [hfactor] at hle
  have htpow_pos : 0 < t ^ (α * m) := Real.rpow_pos_of_pos ht0 _
  have hcm : c ^ m = (1 / 2 + 1 / 2 * t) ^ m / t ^ (α * m) := by
    dsimp [c]
    rw [div_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht0.le]
  rw [hcm]
  exact (le_div_iff₀ htpow_pos).mpr hle

private lemma exists_beta_rpow_mul_lt_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ β : ℝ, 0 < β ∧ (2 : ℝ) ^ (2 * β) * c < 1 := by
  let β := -Real.logb 2 c / 4
  have hlogc : Real.log c < 0 := Real.log_neg hc0 hc1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ0 : 0 < β := by
    dsimp [β]
    rw [Real.logb]
    have : Real.log c / Real.log 2 < 0 := div_neg_of_neg_of_pos hlogc hlog2
    linarith
  refine ⟨β, hβ0, ?_⟩
  have h2β : (2 : ℝ) ^ (2 * β) = c ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hc0]
    congr 1
    dsimp [β]
    rw [Real.logb]
    field_simp [hlog2.ne']
    ring
  rw [h2β]
  have hmul : c ^ (-(1 / 2 : ℝ)) * c = c ^ (1 / 2 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one c]
    rw [← Real.rpow_add hc0]
    congr 1
    ring
  rw [hmul]
  exact Real.rpow_lt_one hc0.le hc1 (by norm_num)

private lemma exists_good_tuple {n M : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (score : (Fin M → Cube n) → ℝ)
    (havg : ∑ f : Fin M → Cube n, tupleWeight p f * score f < 1) :
    ∃ f : Fin M → Cube n, score f < 1 := by
  by_contra h
  push Not at h
  have h1 : 1 ≤ ∑ f : Fin M → Cube n, tupleWeight p f * score f := by
    calc
      (1 : ℝ) = ∑ f : Fin M → Cube n, tupleWeight p f := (sum_tupleWeight p).symm
      _ = ∑ f : Fin M → Cube n, tupleWeight p f * 1 := by simp
      _ ≤ ∑ f : Fin M → Cube n, tupleWeight p f * score f := by
        apply Finset.sum_le_sum
        intro f _
        exact mul_le_mul_of_nonneg_left (h f) (tupleWeight_pos hp0 hp1 f).le
  linarith

private lemma part1 :
    ∀ α : ℝ, 0 < α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
      ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n ≥ N,
        ∃ A : Finset (Cube n), code α β A ∧ (diameter A : ℝ) < (α + ε) * n := by
  classical
  intro α hα0 hαhalf ε hε
  let ε' := min (ε / 2) ((1 / 2 - α) / 2)
  have hε'0 : 0 < ε' := lt_min (by linarith) (by linarith)
  have hε'_le1 : 2 * ε' ≤ ε := by
    have : ε' ≤ ε / 2 := min_le_left _ _
    linarith
  have hq_lt_half : α + ε' < 1 / 2 := by
    have : ε' ≤ (1 / 2 - α) / 2 := min_le_right _ _
    linarith
  let q := α + ε'
  have h12q : 0 < 1 - 2 * q := by linarith
  let p := (1 - Real.sqrt (1 - 2 * q)) / 2
  have hsqrt_lt : Real.sqrt (1 - 2 * q) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - 2 * q) := Real.sqrt_pos.mpr h12q
  have hp0 : 0 < p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  have h2p : 2 * p * (1 - p) = q := by
    dsimp [p]
    have hsq : Real.sqrt (1 - 2 * q) ^ 2 = 1 - 2 * q := Real.sq_sqrt h12q.le
    nlinarith
  obtain ⟨c₁, hc₁0, hc₁1, htail1⟩ :=
    pair_lower_tail hp0 hp1 hα0 (by rw [h2p]; dsimp [q]; linarith)
  obtain ⟨c₂, hc₂0, hc₂1, htail2⟩ :=
    pair_upper_tail (γ := α + 2 * ε') hp0 hp1 (by rw [h2p]; dsimp [q]; linarith)
  let c := max c₁ c₂
  have hc0 : 0 < c := lt_of_lt_of_le hc₁0 (le_max_left _ _)
  have hc1 : c < 1 := max_lt hc₁1 hc₂1
  obtain ⟨β, hβ0, hr_lt⟩ := exists_beta_rpow_mul_lt_one hc0 hc1
  let r := (2 : ℝ) ^ (2 * β) * c
  have hr0 : 0 ≤ r := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 8 by norm_num) hr_lt
  refine ⟨β, hβ0, max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let M : ℕ := Nat.ceil ((2 : ℝ) ^ (β * n))
  have hM_ge : (2 : ℝ) ^ (β * n) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le : (M : ℝ) ≤ 2 * (2 : ℝ) ^ (β * n) := by
    have h1 : (M : ℝ) < (2 : ℝ) ^ (β * n) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (β * n) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  let bad : Cube n → Cube n → ℝ :=
    fun x y => if (hammingDist x y : ℝ) < α * n ∨ (α + 2 * ε') * n ≤ (hammingDist x y : ℝ)
               then 1 else 0
  have hbad_sum : ∑ x : Cube n, ∑ y : Cube n, cubeWeight p x * cubeWeight p y * bad x y ≤
      2 * c ^ n := by
    have hpoint : ∀ x y : Cube n,
        bad x y ≤ (if (hammingDist x y : ℝ) < α * n then (1 : ℝ) else 0) +
          (if (α + 2 * ε') * n ≤ (hammingDist x y : ℝ) then 1 else 0) := by
      intro x y
      dsimp [bad]
      split_ifs <;> first | linarith | tauto
    have h1 : ∑ x : Cube n, ∑ y : Cube n, cubeWeight p x * cubeWeight p y * bad x y ≤
        (∑ x : Cube n, ∑ y : Cube n, cubeWeight p x * cubeWeight p y *
          (if (hammingDist x y : ℝ) < α * n then (1 : ℝ) else 0)) +
        (∑ x : Cube n, ∑ y : Cube n, cubeWeight p x * cubeWeight p y *
          (if (α + 2 * ε') * n ≤ (hammingDist x y : ℝ) then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro y _
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hpoint x y)
        (mul_nonneg (cubeWeight_pos hp0 hp1 x).le (cubeWeight_pos hp0 hp1 y).le)
    have ht1 := (htail1 n).trans (pow_le_pow_left₀ hc₁0.le (le_max_left c₁ c₂) n)
    have ht2 := (htail2 n).trans (pow_le_pow_left₀ hc₂0.le (le_max_right c₁ c₂) n)
    linarith
  let score : (Fin M → Cube n) → ℝ :=
    fun f => ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j, bad (f j) (f k)
  have havg : ∑ f : Fin M → Cube n, tupleWeight p f * score f < 1 := by
    have hexpand : ∑ f : Fin M → Cube n, tupleWeight p f * score f =
        ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j,
          ∑ x : Cube n, ∑ y : Cube n, cubeWeight p x * cubeWeight p y * bad x y := by
      dsimp [score]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      exact sum_tupleWeight_pair p hne bad
    rw [hexpand]
    have hsum_le : ∑ j : Fin M, ∑ _k ∈ Finset.univ.erase j,
        (∑ x : Cube n, ∑ y : Cube n, cubeWeight p x * cubeWeight p y * bad x y) ≤
        (M : ℝ) ^ 2 * (2 * c ^ n) := by
      calc
        ∑ j : Fin M, ∑ _k ∈ Finset.univ.erase j,
            (∑ x : Cube n, ∑ y : Cube n, cubeWeight p x * cubeWeight p y * bad x y)
            ≤ ∑ j : Fin M, ∑ _k ∈ Finset.univ.erase j, (2 * c ^ n) := by
              apply Finset.sum_le_sum
              intro j _
              apply Finset.sum_le_sum
              intro k _
              exact hbad_sum
        _ ≤ ∑ _j : Fin M, ∑ _k : Fin M, (2 * c ^ n) := by
              apply Finset.sum_le_sum
              intro j _
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
                (fun _ _ _ => by positivity)
        _ = (M : ℝ) ^ 2 * (2 * c ^ n) := by
              simp [sq, mul_assoc]
    have hM2 : (M : ℝ) ^ 2 * (2 * c ^ n) ≤ 8 * r ^ n := by
      have hrn : r ^ n = (2 : ℝ) ^ (2 * β * n) * c ^ n := by
        dsimp [r]
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (2 * β)),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq : (M : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ (2 * β * n) := by
        have h1 : (M : ℝ) ^ 2 ≤ (2 * (2 : ℝ) ^ (β * n)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
        have h2 : (2 * (2 : ℝ) ^ (β * n)) ^ 2 = 4 * (2 : ℝ) ^ (2 * β * n) := by
          rw [mul_pow, sq ((2 : ℝ) ^ (β * n)), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            show β * (n : ℝ) + β * (n : ℝ) = 2 * β * (n : ℝ) by ring]
          norm_num
        linarith
      rw [hrn]
      have hc_nn : 0 ≤ c ^ n := by positivity
      nlinarith
    have hrn_lt : r ^ n < 1 / 8 :=
      (pow_le_pow_of_le_one hr0 hr_lt.le (le_trans (le_max_left N₀ 1) hn)).trans_lt hN₀
    linarith
  obtain ⟨f, hf⟩ := exists_good_tuple hp0 hp1 score havg
  have hgood : ∀ j k : Fin M, j ≠ k →
      α * n ≤ (hammingDist (f j) (f k) : ℝ) ∧
      (hammingDist (f j) (f k) : ℝ) < (α + 2 * ε') * n := by
    intro j k hjk
    have hbad0 : bad (f j) (f k) < 1 := by
      have hterm_le : bad (f j) (f k) ≤ score f := by
        have h1 : bad (f j) (f k) ≤ ∑ k' ∈ Finset.univ.erase j, bad (f j) (f k') :=
          Finset.single_le_sum (f := fun k' => bad (f j) (f k'))
            (fun k' _ => by dsimp [bad]; split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)
        have h2 : (∑ k' ∈ Finset.univ.erase j, bad (f j) (f k')) ≤ score f :=
          Finset.single_le_sum (f := fun j' => ∑ k' ∈ Finset.univ.erase j', bad (f j') (f k'))
            (fun j' _ => Finset.sum_nonneg fun k' _ => by dsimp [bad]; split_ifs <;> norm_num)
            (Finset.mem_univ j)
        exact h1.trans h2
      linarith
    dsimp [bad] at hbad0
    by_contra hc
    rw [not_and_or, not_le, not_lt] at hc
    rw [if_pos hc] at hbad0
    linarith
  have hfinj : Function.Injective f := by
    intro j k heq
    by_contra hne
    have hd := (hgood j k hne).1
    rw [heq, hammingDist_self, Nat.cast_zero] at hd
    nlinarith
  let A := Finset.univ.image f
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    exact hM_ge
  · intro x hx y hy hne
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact (hgood j k (fun h => hne (congrArg f h))).1
  · have hbound : ∀ x ∈ A, ∀ y ∈ A, (hammingDist x y : ℝ) < (α + ε) * n := by
      intro x hx y hy
      by_cases hxy : x = y
      · subst hxy
        rw [hammingDist_self, Nat.cast_zero]
        nlinarith
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
        have h1 := (hgood j k (fun h => hxy (congrArg f h))).2
        nlinarith
    by_cases hAe : A = ∅
    · rw [hAe]
      simp only [diameter, Finset.sup_empty, bot_eq_zero', Nat.cast_zero]
      nlinarith
    · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
      obtain ⟨x, hx, hx_eq⟩ := Finset.exists_mem_eq_sup A hne (fun x => A.sup fun y => hammingDist x y)
      obtain ⟨y, hy, hy_eq⟩ := Finset.exists_mem_eq_sup A hne (fun y => hammingDist x y)
      have hdiam_eq : diameter A = hammingDist x y := by
        unfold diameter
        rw [hx_eq, hy_eq]
      rw [hdiam_eq]
      exact hbound x hx y hy

private lemma part5 :
    ∀ α : ℝ, 0 < α → α < 1 / 2 →
      ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n ≥ N,
        ∃ A : Finset (Cube n), code α β A ∧ diameter A = n := by
  classical
  intro α hα0 hαhalf
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨c₁, hc₁0, hc₁1, htail1⟩ :=
    pair_lower_tail hp0 hp1 hα0 (by norm_num; exact hαhalf)
  obtain ⟨c₂, hc₂0, hc₂1, htail_f⟩ := const_lower_tail hα0 hαhalf false
  obtain ⟨c₃, hc₃0, hc₃1, htail_t⟩ := const_lower_tail hα0 hαhalf true
  let c := max c₁ (max c₂ c₃)
  have hc0 : 0 < c := lt_of_lt_of_le hc₁0 (le_max_left _ _)
  have hc1 : c < 1 := max_lt hc₁1 (max_lt hc₂1 hc₃1)
  obtain ⟨β, hβ0, hr_lt⟩ := exists_beta_rpow_mul_lt_one hc0 hc1
  let r := (2 : ℝ) ^ (2 * β) * c
  have hr0 : 0 ≤ r := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 12 by norm_num) hr_lt
  refine ⟨β, hβ0, max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let M : ℕ := Nat.ceil ((2 : ℝ) ^ (β * n))
  have hM_ge : (2 : ℝ) ^ (β * n) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_pos : 1 ≤ M := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (β * n) := Real.one_le_rpow (by norm_num) (by positivity)
    exact_mod_cast (this.trans hM_ge)
  have hM_le : (M : ℝ) ≤ 2 * (2 : ℝ) ^ (β * n) := by
    have h1 : (M : ℝ) < (2 : ℝ) ^ (β * n) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (β * n) := Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  let bF : Cube n → ℝ := fun x => if (hammingDist x (fun _ => false) : ℝ) < α * n then 1 else 0
  let bT : Cube n → ℝ := fun x => if (hammingDist x (fun _ => true) : ℝ) < α * n then 1 else 0
  let bP : Cube n → Cube n → ℝ := fun x y => if (hammingDist x y : ℝ) < α * n then 1 else 0
  let score : (Fin M → Cube n) → ℝ := fun f =>
    (∑ j : Fin M, bF (f j)) + (∑ j : Fin M, bT (f j)) +
    (∑ j : Fin M, ∑ k ∈ Finset.univ.erase j, bP (f j) (f k))
  have havg : ∑ f : Fin M → Cube n, tupleWeight (1 / 2 : ℝ) f * score f < 1 := by
    have hsplit : ∑ f : Fin M → Cube n, tupleWeight (1 / 2 : ℝ) f * score f =
        (∑ j : Fin M, ∑ x : Cube n, cubeWeight (1 / 2 : ℝ) x * bF x) +
        (∑ j : Fin M, ∑ x : Cube n, cubeWeight (1 / 2 : ℝ) x * bT x) +
        (∑ j : Fin M, ∑ _k ∈ Finset.univ.erase j,
          ∑ x : Cube n, ∑ y : Cube n,
            cubeWeight (1 / 2 : ℝ) x * cubeWeight (1 / 2 : ℝ) y * bP x y) := by
      dsimp [score]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          exact sum_tupleWeight_single (1 / 2 : ℝ) j bF
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          exact sum_tupleWeight_single (1 / 2 : ℝ) j bT
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k hk
        exact sum_tupleWeight_pair (1 / 2 : ℝ) (Finset.mem_erase.mp hk).1.symm bP
    rw [hsplit]
    have h1 : (∑ _j : Fin M, ∑ x : Cube n, cubeWeight (1 / 2 : ℝ) x * bF x) ≤ (M : ℝ) * c ^ n := by
      calc
        _ ≤ ∑ _j : Fin M, c ^ n := Finset.sum_le_sum fun _ _ =>
              (htail_f n).trans (pow_le_pow_left₀ hc₂0.le ((le_max_left c₂ c₃).trans (le_max_right _ _)) n)
        _ = (M : ℝ) * c ^ n := by simp
    have h2 : (∑ _j : Fin M, ∑ x : Cube n, cubeWeight (1 / 2 : ℝ) x * bT x) ≤ (M : ℝ) * c ^ n := by
      calc
        _ ≤ ∑ _j : Fin M, c ^ n := Finset.sum_le_sum fun _ _ =>
              (htail_t n).trans (pow_le_pow_left₀ hc₃0.le ((le_max_right c₂ c₃).trans (le_max_right _ _)) n)
        _ = (M : ℝ) * c ^ n := by simp
    have h3 : (∑ j : Fin M, ∑ _k ∈ Finset.univ.erase j,
          ∑ x : Cube n, ∑ y : Cube n,
            cubeWeight (1 / 2 : ℝ) x * cubeWeight (1 / 2 : ℝ) y * bP x y) ≤ (M : ℝ) ^ 2 * c ^ n := by
      calc
        _ ≤ ∑ j : Fin M, ∑ _k ∈ Finset.univ.erase j, c ^ n := by
              apply Finset.sum_le_sum
              intro j _
              apply Finset.sum_le_sum
              intro k _
              exact (htail1 n).trans (pow_le_pow_left₀ hc₁0.le (le_max_left _ _) n)
        _ ≤ ∑ _j : Fin M, ∑ _k : Fin M, c ^ n := by
              apply Finset.sum_le_sum
              intro j _
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
                (fun _ _ _ => by positivity)
        _ = (M : ℝ) ^ 2 * c ^ n := by simp [sq, mul_assoc]
    have hM_le_M2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
      have h1M : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
      nlinarith
    have hbound : 3 * (M : ℝ) ^ 2 * c ^ n ≤ 12 * r ^ n := by
      have hrn : r ^ n = (2 : ℝ) ^ (2 * β * n) * c ^ n := by
        dsimp [r]
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (2 * β)),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq : (M : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ (2 * β * n) := by
        have h1' : (M : ℝ) ^ 2 ≤ (2 * (2 : ℝ) ^ (β * n)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
        have h2' : (2 * (2 : ℝ) ^ (β * n)) ^ 2 = 4 * (2 : ℝ) ^ (2 * β * n) := by
          rw [mul_pow, sq ((2 : ℝ) ^ (β * n)), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            show β * (n : ℝ) + β * (n : ℝ) = 2 * β * (n : ℝ) by ring]
          norm_num
        linarith
      rw [hrn]
      have hc_nn : 0 ≤ c ^ n := by positivity
      nlinarith
    have hrn_lt : r ^ n < 1 / 12 :=
      (pow_le_pow_of_le_one hr0 hr_lt.le (le_trans (le_max_left N₀ 1) hn)).trans_lt hN₀
    have hc_nn : 0 ≤ c ^ n := by positivity
    nlinarith
  obtain ⟨f, hf⟩ := exists_good_tuple hp0 hp1 score havg
  have hs1_nn : 0 ≤ ∑ j : Fin M, bF (f j) :=
    Finset.sum_nonneg fun j _ => by dsimp [bF]; split_ifs <;> norm_num
  have hs2_nn : 0 ≤ ∑ j : Fin M, bT (f j) :=
    Finset.sum_nonneg fun j _ => by dsimp [bT]; split_ifs <;> norm_num
  have hs3_nn : 0 ≤ ∑ j : Fin M, ∑ k ∈ Finset.univ.erase j, bP (f j) (f k) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by dsimp [bP]; split_ifs <;> norm_num
  have hgoodF : ∀ j : Fin M, α * n ≤ (hammingDist (f j) (fun _ => false) : ℝ) := by
    intro j
    have hlt : bF (f j) < 1 := by
      have h1 : bF (f j) ≤ ∑ j' : Fin M, bF (f j') :=
        Finset.single_le_sum (f := fun j' => bF (f j'))
          (fun j' _ => by dsimp [bF]; split_ifs <;> norm_num) (Finset.mem_univ j)
      dsimp [score] at hf
      linarith
    dsimp [bF] at hlt
    by_contra hc
    push Not at hc
    rw [if_pos hc] at hlt
    linarith
  have hgoodT : ∀ j : Fin M, α * n ≤ (hammingDist (f j) (fun _ => true) : ℝ) := by
    intro j
    have hlt : bT (f j) < 1 := by
      have h1 : bT (f j) ≤ ∑ j' : Fin M, bT (f j') :=
        Finset.single_le_sum (f := fun j' => bT (f j'))
          (fun j' _ => by dsimp [bT]; split_ifs <;> norm_num) (Finset.mem_univ j)
      dsimp [score] at hf
      linarith
    dsimp [bT] at hlt
    by_contra hc
    push Not at hc
    rw [if_pos hc] at hlt
    linarith
  have hgoodP : ∀ j k : Fin M, j ≠ k → α * n ≤ (hammingDist (f j) (f k) : ℝ) := by
    intro j k hjk
    have hlt : bP (f j) (f k) < 1 := by
      have h1 : bP (f j) (f k) ≤ ∑ k' ∈ Finset.univ.erase j, bP (f j) (f k') :=
        Finset.single_le_sum (f := fun k' => bP (f j) (f k'))
          (fun k' _ => by dsimp [bP]; split_ifs <;> norm_num)
          (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)
      have h2 : (∑ k' ∈ Finset.univ.erase j, bP (f j) (f k')) ≤
          ∑ j' : Fin M, ∑ k' ∈ Finset.univ.erase j', bP (f j') (f k') :=
        Finset.single_le_sum (f := fun j' => ∑ k' ∈ Finset.univ.erase j', bP (f j') (f k'))
          (fun j' _ => Finset.sum_nonneg fun k' _ => by dsimp [bP]; split_ifs <;> norm_num)
          (Finset.mem_univ j)
      dsimp [score] at hf
      linarith
    dsimp [bP] at hlt
    by_contra hc
    push Not at hc
    rw [if_pos hc] at hlt
    linarith
  have hfinj : Function.Injective f := by
    intro j k heq
    by_contra hne
    have hd := hgoodP j k hne
    rw [heq, hammingDist_self, Nat.cast_zero] at hd
    nlinarith
  let z0 : Cube n := fun _ => false
  let z1 : Cube n := fun _ => true
  let A : Finset (Cube n) := insert z0 (insert z1 (Finset.univ.image f))
  have hdist01 : hammingDist z0 z1 = n := by
    unfold hammingDist z0 z1
    simp
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · have hsub : Finset.univ.image f ⊆ A :=
      (Finset.subset_insert z1 _).trans (Finset.subset_insert z0 _)
    have hcard : M ≤ A.card := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at this
    exact hM_ge.trans (Nat.cast_le.mpr hcard)
  · intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact (hne rfl).elim
      · rcases Finset.mem_insert.mp hy1 with rfl | hy2
        · rw [hdist01]
          nlinarith
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy2
          rw [hammingDist_comm]
          exact hgoodF k
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · rcases Finset.mem_insert.mp hy with rfl | hy1
        · rw [hammingDist_comm, hdist01]
          nlinarith
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · exact (hne rfl).elim
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy2
            rw [hammingDist_comm]
            exact hgoodT k
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx2
        rcases Finset.mem_insert.mp hy with rfl | hy1
        · exact hgoodF j
        · rcases Finset.mem_insert.mp hy1 with rfl | hy2
          · exact hgoodT j
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy2
            exact hgoodP j k (fun h => hne (congrArg f h))
  · apply le_antisymm
    · unfold diameter
      apply Finset.sup_le
      intro x _
      apply Finset.sup_le
      intro y _
      exact (hammingDist_le_card_fintype (x := x) (y := y)).trans (by simp)
    · have hz0A : z0 ∈ A := Finset.mem_insert_self z0 _
      have hz1A : z1 ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self z1 _)
      calc
        n = hammingDist z0 z1 := hdist01.symm
        _ ≤ A.sup (fun y => hammingDist z0 y) := Finset.le_sup (f := fun y => hammingDist z0 y) hz1A
        _ ≤ diameter A := Finset.le_sup (f := fun x => A.sup fun y => hammingDist x y) hz0A

end OMA.P_mo_286594_c3

theorem OMA.solution : type_of% @OMA.S_mo_286594_c3.main :=
  ⟨OMA.P_mo_286594_c3.part1,
   OMA.P_mo_286594_c3.part2,
   OMA.P_mo_286594_c3.part3,
   OMA.P_mo_286594_c3.part4,
   OMA.P_mo_286594_c3.part5⟩
