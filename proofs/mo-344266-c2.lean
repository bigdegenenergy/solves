import OMAStatements.S_mo_344266_c2

open Filter Topology Finset
open OMA.S_mo_344266_c2

namespace OMA.P_mo_344266_c2

variable {𝕜 E₀ E₁ : Type*}
  [RCLike 𝕜] [NormedAddCommGroup E₀] [NormedAddCommGroup E₁]
  [NormedSpace 𝕜 E₀] [NormedSpace 𝕜 E₁]

private lemma cost_bdd (i : E₁ →L[𝕜] E₀) {t : ℝ} (ht : 0 ≤ t) (u : E₀) :
    BddBelow (Set.range fun v => ‖u - i v‖ + t * ‖v‖) :=
  ⟨0, by rintro _ ⟨v, rfl⟩; positivity⟩

private lemma k_le (i : E₁ →L[𝕜] E₀) {t : ℝ} (ht : 0 ≤ t) (u : E₀) (v : E₁) :
    kFunctional i t u ≤ ‖u - i v‖ + t * ‖v‖ :=
  ciInf_le (cost_bdd i ht u) v

private lemma scale_pos {θ : ℕ → ℝ} (hθ : StrictMono θ) (h₀ : θ 0 = 1) (n : ℕ) :
    0 < θ n := by
  have h := hθ.monotone (Nat.zero_le n)
  linarith

private lemma first_crossing {θ : ℕ → ℝ} (hθ : StrictMono θ) (h₀ : θ 0 = 1)
    (hTop : Tendsto θ atTop atTop) {B x : ℝ} (hB : ∀ j, θ (j + 1) / θ j ≤ B)
    (hx : 1 ≤ x) :
    ∃ n, x ≤ θ n ∧ θ n ≤ B * x := by
  have he : ∃ n, x ≤ θ n := ((tendsto_atTop.1 hTop x).exists)
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  have hB' : ∀ j, θ (j + 1) ≤ B * θ j :=
    fun j => (div_le_iff₀ (scale_pos hθ h₀ j)).mp (hB j)
  have hb : 1 ≤ B := by
    have h := hθ (show 0 < 0 + 1 by omega)
    have h' := hB' 0
    rw [h₀, mul_one] at h'
    linarith
  generalize hn : Nat.find he = n
  cases n with
  | zero =>
    rw [h₀]
    exact one_le_mul_of_one_le_of_one_le hb hx
  | succ j =>
    have hj : θ j < x := lt_of_not_ge (Nat.find_min he (by omega))
    exact (hB' j).trans (mul_le_mul_of_nonneg_left hj.le (by linarith))

private lemma rpow_slope {x y p : ℝ} (hx : 0 < x) (hxy : x < y) (hp : p ≤ 1) :
    ∃ z ∈ Set.Ioo x y, (y ^ p - x ^ p) / (y - x) = p * z ^ (p - 1) ∧
      y ^ (p - 1) ≤ z ^ (p - 1) := by
  have hc : ContinuousOn (fun z : ℝ => z ^ p) (Set.Icc x y) :=
    fun t ht => (Real.continuousAt_rpow_const t p
      (Or.inl (ne_of_gt (hx.trans_le ht.1)))).continuousWithinAt
  obtain ⟨z, hz, hd⟩ := exists_deriv_eq_slope (fun z : ℝ => z ^ p) hxy
    hc (fun t ht => (Real.hasDerivAt_rpow_const
      (Or.inl (ne_of_gt (hx.trans ht.1)))).differentiableAt.differentiableWithinAt)
  refine ⟨z, hz, ?_, Real.rpow_le_rpow_of_nonpos (hx.trans hz.1) hz.2.le (by linarith)⟩
  exact hd.symm.trans (Real.hasDerivAt_rpow_const
    (Or.inl (ne_of_gt (hx.trans hz.1)))).deriv

private lemma power_increment {x y B p : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y ≤ B * x) (hp : p ≤ 1) :
    ∃ z ∈ Set.Ioo x y, (y ^ p - x ^ p) = (y - x) * (p * z ^ (p - 1)) ∧
      x ^ (p - 1) ≤ B ^ (1 - p) * z ^ (p - 1) := by
  obtain ⟨z, hz, hd, hz'⟩ := rpow_slope hx hxy hp
  refine ⟨z, hz, ?_, ?_⟩
  · rw [mul_comm (y - x)]
    exact (div_eq_iff (sub_ne_zero.mpr hxy.ne')).mp hd
  · have h := Real.rpow_le_rpow_of_nonpos (hx.trans hxy) hy (sub_nonpos.mpr hp)
    have hb : 0 < B := pos_of_mul_pos_left ((hx.trans hxy).trans_le hy) hx.le
    rw [Real.mul_rpow hb.le hx.le] at h
    have hmul := mul_le_mul_of_nonneg_left (h.trans hz') (Real.rpow_nonneg hb.le (1 - p))
    rw [← mul_assoc, ← Real.rpow_add hb, show 1 - p + (p - 1) = 0 by ring,
      Real.rpow_zero, one_mul] at hmul
    exact hmul

-- Bound each weighted mesh increment by a difference of powers.
private lemma steps {θ : ℕ → ℝ} (hθ : StrictMono θ) (h₀ : θ 0 = 1)
    {B α : ℝ} (hB : ∀ j, θ (j + 1) / θ j ≤ B) (ha : 0 < α) (ha' : α < 1) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ j,
      (θ (j + 1) - θ j) * (θ j) ^ (-α - 1) ≤ A * ((θ j) ^ (-α) - (θ (j + 1)) ^ (-α)) ∧
      (θ (j + 1) - θ j) * (θ j) ^ (-α) ≤ D * ((θ (j + 1)) ^ (1 - α) - (θ j) ^ (1 - α)) := by
  have hpos := scale_pos hθ h₀
  have hxy : ∀ j, θ j < θ (j + 1) := fun j => hθ (Nat.lt_succ_self j)
  have hy : ∀ j, θ (j + 1) ≤ B * θ j := fun j => (div_le_iff₀ (hpos j)).mp (hB j)
  have hb : 0 < B := pos_of_mul_pos_left ((hpos 1).trans_le (hy 0)) (hpos 0).le
  refine ⟨B ^ (1 + α) / α, B ^ α / (1 - α), by positivity, by positivity, fun j => ?_⟩
  obtain ⟨z, _, hz, hz'⟩ := power_increment (hpos j) (hxy j) (hy j) (p := -α) (by linarith)
  obtain ⟨w, _, hw, hw'⟩ := power_increment (hpos j) (hxy j) (hy j) (p := 1 - α) (by linarith)
  have hz'' := mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr (hxy j).le)
  rw [show 1 - -α = 1 + α by ring] at hz''
  rw [show 1 - (1 - α) = α by ring, show 1 - α - 1 = -α by ring] at hw'
  rw [show 1 - α - 1 = -α by ring] at hw
  have hw'' := mul_le_mul_of_nonneg_left hw' (sub_nonneg.mpr (hxy j).le)
  constructor
  · apply hz''.trans_eq
    have he : (θ j) ^ (-α) - (θ (j + 1)) ^ (-α) =
        (θ (j + 1) - θ j) * (α * z ^ (-α - 1)) := by linarith only [hz]
    rw [he]
    field_simp
  · apply hw''.trans_eq
    rw [hw]
    field_simp [ne_of_gt (sub_pos.mpr ha')]

private lemma sum_norm_sub {E : Type*} [NormedAddCommGroup E]
    (v : ℕ → E) (F : ℕ → ℝ) (h : ∀ j, ‖v j‖ ≤ F (j + 1) - F j)
    {m n : ℕ} (hmn : m ≤ n) :
    ‖(∑ j ∈ range n, v j) - ∑ j ∈ range m, v j‖ ≤ F n - F m := by
  rw [← Finset.sum_Ico_eq_sub _ hmn]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h j).trans_eq ?_)
  rw [Finset.sum_Ico_eq_sub _ hmn, Finset.sum_range_sub, Finset.sum_range_sub]
  ring

private lemma norm_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : ℝ) (hx : 0 ≤ x) (v : E) : ‖(algebraMap ℝ 𝕜 x) • v‖ = x * ‖v‖ := by
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hx]

private lemma decomposition_estimates (i : E₁ →L[𝕜] E₀) {θ : ℕ → ℝ} (hθ : StrictMono θ)
    (h₀ : θ 0 = 1) {α A D M : ℝ} (_hA : 0 ≤ A) (hD : 0 ≤ D)
    (hstep : ∀ j,
      (θ (j + 1) - θ j) * (θ j) ^ (-α - 1) ≤ A * ((θ j) ^ (-α) - (θ (j + 1)) ^ (-α)) ∧
      (θ (j + 1) - θ j) * (θ j) ^ (-α) ≤ D * ((θ (j + 1)) ^ (1 - α) - (θ j) ^ (1 - α)))
    (hM : 0 ≤ M) (v : ℕ → E₁) (hv : ∀ j, ‖i (v j)‖ ≤ M * (θ j) ^ (-α - 1) ∧
      ‖v j‖ ≤ M * (θ j) ^ (-α)) :
    let w := fun j => (algebraMap ℝ 𝕜 (θ (j + 1) - θ j)) • v j
    (∀ j, ‖i (w j)‖ ≤ M * A * (θ j) ^ (-α) - M * A * (θ (j + 1)) ^ (-α)) ∧
    ∀ n, ‖∑ j ∈ range n, w j‖ ≤ M * D * (θ n) ^ (1 - α) := by
  intro w
  have hp : ∀ j, 0 ≤ θ (j + 1) - θ j := fun j => sub_nonneg.mpr (hθ.monotone (Nat.le_succ j))
  have hi : ∀ j, ‖w j‖ ≤ M * D * (θ (j + 1)) ^ (1 - α) - M * D * (θ j) ^ (1 - α) := by
    intro j
    dsimp [w]
    rw [norm_scaled _ (hp j)]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (hv j).2 (hp j)
      _ = M * ((θ (j + 1) - θ j) * (θ j) ^ (-α)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hstep j).2 hM
      _ = _ := by ring
  constructor
  · intro j
    dsimp [w]
    rw [map_smul, norm_scaled _ (hp j)]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (hv j).1 (hp j)
      _ = M * ((θ (j + 1) - θ j) * (θ j) ^ (-α - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hstep j).1 hM
      _ = _ := by ring
  · intro n
    have hs := sum_norm_sub w (fun j => M * D * (θ j) ^ (1 - α)) hi (Nat.zero_le n)
    simp only [range_zero, sum_empty, sub_zero] at hs
    exact hs.trans (sub_le_self _ (by positivity))

-- Split each decomposition at the first scale above the inverse K parameter.
private lemma forward (i : E₁ →L[𝕜] E₀) {θ : ℕ → ℝ} (hθ : StrictMono θ)
    (h₀ : θ 0 = 1) (hTop : Tendsto θ atTop atTop)
    {B α : ℝ} (hB : ∀ j, θ (j + 1) / θ j ≤ B) (ha : 0 < α) (ha' : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E₀) (M : ℝ), M ∈ admissibleBounds i θ α u →
      interpolationNorm i α u ≤ ENNReal.ofReal (C * M) := by
  obtain ⟨A, D, hA, hD, hs⟩ := steps hθ h₀ hB ha ha'
  have hpos := scale_pos hθ h₀
  have hb : 0 < B := by
    have h := (div_le_iff₀ (hpos 0)).mp (hB 0)
    exact pos_of_mul_pos_left ((hpos 1).trans_le h) (hpos 0).le
  refine ⟨A + D * B ^ (1 - α), by positivity, ?_⟩
  intro u M hM
  rcases hM with ⟨hM, v, hlim, hv⟩
  let w := fun j => (algebraMap ℝ 𝕜 (θ (j + 1) - θ j)) • v j
  obtain ⟨hw, hw₁⟩ := decomposition_estimates i hθ h₀ hA.le hD.le hs hM v hv
  have hw₀ (n : ℕ) : ‖u - i (∑ j ∈ range n, w j)‖ ≤ M * A * (θ n) ^ (-α) := by
    let s := fun n => ∑ j ∈ range n, i (w j)
    have hlim' : Tendsto s atTop (𝓝 u) := by
      simpa only [s, w, map_smul] using hlim
    have hle (m : ℕ) (hm : n ≤ m) : ‖s m - s n‖ ≤ M * A * (θ n) ^ (-α) :=
      (sum_norm_sub (fun j => i (w j)) (fun j => -(M * A * (θ j) ^ (-α)))
        (fun j => by rw [neg_sub_neg]; exact hw j) hm).trans (by
          have h : 0 ≤ M * A * (θ m) ^ (-α) :=
            mul_nonneg (mul_nonneg hM hA.le) (Real.rpow_nonneg (hpos m).le _)
          linarith)
    simpa only [s, map_sum] using
      le_of_tendsto ((hlim'.sub tendsto_const_nhds).norm)
        ((eventually_ge_atTop n).mono fun m hm => hle m hm)
  unfold interpolationNorm
  apply iSup_le
  intro t
  have ht : 0 < t.val := t.property
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (Real.rpow_pos_of_pos ht _)).mpr
  by_cases ht₁ : t.val ≤ 1
  · obtain ⟨n, hn, hn'⟩ := first_crossing hθ h₀ hTop hB (x := t.val⁻¹)
      (by rwa [one_le_inv₀ ht])
    have htail := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr ht) hn (neg_nonpos.mpr ha.le)
    rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv] at htail
    have hhead := Real.rpow_le_rpow (hpos n).le hn' (sub_nonneg.mpr ha'.le)
    rw [Real.mul_rpow hb.le (inv_nonneg.mpr ht.le), Real.inv_rpow ht.le,
      ← Real.rpow_neg ht.le, neg_sub] at hhead
    have ht_mul : t.val * t.val ^ (α - 1) = t.val ^ α := by
      calc
        _ = t.val ^ (1 : ℝ) * t.val ^ (α - 1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add ht, show 1 + (α - 1) = α by ring]
    calc
      kFunctional i t.val u ≤ _ := k_le i ht.le u (∑ j ∈ range n, w j)
      _ ≤ M * A * (θ n) ^ (-α) + t.val * (M * D * (θ n) ^ (1 - α)) :=
        add_le_add (hw₀ n) (mul_le_mul_of_nonneg_left (hw₁ n) ht.le)
      _ ≤ M * A * t.val ^ α + t.val * (M * D * (B ^ (1 - α) * t.val ^ (α - 1))) :=
        add_le_add (mul_le_mul_of_nonneg_left htail (by positivity))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhead (by positivity)) ht.le)
      _ = _ := by
        linear_combination M * D * B ^ (1 - α) * ht_mul
  · have htail := hw₀ 0
    simp only [range_zero, sum_empty, map_zero, sub_zero, h₀, Real.one_rpow, mul_one] at htail
    have ht_pow : 1 ≤ t.val ^ α := Real.one_le_rpow (le_of_not_ge ht₁) ha.le
    have hMA : 0 ≤ M * A := by positivity
    calc
      kFunctional i t.val u ≤ ‖u‖ := by simpa using k_le i ht.le u 0
      _ ≤ M * A := htail
      _ ≤ M * A * t.val ^ α := le_mul_of_one_le_right hMA ht_pow
      _ ≤ _ := by
        have he : 0 ≤ M * D * B ^ (1 - α) * t.val ^ α := by positivity
        nlinarith only [he]

-- Select a coarser mesh with successive scales separated by at least a factor of two.
private lemma block_indices {θ : ℕ → ℝ} (hθ : StrictMono θ) (h₀ : θ 0 = 1)
    (hTop : Tendsto θ atTop atTop) {B : ℝ} (hB : ∀ j, θ (j + 1) / θ j ≤ B) :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ n : ℕ → ℕ, n 0 = 0 ∧ StrictMono n ∧
      ∀ k, 2 * θ (n k) ≤ θ (n (k + 1)) ∧ θ (n (k + 1)) ≤ H * θ (n k) := by
  have hb : 1 ≤ B := by
    have h := (div_le_iff₀ (scale_pos hθ h₀ 0)).mp (hB 0)
    have h' := hθ (Nat.zero_lt_succ 0)
    rw [h₀, mul_one] at h
    linarith
  let q : ℝ := 2 * B
  have hq : 1 ≤ q := by dsimp [q]; linarith
  have he (k : ℕ) : ∃ j, q ^ k ≤ θ j ∧ θ j ≤ B * q ^ k ∧ (k = 0 → j = 0) := by
    by_cases hk : k = 0
    · subst k
      exact ⟨0, by simp [h₀], by simpa [h₀] using hb, fun _ => rfl⟩
    · obtain ⟨j, hj, hj'⟩ := first_crossing hθ h₀ hTop hB (one_le_pow₀ hq)
      exact ⟨j, hj, hj', fun h => (hk h).elim⟩
  choose n hn hn' hn₀ using he
  have hl (k : ℕ) : 2 * θ (n k) ≤ θ (n (k + 1)) := by
    calc
      _ ≤ 2 * (B * q ^ k) := by gcongr; exact hn' k
      _ = q ^ (k + 1) := by rw [pow_succ]; dsimp [q]; ring
      _ ≤ _ := hn _
  refine ⟨B * q, one_le_mul_of_one_le_of_one_le hb hq, n, hn₀ 0 rfl, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro k
    apply hθ.lt_iff_lt.mp
    have h := scale_pos hθ h₀ (n k)
    linarith [hl k]
  · intro k
    refine ⟨hl k, (hn' _).trans ?_⟩
    rw [pow_succ, mul_comm (q ^ k) q, ← mul_assoc]
    calc
      B * q * q ^ k ≤ B * q * θ (n k) := mul_le_mul_of_nonneg_left (hn k) (by positivity)

private lemma approximate (i : E₁ →L[𝕜] E₀) {α : ℝ} (u : E₀)
    (hu : interpolationNorm i α u < ⊤) {L x : ℝ}
    (hL : (interpolationNorm i α u).toReal < L) (hx : 0 < x) :
    ∃ a : E₁, ‖u - i a‖ ≤ L * x ^ (-α) ∧ ‖a‖ ≤ L * x ^ (1 - α) := by
  have hL₀ : 0 < L := ENNReal.toReal_nonneg.trans_lt hL
  have ht := inv_pos.mpr hx
  have hi : ENNReal.ofReal (kFunctional i x⁻¹ u / x⁻¹ ^ α) ≤ interpolationNorm i α u :=
    le_iSup (fun t : Set.Ioi (0 : ℝ) => ENNReal.ofReal (kFunctional i t.val u / t.val ^ α))
      ⟨x⁻¹, ht⟩
  have hj : kFunctional i x⁻¹ u / x⁻¹ ^ α ≤ (interpolationNorm i α u).toReal := by
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    rwa [ENNReal.ofReal_toReal hu.ne]
  have hk := (div_lt_iff₀ (Real.rpow_pos_of_pos ht α)).mp (hj.trans_lt hL)
  rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le] at hk
  obtain ⟨a, ha⟩ := (ciInf_lt_iff (cost_bdd i ht.le u)).mp hk
  have hnorm := norm_nonneg (u - i a)
  have hmul : x * x ^ (-α) = x ^ (1 - α) := by
    calc
      _ = x ^ (1 : ℝ) * x ^ (-α) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx, sub_eq_add_neg]
  refine ⟨a, ?_, ?_⟩
  · exact ((le_add_of_nonneg_right (mul_nonneg ht.le (norm_nonneg a))).trans ha.le)
  · have h := (le_add_of_nonneg_left hnorm).trans ha.le
    have h' := mul_le_mul_of_nonneg_left h hx.le
    rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul, mul_left_comm, hmul] at h'
    exact h'

private lemma transfer_power {x y H p : ℝ} (hx : 0 < x) (hy : 0 < y) (hH : 0 < H)
    (h : y ≤ H * x) (hp : p ≤ 0) : x ^ p ≤ H ^ (-p) * y ^ p := by
  have h' := Real.rpow_le_rpow_of_nonpos hy h hp
  rw [Real.mul_rpow hH.le hx.le] at h'
  have h'' := mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg hH.le (-p))
  rwa [← mul_assoc, ← Real.rpow_add hH, neg_add_cancel, Real.rpow_zero, one_mul] at h''

private lemma block_sum (i : E₁ →L[𝕜] E₀) (θ : ℕ → ℝ) (v : ℕ → E₁)
    {l r : ℕ} (hlr : l ≤ r) (a : E₁) (hv : ∀ j ∈ Ico l r, v j = a) :
    (∑ j ∈ range r, (algebraMap ℝ 𝕜 (θ (j + 1) - θ j)) • i (v j)) -
      (∑ j ∈ range l, (algebraMap ℝ 𝕜 (θ (j + 1) - θ j)) • i (v j)) =
      (algebraMap ℝ 𝕜 (θ r - θ l)) • i a := by
  rw [← sum_Ico_eq_sub _ hlr]
  calc
    _ = ∑ j ∈ Ico l r, (algebraMap ℝ 𝕜 (θ (j + 1) - θ j)) • i a := by
      apply sum_congr rfl
      intro j hj
      rw [hv j hj]
    _ = _ := by
      rw [← sum_smul, ← map_sum, sum_Ico_eq_sub _ hlr, sum_range_sub, sum_range_sub]
      congr 2
      ring

private lemma slope_bounds (i : E₁ →L[𝕜] E₀) (u : E₀)
    {a b : E₁} {x y H S α : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hH : 0 < H) (hS : 0 ≤ S)
    (hxy : 2 * x ≤ y) (hyx : y ≤ H * x)
    (ha : 0 < α) (ha' : α < 1)
    (hax : ‖u - i a‖ ≤ S * x ^ (-α)) (hay : ‖u - i b‖ ≤ S * y ^ (-α))
    (hbx : ‖a‖ ≤ S * x ^ (1 - α)) (hby : ‖b‖ ≤ S * y ^ (1 - α)) :
    let v := (algebraMap ℝ 𝕜 (y - x)⁻¹) • (b - a)
    ‖i v‖ ≤ 2 * S * x ^ (-α - 1) ∧ ‖v‖ ≤ 2 * S * H ^ (1 - α) * x ^ (-α) := by
  intro v
  have hgap : x ≤ y - x := by linarith
  have hgap' : 0 < y - x := hx.trans_le hgap
  have hInv := (inv_le_inv₀ hgap' hx).mpr hgap
  have htail := Real.rpow_le_rpow_of_nonpos hx (by linarith : x ≤ y) (neg_nonpos.mpr ha.le)
  have hHpow : 1 ≤ H ^ (1 - α) := Real.one_le_rpow (by
    apply (le_of_mul_le_mul_right _ hx)
    calc
      1 * x = x := one_mul _
      _ ≤ y := by linarith
      _ ≤ H * x := hyx) (sub_nonneg.mpr ha'.le)
  have hhead := Real.rpow_le_rpow hy.le hyx (sub_nonneg.mpr ha'.le)
  rw [Real.mul_rpow hH.le hx.le] at hhead
  have htail' : ‖i (b - a)‖ ≤ 2 * S * x ^ (-α) := by
    rw [map_sub, show i b - i a = (u - i a) - (u - i b) by abel]
    have h := mul_le_mul_of_nonneg_left htail hS
    linarith only [norm_sub_le (u - i a) (u - i b), hax, hay, h]
  have hhead' : ‖b - a‖ ≤ 2 * S * H ^ (1 - α) * x ^ (1 - α) := by
    have h := mul_le_mul_of_nonneg_left hhead hS
    have hxpow : 0 ≤ x ^ (1 - α) := by positivity
    have h' := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hxpow hHpow) hS
    calc
      _ ≤ ‖b‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ S * y ^ (1 - α) + S * x ^ (1 - α) := add_le_add hby hbx
      _ ≤ _ := by nlinarith only [h, h']
  have power_cancel (p : ℝ) : x⁻¹ * x ^ p = x ^ (p - 1) := by
    calc
      _ = x ^ (-1 : ℝ) * x ^ p := by rw [Real.rpow_neg hx.le, Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  dsimp [v]
  rw [map_smul, norm_scaled _ (inv_nonneg.mpr hgap'.le),
    norm_scaled _ (inv_nonneg.mpr hgap'.le)]
  constructor
  · calc
      _ ≤ x⁻¹ * (2 * S * x ^ (-α)) :=
        mul_le_mul hInv htail' (norm_nonneg _) (inv_nonneg.mpr hx.le)
      _ = _ := by rw [mul_left_comm, power_cancel]
  · calc
      _ ≤ x⁻¹ * (2 * S * H ^ (1 - α) * x ^ (1 - α)) :=
        mul_le_mul hInv hhead' (norm_nonneg _) (inv_nonneg.mpr hx.le)
      _ = _ := by rw [mul_left_comm, power_cancel, show 1 - α - 1 = -α by ring]

private lemma reverse (i : E₁ →L[𝕜] E₀) [CompleteSpace E₀]
    {θ : ℕ → ℝ} (hθ : StrictMono θ) (h₀ : θ 0 = 1) (hTop : Tendsto θ atTop atTop)
    {B α : ℝ} (hB : ∀ j, θ (j + 1) / θ j ≤ B) (ha : 0 < α) (ha' : α < 1) :
    ∃ T : ℝ, 0 < T ∧ ∀ (u : E₀), interpolationNorm i α u < ⊤ →
      ∀ L : ℝ, (interpolationNorm i α u).toReal < L → T * L ∈ admissibleBounds i θ α u := by
  classical
  obtain ⟨H, hH, n, hn₀, hn, hblock⟩ := block_indices hθ h₀ hTop hB
  have hp := scale_pos hθ h₀
  have hHp : 0 < H := by linarith
  let T₀ : ℝ := 2 * (1 + ‖i‖) * H ^ (α + 1)
  let T₁ : ℝ := 2 * (1 + ‖i‖) * H ^ (1 - α) * H ^ α
  have hT₀ : 0 < T₀ := by dsimp [T₀]; positivity
  have hT₁ : 0 < T₁ := by dsimp [T₁]; positivity
  refine ⟨T₀ + T₁, by positivity, ?_⟩
  intro u hu L hL
  have hpL : 0 < L := ENNReal.toReal_nonneg.trans_lt hL
  let S := (1 + ‖i‖) * L
  have hS : 0 < S := by dsimp [S]; positivity
  have hLS : L ≤ S := by
    dsimp [S]
    nlinarith only [mul_nonneg (norm_nonneg i) hpL.le]
  choose a h₁ h₂ using fun k => approximate i u hu hL (hp (n k))
  let b : ℕ → E₁ := fun k => if k = 0 then 0 else a k
  have hb₀ : b 0 = 0 := if_pos rfl
  have hb₁ (k : ℕ) : ‖u - i (b k)‖ ≤ S * (θ (n k)) ^ (-α) := by
    by_cases hk : k = 0
    · subst k
      have h₁' := h₁ 0
      have h₂' := h₂ 0
      simp only [hn₀, h₀, Real.one_rpow, mul_one] at h₁' h₂'
      simp only [hb₀, map_zero, sub_zero, hn₀, h₀, Real.one_rpow, mul_one]
      calc
        ‖u‖ ≤ ‖u - i (a 0)‖ + ‖i (a 0)‖ := by
          simpa only [sub_add_cancel] using norm_add_le (u - i (a 0)) (i (a 0))
        _ ≤ L + ‖i‖ * L := add_le_add h₁' ((i.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left h₂' (norm_nonneg i)))
        _ = S := by dsimp [S]; ring
    · simp only [b, if_neg hk]
      exact (h₁ k).trans (mul_le_mul_of_nonneg_right hLS (Real.rpow_nonneg (hp _).le _))
  have hb₂ (k : ℕ) : ‖b k‖ ≤ S * (θ (n k)) ^ (1 - α) := by
    by_cases hk : k = 0
    · subst k
      rw [hb₀, norm_zero]
      exact mul_nonneg hS.le (Real.rpow_nonneg (hp _).le _)
    · simp only [b, if_neg hk]
      exact (h₂ k).trans (mul_le_mul_of_nonneg_right hLS (Real.rpow_nonneg (hp _).le _))
  have hex (j : ℕ) : ∃ k, j < n (k + 1) := by
    obtain ⟨k, hk⟩ := (tendsto_atTop.1 hn.tendsto_atTop (j + 1)).exists
    exact ⟨k, lt_of_lt_of_le (Nat.lt_of_succ_le hk) (hn.monotone (Nat.le_succ k))⟩
  let block : ℕ → ℕ := fun j => Nat.find (hex j)
  have hmem (j : ℕ) : n (block j) ≤ j ∧ j < n (block j + 1) := by
    refine ⟨?_, Nat.find_spec (hex j)⟩
    generalize hk : block j = k
    cases k with
    | zero => simp [hn₀]
    | succ k =>
      have hl : k < Nat.find (hex j) := by change k < block j; omega
      exact Nat.le_of_not_gt (Nat.find_min (hex j) hl)
  have hin (k j : ℕ) (hj : j ∈ Ico (n k) (n (k + 1))) : block j = k := by
    rw [Finset.mem_Ico] at hj
    have hle : block j ≤ k := Nat.find_le hj.2
    by_contra hne
    have hl : block j + 1 ≤ k := by omega
    exact (not_lt_of_ge ((hn.monotone hl).trans hj.1)) (hmem j).2
  -- Use the same slope throughout each block. Its weighted sum is the increment.
  let g (k : ℕ) := (algebraMap ℝ 𝕜 ((θ (n (k + 1)) - θ (n k))⁻¹)) • (b (k + 1) - b k)
  let v := fun j => g (block j)
  have hv (j : ℕ) : ‖i (v j)‖ ≤ ((T₀ + T₁) * L) * (θ j) ^ (-α - 1) ∧
      ‖v j‖ ≤ ((T₀ + T₁) * L) * (θ j) ^ (-α) := by
    let k := block j
    obtain ⟨hlo, hhi⟩ := hmem j
    have hbound : θ j ≤ H * θ (n k) :=
      (hθ.monotone hhi.le).trans (hblock k).2
    have hs := slope_bounds i u (hp (n k)) (hp (n (k + 1))) hHp hS.le
      (hblock k).1 (hblock k).2 ha ha' (hb₁ k) (hb₁ (k + 1)) (hb₂ k) (hb₂ (k + 1))
    have hpow₀ := transfer_power (hp (n k)) (hp j) hHp hbound (p := -α - 1) (by linarith)
    have hpow₁ := transfer_power (hp (n k)) (hp j) hHp hbound (p := -α) (by linarith)
    rw [show -(-α - 1) = α + 1 by ring] at hpow₀
    rw [neg_neg] at hpow₁
    constructor
    · change ‖i (g k)‖ ≤ _
      calc
        _ ≤ 2 * S * (θ (n k)) ^ (-α - 1) := hs.1
        _ ≤ 2 * S * (H ^ (α + 1) * (θ j) ^ (-α - 1)) :=
          mul_le_mul_of_nonneg_left hpow₀ (by positivity)
        _ = (T₀ * L) * (θ j) ^ (-α - 1) := by dsimp [T₀, S]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hT₁.le) hpL.le)
          (Real.rpow_nonneg (hp j).le _)
    · change ‖g k‖ ≤ _
      calc
        _ ≤ 2 * S * H ^ (1 - α) * (θ (n k)) ^ (-α) := hs.2
        _ ≤ 2 * S * H ^ (1 - α) * (H ^ α * (θ j) ^ (-α)) :=
          mul_le_mul_of_nonneg_left hpow₁ (by positivity)
        _ = (T₁ * L) * (θ j) ^ (-α) := by dsimp [T₁, S]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hT₀.le) hpL.le)
          (Real.rpow_nonneg (hp j).le _)
  let f := fun j => (algebraMap ℝ 𝕜 (θ (j + 1) - θ j)) • i (v j)
  let s := fun m => ∑ j ∈ range m, f j
  have hend (k : ℕ) : s (n k) = i (b k) := by
    induction k with
    | zero => simp [s, hn₀, hb₀]
    | succ k ih =>
      have hstep := block_sum i θ v (hn.monotone (Nat.le_succ k)) (g k)
        (fun j hj => by rw [show v j = g (block j) from rfl, hin k j hj])
      change s (n (k + 1)) - s (n k) = _ at hstep
      have hg : 0 < θ (n (k + 1)) - θ (n k) :=
        sub_pos.mpr (hθ (hn (Nat.lt_succ_self k)))
      dsimp only [g] at hstep
      rw [map_smul, smul_smul, ← map_mul, mul_inv_cancel₀ hg.ne', map_one, one_smul,
        map_sub] at hstep
      rw [ih] at hstep
      exact sub_left_inj.mp hstep
  obtain ⟨A, D, hA, hD, hsteps⟩ := steps hθ h₀ hB ha ha'
  have hTL : 0 ≤ (T₀ + T₁) * L := by positivity
  have hf (j : ℕ) : ‖f j‖ ≤ ((T₀ + T₁) * L) * A *
      ((θ j) ^ (-α) - (θ (j + 1)) ^ (-α)) := by
    have hΔ : 0 ≤ θ (j + 1) - θ j := sub_nonneg.mpr (hθ.monotone (Nat.le_succ j))
    dsimp [f]
    rw [norm_scaled _ hΔ]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (hv j).1 hΔ
      _ = ((T₀ + T₁) * L) * ((θ (j + 1) - θ j) * (θ j) ^ (-α - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsteps j).1 hTL
      _ = _ := by ring
  -- Absolute convergence extends the endpoint limit to the full sequence of sums.
  have hsum : Summable f := Summable.of_norm (summable_of_sum_range_le (fun j => norm_nonneg _) (c :=
      ((T₀ + T₁) * L) * A * (θ 0) ^ (-α)) fun m => by
    calc
      _ ≤ _ := sum_le_sum fun j _ => hf j
      _ = ((T₀ + T₁) * L) * A * ((θ 0) ^ (-α) - (θ m) ^ (-α)) := by
        rw [← mul_sum, Finset.sum_range_sub']
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg (hp m).le _)) (by positivity))
  have hlim : Tendsto s atTop (𝓝 (∑' j, f j)) := hsum.hasSum.tendsto_sum_nat
  have hbound := (tendsto_rpow_neg_atTop ha).comp (hTop.comp hn.tendsto_atTop)
  have hbLim : Tendsto (fun k => i (b k)) atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hscaled : Tendsto (fun k => S * (θ (n k)) ^ (-α)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (tendsto_const_nhds (x := S)).mul hbound
    apply squeeze_zero (fun k => dist_nonneg) ?_ hscaled
    intro k
    rw [dist_comm, dist_eq_norm]
    exact hb₁ k
  have heq : (∑' j, f j) = u := tendsto_nhds_unique (hlim.comp hn.tendsto_atTop)
    (by simpa only [Function.comp_def, hend] using hbLim)
  exact ⟨hTL, v, heq ▸ hlim, hv⟩

end OMA.P_mo_344266_c2

open OMA.P_mo_344266_c2

theorem OMA.solution : type_of% @OMA.S_mo_344266_c2.main := by
  intro 𝕜 E₀ E₁ _ _ _ _ _ hE₀ _ i _ θ hθ h₀ hTop hB α ha ha'
  obtain ⟨B, hB⟩ := hB
  obtain ⟨C, hC, hforward⟩ := forward i hθ h₀ hTop hB ha ha'
  obtain ⟨T, hT, hreverse⟩ := reverse i hθ h₀ hTop hB ha ha'
  have hset : interpolationSpace i α = decompositionSpace i θ α := by
    ext u
    change interpolationNorm i α u < ⊤ ↔ (admissibleBounds i θ α u).Nonempty
    constructor
    · intro hu
      exact ⟨_, hreverse u hu _ (lt_add_one _)⟩
    · rintro ⟨M, hM⟩
      exact (hforward u M hM).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hset, T⁻¹, C, inv_pos.mpr hT, hC, ?_⟩
  intro u hu
  have hu' : interpolationNorm i α u < ⊤ := by rwa [← hset] at hu
  change (admissibleBounds i θ α u).Nonempty at hu
  have hbdd : BddBelow (admissibleBounds i θ α u) := ⟨0, fun _ hM => hM.1⟩
  constructor
  · apply le_of_forall_gt_imp_ge_of_dense
    intro L hL
    have h := csInf_le hbdd (hreverse u hu' L hL)
    rw [← div_eq_inv_mul, div_le_iff₀ hT]
    exact h.trans_eq (mul_comm T L)
  · rw [mul_comm C, ← div_le_iff₀ hC]
    apply le_csInf hu
    intro M hM
    rw [div_le_iff₀ hC, mul_comm M C]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC.le hM.1) (hforward u M hM)
