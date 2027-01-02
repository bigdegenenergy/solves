import OMAStatements.S_mo_492357_c3

/-!
Proof of both parts of `OMA.S_mo_492357_c3.main` (MathOverflow 492357).

Part 1 proves that every nonnegative submartingale with uniformly bounded increments
and uniformly positive conditional increment variance converges to `+∞` in probability,
via a multi-scale space-time box contraction argument (combining quadratic escape,
optional stopping on a bounded window, and an `L²` downward-deviation bound on the
martingale part of the Doob decomposition).

Part 2 disproves the `O((a + 1) / √n)` small-ball bound by reusing the controlled
submartingale construction `Walk492357` from `mo-492357-c2`.
-/

open MeasureTheory ProbabilityTheory Filter

namespace OMA.P_mo_492357_c3

noncomputable section

/-! Part 1: Convergence to infinity in probability -/

namespace Q1

/-- First hitting time of `P` in `[a, a + k]`, truncated at `a + k`. -/
def stopTime (P : ℕ → Prop) [DecidablePred P] (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => if P (stopTime P a k) then stopTime P a k else a + k + 1

lemma stopTime_ge (P : ℕ → Prop) [DecidablePred P] (a : ℕ) : ∀ k, a ≤ stopTime P a k
  | 0 => le_rfl
  | k + 1 => by
      simp only [stopTime]
      split
      · exact stopTime_ge P a k
      · omega

lemma stopTime_le (P : ℕ → Prop) [DecidablePred P] (a : ℕ) : ∀ k, stopTime P a k ≤ a + k
  | 0 => le_rfl
  | k + 1 => by
      simp only [stopTime]
      split
      · exact (stopTime_le P a k).trans (Nat.le_succ _)
      · exact le_rfl

lemma stopTime_eq_add_of_not (P : ℕ → Prop) [DecidablePred P] (a : ℕ) :
    ∀ k, (∀ j < k, ¬ P (a + j)) → stopTime P a k = a + k
  | 0, _ => by simp [stopTime]
  | k + 1, h => by
      have hk : stopTime P a k = a + k :=
        stopTime_eq_add_of_not P a k (fun j hj => h j (Nat.lt_succ_of_lt hj))
      simp only [stopTime, hk, if_neg (h k (Nat.lt_succ_self k))]
      omega

lemma stopTime_spec (P : ℕ → Prop) [DecidablePred P] (a : ℕ) :
    ∀ k, (∃ j ≤ k, P (a + j)) → P (stopTime P a k)
  | 0, ⟨j, hj, hp⟩ => by
      have : j = 0 := Nat.eq_zero_of_le_zero hj
      subst this
      simpa [stopTime] using hp
  | k + 1, ⟨j, hj, hp⟩ => by
      simp only [stopTime]
      split
      · assumption
      · rename_i hnot
        rcases Nat.le_succ_iff.mp hj with hjk | rfl
        · exact False.elim (hnot (stopTime_spec P a k ⟨j, hjk, hp⟩))
        · exact hp

lemma stopTime_before (P : ℕ → Prop) [DecidablePred P] (a : ℕ) :
    ∀ k s, a ≤ s → s < stopTime P a k → ¬ P s
  | 0, s, h1, h2 => by simp [stopTime] at h2; omega
  | k + 1, s, h1, h2 => by
      simp only [stopTime] at h2
      split at h2
      · exact stopTime_before P a k s h1 h2
      · rename_i hnot
        have hlt_or : s < stopTime P a k ∨ stopTime P a k ≤ s := lt_or_ge _ _
        rcases hlt_or with hlt | hge
        · exact stopTime_before P a k s h1 hlt
        · have heq : stopTime P a k = a + k := by
            by_contra hne
            have hex : ∃ j < k, P (a + j) := by
              by_contra hall
              push Not at hall
              exact hne (stopTime_eq_add_of_not P a k hall)
            rcases hex with ⟨j, hj, hpj⟩
            exact hnot (stopTime_spec P a k ⟨j, le_of_lt hj, hpj⟩)
          have hs : s = a + k := by omega
          rw [hs, ← heq]
          exact hnot

lemma stopTime_telescope (P : ℕ → Prop) [DecidablePred P] (a : ℕ) (f : ℕ → ℝ) :
    ∀ k, f (stopTime P a k) - f a =
      ∑ i ∈ Finset.range k,
        if (∀ j ≤ i, ¬ P (a + j)) then f (a + i + 1) - f (a + i) else 0
  | 0 => by simp [stopTime]
  | k + 1 => by
      rw [Finset.sum_range_succ, ← stopTime_telescope P a f k]
      by_cases hall : ∀ j ≤ k, ¬ P (a + j)
      · have hk : stopTime P a k = a + k :=
          stopTime_eq_add_of_not P a k (fun j hj => hall j (Nat.le_of_lt hj))
        have hsucc : stopTime P a (k + 1) = a + k + 1 := by
          simp only [stopTime, hk, if_neg (hall k le_rfl)]
        rw [if_pos hall, hsucc, hk]
        ring
      · rw [if_neg hall, add_zero]
        have hex : ∃ j ≤ k, P (a + j) := by
          by_contra hno
          push_neg at hno
          exact hall hno
        have hp : P (stopTime P a k) := stopTime_spec P a k hex
        simp only [stopTime, if_pos hp]

section SubmSetup

variable {Ω : Type} [m : MeasurableSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m)
  (X : ℕ → Ω → ℝ) (K v : ℝ)

lemma X_sm (hX : Submartingale X ℱ μ) (s : ℕ) : StronglyMeasurable[ℱ s] (X s) :=
  hX.stronglyAdapted s

lemma X_meas (hX : Submartingale X ℱ μ) (s : ℕ) : Measurable[ℱ s] (X s) :=
  (hX.stronglyAdapted s).measurable

lemma X_meas_m (hX : Submartingale X ℱ μ) (s : ℕ) : Measurable (X s) :=
  (X_meas μ ℱ X hX s).mono (ℱ.le s) le_rfl

lemma Δ_int (hX : Submartingale X ℱ μ) (s : ℕ) : Integrable (X (s + 1) - X s) μ :=
  (hX.integrable (s + 1)).sub (hX.integrable s)

lemma Δ_sm (hX : Submartingale X ℱ μ) (s : ℕ) :
    StronglyMeasurable[ℱ (s + 1)] (X (s + 1) - X s) :=
  (X_sm μ ℱ X hX (s + 1)).sub ((X_sm μ ℱ X hX s).mono (ℱ.mono (Nat.le_succ s)))

lemma Δ_bdd (hjump : ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K) (s : ℕ) :
    ∀ᵐ ω ∂μ, ‖(X (s + 1) - X s) ω‖ ≤ K := by
  filter_upwards [hjump s] with ω hω
  simpa [Real.norm_eq_abs] using hω

lemma d_nonneg (hX : Submartingale X ℱ μ) (s : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ μ[X (s + 1) - X s | ℱ s] ω :=
  hX.condExp_sub_nonneg (Nat.le_succ s)

lemma d_le_K (hX : Submartingale X ℱ μ)
    (hjump : ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K) (s : ℕ) :
    ∀ᵐ ω ∂μ, μ[X (s + 1) - X s | ℱ s] ω ≤ K := by
  have hle : X (s + 1) - X s ≤ᵐ[μ] fun _ => K := by
    filter_upwards [hjump s] with ω hω
    exact (abs_le.mp hω).2
  have hm := condExp_mono (m := ℱ s) (Δ_int μ ℱ X hX s) (integrable_const K) hle
  rw [condExp_const (ℱ.le s) K] at hm
  exact hm

lemma d_bdd (hX : Submartingale X ℱ μ)
    (hjump : ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K) (s : ℕ) :
    ∀ᵐ ω ∂μ, ‖μ[X (s + 1) - X s | ℱ s] ω‖ ≤ K := by
  filter_upwards [d_nonneg μ ℱ X hX s, d_le_K μ ℱ X K hX hjump s] with ω h0 h1
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

def ξFn (s : ℕ) : Ω → ℝ :=
  (X (s + 1) - X s) - μ[X (s + 1) - X s | ℱ s]

lemma ξ_sm (hX : Submartingale X ℱ μ) (s : ℕ) :
    StronglyMeasurable[ℱ (s + 1)] (ξFn μ ℱ X s) :=
  (Δ_sm μ ℱ X hX s).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ s)))

lemma ξ_int (hX : Submartingale X ℱ μ) (s : ℕ) : Integrable (ξFn μ ℱ X s) μ :=
  (Δ_int μ ℱ X hX s).sub integrable_condExp

lemma ξ_bdd (hX : Submartingale X ℱ μ)
    (hjump : ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K) (s : ℕ) :
    ∀ᵐ ω ∂μ, ‖ξFn μ ℱ X s ω‖ ≤ 2 * K := by
  filter_upwards [Δ_bdd μ X K hjump s, d_bdd μ ℱ X K hX hjump s] with ω h1 h2
  have htri : ‖(X (s + 1) - X s) ω - μ[X (s + 1) - X s | ℱ s] ω‖ ≤
      ‖(X (s + 1) - X s) ω‖ + ‖μ[X (s + 1) - X s | ℱ s] ω‖ := norm_sub_le _ _
  change ‖(X (s + 1) - X s) ω - μ[X (s + 1) - X s | ℱ s] ω‖ ≤ 2 * K
  linarith

lemma ξ_condExp_zero (hX : Submartingale X ℱ μ) (s : ℕ) :
    μ[ξFn μ ℱ X s | ℱ s] =ᵐ[μ] fun _ => (0 : ℝ) := by
  unfold ξFn
  have hd_int : Integrable (μ[X (s + 1) - X s | ℱ s]) μ := integrable_condExp
  have hsub := condExp_sub (Δ_int μ ℱ X hX s) hd_int (ℱ s)
  have hid : μ[μ[X (s + 1) - X s | ℱ s] | ℱ s] = μ[X (s + 1) - X s | ℱ s] :=
    condExp_of_stronglyMeasurable (ℱ.le s) stronglyMeasurable_condExp hd_int
  rw [hid] at hsub
  filter_upwards [hsub] with ω hω
  simp [hω]

lemma integral_mul_ξ_eq_zero (hX : Submartingale X ℱ μ)
    (s : ℕ) (g : Ω → ℝ) (hg_sm : StronglyMeasurable[ℱ s] g)
    (C : ℝ) (hg_bdd : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ C) :
    ∫ ω, g ω * ξFn μ ℱ X s ω ∂μ = 0 := by
  have hg_aesm : AEStronglyMeasurable g μ := (hg_sm.mono (ℱ.le s)).aestronglyMeasurable
  have hmul_int : Integrable (fun ω => g ω * ξFn μ ℱ X s ω) μ :=
    (ξ_int μ ℱ X hX s).bdd_mul hg_aesm hg_bdd
  have hce : μ[fun ω => g ω * ξFn μ ℱ X s ω | ℱ s] =ᵐ[μ]
      fun ω => g ω * μ[ξFn μ ℱ X s | ℱ s] ω :=
    condExp_mul_of_stronglyMeasurable_left hg_sm hmul_int (ξ_int μ ℱ X hX s)
  calc
    ∫ ω, g ω * ξFn μ ℱ X s ω ∂μ
        = ∫ ω, μ[fun ω => g ω * ξFn μ ℱ X s ω | ℱ s] ω ∂μ :=
            (integral_condExp (ℱ.le s)).symm
    _ = ∫ ω, g ω * μ[ξFn μ ℱ X s | ℱ s] ω ∂μ := integral_congr_ae hce
    _ = ∫ ω, (0 : ℝ) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [ξ_condExp_zero μ ℱ X hX s] with ω hω
          simp [hω]
    _ = 0 := integral_zero _ _

lemma integral_mul_Δ_nonneg (hX : Submartingale X ℱ μ)
    (s : ℕ) (g : Ω → ℝ) (hg_sm : StronglyMeasurable[ℱ s] g)
    (hg_nn : ∀ᵐ ω ∂μ, 0 ≤ g ω) (C : ℝ) (hg_bdd : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ C) :
    0 ≤ ∫ ω, g ω * (X (s + 1) ω - X s ω) ∂μ := by
  have hg_aesm : AEStronglyMeasurable g μ := (hg_sm.mono (ℱ.le s)).aestronglyMeasurable
  have hmul_int : Integrable (fun ω => g ω * (X (s + 1) - X s) ω) μ :=
    (Δ_int μ ℱ X hX s).bdd_mul hg_aesm hg_bdd
  have hce : μ[fun ω => g ω * (X (s + 1) - X s) ω | ℱ s] =ᵐ[μ]
      fun ω => g ω * μ[X (s + 1) - X s | ℱ s] ω :=
    condExp_mul_of_stronglyMeasurable_left hg_sm hmul_int (Δ_int μ ℱ X hX s)
  change 0 ≤ ∫ ω, g ω * (X (s + 1) - X s) ω ∂μ
  rw [← integral_condExp (ℱ.le s), integral_congr_ae hce]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hg_nn, d_nonneg μ ℱ X hX s] with ω h1 h2
  exact mul_nonneg h1 h2

lemma integral_indicator_Δ_sq_ge (hX : Submartingale X ℱ μ)
    (hjump : ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K)
    (hvar : ∀ n, ∀ᵐ ω ∂μ, v ≤ condVar (ℱ n) (X (n + 1) - X n) μ ω)
    (s : ℕ) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    v * μ.real A ≤ ∫ ω, A.indicator (fun ω => (X (s + 1) ω - X s ω) ^ 2) ω ∂μ := by
  have hAm : MeasurableSet A := ℱ.le s A hA
  have hξ2_int : Integrable (fun ω => (ξFn μ ℱ X s ω) ^ 2) μ := by
    have hsm := ((ξ_sm μ ℱ X hX s).mono (ℱ.le (s + 1))).pow 2
    refine (integrable_const ((2 * K) ^ 2)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [ξ_bdd μ ℱ X K hX hjump s] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hK0 : 0 ≤ 2 * K := le_trans (norm_nonneg _) hω
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hK0]; simpa [Real.norm_eq_abs] using hω)
  have hd2_int : Integrable (fun ω => (μ[X (s + 1) - X s | ℱ s] ω) ^ 2) μ := by
    have hsm : StronglyMeasurable (fun ω => (μ[X (s + 1) - X s | ℱ s] ω) ^ 2) :=
      (stronglyMeasurable_condExp.mono (ℱ.le s)).pow 2
    refine (integrable_const (K ^ 2)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [d_bdd μ ℱ X K hX hjump s] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hK0 : 0 ≤ K := le_trans (norm_nonneg _) hω
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hK0]; simpa [Real.norm_eq_abs] using hω)
  let g : Ω → ℝ := A.indicator (fun ω => 2 * μ[X (s + 1) - X s | ℱ s] ω)
  have hg_sm : StronglyMeasurable[ℱ s] g :=
    (stronglyMeasurable_const.mul stronglyMeasurable_condExp).indicator hA
  have hg_bdd : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ 2 * max K 0 := by
    filter_upwards [d_bdd μ ℱ X K hX hjump s] with ω hω
    by_cases hmem : ω ∈ A
    · simp only [g, Set.indicator_of_mem hmem, norm_mul, Real.norm_ofNat]
      have : ‖μ[X (s + 1) - X s | ℱ s] ω‖ ≤ max K 0 := hω.trans (le_max_left _ _)
      linarith
    · simp only [g, Set.indicator_of_notMem hmem, norm_zero]
      have : (0 : ℝ) ≤ max K 0 := le_max_right _ _
      linarith
  have hcross_int : Integrable (fun ω => g ω * ξFn μ ℱ X s ω) μ :=
    (ξ_int μ ℱ X hX s).bdd_mul (hg_sm.mono (ℱ.le s)).aestronglyMeasurable hg_bdd
  have hcross_zero : ∫ ω, g ω * ξFn μ ℱ X s ω ∂μ = 0 :=
    integral_mul_ξ_eq_zero μ ℱ X hX s g hg_sm (2 * max K 0) hg_bdd
  have hsplit : A.indicator (fun ω => (X (s + 1) ω - X s ω) ^ 2) =
      (fun ω => A.indicator (fun ω => (ξFn μ ℱ X s ω) ^ 2) ω +
        g ω * ξFn μ ℱ X s ω +
        A.indicator (fun ω => (μ[X (s + 1) - X s | ℱ s] ω) ^ 2) ω) := by
    funext ω
    by_cases hmem : ω ∈ A
    · simp only [Set.indicator_of_mem hmem, g, ξFn, Pi.sub_apply]
      ring
    · simp only [Set.indicator_of_notMem hmem, g, zero_mul, add_zero]
  rw [hsplit]
  dsimp only
  have hint1 : Integrable (A.indicator (fun ω => (ξFn μ ℱ X s ω) ^ 2)) μ :=
    hξ2_int.indicator hAm
  have hint3 : Integrable (A.indicator (fun ω => (μ[X (s + 1) - X s | ℱ s] ω) ^ 2)) μ :=
    hd2_int.indicator hAm
  have hint12 : Integrable (fun ω => A.indicator (fun ω => (ξFn μ ℱ X s ω) ^ 2) ω +
      g ω * ξFn μ ℱ X s ω) μ := hint1.add hcross_int
  rw [integral_add hint12 hint3, integral_add hint1 hcross_int, hcross_zero, add_zero]
  have h3_nn : 0 ≤ ∫ ω, A.indicator (fun ω => (μ[X (s + 1) - X s | ℱ s] ω) ^ 2) ω ∂μ :=
    integral_nonneg fun ω => Set.indicator_nonneg (fun _ _ => sq_nonneg _) ω
  have h1_ge : v * μ.real A ≤ ∫ ω, A.indicator (fun ω => (ξFn μ ℱ X s ω) ^ 2) ω ∂μ := by
    rw [integral_indicator hAm]
    have hce : ∫ ω in A, condVar (ℱ s) (X (s + 1) - X s) μ ω ∂μ =
        ∫ ω in A, (ξFn μ ℱ X s ω) ^ 2 ∂μ := by
      unfold condVar
      exact setIntegral_condExp (ℱ.le s) hξ2_int hA
    rw [← hce]
    have hcv_int : IntegrableOn (condVar (ℱ s) (X (s + 1) - X s) μ) A μ :=
      integrable_condExp.integrableOn
    have hconst : ∫ _ in A, v ∂μ = v * μ.real A := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_ae_restrict (integrable_const v).integrableOn hcv_int ?_
    exact ae_restrict_of_ae (hvar s)
  linarith

lemma step1_escape (hX : Submartingale X ℱ μ)
    (hnn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ X n ω)
    (hjump : ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K)
    (hvar : ∀ n, ∀ᵐ ω ∂μ, v ≤ condVar (ℱ n) (X (n + 1) - X n) μ ω)
    (hv : 0 < v) {t t' : ℕ} (htt' : t ≤ t') {h : ℝ} (hh : 0 < h) (h4K : 4 * K ≤ h)
    (htime : 2 * h ^ 2 ≤ v * ((t' - t : ℕ) : ℝ))
    (A : Set Ω) (hA : MeasurableSet[ℱ t] A) (hAX : ∀ᵐ ω ∂μ, ω ∈ A → X t ω ≤ h) :
    (1 / 2 : ℝ) * μ.real A ≤
      μ.real (A ∩ {ω | ∃ s, t ≤ s ∧ s ≤ t' ∧ (3 / 4 : ℝ) * h ≤ X s ω}) := by
  classical
  set k : ℕ := t' - t
  have htk : t + k = t' := Nat.add_sub_of_le htt'
  let P : Ω → ℕ → Prop := fun ω s => (3 / 4 : ℝ) * h ≤ X s ω
  let τ : Ω → ℕ := fun ω => stopTime (P ω) t k
  let E_good : Set Ω := A ∩ {ω | ∃ s, t ≤ s ∧ s ≤ t' ∧ (3 / 4 : ℝ) * h ≤ X s ω}
  let E_bad : Set Ω := A ∩ {ω | ∀ s, t ≤ s → s ≤ t' → X s ω < (3 / 4 : ℝ) * h}
  have hE_bad_meas : MeasurableSet E_bad := by
    have h1 : {ω | ∀ s, t ≤ s → s ≤ t' → X s ω < (3 / 4 : ℝ) * h} =
        ⋂ s ∈ Finset.Icc t t', {ω | X s ω < (3 / 4 : ℝ) * h} := by
      ext ω
      simp [Finset.mem_Icc]
    rw [show E_bad = A ∩ _ from rfl, h1]
    exact (ℱ.le t A hA).inter (Finset.measurableSet_biInter _ fun s _ =>
      measurableSet_lt (X_meas_m μ ℱ X hX s) measurable_const)
  have hE_good_meas : MeasurableSet E_good := by
    have h1 : {ω | ∃ s, t ≤ s ∧ s ≤ t' ∧ (3 / 4 : ℝ) * h ≤ X s ω} =
        ⋃ s ∈ Finset.Icc t t', {ω | (3 / 4 : ℝ) * h ≤ X s ω} := by
      ext ω
      simp [Finset.mem_Icc, and_assoc]
    rw [show E_good = A ∩ _ from rfl, h1]
    exact (ℱ.le t A hA).inter (Finset.measurableSet_biUnion _ fun s _ =>
      measurableSet_le measurable_const (X_meas_m μ ℱ X hX s))
  have hdisj : Disjoint E_good E_bad := by
    rw [Set.disjoint_left]
    rintro ω ⟨_, s, h1, h2, h3⟩ ⟨_, hbad⟩
    exact (not_lt_of_ge h3) (hbad s h1 h2)
  have hunion : E_good ∪ E_bad = A := by
    ext ω
    simp only [Set.mem_union, E_good, E_bad, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro (⟨hAω, _⟩ | ⟨hAω, _⟩) <;> exact hAω
    · intro hAω
      by_cases hex : ∃ s, t ≤ s ∧ s ≤ t' ∧ (3 / 4 : ℝ) * h ≤ X s ω
      · exact Or.inl ⟨hAω, hex⟩
      · refine Or.inr ⟨hAω, fun s h1 h2 => ?_⟩
        by_contra hge
        exact hex ⟨s, h1, h2, not_lt.mp hge⟩
  have hsum_meas : μ.real E_good + μ.real E_bad = μ.real A := by
    rw [← measureReal_union hdisj hE_bad_meas, hunion]
  -- Telescoping sum of X^2 on A
  let F : ℕ → Set Ω := fun i =>
    A ∩ {ω | ∀ j ≤ i, X (t + j) ω < (3 / 4 : ℝ) * h}
  have hF_meas : ∀ i, MeasurableSet[ℱ (t + i)] (F i) := fun i => by
    have h1 : {ω | ∀ j ≤ i, X (t + j) ω < (3 / 4 : ℝ) * h} =
        ⋂ j ∈ Finset.range (i + 1), {ω | X (t + j) ω < (3 / 4 : ℝ) * h} := by
      ext ω
      simp [Nat.lt_succ_iff]
    rw [show F i = A ∩ _ from rfl, h1]
    refine (ℱ.mono (Nat.le_add_right t i) A hA).inter ?_
    refine Finset.measurableSet_biInter _ fun j hj => ?_
    have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hle : t + j ≤ t + i := Nat.add_le_add_left hjle t
    exact ℱ.mono hle _ (measurableSet_lt (X_meas μ ℱ X hX (t + j)) measurable_const)
  have hterm_int : ∀ i ∈ Finset.range k,
      Integrable (F i |>.indicator fun ω =>
        (X (t + i + 1) ω) ^ 2 - (X (t + i) ω) ^ 2) μ := fun i _ => by
    have hFi_m : MeasurableSet (F i) := ℱ.le (t + i) _ (hF_meas i)
    have hsm : StronglyMeasurable
        (F i |>.indicator fun ω => (X (t + i + 1) ω) ^ 2 - (X (t + i) ω) ^ 2) :=
      ((((X_meas_m μ ℱ X hX (t + i + 1)).pow_const 2).sub
        ((X_meas_m μ ℱ X hX (t + i)).pow_const 2)).stronglyMeasurable).indicator hFi_m
    refine (integrable_const (2 * h ^ 2)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hnn (t + i), hnn (t + i + 1), hjump (t + i)] with ω h0 h1 hj
    by_cases hmem : ω ∈ F i
    · simp only [Set.indicator_of_mem hmem, Real.norm_eq_abs]
      have hlt : X (t + i) ω < (3 / 4 : ℝ) * h := hmem.2 i le_rfl
      have hup : X (t + i + 1) ω ≤ h := by
        have := (abs_le.mp hj).2
        linarith
      have hsq1 : (X (t + i + 1) ω) ^ 2 ≤ h ^ 2 := by nlinarith
      have hsq0 : (X (t + i) ω) ^ 2 ≤ h ^ 2 := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (X (t + i) ω), sq_nonneg (X (t + i + 1) ω)]
    · simp only [Set.indicator_of_notMem hmem, norm_zero]
      positivity
  have hterm_ge : ∀ i ∈ Finset.range k,
      v * μ.real E_bad ≤
        ∫ ω, (F i).indicator (fun ω => (X (t + i + 1) ω) ^ 2 - (X (t + i) ω) ^ 2) ω ∂μ := by
    intro i hi
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hFi_meas := hF_meas i
    have hFi_m : MeasurableSet (F i) := ℱ.le (t + i) _ hFi_meas
    let g : Ω → ℝ := (F i).indicator (fun ω => 2 * X (t + i) ω)
    have hg_sm : StronglyMeasurable[ℱ (t + i)] g :=
      (stronglyMeasurable_const.mul (X_sm μ ℱ X hX (t + i))).indicator hFi_meas
    have hg_nn : ∀ᵐ ω ∂μ, 0 ≤ g ω := by
      filter_upwards [hnn (t + i)] with ω h0
      by_cases hmem : ω ∈ F i
      · simp only [g, Set.indicator_of_mem hmem]; linarith
      · simp only [g, Set.indicator_of_notMem hmem, le_rfl]
    have hg_bdd : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ 2 * h := by
      filter_upwards [hnn (t + i)] with ω h0
      by_cases hmem : ω ∈ F i
      · simp only [g, Set.indicator_of_mem hmem, Real.norm_eq_abs]
        have hlt : X (t + i) ω < (3 / 4 : ℝ) * h := hmem.2 i le_rfl
        rw [abs_of_nonneg (by linarith)]
        linarith
      · simp only [g, Set.indicator_of_notMem hmem, norm_zero]
        linarith
    have h1_int : Integrable (fun ω => g ω * (X (t + i + 1) ω - X (t + i) ω)) μ :=
      (Δ_int μ ℱ X hX (t + i)).bdd_mul (hg_sm.mono (ℱ.le (t + i))).aestronglyMeasurable hg_bdd
    have h2_int : Integrable ((F i).indicator (fun ω => (X (t + i + 1) ω - X (t + i) ω) ^ 2)) μ := by
      have hsm := (((X_meas_m μ ℱ X hX (t + i + 1)).sub (X_meas_m μ ℱ X hX (t + i))).pow_const 2
        |>.stronglyMeasurable).indicator hFi_m
      refine (integrable_const (h ^ 2)).mono' hsm.aestronglyMeasurable ?_
      filter_upwards [hjump (t + i)] with ω hj
      by_cases hmem : ω ∈ F i
      · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have habs : |X (t + i + 1) ω - X (t + i) ω| ≤ h := by linarith
        exact sq_le_sq.mpr (by rw [abs_of_nonneg hh.le]; exact habs)
      · simp only [Set.indicator_of_notMem hmem, norm_zero]
        positivity
    have hdecomp : (F i).indicator (fun ω => (X (t + i + 1) ω) ^ 2 - (X (t + i) ω) ^ 2) =
        fun ω => g ω * (X (t + i + 1) ω - X (t + i) ω) +
          (F i).indicator (fun ω => (X (t + i + 1) ω - X (t + i) ω) ^ 2) ω := by
      funext ω
      by_cases hmem : ω ∈ F i
      · simp only [Set.indicator_of_mem hmem, g]
        ring
      · simp only [Set.indicator_of_notMem hmem, g, zero_mul, zero_add]
    rw [hdecomp, integral_add h1_int h2_int]
    have h1_nn : 0 ≤ ∫ ω, g ω * (X (t + i + 1) ω - X (t + i) ω) ∂μ :=
      integral_mul_Δ_nonneg μ ℱ X hX (t + i) g hg_sm hg_nn (2 * h) hg_bdd
    have h2_ge : v * μ.real (F i) ≤
        ∫ ω, (F i).indicator (fun ω => (X (t + i + 1) ω - X (t + i) ω) ^ 2) ω ∂μ :=
      integral_indicator_Δ_sq_ge μ ℱ X K v hX hjump hvar (t + i) (F i) hFi_meas
    have hsub : E_bad ⊆ F i := by
      rintro ω ⟨hAω, hbad⟩
      refine ⟨hAω, fun j hj => hbad (t + j) (Nat.le_add_right t j) (by omega)⟩
    have hm_le : μ.real E_bad ≤ μ.real (F i) := measureReal_mono hsub
    nlinarith
  have htel_eq : A.indicator (fun ω => (X (τ ω) ω) ^ 2 - (X t ω) ^ 2) =
      fun ω => ∑ i ∈ Finset.range k,
        (F i).indicator (fun ω => (X (t + i + 1) ω) ^ 2 - (X (t + i) ω) ^ 2) ω := by
    funext ω
    by_cases hmem : ω ∈ A
    · rw [Set.indicator_of_mem hmem]
      have ht := stopTime_telescope (P ω) t (fun s => (X s ω) ^ 2) k
      convert ht using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : ω ∈ F i ↔ ∀ j ≤ i, ¬ P ω (t + j) := by
        simp [F, P, hmem]
      by_cases hFi : ω ∈ F i
      · rw [Set.indicator_of_mem hFi, if_pos (hiff.mp hFi)]
      · rw [Set.indicator_of_notMem hFi, if_neg (mt hiff.mpr hFi)]
    · rw [Set.indicator_of_notMem hmem]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      exact Set.indicator_of_notMem (fun h => hmem h.1) _
  have hsum_int : Integrable (A.indicator (fun ω => (X (τ ω) ω) ^ 2 - (X t ω) ^ 2)) μ := by
    rw [htel_eq]
    exact integrable_finset_sum _ hterm_int
  have hlow : (k : ℝ) * (v * μ.real E_bad) ≤
      ∫ ω, A.indicator (fun ω => (X (τ ω) ω) ^ 2 - (X t ω) ^ 2) ω ∂μ := by
    rw [htel_eq, integral_finset_sum _ hterm_int]
    calc
      (k : ℝ) * (v * μ.real E_bad) = ∑ _i ∈ Finset.range k, v * μ.real E_bad := by
        simp
      _ ≤ ∑ i ∈ Finset.range k,
            ∫ ω, (F i).indicator (fun ω => (X (t + i + 1) ω) ^ 2 - (X (t + i) ω) ^ 2) ω ∂μ :=
        Finset.sum_le_sum hterm_ge
  have hupp : ∫ ω, A.indicator (fun ω => (X (τ ω) ω) ^ 2 - (X t ω) ^ 2) ω ∂μ ≤
      h ^ 2 * μ.real A := by
    have hconst : ∫ ω, A.indicator (fun _ => h ^ 2) ω ∂μ = h ^ 2 * μ.real A := by
      rw [integral_indicator_const _ (ℱ.le t A hA), smul_eq_mul, mul_comm]
    rw [← hconst]
    refine integral_mono_ae hsum_int ((integrable_const (h ^ 2)).indicator (ℱ.le t A hA)) ?_
    have hall_nn : ∀ᵐ ω ∂μ, ∀ s ∈ Finset.Icc t t', 0 ≤ X s ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun s _ => hnn s
    have hall_jump : ∀ᵐ ω ∂μ, ∀ s ∈ Finset.Ico t t', |X (s + 1) ω - X s ω| ≤ K :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun s _ => hjump s
    filter_upwards [hall_nn, hall_jump, hAX] with ω hω_nn hω_jump hω_AX
    by_cases hmem : ω ∈ A
    · simp only [Set.indicator_of_mem hmem]
      have hge : t ≤ τ ω := stopTime_ge (P ω) t k
      have hle : τ ω ≤ t' := by rw [← htk]; exact stopTime_le (P ω) t k
      by_cases heq : τ ω = t
      · rw [heq]; nlinarith
      · have hgt : t < τ ω := lt_of_le_of_ne hge (Ne.symm heq)
        have hprev_lt : τ ω - 1 < τ ω := Nat.sub_lt (by omega) Nat.one_pos
        have hprev_ge : t ≤ τ ω - 1 := by omega
        have hnotP : ¬ P ω (τ ω - 1) := stopTime_before (P ω) t k (τ ω - 1) hprev_ge hprev_lt
        have hprev_val : X (τ ω - 1) ω < (3 / 4 : ℝ) * h := not_le.mp hnotP
        have hj_prev : |X (τ ω) ω - X (τ ω - 1) ω| ≤ K := by
          have hmem_ico : τ ω - 1 ∈ Finset.Ico t t' := Finset.mem_Ico.mpr ⟨hprev_ge, by omega⟩
          have h1 := hω_jump (τ ω - 1) hmem_ico
          rwa [Nat.sub_add_cancel (by omega)] at h1
        have hτ_nn : 0 ≤ X (τ ω) ω := hω_nn (τ ω) (Finset.mem_Icc.mpr ⟨hge, hle⟩)
        have hτ_le : X (τ ω) ω ≤ h := by
          have := (abs_le.mp hj_prev).2
          linarith
        nlinarith [sq_nonneg (X t ω)]
    · simp only [Set.indicator_of_notMem hmem, le_rfl]
  have hk' : ((t' - t : ℕ) : ℝ) = (k : ℝ) := rfl
  rw [hk'] at htime
  have hkv_pos : 0 < (k : ℝ) * v := by nlinarith [sq_pos_of_pos hh]
  have hbad_le : μ.real E_bad ≤ (1 / 2 : ℝ) * μ.real A := by
    have hcomb : (k : ℝ) * v * μ.real E_bad ≤ (1 / 2 : ℝ) * ((k : ℝ) * v) * μ.real A := by
      have h1 : (k : ℝ) * v * μ.real E_bad ≤ h ^ 2 * μ.real A := by linarith
      have h2 : h ^ 2 ≤ (1 / 2 : ℝ) * ((k : ℝ) * v) := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 measureReal_nonneg)
    nlinarith
  linarith

lemma step2_reach_high (hX : Submartingale X ℱ μ)
    (hjump : ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K) (hK : 0 < K)
    {u n : ℕ} (hun : u ≤ n) {h M : ℝ} (hh : 0 < h) (h4K : 4 * K ≤ h) (hM : 2 ≤ M)
    (B : Set Ω) (hB : MeasurableSet[ℱ u] B)
    (hBX : ∀ᵐ ω ∂μ, ω ∈ B → (3 / 4 : ℝ) * h ≤ X u ω) :
    (1 / (4 * (M + 1))) * μ.real B ≤
      μ.real (B ∩ {ω | (∀ s, u ≤ s → s ≤ n → h / 2 < X s ω) ∨
        (∃ w, u ≤ w ∧ w ≤ n ∧ M * h ≤ X w ω ∧ ∀ s, u ≤ s → s ≤ w → h / 2 < X s ω)}) := by
  classical
  set L : ℝ := M * h
  set h' : ℝ := h / 2
  set U_good : Set Ω := B ∩ {ω | (∀ s, u ≤ s → s ≤ n → h' < X s ω) ∨
      (∃ w, u ≤ w ∧ w ≤ n ∧ L ≤ X w ω ∧ ∀ s, u ≤ s → s ≤ w → h' < X s ω)}
  have hBm : MeasurableSet B := ℱ.le u B hB
  have hU_meas : MeasurableSet U_good := by
    have h1 : {ω | ∀ s, u ≤ s → s ≤ n → h' < X s ω} =
        ⋂ s ∈ Finset.Icc u n, {ω | h' < X s ω} := by
      ext ω; simp [Finset.mem_Icc]
    have h2 : {ω | ∃ w, u ≤ w ∧ w ≤ n ∧ L ≤ X w ω ∧ ∀ s, u ≤ s → s ≤ w → h' < X s ω} =
        ⋃ w ∈ Finset.Icc u n, ({ω | L ≤ X w ω} ∩ ⋂ s ∈ Finset.Icc u w, {ω | h' < X s ω}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, Set.mem_inter_iff,
        Set.mem_iInter]
      constructor
      · rintro ⟨w, h1, h2, h3, h4⟩
        exact ⟨w, ⟨h1, h2⟩, h3, fun s ⟨hs1, hs2⟩ => h4 s hs1 hs2⟩
      · rintro ⟨w, ⟨h1, h2⟩, h3, h4⟩
        exact ⟨w, h1, h2, h3, fun s hs1 hs2 => h4 s ⟨hs1, hs2⟩⟩
    have hm1 : MeasurableSet {ω | ∀ s, u ≤ s → s ≤ n → h' < X s ω} := by
      rw [h1]
      exact Finset.measurableSet_biInter _ fun s _ =>
        measurableSet_lt measurable_const (X_meas_m μ ℱ X hX s)
    have hm2 : MeasurableSet
        {ω | ∃ w, u ≤ w ∧ w ≤ n ∧ L ≤ X w ω ∧ ∀ s, u ≤ s → s ≤ w → h' < X s ω} := by
      rw [h2]
      refine Finset.measurableSet_biUnion _ fun w _ => ?_
      exact (measurableSet_le measurable_const (X_meas_m μ ℱ X hX w)).inter
        (Finset.measurableSet_biInter _ fun s _ =>
          measurableSet_lt measurable_const (X_meas_m μ ℱ X hX s))
    exact hBm.inter (hm1.union hm2)
  set B₁ : Set Ω := B ∩ {ω | L ≤ X u ω}
  set B₂ : Set Ω := B ∩ {ω | X u ω < L}
  have hB₁_meas : MeasurableSet[ℱ u] B₁ :=
    hB.inter (measurableSet_le measurable_const (X_meas μ ℱ X hX u))
  have hB₂_meas : MeasurableSet[ℱ u] B₂ :=
    hB.inter (measurableSet_lt (X_meas μ ℱ X hX u) measurable_const)
  have hB₁_m : MeasurableSet B₁ := ℱ.le u _ hB₁_meas
  have hB₂_m : MeasurableSet B₂ := ℱ.le u _ hB₂_meas
  have hB_disj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩
    exact (not_lt_of_ge (show L ≤ X u ω from h1)) (show X u ω < L from h2)
  have hB_union : B₁ ∪ B₂ = B := by
    ext ω
    simp only [Set.mem_union, B₁, B₂, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro (⟨hBω, _⟩ | ⟨hBω, _⟩) <;> exact hBω
    · intro hBω
      rcases le_or_gt L (X u ω) with hle | hlt
      · exact Or.inl ⟨hBω, hle⟩
      · exact Or.inr ⟨hBω, hlt⟩
  have hB₁_sub : B₁ ⊆ U_good := by
    rintro ω ⟨hBω, hL⟩
    refine ⟨hBω, Or.inr ⟨u, le_rfl, hun, hL, fun s h1 h2 => ?_⟩⟩
    have : s = u := by omega
    subst this
    have hL' : M * h ≤ X s ω := hL
    dsimp only [h']
    nlinarith
  -- Now handle B₂ via telescoping X_τ - X_u
  set k : ℕ := n - u
  have huk : u + k = n := Nat.add_sub_of_le hun
  let P : Ω → ℕ → Prop := fun ω s => L ≤ X s ω ∨ X s ω ≤ h'
  let τ : Ω → ℕ := fun ω => stopTime (P ω) u k
  let F : ℕ → Set Ω := fun i =>
    B₂ ∩ {ω | ∀ j ≤ i, X (u + j) ω < L ∧ h' < X (u + j) ω}
  have hF_meas : ∀ i, MeasurableSet[ℱ (u + i)] (F i) := fun i => by
    have h1 : {ω | ∀ j ≤ i, X (u + j) ω < L ∧ h' < X (u + j) ω} =
        ⋂ j ∈ Finset.range (i + 1), ({ω | X (u + j) ω < L} ∩ {ω | h' < X (u + j) ω}) := by
      ext ω; simp [Nat.lt_succ_iff]
    rw [show F i = B₂ ∩ _ from rfl, h1]
    refine (ℱ.mono (Nat.le_add_right u i) _ hB₂_meas).inter ?_
    refine Finset.measurableSet_biInter _ fun j hj => ?_
    have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hle : u + j ≤ u + i := Nat.add_le_add_left hjle u
    exact ℱ.mono hle _ ((measurableSet_lt (X_meas μ ℱ X hX (u + j)) measurable_const).inter
      (measurableSet_lt measurable_const (X_meas μ ℱ X hX (u + j))))
  have hterm_int : ∀ i ∈ Finset.range k,
      Integrable ((F i).indicator (fun ω => X (u + i + 1) ω - X (u + i) ω)) μ := fun i _ =>
    (Δ_int μ ℱ X hX (u + i)).indicator (ℱ.le (u + i) _ (hF_meas i))
  have hterm_nn : ∀ i ∈ Finset.range k,
      0 ≤ ∫ ω, (F i).indicator (fun ω => X (u + i + 1) ω - X (u + i) ω) ω ∂μ := by
    intro i _
    have hFi := hF_meas i
    let g : Ω → ℝ := (F i).indicator (fun _ => (1 : ℝ))
    have hg_sm : StronglyMeasurable[ℱ (u + i)] g := stronglyMeasurable_const.indicator hFi
    have hg_nn : ∀ᵐ ω ∂μ, 0 ≤ g ω :=
      ae_of_all μ fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
    have hg_bdd : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ 1 := ae_of_all μ fun ω => by
      by_cases hmem : ω ∈ F i <;> simp [g, hmem]
    have heq : (F i).indicator (fun ω => X (u + i + 1) ω - X (u + i) ω) =
        fun ω => g ω * (X (u + i + 1) ω - X (u + i) ω) := by
      funext ω
      by_cases hmem : ω ∈ F i <;> simp [g, hmem]
    rw [heq]
    exact integral_mul_Δ_nonneg μ ℱ X hX (u + i) g hg_sm hg_nn 1 hg_bdd
  have htel_eq : B₂.indicator (fun ω => X (τ ω) ω - X u ω) =
      fun ω => ∑ i ∈ Finset.range k,
        (F i).indicator (fun ω => X (u + i + 1) ω - X (u + i) ω) ω := by
    funext ω
    by_cases hmem : ω ∈ B₂
    · rw [Set.indicator_of_mem hmem]
      have ht := stopTime_telescope (P ω) u (fun s => X s ω) k
      convert ht using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : ω ∈ F i ↔ ∀ j ≤ i, ¬ P ω (u + j) := by
        simp only [F, P, Set.mem_inter_iff, hmem, true_and, Set.mem_setOf_eq, not_or, not_le]
      by_cases hFi : ω ∈ F i
      · rw [Set.indicator_of_mem hFi, if_pos (hiff.mp hFi)]
      · rw [Set.indicator_of_notMem hFi, if_neg (mt hiff.mpr hFi)]
    · rw [Set.indicator_of_notMem hmem]
      symm
      refine Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun h => hmem h.1) _
  have hsum_int : Integrable (B₂.indicator (fun ω => X (τ ω) ω - X u ω)) μ := by
    rw [htel_eq]
    exact integrable_finset_sum _ hterm_int
  have hsum_nn : 0 ≤ ∫ ω, B₂.indicator (fun ω => X (τ ω) ω - X u ω) ω ∂μ := by
    rw [htel_eq, integral_finset_sum _ hterm_int]
    exact Finset.sum_nonneg hterm_nn
  -- Upper bound on B₂
  set V : Set Ω := B₂ ∩ U_good
  set W : Set Ω := B₂ \ U_good
  have hV_m : MeasurableSet V := hB₂_m.inter hU_meas
  have hW_m : MeasurableSet W := hB₂_m.diff hU_meas
  let ub : Ω → ℝ := fun ω =>
    V.indicator (fun _ => (M + 1) * h) ω + B₂.indicator (fun _ => -(1 / 4 : ℝ) * h) ω
  have hub_int : Integrable ub μ :=
    ((integrable_const _).indicator hV_m).add ((integrable_const _).indicator hB₂_m)
  have hub_eval : ∫ ω, ub ω ∂μ = (M + 1) * h * μ.real V - (1 / 4 : ℝ) * h * μ.real B₂ := by
    dsimp only [ub]
    rw [integral_add ((integrable_const _).indicator hV_m) ((integrable_const _).indicator hB₂_m),
        integral_indicator_const _ hV_m, integral_indicator_const _ hB₂_m,
        smul_eq_mul, smul_eq_mul]
    ring
  have hle_ub : ∫ ω, B₂.indicator (fun ω => X (τ ω) ω - X u ω) ω ∂μ ≤ ∫ ω, ub ω ∂μ := by
    refine integral_mono_ae hsum_int hub_int ?_
    have hall_jump : ∀ᵐ ω ∂μ, ∀ s ∈ Finset.Ico u n, |X (s + 1) ω - X s ω| ≤ K :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun s _ => hjump s
    filter_upwards [hall_jump, hBX] with ω hω_jump hω_BX
    by_cases hmem : ω ∈ B₂
    · simp only [Set.indicator_of_mem hmem, ub]
      have hXu_ge : (3 / 4 : ℝ) * h ≤ X u ω := hω_BX hmem.1
      have hge : u ≤ τ ω := stopTime_ge (P ω) u k
      have hle : τ ω ≤ n := by rw [← huk]; exact stopTime_le (P ω) u k
      by_cases hU : ω ∈ U_good
      · have hVω : ω ∈ V := ⟨hmem, hU⟩
        rw [Set.indicator_of_mem hVω]
        have hXτ_le : X (τ ω) ω ≤ L + K := by
          by_cases heq : τ ω = u
          · rw [heq]; have hlt : X u ω < L := hmem.2; linarith
          · have hgt : u < τ ω := lt_of_le_of_ne hge (Ne.symm heq)
            have hprev_lt : τ ω - 1 < τ ω := Nat.sub_lt (by omega) Nat.one_pos
            have hprev_ge : u ≤ τ ω - 1 := by omega
            have hnotP : ¬ P ω (τ ω - 1) := stopTime_before (P ω) u k (τ ω - 1) hprev_ge hprev_lt
            have hprev_ltL : X (τ ω - 1) ω < L := not_le.mp (not_or.mp hnotP).1
            have hj_prev : |X (τ ω) ω - X (τ ω - 1) ω| ≤ K := by
              have h1 := hω_jump (τ ω - 1) (Finset.mem_Ico.mpr ⟨hprev_ge, by omega⟩)
              rwa [Nat.sub_add_cancel (by omega)] at h1
            linarith [(abs_le.mp hj_prev).2]
        dsimp only [L] at hXτ_le
        nlinarith
      · have hVω : ω ∉ V := fun h => hU h.2
        rw [Set.indicator_of_notMem hVω, zero_add]
        -- Since ω ∉ U_good, we must have X (τ ω) ω ≤ h'
        have hex_le : ∃ s, u ≤ s ∧ s ≤ n ∧ X s ω ≤ h' := by
          by_contra hall
          push_neg at hall
          exact hU ⟨hmem.1, Or.inl hall⟩
        rcases hex_le with ⟨s, hs1, hs2, hs3⟩
        have hPτ : P ω (τ ω) :=
          stopTime_spec (P ω) u k ⟨s - u, by omega, Or.inr (by rwa [Nat.add_sub_of_le hs1])⟩
        have hXτ_le_h' : X (τ ω) ω ≤ h' := by
          rcases hPτ with hLτ | hh'τ
          · exfalso
            refine hU ⟨hmem.1, Or.inr ⟨τ ω, hge, hle, hLτ, fun s' hs'1 hs'2 => ?_⟩⟩
            rcases lt_or_eq_of_le hs'2 with hlt | rfl
            · exact not_le.mp (not_or.mp (stopTime_before (P ω) u k s' hs'1 hlt)).2
            · dsimp only [L, h'] at hLτ ⊢
              nlinarith
          · exact hh'τ
        dsimp only [h'] at hXτ_le_h'
        linarith
    · have hVω : ω ∉ V := fun h => hmem h.1
      simp only [Set.indicator_of_notMem hmem, ub, Set.indicator_of_notMem hVω, add_zero, le_rfl]
  have hB₂_bound : (1 / (4 * (M + 1))) * μ.real B₂ ≤ μ.real V := by
    have h1 : (1 / 4 : ℝ) * h * μ.real B₂ ≤ (M + 1) * h * μ.real V := by linarith
    have h2 : (1 / 4 : ℝ) * μ.real B₂ ≤ (M + 1) * μ.real V :=
      le_of_mul_le_mul_right (by linarith) hh
    have hM1 : 0 < M + 1 := by linarith
    rw [one_div, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < 4 * (M + 1))]
    linarith
  have hU_ge : μ.real B₁ + μ.real V ≤ μ.real U_good := by
    have hdisj' : Disjoint B₁ V := hB_disj.mono_right Set.inter_subset_left
    rw [← measureReal_union hdisj' hV_m]
    exact measureReal_mono (Set.union_subset hB₁_sub Set.inter_subset_right)
  have hB_sum : μ.real B₁ + μ.real B₂ = μ.real B := by
    rw [← measureReal_union hB_disj hB₂_m, hB_union]
  have hcoeff : (1 / (4 * (M + 1)) : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith : 0 < 4 * (M + 1))]
    linarith
  nlinarith [measureReal_nonneg (μ := μ) (s := B₁)]

lemma step3_stay_high (hX : Submartingale X ℱ μ)
    (hjump : ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K) (hK : 0 < K)
    {w n N : ℕ} (hwn : w ≤ n) (hnwN : n - w ≤ N) {h M : ℝ} (hh : 0 < h) (hM : 2 ≤ M)
    (hN : 8 * K ^ 2 * (N : ℝ) ≤ (M - 1 / 2) ^ 2 * h ^ 2)
    (C : Set Ω) (hC : MeasurableSet[ℱ w] C)
    (hCX : ∀ᵐ ω ∂μ, ω ∈ C → M * h ≤ X w ω) :
    (1 / 2 : ℝ) * μ.real C ≤
      μ.real (C ∩ {ω | ∀ s, w ≤ s → s ≤ n → h / 2 < X s ω}) := by
  classical
  set k : ℕ := n - w
  have hwk : w + k = n := Nat.add_sub_of_le hwn
  set c : ℝ := (M - 1 / 2) * h
  have hc_pos : 0 < c := by dsimp only [c]; nlinarith
  let Z : ℕ → Ω → ℝ := fun s ω => ∑ r ∈ Finset.Ico w s, ξFn μ ℱ X r ω
  have hZ_w : ∀ ω, Z w ω = 0 := fun ω => by simp [Z]
  have hZ_step : ∀ s, w ≤ s → ∀ ω, Z (s + 1) ω - Z s ω = ξFn μ ℱ X s ω := fun s hs ω => by
    simp only [Z, Nat.Ico_succ_right_eq_insert_Ico hs, Finset.sum_insert Finset.right_notMem_Ico]
    ring
  have hZ_sm : ∀ s, StronglyMeasurable[ℱ s] (Z s) := fun s => by
    dsimp only [Z]
    refine Finset.stronglyMeasurable_fun_sum _ fun r hr => ?_
    have hr_lt : r < s := (Finset.mem_Ico.mp hr).2
    exact (ξ_sm μ ℱ X hX r).mono (ℱ.mono (Nat.succ_le_of_lt hr_lt))
  have hZ_bdd : ∀ s, ∀ᵐ ω ∂μ, ‖Z s ω‖ ≤ 2 * K * (s : ℝ) := fun s => by
    have hall : ∀ᵐ ω ∂μ, ∀ r ∈ Finset.Ico w s, ‖ξFn μ ℱ X r ω‖ ≤ 2 * K :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun r _ => ξ_bdd μ ℱ X K hX hjump r
    filter_upwards [hall] with ω hω
    calc
      ‖Z s ω‖ ≤ ∑ r ∈ Finset.Ico w s, ‖ξFn μ ℱ X r ω‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.Ico w s, 2 * K := Finset.sum_le_sum hω
      _ = ((Finset.Ico w s).card : ℝ) * (2 * K) := by simp
      _ ≤ (s : ℝ) * (2 * K) := by
            have hcard : (Finset.Ico w s).card ≤ s := by simp
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith)
      _ = 2 * K * (s : ℝ) := by ring
  let C_good : Set Ω := C ∩ {ω | ∀ s, w ≤ s → s ≤ n → h / 2 < X s ω}
  let C_bad : Set Ω := C ∩ {ω | ∃ s, w ≤ s ∧ s ≤ n ∧ X s ω ≤ h / 2}
  have hCm : MeasurableSet C := ℱ.le w C hC
  have hC_bad_m : MeasurableSet C_bad := by
    have h1 : {ω | ∃ s, w ≤ s ∧ s ≤ n ∧ X s ω ≤ h / 2} =
        ⋃ s ∈ Finset.Icc w n, {ω | X s ω ≤ h / 2} := by
      ext ω; simp [Finset.mem_Icc, and_assoc]
    rw [show C_bad = C ∩ _ from rfl, h1]
    exact hCm.inter (Finset.measurableSet_biUnion _ fun s _ =>
      measurableSet_le (X_meas_m μ ℱ X hX s) measurable_const)
  have hdisj : Disjoint C_good C_bad := by
    rw [Set.disjoint_left]
    rintro ω ⟨_, hgood⟩ ⟨_, s, h1, h2, h3⟩
    exact (not_lt_of_ge h3) (hgood s h1 h2)
  have hunion : C_good ∪ C_bad = C := by
    ext ω
    simp only [Set.mem_union, C_good, C_bad, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    · intro h1
      by_cases hex : ∃ s, w ≤ s ∧ s ≤ n ∧ X s ω ≤ h / 2
      · exact Or.inr ⟨h1, hex⟩
      · refine Or.inl ⟨h1, fun s hs1 hs2 => ?_⟩
        by_contra hle
        exact hex ⟨s, hs1, hs2, not_lt.mp hle⟩
  have hsum_meas : μ.real C_good + μ.real C_bad = μ.real C := by
    rw [← measureReal_union hdisj hC_bad_m, hunion]
  -- Telescope Z^2
  let P : Ω → ℕ → Prop := fun ω s => Z s ω ≤ -c
  let τ : Ω → ℕ := fun ω => stopTime (P ω) w k
  let F : ℕ → Set Ω := fun i => C ∩ {ω | ∀ j ≤ i, -c < Z (w + j) ω}
  have hF_meas : ∀ i, MeasurableSet[ℱ (w + i)] (F i) := fun i => by
    have h1 : {ω | ∀ j ≤ i, -c < Z (w + j) ω} =
        ⋂ j ∈ Finset.range (i + 1), {ω | -c < Z (w + j) ω} := by
      ext ω; simp [Nat.lt_succ_iff]
    rw [show F i = C ∩ _ from rfl, h1]
    refine (ℱ.mono (Nat.le_add_right w i) C hC).inter ?_
    refine Finset.measurableSet_biInter _ fun j hj => ?_
    have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hle : w + j ≤ w + i := Nat.add_le_add_left hjle w
    exact ℱ.mono hle _ (measurableSet_lt measurable_const (hZ_sm (w + j)).measurable)
  have hterm_int : ∀ i ∈ Finset.range k,
      Integrable ((F i).indicator (fun ω => (Z (w + i + 1) ω) ^ 2 - (Z (w + i) ω) ^ 2)) μ := by
    intro i _
    have hFi_m : MeasurableSet (F i) := ℱ.le (w + i) _ (hF_meas i)
    have hsm : StronglyMeasurable
        ((F i).indicator (fun ω => (Z (w + i + 1) ω) ^ 2 - (Z (w + i) ω) ^ 2)) :=
      (((((hZ_sm (w + i + 1)).mono (ℱ.le _)).pow 2).sub
        (((hZ_sm (w + i)).mono (ℱ.le _)).pow 2))).indicator hFi_m
    let Bnd : ℝ := (2 * K * ((w + i + 1 : ℕ) : ℝ)) ^ 2 + (2 * K * ((w + i : ℕ) : ℝ)) ^ 2
    refine (integrable_const Bnd).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hZ_bdd (w + i + 1), hZ_bdd (w + i)] with ω h1 h2
    by_cases hmem : ω ∈ F i
    · simp only [Set.indicator_of_mem hmem, Real.norm_eq_abs]
      have hsq1 : (Z (w + i + 1) ω) ^ 2 ≤ (2 * K * ((w + i + 1 : ℕ) : ℝ)) ^ 2 := by
        have hnn1 : 0 ≤ 2 * K * ((w + i + 1 : ℕ) : ℝ) := by positivity
        exact sq_le_sq.mpr (by rw [abs_of_nonneg hnn1]; simpa [Real.norm_eq_abs] using h1)
      have hsq2 : (Z (w + i) ω) ^ 2 ≤ (2 * K * ((w + i : ℕ) : ℝ)) ^ 2 := by
        have hnn2 : 0 ≤ 2 * K * ((w + i : ℕ) : ℝ) := by positivity
        exact sq_le_sq.mpr (by rw [abs_of_nonneg hnn2]; simpa [Real.norm_eq_abs] using h2)
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (Z (w + i + 1) ω), sq_nonneg (Z (w + i) ω)]
    · simp only [Set.indicator_of_notMem hmem, norm_zero]
      positivity
  have hterm_le : ∀ i ∈ Finset.range k,
      ∫ ω, (F i).indicator (fun ω => (Z (w + i + 1) ω) ^ 2 - (Z (w + i) ω) ^ 2) ω ∂μ ≤
        4 * K ^ 2 * μ.real C := by
    intro i _
    have hFi := hF_meas i
    have hFi_m : MeasurableSet (F i) := ℱ.le (w + i) _ hFi
    let g : Ω → ℝ := (F i).indicator (fun ω => 2 * Z (w + i) ω)
    have hg_sm : StronglyMeasurable[ℱ (w + i)] g :=
      (stronglyMeasurable_const.mul (hZ_sm (w + i))).indicator hFi
    have hg_bdd : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ 4 * K * ((w + i : ℕ) : ℝ) := by
      filter_upwards [hZ_bdd (w + i)] with ω hω
      by_cases hmem : ω ∈ F i
      · simp only [g, Set.indicator_of_mem hmem, norm_mul, Real.norm_ofNat]
        linarith
      · simp only [g, Set.indicator_of_notMem hmem, norm_zero]
        positivity
    have h1_int : Integrable (fun ω => g ω * ξFn μ ℱ X (w + i) ω) μ :=
      (ξ_int μ ℱ X hX (w + i)).bdd_mul (hg_sm.mono (ℱ.le (w + i))).aestronglyMeasurable hg_bdd
    have h2_int : Integrable ((F i).indicator (fun ω => (ξFn μ ℱ X (w + i) ω) ^ 2)) μ := by
      have hsm := (((ξ_sm μ ℱ X hX (w + i)).mono (ℱ.le _)).pow 2).indicator hFi_m
      refine (integrable_const (4 * K ^ 2)).mono' hsm.aestronglyMeasurable ?_
      filter_upwards [ξ_bdd μ ℱ X K hX hjump (w + i)] with ω hω
      by_cases hmem : ω ∈ F i
      · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hsq : (ξFn μ ℱ X (w + i) ω) ^ 2 ≤ (2 * K) ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (by linarith : 0 ≤ 2 * K)]
          simpa [Real.norm_eq_abs] using hω)
        nlinarith
      · simp only [Set.indicator_of_notMem hmem, norm_zero]
        positivity
    have hdecomp : (F i).indicator (fun ω => (Z (w + i + 1) ω) ^ 2 - (Z (w + i) ω) ^ 2) =
        fun ω => g ω * ξFn μ ℱ X (w + i) ω +
          (F i).indicator (fun ω => (ξFn μ ℱ X (w + i) ω) ^ 2) ω := by
      funext ω
      by_cases hmem : ω ∈ F i
      · simp only [Set.indicator_of_mem hmem, g]
        have hs := hZ_step (w + i) (Nat.le_add_right w i) ω
        have hstep : Z (w + i + 1) ω = Z (w + i) ω + ξFn μ ℱ X (w + i) ω := by linarith
        rw [hstep]
        ring
      · simp only [Set.indicator_of_notMem hmem, g, zero_mul, zero_add]
    rw [hdecomp, integral_add h1_int h2_int,
        integral_mul_ξ_eq_zero μ ℱ X hX (w + i) g hg_sm _ hg_bdd, zero_add]
    have hconst : ∫ ω, C.indicator (fun _ => 4 * K ^ 2) ω ∂μ = 4 * K ^ 2 * μ.real C := by
      rw [integral_indicator_const _ hCm, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine integral_mono_ae h2_int ((integrable_const (4 * K ^ 2)).indicator hCm) ?_
    filter_upwards [ξ_bdd μ ℱ X K hX hjump (w + i)] with ω hω
    by_cases hmem : ω ∈ F i
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem.1]
      have hsq : (ξFn μ ℱ X (w + i) ω) ^ 2 ≤ (2 * K) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (by linarith : 0 ≤ 2 * K)]
        simpa [Real.norm_eq_abs] using hω)
      nlinarith
    · rw [Set.indicator_of_notMem hmem]
      exact Set.indicator_nonneg (fun _ _ => by positivity) ω
  have htel_eq : C.indicator (fun ω => (Z (τ ω) ω) ^ 2) =
      fun ω => ∑ i ∈ Finset.range k,
        (F i).indicator (fun ω => (Z (w + i + 1) ω) ^ 2 - (Z (w + i) ω) ^ 2) ω := by
    funext ω
    by_cases hmem : ω ∈ C
    · rw [Set.indicator_of_mem hmem]
      have ht := stopTime_telescope (P ω) w (fun s => (Z s ω) ^ 2) k
      rw [hZ_w ω, zero_pow two_ne_zero, sub_zero] at ht
      convert ht using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : ω ∈ F i ↔ ∀ j ≤ i, ¬ P ω (w + j) := by
        simp [F, P, hmem]
      by_cases hFi : ω ∈ F i
      · rw [Set.indicator_of_mem hFi, if_pos (hiff.mp hFi)]
      · rw [Set.indicator_of_notMem hFi, if_neg (mt hiff.mpr hFi)]
    · rw [Set.indicator_of_notMem hmem]
      symm
      refine Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun h => hmem h.1) _
  have hsum_int : Integrable (C.indicator (fun ω => (Z (τ ω) ω) ^ 2)) μ := by
    rw [htel_eq]
    exact integrable_finset_sum _ hterm_int
  have hupp : ∫ ω, C.indicator (fun ω => (Z (τ ω) ω) ^ 2) ω ∂μ ≤
      4 * K ^ 2 * (N : ℝ) * μ.real C := by
    rw [htel_eq, integral_finset_sum _ hterm_int]
    have h1 : ∑ i ∈ Finset.range k,
        ∫ ω, (F i).indicator (fun ω => (Z (w + i + 1) ω) ^ 2 - (Z (w + i) ω) ^ 2) ω ∂μ ≤
        (k : ℝ) * (4 * K ^ 2 * μ.real C) := by
      calc
        _ ≤ ∑ _i ∈ Finset.range k, 4 * K ^ 2 * μ.real C := Finset.sum_le_sum hterm_le
        _ = (k : ℝ) * (4 * K ^ 2 * μ.real C) := by simp
    have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnwN
    have hnn_fac : 0 ≤ 4 * K ^ 2 * μ.real C := by positivity
    nlinarith
  have hlow : c ^ 2 * μ.real C_bad ≤ ∫ ω, C.indicator (fun ω => (Z (τ ω) ω) ^ 2) ω ∂μ := by
    have hconst : ∫ ω, C_bad.indicator (fun _ => c ^ 2) ω ∂μ = c ^ 2 * μ.real C_bad := by
      rw [integral_indicator_const _ hC_bad_m, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine integral_mono_ae ((integrable_const (c ^ 2)).indicator hC_bad_m) hsum_int ?_
    have hall_d : ∀ᵐ ω ∂μ, ∀ r ∈ Finset.Ico w n, 0 ≤ μ[X (r + 1) - X r | ℱ r] ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun r _ => d_nonneg μ ℱ X hX r
    filter_upwards [hall_d, hCX] with ω hω_d hω_CX
    by_cases hmem : ω ∈ C_bad
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem.1]
      rcases hmem.2 with ⟨s, hs1, hs2, hs3⟩
      have hXw : M * h ≤ X w ω := hω_CX hmem.1
      have hZ_le : Z s ω ≤ X s ω - X w ω := by
        have htelX : X s ω - X w ω = ∑ r ∈ Finset.Ico w s, (X (r + 1) ω - X r ω) := by
          clear hs2 hs3
          induction s, hs1 using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
              rw [Nat.Ico_succ_right_eq_insert_Ico hm, Finset.sum_insert Finset.right_notMem_Ico]
              linarith
        rw [htelX]
        refine Finset.sum_le_sum fun r hr => ?_
        have hrmem : r ∈ Finset.Ico w n := Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hr).1, lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 hs2⟩
        have hd0 : 0 ≤ μ[X (r + 1) - X r | ℱ r] ω := hω_d r hrmem
        simp only [ξFn, Pi.sub_apply]
        linarith
      have hPs : P ω s := by
        change Z s ω ≤ -c
        dsimp only [c]
        linarith
      have hPτ : Z (τ ω) ω ≤ -c :=
        stopTime_spec (P ω) w k ⟨s - w, by omega, by rwa [Nat.add_sub_of_le hs1]⟩
      nlinarith
    · rw [Set.indicator_of_notMem hmem]
      exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) ω
  have hbad_le : μ.real C_bad ≤ (1 / 2 : ℝ) * μ.real C := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    have hcomb : c ^ 2 * μ.real C_bad ≤ (1 / 2 : ℝ) * c ^ 2 * μ.real C := by
      have hc_eq : c ^ 2 = (M - 1 / 2) ^ 2 * h ^ 2 := by dsimp only [c]; ring
      nlinarith [measureReal_nonneg (μ := μ) (s := C)]
    nlinarith
  linarith

lemma step23_avoid (hX : Submartingale X ℱ μ)
    (hjump : ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K) (hK : 0 < K)
    {u n N : ℕ} (hun : u ≤ n) (hnN : n - u ≤ N) {h M : ℝ} (hh : 0 < h) (h4K : 4 * K ≤ h)
    (hM : 2 ≤ M) (hN : 8 * K ^ 2 * (N : ℝ) ≤ (M - 1 / 2) ^ 2 * h ^ 2)
    (B : Set Ω) (hB : MeasurableSet[ℱ u] B)
    (hBX : ∀ᵐ ω ∂μ, ω ∈ B → (3 / 4 : ℝ) * h ≤ X u ω) :
    (1 / (8 * (M + 1))) * μ.real B ≤
      μ.real (B ∩ {ω | ∀ s, u ≤ s → s ≤ n → h / 2 < X s ω}) := by
  set L : ℝ := M * h
  set h' : ℝ := h / 2
  set S_avoid : Set Ω := {ω | ∀ s, u ≤ s → s ≤ n → h' < X s ω}
  set U_good : Set Ω := B ∩ {ω | (∀ s, u ≤ s → s ≤ n → h' < X s ω) ∨
      (∃ w, u ≤ w ∧ w ≤ n ∧ L ≤ X w ω ∧ ∀ s, u ≤ s → s ≤ w → h' < X s ω)}
  have hstep2 := step2_reach_high μ ℱ X K hX hjump hK hun hh h4K hM B hB hBX
  -- Partition U_good into U0 (never reaches L, stays > h') and C_w (first hits L at w while staying > h')
  set U₀ : Set Ω := B ∩ S_avoid ∩ {ω | ∀ s, u ≤ s → s ≤ n → X s ω < L}
  let C : ℕ → Set Ω := fun w =>
    B ∩ {ω | L ≤ X w ω ∧ (∀ s, u ≤ s → s < w → X s ω < L) ∧ (∀ s, u ≤ s → s ≤ w → h' < X s ω)}
  have hC_meas : ∀ w ∈ Finset.Icc u n, MeasurableSet[ℱ w] (C w) := fun w hw => by
    have huw : u ≤ w := (Finset.mem_Icc.mp hw).1
    have h1 : {ω | ∀ s, u ≤ s → s < w → X s ω < L} =
        ⋂ s ∈ Finset.Ico u w, {ω | X s ω < L} := by ext ω; simp [Finset.mem_Ico]
    have h2 : {ω | ∀ s, u ≤ s → s ≤ w → h' < X s ω} =
        ⋂ s ∈ Finset.Icc u w, {ω | h' < X s ω} := by ext ω; simp [Finset.mem_Icc]
    have hm_L : MeasurableSet[ℱ w] {ω | L ≤ X w ω} :=
      measurableSet_le measurable_const (X_meas μ ℱ X hX w)
    have hm_1 : MeasurableSet[ℱ w] {ω | ∀ s, u ≤ s → s < w → X s ω < L} := by
      rw [h1]
      refine Finset.measurableSet_biInter _ fun s hs => ?_
      have hsw : s ≤ w := le_of_lt (Finset.mem_Ico.mp hs).2
      exact ℱ.mono hsw _ (measurableSet_lt (X_meas μ ℱ X hX s) measurable_const)
    have hm_2 : MeasurableSet[ℱ w] {ω | ∀ s, u ≤ s → s ≤ w → h' < X s ω} := by
      rw [h2]
      refine Finset.measurableSet_biInter _ fun s hs => ?_
      have hsw : s ≤ w := (Finset.mem_Icc.mp hs).2
      exact ℱ.mono hsw _ (measurableSet_lt measurable_const (X_meas μ ℱ X hX s))
    have hset : C w = B ∩ ({ω | L ≤ X w ω} ∩
        ({ω | ∀ s, u ≤ s → s < w → X s ω < L} ∩ {ω | ∀ s, u ≤ s → s ≤ w → h' < X s ω})) := by
      ext ω; simp [C]
    rw [hset]
    exact (ℱ.mono huw B hB).inter (hm_L.inter (hm_1.inter hm_2))
  have hS_avoid_m : MeasurableSet S_avoid := by
    have h1 : S_avoid = ⋂ s ∈ Finset.Icc u n, {ω | h' < X s ω} := by ext ω; simp [S_avoid, Finset.mem_Icc]
    rw [h1]
    exact Finset.measurableSet_biInter _ fun s _ =>
      measurableSet_lt measurable_const (X_meas_m μ ℱ X hX s)
  have hU₀_m : MeasurableSet U₀ := by
    have h1 : {ω | ∀ s, u ≤ s → s ≤ n → X s ω < L} = ⋂ s ∈ Finset.Icc u n, {ω | X s ω < L} := by
      ext ω; simp [Finset.mem_Icc]
    rw [show U₀ = B ∩ S_avoid ∩ _ from rfl, h1]
    exact ((ℱ.le u B hB).inter hS_avoid_m).inter
      (Finset.measurableSet_biInter _ fun s _ =>
        measurableSet_lt (X_meas_m μ ℱ X hX s) measurable_const)
  have hC_disj : Set.PairwiseDisjoint (↑(Finset.Icc u n) : Set ℕ) C := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, hL₁, hbef₁, _⟩ ⟨_, hL₂, hbef₂, _⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (not_lt_of_ge hL₁) (hbef₂ w₁ (Finset.mem_Icc.mp hw₁).1 hlt)
    · exact (not_lt_of_ge hL₂) (hbef₁ w₂ (Finset.mem_Icc.mp hw₂).1 hgt)
  have hU₀_disj : Disjoint U₀ (⋃ w ∈ Finset.Icc u n, C w) := by
    rw [Set.disjoint_left]
    rintro ω ⟨⟨_, _⟩, hallL⟩ hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨w, hw, _, hLw, _, _⟩
    exact (not_lt_of_ge hLw) (hallL w (Finset.mem_Icc.mp hw).1 (Finset.mem_Icc.mp hw).2)
  have hU_sub : U_good ⊆ U₀ ∪ ⋃ w ∈ Finset.Icc u n, C w := by
    rintro ω ⟨hBω, hgood⟩
    by_cases hallL : ∀ s, u ≤ s → s ≤ n → X s ω < L
    · left
      rcases hgood with havoid | ⟨w, hw1, hw2, hLw, _⟩
      · exact ⟨⟨hBω, havoid⟩, hallL⟩
      · exact False.elim ((not_lt_of_ge hLw) (hallL w hw1 hw2))
    · right
      push_neg at hallL
      rcases hallL with ⟨w₀, hw₀1, hw₀2, hLw₀⟩
      classical
      have hex : ∃ w, u ≤ w ∧ L ≤ X w ω := ⟨w₀, hw₀1, hLw₀⟩
      set w := Nat.find hex
      have hw_spec : u ≤ w ∧ L ≤ X w ω := Nat.find_spec hex
      have hw_le : w ≤ w₀ := Nat.find_min' hex ⟨hw₀1, hLw₀⟩
      have hw_le_n : w ≤ n := hw_le.trans hw₀2
      have hbef : ∀ s, u ≤ s → s < w → X s ω < L := fun s hs1 hs2 => by
        by_contra hge
        exact Nat.find_min hex hs2 ⟨hs1, not_lt.mp hge⟩
      have havoid_w : ∀ s, u ≤ s → s ≤ w → h' < X s ω := by
        rcases hgood with havoid | ⟨w', hw'1, _, hLw', havoid'⟩
        · exact fun s hs1 hs2 => havoid s hs1 (hs2.trans hw_le_n)
        · have hw_le_w' : w ≤ w' := Nat.find_min' hex ⟨hw'1, hLw'⟩
          exact fun s hs1 hs2 => havoid' s hs1 (hs2.trans hw_le_w')
      exact Set.mem_iUnion₂.mpr ⟨w, Finset.mem_Icc.mpr ⟨hw_spec.1, hw_le_n⟩,
        hBω, hw_spec.2, hbef, havoid_w⟩
  have hU_meas_le : μ.real U_good ≤ μ.real U₀ + ∑ w ∈ Finset.Icc u n, μ.real (C w) := by
    calc
      μ.real U_good ≤ μ.real (U₀ ∪ ⋃ w ∈ Finset.Icc u n, C w) := measureReal_mono hU_sub
      _ = μ.real U₀ + μ.real (⋃ w ∈ Finset.Icc u n, C w) :=
            measureReal_union hU₀_disj (Finset.measurableSet_biUnion _ fun w hw =>
              ℱ.le w _ (hC_meas w hw)) (measure_ne_top μ _) (measure_ne_top μ _)
      _ = μ.real U₀ + ∑ w ∈ Finset.Icc u n, μ.real (C w) := by
            rw [measureReal_biUnion_finset hC_disj (fun w hw => ℱ.le w _ (hC_meas w hw))]
  -- Apply step 3 on each C w
  let G : ℕ → Set Ω := fun w => C w ∩ {ω | ∀ s, w ≤ s → s ≤ n → h' < X s ω}
  have hG_m : ∀ w ∈ Finset.Icc u n, MeasurableSet (G w) := fun w hw => by
    have h1 : {ω | ∀ s, w ≤ s → s ≤ n → h' < X s ω} = ⋂ s ∈ Finset.Icc w n, {ω | h' < X s ω} := by
      ext ω; simp [Finset.mem_Icc]
    rw [show G w = C w ∩ _ from rfl, h1]
    exact (ℱ.le w _ (hC_meas w hw)).inter (Finset.measurableSet_biInter _ fun s _ =>
      measurableSet_lt measurable_const (X_meas_m μ ℱ X hX s))
  have hG_ge : ∀ w ∈ Finset.Icc u n, (1 / 2 : ℝ) * μ.real (C w) ≤ μ.real (G w) := fun w hw => by
    have huw : u ≤ w := (Finset.mem_Icc.mp hw).1
    have hwn : w ≤ n := (Finset.mem_Icc.mp hw).2
    exact step3_stay_high μ ℱ X K hX hjump hK hwn (by omega) hh hM hN
      (C w) (hC_meas w hw) (ae_of_all μ fun ω hω => hω.2.1)
  have hG_sub : ∀ w ∈ Finset.Icc u n, G w ⊆ B ∩ S_avoid := fun w hw => by
    rintro ω ⟨⟨hBω, _, _, havoid1⟩, havoid2⟩
    refine ⟨hBω, fun s hs1 hs2 => ?_⟩
    rcases le_or_gt s w with hle | hgt
    · exact havoid1 s hs1 hle
    · exact havoid2 s (le_of_lt hgt) hs2
  have hG_disj : Set.PairwiseDisjoint (↑(Finset.Icc u n) : Set ℕ) G :=
    hC_disj.mono fun w => Set.inter_subset_left
  have hU₀_G_disj : Disjoint U₀ (⋃ w ∈ Finset.Icc u n, G w) :=
    hU₀_disj.mono_right (Set.iUnion₂_mono fun w _ => Set.inter_subset_left)
  have hfinal_sub : U₀ ∪ ⋃ w ∈ Finset.Icc u n, G w ⊆ B ∩ S_avoid :=
    Set.union_subset Set.inter_subset_left (Set.iUnion₂_subset hG_sub)
  have hlow : (1 / 2 : ℝ) * μ.real U_good ≤ μ.real (B ∩ S_avoid) := by
    calc
      (1 / 2 : ℝ) * μ.real U_good
          ≤ (1 / 2 : ℝ) * (μ.real U₀ + ∑ w ∈ Finset.Icc u n, μ.real (C w)) :=
              mul_le_mul_of_nonneg_left hU_meas_le (by norm_num)
      _ ≤ μ.real U₀ + ∑ w ∈ Finset.Icc u n, (1 / 2 : ℝ) * μ.real (C w) := by
              rw [mul_add, Finset.mul_sum]
              linarith [measureReal_nonneg (μ := μ) (s := U₀)]
      _ ≤ μ.real U₀ + ∑ w ∈ Finset.Icc u n, μ.real (G w) :=
              add_le_add le_rfl (Finset.sum_le_sum hG_ge)
      _ = μ.real U₀ + μ.real (⋃ w ∈ Finset.Icc u n, G w) := by
              rw [measureReal_biUnion_finset hG_disj hG_m]
      _ = μ.real (U₀ ∪ ⋃ w ∈ Finset.Icc u n, G w) :=
              (measureReal_union hU₀_G_disj (Finset.measurableSet_biUnion _ hG_m)
                (measure_ne_top μ _) (measure_ne_top μ _)).symm
      _ ≤ μ.real (B ∩ S_avoid) := measureReal_mono hfinal_sub
  have hM1 : 0 < M + 1 := by linarith
  calc
    (1 / (8 * (M + 1))) * μ.real B
        = (1 / 2 : ℝ) * ((1 / (4 * (M + 1))) * μ.real B) := by field_simp; ring
    _ ≤ (1 / 2 : ℝ) * μ.real U_good := mul_le_mul_of_nonneg_left hstep2 (by norm_num)
    _ ≤ μ.real (B ∩ S_avoid) := hlow

lemma scale_step (hX : Submartingale X ℱ μ)
    (hnn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ X n ω)
    (hjump : ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K)
    (hvar : ∀ n, ∀ᵐ ω ∂μ, v ≤ condVar (ℱ n) (X (n + 1) - X n) μ ω)
    (hK : 0 < K) (hv : 0 < v)
    {t t' n : ℕ} (htt' : t ≤ t') (ht'n : t' ≤ n) {h M : ℝ} (hh : 0 < h) (h4K : 4 * K ≤ h)
    (hM : 2 ≤ M)
    (htime1 : 2 * h ^ 2 ≤ v * ((t' - t : ℕ) : ℝ))
    (htime3 : 8 * K ^ 2 * ((n - t : ℕ) : ℝ) ≤ (M - 1 / 2) ^ 2 * h ^ 2) :
    μ.real {ω | ∃ s, t' ≤ s ∧ s ≤ n ∧ X s ω ≤ h / 2} ≤
      (1 - 1 / (16 * (M + 1))) * μ.real {ω | ∃ s, t ≤ s ∧ s ≤ n ∧ X s ω ≤ h} := by
  set E₁ : Set Ω := {ω | ∃ s, t ≤ s ∧ s ≤ n ∧ X s ω ≤ h}
  set E₂ : Set Ω := {ω | ∃ s, t' ≤ s ∧ s ≤ n ∧ X s ω ≤ h / 2}
  have hE₂_sub : E₂ ⊆ E₁ := by
    rintro ω ⟨s, hs1, hs2, hs3⟩
    exact ⟨s, htt'.trans hs1, hs2, by linarith⟩
  have hE₂_m : MeasurableSet E₂ := by
    have h1 : E₂ = ⋃ s ∈ Finset.Icc t' n, {ω | X s ω ≤ h / 2} := by
      ext ω; simp [E₂, Finset.mem_Icc, and_assoc]
    rw [h1]
    exact Finset.measurableSet_biUnion _ fun s _ =>
      measurableSet_le (X_meas_m μ ℱ X hX s) measurable_const
  -- Split E₁ into A = {X t ≤ h} and A' = E₁ \ A
  set A : Set Ω := {ω | X t ω ≤ h}
  have hA_meas : MeasurableSet[ℱ t] A := measurableSet_le (X_meas μ ℱ X hX t) measurable_const
  have hA_m : MeasurableSet A := ℱ.le t A hA_meas
  have hA_sub : A ⊆ E₁ := fun ω hω => ⟨t, le_rfl, htt'.trans ht'n, hω⟩
  set A' : Set Ω := E₁ \ A
  have hE₁_m : MeasurableSet E₁ := by
    have h1 : E₁ = ⋃ s ∈ Finset.Icc t n, {ω | X s ω ≤ h} := by
      ext ω; simp [E₁, Finset.mem_Icc, and_assoc]
    rw [h1]
    exact Finset.measurableSet_biUnion _ fun s _ =>
      measurableSet_le (X_meas_m μ ℱ X hX s) measurable_const
  have hA'_m : MeasurableSet A' := hE₁_m.diff hA_m
  -- Step 1 on A
  set G_left : Set Ω := A ∩ {ω | ∃ s, t ≤ s ∧ s ≤ t' ∧ (3 / 4 : ℝ) * h ≤ X s ω}
  have hstep1 : (1 / 2 : ℝ) * μ.real A ≤ μ.real G_left :=
    step1_escape μ ℱ X K v hX hnn hjump hvar hv htt' hh h4K htime1 A hA_meas
      (ae_of_all μ fun _ hω => hω)
  -- Partition G_left by first u ∈ [t, t'] with X u ≥ (3/4)*h
  let GLeft : ℕ → Set Ω := fun u =>
    A ∩ {ω | (3 / 4 : ℝ) * h ≤ X u ω ∧ ∀ s, t ≤ s → s < u → X s ω < (3 / 4 : ℝ) * h}
  have hGLeft_meas : ∀ u ∈ Finset.Icc t t', MeasurableSet[ℱ u] (GLeft u) := fun u hu => by
    have htu : t ≤ u := (Finset.mem_Icc.mp hu).1
    have h1 : {ω | ∀ s, t ≤ s → s < u → X s ω < (3 / 4 : ℝ) * h} =
        ⋂ s ∈ Finset.Ico t u, {ω | X s ω < (3 / 4 : ℝ) * h} := by ext ω; simp [Finset.mem_Ico]
    have hm1 : MeasurableSet[ℱ u] {ω | (3 / 4 : ℝ) * h ≤ X u ω} :=
      measurableSet_le measurable_const (X_meas μ ℱ X hX u)
    have hm2 : MeasurableSet[ℱ u] {ω | ∀ s, t ≤ s → s < u → X s ω < (3 / 4 : ℝ) * h} := by
      rw [h1]
      refine Finset.measurableSet_biInter _ fun s hs => ?_
      exact ℱ.mono (le_of_lt (Finset.mem_Ico.mp hs).2) _
        (measurableSet_lt (X_meas μ ℱ X hX s) measurable_const)
    have hset : GLeft u = A ∩ ({ω | (3 / 4 : ℝ) * h ≤ X u ω} ∩
        {ω | ∀ s, t ≤ s → s < u → X s ω < (3 / 4 : ℝ) * h}) := by ext ω; simp [GLeft]
    rw [hset]
    exact (ℱ.mono htu A hA_meas).inter (hm1.inter hm2)
  have hGLeft_disj : Set.PairwiseDisjoint (↑(Finset.Icc t t') : Set ℕ) GLeft := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, h1, hb1⟩ ⟨_, h2, hb2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (not_lt_of_ge h1) (hb2 u₁ (Finset.mem_Icc.mp hu₁).1 hlt)
    · exact (not_lt_of_ge h2) (hb1 u₂ (Finset.mem_Icc.mp hu₂).1 hgt)
  have hGLeft_union : (⋃ u ∈ Finset.Icc t t', GLeft u) = G_left := by
    ext ω
    simp only [Set.mem_iUnion₂, Finset.mem_Icc, GLeft, G_left, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, hAω, hXu, _⟩
      exact ⟨hAω, u, hu1, hu2, hXu⟩
    · rintro ⟨hAω, u₀, hu₀1, hu₀2, hXu₀⟩
      classical
      have hex : ∃ u, t ≤ u ∧ (3 / 4 : ℝ) * h ≤ X u ω := ⟨u₀, hu₀1, hXu₀⟩
      set u := Nat.find hex
      have hu_spec := Nat.find_spec hex
      have hu_le : u ≤ t' := (Nat.find_min' hex ⟨hu₀1, hXu₀⟩).trans hu₀2
      refine ⟨u, ⟨hu_spec.1, hu_le⟩, hAω, hu_spec.2, fun s hs1 hs2 => ?_⟩
      by_contra hge
      exact Nat.find_min hex hs2 ⟨hs1, not_lt.mp hge⟩
  -- Partition A' by first u ∈ (t, n] with X u ≤ h
  let AR : ℕ → Set Ω := fun u =>
    {ω | X u ω ≤ h ∧ ∀ s, t ≤ s → s < u → h < X s ω}
  have hAR_meas : ∀ u ∈ Finset.Ioc t n, MeasurableSet[ℱ u] (AR u) := fun u hu => by
    have h1 : {ω | ∀ s, t ≤ s → s < u → h < X s ω} =
        ⋂ s ∈ Finset.Ico t u, {ω | h < X s ω} := by ext ω; simp [Finset.mem_Ico]
    have hm1 : MeasurableSet[ℱ u] {ω | X u ω ≤ h} :=
      measurableSet_le (X_meas μ ℱ X hX u) measurable_const
    have hm2 : MeasurableSet[ℱ u] {ω | ∀ s, t ≤ s → s < u → h < X s ω} := by
      rw [h1]
      refine Finset.measurableSet_biInter _ fun s hs => ?_
      exact ℱ.mono (le_of_lt (Finset.mem_Ico.mp hs).2) _
        (measurableSet_lt measurable_const (X_meas μ ℱ X hX s))
    have hset : AR u = {ω | X u ω ≤ h} ∩ {ω | ∀ s, t ≤ s → s < u → h < X s ω} := by
      ext ω; simp [AR]
    rw [hset]
    exact hm1.inter hm2
  have hAR_disj : Set.PairwiseDisjoint (↑(Finset.Ioc t n) : Set ℕ) AR := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, hb1⟩ ⟨h2, hb2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (not_lt_of_ge h1) (hb2 u₁ (le_of_lt (Finset.mem_Ioc.mp hu₁).1) hlt)
    · exact (not_lt_of_ge h2) (hb1 u₂ (le_of_lt (Finset.mem_Ioc.mp hu₂).1) hgt)
  have hAR_union : (⋃ u ∈ Finset.Ioc t n, AR u) = A' := by
    ext ω
    simp only [Set.mem_iUnion₂, Finset.mem_Ioc, AR, A', E₁, A, Set.mem_diff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, hXu, hbef⟩
      exact ⟨⟨u, le_of_lt hu1, hu2, hXu⟩, not_le.mpr (hbef t le_rfl hu1)⟩
    · rintro ⟨⟨u₀, hu₀1, hu₀2, hXu₀⟩, hnotA⟩
      classical
      have hex : ∃ u, t ≤ u ∧ X u ω ≤ h := ⟨u₀, hu₀1, hXu₀⟩
      set u := Nat.find hex
      have hu_spec := Nat.find_spec hex
      have hu_le : u ≤ n := (Nat.find_min' hex ⟨hu₀1, hXu₀⟩).trans hu₀2
      have htu : t < u := by
        refine lt_of_le_of_ne hu_spec.1 ?_
        intro heq
        have hXu : X u ω ≤ h := hu_spec.2
        rw [← heq] at hXu
        exact hnotA hXu
      refine ⟨u, ⟨htu, hu_le⟩, hu_spec.2, fun s hs1 hs2 => ?_⟩
      by_contra hle
      exact Nat.find_min hex hs2 ⟨hs1, not_lt.mp hle⟩
  -- Apply step23_avoid to every piece GL u and AR u
  let avoid : ℕ → Set Ω := fun u => {ω | ∀ s, u ≤ s → s ≤ n → h / 2 < X s ω}
  have havoid_m : ∀ u, MeasurableSet (avoid u) := fun u => by
    have h1 : avoid u = ⋂ s ∈ Finset.Icc u n, {ω | h / 2 < X s ω} := by
      ext ω; simp [avoid, Finset.mem_Icc]
    rw [h1]
    exact Finset.measurableSet_biInter _ fun s _ =>
      measurableSet_lt measurable_const (X_meas_m μ ℱ X hX s)
  have hGLeft_avoid : ∀ u ∈ Finset.Icc t t',
      (1 / (8 * (M + 1))) * μ.real (GLeft u) ≤ μ.real (GLeft u ∩ avoid u) := fun u hu => by
    have hu1 : t ≤ u := (Finset.mem_Icc.mp hu).1
    have hu2 : u ≤ t' := (Finset.mem_Icc.mp hu).2
    exact step23_avoid μ ℱ X K hX hjump hK (hu2.trans ht'n) (by omega) hh h4K hM htime3
      (GLeft u) (hGLeft_meas u hu) (ae_of_all μ fun ω hω => hω.2.1)
  have hAR_avoid : ∀ u ∈ Finset.Ioc t n,
      (1 / (8 * (M + 1))) * μ.real (AR u) ≤ μ.real (AR u ∩ avoid u) := fun u hu => by
    have hu1 : t < u := (Finset.mem_Ioc.mp hu).1
    have hu2 : u ≤ n := (Finset.mem_Ioc.mp hu).2
    refine step23_avoid μ ℱ X K hX hjump hK hu2 (by omega) hh h4K hM htime3
      (AR u) (hAR_meas u hu) ?_
    filter_upwards [hjump (u - 1)] with ω hj hω
    have hprev : h < X (u - 1) ω := hω.2 (u - 1) (by omega) (by omega)
    have hj' : |X u ω - X (u - 1) ω| ≤ K := by rwa [Nat.sub_add_cancel (by omega)] at hj
    linarith [(abs_le.mp hj').1]
  have hGLeft_in_diff : ∀ u ∈ Finset.Icc t t', GLeft u ∩ avoid u ⊆ E₁ \ E₂ := fun u hu => by
    rintro ω ⟨hGLeftω, hav⟩
    refine ⟨hA_sub hGLeftω.1, ?_⟩
    rintro ⟨s, hs1, hs2, hs3⟩
    exact (not_lt_of_ge hs3) (hav s ((Finset.mem_Icc.mp hu).2.trans hs1) hs2)
  have hAR_in_diff : ∀ u ∈ Finset.Ioc t n, AR u ∩ avoid u ⊆ E₁ \ E₂ := fun u hu => by
    rintro ω ⟨hARω, hav⟩
    refine ⟨⟨u, le_of_lt (Finset.mem_Ioc.mp hu).1, (Finset.mem_Ioc.mp hu).2, hARω.1⟩, ?_⟩
    rintro ⟨s, hs1, hs2, hs3⟩
    rcases lt_or_ge s u with hlt | hge
    · have hgt : h < X s ω := hARω.2 s (htt'.trans hs1) hlt
      linarith
    · exact (not_lt_of_ge hs3) (hav s hge hs2)
  have hL_tot : (1 / (8 * (M + 1))) * μ.real G_left ≤
      μ.real (⋃ u ∈ Finset.Icc t t', GLeft u ∩ avoid u) := by
    rw [← hGLeft_union,
        measureReal_biUnion_finset hGLeft_disj (fun u hu => ℱ.le u _ (hGLeft_meas u hu)),
        Finset.mul_sum,
        measureReal_biUnion_finset (hGLeft_disj.mono fun u => Set.inter_subset_left)
          (fun u hu => (ℱ.le u _ (hGLeft_meas u hu)).inter (havoid_m u))]
    exact Finset.sum_le_sum hGLeft_avoid
  have hR_tot : (1 / (8 * (M + 1))) * μ.real A' ≤
      μ.real (⋃ u ∈ Finset.Ioc t n, AR u ∩ avoid u) := by
    rw [← hAR_union,
        measureReal_biUnion_finset hAR_disj (fun u hu => ℱ.le u _ (hAR_meas u hu)),
        Finset.mul_sum,
        measureReal_biUnion_finset (hAR_disj.mono fun u => Set.inter_subset_left)
          (fun u hu => (ℱ.le u _ (hAR_meas u hu)).inter (havoid_m u))]
    exact Finset.sum_le_sum hAR_avoid
  have hLR_disj : Disjoint (⋃ u ∈ Finset.Icc t t', GLeft u ∩ avoid u)
      (⋃ u ∈ Finset.Ioc t n, AR u ∩ avoid u) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    rcases Set.mem_iUnion₂.mp h1 with ⟨u, _, ⟨hAω, _⟩, _⟩
    rcases Set.mem_iUnion₂.mp h2 with ⟨w, hw, hARω, _⟩
    have hnotA : ω ∈ A' := hAR_union ▸ Set.mem_iUnion₂.mpr ⟨w, hw, hARω⟩
    exact hnotA.2 hAω
  have hLR_sub : (⋃ u ∈ Finset.Icc t t', GLeft u ∩ avoid u) ∪
      (⋃ u ∈ Finset.Ioc t n, AR u ∩ avoid u) ⊆ E₁ \ E₂ :=
    Set.union_subset (Set.iUnion₂_subset hGLeft_in_diff) (Set.iUnion₂_subset hAR_in_diff)
  have hdiff_ge : (1 / (16 * (M + 1))) * μ.real E₁ ≤ μ.real (E₁ \ E₂) := by
    have hE₁_eq : μ.real E₁ = μ.real A + μ.real A' := by
      have h1 : A ∪ A' = E₁ := Set.union_diff_cancel hA_sub
      rw [← h1, measureReal_union disjoint_sdiff_self_right hA'_m]
    have hcomb1 : (1 / 2 : ℝ) * μ.real E₁ ≤ μ.real G_left + μ.real A' := by
      rw [hE₁_eq]
      linarith [measureReal_nonneg (μ := μ) (s := A')]
    have hcomb2 : (1 / (8 * (M + 1))) * (μ.real G_left + μ.real A') ≤ μ.real (E₁ \ E₂) := by
      calc
        (1 / (8 * (M + 1))) * (μ.real G_left + μ.real A')
            = (1 / (8 * (M + 1))) * μ.real G_left + (1 / (8 * (M + 1))) * μ.real A' := by ring
        _ ≤ μ.real (⋃ u ∈ Finset.Icc t t', GLeft u ∩ avoid u) +
            μ.real (⋃ u ∈ Finset.Ioc t n, AR u ∩ avoid u) := add_le_add hL_tot hR_tot
        _ = μ.real ((⋃ u ∈ Finset.Icc t t', GLeft u ∩ avoid u) ∪
            (⋃ u ∈ Finset.Ioc t n, AR u ∩ avoid u)) :=
              (measureReal_union hLR_disj
                (Finset.measurableSet_biUnion _ fun u hu =>
                  (ℱ.le u _ (hAR_meas u hu)).inter (havoid_m u))
                (measure_ne_top μ _) (measure_ne_top μ _)).symm
        _ ≤ μ.real (E₁ \ E₂) := measureReal_mono hLR_sub
    have hM1 : 0 < M + 1 := by linarith
    have hpos : (0 : ℝ) ≤ 1 / (8 * (M + 1)) := by positivity
    calc
      (1 / (16 * (M + 1))) * μ.real E₁
          = (1 / (8 * (M + 1))) * ((1 / 2 : ℝ) * μ.real E₁) := by field_simp; ring
      _ ≤ (1 / (8 * (M + 1))) * (μ.real G_left + μ.real A') :=
            mul_le_mul_of_nonneg_left hcomb1 hpos
      _ ≤ μ.real (E₁ \ E₂) := hcomb2
  rw [measureReal_sdiff hE₂_sub hE₂_m (measure_ne_top μ _)] at hdiff_ge
  linarith

lemma q1_aux (hX : Submartingale X ℱ μ)
    (hnn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ X n ω)
    (hjump : ∀ n, ∀ᵐ ω ∂μ, |X (n + 1) ω - X n ω| ≤ K)
    (hvar : ∀ n, ∀ᵐ ω ∂μ, v ≤ condVar (ℱ n) (X (n + 1) - X n) μ ω)
    (hK : 0 < K) (hv : 0 < v) (a : ℝ) :
    Tendsto (fun n => μ.real {ω | X n ω < a}) atTop (nhds 0) := by
  set R₀ : ℝ := max (max a (4 * K)) 1
  have haR : a ≤ R₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have h4KR : 4 * K ≤ R₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have h1R : 1 ≤ R₀ := le_max_right _ _
  have hRpos : 0 < R₀ := by linarith
  set D : ℕ := Nat.ceil (8 * R₀ ^ 2 / (3 * v)) + 1
  have hD_pos : 0 < D := Nat.succ_pos _
  have hD_ge : 8 * R₀ ^ 2 ≤ 3 * v * (D : ℝ) := by
    have h1 : 8 * R₀ ^ 2 / (3 * v) ≤ (D : ℝ) := by
      have hceil : 8 * R₀ ^ 2 / (3 * v) ≤ (Nat.ceil (8 * R₀ ^ 2 / (3 * v)) : ℝ) := Nat.le_ceil _
      have hinc : (Nat.ceil (8 * R₀ ^ 2 / (3 * v)) : ℝ) ≤ (D : ℝ) := by
        dsimp only [D]
        push_cast
        linarith
      exact hceil.trans hinc
    linarith [(div_le_iff₀ (by positivity : 0 < 3 * v)).mp h1]
  set M : ℝ := 2 + Real.sqrt (8 * K ^ 2 * (D : ℝ) / R₀ ^ 2)
  have hM2 : 2 ≤ M := by
    have : 0 ≤ Real.sqrt (8 * K ^ 2 * (D : ℝ) / R₀ ^ 2) := Real.sqrt_nonneg _
    linarith
  have hM_sq : 8 * K ^ 2 * (D : ℝ) ≤ (M - 1 / 2) ^ 2 * R₀ ^ 2 := by
    have harg_nn : 0 ≤ 8 * K ^ 2 * (D : ℝ) / R₀ ^ 2 := by positivity
    have hsq : Real.sqrt (8 * K ^ 2 * (D : ℝ) / R₀ ^ 2) ^ 2 = 8 * K ^ 2 * (D : ℝ) / R₀ ^ 2 :=
      Real.sq_sqrt harg_nn
    have hle : Real.sqrt (8 * K ^ 2 * (D : ℝ) / R₀ ^ 2) ≤ M - 1 / 2 := by linarith
    have hsq_le : 8 * K ^ 2 * (D : ℝ) / R₀ ^ 2 ≤ (M - 1 / 2) ^ 2 := by
      rw [← hsq]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    exact (div_le_iff₀ (sq_pos_of_pos hRpos)).mp hsq_le
  set q : ℝ := 1 - 1 / (16 * (M + 1))
  have hq_nn : 0 ≤ q := by
    have : (1 : ℝ) / (16 * (M + 1)) ≤ 1 := by
      rw [div_le_one (by linarith : 0 < 16 * (M + 1))]
      linarith
    linarith
  have hq_lt : q < 1 := by
    have : 0 < (1 : ℝ) / (16 * (M + 1)) := by positivity
    linarith
  -- Key bound: for any m and any n ≥ 4^m * D, μ.real {X n < a} ≤ q^m
  have hmain_bound : ∀ m n : ℕ, 4 ^ m * D ≤ n → μ.real {ω | X n ω < a} ≤ q ^ m := by
    intro m n hn
    have hind : ∀ j ≤ m,
        μ.real {ω | ∃ s, n - 4 ^ (m - j) * D ≤ s ∧ s ≤ n ∧ X s ω ≤ (2 : ℝ) ^ (m - j) * R₀} ≤
          q ^ j := by
      intro j
      induction j with
      | zero =>
          intro _
          rw [pow_zero]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      | succ j ih =>
          intro hjm
          have hjm' : j ≤ m := Nat.le_of_succ_le hjm
          have hprev := ih hjm'
          set r : ℕ := m - (j + 1)
          have hmj : m - j = r + 1 := by omega
          set t : ℕ := n - 4 ^ (r + 1) * D
          set t' : ℕ := n - 4 ^ r * D
          set h : ℝ := (2 : ℝ) ^ (r + 1) * R₀
          have h4r_le : 4 ^ (r + 1) * D ≤ n := by
            have : 4 ^ (r + 1) ≤ 4 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
            exact (Nat.mul_le_mul_right D this).trans hn
          have htt' : t ≤ t' := by
            have : 4 ^ r * D ≤ 4 ^ (r + 1) * D :=
              Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide) (Nat.le_succ r))
            omega
          have ht'n : t' ≤ n := Nat.sub_le n _
          have hhh : 0 < h := by positivity
          have h4Kh : 4 * K ≤ h := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num)
            nlinarith
          have hdiff_t : t' - t = 3 * 4 ^ r * D := by
            have h1 : 4 ^ (r + 1) * D = 4 * (4 ^ r * D) := by rw [pow_succ']; ring
            have h2 : 3 * 4 ^ r * D = 3 * (4 ^ r * D) := by ring
            omega
          have hdiff_nt : n - t = 4 ^ (r + 1) * D := by omega
          have htime1 : 2 * h ^ 2 ≤ v * ((t' - t : ℕ) : ℝ) := by
            rw [hdiff_t]
            push_cast
            have hsq : h ^ 2 = 4 * (4 : ℝ) ^ r * R₀ ^ 2 := by
              dsimp only [h]
              have h2 : ((2 : ℝ) ^ (r + 1)) ^ 2 = 4 * (4 : ℝ) ^ r := by
                rw [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ']
              rw [mul_pow, h2]
            rw [hsq]
            have h4r_nn : (0 : ℝ) ≤ (4 : ℝ) ^ r := by positivity
            nlinarith
          have htime3 : 8 * K ^ 2 * ((n - t : ℕ) : ℝ) ≤ (M - 1 / 2) ^ 2 * h ^ 2 := by
            rw [hdiff_nt]
            push_cast
            have hsq : h ^ 2 = (4 : ℝ) ^ (r + 1) * R₀ ^ 2 := by
              dsimp only [h]
              rw [mul_pow, ← pow_mul, mul_comm (r + 1) 2, pow_mul]
              norm_num
            rw [hsq]
            have h4r_nn : (0 : ℝ) ≤ (4 : ℝ) ^ (r + 1) := by positivity
            nlinarith
          have hhalf : h / 2 = (2 : ℝ) ^ r * R₀ := by
            dsimp only [h]
            rw [pow_succ]
            ring
          have hstep := scale_step μ ℱ X K v hX hnn hjump hvar hK hv htt' ht'n hhh h4Kh hM2
            htime1 htime3
          rw [hhalf] at hstep
          rw [hmj] at hprev
          calc
            μ.real {ω | ∃ s, t' ≤ s ∧ s ≤ n ∧ X s ω ≤ (2 : ℝ) ^ r * R₀}
                ≤ q * μ.real {ω | ∃ s, t ≤ s ∧ s ≤ n ∧ X s ω ≤ h} := hstep
            _ ≤ q * q ^ j := mul_le_mul_of_nonneg_left hprev hq_nn
            _ = q ^ (j + 1) := by rw [pow_succ']
    have hm := hind m le_rfl
    simp only [Nat.sub_self, pow_zero, one_mul] at hm
    refine le_trans (measureReal_mono ?_) hm
    intro ω hω
    exact ⟨n, Nat.sub_le n D, le_rfl, le_trans (le_of_lt hω) haR⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun m : ℕ => q ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
  rcases (Metric.tendsto_atTop.mp hlim ε hε) with ⟨m, hm⟩
  refine ⟨4 ^ m * D, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hqm : q ^ m < ε := by
    have := hm m le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nn m)] at this
  exact lt_of_le_of_lt (hmain_bound m n hn) hqm

end SubmSetup

theorem q1_main :
    ∀ {Ω : Type} [m : MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m)
      (X : ℕ → Ω → ℝ) (K v : ℝ),
      OMA.S_mo_492357_c3.IsBoundedJumpSubmartingale μ ℱ X K v →
      ∀ a : ℝ, Tendsto (fun n => μ.real {ω | X n ω < a}) atTop (nhds 0) := by
  intro Ω m μ _ ℱ X K v ⟨hX, hnn, hjump, hv, hvar⟩ a
  refine q1_aux μ ℱ X (max K 1) v hX hnn ?_ hvar (by positivity) hv a
  intro n
  filter_upwards [hjump n] with ω hω
  exact hω.trans (le_max_left _ _)

end Q1

/-! Part 2: Counterexample to the `O((a + 1) / √n)` small-ball bound

Reused from `mo-492357-c2`.
-/

namespace Walk492357

abbrev Ω := ℕ → Bool
abbrev coin := (PMF.uniformOfFintype Bool).toMeasure
abbrev μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => coin)

def sign (b : Bool) : ℝ := if b then 1 else -1
def ξ (n : ℕ) (ω : Ω) := sign (ω n)

lemma sign_meas : Measurable sign := measurable_of_countable sign

lemma ξ_meas (n : ℕ) : StronglyMeasurable (ξ n) :=
  (sign_meas.comp (measurable_pi_apply n)).stronglyMeasurable

def F := Filtration.natural ξ ξ_meas

lemma ξ_cases (n : ℕ) (ω : Ω) : ξ n ω = 1 ∨ ξ n ω = -1 := by
  simp only [ξ, sign]
  split <;> simp

lemma ξ_bound (n : ℕ) : ∀ᵐ ω ∂μ, ‖ξ n ω‖ ≤ (1 : ℝ) := by
  apply ae_of_all
  intro ω
  rcases ξ_cases n ω with h | h <;> simp [h]

lemma ξ_zero (n : ℕ) : μ[ξ (n + 1) | F n] =ᵐ[μ] fun _ => (0 : ℝ) := by
  have hind : iIndepFun ξ μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ => sign) (fun _ => sign_meas)
  have hz : (∫ ω, ξ (n + 1) ω ∂μ) = 0 := by
    change (∫ ω, sign (ω (n + 1)) ∂μ) = 0
    rw [← integral_map (measurable_pi_apply (n + 1)).aemeasurable
      sign_meas.aestronglyMeasurable, Measure.infinitePi_map_eval, PMF.integral_eq_sum]
    simp [sign, PMF.uniformOfFintype_apply]
  have he := hind.condExp_natural_ae_eq_of_lt ξ_meas (Nat.lt_succ_self n)
  rw [hz] at he
  exact he

lemma average (n : ℕ) (f g : Ω → ℝ)
    (mf : Measurable[F n] f) (mg : Measurable[F n] g)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    μ[(fun ω => if ξ (n + 1) ω = 1 then f ω else g ω) | F n] =ᵐ[μ]
      fun ω => (f ω + g ω) / 2 := by
  let a := fun ω => (f ω + g ω) / 2
  let b := fun ω => (f ω - g ω) / 2
  have ha : Integrable a μ := (hf.add hg).div_const 2
  have hb : Integrable b μ := (hf.sub hg).div_const 2
  have ma : StronglyMeasurable[F n] a := ((mf.add mg).div_const 2).stronglyMeasurable
  have mb : StronglyMeasurable[F n] b := ((mf.sub mg).div_const 2).stronglyMeasurable
  have hc : Integrable (b * ξ (n + 1)) μ :=
    hb.mul_bdd (ξ_meas _).aestronglyMeasurable (ξ_bound _)
  have hi : Integrable (ξ (n + 1)) μ :=
    (integrable_const (1 : ℝ)).mono' (ξ_meas _).aestronglyMeasurable (ξ_bound _)
  have he : (fun ω => if ξ (n + 1) ω = 1 then f ω else g ω) = a + b * ξ (n + 1) := by
    funext ω
    rcases ξ_cases (n + 1) ω with h | h <;> norm_num [h, a, b] <;> ring
  rw [he]
  refine (condExp_add ha hc (F n)).trans ?_
  rw [condExp_of_stronglyMeasurable (F.le n) ma ha]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left mb hc hi, ξ_zero n] with ω he hz
  rw [Pi.add_apply, he, Pi.mul_apply, hz, mul_zero, add_zero]

abbrev Rule := ℝ → Bool
abbrev Plan := ℕ → Rule

def d (p : Rule) (x : ℝ) : ℝ := if p x then 1 else 250
def mid (p : Rule) (x : ℝ) := max x (d p x)
def up (p : Rule) (x : ℝ) := mid p x + d p x
def down (p : Rule) (x : ℝ) := mid p x - d p x

lemma d_bounds (p : Rule) (x : ℝ) : 1 ≤ d p x ∧ d p x ≤ 250 := by
  unfold d
  split <;> norm_num

def X (p : Plan) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n + 1, ω => if ξ (n + 1) ω = 1 then up (p n) (X p n ω) else down (p n) (X p n ω)

variable (p : Plan)

lemma X_step (n : ℕ) (ω : Ω) :
    X p (n + 1) ω = mid (p n) (X p n ω) + d (p n) (X p n ω) * ξ (n + 1) ω := by
  rw [X]
  rcases ξ_cases (n + 1) ω with h | h <;> norm_num [h, up, down, sub_eq_add_neg]

lemma X_nn (n : ℕ) (ω : Ω) : 0 ≤ X p n ω := by
  cases n with
  | zero => simp [X]
  | succ n =>
    have hd := (d_bounds (p n) (X p n ω)).1
    have hm : d (p n) (X p n ω) ≤ mid (p n) (X p n ω) := le_max_right _ _
    rw [X]
    unfold up down
    split <;> linarith

lemma X_jump (n : ℕ) (ω : Ω) : |X p (n + 1) ω - X p n ω| ≤ 500 := by
  have hd := d_bounds (p n) (X p n ω)
  have hx := X_nn p n ω
  rw [X, abs_le]
  unfold up down mid
  split <;> rw [max_def] <;> split <;> constructor <;> linarith

lemma X_bound (n : ℕ) (ω : Ω) : X p n ω ≤ 500 * (n : ℝ) := by
  induction n with
  | zero => simp [X]
  | succ n ih =>
    push_cast
    linarith [(abs_le.mp (X_jump p n ω)).2]

lemma good (n : ℕ) (h : ℝ → ℝ) :
    Measurable[F n] (fun ω => h (X p n ω)) ∧ Integrable (fun ω => h (X p n ω)) μ := by
  induction n generalizing h with
  | zero =>
    simp only [X]
    exact ⟨measurable_const, integrable_const _⟩
  | succ n ih =>
    have hu := ih (fun x => h (up (p n) x))
    have hl := ih (fun x => h (down (p n) x))
    have hm : StronglyMeasurable[F (n + 1)] (ξ (n + 1)) :=
      Filtration.stronglyAdapted_natural ξ_meas (n + 1)
    have hs : MeasurableSet[F (n + 1)] {ω | ξ (n + 1) ω = 1} :=
      measurableSet_eq_fun hm.measurable measurable_const
    simp only [X, apply_ite h]
    exact ⟨Measurable.ite hs (hu.1.mono (F.mono (Nat.le_succ n)) le_rfl)
      (hl.1.mono (F.mono (Nat.le_succ n)) le_rfl),
      Integrable.piecewise (s := {ω | ξ (n + 1) ω = 1}) (F.le _ _ hs)
        hu.2.integrableOn hl.2.integrableOn⟩

lemma next_avg (n : ℕ) (h : ℝ → ℝ) :
    μ[(fun ω => h (X p (n + 1) ω)) | F n] =ᵐ[μ] fun ω =>
      (h (up (p n) (X p n ω)) + h (down (p n) (X p n ω))) / 2 := by
  have hu := good p n (fun x => h (up (p n) x))
  have hl := good p n (fun x => h (down (p n) x))
  simp only [X, apply_ite h]
  exact average n _ _ hu.1 hl.1 hu.2 hl.2

lemma drift (n : ℕ) :
    μ[X p (n + 1) | F n] =ᵐ[μ] fun ω => mid (p n) (X p n ω) := by
  refine (next_avg p n id).trans (ae_of_all μ fun ω => ?_)
  simp only [id, up, down]
  ring

lemma subm : Submartingale (X p) F μ := by
  refine submartingale_nat (fun i => (good p i id).1.stronglyMeasurable)
    (fun i => (good p i id).2) (fun i => ?_)
  filter_upwards [drift p i] with ω he
  rw [he]
  exact le_max_left _ _

lemma variance_bound (n : ℕ) :
    ∀ᵐ ω ∂μ, 1 ≤ condVar (F n) (X p (n + 1) - X p n) μ ω := by
  let v := fun ω => d (p n) (X p n ω) ^ 2
  have hv := good p n (fun x => d (p n) x ^ 2)
  have he : ((X p (n + 1) - X p n) - μ[X p (n + 1) - X p n | F n]) ^ 2 =ᵐ[μ] v := by
    have hs := condExp_sub (good p (n + 1) id).2 (good p n id).2 (F n)
    change μ[X p (n + 1) - X p n | F n] =ᵐ[μ] μ[X p (n + 1) | F n] - μ[X p n | F n] at hs
    have hx : μ[X p n | F n] = X p n :=
      condExp_of_stronglyMeasurable (F.le n) (subm p |>.stronglyAdapted n) (good p n id).2
    rw [hx] at hs
    filter_upwards [hs, drift p n] with ω h₁ h₂
    simp only [Pi.pow_apply, Pi.sub_apply, h₁, h₂, X_step, v]
    rcases ξ_cases (n + 1) ω with h | h <;> rw [h] <;> ring
  have hc : μ[v | F n] = v :=
    condExp_of_stronglyMeasurable (F.le n) hv.1.stronglyMeasurable hv.2
  unfold condVar
  filter_upwards [condExp_congr_ae (m := F n) he] with ω hω
  rw [hω, hc]
  exact one_le_pow₀ (d_bounds _ _).1

def inner (r t x : ℝ) := 92 * r ^ 2 - 4 * x ^ 2 + 8 * t
def outer (r t x : ℝ) := 90 * r ^ 2 - r * x + x ^ 2 / 500 - 100 * t
def cut (r t x : ℝ) := if x ≤ 200 * r then outer r t x else 0
def V (r t x : ℝ) := max (max 0 (inner r t x)) (cut r t x)
def rule (r t : ℝ) : Rule := fun x => decide (cut r t x ≤ max 0 (inner r t x))

lemma V_nn (r t x : ℝ) : 0 ≤ V r t x :=
  le_trans (le_max_left _ _) (le_max_left _ _)

lemma V_inner (r t x : ℝ) : inner r t x ≤ V r t x :=
  le_trans (le_max_right _ _) (le_max_left _ _)

lemma outer_le {r t x : ℝ} (hx : 0 ≤ x) (h : x ≤ 250 * r) :
    outer r t x ≤ 90 * r ^ 2 - r * x / 2 - 100 * t := by
  unfold outer
  linarith [mul_nonneg hx (sub_nonneg.mpr h)]

lemma V_outer {r t x : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hx : 0 ≤ x) (h : x ≤ 250 * r) :
    outer r t x ≤ V r t x := by
  by_cases h' : x ≤ 200 * r
  · exact le_trans (le_of_eq (if_pos h' : cut r t x = outer r t x).symm) (le_max_right _ _)
  refine le_trans ?_ (V_nn _ _ _)
  linarith [outer_le (t := t) hx h, mul_nonneg hr (sub_nonneg.mpr (not_le.mp h').le), sq_nonneg r]

lemma V_init {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) (h : x < 10 * r) :
    80 * r ^ 2 ≤ V r 0 x := by
  refine le_trans ?_ (V_outer hr le_rfl hx (by linarith))
  unfold outer
  linarith [mul_le_mul_of_nonneg_left h.le hr, sq_nonneg x]

lemma V_end {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    V r (r ^ 2) x ≤ if x < 5 * r then 100 * r ^ 2 else 0 := by
  have hc : cut r (r ^ 2) x ≤ 0 := by
    unfold cut
    split
    · linarith [outer_le (r := r) (t := r ^ 2) hx (by linarith), mul_nonneg hr hx, sq_nonneg r]
    · exact le_rfl
  unfold V
  split
  · have hn : 0 ≤ 100 * r ^ 2 := by positivity
    refine max_le (max_le hn ?_) (hc.trans hn)
    unfold inner
    linarith [sq_nonneg x, sq_nonneg r]
  · rename_i h
    refine max_le (max_le le_rfl ?_) hc
    unfold inner
    linarith [pow_le_pow_left₀ (show 0 ≤ 5 * r by positivity) (not_lt.mp h) 2, sq_nonneg r]

lemma V_step {r t x : ℝ} (hr : 500 ≤ r) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    V r t x ≤ (V r (t + 1) (up (rule r t) x) + V r (t + 1) (down (rule r t) x)) / 2 := by
  have hr0 : 0 ≤ r := by linarith
  by_cases hp : cut r t x ≤ max 0 (inner r t x)
  · have hd : d (rule r t) x = 1 := by simp [d, rule, hp]
    change max (max 0 (inner r t x)) (cut r t x) ≤ _
    rw [max_eq_left hp]
    refine max_le (by exact div_nonneg (add_nonneg (V_nn ..) (V_nn ..)) (by norm_num)) ?_
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (add_le_add (V_inner _ _ _) (V_inner _ _ _)) (by norm_num))
    unfold up down mid inner
    rw [hd, max_def]
    split
    · linarith [sq_nonneg x]
    · linarith
  · have hc := not_le.mp hp
    have hx' : x ≤ 200 * r := by
      by_contra h
      exact hp (by rw [cut, if_neg h]; exact le_max_left _ _)
    have hl : 250 ≤ x := by
      by_contra! h
      rw [cut, if_pos hx'] at hc
      have hh := lt_of_le_of_lt (le_max_right _ _) hc
      unfold inner outer at hh
      linarith [pow_le_pow_left₀ hx (show x ≤ r / 2 by linarith) 2, mul_nonneg hr0 hx, sq_nonneg r]
    have hd : d (rule r t) x = 250 := by simp [d, rule, hp]
    change max (max 0 (inner r t x)) (cut r t x) ≤ _
    rw [max_eq_right hc.le, cut, if_pos hx']
    unfold up down mid
    rw [hd, max_eq_left hl]
    have hu := V_outer (x := x + 250) (t := t + 1) hr0 (by linarith) (by linarith) (by linarith)
    have hl' := V_outer (x := x - 250) (t := t + 1) hr0 (by linarith) (by linarith) (by linarith)
    refine le_trans ?_ (div_le_div_of_nonneg_right (add_le_add hu hl') (by norm_num))
    unfold outer
    linarith

def mass (n : ℕ) (a : ℝ) := μ.real {ω | X p n ω < a}

lemma event_meas (n : ℕ) (a : ℝ) : MeasurableSet {ω | X p n ω < a} :=
  measurableSet_lt ((subm p).stronglyAdapted n |>.measurable.mono (F.le n) le_rfl)
    measurable_const

def value (n : ℕ) (r t : ℝ) := ∫ ω, V r t (X p n ω) ∂μ

lemma value_init (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    mass p n (10 * r) * (80 * r ^ 2) ≤ value p n r 0 := by
  have hs := event_meas p n (10 * r)
  unfold mass value
  rw [← smul_eq_mul, ← integral_indicator_const _ hs]
  refine integral_mono ((integrable_const _).indicator hs) (good p n (V r 0)).2 ?_
  intro ω
  rw [Set.indicator_apply]
  simp only [Set.mem_ofPred_eq]
  split
  · exact V_init hr (X_nn p n ω) ‹_›
  · exact V_nn ..

lemma value_end (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    value p n r (r ^ 2) ≤ mass p n (5 * r) * (100 * r ^ 2) := by
  have hs := event_meas p n (5 * r)
  unfold mass value
  rw [← smul_eq_mul, ← integral_indicator_const _ hs]
  refine integral_mono (good p n (V r (r ^ 2))).2 ((integrable_const _).indicator hs) ?_
  intro ω
  rw [Set.indicator_apply]
  simp only [Set.mem_ofPred_eq]
  exact V_end hr (X_nn p n ω)

lemma value_step (n : ℕ) {r t : ℝ} (hr : 500 ≤ r) (ht : 0 ≤ t)
    (hp : p n = rule r t) : value p n r t ≤ value p (n + 1) r (t + 1) := by
  unfold value
  rw [← integral_condExp (F.le n) (f := fun ω => V r (t + 1) (X p (n + 1) ω))]
  refine integral_mono_ae (good p n (V r t)).2 integrable_condExp ?_
  filter_upwards [next_avg p n (V r (t + 1))] with ω he
  rw [he, hp]
  exact V_step hr ht (X_nn p n ω)

lemma block (b R : ℕ) (hR : 500 ≤ R)
    (hp : ∀ i : ℕ, i < R ^ 2 → p (b + i) = rule R i) :
    (4 / 5 : ℝ) * mass p b (10 * R) ≤ mass p (b + R ^ 2) (5 * R) := by
  have hr : (500 : ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : 0 < (R : ℝ) := by linarith
  have inc (i : ℕ) (hi : i ≤ R ^ 2) : value p b R 0 ≤ value p (b + i) R i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, Nat.cast_succ]
      exact (ih (by omega)).trans (value_step p (b + i) hr (Nat.cast_nonneg i) (hp i hi))
  have hi := inc _ le_rfl
  rw [Nat.cast_pow] at hi
  have h := (value_init p b hr0.le).trans (hi.trans (value_end p _ hr0.le))
  apply le_of_mul_le_mul_right _ (show 0 < 100 * (R : ℝ) ^ 2 by positivity)
  linarith only [h]

def radius (k : ℕ) := 500 * 2 ^ k

lemma radius_ge (k : ℕ) : 500 ≤ radius k := by
  have := Nat.lt_two_pow_self (n := k)
  unfold radius
  omega

def duration : ℕ → ℕ
  | 0 => 0
  | k + 1 => (radius k) ^ 2 + duration k

def trial : ℕ → Plan
  | 0 => fun _ => rule 0 0
  | k + 1 => fun i =>
      if i < (radius k) ^ 2 then rule (radius k) i
      else trial k (i - (radius k) ^ 2)

lemma trial_bound (k b : ℕ) (hp : ∀ i, i < duration k → p (b + i) = trial k i) :
    (4 / 5 : ℝ) ^ k * mass p b (2500 * 2 ^ k) ≤ mass p (b + duration k) 2500 := by
  induction k generalizing b with
  | zero => simp [duration]
  | succ k ih =>
    have h₁ := block p b (radius k) (radius_ge k) (by
      intro i hi
      rw [hp i (by rw [duration]; omega)]
      simp only [trial, if_pos hi])
    have h₂ := ih (b + (radius k) ^ 2) (by
      intro i hi
      rw [Nat.add_assoc, hp _ (by rw [duration]; omega)]
      simp only [trial, if_neg (Nat.not_lt.mpr (Nat.le_add_right ((radius k) ^ 2) i)),
        Nat.add_sub_cancel_left])
    have he : (2500 : ℝ) * 2 ^ (k + 1) = 10 * radius k := by
      unfold radius
      push_cast
      ring
    have he' : (2500 : ℝ) * 2 ^ k = 5 * radius k := by
      unfold radius
      push_cast
      ring
    rw [duration, ← Nat.add_assoc, he, pow_succ, mul_assoc]
    rw [he'] at h₂
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans h₂

def start : ℕ → ℕ
  | 0 => 0
  | m + 1 => start m + duration (m + start m + 1)

def level (m : ℕ) := m + start m

lemma start_succ (m : ℕ) : start (m + 1) = start m + duration (level m + 1) := by
  rw [start, level]

lemma increasing : StrictMono start := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rw [start_succ, duration]
  have hr : 0 < radius (level m) := lt_of_lt_of_le (by decide) (radius_ge _)
  exact Nat.lt_add_of_pos_right (by positivity)

lemma later (n : ℕ) : ∃ m, n < start (m + 1) :=
  ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (increasing.id_le _)⟩

def stage (n : ℕ) := Nat.find (later n)

def schedule : Plan := fun n => trial (level (stage n) + 1) (n - start (stage n))

lemma schedule_eq (m i : ℕ) (hi : i < duration (level m + 1)) :
    schedule (start m + i) = trial (level m + 1) i := by
  have he : stage (start m + i) = m := by
    unfold stage
    apply le_antisymm
    · apply Nat.find_min'
      rw [start_succ]
      omega
    · by_contra! h
      have ha := Nat.find_spec (later (start m + i))
      have hb := increasing.monotone (Nat.succ_le_of_lt h)
      exact (not_lt.mpr (Nat.le_add_right (start m) i)) (ha.trans_le hb)
  rw [schedule, he, Nat.add_sub_cancel_left]

lemma start_mass (m : ℕ) :
    mass schedule (start m) (2500 * 2 ^ (level m + 1)) = 1 := by
  have h₁ : start m < 2 ^ (level m + 1) :=
    lt_trans (by unfold level; omega) (Nat.lt_two_pow_self (n := level m + 1))
  have h₂ : (start m : ℝ) < 2 ^ (level m + 1) := by exact_mod_cast h₁
  have hs : {ω | X schedule (start m) ω < 2500 * 2 ^ (level m + 1)} = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ?_
    change X schedule (start m) ω < _
    linarith [X_bound schedule (start m) ω, Nat.cast_nonneg (α := ℝ) (start m)]
  rw [mass, hs, probReal_univ]

lemma end_mass (m : ℕ) :
    (4 / 5 : ℝ) ^ (level m + 1) ≤ mass schedule (start (m + 1)) 2500 := by
  have h := trial_bound schedule (level m + 1) (start m) (schedule_eq m)
  rw [start_mass, mul_one, ← start_succ] at h
  exact h

lemma time_bound (m : ℕ) : (500 : ℝ) * 2 ^ level m ≤ Real.sqrt (start (m + 1)) := by
  have h : (radius (level m)) ^ 2 ≤ start (m + 1) := by
    rw [start_succ, duration]
    omega
  apply Real.le_sqrt_of_sq_le
  unfold radius at h
  exact_mod_cast h

lemma large (m : ℕ) :
    400 * (8 / 5 : ℝ) ^ m ≤ mass schedule (start (m + 1)) 2500 * Real.sqrt (start (m + 1)) := by
  calc
    _ ≤ 400 * (8 / 5 : ℝ) ^ level m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
        (by norm_num)
    _ = (4 / 5 : ℝ) ^ (level m + 1) * (500 * 2 ^ level m) := by
      rw [pow_succ, show (8 / 5 : ℝ) = 4 / 5 * 2 by norm_num, mul_pow]
      ring
    _ ≤ _ := mul_le_mul (end_mass m) (time_bound m) (by positivity) measureReal_nonneg

theorem q2_disproof :
    ¬ ∀ {Ω : Type} [m : MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m)
      (X : ℕ → Ω → ℝ) (K v : ℝ),
      OMA.S_mo_492357_c3.IsBoundedJumpSubmartingale μ ℱ X K v →
      ∃ C > (0 : ℝ), ∀ n : ℕ, 0 < n → ∀ a : ℝ, 0 < a →
        μ.real {ω | X n ω < a} ≤ C * (a + 1) / Real.sqrt n := by
  intro claim
  have hgood : OMA.S_mo_492357_c3.IsBoundedJumpSubmartingale μ F (X schedule) 500 1 :=
    ⟨subm schedule,
      fun n => ae_of_all μ (X_nn schedule n),
      fun n => ae_of_all μ (X_jump schedule n),
      by norm_num,
      variance_bound schedule⟩
  obtain ⟨C, _, hC⟩ := claim μ F (X schedule) 500 1 hgood
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C * 2501 / 400) (show (1 : ℝ) < 8 / 5 by norm_num)
  have hn : 0 < start (m + 1) := lt_of_lt_of_le (Nat.succ_pos m) (increasing.id_le _)
  have h := (le_div_iff₀ (by positivity : 0 < Real.sqrt (start (m + 1)))).mp
    (hC _ hn 2500 (by norm_num))
  have hh := (large m).trans h
  linarith

end Walk492357

end

end OMA.P_mo_492357_c3

theorem OMA.solution : type_of% @OMA.S_mo_492357_c3.main :=
  ⟨OMA.P_mo_492357_c3.Q1.q1_main, OMA.P_mo_492357_c3.Walk492357.q2_disproof⟩
