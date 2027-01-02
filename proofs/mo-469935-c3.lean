import OMAStatements.S_mo_469935_c3

/-!
Complete proof of OMA.S_mo_469935_c3.main for https://mathoverflow.net/questions/469935,
using the spherical-harmonic exterior Laplacian setup from mo-469935-c2.
We factor the radial Cauchy-Euler ODE mode by mode via modeP to establish:
1. Sharp uniform C_delta(H^{k-1/2}) and C_{delta-1}(H^{k-3/2}) bounds and continuity
   for Question 1, and failure for all higher exponents alpha > k - 1/2 and beta > k - 3/2.
2. Under the additional hypothesis F in C_{delta-2}(H^{k-2}) of Question 2, pointwise
   differentiability of v with continuous derivative secondDeriv u v F, sharp uniform bounds
   and continuity at k - eps, k - 1 - eps, k - 2 - eps for every eps > 0, and failure of
   all three endpoint bounds at eps = 0 via disjoint dyadic tent forcing across modes 2^j.
-/

namespace OMA.P_mo_469935_c3
open MeasureTheory Set Filter Topology OMA.S_mo_469935_c3
noncomputable section

/-! Section 1: Basic Sobolev, weighted, and continuity helpers -/

lemma eigen_nonneg (i : Mode) : 0 ≤ eigen i := by
  unfold eigen; positivity

lemma one_add_eigen_ge_one (i : Mode) : 1 ≤ 1 + eigen i := by
  linarith [eigen_nonneg i]

lemma one_add_eigen_pos (i : Mode) : 0 < 1 + eigen i := by
  linarith [eigen_nonneg i]

lemma one_add_eigen_le (i : Mode) : 1 + eigen i ≤ 2 * ((i.1 : ℝ) + 1) ^ 2 := by
  unfold eigen
  have h : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
  nlinarith

lemma succ_sq_le_two_one_add_eigen (i : Mode) : ((i.1 : ℝ) + 1) ^ 2 ≤ 2 * (1 + eigen i) := by
  unfold eigen
  have h : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
  nlinarith

lemma energy_nonneg (s : ℝ) (a : Slice) (i : Mode) : 0 ≤ energy s a i := by
  unfold energy
  exact mul_nonneg (Real.rpow_nonneg (one_add_eigen_pos i).le _) (sq_nonneg _)

lemma sq_nonneg' (s : ℝ) (a : Slice) : 0 ≤ sq s a :=
  tsum_nonneg (energy_nonneg s a)

lemma sobNorm_nonneg (s : ℝ) (a : Slice) : 0 ≤ sobNorm s a :=
  Real.sqrt_nonneg _

lemma sobNorm_sq (s : ℝ) (a : Slice) : sobNorm s a ^ 2 = sq s a :=
  Real.sq_sqrt (sq_nonneg' s a)

lemma energy_mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (a : Slice) (i : Mode) :
    energy s₁ a i ≤ energy s₂ a i := by
  unfold energy
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_add_eigen_ge_one i) h) (sq_nonneg _)

lemma sob_mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {a : Slice} (ha : sob s₂ a) : sob s₁ a :=
  ha.of_nonneg_of_le (energy_nonneg s₁ a) (energy_mono h a)

lemma sq_mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {a : Slice} (ha : sob s₂ a) :
    sq s₁ a ≤ sq s₂ a :=
  (sob_mono h ha).tsum_le_tsum (energy_mono h a) ha

lemma sobNorm_mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {a : Slice} (ha : sob s₂ a) :
    sobNorm s₁ a ≤ sobNorm s₂ a :=
  Real.sqrt_le_sqrt (sq_mono h ha)

lemma energy_sub_le (s : ℝ) (a b : Slice) (i : Mode) :
    energy s (fun j => a j - b j) i ≤ 2 * energy s a i + 2 * energy s b i := by
  unfold energy
  have hp : 0 ≤ (1 + eigen i) ^ s := Real.rpow_nonneg (one_add_eigen_pos i).le _
  have hsq : (a i - b i) ^ 2 ≤ 2 * a i ^ 2 + 2 * b i ^ 2 := by nlinarith [sq_nonneg (a i + b i)]
  nlinarith

lemma sob_sub {s : ℝ} {a b : Slice} (ha : sob s a) (hb : sob s b) :
    sob s (fun i => a i - b i) := by
  refine ((ha.mul_left 2).add (hb.mul_left 2)).of_nonneg_of_le
    (energy_nonneg s _) (fun i => energy_sub_le s a b i)

lemma contMem_mono {τ s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {a : FieldR} (ha : contMem τ s₂ a) :
    contMem τ s₁ a := by
  rcases ha with ⟨hsob, hcont, M, hM⟩
  refine ⟨fun r hr => sob_mono h (hsob r hr), ?_, M, fun r hr => ?_⟩
  · intro r hr ε hε
    obtain ⟨η, hη, hball⟩ := hcont r hr ε hε
    refine ⟨η, hη, fun t ht htr => ?_⟩
    exact (sobNorm_mono h (sob_sub (hsob t ht) (hsob r hr))).trans_lt (hball t ht htr)
  · have hrp : 0 ≤ r ^ (-τ) := Real.rpow_nonneg (le_trans zero_le_one hr) _
    exact (mul_le_mul_of_nonneg_left (sobNorm_mono h (hsob r hr)) hrp).trans (hM r hr)

lemma contMem_continuousOn_mode {τ s : ℝ} {a : FieldR} (ha : contMem τ s a) (i : Mode) :
    ContinuousOn (fun r => a r i) (Ici (1 : ℝ)) := by
  rcases ha with ⟨hsob, hcont, _⟩
  rw [Metric.continuousOn_iff]
  intro r hr ε hε
  set c : ℝ := Real.sqrt ((1 + eigen i) ^ s)
  have hc : 0 < c := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (one_add_eigen_pos i) _)
  obtain ⟨η, hη, hball⟩ := hcont r hr (c * ε) (mul_pos hc hε)
  refine ⟨η, hη, fun t ht htr => ?_⟩
  rw [Real.dist_eq] at htr ⊢
  have hlt := hball t ht htr
  have hsub : sob s (fun j => a t j - a r j) := sob_sub (hsob t ht) (hsob r hr)
  have hle : energy s (fun j => a t j - a r j) i ≤ sq s (fun j => a t j - a r j) :=
    hsub.le_tsum i (fun j _ => energy_nonneg s _ j)
  have hce : c * |a t i - a r i| ≤ sobNorm s (fun j => a t j - a r j) := by
    have h1 : (c * |a t i - a r i|) ^ 2 = energy s (fun j => a t j - a r j) i := by
      rw [mul_pow, Real.sq_sqrt (Real.rpow_nonneg (one_add_eigen_pos i).le _), sq_abs]
      rfl
    have h2 : c * |a t i - a r i| = Real.sqrt (energy s (fun j => a t j - a r j) i) := by
      rw [← h1, Real.sqrt_sq (mul_nonneg hc.le (abs_nonneg _))]
    rw [h2]
    exact Real.sqrt_le_sqrt hle
  have h3 : c * |a t i - a r i| < c * ε := hce.trans_lt hlt
  exact (mul_lt_mul_iff_right₀ hc).mp h3

lemma contNorm_nonneg {τ s : ℝ} {a : FieldR} (ha : contMem τ s a) :
    0 ≤ contNorm τ s a := by
  rcases ha with ⟨_, _, M, hM⟩
  apply le_csSup_of_le
  · exact ⟨M, by rintro _ ⟨r, hr, rfl⟩; exact hM r hr⟩
  · exact ⟨1, by simp, rfl⟩
  · simp [sobNorm_nonneg]

lemma le_contNorm {τ s : ℝ} {a : FieldR} (ha : contMem τ s a) {r : ℝ} (hr : r ∈ Ici (1 : ℝ)) :
    r ^ (-τ) * sobNorm s (a r) ≤ contNorm τ s a := by
  rcases ha with ⟨_, _, M, hM⟩
  exact le_csSup ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact hM t ht⟩ ⟨r, hr, rfl⟩

lemma le_tsum_compl_finset {f : Mode → ℝ} (hf : Summable f) (hnn : ∀ i, 0 ≤ f i) (S : Finset Mode) :
    ∑' i, f i = (∑ i ∈ S, f i) + ∑' i, (if i ∈ S then 0 else f i) := by
  have h1 : Summable (fun i => if i ∈ S then f i else 0) :=
    summable_of_ne_finset_zero (s := S) (fun i hi => by simp [hi])
  have h2 : Summable (fun i => if i ∈ S then 0 else f i) :=
    hf.of_nonneg_of_le (fun i => by split_ifs <;> [exact le_rfl; exact hnn i])
      (fun i => by split_ifs <;> [exact hnn i; exact le_rfl])
  have hsum : (fun i => f i) = fun i => (if i ∈ S then f i else 0) + (if i ∈ S then 0 else f i) := by
    ext i; split_ifs <;> ring
  conv_lhs => rw [hsum]
  rw [h1.tsum_add h2, tsum_eq_sum (s := S) (fun i hi => by simp [hi])]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by simp [hi]

lemma contMem_of_dom_series {τ s : ℝ} {a : FieldR} {D : Mode → ℝ}
    (hD : Summable D) (hDnn : ∀ i, 0 ≤ D i)
    (hcont : ∀ i, ContinuousOn (fun r => a r i) (Ici (1 : ℝ)))
    (hdom : ∀ r ∈ Ici (1 : ℝ), ∀ i, energy s (a r) i ≤ D i)
    (hbdd : ∃ M : ℝ, ∀ r ∈ Ici (1 : ℝ), r ^ (-τ) * sobNorm s (a r) ≤ M) :
    contMem τ s a := by
  have hsob : ∀ r ∈ Ici (1 : ℝ), sob s (a r) := fun r hr =>
    hD.of_nonneg_of_le (energy_nonneg s (a r)) (hdom r hr)
  refine ⟨hsob, ?_, hbdd⟩
  intro r hr ε hε
  have hε2 : 0 < ε ^ 2 / 8 := by positivity
  have hten : Tendsto (fun S : Finset Mode => ∑ i ∈ S, D i) atTop (𝓝 (∑' i, D i)) :=
    hD.hasSum
  have hev := (Metric.tendsto_atTop.mp hten) (ε ^ 2 / 8) hε2
  obtain ⟨S, hS⟩ := hev
  have htail_D : ∑' i, (if i ∈ S then 0 else D i) < ε ^ 2 / 8 := by
    have hspec := hS S le_rfl
    rw [Real.dist_eq, le_tsum_compl_finset hD hDnn S] at hspec
    have hnn' : 0 ≤ ∑' i, (if i ∈ S then 0 else D i) :=
      tsum_nonneg (fun i => by split_ifs <;> [exact le_rfl; exact hDnn i])
    rw [show (∑ i ∈ S, D i) - ((∑ i ∈ S, D i) + ∑' i, (if i ∈ S then 0 else D i)) =
        -(∑' i, (if i ∈ S then 0 else D i)) by ring, abs_neg, abs_of_nonneg hnn'] at hspec
    exact hspec
  have hfin_cont : ContinuousOn (fun t => ∑ i ∈ S, energy s (fun j => a t j - a r j) i) (Ici (1 : ℝ)) := by
    refine continuousOn_finsetSum S fun i _ => ?_
    unfold energy
    exact continuousOn_const.mul (((hcont i).sub continuousOn_const).pow 2)
  have hfin0 : (∑ i ∈ S, energy s (fun j => a r j - a r j) i) = 0 := by
    simp [energy]
  obtain ⟨η, hη, hball⟩ := Metric.continuousOn_iff.mp hfin_cont r hr (ε ^ 2 / 2) (by positivity)
  refine ⟨η, hη, fun t ht htr => ?_⟩
  have hfin_lt : ∑ i ∈ S, energy s (fun j => a t j - a r j) i < ε ^ 2 / 2 := by
    have h1 := hball t ht (by simpa [Real.dist_eq] using htr)
    rw [hfin0, Real.dist_eq, sub_zero, abs_of_nonneg
      (Finset.sum_nonneg fun i _ => energy_nonneg s _ i)] at h1
    exact h1
  have hsub : sob s (fun j => a t j - a r j) := sob_sub (hsob t ht) (hsob r hr)
  have htail_le : ∑' i, (if i ∈ S then 0 else energy s (fun j => a t j - a r j) i) ≤
      4 * ∑' i, (if i ∈ S then 0 else D i) := by
    rw [← tsum_mul_left]
    have hD_compl : Summable (fun i => if i ∈ S then 0 else D i) :=
      hD.of_nonneg_of_le (fun i => by split_ifs <;> [exact le_rfl; exact hDnn i])
        (fun i => by split_ifs <;> [exact hDnn i; exact le_rfl])
    have ha_compl : Summable (fun i => if i ∈ S then 0 else energy s (fun j => a t j - a r j) i) :=
      hsub.of_nonneg_of_le (fun i => by split_ifs <;> [exact le_rfl; exact energy_nonneg s _ i])
        (fun i => by split_ifs <;> [exact energy_nonneg s _ i; exact le_rfl])
    refine ha_compl.tsum_le_tsum (fun i => ?_) (hD_compl.mul_left 4)
    split_ifs
    · simp
    · linarith [energy_sub_le s (a t) (a r) i, hdom t ht i, hdom r hr i]
  have hsq_lt : sq s (fun j => a t j - a r j) < ε ^ 2 := by
    unfold OMA.S_mo_469935_c3.sq
    rw [le_tsum_compl_finset hsub (energy_nonneg s _) S]
    linarith
  have hsqrt : sobNorm s (fun j => a t j - a r j) < Real.sqrt (ε ^ 2) :=
    Real.sqrt_lt_sqrt (sq_nonneg' s _) hsq_lt
  simpa [Real.sqrt_sq hε.le] using hsqrt

lemma contMem_of_higher_bound {τ s γ : ℝ} {a : FieldR}
    (hγ : 0 < γ)
    (hcont : ∀ i, ContinuousOn (fun r => a r i) (Ici (1 : ℝ)))
    (hB : ∃ B : ℝ, ∀ r ∈ Ici (1 : ℝ), sob (s + γ) (a r) ∧ sq (s + γ) (a r) ≤ B)
    (hbdd : ∃ M : ℝ, ∀ r ∈ Ici (1 : ℝ), r ^ (-τ) * sobNorm s (a r) ≤ M) :
    contMem τ s a := by
  rcases hB with ⟨B, hB⟩
  have hsob : ∀ r ∈ Ici (1 : ℝ), sob s (a r) := fun r hr =>
    sob_mono (by linarith) (hB r hr).1
  refine ⟨hsob, ?_, hbdd⟩
  intro r hr ε hε
  set B' : ℝ := max B 0 + 1
  have hB' : 0 < B' := by positivity
  have hB_le : ∀ t ∈ Ici (1 : ℝ), sq (s + γ) (a t) ≤ B' := fun t ht =>
    (hB t ht).2.trans (by linarith [le_max_left B 0])
  -- Choose L such that 4 * B' * (1 + L^2)^(-γ) < ε^2 / 2
  have htarget : 0 < (8 * B' / ε ^ 2) ^ (1 / γ) := by positivity
  obtain ⟨L, hL⟩ := exists_nat_gt ((8 * B' / ε ^ 2) ^ (1 / γ))
  set S : Finset Mode := Finset.sigma (Finset.range L) (fun l => Finset.univ)
  have hnotS : ∀ i : Mode, i ∉ S → (L : ℝ) ≤ (i.1 : ℝ) := by
    intro i hi
    by_contra hlt
    push Not at hlt
    have hiL : i.1 < L := by exact_mod_cast hlt
    exact hi (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hiL, Finset.mem_univ _⟩)
  have hL_pow : 4 * B' * (1 + (L : ℝ)) ^ (-γ) < ε ^ 2 / 2 := by
    have hLpos : 0 < 1 + (L : ℝ) := by positivity
    have h1 : (8 * B' / ε ^ 2) ^ (1 / γ) < 1 + (L : ℝ) := by linarith
    have h2 : 8 * B' / ε ^ 2 < (1 + (L : ℝ)) ^ γ := by
      have h3 := Real.rpow_lt_rpow htarget.le h1 hγ
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 8 * B' / ε ^ 2),
        one_div_mul_cancel hγ.ne', Real.rpow_one] at h3
      exact h3
    rw [Real.rpow_neg hLpos.le]
    have hpos_pow : 0 < (1 + (L : ℝ)) ^ γ := Real.rpow_pos_of_pos hLpos γ
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)] at h2
    have h4 : 4 * B' * ((1 + (L : ℝ)) ^ γ)⁻¹ < ε ^ 2 / 2 := by
      rw [mul_inv_lt_iff₀ hpos_pow]
      linarith
    exact h4
  have hfin_cont : ContinuousOn (fun t => ∑ i ∈ S, energy s (fun j => a t j - a r j) i) (Ici (1 : ℝ)) := by
    refine continuousOn_finsetSum S fun i _ => ?_
    unfold energy
    exact continuousOn_const.mul (((hcont i).sub continuousOn_const).pow 2)
  have hfin0 : (∑ i ∈ S, energy s (fun j => a r j - a r j) i) = 0 := by
    simp [energy]
  obtain ⟨η, hη, hball⟩ := Metric.continuousOn_iff.mp hfin_cont r hr (ε ^ 2 / 2) (by positivity)
  refine ⟨η, hη, fun t ht htr => ?_⟩
  have hfin_lt : ∑ i ∈ S, energy s (fun j => a t j - a r j) i < ε ^ 2 / 2 := by
    have h1 := hball t ht (by simpa [Real.dist_eq] using htr)
    rw [hfin0, Real.dist_eq, sub_zero, abs_of_nonneg
      (Finset.sum_nonneg fun i _ => energy_nonneg s _ i)] at h1
    exact h1
  have hsub : sob s (fun j => a t j - a r j) := sob_sub (hsob t ht) (hsob r hr)
  have hsub_hi : sob (s + γ) (fun j => a t j - a r j) := sob_sub (hB t ht).1 (hB r hr).1
  have htail_le : ∑' i, (if i ∈ S then 0 else energy s (fun j => a t j - a r j) i) ≤
      (1 + (L : ℝ)) ^ (-γ) * sq (s + γ) (fun j => a t j - a r j) := by
    unfold OMA.S_mo_469935_c3.sq
    rw [← tsum_mul_left]
    have ha_compl : Summable (fun i => if i ∈ S then 0 else energy s (fun j => a t j - a r j) i) :=
      hsub.of_nonneg_of_le (fun i => by split_ifs <;> [exact le_rfl; exact energy_nonneg s _ i])
        (fun i => by split_ifs <;> [exact energy_nonneg s _ i; exact le_rfl])
    refine ha_compl.tsum_le_tsum (fun i => ?_) (hsub_hi.mul_left _)
    split_ifs with hi
    · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (energy_nonneg _ _ _)
    · have hLi : (L : ℝ) ≤ (i.1 : ℝ) := hnotS i hi
      have h1L : 1 + (L : ℝ) ≤ 1 + eigen i := by
        unfold eigen
        have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
        nlinarith
      have hpow : (1 + eigen i) ^ (-γ) ≤ (1 + (L : ℝ)) ^ (-γ) := by
        rw [Real.rpow_neg (one_add_eigen_pos i).le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) γ)
          (Real.rpow_le_rpow (by positivity) h1L hγ.le)
      have heq : energy s (fun j => a t j - a r j) i =
          (1 + eigen i) ^ (-γ) * energy (s + γ) (fun j => a t j - a r j) i := by
        unfold energy
        rw [← mul_assoc, ← Real.rpow_add (one_add_eigen_pos i)]
        ring_nf
      rw [heq]
      exact mul_le_mul_of_nonneg_right hpow (energy_nonneg _ _ _)
  have hsub_hi_bound : sq (s + γ) (fun j => a t j - a r j) ≤ 4 * B' := by
    have h1 : sq (s + γ) (fun j => a t j - a r j) ≤
        2 * sq (s + γ) (a t) + 2 * sq (s + γ) (a r) := by
      unfold OMA.S_mo_469935_c3.sq
      rw [← tsum_mul_left, ← tsum_mul_left, ← ((hB t ht).1.mul_left 2).tsum_add ((hB r hr).1.mul_left 2)]
      exact hsub_hi.tsum_le_tsum (fun i => energy_sub_le (s + γ) (a t) (a r) i)
        (((hB t ht).1.mul_left 2).add ((hB r hr).1.mul_left 2))
    linarith [hB_le t ht, hB_le r hr]
  have hsq_lt : sq s (fun j => a t j - a r j) < ε ^ 2 := by
    unfold OMA.S_mo_469935_c3.sq
    rw [le_tsum_compl_finset hsub (energy_nonneg s _) S]
    have htail_lt : ∑' i, (if i ∈ S then 0 else energy s (fun j => a t j - a r j) i) < ε ^ 2 / 2 :=
      htail_le.trans_lt ((mul_le_mul_of_nonneg_left hsub_hi_bound
        (Real.rpow_nonneg (by positivity) _)).trans_lt (by linarith))
    linarith
  have hsqrt : sobNorm s (fun j => a t j - a r j) < Real.sqrt (ε ^ 2) :=
    Real.sqrt_lt_sqrt (sq_nonneg' s _) hsq_lt
  simpa [Real.sqrt_sq hε.le] using hsqrt

/-! Elementary Cauchy-Schwarz for Lebesgue integrals -/

lemma integrableOn_mul_of_sq {s : Set ℝ} {f g : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f (volume.restrict s))
    (hg_m : AEStronglyMeasurable g (volume.restrict s))
    (hf2 : IntegrableOn (fun x => f x ^ 2) s)
    (hg2 : IntegrableOn (fun x => g x ^ 2) s) :
    IntegrableOn (fun x => f x * g x) s := by
  refine ((hf2.add hg2).div_const 2).mono' (hf_m.mul hg_m) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_mul]
  change |f x| * |g x| ≤ (f x ^ 2 + g x ^ 2) / 2
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

lemma integral_abs_mul_le_sqrt {s : Set ℝ} {f g : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f (volume.restrict s))
    (hg_m : AEStronglyMeasurable g (volume.restrict s))
    (hf2 : IntegrableOn (fun x => f x ^ 2) s)
    (hg2 : IntegrableOn (fun x => g x ^ 2) s) :
    ∫ x in s, |f x * g x| ≤
      Real.sqrt (∫ x in s, f x ^ 2) * Real.sqrt (∫ x in s, g x ^ 2) := by
  set A := ∫ x in s, f x ^ 2
  set B := ∫ x in s, g x ^ 2
  have hA : 0 ≤ A := integral_nonneg (fun _ => sq_nonneg _)
  have hB : 0 ≤ B := integral_nonneg (fun _ => sq_nonneg _)
  have hfg : IntegrableOn (fun x => |f x * g x|) s :=
    (integrableOn_mul_of_sq hf_m hg_m hf2 hg2).abs
  have hstep : ∀ t : ℝ, 0 < t → ∫ x in s, |f x * g x| ≤ (t / 2) * A + (1 / (2 * t)) * B := by
    intro t ht
    have hdom : IntegrableOn (fun x => (t / 2) * f x ^ 2 + (1 / (2 * t)) * g x ^ 2) s :=
      (hf2.const_mul (t / 2)).add (hg2.const_mul (1 / (2 * t)))
    have hle : ∫ x in s, |f x * g x| ≤
        ∫ x in s, ((t / 2) * f x ^ 2 + (1 / (2 * t)) * g x ^ 2) := by
      refine integral_mono hfg hdom fun x => ?_
      have hsq : 0 ≤ (Real.sqrt t * |f x| - (1 / Real.sqrt t) * |g x|) ^ 2 := sq_nonneg _
      have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have hsq2 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
      rw [abs_mul]
      have h3 : (Real.sqrt t * |f x| - (1 / Real.sqrt t) * |g x|) ^ 2 =
          t * f x ^ 2 - 2 * (|f x| * |g x|) + (1 / t) * g x ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, one_div, inv_pow, hsq2, sq_abs, sq_abs]
        field_simp [ht.ne', hst]
      linarith [hsq, h3, show (t / 2) * f x ^ 2 + (1 / (2 * t)) * g x ^ 2 =
        (t * f x ^ 2 + (1 / t) * g x ^ 2) / 2 by ring]
    calc ∫ x in s, |f x * g x|
        ≤ ∫ x in s, ((t / 2) * f x ^ 2 + (1 / (2 * t)) * g x ^ 2) := hle
      _ = (∫ x in s, (t / 2) * f x ^ 2) + (∫ x in s, (1 / (2 * t)) * g x ^ 2) :=
          integral_add (hf2.const_mul _) (hg2.const_mul _)
      _ = (t / 2) * A + (1 / (2 * t)) * B := by
          rw [integral_const_mul, integral_const_mul]
  by_cases hA0 : A = 0
  · rw [hA0, Real.sqrt_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    set I := ∫ x in s, |f x * g x|
    have h1 := hstep (max 1 (B / I)) (by positivity)
    rw [hA0, mul_zero, zero_add] at h1
    have ht1 : B / I ≤ max 1 (B / I) := le_max_right _ _
    have htpos : 0 < max 1 (B / I) := by positivity
    have h2 : (1 / (2 * max 1 (B / I))) * B ≤ I / 2 := by
      rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h3 : B ≤ max 1 (B / I) * I := (div_le_iff₀ hlt).mp ht1
      linarith
    linarith
  · by_cases hB0 : B = 0
    · rw [hB0, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      set I := ∫ x in s, |f x * g x|
      have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h1 := hstep (I / A) (by positivity)
      rw [hB0, mul_zero, add_zero] at h1
      have h2 : (I / A / 2) * A = I / 2 := by field_simp [hApos.ne']
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have h1 := hstep (Real.sqrt B / Real.sqrt A) (by positivity)
      have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
      have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
      have hcalc : (Real.sqrt B / Real.sqrt A / 2) * A +
          (1 / (2 * (Real.sqrt B / Real.sqrt A))) * B =
          Real.sqrt A * Real.sqrt B := by
        field_simp [hsA.ne', hsB.ne']
        rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
        ring
      linarith

lemma abs_integral_mul_le_sqrt {s : Set ℝ} {f g : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f (volume.restrict s))
    (hg_m : AEStronglyMeasurable g (volume.restrict s))
    (hf2 : IntegrableOn (fun x => f x ^ 2) s)
    (hg2 : IntegrableOn (fun x => g x ^ 2) s) :
    |∫ x in s, f x * g x| ≤
      Real.sqrt (∫ x in s, f x ^ 2) * Real.sqrt (∫ x in s, g x ^ 2) :=
  (abs_integral_le_integral_abs).trans (integral_abs_mul_le_sqrt hf_m hg_m hf2 hg2)

/-! Tonelli for weightedMem -/

lemma weightedMem_mode_integrable {τ s : ℝ} {a : FieldR} (ha : weightedMem τ s a) (i : Mode) :
    IntegrableOn (fun r => r ^ (-2 * τ - 1) * energy s (a r) i) (Ici (1 : ℝ)) := by
  rcases ha with ⟨hmeas, hsob, hint⟩
  have hm : AEStronglyMeasurable (fun r => r ^ (-2 * τ - 1) * energy s (a r) i)
      (volume.restrict (Ici (1 : ℝ))) := by
    unfold energy
    have hpow : AEStronglyMeasurable (fun r : ℝ => r ^ (-2 * τ - 1)) (volume.restrict (Ici (1 : ℝ))) :=
      (measurable_id.pow_const _).aestronglyMeasurable
    exact hpow.mul (aestronglyMeasurable_const.mul ((hmeas i).pow 2))
  refine hint.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici, hsob] with r hr hsobr
  have hrp : 0 ≤ r ^ (-2 * τ - 1) := Real.rpow_nonneg (le_trans zero_le_one hr) _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrp (energy_nonneg s _ i))]
  exact mul_le_mul_of_nonneg_left (hsobr.le_tsum i (fun j _ => energy_nonneg s _ j)) hrp

lemma summable_of_tsum_ofReal_ne_top {f : Mode → ℝ} (hnn : ∀ i, 0 ≤ f i)
    (hne : (∑' i, ENNReal.ofReal (f i)) ≠ ⊤) : Summable f := by
  refine summable_of_sum_le hnn (c := (∑' i, ENNReal.ofReal (f i)).toReal) fun S => ?_
  have h1 : ENNReal.ofReal (∑ i ∈ S, f i) ≤ ∑' i, ENNReal.ofReal (f i) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn i)]
    exact ENNReal.sum_le_tsum S
  have h2 := ENNReal.toReal_mono hne h1
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hnn i)] at h2

lemma tsum_mode_integral_eq_weightedNorm_sq {τ s : ℝ} {a : FieldR} (ha : weightedMem τ s a) :
    Summable (fun i => ∫ r in Ici (1 : ℝ), r ^ (-2 * τ - 1) * energy s (a r) i) ∧
    (∑' i, ∫ r in Ici (1 : ℝ), r ^ (-2 * τ - 1) * energy s (a r) i) =
      weightedNorm τ s a ^ 2 := by
  have hint_d : IntegrableOn (density τ s a) (Ici (1 : ℝ)) := ha.2.2
  have hd_nn : ∀ᵐ r ∂volume.restrict (Ici (1 : ℝ)), 0 ≤ density τ s a r := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    exact mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one hr) _) (sq_nonneg' s _)
  have hint_m : ∀ i, IntegrableOn (fun r => r ^ (-2 * τ - 1) * energy s (a r) i) (Ici (1 : ℝ)) :=
    weightedMem_mode_integrable ha
  have hm_nn : ∀ i, ∀ᵐ r ∂volume.restrict (Ici (1 : ℝ)),
      0 ≤ r ^ (-2 * τ - 1) * energy s (a r) i := by
    intro i
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    exact mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one hr) _) (energy_nonneg s _ i)
  have htsum_enn :
      (∑' i, ∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (r ^ (-2 * τ - 1) * energy s (a r) i)) =
      ∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (density τ s a r) := by
    rw [← lintegral_tsum (fun i => (hint_m i).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici, ha.2.1] with r hr hsobr
    have hrp : 0 ≤ r ^ (-2 * τ - 1) := Real.rpow_nonneg (le_trans zero_le_one hr) _
    have hmul : Summable (fun i => r ^ (-2 * τ - 1) * energy s (a r) i) :=
      hsobr.mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg hrp (energy_nonneg s _ i)) hmul,
      tsum_mul_left]
    rfl
  have hfin : (∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (density τ s a r)) ≠ ⊤ := by
    have := hint_d.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal hd_nn] at this
    exact this.ne
  have heq_i : ∀ i, ENNReal.ofReal (∫ r in Ici (1 : ℝ), r ^ (-2 * τ - 1) * energy s (a r) i) =
      ∫⁻ r in Ici (1 : ℝ), ENNReal.ofReal (r ^ (-2 * τ - 1) * energy s (a r) i) := fun i =>
    (ofReal_integral_eq_lintegral_ofReal (hint_m i) (hm_nn i))
  have h_nn_i : ∀ i, 0 ≤ ∫ r in Ici (1 : ℝ), r ^ (-2 * τ - 1) * energy s (a r) i := fun i =>
    integral_nonneg_of_ae (hm_nn i)
  have hsum : Summable (fun i => ∫ r in Ici (1 : ℝ), r ^ (-2 * τ - 1) * energy s (a r) i) := by
    refine summable_of_tsum_ofReal_ne_top h_nn_i ?_
    simp_rw [heq_i, htsum_enn]
    exact hfin
  refine ⟨hsum, ?_⟩
  have h_lhs : ENNReal.ofReal (∑' i, ∫ r in Ici (1 : ℝ), r ^ (-2 * τ - 1) * energy s (a r) i) =
      ENNReal.ofReal (∫ r in Ici (1 : ℝ), density τ s a r) := by
    rw [ENNReal.ofReal_tsum_of_nonneg h_nn_i hsum]
    simp_rw [heq_i, htsum_enn]
    exact (ofReal_integral_eq_lintegral_ofReal hint_d hd_nn).symm
  have h_eq := (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg h_nn_i)
    (integral_nonneg_of_ae hd_nn)).mp h_lhs
  rw [h_eq, weightedNorm, Real.sq_sqrt (integral_nonneg_of_ae hd_nn)]

/-! Power integral helper on Ioi -/

lemma integral_Ioi_rpow_eq {r p : ℝ} (hr : 0 < r) (hp : p < -1) :
    ∫ x in Ioi r, x ^ p = - r ^ (p + 1) / (p + 1) := by
  have hp1 : p + 1 < 0 := by linarith
  have hderiv : ∀ x ∈ Ici r, HasDerivAt (fun t : ℝ => t ^ (p + 1) / (p + 1)) (x ^ p) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hr hx
    have h := (Real.hasDerivAt_rpow_const (Or.inl hx0.ne') (p := p + 1)).div_const (p + 1)
    exact h.congr_deriv (by rw [add_sub_cancel_right]; field_simp [hp1.ne])
  have htend : Tendsto (fun t : ℝ => t ^ (p + 1) / (p + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ (p + 1)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (show 0 < -(p + 1) by linarith) |>.congr (fun x => by simp)
    simpa using h1.div_const (p + 1)
  have hcont : ContinuousWithinAt (fun t : ℝ => t ^ (p + 1) / (p + 1)) (Ici r) r :=
    (hderiv r (mem_Ici.mpr le_rfl)).continuousAt.continuousWithinAt
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun x hx => hderiv x (le_of_lt (mem_Ioi.mp hx)))
    (integrableOn_Ioi_rpow_of_lt hp hr) htend
  simpa [zero_sub, neg_div] using h

lemma integral_Ici_eq_Ioi {f : ℝ → ℝ} (r : ℝ) :
    ∫ x in Ici r, f x = ∫ x in Ioi r, f x :=
  integral_Ici_eq_integral_Ioi

/-! Section 2: Exact 1D Mode Representation Lemma -/

def modeP (F : FieldR) (i : Mode) (r : ℝ) : ℝ :=
  - ∫ ρ in Ici r, ρ ^ (1 - (i.1 : ℝ)) * F ρ i

lemma mode_F_sq_integrable {k : ℕ} {δ : ℝ} {u v w F : FieldR} {g : Slice}
    (hsol : IsSolution k δ u v w F g) (i : Mode) :
    IntegrableOn (fun ρ => ρ ^ (3 - 2 * δ) * F ρ i ^ 2) (Ici (1 : ℝ)) := by
  have hm := weightedMem_mode_integrable hsol.2.1 i
  have hc : 0 < (1 + eigen i) ^ ((k : ℝ) - 2) := Real.rpow_pos_of_pos (one_add_eigen_pos i) _
  have heq : (fun ρ => ρ ^ (3 - 2 * δ) * F ρ i ^ 2) =
      fun ρ => ((1 + eigen i) ^ ((k : ℝ) - 2))⁻¹ *
        (ρ ^ (-2 * (δ - 2) - 1) * energy ((k : ℝ) - 2) (F ρ) i) := by
    ext ρ
    unfold energy
    have h1 : -2 * (δ - 2) - 1 = 3 - 2 * δ := by ring
    rw [h1]
    field_simp [hc.ne']
  rw [heq]
  exact hm.const_mul _

lemma modeP_integrable_and_bound {k : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (-1 : ℝ) 0)
    {u v w F : FieldR} {g : Slice} (hsol : IsSolution k δ u v w F g)
    (i : Mode) {r : ℝ} (hr : 1 ≤ r) :
    IntegrableOn (fun ρ => ρ ^ (1 - (i.1 : ℝ)) * F ρ i) (Ici r) ∧
    |modeP F i r| ≤
      r ^ (-((i.1 : ℝ) - δ)) / Real.sqrt (2 * ((i.1 : ℝ) - δ)) *
        Real.sqrt (∫ ρ in Ici (1 : ℝ), ρ ^ (3 - 2 * δ) * F ρ i ^ 2) := by
  set l : ℝ := (i.1 : ℝ)
  set a : ℝ := l - δ
  have ha : 0 < a := by have : 0 ≤ l := Nat.cast_nonneg _; linarith [hδ.2]
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  set f1 : ℝ → ℝ := fun ρ => ρ ^ (-a - 1 / 2)
  set f2 : ℝ → ℝ := fun ρ => ρ ^ (3 / 2 - δ) * F ρ i
  have hf1_m : AEStronglyMeasurable f1 (volume.restrict (Ici r)) :=
    (measurable_id.pow_const _).aestronglyMeasurable
  have hf2_m : AEStronglyMeasurable f2 (volume.restrict (Ici r)) :=
    ((measurable_id.pow_const _).aestronglyMeasurable).mul
      ((hsol.2.1.1 i).mono_measure (Measure.restrict_mono (Ici_subset_Ici.mpr hr) le_rfl))
  have hf1_sq : IntegrableOn (fun ρ => f1 ρ ^ 2) (Ici r) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (integrableOn_Ioi_rpow_of_lt (a := -2 * a - 1) (by linarith) hr0).congr_fun ?_
      measurableSet_Ioi
    intro ρ hρ
    have hρ0 : 0 < ρ := lt_trans hr0 hρ
    simp only [f1]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    congr 1; norm_num; ring
  have hf2_sq_1 : IntegrableOn (fun ρ => f2 ρ ^ 2) (Ici (1 : ℝ)) := by
    refine (mode_F_sq_integrable hsol i).congr_fun ?_ measurableSet_Ici
    intro ρ hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
    simp only [f2, mul_pow]
    rw [← Real.rpow_natCast (ρ ^ _), ← Real.rpow_mul hρ0.le]
    congr 2; norm_num; ring
  have hf2_sq : IntegrableOn (fun ρ => f2 ρ ^ 2) (Ici r) :=
    hf2_sq_1.mono_set (Ici_subset_Ici.mpr hr)
  have hprod_eq : ∀ ρ ∈ Ici r, f1 ρ * f2 ρ = ρ ^ (1 - l) * F ρ i := by
    intro ρ hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le hr0 hρ
    simp only [f1, f2]
    rw [← mul_assoc, ← Real.rpow_add hρ0]
    congr 2; simp only [a]; ring
  have hint : IntegrableOn (fun ρ => ρ ^ (1 - l) * F ρ i) (Ici r) :=
    (integrableOn_mul_of_sq hf1_m hf2_m hf1_sq hf2_sq).congr_fun hprod_eq measurableSet_Ici
  refine ⟨hint, ?_⟩
  have hcs := abs_integral_mul_le_sqrt hf1_m hf2_m hf1_sq hf2_sq
  have hcs' : |modeP F i r| ≤
      Real.sqrt (∫ ρ in Ici r, f1 ρ ^ 2) * Real.sqrt (∫ ρ in Ici r, f2 ρ ^ 2) := by
    unfold modeP
    rw [abs_neg, ← setIntegral_congr_fun measurableSet_Ici hprod_eq]
    exact hcs
  have hI1 : ∫ ρ in Ici r, f1 ρ ^ 2 = r ^ (-2 * a) / (2 * a) := by
    rw [integral_Ici_eq_Ioi]
    have hcongr : ∫ ρ in Ioi r, f1 ρ ^ 2 = ∫ ρ in Ioi r, ρ ^ (-2 * a - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      have hρ0 : 0 < ρ := lt_trans hr0 hρ
      simp only [f1]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
      congr 1; norm_num; ring
    rw [hcongr, integral_Ioi_rpow_eq hr0 (by linarith)]
    have h1 : -2 * a - 1 + 1 = -2 * a := by ring
    rw [h1]
    field_simp [ha.ne']
  have hsqrt1 : Real.sqrt (∫ ρ in Ici r, f1 ρ ^ 2) = r ^ (-a) / Real.sqrt (2 * a) := by
    rw [hI1, Real.sqrt_div (Real.rpow_nonneg hr0.le _)]
    congr 1
    rw [show -2 * a = (-a) * (2 : ℕ) by norm_num; ring, Real.rpow_mul hr0.le,
      Real.rpow_natCast, Real.sqrt_sq (Real.rpow_nonneg hr0.le _)]
  have hI2 : ∫ ρ in Ici r, f2 ρ ^ 2 ≤ ∫ ρ in Ici (1 : ℝ), ρ ^ (3 - 2 * δ) * F ρ i ^ 2 := by
    have h1 : ∫ ρ in Ici r, f2 ρ ^ 2 ≤ ∫ ρ in Ici (1 : ℝ), f2 ρ ^ 2 :=
      setIntegral_mono_set hf2_sq_1 (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (Ici_subset_Ici.mpr hr))
    have h2 : ∫ ρ in Ici (1 : ℝ), f2 ρ ^ 2 = ∫ ρ in Ici (1 : ℝ), ρ ^ (3 - 2 * δ) * F ρ i ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ici fun ρ hρ => ?_
      have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
      simp only [f2, mul_pow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
      congr 2; norm_num; ring
    linarith
  rw [hsqrt1] at hcs'
  exact hcs'.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hI2) (by positivity))

lemma rpow_ac_on_interval (p : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    AbsolutelyContinuousOnInterval (fun r : ℝ => r ^ p) 1 R := by
  have hcd : ContDiffOn ℝ 1 (fun r : ℝ => r ^ p) (uIcc 1 R) := by
    rw [uIcc_of_le hR]
    refine ContDiffOn.rpow_const_of_ne contDiffOn_id fun x hx => ?_
    exact (lt_of_lt_of_le zero_lt_one hx.1).ne'
  exact hcd.absolutelyContinuousOnInterval

lemma modeP_identity {k : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (-1 : ℝ) 0)
    {u v w F : FieldR} {g : Slice} (hsol : IsSolution k δ u v w F g)
    (i : Mode) {r : ℝ} (hr : 1 ≤ r) :
    r ^ (1 - (i.1 : ℝ)) * v r i + ((i.1 : ℝ) + 1) * r ^ (-(i.1 : ℝ)) * u r i = modeP F i r := by
  set l : ℝ := (i.1 : ℝ)
  set H : ℝ → ℝ := fun t => t ^ (1 - l) * v t i + (l + 1) * t ^ (-l) * u t i
  have hAC : ∀ R : ℝ, 1 ≤ R → AbsolutelyContinuousOnInterval H 1 R := by
    intro R hR
    have hu_ac := (hsol.2.2.2.2.2.1 i).1 R hR
    have hv_ac := (hsol.2.2.2.2.2.2.1 i).1 R hR
    exact ((rpow_ac_on_interval (1 - l) hR).mul hv_ac).add
      (((rpow_ac_on_interval (-l) hR).const_mul (l + 1)).mul hu_ac)
  have hderiv_ae : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)),
      HasDerivAt H (t ^ (1 - l) * F t i) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (hsol.2.2.2.2.2.1 i).2, (hsol.2.2.2.2.2.2.1 i).2, hsol.2.2.2.2.2.2.2.1]
      with t ht hdu hdv hpde
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have h1 := (Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := 1 - l)).mul hdv
    have h2 := ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := -l)).const_mul (l + 1)).mul hdu
    have hsum := h1.add h2
    refine hsum.congr_deriv ?_
    have hp := hpde i
    have heig : eigen i = l * (l + 1) := rfl
    rw [heig] at hp
    have hr1 : t ^ (1 - l - 1) = t ^ (-l) := by congr 1; ring
    have hr2 : t ^ (-l - 1) = t ^ (1 - l) * t ^ (-2 : ℝ) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hr3 : t ^ (-l) = t ^ (1 - l) * t ^ (-1 : ℝ) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hr4 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
    have hr5 : t ^ (-1 : ℝ) = t⁻¹ := Real.rpow_neg_one t
    rw [hr1, hr2, hr3, hr4, hr5]
    have hpow0 : t ^ (1 - l) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    field_simp [ht0.ne']
    nlinarith [hp]
  have hsub : ∀ R : ℝ, r ≤ R → H R - H r = ∫ ρ in r..R, ρ ^ (1 - l) * F ρ i := by
    intro R hR
    have h1R : 1 ≤ R := le_trans hr hR
    have hAC_rR : AbsolutelyContinuousOnInterval H r R :=
      (hAC R h1R).mono (by rw [uIcc_of_le hR, uIcc_of_le h1R]; exact Icc_subset_Icc_left hr)
    rw [← hAC_rR.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    have hae : ∀ᵐ t ∂volume, t ∈ Ioi (1 : ℝ) → deriv H t = t ^ (1 - l) * F t i := by
      rw [ae_restrict_iff' measurableSet_Ioi] at hderiv_ae
      filter_upwards [hderiv_ae] with t ht ht1
      exact (ht ht1).deriv
    filter_upwards [hae] with t ht ht_mem
    rw [uIoc_of_le hR] at ht_mem
    exact ht (lt_of_le_of_lt hr ht_mem.1)
  have hint_F : IntegrableOn (fun ρ => ρ ^ (1 - l) * F ρ i) (Ioi r) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp (modeP_integrable_and_bound hδ hsol i hr).1
  have htend_int : Tendsto (fun R : ℝ => ∫ ρ in r..R, ρ ^ (1 - l) * F ρ i) atTop
      (𝓝 (∫ ρ in Ioi r, ρ ^ (1 - l) * F ρ i)) :=
    intervalIntegral_tendsto_integral_Ioi r hint_F tendsto_id
  set L : ℝ := H r + ∫ ρ in Ioi r, ρ ^ (1 - l) * F ρ i
  have htend_H : Tendsto H atTop (𝓝 L) := by
    have h1 : Tendsto (fun R => H r + ∫ ρ in r..R, ρ ^ (1 - l) * F ρ i) atTop (𝓝 L) :=
      tendsto_const_nhds.add htend_int
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop r] with R hR
    linarith [hsub R hR]
  -- Show L = 0 using integrability of t^(-1) * H(t)^2 on Ici 1
  have hH_int : IntegrableOn (fun t => t ^ (-1 : ℝ) * H t ^ 2) (Ici (1 : ℝ)) := by
    have hu_int := weightedMem_mode_integrable hsol.2.2.1 i
    have hv_int := weightedMem_mode_integrable hsol.2.2.2.1 i
    have hu_raw : IntegrableOn (fun t => t ^ (-2 * δ - 1) * u t i ^ 2) (Ici (1 : ℝ)) := by
      have hc : 0 < (1 + eigen i) ^ (k : ℝ) := Real.rpow_pos_of_pos (one_add_eigen_pos i) _
      have heq : (fun t => t ^ (-2 * δ - 1) * u t i ^ 2) =
          fun t => ((1 + eigen i) ^ (k : ℝ))⁻¹ * (t ^ (-2 * δ - 1) * energy (k : ℝ) (u t) i) := by
        ext t; unfold energy; field_simp [hc.ne']
      rw [heq]; exact hu_int.const_mul _
    have hv_raw : IntegrableOn (fun t => t ^ (-2 * (δ - 1) - 1) * v t i ^ 2) (Ici (1 : ℝ)) := by
      have hc : 0 < (1 + eigen i) ^ ((k : ℝ) - 1) := Real.rpow_pos_of_pos (one_add_eigen_pos i) _
      have heq : (fun t => t ^ (-2 * (δ - 1) - 1) * v t i ^ 2) =
          fun t => ((1 + eigen i) ^ ((k : ℝ) - 1))⁻¹ *
            (t ^ (-2 * (δ - 1) - 1) * energy ((k : ℝ) - 1) (v t) i) := by
        ext t; unfold energy; field_simp [hc.ne']
      rw [heq]; exact hv_int.const_mul _
    have hdom : IntegrableOn (fun t => 2 * (t ^ (-2 * (δ - 1) - 1) * v t i ^ 2) +
        2 * (l + 1) ^ 2 * (t ^ (-2 * δ - 1) * u t i ^ 2)) (Ici (1 : ℝ)) :=
      (hv_raw.const_mul 2).add (hu_raw.const_mul (2 * (l + 1) ^ 2))
    have hHm : AEStronglyMeasurable (fun t => t ^ (-1 : ℝ) * H t ^ 2)
        (volume.restrict (Ici (1 : ℝ))) := by
      have hm1 : AEStronglyMeasurable (fun t : ℝ => t ^ (1 - l) * v t i)
          (volume.restrict (Ici (1 : ℝ))) :=
        (measurable_id.pow_const _).aestronglyMeasurable.mul (hsol.2.2.2.1.1 i)
      have hm2 : AEStronglyMeasurable (fun t : ℝ => (l + 1) * t ^ (-l) * u t i)
          (volume.restrict (Ici (1 : ℝ))) :=
        (aestronglyMeasurable_const.mul (measurable_id.pow_const _).aestronglyMeasurable).mul
          (hsol.2.2.1.1 i)
      exact (measurable_id.pow_const _).aestronglyMeasurable.mul ((hm1.add hm2).pow 2)
    refine hdom.mono' hHm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have h2a : 0 ≤ 2 * (l - δ) := by have : 0 ≤ l := Nat.cast_nonneg _; linarith [hδ.2]
    have hpow_le : t ^ (-1 : ℝ) ≤ t ^ (2 * (l - δ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (sq_nonneg _))]
    have hH2 : H t ^ 2 ≤ 2 * (t ^ (1 - l) * v t i) ^ 2 + 2 * ((l + 1) * t ^ (-l) * u t i) ^ 2 := by
      simp only [H]; nlinarith [sq_nonneg (t ^ (1 - l) * v t i - (l + 1) * t ^ (-l) * u t i)]
    have hstep1 : t ^ (-1 : ℝ) * H t ^ 2 ≤ t ^ (2 * (l - δ) - 1) * H t ^ 2 :=
      mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
    have hstep2 : t ^ (2 * (l - δ) - 1) * H t ^ 2 ≤
        t ^ (2 * (l - δ) - 1) * (2 * (t ^ (1 - l) * v t i) ^ 2 +
          2 * ((l + 1) * t ^ (-l) * u t i) ^ 2) :=
      mul_le_mul_of_nonneg_left hH2 (Real.rpow_nonneg ht0.le _)
    have hEq1 : t ^ (2 * (l - δ) - 1) * (t ^ (1 - l)) ^ 2 = t ^ (-2 * (δ - 1) - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      congr 1; norm_num; ring
    have hEq2 : t ^ (2 * (l - δ) - 1) * (t ^ (-l)) ^ 2 = t ^ (-2 * δ - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      congr 1; norm_num; ring
    have hEq : t ^ (2 * (l - δ) - 1) * (2 * (t ^ (1 - l) * v t i) ^ 2 +
        2 * ((l + 1) * t ^ (-l) * u t i) ^ 2) =
        2 * (t ^ (-2 * (δ - 1) - 1) * v t i ^ 2) +
        2 * (l + 1) ^ 2 * (t ^ (-2 * δ - 1) * u t i ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow]
      calc t ^ (2 * (l - δ) - 1) * (2 * ((t ^ (1 - l)) ^ 2 * v t i ^ 2) +
              2 * ((l + 1) ^ 2 * (t ^ (-l)) ^ 2 * u t i ^ 2))
          = 2 * ((t ^ (2 * (l - δ) - 1) * (t ^ (1 - l)) ^ 2) * v t i ^ 2) +
            2 * (l + 1) ^ 2 * ((t ^ (2 * (l - δ) - 1) * (t ^ (-l)) ^ 2) * u t i ^ 2) := by ring
        _ = _ := by rw [hEq1, hEq2]
    linarith
  have hL0 : L = 0 := by
    by_contra hLne
    have hLpos : 0 < |L| / 2 := by positivity
    have hev := (Metric.tendsto_atTop.mp htend_H) (|L| / 2) hLpos
    obtain ⟨R₀, hR₀⟩ := hev
    set R₁ : ℝ := max 1 R₀
    have hR₁_1 : 1 ≤ R₁ := le_max_left _ _
    have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁_1
    have hinv_int : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioi R₁) := by
      have hsub_int : IntegrableOn (fun t => t ^ (-1 : ℝ) * H t ^ 2) (Ioi R₁) :=
        hH_int.mono_set (Ioi_subset_Ici hR₁_1)
      refine (hsub_int.const_mul (4 / L ^ 2)).mono'
        (measurable_id.pow_const _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans hR₁_pos ht
      have htR₀ : R₀ ≤ t := le_trans (le_max_right _ _) (le_of_lt ht)
      have hdist := hR₀ t htR₀
      rw [Real.dist_eq] at hdist
      have hHge : |L| / 2 ≤ |H t| := by
        have := abs_sub_abs_le_abs_sub L (H t)
        rw [abs_sub_comm] at this
        linarith
      have hHsq : L ^ 2 / 4 ≤ H t ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hHge 2
        rw [div_pow, sq_abs, sq_abs] at h1
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      have h4 : (4 / L ^ 2) * (t ^ (-1 : ℝ) * H t ^ 2) ≥ t ^ (-1 : ℝ) := by
        have h5 : (4 / L ^ 2) * H t ^ 2 ≥ 1 := by
          have hL2 : 0 < L ^ 2 := sq_pos_of_ne_zero hLne
          rw [ge_iff_le, div_mul_eq_mul_div, one_le_div hL2]
          linarith
        calc t ^ (-1 : ℝ) = 1 * t ^ (-1 : ℝ) := (one_mul _).symm
          _ ≤ ((4 / L ^ 2) * H t ^ 2) * t ^ (-1 : ℝ) :=
              mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg ht0.le _)
          _ = (4 / L ^ 2) * (t ^ (-1 : ℝ) * H t ^ 2) := by ring
      exact h4
    rw [integrableOn_Ioi_rpow_iff hR₁_pos] at hinv_int
    linarith
  unfold modeP
  rw [integral_Ici_eq_Ioi]
  linarith

lemma mode_u_identity {k : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (-1 : ℝ) 0)
    {u v w F : FieldR} {g : Slice} (hsol : IsSolution k δ u v w F g)
    (i : Mode) {r : ℝ} (hr : 1 ≤ r) :
    r ^ ((i.1 : ℝ) + 1) * u r i = g i + ∫ σ in (1 : ℝ)..r, σ ^ (2 * (i.1 : ℝ)) * modeP F i σ := by
  set l : ℝ := (i.1 : ℝ)
  set K : ℝ → ℝ := fun t => t ^ (l + 1) * u t i
  have hAC : AbsolutelyContinuousOnInterval K 1 r :=
    (rpow_ac_on_interval (l + 1) hr).mul ((hsol.2.2.2.2.2.1 i).1 r hr)
  have hderiv_ae : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)),
      HasDerivAt K (t ^ (2 * l) * modeP F i t) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, (hsol.2.2.2.2.2.1 i).2] with t ht hdu
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have h1 := (Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := l + 1)).mul hdu
    refine h1.congr_deriv ?_
    rw [← modeP_identity hδ hsol i (le_of_lt ht)]
    have h2 : t ^ (2 * l) * t ^ (1 - l) = t ^ (l + 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have h3 : t ^ (2 * l) * t ^ (-l) = t ^ (l + 1 - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    calc (l + 1) * t ^ (l + 1 - 1) * u t i + t ^ (l + 1) * v t i
        = (l + 1) * (t ^ (2 * l) * t ^ (-l)) * u t i + (t ^ (2 * l) * t ^ (1 - l)) * v t i := by rw [h2, h3]
      _ = t ^ (2 * l) * (t ^ (1 - l) * v t i + (l + 1) * t ^ (-l) * u t i) := by ring
  have hK1 : K 1 = g i := by
    simp [K, hsol.2.2.2.2.2.2.2.2]
  have hftc := hAC.integral_deriv_eq_sub
  rw [hK1] at hftc
  have hcongr : ∫ σ in (1 : ℝ)..r, deriv K σ =
      ∫ σ in (1 : ℝ)..r, σ ^ (2 * l) * modeP F i σ := by
    apply intervalIntegral.integral_congr_ae
    have hae : ∀ᵐ t ∂volume, t ∈ Ioi (1 : ℝ) → deriv K t = t ^ (2 * l) * modeP F i t := by
      rw [ae_restrict_iff' measurableSet_Ioi] at hderiv_ae
      filter_upwards [hderiv_ae] with t ht ht1
      exact (ht ht1).deriv
    filter_upwards [hae] with t ht ht_mem
    rw [uIoc_of_le hr] at ht_mem
    exact ht ht_mem.1
  linarith

lemma mode_u_v_continuousOn {k : ℕ} {δ : ℝ} {u v w F : FieldR} {g : Slice}
    (hsol : IsSolution k δ u v w F g) (i : Mode) :
    ContinuousOn (fun r => u r i) (Ici (1 : ℝ)) ∧
    ContinuousOn (fun r => v r i) (Ici (1 : ℝ)) := by
  have hAC_cont : ∀ (a b : FieldR), radialDerivative a b →
      ContinuousOn (fun r => a r i) (Ici (1 : ℝ)) := by
    intro a b hab
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]
    intro ⟨r, hr⟩
    have hR : 1 ≤ r + 1 := by linarith [mem_Ici.mp hr]
    have hcontR : ContinuousOn (fun t => a t i) (Icc 1 (r + 1)) := by
      have h := ((hab i).1 (r + 1) hR).uniformContinuousOn.continuousOn
      rwa [uIcc_of_le hR] at h
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨η, hη, hball⟩ := Metric.continuousOn_iff.mp hcontR r ⟨hr, by linarith⟩ ε hε
    refine ⟨min η 1, lt_min hη zero_lt_one, fun ⟨t, ht⟩ htr => ?_⟩
    have htr' : |t - r| < min η 1 := by simpa [Subtype.dist_eq, Real.dist_eq] using htr
    have htIcc : t ∈ Icc 1 (r + 1) := by
      refine ⟨ht, ?_⟩
      have := (abs_lt.mp (lt_of_lt_of_le htr' (min_le_right _ _))).2
      linarith
    exact hball t htIcc (by simpa [Real.dist_eq] using lt_of_lt_of_le htr' (min_le_left _ _))
  exact ⟨hAC_cont u v hsol.2.2.2.2.2.1, hAC_cont v w hsol.2.2.2.2.2.2.1⟩

lemma modeP_continuousOn {k : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (-1 : ℝ) 0)
    {u v w F : FieldR} {g : Slice} (hsol : IsSolution k δ u v w F g) (i : Mode) :
    ContinuousOn (modeP F i) (Ici (1 : ℝ)) := by
  have ⟨hcu, hcv⟩ := mode_u_v_continuousOn hsol i
  have h1 : ContinuousOn (fun r => r ^ (1 - (i.1 : ℝ)) * v r i +
      ((i.1 : ℝ) + 1) * r ^ (-(i.1 : ℝ)) * u r i) (Ici (1 : ℝ)) := by
    have hp1 : ContinuousOn (fun r : ℝ => r ^ (1 - (i.1 : ℝ))) (Ici (1 : ℝ)) :=
      continuousOn_id.rpow_const fun x hx => Or.inl (lt_of_lt_of_le zero_lt_one hx).ne'
    have hp2 : ContinuousOn (fun r : ℝ => r ^ (-(i.1 : ℝ))) (Ici (1 : ℝ)) :=
      continuousOn_id.rpow_const fun x hx => Or.inl (lt_of_lt_of_le zero_lt_one hx).ne'
    exact (hp1.mul hcv).add ((continuousOn_const.mul hp2).mul hcu)
  exact h1.congr fun r hr => (modeP_identity hδ hsol i hr).symm

lemma mode_v_identity {k : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (-1 : ℝ) 0)
    {u v w F : FieldR} {g : Slice} (hsol : IsSolution k δ u v w F g)
    (i : Mode) {r : ℝ} (hr : 1 ≤ r) :
    r ^ (-δ + 1) * v r i =
      r ^ ((i.1 : ℝ) - δ) * modeP F i r - ((i.1 : ℝ) + 1) * (r ^ (-δ) * u r i) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hP := modeP_identity hδ hsol i hr
  have hmul := congrArg (fun x => r ^ ((i.1 : ℝ) - δ) * x) hP
  rw [mul_add, ← mul_assoc, ← Real.rpow_add hr0,
    show (i.1 : ℝ) - δ + (1 - (i.1 : ℝ)) = -δ + 1 by ring] at hmul
  have h2 : r ^ ((i.1 : ℝ) - δ) * (((i.1 : ℝ) + 1) * r ^ (-(i.1 : ℝ)) * u r i) =
      ((i.1 : ℝ) + 1) * (r ^ (-δ) * u r i) := by
    calc r ^ ((i.1 : ℝ) - δ) * (((i.1 : ℝ) + 1) * r ^ (-(i.1 : ℝ)) * u r i)
        = ((i.1 : ℝ) + 1) * ((r ^ ((i.1 : ℝ) - δ) * r ^ (-(i.1 : ℝ))) * u r i) := by ring
      _ = ((i.1 : ℝ) + 1) * (r ^ (-δ) * u r i) := by
          rw [← Real.rpow_add hr0]; congr 2; ring
  rw [h2] at hmul
  linarith

/-! Section 3: Proof of Part 1 (Question 1 sharp positive estimate) -/

lemma part1_mode_bounds {k : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (-1 : ℝ) 0)
    {u v w F : FieldR} {g : Slice} (hsol : IsSolution k δ u v w F g)
    (i : Mode) {r : ℝ} (hr : 1 ≤ r) :
    let l : ℝ := (i.1 : ℝ)
    let a : ℝ := l - δ
    let b : ℝ := l + 1 + δ
    let N : ℝ := Real.sqrt (∫ ρ in Ici (1 : ℝ), ρ ^ (3 - 2 * δ) * F ρ i ^ 2)
    |r ^ (-δ) * u r i| ≤ |g i| + N / (b * Real.sqrt (2 * a)) ∧
    |r ^ (-δ + 1) * v r i| ≤ (l + 1) * |g i| + (1 + (l + 1) / b) * (N / Real.sqrt (2 * a)) := by
  intro l a b N
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  have ha : 0 < a := by simp only [a]; linarith [hδ.2]
  have hb : 0 < b := by simp only [b]; linarith [hδ.1]
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hP_bd : ∀ σ, 1 ≤ σ → |modeP F i σ| ≤ σ ^ (-a) * (N / Real.sqrt (2 * a)) := by
    intro σ hσ
    have h := (modeP_integrable_and_bound hδ hsol i hσ).2
    simpa only [a, N, div_mul_eq_mul_div, mul_div_assoc] using h
  have hu_eq : r ^ (-δ) * u r i =
      r ^ (-b) * g i + r ^ (-b) * ∫ σ in (1 : ℝ)..r, σ ^ (2 * l) * modeP F i σ := by
    have h := congrArg (fun x => r ^ (-b) * x) (mode_u_identity hδ hsol i hr)
    rw [← mul_assoc, ← Real.rpow_add hr0,
      show -b + ((i.1 : ℝ) + 1) = -δ by simp only [b]; ring] at h
    rw [h, mul_add]
  have hint_bd : |∫ σ in (1 : ℝ)..r, σ ^ (2 * l) * modeP F i σ| ≤
      r ^ b / b * (N / Real.sqrt (2 * a)) := by
    have hcontP : ContinuousOn (fun σ => σ ^ (2 * l) * modeP F i σ) (uIcc 1 r) := by
      rw [uIcc_of_le hr]
      refine (continuousOn_id.rpow_const fun x hx =>
        Or.inl (lt_of_lt_of_le zero_lt_one hx.1).ne').mul
        ((modeP_continuousOn hδ hsol i).mono Icc_subset_Ici_self)
    have hcontR : ContinuousOn (fun σ : ℝ => σ ^ (b - 1) * (N / Real.sqrt (2 * a))) (uIcc 1 r) := by
      rw [uIcc_of_le hr]
      exact (continuousOn_id.rpow_const fun x hx =>
        Or.inl (lt_of_lt_of_le zero_lt_one hx.1).ne').mul continuousOn_const
    have h1 : |∫ σ in (1 : ℝ)..r, σ ^ (2 * l) * modeP F i σ| ≤
        ∫ σ in (1 : ℝ)..r, σ ^ (b - 1) * (N / Real.sqrt (2 * a)) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hr).trans ?_
      refine intervalIntegral.integral_mono_on hr hcontP.abs.intervalIntegrable
        hcontR.intervalIntegrable fun σ hσ => ?_
      have hσ0 : 0 < σ := lt_of_lt_of_le zero_lt_one hσ.1
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hσ0.le _)]
      calc σ ^ (2 * l) * |modeP F i σ|
          ≤ σ ^ (2 * l) * (σ ^ (-a) * (N / Real.sqrt (2 * a))) :=
            mul_le_mul_of_nonneg_left (hP_bd σ hσ.1) (Real.rpow_nonneg hσ0.le _)
        _ = (σ ^ (2 * l) * σ ^ (-a)) * (N / Real.sqrt (2 * a)) := by ring
        _ = σ ^ (b - 1) * (N / Real.sqrt (2 * a)) := by
            rw [← Real.rpow_add hσ0]; congr 2; simp only [a, b]; ring
    have h2 : ∫ σ in (1 : ℝ)..r, σ ^ (b - 1) * (N / Real.sqrt (2 * a)) =
        ((r ^ b - 1) / b) * (N / Real.sqrt (2 * a)) := by
      rw [intervalIntegral.integral_mul_const,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < b - 1))]
      simp only [sub_add_cancel, Real.one_rpow]
    have h3 : (r ^ b - 1) / b ≤ r ^ b / b :=
      div_le_div_of_nonneg_right (by linarith) hb.le
    calc |∫ σ in (1 : ℝ)..r, σ ^ (2 * l) * modeP F i σ|
        ≤ ((r ^ b - 1) / b) * (N / Real.sqrt (2 * a)) := by rw [← h2]; exact h1
      _ ≤ r ^ b / b * (N / Real.sqrt (2 * a)) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
  have hrb_le1 : r ^ (-b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  have hrb_nn : 0 ≤ r ^ (-b) := Real.rpow_nonneg hr0.le _
  have hu_bd : |r ^ (-δ) * u r i| ≤ |g i| + N / (b * Real.sqrt (2 * a)) := by
    rw [hu_eq]
    refine (abs_add_le _ _).trans ?_
    have h1 : |r ^ (-b) * g i| ≤ |g i| := by
      rw [abs_mul, abs_of_nonneg hrb_nn]
      exact mul_le_of_le_one_left (abs_nonneg _) hrb_le1
    have h2 : |r ^ (-b) * ∫ σ in (1 : ℝ)..r, σ ^ (2 * l) * modeP F i σ| ≤
        N / (b * Real.sqrt (2 * a)) := by
      rw [abs_mul, abs_of_nonneg hrb_nn]
      calc r ^ (-b) * |∫ σ in (1 : ℝ)..r, σ ^ (2 * l) * modeP F i σ|
          ≤ r ^ (-b) * (r ^ b / b * (N / Real.sqrt (2 * a))) :=
            mul_le_mul_of_nonneg_left hint_bd hrb_nn
        _ = (r ^ (-b) * r ^ b) * (N / (b * Real.sqrt (2 * a))) := by ring
        _ = N / (b * Real.sqrt (2 * a)) := by
            rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero, one_mul]
    linarith
  refine ⟨hu_bd, ?_⟩
  rw [mode_v_identity hδ hsol i hr]
  refine (abs_sub _ _).trans ?_
  have hP_r : |r ^ a * modeP F i r| ≤ N / Real.sqrt (2 * a) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
    calc r ^ a * |modeP F i r|
        ≤ r ^ a * (r ^ (-a) * (N / Real.sqrt (2 * a))) :=
          mul_le_mul_of_nonneg_left (hP_bd r hr) (Real.rpow_nonneg hr0.le _)
      _ = (r ^ a * r ^ (-a)) * (N / Real.sqrt (2 * a)) := by ring
      _ = N / Real.sqrt (2 * a) := by
          rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, one_mul]
  have hu_r : |(l + 1) * (r ^ (-δ) * u r i)| ≤
      (l + 1) * |g i| + ((l + 1) / b) * (N / Real.sqrt (2 * a)) := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    calc (l + 1) * |r ^ (-δ) * u r i|
        ≤ (l + 1) * (|g i| + N / (b * Real.sqrt (2 * a))) :=
          mul_le_mul_of_nonneg_left hu_bd (by linarith)
      _ = (l + 1) * |g i| + ((l + 1) / b) * (N / Real.sqrt (2 * a)) := by ring
  linarith

lemma sq_comb_le {a b x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a * y ^ 2 + b * x ^ 2 ≤ max a b * (x + y) ^ 2 := by
  have h1 : a * y ^ 2 ≤ max a b * y ^ 2 := mul_le_mul_of_nonneg_right (le_max_left a b) (sq_nonneg y)
  have h2 : b * x ^ 2 ≤ max a b * x ^ 2 := mul_le_mul_of_nonneg_right (le_max_right a b) (sq_nonneg x)
  have h3 : 0 ≤ max a b * (2 * x * y) := mul_nonneg (le_trans ha (le_max_left a b)) (by positivity)
  linarith [show max a b * (x + y) ^ 2 = max a b * x ^ 2 + max a b * y ^ 2 + max a b * (2 * x * y) by ring]

lemma part1_pow_u {δ : ℝ} (hδ : δ ∈ Ioo (-1 : ℝ) 0) (i : Mode) :
    let c₁ : ℝ := min (-δ) (1 / 2)
    let c₂ : ℝ := 1 + δ
    (1 + eigen i) ^ (3 / 2 : ℝ) / (((i.1 : ℝ) + 1 + δ) ^ 2 * (2 * ((i.1 : ℝ) - δ))) ≤
      (4 / (c₂ ^ 2 * c₁)) / 2 := by
  intro c₁ c₂
  have hc₁ : 0 < c₁ := lt_min (by linarith [hδ.2]) (by norm_num)
  have hc₂ : 0 < c₂ := by linarith [hδ.1]
  have ha : c₁ * ((i.1 : ℝ) + 1) ≤ (i.1 : ℝ) - δ := by
    rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_add, mul_one, zero_sub]; exact min_le_left _ _
    · have h1 : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hpos
      have h2 : c₁ ≤ 1 / 2 := min_le_right _ _
      nlinarith [hδ.2]
  have hb : c₂ * ((i.1 : ℝ) + 1) ≤ (i.1 : ℝ) + 1 + δ := by
    have h0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
    simp only [c₂]; nlinarith [hδ.2]
  have hl1 : (1 : ℝ) ≤ (i.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
  have ha0 : 0 < (i.1 : ℝ) - δ := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < (i.1 : ℝ) + 1 + δ := lt_of_lt_of_le (by positivity) hb
  have hnum : (1 + eigen i) ^ (3 / 2 : ℝ) ≤ 2 * Real.sqrt 2 * ((i.1 : ℝ) + 1) ^ 3 := by
    have h1 : (1 + eigen i) ^ (3 / 2 : ℝ) ≤ (2 * ((i.1 : ℝ) + 1) ^ 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (one_add_eigen_pos i).le (one_add_eigen_le i) (by norm_num)
    have h2 : (2 * ((i.1 : ℝ) + 1) ^ 2) ^ (3 / 2 : ℝ) =
        (2 : ℝ) ^ (3 / 2 : ℝ) * ((i.1 : ℝ) + 1) ^ 3 := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast ((i.1 : ℝ) + 1) 2,
        ← Real.rpow_mul (by positivity)]
      congr 1
      rw [show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h3 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h2, h3] at h1
    exact h1
  have hnum4 : (1 + eigen i) ^ (3 / 2 : ℝ) ≤ 4 * ((i.1 : ℝ) + 1) ^ 3 := by
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (i.1 : ℝ) + 1) 3]
  have hden : 2 * c₂ ^ 2 * c₁ * ((i.1 : ℝ) + 1) ^ 3 ≤
      ((i.1 : ℝ) + 1 + δ) ^ 2 * (2 * ((i.1 : ℝ) - δ)) := by
    have hb2 : (c₂ * ((i.1 : ℝ) + 1)) ^ 2 ≤ ((i.1 : ℝ) + 1 + δ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb 2
    have hprod := mul_le_mul hb2 (mul_le_mul_of_nonneg_left ha zero_le_two) (by positivity) (by positivity)
    linarith [show (c₂ * ((i.1 : ℝ) + 1)) ^ 2 * (2 * (c₁ * ((i.1 : ℝ) + 1))) =
      2 * c₂ ^ 2 * c₁ * ((i.1 : ℝ) + 1) ^ 3 by ring]
  have hKu : (4 / (c₂ ^ 2 * c₁)) / 2 = 2 / (c₂ ^ 2 * c₁) := by ring
  rw [hKu, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1 + eigen i) ^ (3 / 2 : ℝ) * (c₂ ^ 2 * c₁) ≤
      4 * ((i.1 : ℝ) + 1) ^ 3 * (c₂ ^ 2 * c₁) :=
    mul_le_mul_of_nonneg_right hnum4 (by positivity)
  linarith

lemma part1_pow_v {δ : ℝ} (hδ : δ ∈ Ioo (-1 : ℝ) 0) (i : Mode) :
    let c₁ : ℝ := min (-δ) (1 / 2)
    let c₂ : ℝ := 1 + δ
    (1 + eigen i) ^ (1 / 2 : ℝ) * (1 + ((i.1 : ℝ) + 1) / ((i.1 : ℝ) + 1 + δ)) ^ 2 /
      (2 * ((i.1 : ℝ) - δ)) ≤ (4 * (1 + 1 / c₂) ^ 2 / c₁) / 2 := by
  intro c₁ c₂
  have hc₁ : 0 < c₁ := lt_min (by linarith [hδ.2]) (by norm_num)
  have hc₂ : 0 < c₂ := by linarith [hδ.1]
  have ha : c₁ * ((i.1 : ℝ) + 1) ≤ (i.1 : ℝ) - δ := by
    rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_add, mul_one, zero_sub]; exact min_le_left _ _
    · have h1 : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hpos
      have h2 : c₁ ≤ 1 / 2 := min_le_right _ _
      nlinarith [hδ.2]
  have hb : c₂ * ((i.1 : ℝ) + 1) ≤ (i.1 : ℝ) + 1 + δ := by
    have h0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
    simp only [c₂]; nlinarith [hδ.2]
  have hl1 : (1 : ℝ) ≤ (i.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
  have ha0 : 0 < (i.1 : ℝ) - δ := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < (i.1 : ℝ) + 1 + δ := lt_of_lt_of_le (by positivity) hb
  have hnum1 : (1 + eigen i) ^ (1 / 2 : ℝ) ≤ 2 * ((i.1 : ℝ) + 1) := by
    have h1 : (1 + eigen i) ^ (1 / 2 : ℝ) ≤ (2 * ((i.1 : ℝ) + 1) ^ 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (one_add_eigen_pos i).le (one_add_eigen_le i) (by norm_num)
    have h2 : (2 * ((i.1 : ℝ) + 1) ^ 2) ^ (1 / 2 : ℝ) = Real.sqrt 2 * ((i.1 : ℝ) + 1) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.sqrt_eq_rpow,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have hfrac : ((i.1 : ℝ) + 1) / ((i.1 : ℝ) + 1 + δ) ≤ 1 / c₂ := by
    rw [div_le_div_iff₀ hb0 hc₂]; linarith
  have hbr : (1 + ((i.1 : ℝ) + 1) / ((i.1 : ℝ) + 1 + δ)) ^ 2 ≤ (1 + 1 / c₂) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hKv : (4 * (1 + 1 / c₂) ^ 2 / c₁) / 2 = 2 * (1 + 1 / c₂) ^ 2 / c₁ := by ring
  rw [hKv, div_le_div_iff₀ (by positivity) hc₁]
  have hprod := mul_le_mul hnum1 hbr (by positivity) (by positivity)
  nlinarith [ha, sq_nonneg (1 + 1 / c₂)]

lemma part1_main (k : ℕ) (hk : 2 ≤ k) (δ : ℝ) (hδ : δ ∈ Ioo (-1 : ℝ) 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v w F : FieldR) (g : Slice),
      IsSolution k δ u v w F g →
      contMem δ ((k : ℝ) - 1 / 2) u ∧
      contMem (δ - 1) ((k : ℝ) - 3 / 2) v ∧
      ∀ r ∈ Ici (1 : ℝ), ∀ s ∈ Ici (1 : ℝ),
        r ^ (-δ) * sobNorm ((k : ℝ) - 1 / 2) (u r) +
          s ^ (-δ + 1) * sobNorm ((k : ℝ) - 3 / 2) (v s) ≤
          C * (weightedNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g) := by
  set c₁ : ℝ := min (-δ) (1 / 2)
  set c₂ : ℝ := 1 + δ
  have hc₁ : 0 < c₁ := lt_min (by linarith [hδ.2]) (by norm_num)
  have hc₂ : 0 < c₂ := by linarith [hδ.1]
  set K_u : ℝ := 4 / (c₂ ^ 2 * c₁)
  set K_v : ℝ := 4 * (1 + 1 / c₂) ^ 2 / c₁
  set C_u : ℝ := Real.sqrt (max 2 K_u)
  set C_v : ℝ := Real.sqrt (max 4 K_v)
  refine ⟨C_u + C_v, by positivity, ?_⟩
  intro u v w F g hsol
  obtain ⟨hF_sum, hF_eq⟩ := tsum_mode_integral_eq_weightedNorm_sq hsol.2.1
  set E_F : Mode → ℝ := fun i =>
    ∫ ρ in Ici (1 : ℝ), ρ ^ (-2 * (δ - 2) - 1) * energy ((k : ℝ) - 2) (F ρ) i
  have hE_F_eq : ∀ i, E_F i = (1 + eigen i) ^ ((k : ℝ) - 2) *
      ∫ ρ in Ici (1 : ℝ), ρ ^ (3 - 2 * δ) * F ρ i ^ 2 := by
    intro i
    simp only [E_F, energy]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun ρ _ => ?_
    have h1 : -2 * (δ - 2) - 1 = 3 - 2 * δ := by ring
    rw [h1]; ring
  have hE_F_nn : ∀ i, 0 ≤ E_F i := fun i => by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with ρ hρ
    exact mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one hρ) _) (energy_nonneg _ _ _)
  have hpow_u : ∀ i : Mode,
      (1 + eigen i) ^ (3 / 2 : ℝ) / (((i.1 : ℝ) + 1 + δ) ^ 2 * (2 * ((i.1 : ℝ) - δ))) ≤ K_u / 2 :=
    part1_pow_u hδ
  have hpow_v : ∀ i : Mode,
      (1 + eigen i) ^ (1 / 2 : ℝ) * (1 + ((i.1 : ℝ) + 1) / ((i.1 : ℝ) + 1 + δ)) ^ 2 /
        (2 * ((i.1 : ℝ) - δ)) ≤ K_v / 2 :=
    part1_pow_v hδ
  have hmode_u : ∀ r ∈ Ici (1 : ℝ), ∀ i : Mode,
      (r ^ (-δ)) ^ 2 * energy ((k : ℝ) - 1 / 2) (u r) i ≤
        2 * energy (k : ℝ) g i + K_u * E_F i := by
    intro r hr i
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hu_bd := (part1_mode_bounds hδ hsol i hr).1
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hu_bd 2
    rw [sq_abs] at hsq
    set N := Real.sqrt (∫ ρ in Ici (1 : ℝ), ρ ^ (3 - 2 * δ) * F ρ i ^ 2)
    have hN2 : N ^ 2 = ∫ ρ in Ici (1 : ℝ), ρ ^ (3 - 2 * δ) * F ρ i ^ 2 := by
      apply Real.sq_sqrt
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with ρ hρ
      exact mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one hρ) _) (sq_nonneg _)
    have hsq2 : (r ^ (-δ) * u r i) ^ 2 ≤
        2 * g i ^ 2 + 2 * N ^ 2 / (((i.1 : ℝ) + 1 + δ) ^ 2 * (2 * ((i.1 : ℝ) - δ))) := by
      have ha0 : 0 < (i.1 : ℝ) - δ := by
        have : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _; linarith [hδ.2]
      have h1 : (|g i| + N / (((i.1 : ℝ) + 1 + δ) * Real.sqrt (2 * ((i.1 : ℝ) - δ)))) ^ 2 ≤
          2 * |g i| ^ 2 + 2 * (N / (((i.1 : ℝ) + 1 + δ) * Real.sqrt (2 * ((i.1 : ℝ) - δ)))) ^ 2 := by
        nlinarith [sq_nonneg (|g i| - N / (((i.1 : ℝ) + 1 + δ) * Real.sqrt (2 * ((i.1 : ℝ) - δ))))]
      rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * ((i.1 : ℝ) - δ))] at h1
      have h2 : 2 * (N ^ 2 / (((i.1 : ℝ) + 1 + δ) ^ 2 * (2 * ((i.1 : ℝ) - δ)))) =
          2 * N ^ 2 / (((i.1 : ℝ) + 1 + δ) ^ 2 * (2 * ((i.1 : ℝ) - δ))) := by ring
      linarith only [hsq, h1, h2]
    have hp_nn : 0 ≤ (1 + eigen i) ^ ((k : ℝ) - 1 / 2) :=
      Real.rpow_nonneg (one_add_eigen_pos i).le _
    have hmul := mul_le_mul_of_nonneg_left hsq2 hp_nn
    have hlhs : (1 + eigen i) ^ ((k : ℝ) - 1 / 2) * (r ^ (-δ) * u r i) ^ 2 =
        (r ^ (-δ)) ^ 2 * energy ((k : ℝ) - 1 / 2) (u r) i := by
      unfold energy; rw [mul_pow]; ring
    have h1 : (1 + eigen i) ^ ((k : ℝ) - 1 / 2) * (2 * g i ^ 2) ≤ 2 * energy (k : ℝ) g i := by
      have := energy_mono (show (k : ℝ) - 1 / 2 ≤ (k : ℝ) by linarith) g i
      unfold energy at this ⊢; linarith
    have h2 : (1 + eigen i) ^ ((k : ℝ) - 1 / 2) *
        (2 * N ^ 2 / (((i.1 : ℝ) + 1 + δ) ^ 2 * (2 * ((i.1 : ℝ) - δ)))) ≤ K_u * E_F i := by
      have hsplit : (1 + eigen i) ^ ((k : ℝ) - 1 / 2) =
          (1 + eigen i) ^ (3 / 2 : ℝ) * (1 + eigen i) ^ ((k : ℝ) - 2) := by
        rw [← Real.rpow_add (one_add_eigen_pos i)]; congr 1; ring
      rw [hsplit, hE_F_eq i, ← hN2]
      have heq : (1 + eigen i) ^ (3 / 2 : ℝ) * (1 + eigen i) ^ ((k : ℝ) - 2) *
          (2 * N ^ 2 / (((i.1 : ℝ) + 1 + δ) ^ 2 * (2 * ((i.1 : ℝ) - δ)))) =
          2 * ((1 + eigen i) ^ (3 / 2 : ℝ) / (((i.1 : ℝ) + 1 + δ) ^ 2 * (2 * ((i.1 : ℝ) - δ)))) *
            ((1 + eigen i) ^ ((k : ℝ) - 2) * N ^ 2) := by ring
      rw [heq]
      have hnn : 0 ≤ (1 + eigen i) ^ ((k : ℝ) - 2) * N ^ 2 :=
        mul_nonneg (Real.rpow_nonneg (one_add_eigen_pos i).le _) (sq_nonneg _)
      have hpu := hpow_u i
      nlinarith
    linarith
  have hmode_v : ∀ s ∈ Ici (1 : ℝ), ∀ i : Mode,
      (s ^ (-δ + 1)) ^ 2 * energy ((k : ℝ) - 3 / 2) (v s) i ≤
        4 * energy (k : ℝ) g i + K_v * E_F i := by
    intro s hs i
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hv_bd := (part1_mode_bounds hδ hsol i hs).2
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hv_bd 2
    rw [sq_abs] at hsq
    set N := Real.sqrt (∫ ρ in Ici (1 : ℝ), ρ ^ (3 - 2 * δ) * F ρ i ^ 2)
    have hN2 : N ^ 2 = ∫ ρ in Ici (1 : ℝ), ρ ^ (3 - 2 * δ) * F ρ i ^ 2 := by
      apply Real.sq_sqrt
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with ρ hρ
      exact mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one hρ) _) (sq_nonneg _)
    have ha0 : 0 < (i.1 : ℝ) - δ := by
      have : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _; linarith [hδ.2]
    have hsq2 : (s ^ (-δ + 1) * v s i) ^ 2 ≤
        2 * ((i.1 : ℝ) + 1) ^ 2 * g i ^ 2 +
        2 * (1 + ((i.1 : ℝ) + 1) / ((i.1 : ℝ) + 1 + δ)) ^ 2 * N ^ 2 / (2 * ((i.1 : ℝ) - δ)) := by
      have h1 : (((i.1 : ℝ) + 1) * |g i| +
          (1 + ((i.1 : ℝ) + 1) / ((i.1 : ℝ) + 1 + δ)) * (N / Real.sqrt (2 * ((i.1 : ℝ) - δ)))) ^ 2 ≤
          2 * (((i.1 : ℝ) + 1) * |g i|) ^ 2 +
          2 * ((1 + ((i.1 : ℝ) + 1) / ((i.1 : ℝ) + 1 + δ)) * (N / Real.sqrt (2 * ((i.1 : ℝ) - δ)))) ^ 2 := by
        nlinarith [sq_nonneg (((i.1 : ℝ) + 1) * |g i| -
          (1 + ((i.1 : ℝ) + 1) / ((i.1 : ℝ) + 1 + δ)) * (N / Real.sqrt (2 * ((i.1 : ℝ) - δ))))]
      rw [mul_pow, sq_abs, mul_pow, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * ((i.1 : ℝ) - δ))] at h1
      have h2 : 2 * ((1 + ((i.1 : ℝ) + 1) / ((i.1 : ℝ) + 1 + δ)) ^ 2 * (N ^ 2 / (2 * ((i.1 : ℝ) - δ)))) =
          2 * (1 + ((i.1 : ℝ) + 1) / ((i.1 : ℝ) + 1 + δ)) ^ 2 * N ^ 2 / (2 * ((i.1 : ℝ) - δ)) := by ring
      linarith only [hsq, h1, h2]
    have hp_nn : 0 ≤ (1 + eigen i) ^ ((k : ℝ) - 3 / 2) :=
      Real.rpow_nonneg (one_add_eigen_pos i).le _
    have hmul := mul_le_mul_of_nonneg_left hsq2 hp_nn
    have hlhs : (1 + eigen i) ^ ((k : ℝ) - 3 / 2) * (s ^ (-δ + 1) * v s i) ^ 2 =
        (s ^ (-δ + 1)) ^ 2 * energy ((k : ℝ) - 3 / 2) (v s) i := by
      unfold energy; rw [mul_pow]; ring
    have h1 : (1 + eigen i) ^ ((k : ℝ) - 3 / 2) * (2 * ((i.1 : ℝ) + 1) ^ 2 * g i ^ 2) ≤
        4 * energy (k : ℝ) g i := by
      have hle1 : ((i.1 : ℝ) + 1) ^ 2 ≤ 2 * (1 + eigen i) := succ_sq_le_two_one_add_eigen i
      have hle2 : (1 + eigen i) ^ ((k : ℝ) - 3 / 2) * (1 + eigen i) ≤ (1 + eigen i) ^ (k : ℝ) := by
        have h3 : (1 + eigen i) ^ ((k : ℝ) - 3 / 2) * (1 + eigen i) ^ (1 : ℝ) =
            (1 + eigen i) ^ ((k : ℝ) - 1 / 2) := by
          rw [← Real.rpow_add (one_add_eigen_pos i)]; congr 1; ring
        rw [Real.rpow_one] at h3
        rw [h3]
        exact Real.rpow_le_rpow_of_exponent_le (one_add_eigen_ge_one i) (by linarith)
      unfold energy
      have hstep : (1 + eigen i) ^ ((k : ℝ) - 3 / 2) * (2 * ((i.1 : ℝ) + 1) ^ 2) ≤
          4 * (1 + eigen i) ^ (k : ℝ) := by nlinarith
      nlinarith [sq_nonneg (g i)]
    have h2 : (1 + eigen i) ^ ((k : ℝ) - 3 / 2) *
        (2 * (1 + ((i.1 : ℝ) + 1) / ((i.1 : ℝ) + 1 + δ)) ^ 2 * N ^ 2 / (2 * ((i.1 : ℝ) - δ))) ≤
        K_v * E_F i := by
      have hsplit : (1 + eigen i) ^ ((k : ℝ) - 3 / 2) =
          (1 + eigen i) ^ (1 / 2 : ℝ) * (1 + eigen i) ^ ((k : ℝ) - 2) := by
        rw [← Real.rpow_add (one_add_eigen_pos i)]; congr 1; ring
      rw [hsplit, hE_F_eq i, ← hN2]
      have heq : (1 + eigen i) ^ (1 / 2 : ℝ) * (1 + eigen i) ^ ((k : ℝ) - 2) *
          (2 * (1 + ((i.1 : ℝ) + 1) / ((i.1 : ℝ) + 1 + δ)) ^ 2 * N ^ 2 / (2 * ((i.1 : ℝ) - δ))) =
          2 * ((1 + eigen i) ^ (1 / 2 : ℝ) *
            (1 + ((i.1 : ℝ) + 1) / ((i.1 : ℝ) + 1 + δ)) ^ 2 / (2 * ((i.1 : ℝ) - δ))) *
            ((1 + eigen i) ^ ((k : ℝ) - 2) * N ^ 2) := by ring
      rw [heq]
      have hnn : 0 ≤ (1 + eigen i) ^ ((k : ℝ) - 2) * N ^ 2 :=
        mul_nonneg (Real.rpow_nonneg (one_add_eigen_pos i).le _) (sq_nonneg _)
      have hpv := hpow_v i
      nlinarith only [hpv, hnn]
    linarith only [hmul, hlhs, h1, h2]
  have hDu_sum : Summable (fun i => 2 * energy (k : ℝ) g i + K_u * E_F i) :=
    (hsol.1.mul_left 2).add (hF_sum.mul_left K_u)
  have hDv_sum : Summable (fun i => 4 * energy (k : ℝ) g i + K_v * E_F i) :=
    (hsol.1.mul_left 4).add (hF_sum.mul_left K_v)
  have hbound_u : ∀ r ∈ Ici (1 : ℝ),
      r ^ (-δ) * sobNorm ((k : ℝ) - 1 / 2) (u r) ≤
        C_u * (weightedNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g) := by
    intro r hr
    have hr1 : 1 ≤ r ^ (-δ) := Real.one_le_rpow hr (by linarith [hδ.2])
    have hr0 : 0 < r ^ (-δ) := lt_of_lt_of_le zero_lt_one hr1
    have hsob_u : sob ((k : ℝ) - 1 / 2) (u r) := by
      refine hDu_sum.of_nonneg_of_le (energy_nonneg _ _) fun i => ?_
      have h1 : 1 ≤ (r ^ (-δ)) ^ 2 := one_le_pow₀ hr1
      exact (le_mul_of_one_le_left (energy_nonneg _ _ _) h1).trans (hmode_u r hr i)
    have htsum : (r ^ (-δ)) ^ 2 * sq ((k : ℝ) - 1 / 2) (u r) ≤
        2 * sq (k : ℝ) g + K_u * weightedNorm (δ - 2) ((k : ℝ) - 2) F ^ 2 := by
      unfold OMA.S_mo_469935_c3.sq
      rw [← tsum_mul_left]
      have hsum_eq : (∑' i, (2 * energy (k : ℝ) g i + K_u * E_F i)) =
          2 * (∑' i, energy (k : ℝ) g i) + K_u * (∑' i, E_F i) := by
        rw [(hsol.1.mul_left 2).tsum_add (hF_sum.mul_left K_u), tsum_mul_left, tsum_mul_left]
      rw [← hF_eq, ← hsum_eq]
      exact (hsob_u.mul_left _).tsum_le_tsum (hmode_u r hr) hDu_sum
    have htsum2 : (r ^ (-δ) * sobNorm ((k : ℝ) - 1 / 2) (u r)) ^ 2 ≤
        (C_u * (weightedNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g)) ^ 2 := by
      rw [mul_pow, sobNorm_sq, mul_pow, Real.sq_sqrt (by positivity)]
      have hg2 : sq (k : ℝ) g = sobNorm (k : ℝ) g ^ 2 := (sobNorm_sq _ _).symm
      rw [hg2] at htsum
      exact htsum.trans (sq_comb_le zero_le_two (Real.sqrt_nonneg _) (sobNorm_nonneg _ _))
    have hnn_rhs : 0 ≤ C_u * (weightedNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g) :=
      mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (sobNorm_nonneg _ _))
    have hrt := Real.sqrt_le_sqrt htsum2
    rwa [Real.sqrt_sq (mul_nonneg hr0.le (sobNorm_nonneg _ _)), Real.sqrt_sq hnn_rhs] at hrt
  have hbound_v : ∀ s ∈ Ici (1 : ℝ),
      s ^ (-δ + 1) * sobNorm ((k : ℝ) - 3 / 2) (v s) ≤
        C_v * (weightedNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g) := by
    intro s hs
    have hs1 : 1 ≤ s ^ (-δ + 1) := Real.one_le_rpow hs (by linarith [hδ.2])
    have hsob_v : sob ((k : ℝ) - 3 / 2) (v s) := by
      refine hDv_sum.of_nonneg_of_le (energy_nonneg _ _) fun i => ?_
      have h1 : 1 ≤ (s ^ (-δ + 1)) ^ 2 := one_le_pow₀ hs1
      exact (le_mul_of_one_le_left (energy_nonneg _ _ _) h1).trans (hmode_v s hs i)
    have htsum : (s ^ (-δ + 1)) ^ 2 * sq ((k : ℝ) - 3 / 2) (v s) ≤
        4 * sq (k : ℝ) g + K_v * weightedNorm (δ - 2) ((k : ℝ) - 2) F ^ 2 := by
      unfold OMA.S_mo_469935_c3.sq
      rw [← tsum_mul_left]
      have hsum_eq : (∑' i, (4 * energy (k : ℝ) g i + K_v * E_F i)) =
          4 * (∑' i, energy (k : ℝ) g i) + K_v * (∑' i, E_F i) := by
        rw [(hsol.1.mul_left 4).tsum_add (hF_sum.mul_left K_v), tsum_mul_left, tsum_mul_left]
      rw [← hF_eq, ← hsum_eq]
      exact (hsob_v.mul_left _).tsum_le_tsum (hmode_v s hs) hDv_sum
    have htsum2 : (s ^ (-δ + 1) * sobNorm ((k : ℝ) - 3 / 2) (v s)) ^ 2 ≤
        (C_v * (weightedNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g)) ^ 2 := by
      rw [mul_pow, sobNorm_sq, mul_pow, Real.sq_sqrt (by positivity)]
      have hg2 : sq (k : ℝ) g = sobNorm (k : ℝ) g ^ 2 := (sobNorm_sq _ _).symm
      rw [hg2] at htsum
      exact htsum.trans (sq_comb_le (by norm_num) (Real.sqrt_nonneg _) (sobNorm_nonneg _ _))
    have hnn_rhs : 0 ≤ C_v * (weightedNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g) :=
      mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (sobNorm_nonneg _ _))
    have hs0_pow : 0 ≤ s ^ (-δ + 1) := le_trans zero_le_one hs1
    have hrt := Real.sqrt_le_sqrt htsum2
    rwa [Real.sqrt_sq (mul_nonneg hs0_pow (sobNorm_nonneg _ _)), Real.sqrt_sq hnn_rhs] at hrt
  have hcont_u : contMem δ ((k : ℝ) - 1 / 2) u := by
    refine contMem_of_dom_series hDu_sum
      (fun i => add_nonneg (mul_nonneg zero_le_two (energy_nonneg _ _ _))
        (mul_nonneg (by positivity) (hE_F_nn i)))
      (fun i => (mode_u_v_continuousOn hsol i).1)
      (fun r hr i => ?_)
      ⟨C_u * (weightedNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g), hbound_u⟩
    have hr1 : 1 ≤ r ^ (-δ) := Real.one_le_rpow hr (by linarith [hδ.2])
    exact (le_mul_of_one_le_left (energy_nonneg _ _ _) (one_le_pow₀ hr1)).trans (hmode_u r hr i)
  have hcont_v : contMem (δ - 1) ((k : ℝ) - 3 / 2) v := by
    refine contMem_of_dom_series hDv_sum
      (fun i => add_nonneg (mul_nonneg (by norm_num) (energy_nonneg _ _ _))
        (mul_nonneg (by positivity) (hE_F_nn i)))
      (fun i => (mode_u_v_continuousOn hsol i).2)
      (fun s hs i => ?_)
      ⟨C_v * (weightedNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g),
        fun s hs => by simpa [show -(δ - 1) = -δ + 1 by ring] using hbound_v s hs⟩
    have hs1 : 1 ≤ s ^ (-δ + 1) := Real.one_le_rpow hs (by linarith [hδ.2])
    exact (le_mul_of_one_le_left (energy_nonneg _ _ _) (one_le_pow₀ hs1)).trans (hmode_v s hs i)
  refine ⟨hcont_u, hcont_v, fun r hr s hs => ?_⟩
  linarith [hbound_u r hr, hbound_v s hs]

/-! Section 4: Proof of Part 3 (Question 2 positive regularity improvement) -/

lemma rpow_mul_exp_neg_le_two {x p : ℝ} (hx : 0 ≤ x) (hp0 : 0 ≤ p) (hp2 : p ≤ 2) :
    x ^ p * Real.exp (-x) ≤ 2 := by
  have hxp : x ^ p ≤ 1 + x ^ 2 := by
    rcases le_total x 1 with hx1 | h1x
    · have h1 : x ^ p ≤ 1 := Real.rpow_le_one hx hx1 hp0
      nlinarith [sq_nonneg x]
    · have h1 : x ^ p ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1x hp2
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      linarith
  have hexp : 1 + x ^ 2 ≤ 2 * Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, div_one] at hsum
    linarith
  have hpos : 0 < Real.exp (-x) := Real.exp_pos _
  calc x ^ p * Real.exp (-x)
      ≤ (1 + x ^ 2) * Real.exp (-x) := mul_le_mul_of_nonneg_right hxp hpos.le
    _ ≤ (2 * Real.exp x) * Real.exp (-x) := mul_le_mul_of_nonneg_right hexp hpos.le
    _ = 2 * (Real.exp x * Real.exp (-x)) := by ring
    _ = 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma rpow_le_exp_neg_one_sub {u α : ℝ} (hu0 : 0 < u) (hα : 0 ≤ α) :
    u ^ α ≤ Real.exp (-α * (1 - u)) := by
  have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  have h2 : u ^ α ≤ (Real.exp (u - 1)) ^ α := Real.rpow_le_rpow hu0.le h1 hα
  rw [← Real.exp_mul] at h2
  convert h2 using 2
  ring

lemma kernel_Ioi_integrable_and_bound {r β γ : ℝ} (hr : 0 < r) (hβ : 0 < β)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let K : ℝ → ℝ := fun ρ => (r / ρ) ^ β * (1 - r / ρ) ^ (γ - 1) * ρ ^ (-1 : ℝ)
    IntegrableOn K (Ioi r) ∧
    ∫ ρ in Ioi r, K ρ ≤ 2 ^ (1 - γ) * (1 / γ + 2 ^ (-β) / β) := by
  intro K
  have hunion : Ioi r = Ioc r (2 * r) ∪ Ioi (2 * r) := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x (2 * r) with hle | hgt
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr hgt
    · rintro (⟨hx, _⟩ | hgt)
      · exact hx
      · linarith
  have hdisj : Disjoint (Ioc r (2 * r)) (Ioi (2 * r)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
  have hKm : ∀ s : Set ℝ, AEStronglyMeasurable K (volume.restrict s) := fun s => by
    have h1 : Measurable (fun ρ : ℝ => r / ρ) := measurable_const.div measurable_id
    have h2 : Measurable (fun ρ : ℝ => (r / ρ) ^ β) := h1.pow_const β
    have h3 : Measurable (fun ρ : ℝ => (1 - r / ρ) ^ (γ - 1)) :=
      (measurable_const.sub h1).pow_const (γ - 1)
    have h4 : Measurable (fun ρ : ℝ => ρ ^ (-1 : ℝ)) := measurable_id.pow_const (-1 : ℝ)
    exact ((h2.mul h3).mul h4).aestronglyMeasurable
  -- Part A: Ioc r (2 * r)
  have hA_int_base : IntegrableOn (fun ρ : ℝ => (ρ - r) ^ (γ - 1)) (Ioc r (2 * r)) := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (γ - 1)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : IntervalIntegrable (fun ρ : ℝ => (ρ - r) ^ (γ - 1)) volume r (2 * r) := by
      have h3 := h1.comp_sub_right r
      rwa [zero_add, show r + r = 2 * r by ring] at h3
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp h2
  have hA_val : ∫ ρ in Ioc r (2 * r), (ρ - r) ^ (γ - 1) = r ^ γ / γ := by
    rw [← intervalIntegral.integral_of_le (by linarith : r ≤ 2 * r),
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ (γ - 1)) r,
      sub_self, show 2 * r - r = r by ring,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < γ - 1))]
    simp [Real.zero_rpow hγ0.ne']
  have hA_dom : ∀ ρ ∈ Ioc r (2 * r), 0 ≤ K ρ ∧
      K ρ ≤ (2 ^ (1 - γ) * r ^ (-γ)) * (ρ - r) ^ (γ - 1) := by
    intro ρ hρ
    have hρ0 : 0 < ρ := lt_trans hr hρ.1
    have hsub : 0 < ρ - r := sub_pos.mpr hρ.1
    have hdiv_pos : 0 < r / ρ := div_pos hr hρ0
    have hdiv_lt1 : r / ρ < 1 := (div_lt_one hρ0).mpr hρ.1
    have h1sub : 1 - r / ρ = (ρ - r) / ρ := by field_simp [hρ0.ne']
    have h1sub_pos : 0 < 1 - r / ρ := by linarith
    refine ⟨mul_nonneg (mul_nonneg (Real.rpow_nonneg hdiv_pos.le _)
      (Real.rpow_nonneg h1sub_pos.le _)) (Real.rpow_nonneg hρ0.le _), ?_⟩
    have hpow1 : (r / ρ) ^ β ≤ 1 := Real.rpow_le_one hdiv_pos.le hdiv_lt1.le hβ.le
    have hpow2 : (1 - r / ρ) ^ (γ - 1) ≤ (2 * r) ^ (1 - γ) * (ρ - r) ^ (γ - 1) := by
      have hge : (ρ - r) / (2 * r) ≤ 1 - r / ρ := by
        rw [h1sub]; exact div_le_div_of_nonneg_left hsub.le hρ0 hρ.2
      have hle := Real.rpow_le_rpow_of_nonpos (div_pos hsub (by positivity)) hge (by linarith : γ - 1 ≤ 0)
      rw [Real.div_rpow hsub.le (by positivity)] at hle
      have hinv : ((2 * r) ^ (γ - 1))⁻¹ = (2 * r) ^ (1 - γ) := by
        rw [← Real.rpow_neg (by positivity)]; congr 1; ring
      have hdiv_eq : (ρ - r) ^ (γ - 1) / (2 * r) ^ (γ - 1) =
          (2 * r) ^ (1 - γ) * (ρ - r) ^ (γ - 1) := by
        rw [div_eq_mul_inv, hinv, mul_comm]
      linarith only [hle, hdiv_eq]
    have hpow3 : ρ ^ (-1 : ℝ) ≤ r ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hr hρ.1.le (by norm_num)
    have hcalc : (2 * r) ^ (1 - γ) * r ^ (-1 : ℝ) = 2 ^ (1 - γ) * r ^ (-γ) := by
      rw [Real.mul_rpow (by norm_num) hr.le, mul_assoc, ← Real.rpow_add hr]
      congr 2; ring
    have hstep1 : K ρ ≤ 1 * ((2 * r) ^ (1 - γ) * (ρ - r) ^ (γ - 1)) * r ^ (-1 : ℝ) := by
      refine mul_le_mul (mul_le_mul hpow1 hpow2 (Real.rpow_nonneg h1sub_pos.le _) zero_le_one)
        hpow3 (Real.rpow_nonneg hρ0.le _) (by positivity)
    linarith [show 1 * ((2 * r) ^ (1 - γ) * (ρ - r) ^ (γ - 1)) * r ^ (-1 : ℝ) =
      ((2 * r) ^ (1 - γ) * r ^ (-1 : ℝ)) * (ρ - r) ^ (γ - 1) by ring,
      show ((2 * r) ^ (1 - γ) * r ^ (-1 : ℝ)) * (ρ - r) ^ (γ - 1) =
        (2 ^ (1 - γ) * r ^ (-γ)) * (ρ - r) ^ (γ - 1) by rw [hcalc]]
  have hA_int : IntegrableOn K (Ioc r (2 * r)) := by
    refine (hA_int_base.const_mul (2 ^ (1 - γ) * r ^ (-γ))).mono' (hKm _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    rw [Real.norm_eq_abs, abs_of_nonneg (hA_dom ρ hρ).1]
    exact (hA_dom ρ hρ).2
  have hA_le : ∫ ρ in Ioc r (2 * r), K ρ ≤ 2 ^ (1 - γ) / γ := by
    have h1 := setIntegral_mono_on hA_int (hA_int_base.const_mul _) measurableSet_Ioc
      fun ρ hρ => (hA_dom ρ hρ).2
    rw [integral_const_mul, hA_val] at h1
    have h2 : 2 ^ (1 - γ) * r ^ (-γ) * (r ^ γ / γ) = 2 ^ (1 - γ) / γ := by
      have hrr : r ^ (-γ) * r ^ γ = 1 := by
        rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
      calc 2 ^ (1 - γ) * r ^ (-γ) * (r ^ γ / γ)
          = 2 ^ (1 - γ) * (r ^ (-γ) * r ^ γ) / γ := by ring
        _ = 2 ^ (1 - γ) / γ := by rw [hrr, mul_one]
    linarith
  -- Part B: Ioi (2 * r)
  have hB_int_base : IntegrableOn (fun ρ : ℝ => ρ ^ (-β - 1)) (Ioi (2 * r)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)
  have hB_val : ∫ ρ in Ioi (2 * r), ρ ^ (-β - 1) = (2 * r) ^ (-β) / β := by
    rw [integral_Ioi_rpow_eq (by positivity) (by linarith)]
    have h1 : -β - 1 + 1 = -β := by ring
    rw [h1]; field_simp [hβ.ne']
  have hB_dom : ∀ ρ ∈ Ioi (2 * r), 0 ≤ K ρ ∧
      K ρ ≤ (2 ^ (1 - γ) * r ^ β) * ρ ^ (-β - 1) := by
    intro ρ hρ
    have hρgt : 2 * r < ρ := mem_Ioi.mp hρ
    have hρ0 : 0 < ρ := lt_trans (by positivity) hρgt
    have hdiv_pos : 0 < r / ρ := div_pos hr hρ0
    have hdiv_le : r / ρ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hρ0 zero_lt_two]; linarith
    have h1sub_ge : 1 / 2 ≤ 1 - r / ρ := by linarith
    have h1sub_pos : 0 < 1 - r / ρ := by linarith
    refine ⟨mul_nonneg (mul_nonneg (Real.rpow_nonneg hdiv_pos.le _)
      (Real.rpow_nonneg h1sub_pos.le _)) (Real.rpow_nonneg hρ0.le _), ?_⟩
    have hpow2 : (1 - r / ρ) ^ (γ - 1) ≤ 2 ^ (1 - γ) := by
      have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) h1sub_ge
        (by linarith : γ - 1 ≤ 0)
      have heq : (1 / 2 : ℝ) ^ (γ - 1) = 2 ^ (1 - γ) := by
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        congr 1; ring
      linarith
    have hpow13 : (r / ρ) ^ β * ρ ^ (-1 : ℝ) = r ^ β * ρ ^ (-β - 1) := by
      rw [Real.div_rpow hr.le hρ0.le, div_eq_mul_inv, mul_assoc,
        ← Real.rpow_neg hρ0.le, ← Real.rpow_add hρ0]
      congr 2
    calc K ρ = ((r / ρ) ^ β * ρ ^ (-1 : ℝ)) * (1 - r / ρ) ^ (γ - 1) := by simp only [K]; ring
      _ = (r ^ β * ρ ^ (-β - 1)) * (1 - r / ρ) ^ (γ - 1) := by rw [hpow13]
      _ ≤ (r ^ β * ρ ^ (-β - 1)) * 2 ^ (1 - γ) :=
          mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ = (2 ^ (1 - γ) * r ^ β) * ρ ^ (-β - 1) := by ring
  have hB_int : IntegrableOn K (Ioi (2 * r)) := by
    refine (hB_int_base.const_mul (2 ^ (1 - γ) * r ^ β)).mono' (hKm _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    rw [Real.norm_eq_abs, abs_of_nonneg (hB_dom ρ hρ).1]
    exact (hB_dom ρ hρ).2
  have hB_le : ∫ ρ in Ioi (2 * r), K ρ ≤ 2 ^ (1 - γ) * (2 ^ (-β) / β) := by
    have h1 := setIntegral_mono_on hB_int (hB_int_base.const_mul _) measurableSet_Ioi
      fun ρ hρ => (hB_dom ρ hρ).2
    rw [integral_const_mul, hB_val] at h1
    have h2 : 2 ^ (1 - γ) * r ^ β * ((2 * r) ^ (-β) / β) = 2 ^ (1 - γ) * (2 ^ (-β) / β) := by
      rw [Real.mul_rpow zero_le_two hr.le]
      have hrr : r ^ β * r ^ (-β) = 1 := by
        rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
      calc 2 ^ (1 - γ) * r ^ β * (2 ^ (-β) * r ^ (-β) / β)
          = 2 ^ (1 - γ) * (r ^ β * r ^ (-β)) * (2 ^ (-β) / β) := by ring
        _ = 2 ^ (1 - γ) * (2 ^ (-β) / β) := by rw [hrr, mul_one]
    linarith
  rw [hunion]
  refine ⟨hA_int.union hB_int, ?_⟩
  rw [setIntegral_union hdisj measurableSet_Ioi hA_int hB_int]
  linarith [show 2 ^ (1 - γ) * (1 / γ + 2 ^ (-β) / β) =
    2 ^ (1 - γ) / γ + 2 ^ (1 - γ) * (2 ^ (-β) / β) by ring]

lemma kernel_Ioo_integrable_and_bound {r c₂ η : ℝ} (hr : 1 < r) (hc0 : 0 < c₂) (hc1 : c₂ < 1)
    (hη0 : 0 < η) (hη1 : η < 1) :
    let H : ℝ → ℝ := fun σ => (σ / r) ^ (c₂ - 1) * (1 - σ / r) ^ (η - 1) * r ^ (-1 : ℝ)
    IntegrableOn H (Ioo 1 r) ∧
    ∫ σ in Ioo 1 r, H σ ≤ 2 ^ (1 - η) / c₂ + 2 ^ (1 - c₂) / η := by
  intro H
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hHm : ∀ s : Set ℝ, AEStronglyMeasurable H (volume.restrict s) := fun s => by
    have h1 : Measurable (fun σ : ℝ => σ / r) := measurable_id.div_const r
    have h2 : Measurable (fun σ : ℝ => (σ / r) ^ (c₂ - 1)) := h1.pow_const (c₂ - 1)
    have h3 : Measurable (fun σ : ℝ => (1 - σ / r) ^ (η - 1)) :=
      (measurable_const.sub h1).pow_const (η - 1)
    exact ((h2.mul h3).mul measurable_const).aestronglyMeasurable
  have hunion : Ioo 0 r = Ioo 0 (r / 2) ∪ Ico (r / 2) r := by
    ext x; simp only [mem_Ioo, mem_union, mem_Ico]
    constructor
    · intro ⟨h0, hr'⟩
      rcases lt_or_ge x (r / 2) with hlt | hge
      · exact Or.inl ⟨h0, hlt⟩
      · exact Or.inr ⟨hge, hr'⟩
    · rintro (⟨h0, hlt⟩ | ⟨hge, hr'⟩)
      · exact ⟨h0, by linarith⟩
      · exact ⟨by linarith, hr'⟩
  have hdisj : Disjoint (Ioo 0 (r / 2)) (Ico (r / 2) r) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx2.1 hx1.2
  -- Part A: Ioo 0 (r / 2)
  have hA_int_base : IntegrableOn (fun σ : ℝ => σ ^ (c₂ - 1)) (Ioo 0 (r / 2)) := by
    have h1 : IntervalIntegrable (fun σ : ℝ => σ ^ (c₂ - 1)) volume 0 (r / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp h1)
  have hA_val : ∫ σ in Ioo 0 (r / 2), σ ^ (c₂ - 1) = (r / 2) ^ c₂ / c₂ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < c₂ - 1))]
    simp [Real.zero_rpow hc0.ne']
  have hA_dom : ∀ σ ∈ Ioo 0 (r / 2), 0 ≤ H σ ∧
      H σ ≤ (2 ^ (1 - η) * r ^ (-c₂)) * σ ^ (c₂ - 1) := by
    intro σ hσ
    have hdiv_pos : 0 < σ / r := div_pos hσ.1 hr0
    have hdiv_le : σ / r ≤ 1 / 2 := by rw [div_le_div_iff₀ hr0 zero_lt_two]; linarith [hσ.2]
    have h1sub_ge : 1 / 2 ≤ 1 - σ / r := by linarith
    have h1sub_pos : 0 < 1 - σ / r := by linarith
    refine ⟨mul_nonneg (mul_nonneg (Real.rpow_nonneg hdiv_pos.le _)
      (Real.rpow_nonneg h1sub_pos.le _)) (Real.rpow_nonneg hr0.le _), ?_⟩
    have hpow2 : (1 - σ / r) ^ (η - 1) ≤ 2 ^ (1 - η) := by
      have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) h1sub_ge
        (by linarith : η - 1 ≤ 0)
      have heq : (1 / 2 : ℝ) ^ (η - 1) = 2 ^ (1 - η) := by
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; congr 1; ring
      linarith
    have hpow1 : (σ / r) ^ (c₂ - 1) * r ^ (-1 : ℝ) = r ^ (-c₂) * σ ^ (c₂ - 1) := by
      rw [Real.div_rpow hσ.1.le hr0.le, div_eq_mul_inv, ← Real.rpow_neg hr0.le, mul_assoc,
        ← Real.rpow_add hr0, mul_comm]
      congr 2; ring
    calc H σ = ((σ / r) ^ (c₂ - 1) * r ^ (-1 : ℝ)) * (1 - σ / r) ^ (η - 1) := by simp only [H]; ring
      _ = (r ^ (-c₂) * σ ^ (c₂ - 1)) * (1 - σ / r) ^ (η - 1) := by rw [hpow1]
      _ ≤ (r ^ (-c₂) * σ ^ (c₂ - 1)) * 2 ^ (1 - η) :=
          mul_le_mul_of_nonneg_left hpow2 (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hσ.1.le _))
      _ = (2 ^ (1 - η) * r ^ (-c₂)) * σ ^ (c₂ - 1) := by ring
  have hA_int : IntegrableOn H (Ioo 0 (r / 2)) := by
    refine (hA_int_base.const_mul (2 ^ (1 - η) * r ^ (-c₂))).mono' (hHm _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    rw [Real.norm_eq_abs, abs_of_nonneg (hA_dom σ hσ).1]
    exact (hA_dom σ hσ).2
  have hA_le : ∫ σ in Ioo 0 (r / 2), H σ ≤ 2 ^ (1 - η) / c₂ := by
    have h1 := setIntegral_mono_on hA_int (hA_int_base.const_mul _) measurableSet_Ioo
      fun σ hσ => (hA_dom σ hσ).2
    rw [integral_const_mul, hA_val] at h1
    have h2 : 2 ^ (1 - η) * r ^ (-c₂) * ((r / 2) ^ c₂ / c₂) = 2 ^ (1 - η) * (2 ^ (-c₂) / c₂) := by
      have hdiv2 : (r / 2) ^ c₂ = r ^ c₂ * 2 ^ (-c₂) := by
        rw [Real.div_rpow hr0.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
      rw [hdiv2]
      have hrr : r ^ (-c₂) * r ^ c₂ = 1 := by
        rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
      calc 2 ^ (1 - η) * r ^ (-c₂) * (r ^ c₂ * 2 ^ (-c₂) / c₂)
          = 2 ^ (1 - η) * (r ^ (-c₂) * r ^ c₂) * (2 ^ (-c₂) / c₂) := by ring
        _ = 2 ^ (1 - η) * (2 ^ (-c₂) / c₂) := by rw [hrr, mul_one]
    have h3 : (2 : ℝ) ^ (-c₂) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    have h4 : 2 ^ (1 - η) * (2 ^ (-c₂) / c₂) ≤ 2 ^ (1 - η) / c₂ := by
      rw [show 2 ^ (1 - η) / c₂ = 2 ^ (1 - η) * (1 / c₂) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hc0.le) (by positivity)
    linarith
  -- Part B: Ico (r / 2) r
  have hB_int_base : IntegrableOn (fun σ : ℝ => (r - σ) ^ (η - 1)) (Ico (r / 2) r) := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (η - 1)) volume 0 (r / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : IntervalIntegrable (fun σ : ℝ => (r - σ) ^ (η - 1)) volume (r / 2) r := by
      simpa [sub_self, show r - r / 2 = r / 2 by ring] using
        h1.comp_sub_left r |>.symm
    exact ((intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith)).mp h2)
  have hB_val : ∫ σ in Ico (r / 2) r, (r - σ) ^ (η - 1) = (r / 2) ^ η / η := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (η - 1)) r,
      sub_self, show r - r / 2 = r / 2 by ring,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < η - 1))]
    simp [Real.zero_rpow hη0.ne']
  have hB_dom : ∀ σ ∈ Ico (r / 2) r, 0 ≤ H σ ∧
      H σ ≤ (2 ^ (1 - c₂) * r ^ (-η)) * (r - σ) ^ (η - 1) := by
    intro σ hσ
    have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ.1
    have hdiv_ge : 1 / 2 ≤ σ / r := by rw [div_le_div_iff₀ zero_lt_two hr0]; linarith [hσ.1]
    have hsub_pos : 0 < r - σ := sub_pos.mpr hσ.2
    have h1sub : 1 - σ / r = (r - σ) / r := by field_simp [hr0.ne']
    have h1sub_pos : 0 < 1 - σ / r := by rw [h1sub]; exact div_pos hsub_pos hr0
    refine ⟨mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg h1sub_pos.le _)) (Real.rpow_nonneg hr0.le _), ?_⟩
    have hpow1 : (σ / r) ^ (c₂ - 1) ≤ 2 ^ (1 - c₂) := by
      have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hdiv_ge
        (by linarith : c₂ - 1 ≤ 0)
      have heq : (1 / 2 : ℝ) ^ (c₂ - 1) = 2 ^ (1 - c₂) := by
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; congr 1; ring
      linarith
    have hpow2 : (1 - σ / r) ^ (η - 1) * r ^ (-1 : ℝ) = r ^ (-η) * (r - σ) ^ (η - 1) := by
      rw [h1sub, Real.div_rpow hsub_pos.le hr0.le, div_eq_mul_inv, ← Real.rpow_neg hr0.le,
        mul_assoc, ← Real.rpow_add hr0, mul_comm]
      congr 2; ring
    calc H σ = (σ / r) ^ (c₂ - 1) * ((1 - σ / r) ^ (η - 1) * r ^ (-1 : ℝ)) := by simp only [H]; ring
      _ = (σ / r) ^ (c₂ - 1) * (r ^ (-η) * (r - σ) ^ (η - 1)) := by rw [hpow2]
      _ ≤ 2 ^ (1 - c₂) * (r ^ (-η) * (r - σ) ^ (η - 1)) :=
          mul_le_mul_of_nonneg_right hpow1 (by positivity)
      _ = (2 ^ (1 - c₂) * r ^ (-η)) * (r - σ) ^ (η - 1) := by ring
  have hB_int : IntegrableOn H (Ico (r / 2) r) := by
    refine (hB_int_base.const_mul (2 ^ (1 - c₂) * r ^ (-η))).mono' (hHm _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with σ hσ
    rw [Real.norm_eq_abs, abs_of_nonneg (hB_dom σ hσ).1]
    exact (hB_dom σ hσ).2
  have hB_le : ∫ σ in Ico (r / 2) r, H σ ≤ 2 ^ (1 - c₂) / η := by
    have h1 := setIntegral_mono_on hB_int (hB_int_base.const_mul _) measurableSet_Ico
      fun σ hσ => (hB_dom σ hσ).2
    rw [integral_const_mul, hB_val] at h1
    have h2 : 2 ^ (1 - c₂) * r ^ (-η) * ((r / 2) ^ η / η) = 2 ^ (1 - c₂) * (2 ^ (-η) / η) := by
      have hdiv2 : (r / 2) ^ η = r ^ η * 2 ^ (-η) := by
        rw [Real.div_rpow hr0.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
      rw [hdiv2]
      have hrr : r ^ (-η) * r ^ η = 1 := by
        rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
      calc 2 ^ (1 - c₂) * r ^ (-η) * (r ^ η * 2 ^ (-η) / η)
          = 2 ^ (1 - c₂) * (r ^ (-η) * r ^ η) * (2 ^ (-η) / η) := by ring
        _ = 2 ^ (1 - c₂) * (2 ^ (-η) / η) := by rw [hrr, mul_one]
    have h3 : (2 : ℝ) ^ (-η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    have h4 : 2 ^ (1 - c₂) * (2 ^ (-η) / η) ≤ 2 ^ (1 - c₂) / η := by
      rw [show 2 ^ (1 - c₂) / η = 2 ^ (1 - c₂) * (1 / η) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hη0.le) (by positivity)
    linarith
  have hfull_int : IntegrableOn H (Ioo 0 r) := by
    rw [hunion]; exact hA_int.union hB_int
  have hfull_le : ∫ σ in Ioo 0 r, H σ ≤ 2 ^ (1 - η) / c₂ + 2 ^ (1 - c₂) / η := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ico hA_int hB_int]
    linarith
  have hsub : Ioo 1 r ⊆ Ioo 0 r := fun x hx => ⟨lt_trans zero_lt_one hx.1, hx.2⟩
  refine ⟨hfull_int.mono_set hsub, ?_⟩
  have hnn : ∀ᵐ σ ∂volume.restrict (Ioo 0 r), 0 ≤ H σ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    have hdiv_pos : 0 < σ / r := div_pos hσ.1 hr0
    have h1sub_pos : 0 < 1 - σ / r := by
      have : σ / r < 1 := (div_lt_one hr0).mpr hσ.2; linarith
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hdiv_pos.le _)
      (Real.rpow_nonneg h1sub_pos.le _)) (Real.rpow_nonneg hr0.le _)
  exact (setIntegral_mono_set hfull_int hnn (Eventually.of_forall hsub)).trans hfull_le

lemma secondDeriv_hasDerivAt {k : ℕ} {δ : ℝ} {u v w F : FieldR} {g : Slice}
    (hsol : IsSolution k δ u v w F g) (hF : contMem (δ - 2) ((k : ℝ) - 2) F)
    (i : Mode) :
    ContinuousOn (fun r => secondDeriv u v F r i) (Ici (1 : ℝ)) ∧
    ∀ r ∈ Ioi (1 : ℝ), HasDerivAt (fun t => v t i) (secondDeriv u v F r i) r := by
  have hcu := (mode_u_v_continuousOn hsol i).1
  have hcv := (mode_u_v_continuousOn hsol i).2
  have hcF := contMem_continuousOn_mode hF i
  have hcw0 : ContinuousOn (fun r => secondDeriv u v F r i) (Ici (1 : ℝ)) := by
    unfold secondDeriv
    have hne : ∀ x ∈ Ici (1 : ℝ), x ≠ (0 : ℝ) := fun x hx => (lt_of_lt_of_le zero_lt_one hx).ne'
    have hne2 : ∀ x ∈ Ici (1 : ℝ), x ^ 2 ≠ (0 : ℝ) := fun x hx => pow_ne_zero 2 (hne x hx)
    exact (hcF.sub ((continuousOn_const.div continuousOn_id hne).mul hcv)).add
      ((continuousOn_const.div (continuousOn_id.pow 2) hne2).mul hcu)
  refine ⟨hcw0, ?_⟩
  intro r hr
  have hr1 : (1 : ℝ) < r := hr
  set R : ℝ := r + 1
  have hR : 1 ≤ R := by linarith
  have hae_eq : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)),
      deriv (fun x => v x i) t = secondDeriv u v F t i := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (hsol.2.2.2.2.2.2.1 i).2, hsol.2.2.2.2.2.2.2.1] with t ht hdv hpde
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [hdv.deriv]
    have hp := hpde i
    unfold secondDeriv
    field_simp [ht0.ne']
    linarith
  have hv_int : ∀ t ∈ Icc (1 : ℝ) R,
      v t i = v 1 i + ∫ s in (1 : ℝ)..t, secondDeriv u v F s i := by
    intro t ht
    have hAC := (hsol.2.2.2.2.2.2.1 i).1 t ht.1
    have hftc := hAC.integral_deriv_eq_sub
    have hcongr : ∫ s in (1 : ℝ)..t, deriv (fun x => v x i) s =
        ∫ s in (1 : ℝ)..t, secondDeriv u v F s i := by
      apply intervalIntegral.integral_congr_ae
      have hae : ∀ᵐ s ∂volume, s ∈ Ioi (1 : ℝ) →
          deriv (fun x => v x i) s = secondDeriv u v F s i := by
        rwa [ae_restrict_iff' measurableSet_Ioi] at hae_eq
      filter_upwards [hae] with s hs hsm
      rw [uIoc_of_le ht.1] at hsm
      exact hs hsm.1
    linarith
  have hint_r : IntervalIntegrable (fun s => secondDeriv u v F s i) volume 1 r :=
    (hcw0.mono (by rw [uIcc_of_le hr1.le]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hcont_at : ContinuousAt (fun s => secondDeriv u v F s i) r :=
    hcw0.continuousAt (Ici_mem_nhds hr1)
  have hsm : StronglyMeasurableAtFilter (fun s => secondDeriv u v F s i) (𝓝 r) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hcw0.mono Ioi_subset_Ici_self) r hr1
  have hderiv := (intervalIntegral.integral_hasDerivAt_right hint_r hsm hcont_at).const_add (v 1 i)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr1 (by linarith : r < R)] with t ht
  exact hv_int t ⟨le_of_lt ht.1, le_of_lt ht.2⟩

lemma lintegral_tsum_le_of_bound {s : Set ℝ} (hs : MeasurableSet s)
    {g : Mode → ℝ → ℝ} {h : ℝ → ℝ}
    (hg_m : ∀ i, AEStronglyMeasurable (g i) (volume.restrict s))
    (hg_nn : ∀ x ∈ s, ∀ i, 0 ≤ g i x)
    (hh_int : IntegrableOn h s)
    (hh_nn : ∀ x ∈ s, 0 ≤ h x)
    (hsum_le : ∀ x ∈ s, Summable (fun i => g i x) ∧ (∑' i, g i x) ≤ h x) :
    Summable (fun i => ∫ x in s, g i x) ∧
    (∑' i, ∫ x in s, g i x) ≤ ∫ x in s, h x := by
  have hg_int : ∀ i, IntegrableOn (g i) s := by
    intro i
    refine hh_int.mono' (hg_m i) ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x hx i)]
    exact ((hsum_le x hx).1.le_tsum i (fun j _ => hg_nn x hx j)).trans (hsum_le x hx).2
  have hg_ae_nn : ∀ i, ∀ᵐ x ∂volume.restrict s, 0 ≤ g i x := fun i => by
    filter_upwards [ae_restrict_mem hs] with x hx; exact hg_nn x hx i
  have hh_ae_nn : ∀ᵐ x ∂volume.restrict s, 0 ≤ h x := by
    filter_upwards [ae_restrict_mem hs] with x hx; exact hh_nn x hx
  have htsum_le : (∑' i, ∫⁻ x in s, ENNReal.ofReal (g i x)) ≤
      ∫⁻ x in s, ENNReal.ofReal (h x) := by
    rw [← lintegral_tsum (fun i => (hg_m i).aemeasurable.ennreal_ofReal)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [← ENNReal.ofReal_tsum_of_nonneg (hg_nn x hx) (hsum_le x hx).1]
    exact ENNReal.ofReal_le_ofReal (hsum_le x hx).2
  have hfin : (∫⁻ x in s, ENNReal.ofReal (h x)) ≠ ⊤ := by
    have := hh_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal hh_ae_nn] at this
    exact this.ne
  have heq_i : ∀ i, ENNReal.ofReal (∫ x in s, g i x) = ∫⁻ x in s, ENNReal.ofReal (g i x) :=
    fun i => ofReal_integral_eq_lintegral_ofReal (hg_int i) (hg_ae_nn i)
  have h_nn_i : ∀ i, 0 ≤ ∫ x in s, g i x := fun i => integral_nonneg_of_ae (hg_ae_nn i)
  have hsum : Summable (fun i => ∫ x in s, g i x) := by
    refine summable_of_tsum_ofReal_ne_top h_nn_i ?_
    simp_rw [heq_i]
    exact (lt_of_le_of_lt htsum_le (lt_top_iff_ne_top.mpr hfin)).ne
  refine ⟨hsum, ?_⟩
  have hle_enn : ENNReal.ofReal (∑' i, ∫ x in s, g i x) ≤ ENNReal.ofReal (∫ x in s, h x) := by
    rw [ENNReal.ofReal_tsum_of_nonneg h_nn_i hsum]
    simp_rw [heq_i]
    rw [ofReal_integral_eq_lintegral_ofReal hh_int hh_ae_nn]
    exact htsum_le
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hh_ae_nn)).mp hle_enn

lemma bound_P_cont {k : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (-1 : ℝ) 0)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    ∃ C_P : ℝ, 0 ≤ C_P ∧ ∀ (u v w F : FieldR) (g : Slice),
      IsSolution k δ u v w F g →
      contMem (δ - 2) ((k : ℝ) - 2) F →
      ∀ r ∈ Ici (1 : ℝ),
        let Q : Slice := fun i => r ^ ((i.1 : ℝ) - δ) * modeP F i r
        sob ((k : ℝ) - 1 - γ) Q ∧
        sq ((k : ℝ) - 1 - γ) Q ≤ C_P * contNorm (δ - 2) ((k : ℝ) - 2) F ^ 2 := by
  set β : ℝ := min (-δ) (1 / 2)
  have hβ0 : 0 < β := lt_min (by linarith [hδ.2]) (by norm_num)
  have hβ_le : β ≤ 1 / 2 := min_le_right _ _
  have ha_ge : ∀ i : Mode, β * ((i.1 : ℝ) + 1) ≤ (i.1 : ℝ) - δ := by
    intro i
    rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_add, mul_one, zero_sub]; exact min_le_left _ _
    · have h1 : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hpos
      nlinarith [hδ.2]
  set B₁ : ℝ := 2 ^ (1 - γ) * (1 / γ + 2 ^ (-β) / β)
  set B₂ : ℝ := 2 ^ (1 - γ) * (1 / γ + 2 ^ (-(β / 2)) / (β / 2))
  set C_ker : ℝ := 4 * (β / 2) ^ (2 * γ - 2)
  have hB₁ : 0 ≤ B₁ := by positivity
  have hB₂ : 0 ≤ B₂ := by positivity
  have hC_ker : 0 ≤ C_ker := by positivity
  refine ⟨B₁ * C_ker * B₂, by positivity, ?_⟩
  intro u v w F g hsol hF r hr
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  set M : ℝ := contNorm (δ - 2) ((k : ℝ) - 2) F
  have hM0 : 0 ≤ M := contNorm_nonneg hF
  set K₁ : ℝ → ℝ := fun ρ => (r / ρ) ^ β * (1 - r / ρ) ^ (γ - 1) * ρ ^ (-1 : ℝ)
  set K₂ : ℝ → ℝ := fun ρ => (r / ρ) ^ (β / 2) * (1 - r / ρ) ^ (γ - 1) * ρ ^ (-1 : ℝ)
  have ⟨hK₁_int, hK₁_le⟩ := kernel_Ioi_integrable_and_bound hr0 hβ0 hγ0 (by linarith)
  have ⟨hK₂_int, hK₂_le⟩ := kernel_Ioi_integrable_and_bound hr0 (by positivity : 0 < β / 2) hγ0 (by linarith)
  have hF_sq_le : ∀ ρ ∈ Ioi r, sq ((k : ℝ) - 2) (F ρ) * (ρ ^ (2 - δ)) ^ 2 ≤ M ^ 2 := by
    intro ρ hρ
    have hρ1 : 1 ≤ ρ := le_trans hr (le_of_lt hρ)
    have h1 := le_contNorm hF hρ1
    rw [show -(δ - 2) = 2 - δ by ring] at h1
    have h2 := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one hρ1).le _)
      (sobNorm_nonneg _ _)) h1 2
    rw [mul_pow, sobNorm_sq] at h2
    linarith
  have hmode : ∀ i : Mode,
      energy ((k : ℝ) - 1 - γ) (fun j => r ^ ((j.1 : ℝ) - δ) * modeP F j r) i ≤
        (B₁ * C_ker) * ∫ ρ in Ioi r,
          K₂ ρ * (ρ ^ (2 - δ)) ^ 2 * energy ((k : ℝ) - 2) (F ρ) i := by
    intro i
    set l : ℝ := (i.1 : ℝ)
    set a : ℝ := l - δ
    have hl0 : 0 ≤ l := Nat.cast_nonneg _
    have ha_ge_i : β * (l + 1) ≤ a := ha_ge i
    have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha_ge_i
    have h2a_ge : (β / 2) * (l + 1) ≤ 2 * a - 3 * β / 2 := by
      have : β ≤ β * (l + 1) := by nlinarith
      linarith
    set f1 : ℝ → ℝ := fun ρ => (r / ρ) ^ (β / 2) * (1 - r / ρ) ^ ((γ - 1) / 2) * ρ ^ (-1 / 2 : ℝ)
    set f2 : ℝ → ℝ := fun ρ =>
      (r / ρ) ^ (a - β / 2) * (1 - r / ρ) ^ ((1 - γ) / 2) * ρ ^ (-1 / 2 : ℝ) * (ρ ^ (2 - δ) * F ρ i)
    have hf1_m : AEStronglyMeasurable f1 (volume.restrict (Ioi r)) := by
      have h1 : Measurable (fun ρ : ℝ => r / ρ) := measurable_const.div measurable_id
      exact (((h1.pow_const _).mul ((measurable_const.sub h1).pow_const _)).mul
        (measurable_id.pow_const _)).aestronglyMeasurable
    have hf2_m : AEStronglyMeasurable f2 (volume.restrict (Ioi r)) := by
      have h1 : Measurable (fun ρ : ℝ => r / ρ) := measurable_const.div measurable_id
      have hm1 : AEStronglyMeasurable (fun ρ : ℝ =>
          (r / ρ) ^ (a - β / 2) * (1 - r / ρ) ^ ((1 - γ) / 2) * ρ ^ (-1 / 2 : ℝ))
          (volume.restrict (Ioi r)) :=
        (((h1.pow_const (a - β / 2)).mul ((measurable_const.sub h1).pow_const ((1 - γ) / 2))).mul
          (measurable_id.pow_const (-1 / 2 : ℝ))).aestronglyMeasurable
      have hmF : AEStronglyMeasurable (fun ρ => F ρ i) (volume.restrict (Ioi r)) :=
        (hsol.2.1.1 i).mono_measure (Measure.restrict_mono (Ioi_subset_Ici hr) le_rfl)
      exact hm1.mul ((measurable_id.pow_const (2 - δ)).aestronglyMeasurable.mul hmF)
    have hf1_sq_eq : ∀ ρ ∈ Ioi r, f1 ρ ^ 2 = K₁ ρ := by
      intro ρ hρ
      have hρ0 : 0 < ρ := lt_trans hr0 hρ
      have hdiv0 : 0 < r / ρ := div_pos hr0 hρ0
      have h1sub0 : 0 < 1 - r / ρ := by have : r / ρ < 1 := (div_lt_one hρ0).mpr hρ; linarith
      simp only [f1, K₁, mul_pow]
      rw [← Real.rpow_natCast ((r / ρ) ^ _), ← Real.rpow_mul hdiv0.le,
        ← Real.rpow_natCast ((1 - r / ρ) ^ _), ← Real.rpow_mul h1sub0.le,
        ← Real.rpow_natCast (ρ ^ _), ← Real.rpow_mul hρ0.le]
      have e1 : β / 2 * ((2 : ℕ) : ℝ) = β := by norm_num
      have e2 : (γ - 1) / 2 * ((2 : ℕ) : ℝ) = γ - 1 := by norm_num
      have e3 : (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
      rw [e1, e2, e3]
    have hf1_sq : IntegrableOn (fun ρ => f1 ρ ^ 2) (Ioi r) :=
      hK₁_int.congr_fun (fun ρ hρ => (hf1_sq_eq ρ hρ).symm) measurableSet_Ioi
    -- Pointwise bound on (1 + eigen i)^(1 - γ) * f2(ρ)^2
    have hpt_f2 : ∀ ρ ∈ Ioi r,
        (1 + eigen i) ^ (1 - γ) * f2 ρ ^ 2 ≤
          C_ker * K₂ ρ * (ρ ^ (2 - δ)) ^ 2 * F ρ i ^ 2 := by
      intro ρ hρ
      have hρ0 : 0 < ρ := lt_trans hr0 hρ
      have hdiv0 : 0 < r / ρ := div_pos hr0 hρ0
      have hdiv_lt1 : r / ρ < 1 := (div_lt_one hρ0).mpr hρ
      have h1sub0 : 0 < 1 - r / ρ := by linarith
      have hf2_sq : f2 ρ ^ 2 = (r / ρ) ^ (2 * a - β) * (1 - r / ρ) ^ (1 - γ) *
          ρ ^ (-1 : ℝ) * (ρ ^ (2 - δ)) ^ 2 * F ρ i ^ 2 := by
        simp only [f2, mul_pow]
        rw [← Real.rpow_natCast ((r / ρ) ^ _), ← Real.rpow_mul hdiv0.le,
          ← Real.rpow_natCast ((1 - r / ρ) ^ _), ← Real.rpow_mul h1sub0.le,
          ← Real.rpow_natCast (ρ ^ _), ← Real.rpow_mul hρ0.le]
        have e1 : (a - β / 2) * ((2 : ℕ) : ℝ) = 2 * a - β := by norm_num; ring
        have e2 : (1 - γ) / 2 * ((2 : ℕ) : ℝ) = 1 - γ := by norm_num
        have e3 : (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
        rw [e1, e2, e3]; ring
      -- Bound (r/ρ)^(2*a - β) ≤ (r/ρ)^(β/2) * exp(-(β/2)*(l+1)*(1 - r/ρ))
      have hpow_split : (r / ρ) ^ (2 * a - β) ≤
          (r / ρ) ^ (β / 2) * Real.exp (-(β / 2) * (l + 1) * (1 - r / ρ)) := by
        have h1 : (r / ρ) ^ (2 * a - β) = (r / ρ) ^ (β / 2) * (r / ρ) ^ (2 * a - 3 * β / 2) := by
          rw [← Real.rpow_add hdiv0]; congr 1; ring
        have h2 : (r / ρ) ^ (2 * a - 3 * β / 2) ≤ (r / ρ) ^ ((β / 2) * (l + 1)) :=
          Real.rpow_le_rpow_of_exponent_ge hdiv0 hdiv_lt1.le h2a_ge
        have h3 : (r / ρ) ^ ((β / 2) * (l + 1)) ≤ Real.exp (-((β / 2) * (l + 1)) * (1 - r / ρ)) :=
          rpow_le_exp_neg_one_sub hdiv0 (by positivity)
        rw [h1]
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (Real.rpow_nonneg hdiv0.le _)
        simpa [neg_mul] using h3
      -- Bound (1 + eigen i)^(1 - γ) ≤ 2 * (l + 1)^(2 - 2*γ)
      have heig_le : (1 + eigen i) ^ (1 - γ) ≤ 2 * (l + 1) ^ (2 - 2 * γ) := by
        have h1 : (1 + eigen i) ^ (1 - γ) ≤ (2 * (l + 1) ^ 2) ^ (1 - γ) :=
          Real.rpow_le_rpow (one_add_eigen_pos i).le (one_add_eigen_le i) (by linarith)
        have h2 : (2 * (l + 1) ^ 2) ^ (1 - γ) = 2 ^ (1 - γ) * (l + 1) ^ (2 - 2 * γ) := by
          rw [Real.mul_rpow zero_le_two (sq_nonneg _), ← Real.rpow_natCast (l + 1) 2,
            ← Real.rpow_mul (by positivity)]
          congr 2; norm_num; ring
        have h3 : (2 : ℝ) ^ (1 - γ) ≤ 2 := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 1 - γ ≤ 1)
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by positivity) _))
      -- Bound (l+1)^(2 - 2*γ) * exp(-(β/2)*(l+1)*(1 - r/ρ)) ≤ 2 * (β/2)^(2*γ - 2) * (1 - r/ρ)^(2*γ - 2)
      have hexp_bd : (l + 1) ^ (2 - 2 * γ) * Real.exp (-(β / 2) * (l + 1) * (1 - r / ρ)) ≤
          2 * (β / 2) ^ (2 * γ - 2) * (1 - r / ρ) ^ (2 * γ - 2) := by
        set x : ℝ := (β / 2) * (l + 1) * (1 - r / ρ)
        have hx0 : 0 < x := by positivity
        have h2 := rpow_mul_exp_neg_le_two hx0.le (by linarith : 0 ≤ 2 - 2 * γ) (by linarith : 2 - 2 * γ ≤ 2)
        have hx_split : x ^ (2 - 2 * γ) =
            (β / 2) ^ (2 - 2 * γ) * (l + 1) ^ (2 - 2 * γ) * (1 - r / ρ) ^ (2 - 2 * γ) := by
          simp only [x]
          rw [Real.mul_rpow (by positivity) h1sub0.le, Real.mul_rpow (by positivity) (by positivity)]
        rw [hx_split] at h2
        have hinv1 : ((β / 2) ^ (2 - 2 * γ))⁻¹ = (β / 2) ^ (2 * γ - 2) := by
          rw [← Real.rpow_neg (by positivity)]; congr 1; ring
        have hinv2 : ((1 - r / ρ) ^ (2 - 2 * γ))⁻¹ = (1 - r / ρ) ^ (2 * γ - 2) := by
          rw [← Real.rpow_neg h1sub0.le]; congr 1; ring
        have hpos1 : 0 < (β / 2) ^ (2 - 2 * γ) := Real.rpow_pos_of_pos (by positivity) _
        have hpos2 : 0 < (1 - r / ρ) ^ (2 - 2 * γ) := Real.rpow_pos_of_pos h1sub0 _
        have hmul := mul_le_mul_of_nonneg_left h2 (mul_nonneg (inv_nonneg.mpr hpos1.le) (inv_nonneg.mpr hpos2.le))
        have hlhs : ((β / 2) ^ (2 - 2 * γ))⁻¹ * ((1 - r / ρ) ^ (2 - 2 * γ))⁻¹ *
            ((β / 2) ^ (2 - 2 * γ) * (l + 1) ^ (2 - 2 * γ) * (1 - r / ρ) ^ (2 - 2 * γ) *
              Real.exp (-x)) =
            (l + 1) ^ (2 - 2 * γ) * Real.exp (-(β / 2) * (l + 1) * (1 - r / ρ)) := by
          have hneg : -x = -(β / 2) * (l + 1) * (1 - r / ρ) := by simp only [x]; ring
          rw [hneg]
          calc ((β / 2) ^ (2 - 2 * γ))⁻¹ * ((1 - r / ρ) ^ (2 - 2 * γ))⁻¹ *
                ((β / 2) ^ (2 - 2 * γ) * (l + 1) ^ (2 - 2 * γ) * (1 - r / ρ) ^ (2 - 2 * γ) *
                  Real.exp (-(β / 2) * (l + 1) * (1 - r / ρ)))
              = (((β / 2) ^ (2 - 2 * γ))⁻¹ * (β / 2) ^ (2 - 2 * γ)) *
                (((1 - r / ρ) ^ (2 - 2 * γ))⁻¹ * (1 - r / ρ) ^ (2 - 2 * γ)) *
                ((l + 1) ^ (2 - 2 * γ) * Real.exp (-(β / 2) * (l + 1) * (1 - r / ρ))) := by ring
            _ = _ := by rw [inv_mul_cancel₀ hpos1.ne', inv_mul_cancel₀ hpos2.ne', one_mul, one_mul]
        have hrhs : ((β / 2) ^ (2 - 2 * γ))⁻¹ * ((1 - r / ρ) ^ (2 - 2 * γ))⁻¹ * 2 =
            2 * (β / 2) ^ (2 * γ - 2) * (1 - r / ρ) ^ (2 * γ - 2) := by
          rw [hinv1, hinv2]; ring
        linarith
      -- Combine everything!
      have hcomb : (1 + eigen i) ^ (1 - γ) * ((r / ρ) ^ (2 * a - β) * (1 - r / ρ) ^ (1 - γ)) ≤
          C_ker * ((r / ρ) ^ (β / 2) * (1 - r / ρ) ^ (γ - 1)) := by
        have h1 : (1 + eigen i) ^ (1 - γ) * (r / ρ) ^ (2 * a - β) ≤
            (2 * (l + 1) ^ (2 - 2 * γ)) *
              ((r / ρ) ^ (β / 2) * Real.exp (-(β / 2) * (l + 1) * (1 - r / ρ))) :=
          mul_le_mul heig_le hpow_split (Real.rpow_nonneg hdiv0.le _) (by positivity)
        have h2 : (2 * (l + 1) ^ (2 - 2 * γ)) *
              ((r / ρ) ^ (β / 2) * Real.exp (-(β / 2) * (l + 1) * (1 - r / ρ))) ≤
            C_ker * (r / ρ) ^ (β / 2) * (1 - r / ρ) ^ (2 * γ - 2) := by
          have heq : (2 * (l + 1) ^ (2 - 2 * γ)) *
                ((r / ρ) ^ (β / 2) * Real.exp (-(β / 2) * (l + 1) * (1 - r / ρ))) =
              2 * (r / ρ) ^ (β / 2) *
                ((l + 1) ^ (2 - 2 * γ) * Real.exp (-(β / 2) * (l + 1) * (1 - r / ρ))) := by ring
          rw [heq]
          calc 2 * (r / ρ) ^ (β / 2) *
                  ((l + 1) ^ (2 - 2 * γ) * Real.exp (-(β / 2) * (l + 1) * (1 - r / ρ)))
              ≤ 2 * (r / ρ) ^ (β / 2) * (2 * (β / 2) ^ (2 * γ - 2) * (1 - r / ρ) ^ (2 * γ - 2)) :=
                mul_le_mul_of_nonneg_left hexp_bd (by positivity)
            _ = C_ker * (r / ρ) ^ (β / 2) * (1 - r / ρ) ^ (2 * γ - 2) := by simp only [C_ker]; ring
        have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg h1sub0.le (1 - γ))
        have h4 : C_ker * (r / ρ) ^ (β / 2) * (1 - r / ρ) ^ (2 * γ - 2) * (1 - r / ρ) ^ (1 - γ) =
            C_ker * ((r / ρ) ^ (β / 2) * (1 - r / ρ) ^ (γ - 1)) := by
          have hadd : (1 - r / ρ) ^ (2 * γ - 2) * (1 - r / ρ) ^ (1 - γ) = (1 - r / ρ) ^ (γ - 1) := by
            rw [← Real.rpow_add h1sub0]; congr 1; ring
          calc C_ker * (r / ρ) ^ (β / 2) * (1 - r / ρ) ^ (2 * γ - 2) * (1 - r / ρ) ^ (1 - γ)
              = C_ker * ((r / ρ) ^ (β / 2) * ((1 - r / ρ) ^ (2 * γ - 2) * (1 - r / ρ) ^ (1 - γ))) := by ring
            _ = C_ker * ((r / ρ) ^ (β / 2) * (1 - r / ρ) ^ (γ - 1)) := by rw [hadd]
        linarith
      rw [hf2_sq]
      have hmul := mul_le_mul_of_nonneg_right hcomb
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hρ0.le (-1 : ℝ)) (sq_nonneg (ρ ^ (2 - δ))))
          (sq_nonneg (F ρ i)))
      have hl : (1 + eigen i) ^ (1 - γ) * ((r / ρ) ^ (2 * a - β) * (1 - r / ρ) ^ (1 - γ)) *
          (ρ ^ (-1 : ℝ) * (ρ ^ (2 - δ)) ^ 2 * F ρ i ^ 2) =
          (1 + eigen i) ^ (1 - γ) * ((r / ρ) ^ (2 * a - β) * (1 - r / ρ) ^ (1 - γ) *
            ρ ^ (-1 : ℝ) * (ρ ^ (2 - δ)) ^ 2 * F ρ i ^ 2) := by ring
      have hr' : C_ker * ((r / ρ) ^ (β / 2) * (1 - r / ρ) ^ (γ - 1)) *
          (ρ ^ (-1 : ℝ) * (ρ ^ (2 - δ)) ^ 2 * F ρ i ^ 2) =
          C_ker * K₂ ρ * (ρ ^ (2 - δ)) ^ 2 * F ρ i ^ 2 := by simp only [K₂]; ring
      linarith
    have hf2_sq_int : IntegrableOn (fun ρ => f2 ρ ^ 2) (Ioi r) := by
      have hc_pos : 0 < (1 + eigen i) ^ ((k : ℝ) - 1 - γ) :=
        Real.rpow_pos_of_pos (one_add_eigen_pos i) _
      refine (hK₂_int.const_mul (((1 + eigen i) ^ ((k : ℝ) - 1 - γ))⁻¹ * C_ker * M ^ 2)).mono'
        (hf2_m.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hρ1 : 1 ≤ ρ := le_trans hr (le_of_lt hρ)
      have hK₂_nn : 0 ≤ K₂ ρ := by
        have hρ0 : 0 < ρ := lt_trans hr0 hρ
        have hdiv0 : 0 < r / ρ := div_pos hr0 hρ0
        have h1sub0 : 0 < 1 - r / ρ := by have : r / ρ < 1 := (div_lt_one hρ0).mpr hρ; linarith
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hdiv0.le _)
          (Real.rpow_nonneg h1sub0.le _)) (Real.rpow_nonneg hρ0.le _)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := hpt_f2 ρ hρ
      have h2 : (1 + eigen i) ^ ((k : ℝ) - 1 - γ) * f2 ρ ^ 2 ≤
          C_ker * K₂ ρ * ((ρ ^ (2 - δ)) ^ 2 * energy ((k : ℝ) - 2) (F ρ) i) := by
        have hsplit : (1 + eigen i) ^ ((k : ℝ) - 1 - γ) =
            (1 + eigen i) ^ ((k : ℝ) - 2) * (1 + eigen i) ^ (1 - γ) := by
          rw [← Real.rpow_add (one_add_eigen_pos i)]; congr 1; ring
        rw [hsplit, mul_assoc]
        calc (1 + eigen i) ^ ((k : ℝ) - 2) * ((1 + eigen i) ^ (1 - γ) * f2 ρ ^ 2)
            ≤ (1 + eigen i) ^ ((k : ℝ) - 2) * (C_ker * K₂ ρ * (ρ ^ (2 - δ)) ^ 2 * F ρ i ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (one_add_eigen_pos i).le _)
          _ = C_ker * K₂ ρ * ((ρ ^ (2 - δ)) ^ 2 * energy ((k : ℝ) - 2) (F ρ) i) := by
              unfold energy; ring
      have h3 : energy ((k : ℝ) - 2) (F ρ) i ≤ sq ((k : ℝ) - 2) (F ρ) :=
        (hF.1 ρ hρ1).le_tsum i (fun j _ => energy_nonneg _ _ j)
      have h4 : (ρ ^ (2 - δ)) ^ 2 * energy ((k : ℝ) - 2) (F ρ) i ≤ M ^ 2 := by
        have h4a : (ρ ^ (2 - δ)) ^ 2 * energy ((k : ℝ) - 2) (F ρ) i ≤
            (ρ ^ (2 - δ)) ^ 2 * sq ((k : ℝ) - 2) (F ρ) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        linarith [hF_sq_le ρ hρ]
      have h5 : (1 + eigen i) ^ ((k : ℝ) - 1 - γ) * f2 ρ ^ 2 ≤ C_ker * K₂ ρ * M ^ 2 :=
        h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
      have h6 := mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr hc_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at h6
      linarith
    have hprod_eq : ∀ ρ ∈ Ioi r, f1 ρ * f2 ρ = r ^ a * (ρ ^ (1 - l) * F ρ i) := by
      intro ρ hρ
      have hρ0 : 0 < ρ := lt_trans hr0 hρ
      have hdiv0 : 0 < r / ρ := div_pos hr0 hρ0
      have h1sub0 : 0 < 1 - r / ρ := by have : r / ρ < 1 := (div_lt_one hρ0).mpr hρ; linarith
      simp only [f1, f2]
      have p1 : (r / ρ) ^ (β / 2) * (r / ρ) ^ (a - β / 2) = r ^ a * ρ ^ (-a) := by
        rw [← Real.rpow_add hdiv0, show β / 2 + (a - β / 2) = a by ring,
          Real.div_rpow hr0.le hρ0.le, div_eq_mul_inv, ← Real.rpow_neg hρ0.le]
      have p2 : (1 - r / ρ) ^ ((γ - 1) / 2) * (1 - r / ρ) ^ ((1 - γ) / 2) = 1 := by
        rw [← Real.rpow_add h1sub0, show (γ - 1) / 2 + (1 - γ) / 2 = 0 by ring, Real.rpow_zero]
      have p3 : ρ ^ (-1 / 2 : ℝ) * ρ ^ (-1 / 2 : ℝ) = ρ ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hρ0]; congr 1; norm_num
      have p4 : ρ ^ (-a) * ρ ^ (-1 : ℝ) * ρ ^ (2 - δ) = ρ ^ (1 - l) := by
        rw [← Real.rpow_add hρ0, ← Real.rpow_add hρ0]; congr 1; simp only [a]; ring
      calc (r / ρ) ^ (β / 2) * (1 - r / ρ) ^ ((γ - 1) / 2) * ρ ^ (-1 / 2 : ℝ) *
            ((r / ρ) ^ (a - β / 2) * (1 - r / ρ) ^ ((1 - γ) / 2) * ρ ^ (-1 / 2 : ℝ) *
              (ρ ^ (2 - δ) * F ρ i))
          = ((r / ρ) ^ (β / 2) * (r / ρ) ^ (a - β / 2)) *
            ((1 - r / ρ) ^ ((γ - 1) / 2) * (1 - r / ρ) ^ ((1 - γ) / 2)) *
            (ρ ^ (-1 / 2 : ℝ) * ρ ^ (-1 / 2 : ℝ)) * (ρ ^ (2 - δ) * F ρ i) := by ring
        _ = (r ^ a * ρ ^ (-a)) * 1 * ρ ^ (-1 : ℝ) * (ρ ^ (2 - δ) * F ρ i) := by rw [p1, p2, p3]
        _ = r ^ a * ((ρ ^ (-a) * ρ ^ (-1 : ℝ) * ρ ^ (2 - δ)) * F ρ i) := by ring
        _ = r ^ a * (ρ ^ (1 - l) * F ρ i) := by rw [p4]
    have hcs := abs_integral_mul_le_sqrt hf1_m hf2_m hf1_sq hf2_sq_int
    have hrP_eq : r ^ a * modeP F i r = - ∫ ρ in Ioi r, f1 ρ * f2 ρ := by
      unfold modeP
      rw [integral_Ici_eq_Ioi, setIntegral_congr_fun measurableSet_Ioi hprod_eq,
        integral_const_mul]
      ring
    have hcs_sq : (r ^ a * modeP F i r) ^ 2 ≤ B₁ * ∫ ρ in Ioi r, f2 ρ ^ 2 := by
      have h1 : |r ^ a * modeP F i r| ≤
          Real.sqrt (∫ ρ in Ioi r, f1 ρ ^ 2) * Real.sqrt (∫ ρ in Ioi r, f2 ρ ^ 2) := by
        rw [hrP_eq, abs_neg]; exact hcs
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      conv_rhs at h2 => rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      have hI1 : ∫ ρ in Ioi r, f1 ρ ^ 2 ≤ B₁ := by
        rw [setIntegral_congr_fun measurableSet_Ioi hf1_sq_eq]; exact hK₁_le
      exact h2.trans (mul_le_mul_of_nonneg_right hI1 (integral_nonneg fun _ => sq_nonneg _))
    have hRHS_int : IntegrableOn (fun ρ => C_ker * K₂ ρ * (ρ ^ (2 - δ)) ^ 2 *
        energy ((k : ℝ) - 2) (F ρ) i) (Ioi r) := by
      have hm_rhs : AEStronglyMeasurable (fun ρ => C_ker * K₂ ρ * (ρ ^ (2 - δ)) ^ 2 *
          energy ((k : ℝ) - 2) (F ρ) i) (volume.restrict (Ioi r)) := by
        have hmF : AEStronglyMeasurable (fun ρ => F ρ i) (volume.restrict (Ioi r)) :=
          (hsol.2.1.1 i).mono_measure (Measure.restrict_mono (Ioi_subset_Ici hr) le_rfl)
        unfold energy
        exact (((aestronglyMeasurable_const.mul hK₂_int.aestronglyMeasurable).mul
          ((measurable_id.pow_const _).aestronglyMeasurable.pow 2)).mul
          (aestronglyMeasurable_const.mul (hmF.pow 2)))
      refine (hK₂_int.const_mul (C_ker * M ^ 2)).mono' hm_rhs ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hρ1 : 1 ≤ ρ := le_trans hr (le_of_lt hρ)
      have hK₂_nn : 0 ≤ K₂ ρ := by
        have hρ0 : 0 < ρ := lt_trans hr0 hρ
        have hdiv0 : 0 < r / ρ := div_pos hr0 hρ0
        have h1sub0 : 0 < 1 - r / ρ := by have : r / ρ < 1 := (div_lt_one hρ0).mpr hρ; linarith
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hdiv0.le _)
          (Real.rpow_nonneg h1sub0.le _)) (Real.rpow_nonneg hρ0.le _)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [energy_nonneg ((k : ℝ) - 2) (F ρ) i])]
      have h3 : (ρ ^ (2 - δ)) ^ 2 * energy ((k : ℝ) - 2) (F ρ) i ≤ M ^ 2 := by
        have h3a := (hF.1 ρ hρ1).le_tsum i (fun j _ => energy_nonneg _ _ j)
        have h3b := mul_le_mul_of_nonneg_left h3a (sq_nonneg (ρ ^ (2 - δ)))
        have h3c := hF_sq_le ρ hρ
        rw [mul_comm] at h3c
        exact h3b.trans h3c
      calc C_ker * K₂ ρ * (ρ ^ (2 - δ)) ^ 2 * energy ((k : ℝ) - 2) (F ρ) i
          = (C_ker * K₂ ρ) * ((ρ ^ (2 - δ)) ^ 2 * energy ((k : ℝ) - 2) (F ρ) i) := by ring
        _ ≤ (C_ker * K₂ ρ) * M ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = C_ker * M ^ 2 * K₂ ρ := by ring
    unfold energy
    have hmul_cs := mul_le_mul_of_nonneg_left hcs_sq
      (Real.rpow_nonneg (one_add_eigen_pos i).le ((k : ℝ) - 1 - γ))
    have hint_mono : (1 + eigen i) ^ ((k : ℝ) - 1 - γ) * ∫ ρ in Ioi r, f2 ρ ^ 2 ≤
        C_ker * ∫ ρ in Ioi r, K₂ ρ * (ρ ^ (2 - δ)) ^ 2 * energy ((k : ℝ) - 2) (F ρ) i := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on (hf2_sq_int.const_mul _)
        (hRHS_int.congr_fun (fun ρ _ => by ring) measurableSet_Ioi) measurableSet_Ioi ?_
      intro ρ hρ
      have hsplit : (1 + eigen i) ^ ((k : ℝ) - 1 - γ) =
          (1 + eigen i) ^ ((k : ℝ) - 2) * (1 + eigen i) ^ (1 - γ) := by
        rw [← Real.rpow_add (one_add_eigen_pos i)]; congr 1; ring
      rw [hsplit, mul_assoc]
      calc (1 + eigen i) ^ ((k : ℝ) - 2) * ((1 + eigen i) ^ (1 - γ) * f2 ρ ^ 2)
          ≤ (1 + eigen i) ^ ((k : ℝ) - 2) * (C_ker * K₂ ρ * (ρ ^ (2 - δ)) ^ 2 * F ρ i ^ 2) :=
            mul_le_mul_of_nonneg_left (hpt_f2 ρ hρ) (Real.rpow_nonneg (one_add_eigen_pos i).le _)
        _ = C_ker * (K₂ ρ * (ρ ^ (2 - δ)) ^ 2 * energy ((k : ℝ) - 2) (F ρ) i) := by
            unfold energy; ring
    have hstep := mul_le_mul_of_nonneg_left hint_mono hB₁
    calc (1 + eigen i) ^ ((k : ℝ) - 1 - γ) * (r ^ ((i.1 : ℝ) - δ) * modeP F i r) ^ 2
        ≤ (1 + eigen i) ^ ((k : ℝ) - 1 - γ) * (B₁ * ∫ ρ in Ioi r, f2 ρ ^ 2) := hmul_cs
      _ = B₁ * ((1 + eigen i) ^ ((k : ℝ) - 1 - γ) * ∫ ρ in Ioi r, f2 ρ ^ 2) := by ring
      _ ≤ B₁ * (C_ker * ∫ ρ in Ioi r, K₂ ρ * (ρ ^ (2 - δ)) ^ 2 * energy ((k : ℝ) - 2) (F ρ) i) := hstep
      _ = B₁ * C_ker * ∫ ρ in Ioi r, K₂ ρ * (ρ ^ (2 - δ)) ^ 2 * energy ((k : ℝ) - 2) (F ρ) i := by ring
  -- Now sum over i using lintegral_tsum_le_of_bound!
  have hton := lintegral_tsum_le_of_bound (s := Ioi r) measurableSet_Ioi
    (g := fun i ρ => K₂ ρ * (ρ ^ (2 - δ)) ^ 2 * energy ((k : ℝ) - 2) (F ρ) i)
    (h := fun ρ => M ^ 2 * K₂ ρ)
    (fun i => by
      have hmF : AEStronglyMeasurable (fun ρ => F ρ i) (volume.restrict (Ioi r)) :=
        (hsol.2.1.1 i).mono_measure (Measure.restrict_mono (Ioi_subset_Ici hr) le_rfl)
      unfold energy
      exact ((hK₂_int.aestronglyMeasurable.mul
        ((measurable_id.pow_const _).aestronglyMeasurable.pow 2)).mul
        (aestronglyMeasurable_const.mul (hmF.pow 2))))
    (fun ρ hρ i => by
      have hρ0 : 0 < ρ := lt_trans hr0 hρ
      have hdiv0 : 0 < r / ρ := div_pos hr0 hρ0
      have h1sub0 : 0 < 1 - r / ρ := by have : r / ρ < 1 := (div_lt_one hρ0).mpr hρ; linarith
      have hK₂_nn : 0 ≤ K₂ ρ := mul_nonneg (mul_nonneg (Real.rpow_nonneg hdiv0.le _)
        (Real.rpow_nonneg h1sub0.le _)) (Real.rpow_nonneg hρ0.le _)
      exact mul_nonneg (mul_nonneg hK₂_nn (sq_nonneg _)) (energy_nonneg _ _ _))
    (hK₂_int.const_mul (M ^ 2))
    (fun ρ hρ => by
      have hρ0 : 0 < ρ := lt_trans hr0 hρ
      have hdiv0 : 0 < r / ρ := div_pos hr0 hρ0
      have h1sub0 : 0 < 1 - r / ρ := by have : r / ρ < 1 := (div_lt_one hρ0).mpr hρ; linarith
      have hK₂_nn : 0 ≤ K₂ ρ := mul_nonneg (mul_nonneg (Real.rpow_nonneg hdiv0.le _)
        (Real.rpow_nonneg h1sub0.le _)) (Real.rpow_nonneg hρ0.le _)
      exact mul_nonneg (sq_nonneg _) hK₂_nn)
    (fun ρ hρ => by
      have hρ1 : 1 ≤ ρ := le_trans hr (le_of_lt hρ)
      have hρ0 : 0 < ρ := lt_trans hr0 hρ
      have hdiv0 : 0 < r / ρ := div_pos hr0 hρ0
      have h1sub0 : 0 < 1 - r / ρ := by have : r / ρ < 1 := (div_lt_one hρ0).mpr hρ; linarith
      have hK₂_nn : 0 ≤ K₂ ρ := mul_nonneg (mul_nonneg (Real.rpow_nonneg hdiv0.le _)
        (Real.rpow_nonneg h1sub0.le _)) (Real.rpow_nonneg hρ0.le _)
      refine ⟨(hF.1 ρ hρ1).mul_left (K₂ ρ * (ρ ^ (2 - δ)) ^ 2), ?_⟩
      rw [tsum_mul_left]
      have h1 := hF_sq_le ρ hρ
      calc K₂ ρ * (ρ ^ (2 - δ)) ^ 2 * sq ((k : ℝ) - 2) (F ρ)
          = K₂ ρ * (sq ((k : ℝ) - 2) (F ρ) * (ρ ^ (2 - δ)) ^ 2) := by ring
        _ ≤ K₂ ρ * M ^ 2 := mul_le_mul_of_nonneg_left h1 hK₂_nn
        _ = M ^ 2 * K₂ ρ := by ring)
  have hsob_Q : sob ((k : ℝ) - 1 - γ) (fun j => r ^ ((j.1 : ℝ) - δ) * modeP F j r) :=
    (hton.1.mul_left (B₁ * C_ker)).of_nonneg_of_le (energy_nonneg _ _) hmode
  refine ⟨hsob_Q, ?_⟩
  unfold OMA.S_mo_469935_c3.sq
  calc ∑' i, energy ((k : ℝ) - 1 - γ) (fun j => r ^ ((j.1 : ℝ) - δ) * modeP F j r) i
      ≤ ∑' i, (B₁ * C_ker) * ∫ ρ in Ioi r,
          K₂ ρ * (ρ ^ (2 - δ)) ^ 2 * energy ((k : ℝ) - 2) (F ρ) i :=
        hsob_Q.tsum_le_tsum hmode (hton.1.mul_left (B₁ * C_ker))
    _ = (B₁ * C_ker) * ∑' i, ∫ ρ in Ioi r,
          K₂ ρ * (ρ ^ (2 - δ)) ^ 2 * energy ((k : ℝ) - 2) (F ρ) i := tsum_mul_left
    _ ≤ (B₁ * C_ker) * ∫ ρ in Ioi r, M ^ 2 * K₂ ρ :=
        mul_le_mul_of_nonneg_left hton.2 (by positivity)
    _ = (B₁ * C_ker) * (M ^ 2 * ∫ ρ in Ioi r, K₂ ρ) := by rw [integral_const_mul]
    _ ≤ (B₁ * C_ker) * (M ^ 2 * B₂) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK₂_le (sq_nonneg _)) (by positivity)
    _ = B₁ * C_ker * B₂ * M ^ 2 := by ring


lemma bound_u_cont {k : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (-1 : ℝ) 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ (u v w F : FieldR) (g : Slice),
      IsSolution k δ u v w F g →
      contMem (δ - 2) ((k : ℝ) - 2) F →
      ∀ r ∈ Ici (1 : ℝ),
        sob ((k : ℝ) - ε) (u r) ∧
        r ^ (-δ) * sobNorm ((k : ℝ) - ε) (u r) ≤
          C_u * (contNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g) := by
  set η : ℝ := ε / 2
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 4 := by simp only [η]; linarith
  obtain ⟨C_P, hCP0, hP_bd⟩ := bound_P_cont (k := k) hδ hη0 (by linarith)
  set c₂ : ℝ := 1 + δ
  have hc0 : 0 < c₂ := by linarith [hδ.1]
  have hc1 : c₂ < 1 := by linarith [hδ.2]
  set B_H : ℝ := 2 ^ (1 - η) / c₂ + 2 ^ (1 - c₂) / η
  have hBH0 : 0 ≤ B_H := by positivity
  set K_F : ℝ := 32 * B_H ^ 2 * C_P
  set C_u : ℝ := Real.sqrt (max 2 K_F)
  refine ⟨C_u, Real.sqrt_nonneg _, ?_⟩
  intro u v w F g hsol hF r hr
  set M : ℝ := contNorm (δ - 2) ((k : ℝ) - 2) F
  have hM0 : 0 ≤ M := contNorm_nonneg hF
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  -- First prove the bound on the inhomogeneous integral term I_i = r^(-b_l) * ∫_1^r σ^(2*l) * modeP F i σ
  have hI_bound :
      let I : Slice := fun i =>
        r ^ (-((i.1 : ℝ) + 1 + δ)) * ∫ σ in (1 : ℝ)..r, σ ^ (2 * (i.1 : ℝ)) * modeP F i σ
      sob ((k : ℝ) - ε) I ∧ sq ((k : ℝ) - ε) I ≤ (16 * B_H ^ 2 * C_P) * M ^ 2 := by
    intro I
    rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hr_gt1
    · have hI0 : ∀ i, I i = 0 := fun i => by simp [I]
      have hE0 : ∀ i, energy ((k : ℝ) - ε) I i = 0 := fun i => by simp [energy, hI0 i]
      have hsob0 : sob ((k : ℝ) - ε) I := by
        unfold sob
        rw [show energy ((k : ℝ) - ε) I = 0 from funext hE0]
        exact summable_zero
      refine ⟨hsob0, ?_⟩
      unfold OMA.S_mo_469935_c3.sq
      simp only [hE0, tsum_zero]
      positivity
    · set H : ℝ → ℝ := fun σ => (σ / r) ^ (c₂ - 1) * (1 - σ / r) ^ (η - 1) * r ^ (-1 : ℝ)
      have ⟨hH_int, hH_le⟩ := kernel_Ioo_integrable_and_bound hr_gt1 hc0 hc1 hη0 (by linarith)
      have hQ_sq : ∀ σ ∈ Ioo (1 : ℝ) r,
          sob ((k : ℝ) - 1 - η) (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) ∧
          sq ((k : ℝ) - 1 - η) (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) ≤ C_P * M ^ 2 :=
        fun σ hσ => hP_bd u v w F g hsol hF σ (le_of_lt hσ.1)
      have hmode : ∀ i : Mode,
          energy ((k : ℝ) - ε) I i ≤ (16 * B_H) * ∫ σ in Ioo (1 : ℝ) r,
            H σ * energy ((k : ℝ) - 1 - η) (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) i := by
        intro i
        set l : ℝ := (i.1 : ℝ)
        set Q : ℝ → ℝ := fun σ => σ ^ (l - δ) * modeP F i σ
        have hQ_cont : ContinuousOn Q (Ici (1 : ℝ)) :=
          (continuousOn_id.rpow_const fun x hx =>
            Or.inl (lt_of_lt_of_le zero_lt_one hx).ne').mul (modeP_continuousOn hδ hsol i)
        set h1 : ℝ → ℝ := fun σ =>
          (σ / r) ^ ((c₂ - 1) / 2) * (1 - σ / r) ^ ((η - 1) / 2) * r ^ (-1 / 2 : ℝ)
        set h2 : ℝ → ℝ := fun σ =>
          (σ / r) ^ ((c₂ - 1) / 2 + l) * (1 - σ / r) ^ ((1 - η) / 2) * r ^ (-1 / 2 : ℝ) * Q σ
        have hh1_m : AEStronglyMeasurable h1 (volume.restrict (Ioo (1 : ℝ) r)) := by
          have hm : Measurable (fun σ : ℝ => σ / r) := measurable_id.div_const r
          exact (((hm.pow_const _).mul ((measurable_const.sub hm).pow_const _)).mul
            measurable_const).aestronglyMeasurable
        have hh2_m : AEStronglyMeasurable h2 (volume.restrict (Ioo (1 : ℝ) r)) := by
          have hm : Measurable (fun σ : ℝ => σ / r) := measurable_id.div_const r
          have hm1 : AEStronglyMeasurable (fun σ : ℝ =>
              (σ / r) ^ ((c₂ - 1) / 2 + l) * (1 - σ / r) ^ ((1 - η) / 2) * r ^ (-1 / 2 : ℝ))
              (volume.restrict (Ioo (1 : ℝ) r)) :=
            (((hm.pow_const ((c₂ - 1) / 2 + l)).mul ((measurable_const.sub hm).pow_const ((1 - η) / 2))).mul
              measurable_const).aestronglyMeasurable
          have hmQ : AEStronglyMeasurable Q (volume.restrict (Ioo (1 : ℝ) r)) :=
            (hQ_cont.mono (fun x hx => mem_Ici.mpr (le_of_lt hx.1))).aestronglyMeasurable measurableSet_Ioo
          exact hm1.mul hmQ
        have hh1_sq_eq : ∀ σ ∈ Ioo (1 : ℝ) r, h1 σ ^ 2 = H σ := by
          intro σ hσ
          have hσ0 : 0 < σ := lt_trans zero_lt_one hσ.1
          have hdiv0 : 0 < σ / r := div_pos hσ0 hr0
          have h1sub0 : 0 < 1 - σ / r := by have : σ / r < 1 := (div_lt_one hr0).mpr hσ.2; linarith
          simp only [h1, H, mul_pow]
          rw [← Real.rpow_natCast ((σ / r) ^ _), ← Real.rpow_mul hdiv0.le,
            ← Real.rpow_natCast ((1 - σ / r) ^ _), ← Real.rpow_mul h1sub0.le,
            ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr0.le]
          have e1 : (c₂ - 1) / 2 * ((2 : ℕ) : ℝ) = c₂ - 1 := by norm_num
          have e2 : (η - 1) / 2 * ((2 : ℕ) : ℝ) = η - 1 := by norm_num
          have e3 : (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
          rw [e1, e2, e3]
        have hh1_sq : IntegrableOn (fun σ => h1 σ ^ 2) (Ioo (1 : ℝ) r) :=
          hH_int.congr_fun (fun σ hσ => (hh1_sq_eq σ hσ).symm) measurableSet_Ioo
        have hpt_h2 : ∀ σ ∈ Ioo (1 : ℝ) r,
            (1 + eigen i) ^ (1 - η) * h2 σ ^ 2 ≤ 16 * H σ * Q σ ^ 2 := by
          intro σ hσ
          have hσ0 : 0 < σ := lt_trans zero_lt_one hσ.1
          have hdiv0 : 0 < σ / r := div_pos hσ0 hr0
          have hdiv_lt1 : σ / r < 1 := (div_lt_one hr0).mpr hσ.2
          have h1sub0 : 0 < 1 - σ / r := by linarith
          have h1sub_lt1 : 1 - σ / r < 1 := by linarith
          have hh2_sq : h2 σ ^ 2 = (σ / r) ^ (c₂ - 1 + 2 * l) * (1 - σ / r) ^ (1 - η) *
              r ^ (-1 : ℝ) * Q σ ^ 2 := by
            simp only [h2, mul_pow]
            rw [← Real.rpow_natCast ((σ / r) ^ _), ← Real.rpow_mul hdiv0.le,
              ← Real.rpow_natCast ((1 - σ / r) ^ _), ← Real.rpow_mul h1sub0.le,
              ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr0.le]
            have e1 : ((c₂ - 1) / 2 + l) * ((2 : ℕ) : ℝ) = c₂ - 1 + 2 * l := by norm_num; ring
            have e2 : (1 - η) / 2 * ((2 : ℕ) : ℝ) = 1 - η := by norm_num
            have e3 : (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
            rw [e1, e2, e3]
          have hmain_ker : (1 + eigen i) ^ (1 - η) * (σ / r) ^ (2 * l) * (1 - σ / r) ^ (1 - η) ≤
              16 * (1 - σ / r) ^ (η - 1) := by
            rcases Nat.eq_zero_or_pos i.1 with hl0 | hlpos
            · have heig0 : eigen i = 0 := by unfold eigen; simp [hl0]
              have hl_eq : l = 0 := by simp [l, hl0]
              rw [heig0, hl_eq, add_zero, Real.one_rpow, mul_zero, Real.rpow_zero, one_mul, one_mul]
              have h1 : (1 - σ / r) ^ (1 - η) ≤ (1 - σ / r) ^ (η - 1) :=
                Real.rpow_le_rpow_of_exponent_ge h1sub0 h1sub_lt1.le (by linarith)
              linarith [Real.rpow_nonneg h1sub0.le (η - 1)]
            · have hl1 : (1 : ℝ) ≤ l := by
                simp only [l]; exact_mod_cast (Nat.succ_le_of_lt hlpos)
              have heig_le : (1 + eigen i) ^ (1 - η) ≤ 8 * l ^ (2 - 2 * η) := by
                have h1 : 1 + eigen i ≤ 8 * l ^ 2 := by
                  have := one_add_eigen_le i; nlinarith
                have h2 : (1 + eigen i) ^ (1 - η) ≤ (8 * l ^ 2) ^ (1 - η) :=
                  Real.rpow_le_rpow (one_add_eigen_pos i).le h1 (by linarith)
                have h3 : (8 * l ^ 2) ^ (1 - η) = (8 : ℝ) ^ (1 - η) * l ^ (2 - 2 * η) := by
                  rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast l 2,
                    ← Real.rpow_mul (by linarith)]
                  congr 2; norm_num; ring
                have h8 : (8 : ℝ) ^ (1 - η) ≤ 8 := by
                  simpa [Real.rpow_one] using
                    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) (by linarith : 1 - η ≤ 1)
                rw [h3] at h2
                exact h2.trans (mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg (by linarith) _))
              have hpow_exp : (σ / r) ^ (2 * l) ≤ Real.exp (-(2 * l * (1 - σ / r))) := by
                have h1 := rpow_le_exp_neg_one_sub hdiv0 (by linarith : 0 ≤ 2 * l)
                simpa [neg_mul] using h1
              have hexp_bd : l ^ (2 - 2 * η) * Real.exp (-(2 * l * (1 - σ / r))) ≤
                  2 * (1 - σ / r) ^ (2 * η - 2) := by
                set x : ℝ := 2 * l * (1 - σ / r)
                have hx0 : 0 < x := by positivity
                have h2 := rpow_mul_exp_neg_le_two hx0.le (by linarith : 0 ≤ 2 - 2 * η)
                  (by linarith : 2 - 2 * η ≤ 2)
                have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (2 - 2 * η) :=
                  Real.one_le_rpow one_le_two (by linarith)
                have hx_ge : (l * (1 - σ / r)) ^ (2 - 2 * η) ≤ x ^ (2 - 2 * η) := by
                  have hmul : x = 2 * (l * (1 - σ / r)) := by simp only [x]; ring
                  rw [hmul, Real.mul_rpow zero_le_two (by positivity)]
                  exact le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) h2p
                have h3 : (l * (1 - σ / r)) ^ (2 - 2 * η) * Real.exp (-x) ≤ 2 :=
                  (mul_le_mul_of_nonneg_right hx_ge (Real.exp_pos _).le).trans h2
                rw [Real.mul_rpow (by linarith) h1sub0.le] at h3
                have hpos2 : 0 < (1 - σ / r) ^ (2 - 2 * η) := Real.rpow_pos_of_pos h1sub0 _
                have hinv2 : ((1 - σ / r) ^ (2 - 2 * η))⁻¹ = (1 - σ / r) ^ (2 * η - 2) := by
                  rw [← Real.rpow_neg h1sub0.le]; congr 1; ring
                have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hpos2.le)
                have hlhs : ((1 - σ / r) ^ (2 - 2 * η))⁻¹ *
                    (l ^ (2 - 2 * η) * (1 - σ / r) ^ (2 - 2 * η) * Real.exp (-x)) =
                    l ^ (2 - 2 * η) * Real.exp (-(2 * l * (1 - σ / r))) := by
                  calc ((1 - σ / r) ^ (2 - 2 * η))⁻¹ *
                        (l ^ (2 - 2 * η) * (1 - σ / r) ^ (2 - 2 * η) * Real.exp (-x))
                      = (((1 - σ / r) ^ (2 - 2 * η))⁻¹ * (1 - σ / r) ^ (2 - 2 * η)) *
                        (l ^ (2 - 2 * η) * Real.exp (-(2 * l * (1 - σ / r)))) := by
                        simp only [x]; ring
                    _ = _ := by rw [inv_mul_cancel₀ hpos2.ne', one_mul]
                have hrhs : ((1 - σ / r) ^ (2 - 2 * η))⁻¹ * 2 = 2 * (1 - σ / r) ^ (2 * η - 2) := by
                  rw [hinv2]; ring
                linarith
              have hstep1 : (1 + eigen i) ^ (1 - η) * (σ / r) ^ (2 * l) ≤
                  16 * (1 - σ / r) ^ (2 * η - 2) := by
                have h1 := mul_le_mul heig_le hpow_exp (Real.rpow_nonneg hdiv0.le _) (by positivity)
                linarith [show 8 * l ^ (2 - 2 * η) * Real.exp (-(2 * l * (1 - σ / r))) =
                  8 * (l ^ (2 - 2 * η) * Real.exp (-(2 * l * (1 - σ / r)))) by ring]
              have hstep2 := mul_le_mul_of_nonneg_right hstep1 (Real.rpow_nonneg h1sub0.le (1 - η))
              have hstep3 : 16 * (1 - σ / r) ^ (2 * η - 2) * (1 - σ / r) ^ (1 - η) =
                  16 * (1 - σ / r) ^ (η - 1) := by
                rw [mul_assoc, ← Real.rpow_add h1sub0]; congr 2; ring
              linarith
          rw [hh2_sq]
          have hpow_split : (σ / r) ^ (c₂ - 1 + 2 * l) = (σ / r) ^ (c₂ - 1) * (σ / r) ^ (2 * l) :=
            Real.rpow_add hdiv0 _ _
          rw [hpow_split]
          have hmul := mul_le_mul_of_nonneg_right hmain_ker
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg hdiv0.le (c₂ - 1))
              (Real.rpow_nonneg hr0.le (-1 : ℝ))) (sq_nonneg (Q σ)))
          have hl : (1 + eigen i) ^ (1 - η) * (σ / r) ^ (2 * l) * (1 - σ / r) ^ (1 - η) *
              ((σ / r) ^ (c₂ - 1) * r ^ (-1 : ℝ) * Q σ ^ 2) =
              (1 + eigen i) ^ (1 - η) * ((σ / r) ^ (c₂ - 1) * (σ / r) ^ (2 * l) *
                (1 - σ / r) ^ (1 - η) * r ^ (-1 : ℝ) * Q σ ^ 2) := by ring
          have hr' : 16 * (1 - σ / r) ^ (η - 1) *
              ((σ / r) ^ (c₂ - 1) * r ^ (-1 : ℝ) * Q σ ^ 2) = 16 * H σ * Q σ ^ 2 := by
            simp only [H]; ring
          linarith
        have hH_nn : ∀ σ ∈ Ioo (1 : ℝ) r, 0 ≤ H σ := fun σ hσ => by
          have hσ0 : 0 < σ := lt_trans zero_lt_one hσ.1
          have hdiv0 : 0 < σ / r := div_pos hσ0 hr0
          have h1sub0 : 0 < 1 - σ / r := by have : σ / r < 1 := (div_lt_one hr0).mpr hσ.2; linarith
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hdiv0.le _)
            (Real.rpow_nonneg h1sub0.le _)) (Real.rpow_nonneg hr0.le _)
        have hh2_sq_int : IntegrableOn (fun σ => h2 σ ^ 2) (Ioo (1 : ℝ) r) := by
          have hc_pos : 0 < (1 + eigen i) ^ ((k : ℝ) - ε) :=
            Real.rpow_pos_of_pos (one_add_eigen_pos i) _
          refine (hH_int.const_mul (((1 + eigen i) ^ ((k : ℝ) - ε))⁻¹ * 16 * C_P * M ^ 2)).mono'
            (hh2_m.pow 2) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hsplit : (1 + eigen i) ^ ((k : ℝ) - ε) =
              (1 + eigen i) ^ ((k : ℝ) - 1 - η) * (1 + eigen i) ^ (1 - η) := by
            rw [← Real.rpow_add (one_add_eigen_pos i)]; congr 1; simp only [η]; ring
          have h1 : (1 + eigen i) ^ ((k : ℝ) - ε) * h2 σ ^ 2 ≤
              16 * H σ * energy ((k : ℝ) - 1 - η) (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) i := by
            rw [hsplit, mul_assoc]
            calc (1 + eigen i) ^ ((k : ℝ) - 1 - η) * ((1 + eigen i) ^ (1 - η) * h2 σ ^ 2)
                ≤ (1 + eigen i) ^ ((k : ℝ) - 1 - η) * (16 * H σ * Q σ ^ 2) :=
                  mul_le_mul_of_nonneg_left (hpt_h2 σ hσ) (Real.rpow_nonneg (one_add_eigen_pos i).le _)
              _ = 16 * H σ * energy ((k : ℝ) - 1 - η)
                    (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) i := by
                  unfold energy; simp only [Q, l]; ring
          have h2' : energy ((k : ℝ) - 1 - η) (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) i ≤
              C_P * M ^ 2 :=
            ((hQ_sq σ hσ).1.le_tsum i (fun j _ => energy_nonneg _ _ j)).trans (hQ_sq σ hσ).2
          have h3 : (1 + eigen i) ^ ((k : ℝ) - ε) * h2 σ ^ 2 ≤ 16 * H σ * (C_P * M ^ 2) :=
            h1.trans (mul_le_mul_of_nonneg_left h2' (mul_nonneg (by norm_num) (hH_nn σ hσ)))
          have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hc_pos.le)
          rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at h4
          linarith only [h4, show ((1 + eigen i) ^ ((k : ℝ) - ε))⁻¹ * (16 * H σ * (C_P * M ^ 2)) =
            ((1 + eigen i) ^ ((k : ℝ) - ε))⁻¹ * 16 * C_P * M ^ 2 * H σ by ring]
        have hI_eq : I i = ∫ σ in Ioo (1 : ℝ) r, h1 σ * h2 σ := by
          simp only [I]
          rw [intervalIntegral.integral_of_le hr_gt1.le, integral_Ioc_eq_integral_Ioo,
            ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ => ?_
          have hσ0 : 0 < σ := lt_trans zero_lt_one hσ.1
          have hdiv0 : 0 < σ / r := div_pos hσ0 hr0
          have h1sub0 : 0 < 1 - σ / r := by have : σ / r < 1 := (div_lt_one hr0).mpr hσ.2; linarith
          simp only [h1, h2, Q]
          have p1 : (σ / r) ^ ((c₂ - 1) / 2) * (σ / r) ^ ((c₂ - 1) / 2 + l) =
              σ ^ (l + δ) * r ^ (-(l + δ)) := by
            rw [← Real.rpow_add hdiv0, show (c₂ - 1) / 2 + ((c₂ - 1) / 2 + l) = l + δ by
              simp only [c₂]; ring,
              Real.div_rpow hσ0.le hr0.le, div_eq_mul_inv, ← Real.rpow_neg hr0.le]
          have p2 : (1 - σ / r) ^ ((η - 1) / 2) * (1 - σ / r) ^ ((1 - η) / 2) = 1 := by
            rw [← Real.rpow_add h1sub0, show (η - 1) / 2 + (1 - η) / 2 = 0 by ring, Real.rpow_zero]
          have p3 : r ^ (-1 / 2 : ℝ) * r ^ (-1 / 2 : ℝ) = r ^ (-1 : ℝ) := by
            rw [← Real.rpow_add hr0]; congr 1; norm_num
          have p4 : r ^ (-(l + δ)) * r ^ (-1 : ℝ) = r ^ (-(l + 1 + δ)) := by
            rw [← Real.rpow_add hr0]; congr 1; ring
          have p5 : σ ^ (l + δ) * σ ^ (l - δ) = σ ^ (2 * l) := by
            rw [← Real.rpow_add hσ0]; congr 1; ring
          calc r ^ (-(l + 1 + δ)) * (σ ^ (2 * l) * modeP F i σ)
              = (r ^ (-(l + δ)) * r ^ (-1 : ℝ)) * ((σ ^ (l + δ) * σ ^ (l - δ)) * modeP F i σ) := by
                rw [p4, p5]
            _ = (σ ^ (l + δ) * r ^ (-(l + δ))) * 1 * r ^ (-1 : ℝ) * (σ ^ (l - δ) * modeP F i σ) := by ring
            _ = ((σ / r) ^ ((c₂ - 1) / 2) * (σ / r) ^ ((c₂ - 1) / 2 + l)) *
                ((1 - σ / r) ^ ((η - 1) / 2) * (1 - σ / r) ^ ((1 - η) / 2)) *
                (r ^ (-1 / 2 : ℝ) * r ^ (-1 / 2 : ℝ)) * (σ ^ (l - δ) * modeP F i σ) := by
                rw [p1, p2, p3]
            _ = _ := by ring
        have hcs := abs_integral_mul_le_sqrt hh1_m hh2_m hh1_sq hh2_sq_int
        have hcs_sq : I i ^ 2 ≤ B_H * ∫ σ in Ioo (1 : ℝ) r, h2 σ ^ 2 := by
          have h1' : |I i| ≤ Real.sqrt (∫ σ in Ioo (1 : ℝ) r, h1 σ ^ 2) *
              Real.sqrt (∫ σ in Ioo (1 : ℝ) r, h2 σ ^ 2) := by rw [hI_eq]; exact hcs
          have h2' := pow_le_pow_left₀ (abs_nonneg _) h1' 2
          rw [sq_abs] at h2'
          conv_rhs at h2' => rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
            Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
          have hI1 : ∫ σ in Ioo (1 : ℝ) r, h1 σ ^ 2 ≤ B_H := by
            rw [setIntegral_congr_fun measurableSet_Ioo hh1_sq_eq]; exact hH_le
          exact h2'.trans (mul_le_mul_of_nonneg_right hI1 (integral_nonneg fun _ => sq_nonneg _))
        have hRHS_int : IntegrableOn (fun σ => 16 * (H σ *
            energy ((k : ℝ) - 1 - η) (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) i)) (Ioo (1 : ℝ) r) := by
          have hmQ : AEStronglyMeasurable Q (volume.restrict (Ioo (1 : ℝ) r)) :=
            (hQ_cont.mono (fun x hx => le_of_lt hx.1)).aestronglyMeasurable measurableSet_Ioo
          have hm : AEStronglyMeasurable (fun σ => 16 * (H σ *
              energy ((k : ℝ) - 1 - η) (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) i))
              (volume.restrict (Ioo (1 : ℝ) r)) := by
            unfold energy
            exact aestronglyMeasurable_const.mul (hH_int.aestronglyMeasurable.mul
              (aestronglyMeasurable_const.mul (hmQ.pow 2)))
          refine (hH_int.const_mul (16 * (C_P * M ^ 2))).mono' hm ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hH_nn σ hσ, energy_nonneg ((k : ℝ) - 1 - η) (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) i])]
          have hle := ((hQ_sq σ hσ).1.le_tsum i (fun j _ => energy_nonneg _ _ j)).trans (hQ_sq σ hσ).2
          have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (hH_nn σ hσ))
          linarith only [hmul]
        unfold energy
        have hmul_cs := mul_le_mul_of_nonneg_left hcs_sq
          (Real.rpow_nonneg (one_add_eigen_pos i).le ((k : ℝ) - ε))
        have hint_mono : (1 + eigen i) ^ ((k : ℝ) - ε) * ∫ σ in Ioo (1 : ℝ) r, h2 σ ^ 2 ≤
            16 * ∫ σ in Ioo (1 : ℝ) r,
              H σ * energy ((k : ℝ) - 1 - η) (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) i := by
          rw [← integral_const_mul, ← integral_const_mul]
          refine setIntegral_mono_on (hh2_sq_int.const_mul _) hRHS_int measurableSet_Ioo ?_
          intro σ hσ
          have hsplit : (1 + eigen i) ^ ((k : ℝ) - ε) =
              (1 + eigen i) ^ ((k : ℝ) - 1 - η) * (1 + eigen i) ^ (1 - η) := by
            rw [← Real.rpow_add (one_add_eigen_pos i)]; congr 1; simp only [η]; ring
          rw [hsplit, mul_assoc]
          calc (1 + eigen i) ^ ((k : ℝ) - 1 - η) * ((1 + eigen i) ^ (1 - η) * h2 σ ^ 2)
              ≤ (1 + eigen i) ^ ((k : ℝ) - 1 - η) * (16 * H σ * Q σ ^ 2) :=
                mul_le_mul_of_nonneg_left (hpt_h2 σ hσ) (Real.rpow_nonneg (one_add_eigen_pos i).le _)
            _ = 16 * (H σ * energy ((k : ℝ) - 1 - η)
                  (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) i) := by
                unfold energy; simp only [Q, l]; ring
        have hstep := mul_le_mul_of_nonneg_left hint_mono hBH0
        calc (1 + eigen i) ^ ((k : ℝ) - ε) * I i ^ 2
            ≤ (1 + eigen i) ^ ((k : ℝ) - ε) * (B_H * ∫ σ in Ioo (1 : ℝ) r, h2 σ ^ 2) := hmul_cs
          _ = B_H * ((1 + eigen i) ^ ((k : ℝ) - ε) * ∫ σ in Ioo (1 : ℝ) r, h2 σ ^ 2) := by ring
          _ ≤ B_H * (16 * ∫ σ in Ioo (1 : ℝ) r,
                H σ * energy ((k : ℝ) - 1 - η) (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) i) := hstep
          _ = 16 * B_H * ∫ σ in Ioo (1 : ℝ) r,
                H σ * energy ((k : ℝ) - 1 - η) (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) i := by ring
      have hH_nn : ∀ σ ∈ Ioo (1 : ℝ) r, 0 ≤ H σ := fun σ hσ => by
        have hσ0 : 0 < σ := lt_trans zero_lt_one hσ.1
        have hdiv0 : 0 < σ / r := div_pos hσ0 hr0
        have h1sub0 : 0 < 1 - σ / r := by have : σ / r < 1 := (div_lt_one hr0).mpr hσ.2; linarith
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hdiv0.le _)
          (Real.rpow_nonneg h1sub0.le _)) (Real.rpow_nonneg hr0.le _)
      have hton := lintegral_tsum_le_of_bound (s := Ioo (1 : ℝ) r) measurableSet_Ioo
        (g := fun i σ => H σ * energy ((k : ℝ) - 1 - η) (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) i)
        (h := fun σ => (C_P * M ^ 2) * H σ)
        (fun i => by
          have hQ_cont : ContinuousOn (fun σ => σ ^ ((i.1 : ℝ) - δ) * modeP F i σ) (Ici (1 : ℝ)) :=
            (continuousOn_id.rpow_const fun x hx =>
              Or.inl (lt_of_lt_of_le zero_lt_one hx).ne').mul (modeP_continuousOn hδ hsol i)
          have hmQ : AEStronglyMeasurable (fun σ => σ ^ ((i.1 : ℝ) - δ) * modeP F i σ)
              (volume.restrict (Ioo (1 : ℝ) r)) :=
            (hQ_cont.mono (fun x hx => mem_Ici.mpr (le_of_lt hx.1))).aestronglyMeasurable measurableSet_Ioo
          unfold energy
          exact hH_int.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul (hmQ.pow 2)))
        (fun σ hσ i => mul_nonneg (hH_nn σ hσ) (energy_nonneg _ _ _))
        (hH_int.const_mul (C_P * M ^ 2))
        (fun σ hσ => mul_nonneg (by positivity) (hH_nn σ hσ))
        (fun σ hσ => by
          refine ⟨(hQ_sq σ hσ).1.mul_left (H σ), ?_⟩
          rw [tsum_mul_left]
          calc H σ * sq ((k : ℝ) - 1 - η) (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ)
              ≤ H σ * (C_P * M ^ 2) := mul_le_mul_of_nonneg_left (hQ_sq σ hσ).2 (hH_nn σ hσ)
            _ = C_P * M ^ 2 * H σ := by ring)
      have hsob_I : sob ((k : ℝ) - ε) I :=
        (hton.1.mul_left (16 * B_H)).of_nonneg_of_le (energy_nonneg _ _) hmode
      refine ⟨hsob_I, ?_⟩
      unfold OMA.S_mo_469935_c3.sq
      calc ∑' i, energy ((k : ℝ) - ε) I i
          ≤ ∑' i, (16 * B_H) * ∫ σ in Ioo (1 : ℝ) r,
              H σ * energy ((k : ℝ) - 1 - η) (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) i :=
            hsob_I.tsum_le_tsum hmode (hton.1.mul_left (16 * B_H))
        _ = (16 * B_H) * ∑' i, ∫ σ in Ioo (1 : ℝ) r,
              H σ * energy ((k : ℝ) - 1 - η) (fun j => σ ^ ((j.1 : ℝ) - δ) * modeP F j σ) i :=
            tsum_mul_left
        _ ≤ (16 * B_H) * ∫ σ in Ioo (1 : ℝ) r, (C_P * M ^ 2) * H σ :=
            mul_le_mul_of_nonneg_left hton.2 (by positivity)
        _ = (16 * B_H) * ((C_P * M ^ 2) * ∫ σ in Ioo (1 : ℝ) r, H σ) := by rw [integral_const_mul]
        _ ≤ (16 * B_H) * ((C_P * M ^ 2) * B_H) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_le (by positivity)) (by positivity)
        _ = 16 * B_H ^ 2 * C_P * M ^ 2 := by ring
  -- Combine homogeneous part g_i * r^(-b_l) and inhomogeneous part I_i
  set I : Slice := fun i =>
    r ^ (-((i.1 : ℝ) + 1 + δ)) * ∫ σ in (1 : ℝ)..r, σ ^ (2 * (i.1 : ℝ)) * modeP F i σ
  have hmode_u : ∀ i : Mode,
      (r ^ (-δ)) ^ 2 * energy ((k : ℝ) - ε) (u r) i ≤
        2 * energy (k : ℝ) g i + 2 * energy ((k : ℝ) - ε) I i := by
    intro i
    set b : ℝ := (i.1 : ℝ) + 1 + δ
    have hb0 : 0 < b := by have : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _; linarith [hδ.1]
    have hu_eq : r ^ (-δ) * u r i = r ^ (-b) * g i + I i := by
      have h := congrArg (fun x => r ^ (-b) * x) (mode_u_identity hδ hsol i hr)
      rw [← mul_assoc, ← Real.rpow_add hr0, show -b + ((i.1 : ℝ) + 1) = -δ by simp only [b]; ring] at h
      rw [h, mul_add]
    have hrb : (r ^ (-b)) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ r ^ (-b) := Real.rpow_nonneg hr0.le _
      have h2 : r ^ (-b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
      nlinarith
    have hsq : (r ^ (-δ) * u r i) ^ 2 ≤ 2 * g i ^ 2 + 2 * I i ^ 2 := by
      rw [hu_eq]
      have h1 : (r ^ (-b) * g i + I i) ^ 2 ≤ 2 * (r ^ (-b) * g i) ^ 2 + 2 * I i ^ 2 := by
        nlinarith [sq_nonneg (r ^ (-b) * g i - I i)]
      rw [mul_pow] at h1
      nlinarith [sq_nonneg (g i)]
    have hp_nn : 0 ≤ (1 + eigen i) ^ ((k : ℝ) - ε) := Real.rpow_nonneg (one_add_eigen_pos i).le _
    have h1 := mul_le_mul_of_nonneg_left hsq hp_nn
    have hlhs : (1 + eigen i) ^ ((k : ℝ) - ε) * (r ^ (-δ) * u r i) ^ 2 =
        (r ^ (-δ)) ^ 2 * energy ((k : ℝ) - ε) (u r) i := by unfold energy; rw [mul_pow]; ring
    have hg_le : (1 + eigen i) ^ ((k : ℝ) - ε) * (2 * g i ^ 2) ≤ 2 * energy (k : ℝ) g i := by
      have := energy_mono (show (k : ℝ) - ε ≤ (k : ℝ) by linarith) g i
      unfold energy at this ⊢; linarith
    have hI_eq' : (1 + eigen i) ^ ((k : ℝ) - ε) * (2 * I i ^ 2) = 2 * energy ((k : ℝ) - ε) I i := by
      unfold energy; ring
    linarith
  have hsum_dom : Summable (fun i => 2 * energy (k : ℝ) g i + 2 * energy ((k : ℝ) - ε) I i) :=
    (hsol.1.mul_left 2).add (hI_bound.1.mul_left 2)
  have hr1 : 1 ≤ r ^ (-δ) := Real.one_le_rpow hr (by linarith [hδ.2])
  have hsob_u : sob ((k : ℝ) - ε) (u r) := by
    refine hsum_dom.of_nonneg_of_le (energy_nonneg _ _) fun i => ?_
    have h1 : 1 ≤ (r ^ (-δ)) ^ 2 := by nlinarith
    nlinarith [hmode_u i, energy_nonneg ((k : ℝ) - ε) (u r) i]
  refine ⟨hsob_u, ?_⟩
  have htsum : (r ^ (-δ)) ^ 2 * sq ((k : ℝ) - ε) (u r) ≤
      2 * sq (k : ℝ) g + K_F * M ^ 2 := by
    have hsum_eq : (∑' i, (2 * energy (k : ℝ) g i + 2 * energy ((k : ℝ) - ε) I i)) =
        2 * sq (k : ℝ) g + 2 * sq ((k : ℝ) - ε) I := by
      rw [(hsol.1.mul_left 2).tsum_add (hI_bound.1.mul_left 2), tsum_mul_left, tsum_mul_left]
      rfl
    have h1 := (hsob_u.mul_left ((r ^ (-δ)) ^ 2)).tsum_le_tsum hmode_u hsum_dom
    rw [hsum_eq, tsum_mul_left] at h1
    have h2 : sq ((k : ℝ) - ε) I ≤ (16 * B_H ^ 2 * C_P) * M ^ 2 := hI_bound.2
    have hK : K_F = 2 * (16 * B_H ^ 2 * C_P) := by simp only [K_F]; ring
    change (r ^ (-δ)) ^ 2 * sq ((k : ℝ) - ε) (u r) ≤ _ at h1
    nlinarith only [h1, h2, hK]
  have htsum2 : (r ^ (-δ) * sobNorm ((k : ℝ) - ε) (u r)) ^ 2 ≤
      (C_u * (M + sobNorm (k : ℝ) g)) ^ 2 := by
    rw [mul_pow, sobNorm_sq, mul_pow, Real.sq_sqrt (by positivity)]
    have hg2 : sq (k : ℝ) g = sobNorm (k : ℝ) g ^ 2 := (sobNorm_sq _ _).symm
    rw [hg2] at htsum
    exact htsum.trans (sq_comb_le zero_le_two hM0 (sobNorm_nonneg _ _))
  have hnn_rhs : 0 ≤ C_u * (M + sobNorm (k : ℝ) g) :=
    mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hM0 (sobNorm_nonneg _ _))
  have hrt := Real.sqrt_le_sqrt htsum2
  rwa [Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hr0.le _) (sobNorm_nonneg _ _)),
    Real.sqrt_sq hnn_rhs] at hrt

lemma part3_uniform_small {k : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (-1 : ℝ) 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C_u C_v C_w : ℝ, 0 ≤ C_u ∧ 0 ≤ C_v ∧ 0 ≤ C_w ∧
      ∀ (u v w F : FieldR) (g : Slice),
        IsSolution k δ u v w F g →
        contMem (δ - 2) ((k : ℝ) - 2) F →
        ∀ r ∈ Ici (1 : ℝ),
          sob ((k : ℝ) - ε) (u r) ∧
          sob ((k : ℝ) - 1 - ε) (v r) ∧
          sob ((k : ℝ) - 2 - ε) (secondDeriv u v F r) ∧
          r ^ (-δ) * sobNorm ((k : ℝ) - ε) (u r) ≤
            C_u * (contNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g) ∧
          r ^ (-δ + 1) * sobNorm ((k : ℝ) - 1 - ε) (v r) ≤
            C_v * (contNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g) ∧
          r ^ (-δ + 2) * sobNorm ((k : ℝ) - 2 - ε) (secondDeriv u v F r) ≤
            C_w * (contNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g) := by
  obtain ⟨C_P, hCP0, hP_bd⟩ := bound_P_cont (k := k) hδ hε0 hε1
  obtain ⟨C_u, hCu0, hu_bd⟩ := bound_u_cont (k := k) hδ hε0 hε1
  set C_v : ℝ := Real.sqrt (2 * C_P + 4 * C_u ^ 2)
  set C_w : ℝ := Real.sqrt (3 + 12 * C_v ^ 2 + 3 * C_u ^ 2)
  refine ⟨C_u, C_v, C_w, hCu0, Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_⟩
  intro u v w F g hsol hF r hr
  set M : ℝ := contNorm (δ - 2) ((k : ℝ) - 2) F
  set R : ℝ := M + sobNorm (k : ℝ) g
  have hM0 : 0 ≤ M := contNorm_nonneg hF
  have hR0 : 0 ≤ R := add_nonneg hM0 (sobNorm_nonneg _ _)
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have ⟨hsob_u, hbd_u⟩ := hu_bd u v w F g hsol hF r hr
  have ⟨hsob_P, hbd_P⟩ := hP_bd u v w F g hsol hF r hr
  -- Bound v from mode_v_identity
  have hmode_v : ∀ i : Mode,
      (r ^ (-δ + 1)) ^ 2 * energy ((k : ℝ) - 1 - ε) (v r) i ≤
        2 * energy ((k : ℝ) - 1 - ε) (fun j => r ^ ((j.1 : ℝ) - δ) * modeP F j r) i +
        4 * ((r ^ (-δ)) ^ 2 * energy ((k : ℝ) - ε) (u r) i) := by
    intro i
    have hv_id := mode_v_identity hδ hsol i hr
    have hsq : (r ^ (-δ + 1) * v r i) ^ 2 ≤
        2 * (r ^ ((i.1 : ℝ) - δ) * modeP F i r) ^ 2 +
        2 * (((i.1 : ℝ) + 1) ^ 2 * (r ^ (-δ) * u r i) ^ 2) := by
      rw [hv_id]
      have h1 : (r ^ ((i.1 : ℝ) - δ) * modeP F i r - ((i.1 : ℝ) + 1) * (r ^ (-δ) * u r i)) ^ 2 ≤
          2 * (r ^ ((i.1 : ℝ) - δ) * modeP F i r) ^ 2 +
          2 * (((i.1 : ℝ) + 1) * (r ^ (-δ) * u r i)) ^ 2 := by
        nlinarith [sq_nonneg (r ^ ((i.1 : ℝ) - δ) * modeP F i r +
          ((i.1 : ℝ) + 1) * (r ^ (-δ) * u r i))]
      have h2 : (((i.1 : ℝ) + 1) * (r ^ (-δ) * u r i)) ^ 2 =
          ((i.1 : ℝ) + 1) ^ 2 * (r ^ (-δ) * u r i) ^ 2 := mul_pow _ _ _
      linarith only [h1, h2]
    have hp_nn : 0 ≤ (1 + eigen i) ^ ((k : ℝ) - 1 - ε) :=
      Real.rpow_nonneg (one_add_eigen_pos i).le _
    have hmul := mul_le_mul_of_nonneg_left hsq hp_nn
    have hlhs : (1 + eigen i) ^ ((k : ℝ) - 1 - ε) * (r ^ (-δ + 1) * v r i) ^ 2 =
        (r ^ (-δ + 1)) ^ 2 * energy ((k : ℝ) - 1 - ε) (v r) i := by
      unfold energy; rw [mul_pow]; ring
    have h2 : (1 + eigen i) ^ ((k : ℝ) - 1 - ε) * (2 * (((i.1 : ℝ) + 1) ^ 2 * (r ^ (-δ) * u r i) ^ 2)) ≤
        4 * ((r ^ (-δ)) ^ 2 * energy ((k : ℝ) - ε) (u r) i) := by
      have hsucc := succ_sq_le_two_one_add_eigen i
      have hpow : (1 + eigen i) ^ ((k : ℝ) - 1 - ε) * (1 + eigen i) =
          (1 + eigen i) ^ ((k : ℝ) - ε) := by
        have h1 : (1 + eigen i) ^ ((k : ℝ) - 1 - ε) * (1 + eigen i) ^ (1 : ℝ) =
            (1 + eigen i) ^ ((k : ℝ) - ε) := by
          rw [← Real.rpow_add (one_add_eigen_pos i)]; congr 1; ring
        rwa [Real.rpow_one] at h1
      unfold energy; rw [mul_pow]
      have hstep : (1 + eigen i) ^ ((k : ℝ) - 1 - ε) * (2 * ((i.1 : ℝ) + 1) ^ 2) ≤
          4 * (1 + eigen i) ^ ((k : ℝ) - ε) := by nlinarith only [hsucc, hpow, hp_nn]
      have hmul2 := mul_le_mul_of_nonneg_right hstep (mul_nonneg (sq_nonneg (r ^ (-δ))) (sq_nonneg (u r i)))
      linarith only [hmul2]
    have h1 : (1 + eigen i) ^ ((k : ℝ) - 1 - ε) * (2 * (r ^ ((i.1 : ℝ) - δ) * modeP F i r) ^ 2) =
        2 * energy ((k : ℝ) - 1 - ε) (fun j => r ^ ((j.1 : ℝ) - δ) * modeP F j r) i := by
      unfold energy; ring
    linarith
  have hsum_v_dom : Summable (fun i =>
      2 * energy ((k : ℝ) - 1 - ε) (fun j => r ^ ((j.1 : ℝ) - δ) * modeP F j r) i +
      4 * ((r ^ (-δ)) ^ 2 * energy ((k : ℝ) - ε) (u r) i)) :=
    (hsob_P.mul_left 2).add ((hsob_u.mul_left _).mul_left 4)
  have hr_v1 : 1 ≤ r ^ (-δ + 1) := Real.one_le_rpow hr (by linarith [hδ.2])
  have hsob_v : sob ((k : ℝ) - 1 - ε) (v r) := by
    refine hsum_v_dom.of_nonneg_of_le (energy_nonneg _ _) fun i => ?_
    have h1 : 1 ≤ (r ^ (-δ + 1)) ^ 2 := by nlinarith
    nlinarith [hmode_v i, energy_nonneg ((k : ℝ) - 1 - ε) (v r) i]
  have hbd_v : r ^ (-δ + 1) * sobNorm ((k : ℝ) - 1 - ε) (v r) ≤ C_v * R := by
    have htsum : (r ^ (-δ + 1)) ^ 2 * sq ((k : ℝ) - 1 - ε) (v r) ≤
        2 * (C_P * M ^ 2) + 4 * (C_u * R) ^ 2 := by
      have h1 := (hsob_v.mul_left ((r ^ (-δ + 1)) ^ 2)).tsum_le_tsum hmode_v hsum_v_dom
      rw [(hsob_P.mul_left 2).tsum_add ((hsob_u.mul_left _).mul_left 4),
        tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left] at h1
      have hu2 : (r ^ (-δ)) ^ 2 * sq ((k : ℝ) - ε) (u r) ≤ (C_u * R) ^ 2 := by
        have := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hr0.le _) (sobNorm_nonneg _ _)) hbd_u 2
        rwa [mul_pow, sobNorm_sq] at this
      have h1' : (r ^ (-δ + 1)) ^ 2 * sq ((k : ℝ) - 1 - ε) (v r) ≤
          2 * sq ((k : ℝ) - 1 - ε) (fun j => r ^ ((j.1 : ℝ) - δ) * modeP F j r) +
          4 * ((r ^ (-δ)) ^ 2 * sq ((k : ℝ) - ε) (u r)) := h1
      linarith only [h1', hbd_P, hu2]
    have hM_le_R : M ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hM0 (by linarith [sobNorm_nonneg (k : ℝ) g]) 2
    have hsq_v : (r ^ (-δ + 1) * sobNorm ((k : ℝ) - 1 - ε) (v r)) ^ 2 ≤ (C_v * R) ^ 2 := by
      rw [mul_pow, sobNorm_sq, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [htsum, hM_le_R, hCP0, sq_nonneg C_u, sq_nonneg R]
    have hrt := Real.sqrt_le_sqrt hsq_v
    rwa [Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hr0.le _) (sobNorm_nonneg _ _)),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hR0)] at hrt
  -- Bound secondDeriv u v F
  have hmode_w : ∀ i : Mode,
      (r ^ (-δ + 2)) ^ 2 * energy ((k : ℝ) - 2 - ε) (secondDeriv u v F r) i ≤
        3 * ((r ^ (-δ + 2)) ^ 2 * energy ((k : ℝ) - 2) (F r) i) +
        12 * ((r ^ (-δ + 1)) ^ 2 * energy ((k : ℝ) - 1 - ε) (v r) i) +
        3 * ((r ^ (-δ)) ^ 2 * energy ((k : ℝ) - ε) (u r) i) := by
    intro i
    have hw_eq : r ^ (-δ + 2) * secondDeriv u v F r i =
        r ^ (-δ + 2) * F r i - 2 * (r ^ (-δ + 1) * v r i) + eigen i * (r ^ (-δ) * u r i) := by
      unfold secondDeriv
      have h1 : r ^ (-δ + 2) * (2 / r) = 2 * r ^ (-δ + 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one r]
        calc r ^ (-δ + 2) * (2 * r ^ (-1 : ℝ)) = 2 * (r ^ (-δ + 2) * r ^ (-1 : ℝ)) := by ring
          _ = 2 * r ^ (-δ + 1) := by rw [← Real.rpow_add hr0]; congr 2; ring
      have h2 : r ^ (-δ + 2) * (eigen i / r ^ 2) = eigen i * r ^ (-δ) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr0.le]
        calc r ^ (-δ + 2) * (eigen i * r ^ (-(2 : ℕ) : ℝ))
            = eigen i * (r ^ (-δ + 2) * r ^ (-(2 : ℕ) : ℝ)) := by ring
          _ = eigen i * r ^ (-δ) := by
              rw [← Real.rpow_add hr0]
              congr 2; norm_num
      calc r ^ (-δ + 2) * (F r i - 2 / r * v r i + eigen i / r ^ 2 * u r i)
          = r ^ (-δ + 2) * F r i - (r ^ (-δ + 2) * (2 / r)) * v r i +
            (r ^ (-δ + 2) * (eigen i / r ^ 2)) * u r i := by ring
        _ = r ^ (-δ + 2) * F r i - 2 * (r ^ (-δ + 1) * v r i) + eigen i * (r ^ (-δ) * u r i) := by
            rw [h1, h2]; ring
    have hsq : (r ^ (-δ + 2) * secondDeriv u v F r i) ^ 2 ≤
        3 * (r ^ (-δ + 2) * F r i) ^ 2 +
        12 * (r ^ (-δ + 1) * v r i) ^ 2 +
        3 * (eigen i ^ 2 * (r ^ (-δ) * u r i) ^ 2) := by
      rw [hw_eq]
      set A := r ^ (-δ + 2) * F r i
      set B := 2 * (r ^ (-δ + 1) * v r i)
      set C' := eigen i * (r ^ (-δ) * u r i)
      have h3 : (A - B + C') ^ 2 ≤ 3 * A ^ 2 + 3 * B ^ 2 + 3 * C' ^ 2 := by
        nlinarith [sq_nonneg (A + B), sq_nonneg (B + C'), sq_nonneg (A - C')]
      have hB : 3 * B ^ 2 = 12 * (r ^ (-δ + 1) * v r i) ^ 2 := by simp only [B]; ring
      have hC : 3 * C' ^ 2 = 3 * (eigen i ^ 2 * (r ^ (-δ) * u r i) ^ 2) := by simp only [C']; ring
      linarith
    have hp_nn : 0 ≤ (1 + eigen i) ^ ((k : ℝ) - 2 - ε) :=
      Real.rpow_nonneg (one_add_eigen_pos i).le _
    have hmul := mul_le_mul_of_nonneg_left hsq hp_nn
    have hlhs : (1 + eigen i) ^ ((k : ℝ) - 2 - ε) * (r ^ (-δ + 2) * secondDeriv u v F r i) ^ 2 =
        (r ^ (-δ + 2)) ^ 2 * energy ((k : ℝ) - 2 - ε) (secondDeriv u v F r) i := by
      unfold energy; rw [mul_pow]; ring
    have h1 : (1 + eigen i) ^ ((k : ℝ) - 2 - ε) * (3 * (r ^ (-δ + 2) * F r i) ^ 2) ≤
        3 * ((r ^ (-δ + 2)) ^ 2 * energy ((k : ℝ) - 2) (F r) i) := by
      have hm := energy_mono (show (k : ℝ) - 2 - ε ≤ (k : ℝ) - 2 by linarith) (F r) i
      unfold energy at hm ⊢; rw [mul_pow]
      nlinarith [sq_nonneg (r ^ (-δ + 2))]
    have h2 : (1 + eigen i) ^ ((k : ℝ) - 2 - ε) * (12 * (r ^ (-δ + 1) * v r i) ^ 2) ≤
        12 * ((r ^ (-δ + 1)) ^ 2 * energy ((k : ℝ) - 1 - ε) (v r) i) := by
      have hm := energy_mono (show (k : ℝ) - 2 - ε ≤ (k : ℝ) - 1 - ε by linarith) (v r) i
      unfold energy at hm ⊢; rw [mul_pow]
      nlinarith [sq_nonneg (r ^ (-δ + 1))]
    have h3 : (1 + eigen i) ^ ((k : ℝ) - 2 - ε) * (3 * (eigen i ^ 2 * (r ^ (-δ) * u r i) ^ 2)) ≤
        3 * ((r ^ (-δ)) ^ 2 * energy ((k : ℝ) - ε) (u r) i) := by
      have he2 : eigen i ^ 2 ≤ (1 + eigen i) ^ 2 := by nlinarith [eigen_nonneg i]
      have hpow : (1 + eigen i) ^ ((k : ℝ) - 2 - ε) * (1 + eigen i) ^ 2 =
          (1 + eigen i) ^ ((k : ℝ) - ε) := by
        rw [← Real.rpow_natCast (1 + eigen i) 2, ← Real.rpow_add (one_add_eigen_pos i)]
        congr 1; norm_num; ring
      unfold energy; rw [mul_pow]
      have hstep : (1 + eigen i) ^ ((k : ℝ) - 2 - ε) * eigen i ^ 2 ≤
          (1 + eigen i) ^ ((k : ℝ) - ε) := by
        rw [← hpow]; exact mul_le_mul_of_nonneg_left he2 hp_nn
      have hmul3 := mul_le_mul_of_nonneg_right hstep (mul_nonneg (sq_nonneg (r ^ (-δ))) (sq_nonneg (u r i)))
      linarith only [hmul3]
    linarith only [hmul, hlhs, h1, h2, h3]
  have hsum_w_dom : Summable (fun i =>
      3 * ((r ^ (-δ + 2)) ^ 2 * energy ((k : ℝ) - 2) (F r) i) +
      12 * ((r ^ (-δ + 1)) ^ 2 * energy ((k : ℝ) - 1 - ε) (v r) i) +
      3 * ((r ^ (-δ)) ^ 2 * energy ((k : ℝ) - ε) (u r) i)) :=
    ((((hF.1 r hr).mul_left _).mul_left 3).add (((hsob_v.mul_left _).mul_left 12))).add
      (((hsob_u.mul_left _).mul_left 3))
  have hr_w1 : 1 ≤ r ^ (-δ + 2) := Real.one_le_rpow hr (by linarith [hδ.2])
  have hsob_w : sob ((k : ℝ) - 2 - ε) (secondDeriv u v F r) := by
    refine hsum_w_dom.of_nonneg_of_le (energy_nonneg _ _) fun i => ?_
    have h1 : 1 ≤ (r ^ (-δ + 2)) ^ 2 := by nlinarith
    nlinarith [hmode_w i, energy_nonneg ((k : ℝ) - 2 - ε) (secondDeriv u v F r) i]
  have hbd_w : r ^ (-δ + 2) * sobNorm ((k : ℝ) - 2 - ε) (secondDeriv u v F r) ≤ C_w * R := by
    have htsum : (r ^ (-δ + 2)) ^ 2 * sq ((k : ℝ) - 2 - ε) (secondDeriv u v F r) ≤
        3 * M ^ 2 + 12 * (C_v * R) ^ 2 + 3 * (C_u * R) ^ 2 := by
      have h1 := (hsob_w.mul_left ((r ^ (-δ + 2)) ^ 2)).tsum_le_tsum hmode_w hsum_w_dom
      have hsF := ((hF.1 r hr).mul_left ((r ^ (-δ + 2)) ^ 2)).mul_left 3
      have hsv := (hsob_v.mul_left ((r ^ (-δ + 1)) ^ 2)).mul_left 12
      have hsu := (hsob_u.mul_left ((r ^ (-δ)) ^ 2)).mul_left 3
      rw [(hsF.add hsv).tsum_add hsu, hsF.tsum_add hsv,
        tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
        tsum_mul_left, tsum_mul_left] at h1
      have hF2 : (r ^ (-δ + 2)) ^ 2 * sq ((k : ℝ) - 2) (F r) ≤ M ^ 2 := by
        have h2 := le_contNorm hF hr
        rw [show -(δ - 2) = -δ + 2 by ring] at h2
        have h3 := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hr0.le _) (sobNorm_nonneg _ _)) h2 2
        rwa [mul_pow, sobNorm_sq] at h3
      have hu2 : (r ^ (-δ)) ^ 2 * sq ((k : ℝ) - ε) (u r) ≤ (C_u * R) ^ 2 := by
        have := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hr0.le _) (sobNorm_nonneg _ _)) hbd_u 2
        rwa [mul_pow, sobNorm_sq] at this
      have hv2 : (r ^ (-δ + 1)) ^ 2 * sq ((k : ℝ) - 1 - ε) (v r) ≤ (C_v * R) ^ 2 := by
        have := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hr0.le _) (sobNorm_nonneg _ _)) hbd_v 2
        rwa [mul_pow, sobNorm_sq] at this
      have h1' : (r ^ (-δ + 2)) ^ 2 * sq ((k : ℝ) - 2 - ε) (secondDeriv u v F r) ≤
          3 * ((r ^ (-δ + 2)) ^ 2 * sq ((k : ℝ) - 2) (F r)) +
          12 * ((r ^ (-δ + 1)) ^ 2 * sq ((k : ℝ) - 1 - ε) (v r)) +
          3 * ((r ^ (-δ)) ^ 2 * sq ((k : ℝ) - ε) (u r)) := h1
      linarith only [h1', hF2, hv2, hu2]
    have hM_le_R : M ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hM0 (by linarith [sobNorm_nonneg (k : ℝ) g]) 2
    have hsq_w : (r ^ (-δ + 2) * sobNorm ((k : ℝ) - 2 - ε) (secondDeriv u v F r)) ^ 2 ≤
        (C_w * R) ^ 2 := by
      rw [mul_pow, sobNorm_sq, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [htsum, hM_le_R, sq_nonneg C_v, sq_nonneg C_u, sq_nonneg R]
    have hrt := Real.sqrt_le_sqrt hsq_w
    rwa [Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hr0.le _) (sobNorm_nonneg _ _)),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hR0)] at hrt
  exact ⟨hsob_u, hsob_v, hsob_w, hbd_u, hbd_v, hbd_w⟩

lemma part3_main (k : ℕ) (hk : 2 ≤ k) (δ : ℝ) (hδ : δ ∈ Ioo (-1 : ℝ) 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v w F : FieldR) (g : Slice),
      IsSolution k δ u v w F g →
      contMem (δ - 2) ((k : ℝ) - 2) F →
      (∀ i, ∀ r ∈ Ioi (1 : ℝ), HasDerivAt (fun t => v t i) (secondDeriv u v F r i) r) ∧
      contMem δ ((k : ℝ) - ε) u ∧
      contMem (δ - 1) ((k : ℝ) - 1 - ε) v ∧
      contMem (δ - 2) ((k : ℝ) - 2 - ε) (secondDeriv u v F) ∧
      ∀ r ∈ Ici (1 : ℝ), ∀ s ∈ Ici (1 : ℝ), ∀ t ∈ Ici (1 : ℝ),
        r ^ (-δ) * sobNorm ((k : ℝ) - ε) (u r) +
          s ^ (-δ + 1) * sobNorm ((k : ℝ) - 1 - ε) (v s) +
          t ^ (-δ + 2) * sobNorm ((k : ℝ) - 2 - ε) (secondDeriv u v F t) ≤
          C * (contNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g) := by
  set ε₀ : ℝ := min ε (1 / 2)
  have hε₀0 : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀1 : ε₀ ≤ 1 / 2 := min_le_right _ _
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  obtain ⟨C_u, C_v, C_w, hCu0, hCv0, hCw0, hbd⟩ := part3_uniform_small (k := k) hδ hε₀0 hε₀1
  obtain ⟨C_u', C_v', C_w', hCu'0, hCv'0, hCw'0, hbd'⟩ :=
    part3_uniform_small (k := k) hδ (by positivity : 0 < ε₀ / 2) (by linarith)
  refine ⟨C_u + C_v + C_w, by positivity, ?_⟩
  intro u v w F g hsol hF
  set R : ℝ := contNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g
  have hR0 : 0 ≤ R := add_nonneg (contNorm_nonneg hF) (sobNorm_nonneg _ _)
  have hderiv : ∀ i, ∀ r ∈ Ioi (1 : ℝ), HasDerivAt (fun t => v t i) (secondDeriv u v F r i) r :=
    fun i => (secondDeriv_hasDerivAt hsol hF i).2
  have hcont_u0 : contMem δ ((k : ℝ) - ε₀) u := by
    refine contMem_of_higher_bound (γ := ε₀ / 2) (by positivity)
      (fun i => (mode_u_v_continuousOn hsol i).1)
      ⟨(C_u' * R) ^ 2, fun r hr => ?_⟩
      ⟨C_u * R, fun r hr => (hbd u v w F g hsol hF r hr).2.2.2.1⟩
    have h1 := hbd' u v w F g hsol hF r hr
    have heq : (k : ℝ) - ε₀ + ε₀ / 2 = (k : ℝ) - ε₀ / 2 := by ring
    rw [heq]
    refine ⟨h1.1, ?_⟩
    have hr1 : 1 ≤ r ^ (-δ) := Real.one_le_rpow hr (by linarith [hδ.2])
    have h2 : sobNorm ((k : ℝ) - ε₀ / 2) (u r) ≤ C_u' * R :=
      (le_mul_of_one_le_left (sobNorm_nonneg _ _) hr1).trans h1.2.2.2.1
    have h3 := pow_le_pow_left₀ (sobNorm_nonneg _ _) h2 2
    rwa [sobNorm_sq] at h3
  have hcont_v0 : contMem (δ - 1) ((k : ℝ) - 1 - ε₀) v := by
    refine contMem_of_higher_bound (γ := ε₀ / 2) (by positivity)
      (fun i => (mode_u_v_continuousOn hsol i).2)
      ⟨(C_v' * R) ^ 2, fun r hr => ?_⟩
      ⟨C_v * R, fun r hr => by
        simpa [show -(δ - 1) = -δ + 1 by ring] using (hbd u v w F g hsol hF r hr).2.2.2.2.1⟩
    have h1 := hbd' u v w F g hsol hF r hr
    have heq : (k : ℝ) - 1 - ε₀ + ε₀ / 2 = (k : ℝ) - 1 - ε₀ / 2 := by ring
    rw [heq]
    refine ⟨h1.2.1, ?_⟩
    have hr1 : 1 ≤ r ^ (-δ + 1) := Real.one_le_rpow hr (by linarith [hδ.2])
    have h2 : sobNorm ((k : ℝ) - 1 - ε₀ / 2) (v r) ≤ C_v' * R :=
      (le_mul_of_one_le_left (sobNorm_nonneg _ _) hr1).trans h1.2.2.2.2.1
    have h3 := pow_le_pow_left₀ (sobNorm_nonneg _ _) h2 2
    rwa [sobNorm_sq] at h3
  have hcont_w0 : contMem (δ - 2) ((k : ℝ) - 2 - ε₀) (secondDeriv u v F) := by
    refine contMem_of_higher_bound (γ := ε₀ / 2) (by positivity)
      (fun i => (secondDeriv_hasDerivAt hsol hF i).1)
      ⟨(C_w' * R) ^ 2, fun r hr => ?_⟩
      ⟨C_w * R, fun r hr => by
        simpa [show -(δ - 2) = -δ + 2 by ring] using (hbd u v w F g hsol hF r hr).2.2.2.2.2⟩
    have h1 := hbd' u v w F g hsol hF r hr
    have heq : (k : ℝ) - 2 - ε₀ + ε₀ / 2 = (k : ℝ) - 2 - ε₀ / 2 := by ring
    rw [heq]
    refine ⟨h1.2.2.1, ?_⟩
    have hr1 : 1 ≤ r ^ (-δ + 2) := Real.one_le_rpow hr (by linarith [hδ.2])
    have h2 : sobNorm ((k : ℝ) - 2 - ε₀ / 2) (secondDeriv u v F r) ≤ C_w' * R :=
      (le_mul_of_one_le_left (sobNorm_nonneg _ _) hr1).trans h1.2.2.2.2.2
    have h3 := pow_le_pow_left₀ (sobNorm_nonneg _ _) h2 2
    rwa [sobNorm_sq] at h3
  refine ⟨hderiv, contMem_mono (by linarith) hcont_u0, contMem_mono (by linarith) hcont_v0,
    contMem_mono (by linarith) hcont_w0, ?_⟩
  intro r hr s hs t ht
  have hu := hbd u v w F g hsol hF r hr
  have hv := hbd u v w F g hsol hF s hs
  have hw := hbd u v w F g hsol hF t ht
  have hu_le : r ^ (-δ) * sobNorm ((k : ℝ) - ε) (u r) ≤ C_u * R :=
    (mul_le_mul_of_nonneg_left (sobNorm_mono (by linarith) hu.1)
      (Real.rpow_nonneg (le_trans zero_le_one hr) _)).trans hu.2.2.2.1
  have hv_le : s ^ (-δ + 1) * sobNorm ((k : ℝ) - 1 - ε) (v s) ≤ C_v * R :=
    (mul_le_mul_of_nonneg_left (sobNorm_mono (by linarith) hv.2.1)
      (Real.rpow_nonneg (le_trans zero_le_one hs) _)).trans hv.2.2.2.2.1
  have hw_le : t ^ (-δ + 2) * sobNorm ((k : ℝ) - 2 - ε) (secondDeriv u v F t) ≤ C_w * R :=
    (mul_le_mul_of_nonneg_left (sobNorm_mono (by linarith) hw.2.2.1)
      (Real.rpow_nonneg (le_trans zero_le_one ht) _)).trans hw.2.2.2.2.2
  linarith
/-! Section 5: Explicit mode builder and sharpness counterexamples (Parts 2 & 4) -/

def tent (a b x : ℝ) : ℝ :=
  max (1 - |x - (a + b) / 2| / ((b - a) / 2)) 0

lemma tent_continuous (a b : ℝ) : Continuous (tent a b) := by
  unfold tent; fun_prop

lemma tent_nonneg (a b x : ℝ) : 0 ≤ tent a b x :=
  le_max_right _ _

lemma tent_le_one {a b : ℝ} (hab : a < b) (x : ℝ) : tent a b x ≤ 1 := by
  unfold tent
  refine max_le ?_ zero_le_one
  have h : 0 ≤ |x - (a + b) / 2| / ((b - a) / 2) := div_nonneg (abs_nonneg _) (by linarith)
  linarith

lemma tent_eq_zero_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : tent a b x = 0 := by
  unfold tent
  apply max_eq_right
  have hba : 0 < (b - a) / 2 := by linarith
  have h1 : (b - a) / 2 ≤ |x - (a + b) / 2| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have h2 : 1 ≤ |x - (a + b) / 2| / ((b - a) / 2) := (one_le_div hba).mpr h1
  linarith

lemma tent_eq_zero_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : tent a b x = 0 := by
  unfold tent
  apply max_eq_right
  have hba : 0 < (b - a) / 2 := by linarith
  have h1 : (b - a) / 2 ≤ |x - (a + b) / 2| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have h2 : 1 ≤ |x - (a + b) / 2| / ((b - a) / 2) := (one_le_div hba).mpr h1
  linarith

lemma tent_ge_half {a b x : ℝ} (hab : a < b)
    (hx1 : (3 * a + b) / 4 ≤ x) (hx2 : x ≤ (a + 3 * b) / 4) :
    (1 / 2 : ℝ) ≤ tent a b x := by
  unfold tent
  refine le_trans ?_ (le_max_left _ _)
  have hba : 0 < (b - a) / 2 := by linarith
  have habs : |x - (a + b) / 2| ≤ (b - a) / 4 := by
    rw [abs_le]; constructor <;> linarith
  have hdiv : |x - (a + b) / 2| / ((b - a) / 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hba zero_lt_two]; linarith
  linarith

def dyA (j : ℕ) : ℝ := 2 + ((2 : ℝ) ^ j)⁻¹
def dyB (j : ℕ) : ℝ := 2 + 2 * ((2 : ℝ) ^ j)⁻¹

lemma dyA_lt_dyB (j : ℕ) : dyA j < dyB j := by
  unfold dyA dyB
  have h : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
  linarith

lemma two_lt_dyA (j : ℕ) : 2 < dyA j := by
  unfold dyA
  have h : (0 : ℝ) < ((2 : ℝ) ^ j)⁻¹ := by positivity
  linarith

lemma dyB_le_three {j : ℕ} (hj : 1 ≤ j) : dyB j ≤ 3 := by
  unfold dyB
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two hj
    simpa using h1
  have hinv : ((2 : ℝ) ^ j)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hpow
  linarith

lemma dy_disjoint {j₁ j₂ : ℕ} (hlt : j₁ < j₂) : dyB j₂ ≤ dyA j₁ := by
  unfold dyA dyB
  have hle : j₁ + 1 ≤ j₂ := hlt
  have hpow : (2 : ℝ) ^ (j₁ + 1) ≤ (2 : ℝ) ^ j₂ := pow_le_pow_right₀ one_le_two hle
  rw [pow_succ] at hpow
  have hinv : 2 * ((2 : ℝ) ^ j₂)⁻¹ ≤ ((2 : ℝ) ^ j₁)⁻¹ := by
    rw [mul_inv_le_iff₀ (by positivity)]
    have h1 : (2 : ℝ) * (2 : ℝ) ^ j₁ ≤ (2 : ℝ) ^ j₂ := by linarith
    calc (2 : ℝ) = (2 * (2 : ℝ) ^ j₁) * ((2 : ℝ) ^ j₁)⁻¹ := by
            field_simp [show (2 : ℝ) ^ j₁ ≠ 0 by positivity]
      _ ≤ (2 : ℝ) ^ j₂ * ((2 : ℝ) ^ j₁)⁻¹ := by
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((2 : ℝ) ^ j₁)⁻¹ * (2 : ℝ) ^ j₂ := by ring
  linarith

lemma dy_tent_disjoint {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) (x : ℝ) :
    tent (dyA j₁) (dyB j₁) x = 0 ∨ tent (dyA j₂) (dyB j₂) x = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases le_or_gt x (dyA j₁) with hx | hx
    · exact Or.inl (tent_eq_zero_of_le (dyA_lt_dyB j₁) hx)
    · exact Or.inr (tent_eq_zero_of_ge (dyA_lt_dyB j₂) ((dy_disjoint hlt).trans hx.le))
  · rcases le_or_gt x (dyA j₂) with hx | hx
    · exact Or.inr (tent_eq_zero_of_le (dyA_lt_dyB j₂) hx)
    · exact Or.inl (tent_eq_zero_of_ge (dyA_lt_dyB j₁) ((dy_disjoint hgt).trans hx.le))

def modePf (l : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ ρ in (1 : ℝ)..r, ρ ^ (1 - (l : ℝ)) * f ρ) -
    (∫ ρ in (1 : ℝ)..(4 : ℝ), ρ ^ (1 - (l : ℝ)) * f ρ)

def modeUf (l : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ (-(l : ℝ) - 1) * ∫ σ in (1 : ℝ)..r, σ ^ (2 * (l : ℝ)) * modePf l f σ

def modeVf (l : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ ((l : ℝ) - 1) * modePf l f r - ((l : ℝ) + 1) * r ^ (-1 : ℝ) * modeUf l f r

def modeWf (l : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  f r - (2 / r) * modeVf l f r + ((l : ℝ) * ((l : ℝ) + 1) / r ^ 2) * modeUf l f r

lemma modePf_hasDerivAt (l : ℕ) {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (modePf l f) (r ^ (1 - (l : ℝ)) * f r) r := by
  have hcont : ContinuousOn (fun ρ : ℝ => ρ ^ (1 - (l : ℝ)) * f ρ) (Ioi 0) :=
    (continuousOn_id.rpow_const fun x hx => Or.inl (mem_Ioi.mp hx).ne').mul hf.continuousOn
  have hint : IntervalIntegrable (fun ρ : ℝ => ρ ^ (1 - (l : ℝ)) * f ρ) volume 1 r := by
    apply ContinuousOn.intervalIntegrable
    refine hcont.mono fun x hx => ?_
    rw [mem_uIcc] at hx
    rcases hx with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact lt_of_lt_of_le zero_lt_one h1
    · exact lt_of_lt_of_le hr h2
  have hsm : StronglyMeasurableAtFilter (fun ρ : ℝ => ρ ^ (1 - (l : ℝ)) * f ρ) (𝓝 r) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hcont r hr
  have h1 := intervalIntegral.integral_hasDerivAt_right hint hsm
    (hcont.continuousAt (Ioi_mem_nhds hr))
  exact h1.sub_const (∫ ρ in (1 : ℝ)..(4 : ℝ), ρ ^ (1 - (l : ℝ)) * f ρ)

lemma modePf_continuousOn (l : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (modePf l f) (Ioi 0) := fun r hr =>
  (modePf_hasDerivAt l hf hr).continuousAt.continuousWithinAt

lemma modeUf_hasDerivAt (l : ℕ) {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (modeUf l f) (modeVf l f r) r := by
  have hcontP : ContinuousOn (fun σ : ℝ => σ ^ (2 * (l : ℝ)) * modePf l f σ) (Ioi 0) :=
    (continuousOn_id.rpow_const fun x hx => Or.inl (mem_Ioi.mp hx).ne').mul
      (modePf_continuousOn l hf)
  have hint : IntervalIntegrable (fun σ : ℝ => σ ^ (2 * (l : ℝ)) * modePf l f σ) volume 1 r := by
    apply ContinuousOn.intervalIntegrable
    refine hcontP.mono fun x hx => ?_
    rw [mem_uIcc] at hx
    rcases hx with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact lt_of_lt_of_le zero_lt_one h1
    · exact lt_of_lt_of_le hr h2
  have hsm : StronglyMeasurableAtFilter (fun σ : ℝ => σ ^ (2 * (l : ℝ)) * modePf l f σ) (𝓝 r) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hcontP r hr
  have hI := intervalIntegral.integral_hasDerivAt_right hint hsm
    (hcontP.continuousAt (Ioi_mem_nhds hr))
  have hpow := Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := -(l : ℝ) - 1)
  have hmul := hpow.mul hI
  refine hmul.congr_deriv ?_
  unfold modeVf modeUf
  have h1 : r ^ (-(l : ℝ) - 1) * r ^ (2 * (l : ℝ)) = r ^ ((l : ℝ) - 1) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have h2 : r ^ (-(l : ℝ) - 1 - 1) = r ^ (-1 : ℝ) * r ^ (-(l : ℝ) - 1) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  rw [h2]
  calc (-(l : ℝ) - 1) * (r ^ (-1 : ℝ) * r ^ (-(l : ℝ) - 1)) *
          (∫ σ in (1 : ℝ)..r, σ ^ (2 * (l : ℝ)) * modePf l f σ) +
        r ^ (-(l : ℝ) - 1) * (r ^ (2 * (l : ℝ)) * modePf l f r)
      = (r ^ (-(l : ℝ) - 1) * r ^ (2 * (l : ℝ))) * modePf l f r -
        ((l : ℝ) + 1) * r ^ (-1 : ℝ) *
          (r ^ (-(l : ℝ) - 1) * ∫ σ in (1 : ℝ)..r, σ ^ (2 * (l : ℝ)) * modePf l f σ) := by ring
    _ = r ^ ((l : ℝ) - 1) * modePf l f r -
        ((l : ℝ) + 1) * r ^ (-1 : ℝ) *
          (r ^ (-(l : ℝ) - 1) * ∫ σ in (1 : ℝ)..r, σ ^ (2 * (l : ℝ)) * modePf l f σ) := by rw [h1]

lemma modeVf_hasDerivAt (l : ℕ) {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (modeVf l f) (modeWf l f r) r := by
  have hP := modePf_hasDerivAt l hf hr
  have hU := modeUf_hasDerivAt l hf hr
  have hp1 := Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := (l : ℝ) - 1)
  have hp2 := Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := (-1 : ℝ))
  have h1 := hp1.mul hP
  have h2 := (hp2.const_mul ((l : ℝ) + 1)).mul hU
  have hdiff := h1.sub h2
  refine hdiff.congr_deriv ?_
  unfold modeWf
  have hrP : r ^ ((l : ℝ) - 1) * modePf l f r =
      modeVf l f r + ((l : ℝ) + 1) * r ^ (-1 : ℝ) * modeUf l f r := by
    unfold modeVf; ring
  have hpow1 : r ^ ((l : ℝ) - 1) * r ^ (1 - (l : ℝ)) = 1 := by
    rw [← Real.rpow_add hr, show (l : ℝ) - 1 + (1 - (l : ℝ)) = 0 by ring, Real.rpow_zero]
  have hpow2 : r ^ ((l : ℝ) - 1 - 1) = r ^ (-1 : ℝ) * r ^ ((l : ℝ) - 1) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have hpow3 : r ^ (-1 : ℝ) = r⁻¹ := Real.rpow_neg_one r
  have hpow4 : r ^ ((-1 : ℝ) - 1) = (r ^ 2)⁻¹ := by
    rw [show (-1 : ℝ) - 1 = -(2 : ℕ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
  have hmul1 : r ^ ((l : ℝ) - 1) * (r ^ (1 - (l : ℝ)) * f r) = f r := by
    rw [← mul_assoc, hpow1, one_mul]
  rw [hpow2, hpow4, hmul1]
  have hre : ((l : ℝ) - 1) * (r ^ (-1 : ℝ) * r ^ ((l : ℝ) - 1)) * modePf l f r =
      ((l : ℝ) - 1) * r ^ (-1 : ℝ) * (r ^ ((l : ℝ) - 1) * modePf l f r) := by ring
  rw [hre, hrP, hpow3]
  field_simp [hr.ne']
  ring

lemma modePf_eq_zero_of_ge_four (l : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : ∀ x, 3 ≤ x → f x = 0) {r : ℝ} (hr : 4 ≤ r) :
    modePf l f r = 0 := by
  unfold modePf
  have hcont : ContinuousOn (fun ρ : ℝ => ρ ^ (1 - (l : ℝ)) * f ρ) (Ioi 0) :=
    (continuousOn_id.rpow_const fun x hx => Or.inl (mem_Ioi.mp hx).ne').mul hf.continuousOn
  have h1 : IntervalIntegrable (fun ρ : ℝ => ρ ^ (1 - (l : ℝ)) * f ρ) volume 1 4 :=
    (hcont.mono fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx; exact mem_Ioi.mpr (by linarith [hx.1])).intervalIntegrable
  have h2 : IntervalIntegrable (fun ρ : ℝ => ρ ^ (1 - (l : ℝ)) * f ρ) volume 4 r :=
    (hcont.mono fun x hx => by
      rw [uIcc_of_le hr] at hx; exact mem_Ioi.mpr (by linarith [hx.1])).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
  rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun x hx => by
    rw [uIcc_of_le hr] at hx; simp [hsupp x (by linarith [hx.1])]), intervalIntegral.integral_zero]

lemma modeUf_of_ge_four (l : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : ∀ x, 3 ≤ x → f x = 0) {r : ℝ} (hr : 4 ≤ r) :
    modeUf l f r =
      (∫ σ in (1 : ℝ)..(4 : ℝ), σ ^ (2 * (l : ℝ)) * modePf l f σ) * r ^ (-(l : ℝ) - 1) := by
  unfold modeUf
  have hcont : ContinuousOn (fun σ : ℝ => σ ^ (2 * (l : ℝ)) * modePf l f σ) (Ioi 0) :=
    (continuousOn_id.rpow_const fun x hx => Or.inl (mem_Ioi.mp hx).ne').mul
      (modePf_continuousOn l hf)
  have h1 : IntervalIntegrable (fun σ : ℝ => σ ^ (2 * (l : ℝ)) * modePf l f σ) volume 1 4 :=
    (hcont.mono fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx; exact mem_Ioi.mpr (by linarith [hx.1])).intervalIntegrable
  have h2 : IntervalIntegrable (fun σ : ℝ => σ ^ (2 * (l : ℝ)) * modePf l f σ) volume 4 r :=
    (hcont.mono fun x hx => by
      rw [uIcc_of_le hr] at hx; exact mem_Ioi.mpr (by linarith [hx.1])).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hz : ∫ σ in (4 : ℝ)..r, σ ^ (2 * (l : ℝ)) * modePf l f σ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun x hx => by
      rw [uIcc_of_le hr] at hx; simp [modePf_eq_zero_of_ge_four l hf hsupp hx.1]),
      intervalIntegral.integral_zero]
  rw [hz, add_zero, mul_comm]

lemma integrableOn_Ici_of_cont_and_tail {h : ℝ → ℝ} {C p : ℝ}
    (hc : ContinuousOn h (Ici (1 : ℝ))) (hp : p < -1)
    (htail : ∀ r, 4 ≤ r → |h r| ≤ C * r ^ p) :
    IntegrableOn h (Ici (1 : ℝ)) := by
  have hunion : Ici (1 : ℝ) = Icc (1 : ℝ) 4 ∪ Ioi (4 : ℝ) := by
    ext x; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
    constructor
    · intro h1; rcases le_or_gt x 4 with hle | hgt
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr hgt
    · rintro (⟨h1, _⟩ | hgt)
      · exact h1
      · linarith
  rw [hunion]
  refine (hc.mono Icc_subset_Ici_self).integrableOn_Icc.union ?_
  have hint_tail : IntegrableOn (fun r : ℝ => C * r ^ p) (Ioi (4 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt hp (by norm_num)).const_mul C
  refine hint_tail.mono' ((hc.mono (fun x hx =>
    mem_Ici.mpr (by linarith [mem_Ioi.mp hx]))).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs]
  exact htail r (le_of_lt hr)

lemma mode_tent_values {j : ℕ} (hj : 5 ≤ j) :
    let l : ℕ := 2 ^ j
    let f : ℝ → ℝ := tent (dyA j) (dyB j)
    (1 / (36 * (l : ℝ) ^ 2) ≤ |modeUf l f 2|) ∧
    (1 / (36 * (l : ℝ)) ≤ |modeVf l f 2|) ∧
    ((1 / 288 : ℝ) ≤ |modeWf l f 2|) := by
  intro l f
  have hl_ge : 32 ≤ l := by
    have h1 : 2 ^ 5 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    norm_num at h1; exact h1
  have hl_r : (32 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_ge
  have hl0 : (0 : ℝ) < (l : ℝ) := by linarith
  have hab : dyA j < dyB j := dyA_lt_dyB j
  have h2A : 2 < dyA j := two_lt_dyA j
  have hB3 : dyB j ≤ 3 := dyB_le_three (by omega)
  have hf_cont : Continuous f := tent_continuous _ _
  have hf_le2 : ∀ x, x ≤ 2 → f x = 0 := fun x hx =>
    tent_eq_zero_of_le hab (by linarith)
  have hf_ge3 : ∀ x, 3 ≤ x → f x = 0 := fun x hx =>
    tent_eq_zero_of_ge hab (by linarith)
  set A : ℝ := ∫ ρ in (1 : ℝ)..(4 : ℝ), ρ ^ (1 - (l : ℝ)) * f ρ
  have hl_inv : ((2 : ℝ) ^ j)⁻¹ = ((l : ℝ))⁻¹ := by simp [l]
  -- Lower bound 2^l * A ≥ 1 / (6 * l)
  have hA_lb : 1 / (6 * (l : ℝ)) ≤ (2 : ℝ) ^ l * A := by
    set c : ℝ := (3 * dyA j + dyB j) / 4
    set d : ℝ := (dyA j + 3 * dyB j) / 4
    have hcd : c < d := by simp only [c, d]; linarith
    have h1c : 1 ≤ c := by simp only [c]; linarith
    have hd4 : d ≤ 4 := by simp only [d]; linarith
    have hlen : d - c = (1 : ℝ) / (2 * (l : ℝ)) := by
      simp only [c, d, dyA, dyB, hl_inv]
      field_simp [hl0.ne']; ring
    have hcont_g : ContinuousOn (fun ρ : ℝ => ρ ^ (1 - (l : ℝ)) * f ρ) (Icc 1 4) :=
      (continuousOn_id.rpow_const fun x hx => Or.inl (lt_of_lt_of_le zero_lt_one hx.1).ne').mul
        hf_cont.continuousOn
    have hnn_g : ∀ ρ ∈ Icc (1 : ℝ) 4, 0 ≤ ρ ^ (1 - (l : ℝ)) * f ρ := fun ρ hρ =>
      mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one hρ.1) _) (tent_nonneg _ _ _)
    have hsub : ∫ ρ in c..d, ρ ^ (1 - (l : ℝ)) * f ρ ≤ A := by
      have h1 : IntervalIntegrable (fun ρ : ℝ => ρ ^ (1 - (l : ℝ)) * f ρ) volume 1 c :=
        (hcont_g.mono (by rw [uIcc_of_le h1c]; exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
      have h2 : IntervalIntegrable (fun ρ : ℝ => ρ ^ (1 - (l : ℝ)) * f ρ) volume c d :=
        (hcont_g.mono (by rw [uIcc_of_le hcd.le]; exact Icc_subset_Icc h1c hd4)).intervalIntegrable
      have h3 : IntervalIntegrable (fun ρ : ℝ => ρ ^ (1 - (l : ℝ)) * f ρ) volume d 4 :=
        (hcont_g.mono (by rw [uIcc_of_le hd4]; exact Icc_subset_Icc_left (by linarith))).intervalIntegrable
      have hsplit : A = (∫ ρ in (1 : ℝ)..c, ρ ^ (1 - (l : ℝ)) * f ρ) +
          (∫ ρ in c..d, ρ ^ (1 - (l : ℝ)) * f ρ) +
          (∫ ρ in d..(4 : ℝ), ρ ^ (1 - (l : ℝ)) * f ρ) := by
        simp only [A]
        rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
          intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
      have hn1 : 0 ≤ ∫ ρ in (1 : ℝ)..c, ρ ^ (1 - (l : ℝ)) * f ρ :=
        intervalIntegral.integral_nonneg h1c fun ρ hρ => hnn_g ρ ⟨hρ.1, by linarith [hρ.2]⟩
      have hn3 : 0 ≤ ∫ ρ in d..(4 : ℝ), ρ ^ (1 - (l : ℝ)) * f ρ :=
        intervalIntegral.integral_nonneg hd4 fun ρ hρ => hnn_g ρ ⟨by linarith [hρ.1], hρ.2⟩
      linarith
    have hpt : ∀ ρ ∈ Icc c d, (1 : ℝ) / 3 ≤ (2 : ℝ) ^ l * (ρ ^ (1 - (l : ℝ)) * f ρ) := by
      intro ρ hρ
      have hρ_le : ρ ≤ 2 * (1 + (l : ℝ)⁻¹) := by
        have h1 : ρ ≤ dyB j := by simp only [d] at hρ; linarith [hρ.2]
        have h2 : dyB j = 2 * (1 + (l : ℝ)⁻¹) := by unfold dyB; rw [hl_inv]; ring
        linarith
      have hρ0 : 0 < ρ := by linarith [h1c, hρ.1]
      have h1plus : (1 + (l : ℝ)⁻¹) ^ l ≤ 3 := by
        have h1 : 1 + (l : ℝ)⁻¹ ≤ Real.exp ((l : ℝ)⁻¹) := by
          linarith [Real.add_one_le_exp ((l : ℝ)⁻¹)]
        have h2 : (1 + (l : ℝ)⁻¹) ^ l ≤ (Real.exp ((l : ℝ)⁻¹)) ^ l :=
          pow_le_pow_left₀ (by positivity) h1 l
        rw [← Real.exp_nat_mul, mul_inv_cancel₀ hl0.ne'] at h2
        linarith [Real.exp_one_lt_d9]
      have hpow_le : ρ ^ (l - 1) ≤ 3 * (2 : ℝ) ^ (l - 1) := by
        have h1 : ρ ^ (l - 1) ≤ (2 * (1 + (l : ℝ)⁻¹)) ^ (l - 1) :=
          pow_le_pow_left₀ hρ0.le hρ_le (l - 1)
        rw [mul_pow] at h1
        have h2 : (1 + (l : ℝ)⁻¹) ^ (l - 1) ≤ (1 + (l : ℝ)⁻¹) ^ l :=
          pow_le_pow_right₀ (by linarith [inv_nonneg.mpr hl0.le]) (Nat.sub_le l 1)
        calc ρ ^ (l - 1) ≤ (2 : ℝ) ^ (l - 1) * (1 + (l : ℝ)⁻¹) ^ (l - 1) := h1
          _ ≤ (2 : ℝ) ^ (l - 1) * (1 + (l : ℝ)⁻¹) ^ l :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (2 : ℝ) ^ (l - 1) * 3 := mul_le_mul_of_nonneg_left h1plus (by positivity)
          _ = 3 * (2 : ℝ) ^ (l - 1) := by ring
      have hrpow_eq : ρ ^ (1 - (l : ℝ)) = (ρ ^ (l - 1))⁻¹ := by
        have hsub : (1 - (l : ℝ)) = -((l - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ l)]; norm_num
        rw [hsub, Real.rpow_neg hρ0.le, Real.rpow_natCast]
      have h2pow : (2 : ℝ) ^ l = 2 * (2 : ℝ) ^ (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ]
        ring
      have hprod_ge : (2 : ℝ) / 3 ≤ (2 : ℝ) ^ l * ρ ^ (1 - (l : ℝ)) := by
        rw [hrpow_eq, h2pow]
        have hpos_p : 0 < ρ ^ (l - 1) := pow_pos hρ0 _
        rw [show 2 * (2 : ℝ) ^ (l - 1) * (ρ ^ (l - 1))⁻¹ = (2 * (2 : ℝ) ^ (l - 1)) / ρ ^ (l - 1) by ring,
          div_le_div_iff₀ (by norm_num) hpos_p]
        linarith
      have hf_half : (1 / 2 : ℝ) ≤ f ρ := tent_ge_half hab hρ.1 hρ.2
      have hmul := mul_le_mul hprod_ge hf_half (by norm_num) (by positivity)
      linarith
    have hint_cd : IntervalIntegrable (fun ρ : ℝ => (2 : ℝ) ^ l * (ρ ^ (1 - (l : ℝ)) * f ρ)) volume c d :=
      ((hcont_g.mono (by rw [uIcc_of_le hcd.le]; exact Icc_subset_Icc h1c hd4)).intervalIntegrable).const_mul _
    have hlow := intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const hint_cd hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen, intervalIntegral.integral_const_mul] at hlow
    have hstep : (2 : ℝ) ^ l * (∫ ρ in c..d, ρ ^ (1 - (l : ℝ)) * f ρ) ≤ (2 : ℝ) ^ l * A :=
      mul_le_mul_of_nonneg_left hsub (by positivity)
    linarith [show (1 / (2 * (l : ℝ))) * ((1 : ℝ) / 3) = 1 / (6 * (l : ℝ)) by ring]
  have hA0 : 0 ≤ A := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    nlinarith [show (0 : ℝ) < 1 / (6 * (l : ℝ)) by positivity]
  -- Evaluate modePf on [1, 2]: constantly -A
  have hP_le2 : ∀ σ ∈ Icc (1 : ℝ) 2, modePf l f σ = -A := by
    intro σ hσ
    unfold modePf
    have hz : ∫ ρ in (1 : ℝ)..σ, ρ ^ (1 - (l : ℝ)) * f ρ = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun x hx => by
        rw [uIcc_of_le hσ.1] at hx; simp [hf_le2 x (by linarith [hx.2, hσ.2])]),
        intervalIntegral.integral_zero]
    rw [hz, zero_sub]
  -- Closed form of modeUf l f 2
  have hu2_eq : modeUf l f 2 = -A * (2 : ℝ) ^ l * (1 - (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) /
      (2 * (l : ℝ) + 1) := by
    unfold modeUf
    have hcongr : ∫ σ in (1 : ℝ)..(2 : ℝ), σ ^ (2 * (l : ℝ)) * modePf l f σ =
        ∫ σ in (1 : ℝ)..(2 : ℝ), σ ^ (2 * (l : ℝ)) * (-A) := by
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      rw [uIcc_of_le one_le_two] at hσ
      rw [hP_le2 σ hσ]
    rw [hcongr, intervalIntegral.integral_mul_const,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 * (l : ℝ))), Real.one_rpow]
    have h1 : (2 : ℝ) ^ (-(l : ℝ) - 1) * ((2 : ℝ) ^ (2 * (l : ℝ) + 1) - 1) =
        (2 : ℝ) ^ l * (1 - (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) := by
      rw [mul_sub, mul_one, ← Real.rpow_add zero_lt_two,
        show -(l : ℝ) - 1 + (2 * (l : ℝ) + 1) = (l : ℝ) by ring, Real.rpow_natCast,
        mul_sub, mul_one, ← Real.rpow_natCast (2 : ℝ) l, ← Real.rpow_add zero_lt_two,
        show (l : ℝ) + -(2 * (l : ℝ) + 1) = -(l : ℝ) - 1 by ring]
    calc (2 : ℝ) ^ (-(l : ℝ) - 1) * (((2 : ℝ) ^ (2 * (l : ℝ) + 1) - 1) / (2 * (l : ℝ) + 1) * -A)
        = -A * ((2 : ℝ) ^ (-(l : ℝ) - 1) * ((2 : ℝ) ^ (2 * (l : ℝ) + 1) - 1)) / (2 * (l : ℝ) + 1) := by ring
      _ = _ := by rw [h1]; ring
  have h2pow_small : (2 : ℝ) ^ (-(2 * (l : ℝ) + 1)) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ (-(2 * (l : ℝ) + 1)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    simpa [Real.rpow_neg_one, one_div] using h1
  have h2pow_nn : 0 ≤ (2 : ℝ) ^ (-(2 * (l : ℝ) + 1)) := Real.rpow_nonneg zero_le_two _
  have hu2_neg : modeUf l f 2 ≤ 0 := by
    rw [hu2_eq]
    have hnum : 0 ≤ A * (2 : ℝ) ^ l * (1 - (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) := by
      have : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * (l : ℝ) + 1)) := by linarith
      positivity
    have hden : 0 < 2 * (l : ℝ) + 1 := by linarith
    have : -A * (2 : ℝ) ^ l * (1 - (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) / (2 * (l : ℝ) + 1) =
        -(A * (2 : ℝ) ^ l * (1 - (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) / (2 * (l : ℝ) + 1)) := by ring
    rw [this]; linarith [div_nonneg hnum hden.le]
  have hu2_abs_lb : A * (2 : ℝ) ^ l / (6 * (l : ℝ)) ≤ |modeUf l f 2| := by
    rw [abs_of_nonpos hu2_neg, hu2_eq]
    have heq : -(-A * (2 : ℝ) ^ l * (1 - (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) / (2 * (l : ℝ) + 1)) =
        (A * (2 : ℝ) ^ l) * ((1 - (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) / (2 * (l : ℝ) + 1)) := by ring
    rw [heq]
    have hfrac : 1 / (6 * (l : ℝ)) ≤ (1 - (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) / (2 * (l : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith [hl_r, h2pow_small]
    have hmul := mul_le_mul_of_nonneg_left hfrac (mul_nonneg hA0 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ l))
    linarith [show A * (2 : ℝ) ^ l * (1 / (6 * (l : ℝ))) = A * (2 : ℝ) ^ l / (6 * (l : ℝ)) by ring]
  -- Closed form of modeVf l f 2
  have hv2_eq : modeVf l f 2 = -A * (2 : ℝ) ^ l / 2 *
      (((l : ℝ) + ((l : ℝ) + 1) * (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) / (2 * (l : ℝ) + 1)) := by
    unfold modeVf
    rw [hP_le2 2 ⟨one_le_two, le_rfl⟩, hu2_eq]
    have hp1 : (2 : ℝ) ^ ((l : ℝ) - 1) = (2 : ℝ) ^ l / 2 := by
      rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_natCast, Real.rpow_neg_one, div_eq_mul_inv]
    have hp2 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
    rw [hp1, hp2]
    field_simp [show 2 * (l : ℝ) + 1 ≠ 0 by linarith]
    ring
  have hv2_neg : modeVf l f 2 ≤ 0 := by
    rw [hv2_eq]
    have hpos_f : 0 ≤ ((l : ℝ) + ((l : ℝ) + 1) * (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) / (2 * (l : ℝ) + 1) := by
      positivity
    have h1 : 0 ≤ A * (2 : ℝ) ^ l / 2 *
        (((l : ℝ) + ((l : ℝ) + 1) * (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) / (2 * (l : ℝ) + 1)) := by
      positivity
    linarith
  have hv2_abs_lb : A * (2 : ℝ) ^ l / 6 ≤ |modeVf l f 2| := by
    rw [abs_of_nonpos hv2_neg, hv2_eq]
    have heq : -(-A * (2 : ℝ) ^ l / 2 *
        (((l : ℝ) + ((l : ℝ) + 1) * (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) / (2 * (l : ℝ) + 1))) =
        (A * (2 : ℝ) ^ l / 2) *
          (((l : ℝ) + ((l : ℝ) + 1) * (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) / (2 * (l : ℝ) + 1)) := by ring
    rw [heq]
    have hfrac : (1 / 3 : ℝ) ≤ ((l : ℝ) + ((l : ℝ) + 1) * (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) /
        (2 * (l : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ A * (2 : ℝ) ^ l / 2)
    linarith
  have hv2_abs_ub : |modeVf l f 2| ≤ A * (2 : ℝ) ^ l / 2 := by
    rw [abs_of_nonpos hv2_neg, hv2_eq]
    have heq : -(-A * (2 : ℝ) ^ l / 2 *
        (((l : ℝ) + ((l : ℝ) + 1) * (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) / (2 * (l : ℝ) + 1))) =
        (A * (2 : ℝ) ^ l / 2) *
          (((l : ℝ) + ((l : ℝ) + 1) * (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) / (2 * (l : ℝ) + 1)) := by ring
    rw [heq]
    have hfrac : ((l : ℝ) + ((l : ℝ) + 1) * (2 : ℝ) ^ (-(2 * (l : ℝ) + 1))) /
        (2 * (l : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ A * (2 : ℝ) ^ l / 2)
    linarith
  -- Bound modeWf l f 2
  have hw2_lb : A * (2 : ℝ) ^ l * (l : ℝ) / 48 ≤ |modeWf l f 2| := by
    have hw_eq : modeWf l f 2 = -modeVf l f 2 + ((l : ℝ) * ((l : ℝ) + 1) / 4) * modeUf l f 2 := by
      unfold modeWf
      rw [hf_le2 2 le_rfl]
      ring
    have hneg_w : modeWf l f 2 = |modeVf l f 2| - ((l : ℝ) * ((l : ℝ) + 1) / 4) * |modeUf l f 2| := by
      rw [hw_eq, abs_of_nonpos hv2_neg, abs_of_nonpos hu2_neg]; ring
    have hmain : ((l : ℝ) * ((l : ℝ) + 1) / 4) * |modeUf l f 2| - |modeVf l f 2| ≥
        A * (2 : ℝ) ^ l * (l : ℝ) / 48 := by
      have h1 : ((l : ℝ) * ((l : ℝ) + 1) / 4) * (A * (2 : ℝ) ^ l / (6 * (l : ℝ))) =
          A * (2 : ℝ) ^ l * ((l : ℝ) + 1) / 24 := by
        field_simp [hl0.ne']; ring
      have h2 : A * (2 : ℝ) ^ l * ((l : ℝ) + 1) / 24 ≤
          ((l : ℝ) * ((l : ℝ) + 1) / 4) * |modeUf l f 2| := by
        rw [← h1]
        exact mul_le_mul_of_nonneg_left hu2_abs_lb (by positivity)
      have hA2 : 0 ≤ A * (2 : ℝ) ^ l := mul_nonneg hA0 (by positivity)
      nlinarith
    have hle_abs : ((l : ℝ) * ((l : ℝ) + 1) / 4) * |modeUf l f 2| - |modeVf l f 2| ≤ |modeWf l f 2| := by
      rw [hneg_w]
      have := neg_le_abs (|modeVf l f 2| - ((l : ℝ) * ((l : ℝ) + 1) / 4) * |modeUf l f 2|)
      linarith
    linarith
  -- Plug in A * 2^l ≥ 1 / (6 * l)!
  have hu_final : 1 / (36 * (l : ℝ) ^ 2) ≤ |modeUf l f 2| := by
    have h1 : (1 / (6 * (l : ℝ))) / (6 * (l : ℝ)) ≤ A * (2 : ℝ) ^ l / (6 * (l : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (1 / (6 * (l : ℝ))) / (6 * (l : ℝ)) = 1 / (36 * (l : ℝ) ^ 2) := by
      field_simp [hl0.ne']; ring
    linarith
  have hv_final : 1 / (36 * (l : ℝ)) ≤ |modeVf l f 2| := by
    have h1 : (1 / (6 * (l : ℝ))) / 6 ≤ A * (2 : ℝ) ^ l / 6 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (1 / (6 * (l : ℝ))) / 6 = 1 / (36 * (l : ℝ)) := by
      field_simp [hl0.ne']; ring
    linarith
  have hw_final : (1 / 288 : ℝ) ≤ |modeWf l f 2| := by
    have h1 : (1 / (6 * (l : ℝ))) * (l : ℝ) / 48 ≤ A * (2 : ℝ) ^ l * (l : ℝ) / 48 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith) hl0.le
    have h2 : (1 / (6 * (l : ℝ))) * (l : ℝ) / 48 = 1 / 288 := by
      field_simp [hl0.ne']; ring
    linarith
  exact ⟨hu_final, hv_final, hw_final⟩

def modeOf (j : ℕ) : Mode := ⟨2 ^ j, ⟨0, by positivity⟩⟩

lemma modeOf_injective : Function.Injective modeOf := by
  intro j₁ j₂ h
  have h1 : (2 : ℕ) ^ j₁ = 2 ^ j₂ := congrArg Sigma.fst h
  exact Nat.pow_right_injective (by norm_num) h1

def finField (S : Finset ℕ) (φ : ℕ → ℝ → ℝ) : FieldR :=
  fun r i => ∑ j ∈ S, if i = modeOf j then φ j r else 0

lemma finField_apply_modeOf {S : Finset ℕ} {φ : ℕ → ℝ → ℝ} {j : ℕ} (hj : j ∈ S) (r : ℝ) :
    finField S φ r (modeOf j) = φ j r := by
  unfold finField
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj
    simp [modeOf_injective.ne hbj.symm]
  · intro hnot; exact absurd hj hnot

lemma finField_apply_other {S : Finset ℕ} {φ : ℕ → ℝ → ℝ} {i : Mode}
    (hi : ∀ j ∈ S, i ≠ modeOf j) (r : ℝ) :
    finField S φ r i = 0 := by
  unfold finField
  exact Finset.sum_eq_zero fun j hj => by simp [hi j hj]

lemma finField_sob (S : Finset ℕ) (φ : ℕ → ℝ → ℝ) (s r : ℝ) :
    sob s (finField S φ r) := by
  apply summable_of_ne_finset_zero (s := S.image modeOf)
  intro i hi
  simp only [Finset.mem_image, not_exists, not_and] at hi
  have h0 : finField S φ r i = 0 := finField_apply_other (fun j hj h => hi j hj h.symm) r
  simp [energy, h0]

lemma finField_sq (S : Finset ℕ) (φ : ℕ → ℝ → ℝ) (s r : ℝ) :
    sq s (finField S φ r) = ∑ j ∈ S, (1 + eigen (modeOf j)) ^ s * φ j r ^ 2 := by
  unfold OMA.S_mo_469935_c3.sq
  rw [tsum_eq_sum (s := S.image modeOf)]
  · rw [Finset.sum_image (fun a _ b _ h => modeOf_injective h)]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [energy, finField_apply_modeOf hj]
  · intro i hi
    simp only [Finset.mem_image, not_exists, not_and] at hi
    have h0 : finField S φ r i = 0 := finField_apply_other (fun j hj h => hi j hj h.symm) r
    simp [energy, h0]

lemma ac_of_hasDerivAt_continuousOn {φ ψ : ℝ → ℝ} {R : ℝ} (hR : 1 ≤ R)
    (hd : ∀ r : ℝ, 0 < r → HasDerivAt φ (ψ r) r)
    (hc : ContinuousOn ψ (Ioi (0 : ℝ))) :
    AbsolutelyContinuousOnInterval φ 1 R := by
  have hcd : ContDiffOn ℝ 1 φ (Ioi (0 : ℝ)) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun r hr => (hd r hr).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hc.congr fun r hr => (hd r hr).deriv
  exact (hcd.mono (by rw [uIcc_of_le hR]; exact fun x hx => mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one hx.1))).absolutelyContinuousOnInterval

lemma finField_radialDerivative {S : Finset ℕ} {φ ψ : ℕ → ℝ → ℝ}
    (hd : ∀ j ∈ S, ∀ r : ℝ, 0 < r → HasDerivAt (φ j) (ψ j r) r)
    (hc : ∀ j ∈ S, ContinuousOn (ψ j) (Ioi (0 : ℝ))) :
    radialDerivative (finField S φ) (finField S ψ) ∧
    ∀ i, ∀ r ∈ Ioi (1 : ℝ), HasDerivAt (fun t => finField S φ t i) (finField S ψ r i) r := by
  have hderiv : ∀ i, ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t => finField S φ t i) (finField S ψ r i) r := by
    intro i r hr
    by_cases hmem : ∃ j ∈ S, i = modeOf j
    · obtain ⟨j, hj, rfl⟩ := hmem
      have heq : (fun t => finField S φ t (modeOf j)) = φ j := funext fun t => finField_apply_modeOf hj t
      rw [heq, finField_apply_modeOf hj r]
      exact hd j hj r hr
    · push Not at hmem
      have heq : (fun t => finField S φ t i) = fun _ => 0 := funext fun t => finField_apply_other hmem t
      rw [heq, finField_apply_other hmem r]
      exact hasDerivAt_const r 0
  refine ⟨?_, fun i r hr => hderiv i r (mem_Ioi.mpr (lt_trans zero_lt_one (mem_Ioi.mp hr)))⟩
  intro i
  refine ⟨?_, ?_⟩
  · intro R hR
    by_cases hmem : ∃ j ∈ S, i = modeOf j
    · obtain ⟨j, hj, rfl⟩ := hmem
      have heq : (fun t => finField S φ t (modeOf j)) = φ j := funext fun t => finField_apply_modeOf hj t
      rw [heq]
      exact ac_of_hasDerivAt_continuousOn hR (hd j hj) (hc j hj)
    · push Not at hmem
      have heq : (fun t => finField S φ t i) = fun _ => 0 := funext fun t => finField_apply_other hmem t
      rw [heq]
      exact contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hderiv i r (mem_Ioi.mpr (lt_trans zero_lt_one (mem_Ioi.mp hr)))

lemma finModes_isSolution {k : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (-1 : ℝ) 0)
    (S : Finset ℕ) (hS : ∀ j ∈ S, 5 ≤ j) (c : ℕ → ℝ) :
    let f : ℕ → ℝ → ℝ := fun j => tent (dyA j) (dyB j)
    let F : FieldR := finField S (fun j r => c j * f j r)
    let u : FieldR := finField S (fun j r => c j * modeUf (2 ^ j) (f j) r)
    let v : FieldR := finField S (fun j r => c j * modeVf (2 ^ j) (f j) r)
    let w : FieldR := finField S (fun j r => c j * modeWf (2 ^ j) (f j) r)
    IsSolution k δ u v w F (fun _ => 0) ∧
    (∀ i, ∀ t ∈ Ioi (1 : ℝ), HasDerivAt (fun x => v x i) (w t i) t) ∧
    (∀ t ∈ Ici (1 : ℝ), ∀ i,
      t ^ 2 * w t i + 2 * t * v t i - eigen i * u t i = t ^ 2 * F t i) := by
  intro f F u v w
  have hf_cont : ∀ j, Continuous (f j) := fun j => tent_continuous _ _
  have hf_supp : ∀ j ∈ S, ∀ x, 3 ≤ x → f j x = 0 := fun j hj x hx =>
    tent_eq_zero_of_ge (dyA_lt_dyB j) ((dyB_le_three (by have := hS j hj; omega)).trans hx)
  have hu_deriv : ∀ j ∈ S, ∀ r : ℝ, 0 < r →
      HasDerivAt (fun t => c j * modeUf (2 ^ j) (f j) t) (c j * modeVf (2 ^ j) (f j) r) r :=
    fun j _ r hr => (modeUf_hasDerivAt (2 ^ j) (hf_cont j) hr).const_mul (c j)
  have hv_deriv : ∀ j ∈ S, ∀ r : ℝ, 0 < r →
      HasDerivAt (fun t => c j * modeVf (2 ^ j) (f j) t) (c j * modeWf (2 ^ j) (f j) r) r :=
    fun j _ r hr => (modeVf_hasDerivAt (2 ^ j) (hf_cont j) hr).const_mul (c j)
  have hu_cont : ∀ j ∈ S, ContinuousOn (fun r => c j * modeUf (2 ^ j) (f j) r) (Ici (1 : ℝ)) :=
    fun j hj r hr => (hu_deriv j hj r (lt_of_lt_of_le zero_lt_one hr)).continuousAt.continuousWithinAt
  have hv_cont_pos : ∀ j ∈ S, ContinuousOn (fun r => c j * modeVf (2 ^ j) (f j) r) (Ioi (0 : ℝ)) :=
    fun j hj r hr => (hv_deriv j hj r hr).continuousAt.continuousWithinAt
  have hw_cont_pos : ∀ j ∈ S, ContinuousOn (fun r => c j * modeWf (2 ^ j) (f j) r) (Ioi (0 : ℝ)) := by
    intro j hj
    unfold modeWf
    have hne : ∀ x ∈ Ioi (0 : ℝ), x ≠ (0 : ℝ) := fun x hx => (mem_Ioi.mp hx).ne'
    have hne2 : ∀ x ∈ Ioi (0 : ℝ), x ^ 2 ≠ (0 : ℝ) := fun x hx => pow_ne_zero 2 (hne x hx)
    have hcu : ContinuousOn (modeUf (2 ^ j) (f j)) (Ioi (0 : ℝ)) :=
      fun r hr => (modeUf_hasDerivAt (2 ^ j) (hf_cont j) hr).continuousAt.continuousWithinAt
    have hcv : ContinuousOn (modeVf (2 ^ j) (f j)) (Ioi (0 : ℝ)) :=
      fun r hr => (modeVf_hasDerivAt (2 ^ j) (hf_cont j) hr).continuousAt.continuousWithinAt
    exact continuousOn_const.mul
      (((hf_cont j).continuousOn.sub ((continuousOn_const.div continuousOn_id hne).mul hcv)).add
        ((continuousOn_const.div (continuousOn_id.pow 2) hne2).mul hcu))
  have hv_cont : ∀ j ∈ S, ContinuousOn (fun r => c j * modeVf (2 ^ j) (f j) r) (Ici (1 : ℝ)) :=
    fun j hj => (hv_cont_pos j hj).mono fun x hx => mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (mem_Ici.mp hx))
  have hw_cont : ∀ j ∈ S, ContinuousOn (fun r => c j * modeWf (2 ^ j) (f j) r) (Ici (1 : ℝ)) :=
    fun j hj => (hw_cont_pos j hj).mono fun x hx => mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (mem_Ici.mp hx))
  have hrad_uv := finField_radialDerivative hu_deriv hv_cont_pos
  have hrad_vw := finField_radialDerivative hv_deriv hw_cont_pos
  have hF_mem : weightedMem (δ - 2) ((k : ℝ) - 2) F := by
    refine ⟨?_, Eventually.of_forall (fun r => finField_sob S _ _ r), ?_⟩
    · intro i
      by_cases hmem : ∃ j ∈ S, i = modeOf j
      · obtain ⟨j, hj, rfl⟩ := hmem
        have heq : (fun r => F r (modeOf j)) = fun r => c j * f j r :=
          funext fun r => finField_apply_modeOf hj r
        rw [heq]
        exact (continuous_const.mul (hf_cont j)).continuousOn.aestronglyMeasurable measurableSet_Ici
      · push Not at hmem
        have heq : (fun r => F r i) = fun _ => 0 := funext fun r => finField_apply_other hmem r
        rw [heq]; exact aestronglyMeasurable_const
    · have hcont_d : ContinuousOn (density (δ - 2) ((k : ℝ) - 2) F) (Ici (1 : ℝ)) := by
        unfold density
        refine (continuousOn_id.rpow_const fun x hx =>
          Or.inl (lt_of_lt_of_le zero_lt_one hx).ne').mul ?_
        have heq : (fun r => sq ((k : ℝ) - 2) (F r)) =
            fun r => ∑ j ∈ S, (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) * (c j * f j r) ^ 2 :=
          funext fun r => finField_sq S _ _ r
        rw [heq]
        exact continuousOn_finsetSum S fun j _ =>
          continuousOn_const.mul ((continuousOn_const.mul (hf_cont j).continuousOn).pow 2)
      refine integrableOn_Ici_of_cont_and_tail (C := 0) (p := -2) hcont_d (by norm_num) ?_
      intro r hr
      unfold density
      rw [finField_sq]
      have hz : ∑ j ∈ S, (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) * (c j * f j r) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [hf_supp j hj r (by linarith)]
      rw [hz, mul_zero, abs_zero, zero_mul]
  -- Helper to prove weightedMem for finField given per-mode continuousOn and tail bound
  have hfin_wmem : ∀ (τ s : ℝ) (φ : ℕ → ℝ → ℝ),
      (∀ j ∈ S, ContinuousOn (φ j) (Ici (1 : ℝ))) →
      (∀ j ∈ S, ∃ Cj : ℝ, ∀ r, 4 ≤ r → |r ^ (-2 * τ - 1) * (φ j r) ^ 2| ≤ Cj * r ^ (-2 * δ - 3)) →
      weightedMem τ s (finField S φ) := by
    intro τ s φ hφc hφtail
    refine ⟨?_, Eventually.of_forall (fun r => finField_sob S _ _ r), ?_⟩
    · intro i
      by_cases hmem : ∃ j ∈ S, i = modeOf j
      · obtain ⟨j, hj, rfl⟩ := hmem
        have heq : (fun r => finField S φ r (modeOf j)) = φ j :=
          funext fun r => finField_apply_modeOf hj r
        rw [heq]; exact (hφc j hj).aestronglyMeasurable measurableSet_Ici
      · push Not at hmem
        have heq : (fun r => finField S φ r i) = fun _ => 0 :=
          funext fun r => finField_apply_other hmem r
        rw [heq]; exact aestronglyMeasurable_const
    · have heq : density τ s (finField S φ) =
          fun r => ∑ j ∈ S, (1 + eigen (modeOf j)) ^ s * (r ^ (-2 * τ - 1) * (φ j r) ^ 2) := by
        ext r
        unfold density
        rw [finField_sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      refine integrable_finsetSum S fun j hj => ?_
      obtain ⟨Cj, hCj⟩ := hφtail j hj
      have hc_j : ContinuousOn (fun r => r ^ (-2 * τ - 1) * (φ j r) ^ 2) (Ici (1 : ℝ)) :=
        (continuousOn_id.rpow_const fun x hx =>
          Or.inl (lt_of_lt_of_le zero_lt_one hx).ne').mul ((hφc j hj).pow 2)
      exact (integrableOn_Ici_of_cont_and_tail hc_j (by linarith [hδ.1] : -2 * δ - 3 < -1) hCj).const_mul _
  have hu_mem : weightedMem δ (k : ℝ) u := by
    refine hfin_wmem δ (k : ℝ) _ hu_cont fun j hj => ?_
    set l : ℕ := 2 ^ j
    set C₀ : ℝ := ∫ σ in (1 : ℝ)..(4 : ℝ), σ ^ (2 * (l : ℝ)) * modePf l (f j) σ
    refine ⟨(c j * C₀) ^ 2, fun r hr => ?_⟩
    have hr0 : 0 < r := by linarith
    have hr1 : 1 ≤ r := by linarith
    rw [modeUf_of_ge_four l (hf_cont j) (hf_supp j hj) hr]
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (sq_nonneg _))]
    have heq : r ^ (-2 * δ - 1) * (c j * (C₀ * r ^ (-(l : ℝ) - 1))) ^ 2 =
        (c j * C₀) ^ 2 * r ^ (-2 * (l : ℝ) - 2 * δ - 3) := by
      have h1 : (r ^ (-(l : ℝ) - 1)) ^ 2 = r ^ (-2 * (l : ℝ) - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; congr 1; norm_num; ring
      calc r ^ (-2 * δ - 1) * (c j * (C₀ * r ^ (-(l : ℝ) - 1))) ^ 2
          = (c j * C₀) ^ 2 * (r ^ (-2 * δ - 1) * (r ^ (-(l : ℝ) - 1)) ^ 2) := by ring
        _ = (c j * C₀) ^ 2 * (r ^ (-2 * δ - 1) * r ^ (-2 * (l : ℝ) - 2)) := by rw [h1]
        _ = (c j * C₀) ^ 2 * r ^ (-2 * (l : ℝ) - 2 * δ - 3) := by
            rw [← Real.rpow_add hr0]; congr 2; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have hv_mem : weightedMem (δ - 1) ((k : ℝ) - 1) v := by
    refine hfin_wmem (δ - 1) ((k : ℝ) - 1) _ hv_cont fun j hj => ?_
    set l : ℕ := 2 ^ j
    set C₀ : ℝ := ∫ σ in (1 : ℝ)..(4 : ℝ), σ ^ (2 * (l : ℝ)) * modePf l (f j) σ
    refine ⟨(c j * ((l : ℝ) + 1) * C₀) ^ 2, fun r hr => ?_⟩
    have hr0 : 0 < r := by linarith
    have hr1 : 1 ≤ r := by linarith
    have hv_eq : modeVf l (f j) r = -(((l : ℝ) + 1) * C₀) * r ^ (-(l : ℝ) - 2) := by
      unfold modeVf
      rw [modePf_eq_zero_of_ge_four l (hf_cont j) (hf_supp j hj) hr, mul_zero, zero_sub,
        modeUf_of_ge_four l (hf_cont j) (hf_supp j hj) hr]
      have h1 : r ^ (-1 : ℝ) * r ^ (-(l : ℝ) - 1) = r ^ (-(l : ℝ) - 2) := by
        rw [← Real.rpow_add hr0]; congr 1; ring
      calc -(((l : ℝ) + 1) * r ^ (-1 : ℝ) * (C₀ * r ^ (-(l : ℝ) - 1)))
          = -(((l : ℝ) + 1) * C₀) * (r ^ (-1 : ℝ) * r ^ (-(l : ℝ) - 1)) := by ring
        _ = _ := by rw [h1]
    rw [hv_eq, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (sq_nonneg _))]
    have heq : r ^ (-2 * (δ - 1) - 1) * (c j * (-(((l : ℝ) + 1) * C₀) * r ^ (-(l : ℝ) - 2))) ^ 2 =
        (c j * ((l : ℝ) + 1) * C₀) ^ 2 * r ^ (-2 * (l : ℝ) - 2 * δ - 3) := by
      have h1 : (r ^ (-(l : ℝ) - 2)) ^ 2 = r ^ (-2 * (l : ℝ) - 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; congr 1; norm_num; ring
      calc r ^ (-2 * (δ - 1) - 1) * (c j * (-(((l : ℝ) + 1) * C₀) * r ^ (-(l : ℝ) - 2))) ^ 2
          = (c j * ((l : ℝ) + 1) * C₀) ^ 2 * (r ^ (-2 * (δ - 1) - 1) * (r ^ (-(l : ℝ) - 2)) ^ 2) := by ring
        _ = (c j * ((l : ℝ) + 1) * C₀) ^ 2 * (r ^ (-2 * (δ - 1) - 1) * r ^ (-2 * (l : ℝ) - 4)) := by rw [h1]
        _ = (c j * ((l : ℝ) + 1) * C₀) ^ 2 * r ^ (-2 * (l : ℝ) - 2 * δ - 3) := by
            rw [← Real.rpow_add hr0]; congr 2; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have hw_mem : weightedMem (δ - 2) ((k : ℝ) - 2) w := by
    refine hfin_wmem (δ - 2) ((k : ℝ) - 2) _ hw_cont fun j hj => ?_
    set l : ℕ := 2 ^ j
    set C₀ : ℝ := ∫ σ in (1 : ℝ)..(4 : ℝ), σ ^ (2 * (l : ℝ)) * modePf l (f j) σ
    refine ⟨(c j * (((l : ℝ) + 1) * ((l : ℝ) + 2)) * C₀) ^ 2, fun r hr => ?_⟩
    have hr0 : 0 < r := by linarith
    have hr1 : 1 ≤ r := by linarith
    have hv_eq : modeVf l (f j) r = -(((l : ℝ) + 1) * C₀) * r ^ (-(l : ℝ) - 2) := by
      unfold modeVf
      rw [modePf_eq_zero_of_ge_four l (hf_cont j) (hf_supp j hj) hr, mul_zero, zero_sub,
        modeUf_of_ge_four l (hf_cont j) (hf_supp j hj) hr]
      have h1 : r ^ (-1 : ℝ) * r ^ (-(l : ℝ) - 1) = r ^ (-(l : ℝ) - 2) := by
        rw [← Real.rpow_add hr0]; congr 1; ring
      calc -(((l : ℝ) + 1) * r ^ (-1 : ℝ) * (C₀ * r ^ (-(l : ℝ) - 1)))
          = -(((l : ℝ) + 1) * C₀) * (r ^ (-1 : ℝ) * r ^ (-(l : ℝ) - 1)) := by ring
        _ = _ := by rw [h1]
    have hw_eq : modeWf l (f j) r = (((l : ℝ) + 1) * ((l : ℝ) + 2) * C₀) * r ^ (-(l : ℝ) - 3) := by
      unfold modeWf
      rw [hf_supp j hj r (by linarith), hv_eq, modeUf_of_ge_four l (hf_cont j) (hf_supp j hj) hr]
      have h1 : r ^ (-(l : ℝ) - 2) / r = r ^ (-(l : ℝ) - 3) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one r, ← Real.rpow_add hr0]; congr 1; ring
      have h2 : r ^ (-(l : ℝ) - 1) / r ^ 2 = r ^ (-(l : ℝ) - 3) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr0.le, ← Real.rpow_add hr0]
        congr 1; norm_num; ring
      calc 0 - 2 / r * (-(((l : ℝ) + 1) * C₀) * r ^ (-(l : ℝ) - 2)) +
            (l : ℝ) * ((l : ℝ) + 1) / r ^ 2 * (C₀ * r ^ (-(l : ℝ) - 1))
          = 2 * (((l : ℝ) + 1) * C₀) * (r ^ (-(l : ℝ) - 2) / r) +
            ((l : ℝ) * ((l : ℝ) + 1) * C₀) * (r ^ (-(l : ℝ) - 1) / r ^ 2) := by ring
        _ = 2 * (((l : ℝ) + 1) * C₀) * r ^ (-(l : ℝ) - 3) +
            ((l : ℝ) * ((l : ℝ) + 1) * C₀) * r ^ (-(l : ℝ) - 3) := by rw [h1, h2]
        _ = _ := by ring
    rw [hw_eq, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (sq_nonneg _))]
    have heq : r ^ (-2 * (δ - 2) - 1) *
        (c j * ((((l : ℝ) + 1) * ((l : ℝ) + 2) * C₀) * r ^ (-(l : ℝ) - 3))) ^ 2 =
        (c j * (((l : ℝ) + 1) * ((l : ℝ) + 2)) * C₀) ^ 2 * r ^ (-2 * (l : ℝ) - 2 * δ - 3) := by
      have h1 : (r ^ (-(l : ℝ) - 3)) ^ 2 = r ^ (-2 * (l : ℝ) - 6) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; congr 1; norm_num; ring
      calc r ^ (-2 * (δ - 2) - 1) *
            (c j * ((((l : ℝ) + 1) * ((l : ℝ) + 2) * C₀) * r ^ (-(l : ℝ) - 3))) ^ 2
          = (c j * (((l : ℝ) + 1) * ((l : ℝ) + 2)) * C₀) ^ 2 *
            (r ^ (-2 * (δ - 2) - 1) * (r ^ (-(l : ℝ) - 3)) ^ 2) := by ring
        _ = (c j * (((l : ℝ) + 1) * ((l : ℝ) + 2)) * C₀) ^ 2 *
            (r ^ (-2 * (δ - 2) - 1) * r ^ (-2 * (l : ℝ) - 6)) := by rw [h1]
        _ = (c j * (((l : ℝ) + 1) * ((l : ℝ) + 2)) * C₀) ^ 2 * r ^ (-2 * (l : ℝ) - 2 * δ - 3) := by
            rw [← Real.rpow_add hr0]; congr 2; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have hpde_pt : ∀ t ∈ Ici (1 : ℝ), ∀ i,
      t ^ 2 * w t i + 2 * t * v t i - eigen i * u t i = t ^ 2 * F t i := by
    intro t ht i
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    by_cases hmem : ∃ j ∈ S, i = modeOf j
    · obtain ⟨j, hj, rfl⟩ := hmem
      simp only [u, v, w, F, finField_apply_modeOf hj]
      unfold modeWf eigen modeOf
      dsimp only
      field_simp [ht0.ne']
      ring
    · push Not at hmem
      simp only [u, v, w, F, finField_apply_other hmem]
      ring
  have hu1 : u 1 = fun _ => 0 := by
    ext i
    simp only [u, finField]
    exact Finset.sum_eq_zero fun j _ => by simp [modeUf]
  have hsob0 : sob (k : ℝ) (fun _ => 0) := by
    unfold sob energy; simpa using summable_zero
  refine ⟨⟨hsob0, hF_mem, hu_mem, hv_mem, hw_mem, hrad_uv.1, hrad_vw.1, ?_, hu1⟩,
    hrad_vw.2, hpde_pt⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hpde_pt t (mem_Ici.mpr (le_of_lt (mem_Ioi.mp ht)))

lemma part2_u_main (k : ℕ) (hk : 2 ≤ k) (δ : ℝ) (hδ : δ ∈ Ioo (-1 : ℝ) 0)
    (α : ℝ) (hα : (k : ℝ) - 1 / 2 < α) (C : ℝ) :
    ∃ (u v w F : FieldR) (g : Slice) (r : ℝ),
      IsSolution k δ u v w F g ∧ r ∈ Ici (1 : ℝ) ∧ sob α (u r) ∧
      C * (weightedNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g) <
        r ^ (-δ) * sobNorm α (u r) := by
  set γ : ℝ := α - ((k : ℝ) - 1 / 2)
  have hγ : 0 < γ := by simp only [γ]; linarith
  -- Choose j ≥ 5 so that (2^j)^γ > 36 * 16 * max C 0 + 1
  set M₀ : ℝ := 36 * 16 * max C 0 + 1
  have hM₀ : 0 < M₀ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (M₀ ^ (1 / γ))
  set j : ℕ := max 5 N
  have hj5 : 5 ≤ j := le_max_left _ _
  set l : ℕ := 2 ^ j
  have hl_gt : M₀ ^ (1 / γ) < (l : ℝ) := by
    have hNj : N ≤ j := le_max_right _ _
    have hj_lt : j < 2 ^ j := Nat.lt_two_pow_self
    have h1 : (N : ℝ) < (l : ℝ) := by exact_mod_cast lt_of_le_of_lt hNj hj_lt
    linarith
  have hl_pow : M₀ < (l : ℝ) ^ γ := by
    have h1 := Real.rpow_lt_rpow (by positivity) hl_gt hγ
    rw [← Real.rpow_mul hM₀.le, one_div_mul_cancel hγ.ne', Real.rpow_one] at h1
    exact h1
  set S : Finset ℕ := {j}
  set f : ℕ → ℝ → ℝ := fun m => tent (dyA m) (dyB m)
  set F : FieldR := finField S (fun m r => 1 * f m r)
  set u : FieldR := finField S (fun m r => 1 * modeUf (2 ^ m) (f m) r)
  set v : FieldR := finField S (fun m r => 1 * modeVf (2 ^ m) (f m) r)
  set w : FieldR := finField S (fun m r => 1 * modeWf (2 ^ m) (f m) r)
  have hsol := (finModes_isSolution (k := k) hδ S (fun m hm => by
    simp only [S, Finset.mem_singleton] at hm; rw [hm]; exact hj5) (fun _ => 1)).1
  refine ⟨u, v, w, F, fun _ => 0, 2, hsol, by simp, finField_sob S _ _ _, ?_⟩
  have hsob0 : sobNorm (k : ℝ) (fun _ => 0) = 0 := by
    simp [sobNorm, OMA.S_mo_469935_c3.sq, energy]
  rw [hsob0, add_zero]
  -- Bound weightedNorm (δ - 2) (k - 2) F ≤ 16 * (1 + eigen (modeOf j))^((k-2)/2) * l^(-1/2)
  have hl0 : (0 : ℝ) < (l : ℝ) := by positivity
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by
    have : 1 ≤ l := Nat.one_le_pow j 2 (by norm_num); exact_mod_cast this
  have hF_norm_sq : weightedNorm (δ - 2) ((k : ℝ) - 2) F ^ 2 ≤
      256 * (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) / (l : ℝ) := by
    have hd_nn : ∀ r ∈ Ici (1 : ℝ), 0 ≤ density (δ - 2) ((k : ℝ) - 2) F r := fun r hr =>
      mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one hr) _) (sq_nonneg' _ _)
    rw [weightedNorm, Real.sq_sqrt (setIntegral_nonneg measurableSet_Ici hd_nn)]
    have hsupp : ∀ r, r ∉ Icc (dyA j) (dyB j) → density (δ - 2) ((k : ℝ) - 2) F r = 0 := by
      intro r hr
      unfold density
      rw [finField_sq]
      simp only [S, Finset.sum_singleton, one_mul, f]
      have h0 : tent (dyA j) (dyB j) r = 0 := by
        simp only [mem_Icc, not_and_or, not_le] at hr
        rcases hr with h1 | h2
        · exact tent_eq_zero_of_le (dyA_lt_dyB j) h1.le
        · exact tent_eq_zero_of_ge (dyA_lt_dyB j) h2.le
      simp [h0]
    have hsub : Icc (dyA j) (dyB j) ⊆ Ici (1 : ℝ) := fun x hx =>
      le_trans (by linarith [two_lt_dyA j]) hx.1
    have hind : (Ici (1 : ℝ)).indicator (density (δ - 2) ((k : ℝ) - 2) F) =
        (Icc (dyA j) (dyB j)).indicator (density (δ - 2) ((k : ℝ) - 2) F) := by
      ext r
      by_cases hr : r ∈ Icc (dyA j) (dyB j)
      · simp [hr, hsub hr]
      · by_cases hr1 : r ∈ Ici (1 : ℝ)
        · simp [hr, hr1, hsupp r hr]
        · simp [hr, hr1]
    rw [← integral_indicator measurableSet_Ici, hind, integral_indicator measurableSet_Icc]
    have hint_Icc : IntegrableOn (density (δ - 2) ((k : ℝ) - 2) F) (Icc (dyA j) (dyB j)) :=
      hsol.2.1.2.2.mono_set hsub
    calc ∫ r in Icc (dyA j) (dyB j), density (δ - 2) ((k : ℝ) - 2) F r
        ≤ ∫ _r in Icc (dyA j) (dyB j), 256 * (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) := by
          refine setIntegral_mono_on hint_Icc continuous_const.integrableOn_Icc measurableSet_Icc ?_
          intro r hr
          unfold density
          rw [finField_sq]
          simp only [S, Finset.sum_singleton, one_mul, f]
          have hr1 : 1 ≤ r := le_trans (by linarith [two_lt_dyA j]) hr.1
          have hr3 : r ≤ 3 := hr.2.trans (dyB_le_three (by omega))
          have hr_pow : r ^ (-2 * (δ - 2) - 1) ≤ 256 := by
            have h1 : r ^ (-2 * (δ - 2) - 1) ≤ (3 : ℝ) ^ (-2 * (δ - 2) - 1) :=
              Real.rpow_le_rpow (by linarith) hr3 (by linarith [hδ.2])
            have h2 : (3 : ℝ) ^ (-2 * (δ - 2) - 1) ≤ (3 : ℝ) ^ (5 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hδ.1])
            have h3 : (3 : ℝ) ^ (5 : ℝ) = 243 := by
              rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
            linarith
          have ht1 : tent (dyA j) (dyB j) r ^ 2 ≤ 1 := by
            have h0 := tent_nonneg (dyA j) (dyB j) r
            have h1 := tent_le_one (dyA_lt_dyB j) r
            nlinarith
          have he_nn : 0 ≤ (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) :=
            Real.rpow_nonneg (one_add_eigen_pos _).le _
          have hsq_le : (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) * tent (dyA j) (dyB j) r ^ 2 ≤
              (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) := by nlinarith
          have h1 := mul_le_mul hr_pow hsq_le (by positivity) (by norm_num)
          linarith
      _ = 256 * (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) / (l : ℝ) := by
          rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul,
            max_eq_left (sub_nonneg.mpr (dyA_lt_dyB j).le)]
          have hlen : dyB j - dyA j = ((l : ℝ))⁻¹ := by unfold dyA dyB; simp [l]; ring
          rw [hlen]; ring
  have hF_norm : weightedNorm (δ - 2) ((k : ℝ) - 2) F ≤
      16 * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hF_norm_sq
    rw [Real.sqrt_sq (show 0 ≤ weightedNorm (δ - 2) ((k : ℝ) - 2) F from Real.sqrt_nonneg _)] at h1
    have h2 : Real.sqrt (256 * (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) / (l : ℝ)) =
        16 * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ) := by
      rw [Real.sqrt_div (mul_nonneg (by norm_num) (Real.rpow_nonneg (one_add_eigen_pos _).le _)),
        Real.sqrt_mul (by norm_num),
        show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (one_add_eigen_pos _).le]
      congr 2; ring
    linarith
  -- Lower bound 2^(-δ) * sobNorm α (u 2)
  have hu_lb : (1 + eigen (modeOf j)) ^ (α / 2) / (36 * (l : ℝ) ^ 2) ≤
      (2 : ℝ) ^ (-δ) * sobNorm α (u 2) := by
    have h2d : 1 ≤ (2 : ℝ) ^ (-δ) := Real.one_le_rpow one_le_two (by linarith [hδ.2])
    have hu_val := (mode_tent_values hj5).1
    have hsq_u : sq α (u 2) = (1 + eigen (modeOf j)) ^ α * (modeUf l (f j) 2) ^ 2 := by
      rw [finField_sq]; simp [S, l, f]
    have hsob_eq : sobNorm α (u 2) = (1 + eigen (modeOf j)) ^ (α / 2) * |modeUf l (f j) 2| := by
      unfold sobNorm
      rw [hsq_u, Real.sqrt_mul (Real.rpow_nonneg (one_add_eigen_pos _).le _),
        Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, ← Real.rpow_mul (one_add_eigen_pos _).le]
      congr 2; ring
    have hstep : (1 + eigen (modeOf j)) ^ (α / 2) / (36 * (l : ℝ) ^ 2) ≤ sobNorm α (u 2) := by
      rw [hsob_eq, div_eq_mul_inv]
      rw [one_div] at hu_val
      exact mul_le_mul_of_nonneg_left hu_val (Real.rpow_nonneg (one_add_eigen_pos _).le _)
    exact hstep.trans (le_mul_of_one_le_left (sobNorm_nonneg _ _) h2d)
  -- Compare LHS and RHS!
  have hratio : (l : ℝ) ^ γ * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ) ≤
      (1 + eigen (modeOf j)) ^ (α / 2) / (l : ℝ) ^ 2 := by
    have heig_ge : (l : ℝ) ^ 2 ≤ 1 + eigen (modeOf j) := by
      unfold eigen modeOf; dsimp only; simp only [l]
      have : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
      nlinarith
    have hpow_ge : ((l : ℝ) ^ 2) ^ ((α - ((k : ℝ) - 2)) / 2) ≤
        (1 + eigen (modeOf j)) ^ ((α - ((k : ℝ) - 2)) / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) heig_ge (by linarith)
    have hpow_l : ((l : ℝ) ^ 2) ^ ((α - ((k : ℝ) - 2)) / 2) = (l : ℝ) ^ (γ + 3 / 2) := by
      rw [← Real.rpow_natCast (l : ℝ) 2, ← Real.rpow_mul hl0.le]
      congr 1; simp only [γ]; norm_num; ring
    rw [hpow_l] at hpow_ge
    have hsplit : (1 + eigen (modeOf j)) ^ (α / 2) =
        (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) *
          (1 + eigen (modeOf j)) ^ ((α - ((k : ℝ) - 2)) / 2) := by
      rw [← Real.rpow_add (one_add_eigen_pos _)]; congr 1; ring
    rw [hsplit, div_le_div_iff₀ (Real.sqrt_pos.mpr hl0) (by positivity)]
    have hcalc : (l : ℝ) ^ γ * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) * (l : ℝ) ^ 2 =
        (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) * (l : ℝ) ^ (γ + 3 / 2) * Real.sqrt (l : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have h1 : (l : ℝ) ^ (γ + 3 / 2) * (l : ℝ) ^ (1 / 2 : ℝ) = (l : ℝ) ^ γ * (l : ℝ) ^ 2 := by
        rw [← Real.rpow_add hl0, ← Real.rpow_natCast (l : ℝ) 2, ← Real.rpow_add hl0]
        congr 1; norm_num; ring
      calc (l : ℝ) ^ γ * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) * (l : ℝ) ^ 2
          = (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) * ((l : ℝ) ^ γ * (l : ℝ) ^ 2) := by ring
        _ = (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) * ((l : ℝ) ^ (γ + 3 / 2) * (l : ℝ) ^ (1 / 2 : ℝ)) := by rw [h1]
        _ = _ := by ring
    rw [hcalc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg (one_add_eigen_pos _).le _))
      (Real.sqrt_nonneg _)
  have hC_le : C * weightedNorm (δ - 2) ((k : ℝ) - 2) F ≤
      max C 0 * (16 * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) := by
    have h1 : C * weightedNorm (δ - 2) ((k : ℝ) - 2) F ≤
        max C 0 * weightedNorm (δ - 2) ((k : ℝ) - 2) F :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left hF_norm (le_max_right C 0))
  have hpos_fac : 0 < (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ) :=
    div_pos (Real.rpow_pos_of_pos (one_add_eigen_pos _) _) (Real.sqrt_pos.mpr hl0)
  have hstrict : max C 0 * 16 * ((1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) <
      (l : ℝ) ^ γ / 36 * ((1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) := by
    refine mul_lt_mul_of_pos_right ?_ hpos_fac
    have : 36 * 16 * max C 0 < (l : ℝ) ^ γ := by linarith [hl_pow]
    linarith
  have hfinal_le : (l : ℝ) ^ γ / 36 * ((1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) ≤
      (1 + eigen (modeOf j)) ^ (α / 2) / (36 * (l : ℝ) ^ 2) := by
    have h1 := div_le_div_of_nonneg_right hratio (by norm_num : (0 : ℝ) ≤ 36)
    have h2 : (l : ℝ) ^ γ / 36 * ((1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) =
        ((l : ℝ) ^ γ * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) / 36 := by ring
    have h3 : ((1 + eigen (modeOf j)) ^ (α / 2) / (l : ℝ) ^ 2) / 36 =
        (1 + eigen (modeOf j)) ^ (α / 2) / (36 * (l : ℝ) ^ 2) := by ring
    linarith
  linarith [show max C 0 * (16 * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) =
    max C 0 * 16 * ((1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) by ring]

lemma part2_v_main (k : ℕ) (hk : 2 ≤ k) (δ : ℝ) (hδ : δ ∈ Ioo (-1 : ℝ) 0)
    (β : ℝ) (hβ : (k : ℝ) - 3 / 2 < β) (C : ℝ) :
    ∃ (u v w F : FieldR) (g : Slice) (s : ℝ),
      IsSolution k δ u v w F g ∧ s ∈ Ici (1 : ℝ) ∧ sob β (v s) ∧
      C * (weightedNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g) <
        s ^ (-δ + 1) * sobNorm β (v s) := by
  set γ : ℝ := β - ((k : ℝ) - 3 / 2)
  have hγ : 0 < γ := by simp only [γ]; linarith
  set M₀ : ℝ := 36 * 16 * max C 0 + 1
  have hM₀ : 0 < M₀ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (M₀ ^ (1 / γ))
  set j : ℕ := max 5 N
  have hj5 : 5 ≤ j := le_max_left _ _
  set l : ℕ := 2 ^ j
  have hl_gt : M₀ ^ (1 / γ) < (l : ℝ) := by
    have hNj : N ≤ j := le_max_right _ _
    have hj_lt : j < 2 ^ j := Nat.lt_two_pow_self
    have h1 : (N : ℝ) < (l : ℝ) := by exact_mod_cast lt_of_le_of_lt hNj hj_lt
    linarith
  have hl_pow : M₀ < (l : ℝ) ^ γ := by
    have h1 := Real.rpow_lt_rpow (by positivity) hl_gt hγ
    rw [← Real.rpow_mul hM₀.le, one_div_mul_cancel hγ.ne', Real.rpow_one] at h1
    exact h1
  set S : Finset ℕ := {j}
  set f : ℕ → ℝ → ℝ := fun m => tent (dyA m) (dyB m)
  set F : FieldR := finField S (fun m r => 1 * f m r)
  set u : FieldR := finField S (fun m r => 1 * modeUf (2 ^ m) (f m) r)
  set v : FieldR := finField S (fun m r => 1 * modeVf (2 ^ m) (f m) r)
  set w : FieldR := finField S (fun m r => 1 * modeWf (2 ^ m) (f m) r)
  have hsol := (finModes_isSolution (k := k) hδ S (fun m hm => by
    simp only [S, Finset.mem_singleton] at hm; rw [hm]; exact hj5) (fun _ => 1)).1
  refine ⟨u, v, w, F, fun _ => 0, 2, hsol, by simp, finField_sob S _ _ _, ?_⟩
  have hsob0 : sobNorm (k : ℝ) (fun _ => 0) = 0 := by
    simp [sobNorm, OMA.S_mo_469935_c3.sq, energy]
  rw [hsob0, add_zero]
  have hl0 : (0 : ℝ) < (l : ℝ) := by positivity
  have hF_norm_sq : weightedNorm (δ - 2) ((k : ℝ) - 2) F ^ 2 ≤
      256 * (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) / (l : ℝ) := by
    have hd_nn : ∀ r ∈ Ici (1 : ℝ), 0 ≤ density (δ - 2) ((k : ℝ) - 2) F r := fun r hr =>
      mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one hr) _) (sq_nonneg' _ _)
    rw [weightedNorm, Real.sq_sqrt (setIntegral_nonneg measurableSet_Ici hd_nn)]
    have hsupp : ∀ r, r ∉ Icc (dyA j) (dyB j) → density (δ - 2) ((k : ℝ) - 2) F r = 0 := by
      intro r hr
      unfold density
      rw [finField_sq]
      simp only [S, Finset.sum_singleton, one_mul, f]
      have h0 : tent (dyA j) (dyB j) r = 0 := by
        simp only [mem_Icc, not_and_or, not_le] at hr
        rcases hr with h1 | h2
        · exact tent_eq_zero_of_le (dyA_lt_dyB j) h1.le
        · exact tent_eq_zero_of_ge (dyA_lt_dyB j) h2.le
      simp [h0]
    have hsub : Icc (dyA j) (dyB j) ⊆ Ici (1 : ℝ) := fun x hx =>
      le_trans (by linarith [two_lt_dyA j]) hx.1
    have hind : (Ici (1 : ℝ)).indicator (density (δ - 2) ((k : ℝ) - 2) F) =
        (Icc (dyA j) (dyB j)).indicator (density (δ - 2) ((k : ℝ) - 2) F) := by
      ext r
      by_cases hr : r ∈ Icc (dyA j) (dyB j)
      · simp [hr, hsub hr]
      · by_cases hr1 : r ∈ Ici (1 : ℝ)
        · simp [hr, hr1, hsupp r hr]
        · simp [hr, hr1]
    rw [← integral_indicator measurableSet_Ici, hind, integral_indicator measurableSet_Icc]
    have hint_Icc : IntegrableOn (density (δ - 2) ((k : ℝ) - 2) F) (Icc (dyA j) (dyB j)) :=
      hsol.2.1.2.2.mono_set hsub
    calc ∫ r in Icc (dyA j) (dyB j), density (δ - 2) ((k : ℝ) - 2) F r
        ≤ ∫ _r in Icc (dyA j) (dyB j), 256 * (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) := by
          refine setIntegral_mono_on hint_Icc continuous_const.integrableOn_Icc measurableSet_Icc ?_
          intro r hr
          unfold density
          rw [finField_sq]
          simp only [S, Finset.sum_singleton, one_mul, f]
          have hr1 : 1 ≤ r := le_trans (by linarith [two_lt_dyA j]) hr.1
          have hr3 : r ≤ 3 := hr.2.trans (dyB_le_three (by omega))
          have hr_pow : r ^ (-2 * (δ - 2) - 1) ≤ 256 := by
            have h1 : r ^ (-2 * (δ - 2) - 1) ≤ (3 : ℝ) ^ (-2 * (δ - 2) - 1) :=
              Real.rpow_le_rpow (by linarith) hr3 (by linarith [hδ.2])
            have h2 : (3 : ℝ) ^ (-2 * (δ - 2) - 1) ≤ (3 : ℝ) ^ (5 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hδ.1])
            have h3 : (3 : ℝ) ^ (5 : ℝ) = 243 := by
              rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
            linarith
          have ht1 : tent (dyA j) (dyB j) r ^ 2 ≤ 1 := by
            have h0 := tent_nonneg (dyA j) (dyB j) r
            have h1 := tent_le_one (dyA_lt_dyB j) r
            nlinarith
          have he_nn : 0 ≤ (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) :=
            Real.rpow_nonneg (one_add_eigen_pos _).le _
          have hsq_le : (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) * tent (dyA j) (dyB j) r ^ 2 ≤
              (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) := by nlinarith
          have h1 := mul_le_mul hr_pow hsq_le (by positivity) (by norm_num)
          linarith
      _ = 256 * (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) / (l : ℝ) := by
          rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul,
            max_eq_left (sub_nonneg.mpr (dyA_lt_dyB j).le)]
          have hlen : dyB j - dyA j = ((l : ℝ))⁻¹ := by unfold dyA dyB; simp [l]; ring
          rw [hlen]; ring
  have hF_norm : weightedNorm (δ - 2) ((k : ℝ) - 2) F ≤
      16 * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hF_norm_sq
    rw [Real.sqrt_sq (show 0 ≤ weightedNorm (δ - 2) ((k : ℝ) - 2) F from Real.sqrt_nonneg _)] at h1
    have h2 : Real.sqrt (256 * (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) / (l : ℝ)) =
        16 * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ) := by
      rw [Real.sqrt_div (mul_nonneg (by norm_num) (Real.rpow_nonneg (one_add_eigen_pos _).le _)),
        Real.sqrt_mul (by norm_num),
        show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (one_add_eigen_pos _).le]
      congr 2; ring
    linarith
  have hv_lb : (1 + eigen (modeOf j)) ^ (β / 2) / (36 * (l : ℝ)) ≤
      (2 : ℝ) ^ (-δ + 1) * sobNorm β (v 2) := by
    have h2d : 1 ≤ (2 : ℝ) ^ (-δ + 1) := Real.one_le_rpow one_le_two (by linarith [hδ.2])
    have hv_val := (mode_tent_values hj5).2.1
    have hsq_v : sq β (v 2) = (1 + eigen (modeOf j)) ^ β * (modeVf l (f j) 2) ^ 2 := by
      rw [finField_sq]; simp [S, l, f]
    have hsob_eq : sobNorm β (v 2) = (1 + eigen (modeOf j)) ^ (β / 2) * |modeVf l (f j) 2| := by
      unfold sobNorm
      rw [hsq_v, Real.sqrt_mul (Real.rpow_nonneg (one_add_eigen_pos _).le _),
        Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, ← Real.rpow_mul (one_add_eigen_pos _).le]
      congr 2; ring
    have hstep : (1 + eigen (modeOf j)) ^ (β / 2) / (36 * (l : ℝ)) ≤ sobNorm β (v 2) := by
      rw [hsob_eq, div_eq_mul_inv]
      rw [one_div] at hv_val
      exact mul_le_mul_of_nonneg_left hv_val (Real.rpow_nonneg (one_add_eigen_pos _).le _)
    exact hstep.trans (le_mul_of_one_le_left (sobNorm_nonneg _ _) h2d)
  have hratio : (l : ℝ) ^ γ * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ) ≤
      (1 + eigen (modeOf j)) ^ (β / 2) / (l : ℝ) := by
    have heig_ge : (l : ℝ) ^ 2 ≤ 1 + eigen (modeOf j) := by
      unfold eigen modeOf; dsimp only; simp only [l]
      have : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
      nlinarith
    have hpow_ge : ((l : ℝ) ^ 2) ^ ((β - ((k : ℝ) - 2)) / 2) ≤
        (1 + eigen (modeOf j)) ^ ((β - ((k : ℝ) - 2)) / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) heig_ge (by linarith)
    have hpow_l : ((l : ℝ) ^ 2) ^ ((β - ((k : ℝ) - 2)) / 2) = (l : ℝ) ^ (γ + 1 / 2) := by
      rw [← Real.rpow_natCast (l : ℝ) 2, ← Real.rpow_mul hl0.le]
      congr 1; simp only [γ]; norm_num; ring
    rw [hpow_l] at hpow_ge
    have hsplit : (1 + eigen (modeOf j)) ^ (β / 2) =
        (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) *
          (1 + eigen (modeOf j)) ^ ((β - ((k : ℝ) - 2)) / 2) := by
      rw [← Real.rpow_add (one_add_eigen_pos _)]; congr 1; ring
    rw [hsplit, div_le_div_iff₀ (Real.sqrt_pos.mpr hl0) hl0]
    have hcalc : (l : ℝ) ^ γ * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) * (l : ℝ) =
        (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) * (l : ℝ) ^ (γ + 1 / 2) * Real.sqrt (l : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have h1 : (l : ℝ) ^ (γ + 1 / 2) * (l : ℝ) ^ (1 / 2 : ℝ) = (l : ℝ) ^ γ * (l : ℝ) := by
        have h2 : (l : ℝ) ^ γ * (l : ℝ) = (l : ℝ) ^ γ * (l : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        rw [h2, ← Real.rpow_add hl0, ← Real.rpow_add hl0]
        congr 1; ring
      calc (l : ℝ) ^ γ * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) * (l : ℝ)
          = (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) * ((l : ℝ) ^ γ * (l : ℝ)) := by ring
        _ = (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) * ((l : ℝ) ^ (γ + 1 / 2) * (l : ℝ) ^ (1 / 2 : ℝ)) := by rw [h1]
        _ = _ := by ring
    rw [hcalc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg (one_add_eigen_pos _).le _))
      (Real.sqrt_nonneg _)
  have hC_le : C * weightedNorm (δ - 2) ((k : ℝ) - 2) F ≤
      max C 0 * (16 * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) := by
    have h1 : C * weightedNorm (δ - 2) ((k : ℝ) - 2) F ≤
        max C 0 * weightedNorm (δ - 2) ((k : ℝ) - 2) F :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left hF_norm (le_max_right C 0))
  have hpos_fac : 0 < (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ) :=
    div_pos (Real.rpow_pos_of_pos (one_add_eigen_pos _) _) (Real.sqrt_pos.mpr hl0)
  have hstrict : max C 0 * 16 * ((1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) <
      (l : ℝ) ^ γ / 36 * ((1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) := by
    refine mul_lt_mul_of_pos_right ?_ hpos_fac
    have : 36 * 16 * max C 0 < (l : ℝ) ^ γ := by linarith [hl_pow]
    linarith
  have hfinal_le : (l : ℝ) ^ γ / 36 * ((1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) ≤
      (1 + eigen (modeOf j)) ^ (β / 2) / (36 * (l : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right hratio (by norm_num : (0 : ℝ) ≤ 36)
    have h2 : (l : ℝ) ^ γ / 36 * ((1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) =
        ((l : ℝ) ^ γ * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) / 36 := by ring
    have h3 : ((1 + eigen (modeOf j)) ^ (β / 2) / (l : ℝ)) / 36 =
        (1 + eigen (modeOf j)) ^ (β / 2) / (36 * (l : ℝ)) := by ring
    linarith
  linarith [show max C 0 * (16 * (1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) =
    max C 0 * 16 * ((1 + eigen (modeOf j)) ^ (((k : ℝ) - 2) / 2) / Real.sqrt (l : ℝ)) by ring]

lemma part4_main (k : ℕ) (hk : 2 ≤ k) (δ : ℝ) (hδ : δ ∈ Ioo (-1 : ℝ) 0) (C : ℝ) :
    ∃ (u v w F : FieldR) (g : Slice) (r : ℝ),
      IsSolution k δ u v w F g ∧
      contMem (δ - 2) ((k : ℝ) - 2) F ∧
      (∀ i, ∀ t ∈ Ioi (1 : ℝ), HasDerivAt (fun x => v x i) (w t i) t) ∧
      (∀ t ∈ Ici (1 : ℝ), ∀ i,
        t ^ 2 * w t i + 2 * t * v t i - eigen i * u t i = t ^ 2 * F t i) ∧
      r ∈ Ici (1 : ℝ) ∧
      sob (k : ℝ) (u r) ∧ sob ((k : ℝ) - 1) (v r) ∧ sob ((k : ℝ) - 2) (w r) ∧
      let rhs :=
        weightedNorm (δ - 2) ((k : ℝ) - 2) F +
          contNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) g
      C * rhs < r ^ (-δ) * sobNorm (k : ℝ) (u r) ∧
      C * rhs < r ^ (-δ + 1) * sobNorm ((k : ℝ) - 1) (v r) ∧
      C * rhs < r ^ (-δ + 2) * sobNorm ((k : ℝ) - 2) (w r) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((288 * 43 * max C 0 + 1) ^ 2)
  set S : Finset ℕ := Finset.Ico 5 (5 + N)
  have hS5 : ∀ j ∈ S, 5 ≤ j := fun j hj => (Finset.mem_Ico.mp hj).1
  have hScard : S.card = N := by simp [S]
  set f : ℕ → ℝ → ℝ := fun j => tent (dyA j) (dyB j)
  set c : ℕ → ℝ := fun j => (1 + eigen (modeOf j)) ^ (-((k : ℝ) - 2) / 2)
  set F : FieldR := finField S (fun j r => c j * f j r)
  set u : FieldR := finField S (fun j r => c j * modeUf (2 ^ j) (f j) r)
  set v : FieldR := finField S (fun j r => c j * modeVf (2 ^ j) (f j) r)
  set w : FieldR := finField S (fun j r => c j * modeWf (2 ^ j) (f j) r)
  have ⟨hsol, hdv, hpde⟩ := finModes_isSolution (k := k) hδ S hS5 c
  have hc_sq : ∀ j, (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) * c j ^ 2 = 1 := by
    intro j
    simp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (one_add_eigen_pos _).le,
      ← Real.rpow_add (one_add_eigen_pos _)]
    have : ((k : ℝ) - 2) + -((k : ℝ) - 2) / 2 * ((2 : ℕ) : ℝ) = 0 := by norm_num
    rw [this, Real.rpow_zero]
  have hF_sq_le1 : ∀ r : ℝ, sq ((k : ℝ) - 2) (F r) ≤ 1 := by
    intro r
    rw [finField_sq]
    have hsum_eq : ∑ j ∈ S, (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) * (c j * f j r) ^ 2 =
        ∑ j ∈ S, f j r ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← mul_assoc, hc_sq j, one_mul]
    rw [hsum_eq]
    by_cases hex : ∃ j₀ ∈ S, f j₀ r ≠ 0
    · obtain ⟨j₀, hj₀, hne⟩ := hex
      rw [Finset.sum_eq_single j₀]
      · have h0 := tent_nonneg (dyA j₀) (dyB j₀) r
        have h1 := tent_le_one (dyA_lt_dyB j₀) r
        nlinarith
      · intro j _ hjj₀
        rcases dy_tent_disjoint hjj₀ r with h0 | h0
        · simp [f, h0]
        · exact absurd h0 hne
      · intro hnot; exact absurd hj₀ hnot
    · push Not at hex
      have : ∑ j ∈ S, f j r ^ 2 = 0 := Finset.sum_eq_zero fun j hj => by simp [hex j hj]
      linarith
  have hF_zero_out : ∀ r, r ≤ 2 ∨ 3 ≤ r → sq ((k : ℝ) - 2) (F r) = 0 := by
    intro r hr
    rw [finField_sq]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj1 : 1 ≤ j := by have := hS5 j hj; omega
    have h0 : f j r = 0 := by
      rcases hr with h2 | h3
      · exact tent_eq_zero_of_le (dyA_lt_dyB j) (by linarith [two_lt_dyA j])
      · exact tent_eq_zero_of_ge (dyA_lt_dyB j) ((dyB_le_three hj1).trans h3)
    simp [h0]
  have hF_cont_bd : ∀ r ∈ Ici (1 : ℝ), r ^ (-(δ - 2)) * sobNorm ((k : ℝ) - 2) (F r) ≤ 27 := by
    intro r hr
    by_cases hr3 : 3 ≤ r
    · have h0 : sobNorm ((k : ℝ) - 2) (F r) = 0 := by
        unfold sobNorm; rw [hF_zero_out r (Or.inr hr3), Real.sqrt_zero]
      rw [h0, mul_zero]; norm_num
    · push Not at hr3
      have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
      have hr_pow : r ^ (-(δ - 2)) ≤ 27 := by
        have h1 : r ^ (-(δ - 2)) ≤ (3 : ℝ) ^ (-(δ - 2)) :=
          Real.rpow_le_rpow hr0.le hr3.le (by linarith [hδ.2])
        have h2 : (3 : ℝ) ^ (-(δ - 2)) ≤ (3 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hδ.1])
        have h3 : (3 : ℝ) ^ (3 : ℝ) = 27 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        linarith
      have hsn : sobNorm ((k : ℝ) - 2) (F r) ≤ 1 := by
        unfold sobNorm
        calc Real.sqrt (sq ((k : ℝ) - 2) (F r)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hF_sq_le1 r)
          _ = 1 := Real.sqrt_one
      have h1 := mul_le_mul hr_pow hsn (sobNorm_nonneg _ _) (by norm_num)
      linarith
  have hF_contMem : contMem (δ - 2) ((k : ℝ) - 2) F := by
    refine ⟨fun r _ => finField_sob S _ _ r, ?_, 27, hF_cont_bd⟩
    intro r hr ε hε
    have hdiff_eq : ∀ t : ℝ, sq ((k : ℝ) - 2) (fun i => F t i - F r i) =
        ∑ j ∈ S, (f j t - f j r) ^ 2 := by
      intro t
      have hsub : (fun i => F t i - F r i) = finField S (fun j x => c j * (f j x - f j r)) t := by
        ext i
        by_cases hmem : ∃ j ∈ S, i = modeOf j
        · obtain ⟨j, hj, rfl⟩ := hmem
          simp only [F, finField_apply_modeOf hj]; ring
        · push Not at hmem
          simp only [F, finField_apply_other hmem]; ring
      rw [hsub, finField_sq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← mul_assoc, hc_sq j, one_mul]
    have hcont_sum : Continuous (fun t : ℝ => ∑ j ∈ S, (f j t - f j r) ^ 2) := by
      refine continuous_finsetSum S fun j _ => ?_
      exact ((tent_continuous _ _).sub continuous_const).pow 2
    obtain ⟨η, hη, hball⟩ := Metric.continuous_iff.mp hcont_sum r (ε ^ 2) (by positivity)
    refine ⟨η, hη, fun t _ htr => ?_⟩
    have hlt := hball t (by simpa [Real.dist_eq] using htr)
    have h0 : ∑ j ∈ S, (f j r - f j r) ^ 2 = 0 := by simp
    rw [h0, Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)] at hlt
    unfold sobNorm
    rw [hdiff_eq t]
    calc Real.sqrt (∑ j ∈ S, (f j t - f j r) ^ 2) < Real.sqrt (ε ^ 2) :=
          Real.sqrt_lt_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _) hlt
      _ = ε := Real.sqrt_sq hε.le
  have hF_cnorm : contNorm (δ - 2) ((k : ℝ) - 2) F ≤ 27 := by
    apply csSup_le
    · exact ⟨_, ⟨1, by simp, rfl⟩⟩
    · rintro _ ⟨r, hr, rfl⟩; exact hF_cont_bd r hr
  have hF_wnorm : weightedNorm (δ - 2) ((k : ℝ) - 2) F ≤ 16 := by
    have hd_nn : ∀ r ∈ Ici (1 : ℝ), 0 ≤ density (δ - 2) ((k : ℝ) - 2) F r := fun r hr =>
      mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one hr) _) (sq_nonneg' _ _)
    have hint_le : ∫ r in Ici (1 : ℝ), density (δ - 2) ((k : ℝ) - 2) F r ≤ 256 := by
      have hsub : Icc (2 : ℝ) 3 ⊆ Ici (1 : ℝ) := fun x hx => mem_Ici.mpr (by linarith [hx.1])
      have hind : (Ici (1 : ℝ)).indicator (density (δ - 2) ((k : ℝ) - 2) F) =
          (Icc (2 : ℝ) 3).indicator (density (δ - 2) ((k : ℝ) - 2) F) := by
        ext r
        by_cases hr : r ∈ Icc (2 : ℝ) 3
        · simp [hr, hsub hr]
        · by_cases hr1 : r ∈ Ici (1 : ℝ)
          · have h0 : density (δ - 2) ((k : ℝ) - 2) F r = 0 := by
              unfold density
              simp only [mem_Icc, not_and_or, not_le] at hr
              rw [hF_zero_out r (hr.imp le_of_lt le_of_lt), mul_zero]
            simp [hr, hr1, h0]
          · simp [hr, hr1]
      rw [← integral_indicator measurableSet_Ici, hind, integral_indicator measurableSet_Icc]
      have hint_Icc := hsol.2.1.2.2.mono_set hsub
      calc ∫ r in Icc (2 : ℝ) 3, density (δ - 2) ((k : ℝ) - 2) F r
          ≤ ∫ _r in Icc (2 : ℝ) 3, (256 : ℝ) := by
            refine setIntegral_mono_on hint_Icc continuous_const.integrableOn_Icc measurableSet_Icc ?_
            intro r hr
            unfold density
            have hr_pow : r ^ (-2 * (δ - 2) - 1) ≤ 256 := by
              have h1 : r ^ (-2 * (δ - 2) - 1) ≤ (3 : ℝ) ^ (-2 * (δ - 2) - 1) :=
                Real.rpow_le_rpow (by linarith [hr.1]) hr.2 (by linarith [hδ.2])
              have h2 : (3 : ℝ) ^ (-2 * (δ - 2) - 1) ≤ (3 : ℝ) ^ (5 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hδ.1])
              have h3 : (3 : ℝ) ^ (5 : ℝ) = 243 := by
                rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
              linarith
            have h1 := mul_le_mul hr_pow (hF_sq_le1 r) (sq_nonneg' _ _) (by norm_num)
            linarith
        _ = 256 := by
            rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
            norm_num
    unfold weightedNorm
    calc Real.sqrt (∫ r in Ici (1 : ℝ), density (δ - 2) ((k : ℝ) - 2) F r)
        ≤ Real.sqrt 256 := Real.sqrt_le_sqrt hint_le
      _ = 16 := by rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsob0 : sobNorm (k : ℝ) (fun _ => 0) = 0 := by
    simp [sobNorm, OMA.S_mo_469935_c3.sq, energy]
  set rhs : ℝ := weightedNorm (δ - 2) ((k : ℝ) - 2) F +
    contNorm (δ - 2) ((k : ℝ) - 2) F + sobNorm (k : ℝ) (fun _ => 0)
  have hrhs_nn : 0 ≤ rhs := add_nonneg (add_nonneg (Real.sqrt_nonneg _) (contNorm_nonneg hF_contMem))
    (sobNorm_nonneg _ _)
  have hrhs_le : rhs ≤ 43 := by simp only [rhs, hsob0]; linarith
  have hCrhs_lt : C * rhs < Real.sqrt (N : ℝ) / 288 := by
    have h1 : C * rhs ≤ max C 0 * 43 := by
      calc C * rhs ≤ max C 0 * rhs := mul_le_mul_of_nonneg_right (le_max_left C 0) hrhs_nn
        _ ≤ max C 0 * 43 := mul_le_mul_of_nonneg_left hrhs_le (le_max_right C 0)
    have h2 : 288 * 43 * max C 0 + 1 < Real.sqrt (N : ℝ) := by
      have hrt := Real.sqrt_lt_sqrt (by positivity) hN
      rwa [Real.sqrt_sq (by positivity)] at hrt
    linarith
  -- Lower bound all three norms at r = 2 by √N / 288!
  have h2d0 : 1 ≤ (2 : ℝ) ^ (-δ) := Real.one_le_rpow one_le_two (by linarith [hδ.2])
  have h2d1 : 1 ≤ (2 : ℝ) ^ (-δ + 1) := Real.one_le_rpow one_le_two (by linarith [hδ.2])
  have h2d2 : 1 ≤ (2 : ℝ) ^ (-δ + 2) := Real.one_le_rpow one_le_two (by linarith [hδ.2])
  have hu2_lb : Real.sqrt (N : ℝ) / 288 ≤ (2 : ℝ) ^ (-δ) * sobNorm (k : ℝ) (u 2) := by
    have hsq : (N : ℝ) / 288 ^ 2 ≤ sq (k : ℝ) (u 2) := by
      rw [finField_sq]
      have hterm : ∀ j ∈ S, (1 / 288 : ℝ) ^ 2 ≤
          (1 + eigen (modeOf j)) ^ (k : ℝ) * (c j * modeUf (2 ^ j) (f j) 2) ^ 2 := by
        intro j hj
        have hsplit : (1 + eigen (modeOf j)) ^ (k : ℝ) =
            (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) * (1 + eigen (modeOf j)) ^ 2 := by
          rw [← Real.rpow_natCast (1 + eigen (modeOf j)) 2, ← Real.rpow_add (one_add_eigen_pos _)]
          congr 1; norm_num
        rw [hsplit, mul_pow]
        have heq : (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) * (1 + eigen (modeOf j)) ^ 2 *
            (c j ^ 2 * modeUf (2 ^ j) (f j) 2 ^ 2) =
            ((1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) * c j ^ 2) *
              ((1 + eigen (modeOf j)) ^ 2 * modeUf (2 ^ j) (f j) 2 ^ 2) := by ring
        rw [heq, hc_sq j, one_mul]
        have hu_val := (mode_tent_values (hS5 j hj)).1
        have hl0 : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        have heig_ge : (((2 ^ j : ℕ) : ℝ) ^ 2) ^ 2 ≤ (1 + eigen (modeOf j)) ^ 2 := by
          refine pow_le_pow_left₀ (sq_nonneg _) ?_ 2
          unfold eigen modeOf; dsimp only; nlinarith
        have hsq_u : (1 / (36 * ((2 ^ j : ℕ) : ℝ) ^ 2)) ^ 2 ≤ modeUf (2 ^ j) (f j) 2 ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hu_val 2
          rwa [sq_abs] at this
        have hprod := mul_le_mul heig_ge hsq_u (by positivity) (sq_nonneg _)
        have hcalc : (((2 ^ j : ℕ) : ℝ) ^ 2) ^ 2 * (1 / (36 * ((2 ^ j : ℕ) : ℝ) ^ 2)) ^ 2 =
            (1 / 36 : ℝ) ^ 2 := by field_simp [hl0.ne']
        rw [hcalc] at hprod
        have : (1 / 288 : ℝ) ^ 2 ≤ (1 / 36 : ℝ) ^ 2 := by norm_num
        linarith
      calc (N : ℝ) / 288 ^ 2 = ∑ _j ∈ S, (1 / 288 : ℝ) ^ 2 := by
            rw [Finset.sum_const, hScard, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum hterm
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (by norm_num)] at hrt
    exact hrt.trans (le_mul_of_one_le_left (sobNorm_nonneg _ _) h2d0)
  have hv2_lb : Real.sqrt (N : ℝ) / 288 ≤ (2 : ℝ) ^ (-δ + 1) * sobNorm ((k : ℝ) - 1) (v 2) := by
    have hsq : (N : ℝ) / 288 ^ 2 ≤ sq ((k : ℝ) - 1) (v 2) := by
      rw [finField_sq]
      have hterm : ∀ j ∈ S, (1 / 288 : ℝ) ^ 2 ≤
          (1 + eigen (modeOf j)) ^ ((k : ℝ) - 1) * (c j * modeVf (2 ^ j) (f j) 2) ^ 2 := by
        intro j hj
        have hsplit : (1 + eigen (modeOf j)) ^ ((k : ℝ) - 1) =
            (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) * (1 + eigen (modeOf j)) := by
          have h1 : (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) * (1 + eigen (modeOf j)) =
              (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) * (1 + eigen (modeOf j)) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          rw [h1, ← Real.rpow_add (one_add_eigen_pos _)]; congr 1; ring
        rw [hsplit, mul_pow]
        have heq : (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) * (1 + eigen (modeOf j)) *
            (c j ^ 2 * modeVf (2 ^ j) (f j) 2 ^ 2) =
            ((1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) * c j ^ 2) *
              ((1 + eigen (modeOf j)) * modeVf (2 ^ j) (f j) 2 ^ 2) := by ring
        rw [heq, hc_sq j, one_mul]
        have hv_val := (mode_tent_values (hS5 j hj)).2.1
        have hl0 : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        have heig_ge : ((2 ^ j : ℕ) : ℝ) ^ 2 ≤ 1 + eigen (modeOf j) := by
          unfold eigen modeOf; dsimp only; nlinarith
        have hsq_v : (1 / (36 * ((2 ^ j : ℕ) : ℝ))) ^ 2 ≤ modeVf (2 ^ j) (f j) 2 ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hv_val 2
          rwa [sq_abs] at this
        have hprod := mul_le_mul heig_ge hsq_v (by positivity) (one_add_eigen_pos _).le
        have hcalc : ((2 ^ j : ℕ) : ℝ) ^ 2 * (1 / (36 * ((2 ^ j : ℕ) : ℝ))) ^ 2 =
            (1 / 36 : ℝ) ^ 2 := by field_simp [hl0.ne']
        rw [hcalc] at hprod
        have : (1 / 288 : ℝ) ^ 2 ≤ (1 / 36 : ℝ) ^ 2 := by norm_num
        linarith
      calc (N : ℝ) / 288 ^ 2 = ∑ _j ∈ S, (1 / 288 : ℝ) ^ 2 := by
            rw [Finset.sum_const, hScard, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum hterm
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (by norm_num)] at hrt
    exact hrt.trans (le_mul_of_one_le_left (sobNorm_nonneg _ _) h2d1)
  have hw2_lb : Real.sqrt (N : ℝ) / 288 ≤ (2 : ℝ) ^ (-δ + 2) * sobNorm ((k : ℝ) - 2) (w 2) := by
    have hsq : (N : ℝ) / 288 ^ 2 ≤ sq ((k : ℝ) - 2) (w 2) := by
      rw [finField_sq]
      have hterm : ∀ j ∈ S, (1 / 288 : ℝ) ^ 2 ≤
          (1 + eigen (modeOf j)) ^ ((k : ℝ) - 2) * (c j * modeWf (2 ^ j) (f j) 2) ^ 2 := by
        intro j hj
        rw [mul_pow, ← mul_assoc, hc_sq j, one_mul]
        have hw_val := (mode_tent_values (hS5 j hj)).2.2
        have := pow_le_pow_left₀ (by norm_num) hw_val 2
        rwa [sq_abs] at this
      calc (N : ℝ) / 288 ^ 2 = ∑ _j ∈ S, (1 / 288 : ℝ) ^ 2 := by
            rw [Finset.sum_const, hScard, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum hterm
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (by norm_num)] at hrt
    exact hrt.trans (le_mul_of_one_le_left (sobNorm_nonneg _ _) h2d2)
  refine ⟨u, v, w, F, fun _ => 0, 2, hsol, hF_contMem, hdv, hpde, by simp,
    finField_sob S _ _ _, finField_sob S _ _ _, finField_sob S _ _ _, ?_⟩
  exact ⟨lt_of_lt_of_le hCrhs_lt hu2_lb, lt_of_lt_of_le hCrhs_lt hv2_lb,
    lt_of_lt_of_le hCrhs_lt hw2_lb⟩

end
end OMA.P_mo_469935_c3

theorem OMA.solution : type_of% @OMA.S_mo_469935_c3.main := fun k hk δ hδ =>
  ⟨OMA.P_mo_469935_c3.part1_main k hk δ hδ,
   OMA.P_mo_469935_c3.part2_u_main k hk δ hδ,
   OMA.P_mo_469935_c3.part2_v_main k hk δ hδ,
   OMA.P_mo_469935_c3.part3_main k hk δ hδ,
   OMA.P_mo_469935_c3.part4_main k hk δ hδ⟩
