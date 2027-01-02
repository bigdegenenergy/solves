import OMAStatements.S_mo_396240_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_396240_c2

namespace OMA.P_mo_396240_c2

open Polynomial Finset MeasureTheory

noncomputable section

private def kern (m : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ range m, (-(u ^ 2 / 2)) ^ k / (k.factorial : ℝ)

private def exactF : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ
  | 0, _, _, _ => 1
  | n + 1, l, u, s =>
    if l 0 ≤ u 0 then
      ∫ t in Set.Icc (l 0) (u 0),
        Real.exp (-(t - s) ^ 2 / 2) * exactF n (l ∘ Fin.succ) (u ∘ Fin.succ) t
    else 0

private lemma natDegree_transfer_le (m : ℕ) (a b : ℝ) (p : ℝ[X]) :
    (transfer m a b p).natDegree ≤ 2 * m := by
  unfold transfer
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  rw [mem_range] at hk
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  calc
    ((-X : ℝ[X]) ^ (2 * k - j)).natDegree
        ≤ (2 * k - j) * (-X : ℝ[X]).natDegree := natDegree_pow_le
    _ ≤ (2 * k - j) * 1 := by
        gcongr
        rw [natDegree_neg]
        exact natDegree_X_le
    _ = 2 * k - j := mul_one _
    _ ≤ 2 * m := by omega

private lemma natDegree_sweep_le (m n : ℕ) (l u : Fin n → ℝ) :
    (sweep m n l u).natDegree ≤ 2 * m := by
  cases n with
  | zero => simp [sweep]
  | succ n => exact natDegree_transfer_le m (l 0) (u 0) _

private lemma mass_eq_setIntegral (a b : ℝ) (p : ℝ[X]) :
    mass a b p = if a ≤ b then ∫ t in Set.Icc a b, p.eval t else 0 := by
  unfold mass
  split_ifs with h
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
    have heq : (fun t : ℝ => p.eval t) =
        fun t : ℝ => ∑ i ∈ range (p.natDegree + 1), p.coeff i * t ^ i := by
      ext t
      exact p.eval_eq_sum_range t
    rw [heq, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
    · intro i _
      exact ((continuous_pow i).const_mul _).intervalIntegrable a b
  · rfl

private lemma eval_transfer (m : ℕ) (a b : ℝ) (p : ℝ[X]) (s : ℝ) :
    (transfer m a b p).eval s =
      if a ≤ b then ∫ t in Set.Icc a b, kern m (t - s) * p.eval t else 0 := by
  unfold transfer
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_neg, eval_X]
  split_ifs with h
  · have hmass : ∀ j : ℕ, mass a b (X ^ j * p) = ∫ t in Set.Icc a b, t ^ j * p.eval t := by
      intro j
      rw [mass_eq_setIntegral, if_pos h]
      simp [eval_mul, eval_pow, eval_X]
    simp_rw [hmass]
    have hint : ∀ k j : ℕ,
        IntegrableOn (fun t : ℝ => t ^ j * p.eval t) (Set.Icc a b) := by
      intro k j
      exact ((continuous_pow j).mul p.continuous).continuousOn.integrableOn_compact
        isCompact_Icc
    have hinner : ∀ k : ℕ,
        ∑ j ∈ range (2 * k + 1),
          (∫ t in Set.Icc a b, t ^ j * p.eval t) * ((2 * k).choose j : ℝ) * (-s) ^ (2 * k - j) =
        ∫ t in Set.Icc a b, (t - s) ^ (2 * k) * p.eval t := by
      intro k
      calc
        ∑ j ∈ range (2 * k + 1),
            (∫ t in Set.Icc a b, t ^ j * p.eval t) * ((2 * k).choose j : ℝ) * (-s) ^ (2 * k - j)
          = ∑ j ∈ range (2 * k + 1),
              ∫ t in Set.Icc a b, (t ^ j * p.eval t) * (((2 * k).choose j : ℝ) * (-s) ^ (2 * k - j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_assoc, ← integral_mul_const]
        _ = ∫ t in Set.Icc a b, ∑ j ∈ range (2 * k + 1),
              (t ^ j * p.eval t) * (((2 * k).choose j : ℝ) * (-s) ^ (2 * k - j)) := by
            symm
            exact integral_finsetSum _ fun j _ => (hint k j).mul_const _
        _ = ∫ t in Set.Icc a b, (t - s) ^ (2 * k) * p.eval t := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
            dsimp only
            have hbin : (t - s) ^ (2 * k) =
                ∑ j ∈ range (2 * k + 1), t ^ j * (-s) ^ (2 * k - j) * ((2 * k).choose j : ℝ) := by
              rw [sub_eq_add_neg, add_pow]
            rw [hbin, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
    simp_rw [hinner]
    calc
      ∑ k ∈ range m, (-(1 / 2 : ℝ)) ^ k / (k.factorial : ℝ) *
          ∫ t in Set.Icc a b, (t - s) ^ (2 * k) * p.eval t
        = ∑ k ∈ range m, ∫ t in Set.Icc a b,
            (-(1 / 2 : ℝ)) ^ k / (k.factorial : ℝ) * ((t - s) ^ (2 * k) * p.eval t) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_const_mul]
      _ = ∫ t in Set.Icc a b, ∑ k ∈ range m,
            (-(1 / 2 : ℝ)) ^ k / (k.factorial : ℝ) * ((t - s) ^ (2 * k) * p.eval t) := by
          symm
          refine integral_finsetSum _ fun k _ => ?_
          exact ((((continuous_id.sub continuous_const).pow (2 * k)).mul p.continuous).const_mul
            _).continuousOn.integrableOn_compact isCompact_Icc
      _ = ∫ t in Set.Icc a b, kern m (t - s) * p.eval t := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only
          unfold kern
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hpow : (-(1 / 2 : ℝ)) ^ k * (t - s) ^ (2 * k) = (-((t - s) ^ 2 / 2)) ^ k := by
            rw [pow_mul, ← mul_pow]
            congr 1
            ring
          calc
            (-(1 / 2 : ℝ)) ^ k / (k.factorial : ℝ) * ((t - s) ^ (2 * k) * p.eval t)
                = ((-(1 / 2 : ℝ)) ^ k * (t - s) ^ (2 * k)) / (k.factorial : ℝ) * p.eval t := by ring
            _ = (-((t - s) ^ 2 / 2)) ^ k / (k.factorial : ℝ) * p.eval t := by rw [hpow]
  · simp [mass, h]

private lemma exp_neg_rem_bounds (m : ℕ) :
    ∀ {z : ℝ}, 0 ≤ z →
      0 ≤ (-1 : ℝ) ^ m * (Real.exp (-z) - ∑ k ∈ range m, (-z) ^ k / (k.factorial : ℝ)) ∧
      (-1 : ℝ) ^ m * (Real.exp (-z) - ∑ k ∈ range m, (-z) ^ k / (k.factorial : ℝ)) ≤
        z ^ m / (m.factorial : ℝ) := by
  induction m with
  | zero =>
    intro z hz
    simp only [pow_zero, one_mul, range_zero, sum_empty, sub_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  | succ m ih =>
    let r : ℝ → ℝ := fun u =>
      (-1 : ℝ) ^ m * (Real.exp (-u) - ∑ k ∈ range m, (-u) ^ k / (k.factorial : ℝ))
    let r' : ℝ → ℝ := fun u =>
      (-1 : ℝ) ^ (m + 1) * (Real.exp (-u) - ∑ k ∈ range (m + 1), (-u) ^ k / (k.factorial : ℝ))
    have hderiv_sum : ∀ (d : ℕ) (u : ℝ),
        HasDerivAt (fun x : ℝ => ∑ k ∈ range (d + 1), (-x) ^ k / (k.factorial : ℝ))
          (-(∑ k ∈ range d, (-u) ^ k / (k.factorial : ℝ))) u := by
      intro d u
      have hterm : ∀ k ∈ range (d + 1),
          HasDerivAt (fun x : ℝ => (-x) ^ k / (k.factorial : ℝ))
            (if k = 0 then 0 else -((-u) ^ (k - 1) / ((k - 1).factorial : ℝ))) u := by
        intro k _
        cases k with
        | zero =>
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
          exact hasDerivAt_const u 1
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have h1 : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
          have h2 : HasDerivAt (fun x : ℝ => (-x) ^ (k + 1))
              (((k + 1 : ℕ) : ℝ) * (-u) ^ k * (-1)) u := h1.pow (k + 1)
          have h3 := h2.div_const ((k + 1).factorial : ℝ)
          refine h3.congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          field_simp [hne]
      have hsum := HasDerivAt.fun_sum hterm
      refine hsum.congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp [Finset.sum_neg_distrib]
    have hderiv : ∀ u : ℝ, HasDerivAt r' (r u) u := by
      intro u
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
        refine ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).congr_deriv ?_
        ring
      have hsub := hexp.sub (hderiv_sum m u)
      have hmul := hsub.const_mul ((-1 : ℝ) ^ (m + 1))
      refine hmul.congr_deriv ?_
      simp only [r, pow_succ]
      ring
    have hr0 : r' 0 = 0 := by
      simp only [r', neg_zero, Real.exp_zero]
      rw [Finset.sum_range_succ']
      have hz0 : ∀ k ∈ range m, (0 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) = 0 := by
        intro k _
        simp [zero_pow (Nat.succ_ne_zero k)]
      rw [Finset.sum_eq_zero hz0]
      simp
    have hmono1 : MonotoneOn r' (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ => (hderiv u).hasDerivWithinAt)
        (fun u hu => (ih (interior_subset hu)).1)
    have hderiv_diff : ∀ u : ℝ,
        HasDerivAt (fun x : ℝ => x ^ (m + 1) / ((m + 1).factorial : ℝ) - r' x)
          (u ^ m / (m.factorial : ℝ) - r u) u := by
      intro u
      have hp : HasDerivAt (fun x : ℝ => x ^ (m + 1) / ((m + 1).factorial : ℝ))
          (u ^ m / (m.factorial : ℝ)) u := by
        have h1 := ((hasDerivAt_pow (m + 1) u).div_const ((m + 1).factorial : ℝ))
        refine h1.congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        simp only [Nat.add_sub_cancel]
        field_simp [hne]
      exact hp.sub (hderiv u)
    have hmono2 : MonotoneOn (fun x : ℝ => x ^ (m + 1) / ((m + 1).factorial : ℝ) - r' x)
        (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun u _ => (hderiv_diff u).continuousAt.continuousWithinAt)
        (fun u _ => (hderiv_diff u).hasDerivWithinAt)
        (fun u hu => sub_nonneg.mpr (ih (interior_subset hu)).2)
    intro z hz
    constructor
    · have := hmono1 (Set.mem_Ici.mpr le_rfl) hz hz
      rwa [hr0] at this
    · have := hmono2 (Set.mem_Ici.mpr le_rfl) hz hz
      simp only [zero_pow (Nat.succ_ne_zero m), zero_div, hr0, sub_self] at this
      exact sub_nonneg.mp this

private lemma abs_exp_neg_sub_kern_le (m : ℕ) {R s t : ℝ}
    (hs : |s| ≤ R) (ht : |t| ≤ R) :
    |Real.exp (-(t - s) ^ 2 / 2) - kern m (t - s)| ≤ (2 * R ^ 2) ^ m / (m.factorial : ℝ) := by
  have hR : 0 ≤ R := (abs_nonneg s).trans hs
  set z : ℝ := (t - s) ^ 2 / 2
  have hz0 : 0 ≤ z := by positivity
  have hts : |t - s| ≤ 2 * R := by
    calc |t - s| ≤ |t| + |s| := abs_sub t s
    _ ≤ R + R := add_le_add ht hs
    _ = 2 * R := by ring
  have hzle : z ≤ 2 * R ^ 2 := by
    have hsq : (t - s) ^ 2 ≤ (2 * R) ^ 2 := by
      rw [← sq_abs (t - s)]
      exact pow_le_pow_left₀ (abs_nonneg _) hts 2
    dsimp [z]
    linarith
  have hneg : -(t - s) ^ 2 / 2 = -z := by dsimp [z]; ring
  rw [hneg]
  unfold kern
  have hb := exp_neg_rem_bounds m hz0
  have habs_eq : |Real.exp (-z) - ∑ k ∈ range m, (-z) ^ k / (k.factorial : ℝ)| =
      (-1 : ℝ) ^ m * (Real.exp (-z) - ∑ k ∈ range m, (-z) ^ k / (k.factorial : ℝ)) := by
    have h1 : |(-1 : ℝ) ^ m * (Real.exp (-z) - ∑ k ∈ range m, (-z) ^ k / (k.factorial : ℝ))| =
        |Real.exp (-z) - ∑ k ∈ range m, (-z) ^ k / (k.factorial : ℝ)| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← h1, abs_of_nonneg hb.1]
  have hkern_eq : ∑ k ∈ range m, (-((t - s) ^ 2 / 2)) ^ k / (k.factorial : ℝ) =
      ∑ k ∈ range m, (-z) ^ k / (k.factorial : ℝ) := rfl
  rw [hkern_eq, habs_eq]
  exact hb.2.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hz0 hzle m) (by positivity))

private lemma exactF_continuous (n : ℕ) (l u : Fin n → ℝ) :
    Continuous (exactF n l u) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun s =>
      if l 0 ≤ u 0 then
        ∫ t in Set.Icc (l 0) (u 0),
          Real.exp (-(t - s) ^ 2 / 2) * exactF n (l ∘ Fin.succ) (u ∘ Fin.succ) t
      else 0)
    split_ifs with h
    · have hcont_g := ih (l ∘ Fin.succ) (u ∘ Fin.succ)
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_g.continuousOn
      refine MeasureTheory.continuous_of_dominated
        (bound := fun _ : ℝ => max M 0) ?_ ?_ ?_ ?_
      · intro s
        exact ((Real.continuous_exp.comp
          (((continuous_id.sub continuous_const).pow 2).neg.div_const 2)).mul
          hcont_g).aestronglyMeasurable
      · intro s
        refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-(t - s) ^ 2 / 2) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have : 0 ≤ (t - s) ^ 2 := sq_nonneg _
          linarith
        have hgt : |exactF n (l ∘ Fin.succ) (u ∘ Fin.succ) t| ≤ M := by
          simpa [Real.norm_eq_abs] using hM t ht
        calc
          Real.exp (-(t - s) ^ 2 / 2) * |exactF n (l ∘ Fin.succ) (u ∘ Fin.succ) t|
              ≤ 1 * M := mul_le_mul hexp hgt (abs_nonneg _) zero_le_one
          _ ≤ max M 0 := by rw [one_mul]; exact le_max_left _ _
      · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      · refine Filter.Eventually.of_forall fun t => ?_
        exact (Real.continuous_exp.comp
          (((continuous_const.sub continuous_id).pow 2).neg.div_const 2)).mul
          continuous_const
    · exact continuous_const

private lemma abs_exactF_le (n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (l u : Fin n → ℝ) (hl : ∀ i, |l i| ≤ R) (hu : ∀ i, |u i| ≤ R) (s : ℝ) :
    |exactF n l u s| ≤ (2 * R) ^ n := by
  induction n generalizing s with
  | zero => simp [exactF]
  | succ n ih =>
    unfold exactF
    split_ifs with h
    · have hlen : u 0 - l 0 ≤ 2 * R := by
        have h1 : -R ≤ l 0 := (abs_le.mp (hl 0)).1
        have h2 : u 0 ≤ R := (abs_le.mp (hu 0)).2
        linarith
      have hsub : ∀ t ∈ Set.Icc (l 0) (u 0),
          ‖Real.exp (-(t - s) ^ 2 / 2) * exactF n (l ∘ Fin.succ) (u ∘ Fin.succ) t‖ ≤
            (2 * R) ^ n := by
        intro t _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-(t - s) ^ 2 / 2) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have : 0 ≤ (t - s) ^ 2 := sq_nonneg _
          linarith
        have hih := ih (l ∘ Fin.succ) (u ∘ Fin.succ) (fun i => hl i.succ) (fun i => hu i.succ) t
        calc
          Real.exp (-(t - s) ^ 2 / 2) * |exactF n (l ∘ Fin.succ) (u ∘ Fin.succ) t|
              ≤ 1 * (2 * R) ^ n := mul_le_mul hexp hih (abs_nonneg _) zero_le_one
          _ = (2 * R) ^ n := one_mul _
      calc
        |∫ t in Set.Icc (l 0) (u 0),
            Real.exp (-(t - s) ^ 2 / 2) * exactF n (l ∘ Fin.succ) (u ∘ Fin.succ) t|
          = ‖∫ t in Set.Icc (l 0) (u 0),
              Real.exp (-(t - s) ^ 2 / 2) * exactF n (l ∘ Fin.succ) (u ∘ Fin.succ) t‖ := by
            rw [Real.norm_eq_abs]
        _ ≤ (2 * R) ^ n * (volume.real (Set.Icc (l 0) (u 0))) :=
            norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hsub
        _ = (2 * R) ^ n * (u 0 - l 0) := by
            rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]
        _ ≤ (2 * R) ^ n * (2 * R) := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = (2 * R) ^ (n + 1) := by ring
    · simp only [abs_zero]; positivity

private lemma volume_prefixSum_box_lt_top (n : ℕ) (l u : Fin n → ℝ) (s : ℝ) :
    volume {x : Fin n → ℝ | ∀ i, l i ≤ s + prefixSum x i ∧ s + prefixSum x i ≤ u i} < ⊤ := by
  let M : ℝ := |s| + ∑ i : Fin n, (|l i| + |u i|)
  have hsub : {x : Fin n → ℝ | ∀ i, l i ≤ s + prefixSum x i ∧ s + prefixSum x i ≤ u i} ⊆
      Set.univ.pi (fun _ : Fin n => Set.Icc (-2 * M) (2 * M)) := by
    intro x hx i _
    have hps_bound : ∀ k : Fin n, |prefixSum x k| ≤ M := by
      intro k
      have hk := hx k
      have hl_le : |l k| ≤ ∑ j : Fin n, (|l j| + |u j|) := by
        calc |l k| ≤ |l k| + |u k| := le_add_of_nonneg_right (abs_nonneg _)
        _ ≤ ∑ j : Fin n, (|l j| + |u j|) :=
            Finset.single_le_sum (f := fun j => |l j| + |u j|) (fun j _ => by positivity)
              (Finset.mem_univ k)
      have hu_le : |u k| ≤ ∑ j : Fin n, (|l j| + |u j|) := by
        calc |u k| ≤ |l k| + |u k| := le_add_of_nonneg_left (abs_nonneg _)
        _ ≤ ∑ j : Fin n, (|l j| + |u j|) :=
            Finset.single_le_sum (f := fun j => |l j| + |u j|) (fun j _ => by positivity)
              (Finset.mem_univ k)
      rw [abs_le]
      constructor
      · have h1 := (neg_abs_le (l k))
        have h2 := le_abs_self s
        linarith [hk.1]
      · have h1 := le_abs_self (u k)
        have h2 := neg_abs_le s
        linarith [hk.2]
    have hxi : |x i| ≤ 2 * M := by
      by_cases hi : i.val = 0
      · have hpeq : prefixSum x i = x i := by
          unfold prefixSum
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            have : ¬ j ≤ i := by
              intro hle
              exact hji (Fin.ext (by omega))
            simp [this]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [← hpeq]
        calc |prefixSum x i| ≤ M := hps_bound i
        _ ≤ 2 * M := by linarith [show 0 ≤ M by positivity]
      · let prev : Fin n := ⟨i.val - 1, by omega⟩
        have hdiff : prefixSum x i - prefixSum x prev = x i := by
          unfold prefixSum
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
          · have h1 : i ≤ i := le_rfl
            have h2 : ¬ i ≤ prev := by
              intro hle
              have : i.val ≤ prev.val := hle
              dsimp [prev] at this
              omega
            simp [h2]
          · intro j _ hji
            by_cases h1 : j ≤ i
            · have h2 : j ≤ prev := by
                change j.val ≤ prev.val
                dsimp [prev]
                have hjlt : j.val < i.val := lt_of_le_of_ne h1 (fun heq => hji (Fin.ext heq))
                omega
              simp [h1, h2]
            · have h2 : ¬ j ≤ prev := by
                intro hle
                exact h1 (hle.trans (show prev ≤ i by change prev.val ≤ i.val; dsimp [prev]; omega))
              simp [h1, h2]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [← hdiff]
        calc |prefixSum x i - prefixSum x prev|
            ≤ |prefixSum x i| + |prefixSum x prev| := abs_sub _ _
          _ ≤ M + M := add_le_add (hps_bound i) (hps_bound prev)
          _ = 2 * M := by ring
    rw [Set.mem_Icc]
    have habs := abs_le.mp hxi
    constructor <;> linarith
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  change (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin n => Set.Icc (-2 * M) (2 * M)) < ⊤
  rw [Measure.pi_pi]
  exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]

private lemma measurableSet_prefixSum_box (n : ℕ) (l u : Fin n → ℝ) (s : ℝ) :
    MeasurableSet {x : Fin n → ℝ | ∀ i, l i ≤ s + prefixSum x i ∧ s + prefixSum x i ≤ u i} := by
  have hcont : ∀ i : Fin n, Continuous (fun x : Fin n → ℝ => s + prefixSum x i) := by
    intro i
    refine continuous_const.add ?_
    unfold prefixSum
    refine continuous_finsetSum _ fun j _ => ?_
    split_ifs
    · exact continuous_apply j
    · exact continuous_const
  have heq : {x : Fin n → ℝ | ∀ i, l i ≤ s + prefixSum x i ∧ s + prefixSum x i ≤ u i} =
      ⋂ i : Fin n, ({x | l i ≤ s + prefixSum x i} ∩ {x | s + prefixSum x i ≤ u i}) := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le measurable_const (hcont i).measurable).inter
      (measurableSet_le (hcont i).measurable measurable_const)

private lemma integral_prefixSum_eq_exactF (n : ℕ) (l u : Fin n → ℝ) (s : ℝ) :
    ∫ x : Fin n → ℝ in {x | ∀ i, l i ≤ s + prefixSum x i ∧ s + prefixSum x i ≤ u i},
      Real.exp (-(1 / 2 : ℝ) * ∑ i, x i ^ 2) = exactF n l u s := by
  induction n generalizing s with
  | zero =>
    have hset : {x : Fin 0 → ℝ | ∀ i, l i ≤ s + prefixSum x i ∧ s + prefixSum x i ≤ u i} =
        Set.univ := by ext x; simp
    rw [hset]
    simp only [exactF, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero,
      setIntegral_const, smul_eq_mul, mul_one]
    change ((Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ).toReal = 1
    rw [Measure.pi_univ]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let S := {x : Fin (n + 1) → ℝ | ∀ i, l i ≤ s + prefixSum x i ∧ s + prefixSum x i ≤ u i}
    let f : (Fin (n + 1) → ℝ) → ℝ := fun x => Real.exp (-(1 / 2 : ℝ) * ∑ i, x i ^ 2)
    have hsplit : ∀ (p : ℝ × (Fin n → ℝ)),
        e.symm p ∈ S ↔
          (p.1 ∈ Set.Icc (l 0 - s) (u 0 - s) ∧
           ∀ j : Fin n, l j.succ ≤ (s + p.1) + prefixSum p.2 j ∧
                        (s + p.1) + prefixSum p.2 j ≤ u j.succ) := by
      intro ⟨x₀, x'⟩
      have hps0 : prefixSum (e.symm (x₀, x')) 0 = x₀ := by
        unfold prefixSum
        rw [Finset.sum_eq_single 0]
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        · intro j _ hj0
          have : ¬ j ≤ 0 := by
            intro hle
            exact hj0 (le_antisymm hle (Fin.zero_le j))
          simp [this]
        · intro h; exact (h (Finset.mem_univ 0)).elim
      have hpsS : ∀ j : Fin n,
          prefixSum (e.symm (x₀, x')) j.succ = x₀ + prefixSum x' j := by
        intro j
        unfold prefixSum
        rw [Fin.sum_univ_succ]
        simp only [Fin.zero_le, ↓reduceIte, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hle : k.succ ≤ j.succ ↔ k ≤ j := Fin.succ_le_succ_iff
        simp [hle, Fin.cons_succ]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · have h0 := h 0
          rw [hps0] at h0
          constructor <;> linarith
        · intro j
          have hj := h j.succ
          rw [hpsS j] at hj
          constructor <;> linarith
      · rintro ⟨h0, h'⟩ i
        refine Fin.cases ?_ ?_ i
        · rw [hps0]
          constructor <;> linarith [h0.1, h0.2]
        · intro j
          rw [hpsS j]
          have hj := h' j
          constructor <;> linarith
    let g : ℝ × (Fin n → ℝ) → ℝ := fun p =>
      S.indicator f (e.symm p)
    have hstep1 : ∫ x in S, f x = ∫ p : ℝ × (Fin n → ℝ), g p ∂(volume.prod volume) := by
      rw [← integral_indicator (measurableSet_prefixSum_box (n + 1) l u s)]
      exact (hmp.symm.integral_comp' (S.indicator f)).symm
    have hg_eq : ∀ p : ℝ × (Fin n → ℝ),
        g p = (Set.Icc (l 0 - s) (u 0 - s)).indicator
          (fun x₀ => Real.exp (-x₀ ^ 2 / 2) *
            {y : Fin n → ℝ | ∀ j, l j.succ ≤ (s + x₀) + prefixSum y j ∧
              (s + x₀) + prefixSum y j ≤ u j.succ}.indicator
              (fun y => Real.exp (-(1 / 2 : ℝ) * ∑ j, y j ^ 2)) p.2) p.1 := by
      intro ⟨x₀, x'⟩
      dsimp [g]
      have hsum : ∑ i : Fin (n + 1), (e.symm (x₀, x')) i ^ 2 = x₀ ^ 2 + ∑ j : Fin n, x' j ^ 2 := by
        rw [Fin.sum_univ_succ]
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hf_eq : f (e.symm (x₀, x')) =
          Real.exp (-x₀ ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin n, x' j ^ 2) := by
        dsimp [f]
        rw [hsum, ← Real.exp_add]
        congr 1
        ring
      by_cases h0 : x₀ ∈ Set.Icc (l 0 - s) (u 0 - s)
      · rw [Set.indicator_of_mem h0]
        by_cases h' : ∀ j : Fin n, l j.succ ≤ (s + x₀) + prefixSum x' j ∧
            (s + x₀) + prefixSum x' j ≤ u j.succ
        · rw [Set.indicator_of_mem ((hsplit (x₀, x')).mpr ⟨h0, h'⟩),
              Set.indicator_of_mem (show x' ∈ {y : Fin n → ℝ | ∀ j, l j.succ ≤ (s + x₀) + prefixSum y j ∧
                (s + x₀) + prefixSum y j ≤ u j.succ} from h'), hf_eq]
        · have hnot : e.symm (x₀, x') ∉ S := fun hm => h' ((hsplit (x₀, x')).mp hm).2
          rw [Set.indicator_of_notMem hnot,
              Set.indicator_of_notMem (show x' ∉ {y : Fin n → ℝ | ∀ j, l j.succ ≤ (s + x₀) + prefixSum y j ∧
                (s + x₀) + prefixSum y j ≤ u j.succ} from h'), mul_zero]
      · have hnot : e.symm (x₀, x') ∉ S := fun hm => h0 ((hsplit (x₀, x')).mp hm).1
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h0]
    have hg_int : Integrable g (volume.prod volume) := by
      have hf_int : Integrable (S.indicator f) volume := by
        have hcont : Continuous f := by
          dsimp [f]
          refine Real.continuous_exp.comp (continuous_const.mul ?_)
          exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
        refine (integrable_indicator_iff (measurableSet_prefixSum_box (n + 1) l u s)).mpr ?_
        refine (integrableOn_const (C := (1 : ℝ))
          (hs := (volume_prefixSum_box_lt_top (n + 1) l u s).ne)).mono'
          hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_one_iff.mpr ?_
        have hnn : 0 ≤ ∑ i : Fin (n + 1), x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        linarith
      exact hmp.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hf_int
    rw [hstep1, integral_prod g hg_int]
    have houter : (fun x₀ : ℝ => ∫ x' : Fin n → ℝ, g (x₀, x')) =
        (Set.Icc (l 0 - s) (u 0 - s)).indicator
          (fun x₀ => Real.exp (-x₀ ^ 2 / 2) * exactF n (l ∘ Fin.succ) (u ∘ Fin.succ) (s + x₀)) := by
      ext x₀
      simp_rw [hg_eq]
      by_cases h0 : x₀ ∈ Set.Icc (l 0 - s) (u 0 - s)
      · simp only [Set.indicator_of_mem h0, integral_const_mul]
        congr 1
        rw [← ih (l ∘ Fin.succ) (u ∘ Fin.succ) (s + x₀)]
        rw [← integral_indicator (measurableSet_prefixSum_box n (l ∘ Fin.succ) (u ∘ Fin.succ) (s + x₀))]
        rfl
      · simp [Set.indicator_of_notMem h0]
    rw [houter, integral_indicator measurableSet_Icc]
    unfold exactF
    split_ifs with h
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : l 0 - s ≤ u 0 - s)]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
      have hshift := intervalIntegral.integral_comp_add_left
        (fun t : ℝ => Real.exp (-(t - s) ^ 2 / 2) * exactF n (l ∘ Fin.succ) (u ∘ Fin.succ) t)
        s (a := l 0 - s) (b := u 0 - s)
      rw [show s + (l 0 - s) = l 0 by ring, show s + (u 0 - s) = u 0 by ring] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr fun x₀ _ => ?_
      have heq : Real.exp (-(s + x₀ - s) ^ 2 / 2) = Real.exp (-x₀ ^ 2 / 2) := by
        congr 1; ring
      rw [heq]
      cases n <;> rfl
    · have hempty : Set.Icc (l 0 - s) (u 0 - s) = ∅ :=
        Set.Icc_eq_empty_of_lt (by linarith)
      simp [hempty]

private lemma abs_exactF_sub_sweep_le (m n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (l u : Fin n → ℝ) (hl : ∀ i, |l i| ≤ R) (hu : ∀ i, |u i| ≤ R)
    (hsmall : (2 * R ^ 2) ^ m / (m.factorial : ℝ) ≤ 1)
    {s : ℝ} (hs : |s| ≤ R) :
    |exactF n l u s - (sweep m n l u).eval s| ≤
      (n : ℝ) * ((2 * R ^ 2) ^ m / (m.factorial : ℝ)) * (1 + 4 * R) ^ n := by
  set ε : ℝ := (2 * R ^ 2) ^ m / (m.factorial : ℝ)
  have hε0 : 0 ≤ ε := by positivity
  induction n generalizing s with
  | zero => simp [exactF, sweep]
  | succ n ih =>
    unfold exactF sweep
    rw [eval_transfer]
    split_ifs with h
    · have hlen : u 0 - l 0 ≤ 2 * R := by
        have h1 : -R ≤ l 0 := (abs_le.mp (hl 0)).1
        have h2 : u 0 ≤ R := (abs_le.mp (hu 0)).2
        linarith
      let l' := l ∘ Fin.succ
      let u' := u ∘ Fin.succ
      let p' := sweep m n l' u'
      have hf1_int : IntegrableOn (fun t => Real.exp (-(t - s) ^ 2 / 2) * exactF n l' u' t)
          (Set.Icc (l 0) (u 0)) := by
        have hc : Continuous (fun t : ℝ => Real.exp (-(t - s) ^ 2 / 2) * exactF n l' u' t) :=
          (Real.continuous_exp.comp
            (((continuous_id.sub continuous_const).pow 2).neg.div_const 2)).mul
            (exactF_continuous n l' u')
        exact hc.continuousOn.integrableOn_compact isCompact_Icc
      have hf2_int : IntegrableOn (fun t => kern m (t - s) * p'.eval t)
          (Set.Icc (l 0) (u 0)) := by
        have hkc : Continuous (fun t => kern m (t - s)) := by
          unfold kern
          exact continuous_finsetSum _ fun k _ =>
            ((((continuous_id.sub continuous_const).pow 2).div_const 2).neg.pow k).div_const _
        exact (hkc.mul p'.continuous).continuousOn.integrableOn_compact isCompact_Icc
      rw [← integral_sub hf1_int hf2_int]
      have hpoint : ∀ t ∈ Set.Icc (l 0) (u 0),
          ‖Real.exp (-(t - s) ^ 2 / 2) * exactF n l' u' t - kern m (t - s) * p'.eval t‖ ≤
            ε * (2 * R) ^ n + 2 * ((n : ℝ) * ε * (1 + 4 * R) ^ n) := by
        intro t ht
        have htR : |t| ≤ R := by
          rw [abs_le]
          constructor
          · linarith [(abs_le.mp (hl 0)).1, ht.1]
          · linarith [(abs_le.mp (hu 0)).2, ht.2]
        have hker : |Real.exp (-(t - s) ^ 2 / 2) - kern m (t - s)| ≤ ε :=
          abs_exp_neg_sub_kern_le m hs htR
        have hkern_le : |kern m (t - s)| ≤ 2 := by
          have hexp : |Real.exp (-(t - s) ^ 2 / 2)| ≤ 1 := by
            rw [abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (by have := sq_nonneg (t - s); linarith)
          have htri : |kern m (t - s)| ≤
              |Real.exp (-(t - s) ^ 2 / 2)| + |Real.exp (-(t - s) ^ 2 / 2) - kern m (t - s)| := by
            have := abs_sub (Real.exp (-(t - s) ^ 2 / 2))
              (Real.exp (-(t - s) ^ 2 / 2) - kern m (t - s))
            simpa [sub_sub_cancel] using this
          linarith
        have hF := abs_exactF_le n hR l' u' (fun i => hl i.succ) (fun i => hu i.succ) t
        have hih := ih l' u' (fun i => hl i.succ) (fun i => hu i.succ) htR
        rw [Real.norm_eq_abs]
        have hsplit : Real.exp (-(t - s) ^ 2 / 2) * exactF n l' u' t - kern m (t - s) * p'.eval t =
            (Real.exp (-(t - s) ^ 2 / 2) - kern m (t - s)) * exactF n l' u' t +
            kern m (t - s) * (exactF n l' u' t - p'.eval t) := by ring
        rw [hsplit]
        calc
          |(Real.exp (-(t - s) ^ 2 / 2) - kern m (t - s)) * exactF n l' u' t +
              kern m (t - s) * (exactF n l' u' t - p'.eval t)|
            ≤ |(Real.exp (-(t - s) ^ 2 / 2) - kern m (t - s)) * exactF n l' u' t| +
              |kern m (t - s) * (exactF n l' u' t - p'.eval t)| := abs_add_le _ _
          _ = |Real.exp (-(t - s) ^ 2 / 2) - kern m (t - s)| * |exactF n l' u' t| +
              |kern m (t - s)| * |exactF n l' u' t - p'.eval t| := by rw [abs_mul, abs_mul]
          _ ≤ ε * (2 * R) ^ n + 2 * ((n : ℝ) * ε * (1 + 4 * R) ^ n) :=
              add_le_add (mul_le_mul hker hF (abs_nonneg _) hε0)
                (mul_le_mul hkern_le hih (abs_nonneg _) (by norm_num))
      have hbound := norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hpoint
      rw [Real.norm_eq_abs, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h)] at hbound
      have h2R_le : 2 * R ≤ 1 + 4 * R := by linarith
      have h4R_le : 4 * R ≤ 1 + 4 * R := by linarith
      have hC0 : 0 ≤ ε * (2 * R) ^ n + 2 * ((n : ℝ) * ε * (1 + 4 * R) ^ n) := by positivity
      calc
        |∫ t in Set.Icc (l 0) (u 0),
            (Real.exp (-(t - s) ^ 2 / 2) * exactF n l' u' t - kern m (t - s) * p'.eval t)|
          ≤ (ε * (2 * R) ^ n + 2 * ((n : ℝ) * ε * (1 + 4 * R) ^ n)) * (u 0 - l 0) := hbound
        _ ≤ (ε * (2 * R) ^ n + 2 * ((n : ℝ) * ε * (1 + 4 * R) ^ n)) * (2 * R) :=
            mul_le_mul_of_nonneg_left hlen hC0
        _ = ε * (2 * R) ^ (n + 1) + 4 * R * ((n : ℝ) * ε * (1 + 4 * R) ^ n) := by ring
        _ ≤ ε * (1 + 4 * R) ^ (n + 1) + (1 + 4 * R) * ((n : ℝ) * ε * (1 + 4 * R) ^ n) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2R_le (n + 1)) hε0)
              (mul_le_mul_of_nonneg_right h4R_le (by positivity))
        _ = ((n + 1 : ℕ) : ℝ) * ε * (1 + 4 * R) ^ (n + 1) := by
            push_cast
            ring
    · simp only [sub_self, abs_zero]
      positivity

private lemma terms_eps_lt (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    let m := terms n R
    (2 * R ^ 2) ^ m / (m.factorial : ℝ) <
      1 / (1000 * (n + 1 : ℝ) * (1 + 4 * R) ^ n) := by
  intro m
  have hden_pos : 0 < 1000 * (n + 1 : ℝ) * (1 + 4 * R) ^ n := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_gt : (4 * R ^ 2 + Real.log (1000 * (n + 1 : ℝ) * (1 + 4 * R) ^ n)) / Real.log 2 <
      (m : ℝ) := by
    dsimp [m, terms]
    push_cast
    exact Nat.lt_floor_add_one _
  have hmul : 4 * R ^ 2 + Real.log (1000 * (n + 1 : ℝ) * (1 + 4 * R) ^ n) <
      (m : ℝ) * Real.log 2 := by
    rwa [div_lt_iff₀ hlog2] at hm_gt
  have hexp_lt : Real.exp (4 * R ^ 2) * (1000 * (n + 1 : ℝ) * (1 + 4 * R) ^ n) < (2 : ℝ) ^ m := by
    have h1 := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_add, Real.exp_log hden_pos] at h1
    have h2 : Real.exp ((m : ℝ) * Real.log 2) = (2 : ℝ) ^ m := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rwa [h2] at h1
  have hfact : (2 * R ^ 2) ^ m / (m.factorial : ℝ) ≤
      Real.exp (4 * R ^ 2) / (2 : ℝ) ^ m := by
    have h1 : (4 * R ^ 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (4 * R ^ 2) :=
      Real.pow_div_factorial_le_exp (x := 4 * R ^ 2) (by positivity) m
    have h2 : (2 * R ^ 2) ^ m = (4 * R ^ 2) ^ m / (2 : ℝ) ^ m := by
      rw [eq_div_iff (by positivity : (2 : ℝ) ^ m ≠ 0), ← mul_pow]
      congr 1
      ring
    rw [h2, div_div, mul_comm ((2 : ℝ) ^ m), ← div_div]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hfinal : Real.exp (4 * R ^ 2) / (2 : ℝ) ^ m <
      1 / (1000 * (n + 1 : ℝ) * (1 + 4 * R) ^ n) := by
    rw [div_lt_div_iff₀ (by positivity) hden_pos]
    simpa [one_mul] using hexp_lt
  exact lt_of_le_of_lt hfact hfinal

end

end OMA.P_mo_396240_c2

theorem OMA.solution : type_of% @OMA.S_mo_396240_c2.main := by
  intro n R hR l u hl hu
  refine ⟨OMA.P_mo_396240_c2.natDegree_sweep_le (terms n R) n l u, ?_⟩
  have hI := OMA.P_mo_396240_c2.integral_prefixSum_eq_exactF n l u 0
  simp only [zero_add] at hI
  rw [hI]
  have hlt := OMA.P_mo_396240_c2.terms_eps_lt n hR
  have hsmall : (2 * R ^ 2) ^ (terms n R) / ((terms n R).factorial : ℝ) ≤ 1 := by
    refine le_of_lt (lt_of_lt_of_le hlt ?_)
    have h1 : (1 : ℝ) ≤ (1 + 4 * R) ^ n := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ 1000 * (n + 1 : ℝ) * (1 + 4 * R) ^ n := by
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc (1 : ℝ) ≤ 1000 * 1 * 1 := by norm_num
      _ ≤ 1000 * (n + 1 : ℝ) * (1 + 4 * R) ^ n := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hn1 (by norm_num)) h1
            zero_le_one (by positivity)
    exact div_le_one_of_le₀ h2 (by positivity)
  have hbound := OMA.P_mo_396240_c2.abs_exactF_sub_sweep_le (terms n R) n hR l u hl hu hsmall
    (by simp [hR] : |(0 : ℝ)| ≤ R)
  have hcalc : (n : ℝ) * ((2 * R ^ 2) ^ (terms n R) / ((terms n R).factorial : ℝ)) *
      (1 + 4 * R) ^ n < 1 / 1000 := by
    have hpos : 0 < (1 + 4 * R) ^ n := by positivity
    have hle : (n : ℝ) * ((2 * R ^ 2) ^ (terms n R) / ((terms n R).factorial : ℝ)) *
        (1 + 4 * R) ^ n ≤
        (n : ℝ) * (1 / (1000 * (n + 1 : ℝ) * (1 + 4 * R) ^ n)) * (1 + 4 * R) ^ n := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg n)) hpos.le
    have heq : (n : ℝ) * (1 / (1000 * (n + 1 : ℝ) * (1 + 4 * R) ^ n)) * (1 + 4 * R) ^ n =
        (n : ℝ) / (1000 * (n + 1 : ℝ)) := by
      field_simp [hpos.ne']
    have hlt2 : (n : ℝ) / (1000 * (n + 1 : ℝ)) < 1 / 1000 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact lt_of_le_of_lt (hle.trans_eq heq) hlt2
  exact lt_of_le_of_lt hbound hcalc
