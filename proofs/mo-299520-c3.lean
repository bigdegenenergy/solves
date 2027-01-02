import OMAStatements.S_mo_299520_c3

/-!
Proof of `OMA.S_mo_299520_c3.main`.

The basic operator lemmas (`ker`, `intg`, `factor`, `prodD`, `monoD`, `dc`,
`con`, `jc`, `monoJ`) and the strict comparison principle (`comparison`) are
adapted from `mo-299520-c2`. The explicit `k`-dependent Gronwall-type bound,
the exact kernel identities for `J` and `D (J)`, the validity-domain coverage,
and the sharp finite-time blowup threshold `k ^ 2 < 4 * C * M` are new.
-/

open Set MeasureTheory intervalIntegral OMA.S_mo_299520_c3

namespace OMA.P_mo_299520_c3

variable {T k t : ℝ} {f g : ℝ → ℝ}

private lemma ker (hf : Data T f) (k t : ℝ) :
    Data T (fun u => Real.exp (-(k * (t - u))) * f u) :=
  ⟨ContinuousOn.mul (by fun_prop) hf.1, fun u hu =>
    mul_nonneg (Real.exp_pos _).le (hf.2 u hu)⟩

private lemma intg (hf : Data T f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hf.1.mono (Icc_subset_Icc ha hb)

private lemma factor (f : ℝ → ℝ) (k t : ℝ) :
    D k f t = Real.exp (-(k * t)) * ∫ u in 0..t, Real.exp (k * u) * f u := by
  rw [D, ← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

private lemma dataD (hT : 0 ≤ T) (hf : Data T f) (k : ℝ) : Data T (D k f) := by
  constructor
  · simp_rw [show D k f = fun t => Real.exp (-(k * t)) *
      ∫ u in 0..t, Real.exp (k * u) * f u from funext (factor f k)]
    apply ContinuousOn.mul (by fun_prop)
    have h : ContinuousOn (fun u => Real.exp (k * u) * f u) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact ContinuousOn.mul (by fun_prop) hf.1
    simpa only [uIcc_of_le hT] using continuousOn_primitive_interval h.integrableOn_uIcc
  · intro u hu
    exact integral_nonneg hu.1 fun x hx => (ker hf k u).2 x ⟨hx.1, hx.2.trans hu.2⟩

private lemma prodD (hT : 0 ≤ T) (hf : Data T f) (k : ℝ) :
    Data T (fun u => f u * D k f u) :=
  let hD := dataD hT hf k
  ⟨hf.1.mul hD.1, fun u hu => mul_nonneg (hf.2 u hu) (hD.2 u hu)⟩

private lemma monoD (hf : Data T f) (hg : Data T g) (ht : t ∈ Icc 0 T)
    (h : ∀ u ∈ Icc 0 t, f u ≤ g u) (k : ℝ) : D k f t ≤ D k g t :=
  integral_mono_on ht.1 (intg (ker hf k t) le_rfl ht.1 ht.2)
    (intg (ker hg k t) le_rfl ht.1 ht.2)
    fun u hu => mul_le_mul_of_nonneg_left (h u hu) (Real.exp_pos _).le

private lemma dc (hk : 0 < k) (B t : ℝ) :
    D k (fun _ => B) t = B / k * (1 - Real.exp (-(k * t))) := by
  rw [factor, intervalIntegral.integral_mul_const, integral_comp_mul_left Real.exp hk.ne',
    integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, Real.exp_neg]
  field_simp

private lemma con {B : ℝ} (hB : 0 ≤ B) (T : ℝ) : Data T (fun _ => B) :=
  ⟨continuousOn_const, fun _ _ => hB⟩

private lemma jc (hk : 0 < k) {B : ℝ} (hB : 0 < B) (ht : t ∈ Icc 0 T) :
    J k (fun _ => B) t ≤ (B / k) ^ 2 * (1 - Real.exp (-(k * t))) := by
  have h := monoD (prodD (ht.1.trans ht.2) (con hB.le T) k)
    (con (show 0 ≤ B * (B / k) by positivity) T) ht (by
      intro u _
      rw [dc hk]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
        (sub_le_self _ (Real.exp_pos _).le)) hB.le) k
  rw [dc hk, show B * (B / k) / k = (B / k) ^ 2 by ring] at h
  exact h

private lemma monoJ (hf : Data T f) (hg : Data T g) (ht : t ∈ Icc 0 T)
    (h : ∀ u ∈ Icc 0 t, f u ≤ g u) (k : ℝ) : J k f t ≤ J k g t := by
  have hT := ht.1.trans ht.2
  apply monoD (prodD hT hf k) (prodD hT hg k) ht
  intro u hu
  have hu' : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
  exact mul_le_mul (h u hu)
    (monoD hf hg hu' (fun s hs => h s ⟨hs.1, hs.2.trans hu.2⟩) k)
    ((dataD hT hf k).2 u hu')
    (hg.2 u hu')

private lemma comparison {C : ℝ} {a p b : ℝ → ℝ} (hT : 0 ≤ T) (hc : 0 < C)
    (hp : Subsolution T C k a p) (hb : Data T b)
    (hs : ∀ u ∈ Icc 0 T, a u + C * J k b u < b u) :
    ∀ u ∈ Icc 0 T, p u < b u := by
  have start : p 0 < b 0 := by
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    simpa [J, D] using (hp.2 0 h0).trans_lt (by
      simpa [J, D] using hs 0 h0 : a 0 + C * J k p 0 < b 0)
  have root : ∀ u ∈ Icc 0 T, b u ≤ p u → ∃ x ∈ Icc 0 u, p x - b x = 0 := by
    intro u hu h
    exact intermediate_value_Icc hu.1
      ((hp.1.1.sub hb.1).mono (Icc_subset_Icc le_rfl hu.2))
      (show (0 : ℝ) ∈ Icc (p 0 - b 0) (p u - b u) from
        ⟨sub_nonpos.mpr start.le, sub_nonneg.mpr h⟩)
  intro u hu
  by_contra! he
  obtain ⟨x, hx, hz⟩ := root u hu he
  have closed := (hp.1.1.sub hb.1).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := (0 : ℝ)))
  obtain ⟨v, hv, hl⟩ := (isCompact_Icc.inter_right closed).exists_isLeast
    ⟨x, ⟨hx.1, hx.2.trans hu.2⟩, ⟨hx.1, hx.2.trans hu.2⟩, hz⟩
  have hvT : v ∈ Icc 0 T := hv.1
  have eq : p v - b v = 0 := hv.2.2
  have bound : ∀ y ∈ Icc 0 v, p y ≤ b y := by
    intro y hy
    rcases hy.2.eq_or_lt with rfl | hlt
    · exact (sub_eq_zero.mp eq).le
    by_contra! h
    obtain ⟨z, hz', ez⟩ := root y ⟨hy.1, hy.2.trans hvT.2⟩ h.le
    have zT : z ∈ Icc 0 T := ⟨hz'.1, hz'.2.trans (hy.2.trans hvT.2)⟩
    exact (hlt.not_ge (le_trans (hl ⟨zT, zT, ez⟩) hz'.2))
  have h := monoJ hp.1 hb hvT bound k
  exact (ne_of_lt ((hp.2 v hvT).trans_lt ((add_le_add_right
    (mul_le_mul_of_nonneg_left h hc.le) (a v)).trans_lt (hs v hvT)))) (sub_eq_zero.mp eq)

/-! Clamping helper and exact kernel identities -/

private def clamp (T x : ℝ) : ℝ := max 0 (min x T)

private lemma clamp_mem (hT : 0 ≤ T) (x : ℝ) : clamp T x ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

private lemma clamp_eq {x : ℝ} (hx : x ∈ Icc 0 T) : clamp T x = x := by
  simp [clamp, min_eq_left hx.2, max_eq_right hx.1]

private lemma continuous_clamp (T : ℝ) : Continuous (clamp T) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma continuous_comp_clamp (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) :
    Continuous (fun x => f (clamp T x)) :=
  hf.comp_continuous (continuous_clamp T) (clamp_mem hT)

private lemma D_clamp_eq (_hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (f : ℝ → ℝ) (k : ℝ) :
    D k (fun x => f (clamp T x)) t = D k f t := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.1] at hu
  dsimp only
  rw [clamp_eq ⟨hu.1, hu.2.trans ht.2⟩]

private lemma J_identity (hT : 0 ≤ T) (hf : Data T f) (ht : t ∈ Icc 0 T) (k : ℝ) :
    J k f t = (1 / 2 : ℝ) * (D k f t) ^ 2 +
      (k / 2) * D k (fun u => (D k f u) ^ 2) t := by
  let f1 : ℝ → ℝ := fun x => f (clamp T x)
  have hf1 : Continuous f1 := continuous_comp_clamp hT hf.1
  let U : ℝ → ℝ := fun u => ∫ s in 0..u, Real.exp (k * s) * f1 s
  have hU_deriv : ∀ u : ℝ, HasDerivAt U (Real.exp (k * u) * f1 u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right
      ((by fun_prop : Continuous fun s => Real.exp (k * s) * f1 s).intervalIntegrable 0 u)
      ((by fun_prop : Continuous fun s => Real.exp (k * s) * f1 s).stronglyMeasurableAtFilter _ _)
      ((by fun_prop : Continuous fun s => Real.exp (k * s) * f1 s).continuousAt)
  let G : ℝ → ℝ := fun u => (1 / 2 : ℝ) * Real.exp (-(k * u)) * (U u) ^ 2
  have hG_deriv : ∀ u : ℝ, HasDerivAt G
      (Real.exp (k * u) * (f1 u * D k f1 u) -
        (k / 2) * (Real.exp (k * u) * (D k f1 u) ^ 2)) u := by
    intro u
    have h1 : HasDerivAt (fun x => Real.exp (-(k * x)))
        (Real.exp (-(k * u)) * (-k)) u := by
      simpa using ((hasDerivAt_id' u).const_mul k).neg.exp
    have h2 : HasDerivAt (fun x => (U x) ^ 2) (2 * U u * (Real.exp (k * u) * f1 u)) u := by
      have hp : HasDerivAt (fun x => x ^ 2) (2 * U u) (U u) := by
        simpa [pow_one] using hasDerivAt_pow 2 (U u)
      exact (hp.comp u (hU_deriv u)).congr_deriv (by ring)
    have h3 : HasDerivAt G
        (((1 / 2 : ℝ) * (Real.exp (-(k * u)) * (-k))) * (U u) ^ 2 +
          ((1 / 2 : ℝ) * Real.exp (-(k * u))) * (2 * U u * (Real.exp (k * u) * f1 u))) u :=
      (h1.const_mul (1 / 2 : ℝ)).mul h2
    refine h3.congr_deriv ?_
    have hD1 : D k f1 u = Real.exp (-(k * u)) * U u := factor f1 k u
    rw [hD1]
    have hexp : Real.exp (k * u) * Real.exp (-(k * u)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    symm
    calc
      Real.exp (k * u) * (f1 u * (Real.exp (-(k * u)) * U u)) -
          k / 2 * (Real.exp (k * u) * (Real.exp (-(k * u)) * U u) ^ 2)
        = (Real.exp (k * u) * Real.exp (-(k * u))) * (f1 u * U u) -
          (k / 2) * (Real.exp (k * u) * Real.exp (-(k * u))) * Real.exp (-(k * u)) * (U u) ^ 2 := by
            ring
      _ = 1 * (f1 u * U u) - (k / 2) * 1 * Real.exp (-(k * u)) * (U u) ^ 2 := by rw [hexp]
      _ = (1 / 2) * (Real.exp (-(k * u)) * (-k)) * (U u) ^ 2 +
          (1 / 2) * (Real.exp (k * u) * Real.exp (-(k * u))) * (2 * U u * f1 u) := by
            rw [hexp]; ring
      _ = 1 / 2 * (Real.exp (-(k * u)) * -k) * U u ^ 2 +
          1 / 2 * Real.exp (-(k * u)) * (2 * U u * (Real.exp (k * u) * f1 u)) := by ring
  have hD1_cont : Continuous (D k f1) := by
    have hU_cont : Continuous U :=
      intervalIntegral.continuous_primitive (fun a b =>
        (by fun_prop : Continuous fun s => Real.exp (k * s) * f1 s).intervalIntegrable a b) 0
    have hfun : D k f1 = fun u => Real.exp (-(k * u)) * U u := funext (factor f1 k)
    rw [hfun]
    fun_prop
  have hInt1 : IntervalIntegrable (fun u => Real.exp (k * u) * (f1 u * D k f1 u)) volume 0 t :=
    (by fun_prop : Continuous fun u => Real.exp (k * u) * (f1 u * D k f1 u)).intervalIntegrable 0 t
  have hInt2 : IntervalIntegrable
      (fun u => (k / 2) * (Real.exp (k * u) * (D k f1 u) ^ 2)) volume 0 t :=
    (by fun_prop : Continuous fun u =>
      (k / 2) * (Real.exp (k * u) * (D k f1 u) ^ 2)).intervalIntegrable 0 t
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hG_deriv u) (hInt1.sub hInt2)
  rw [intervalIntegral.integral_sub hInt1 hInt2, intervalIntegral.integral_const_mul] at hFTC
  have hG0 : G 0 = 0 := by simp [G, U]
  have hGt : G t = (1 / 2 : ℝ) * Real.exp (k * t) * (D k f1 t) ^ 2 := by
    simp only [G, factor f1 k t]
    have hexp : Real.exp (k * t) * Real.exp (-(k * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      1 / 2 * Real.exp (-(k * t)) * U t ^ 2
        = 1 / 2 * (Real.exp (k * t) * Real.exp (-(k * t))) * Real.exp (-(k * t)) * U t ^ 2 := by
            rw [hexp]; ring
      _ = 1 / 2 * Real.exp (k * t) * (Real.exp (-(k * t)) * U t) ^ 2 := by ring
  rw [hG0, sub_zero, hGt] at hFTC
  have hJ1 : J k f1 t = (1 / 2 : ℝ) * (D k f1 t) ^ 2 +
      (k / 2) * D k (fun u => (D k f1 u) ^ 2) t := by
    rw [J, factor, factor (fun u => (D k f1 u) ^ 2)]
    have hEq : ∫ u in 0..t, Real.exp (k * u) * (f1 u * D k f1 u) =
        1 / 2 * Real.exp (k * t) * D k f1 t ^ 2 +
        k / 2 * ∫ u in 0..t, Real.exp (k * u) * D k f1 u ^ 2 := by
      linarith
    rw [hEq]
    have hexp : Real.exp (-(k * t)) * Real.exp (k * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      Real.exp (-(k * t)) *
          (1 / 2 * Real.exp (k * t) * D k f1 t ^ 2 +
            k / 2 * ∫ u in 0..t, Real.exp (k * u) * D k f1 u ^ 2)
        = 1 / 2 * (Real.exp (-(k * t)) * Real.exp (k * t)) * D k f1 t ^ 2 +
          k / 2 * (Real.exp (-(k * t)) * ∫ u in 0..t, Real.exp (k * u) * D k f1 u ^ 2) := by ring
      _ = 1 / 2 * D k f1 t ^ 2 +
          k / 2 * (Real.exp (-(k * t)) * ∫ u in 0..t, Real.exp (k * u) * D k f1 u ^ 2) := by
            rw [hexp, mul_one]
  have hJeq : J k f1 t = J k f t := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    dsimp only [f1]
    rw [clamp_eq huT, D_clamp_eq hT huT]
  have hDeq : D k f1 t = D k f t := D_clamp_eq hT ht f k
  have hD2eq : D k (fun u => (D k f1 u) ^ 2) t = D k (fun u => (D k f u) ^ 2) t := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    dsimp only
    rw [D_clamp_eq hT ⟨hu.1, hu.2.trans ht.2⟩]
  rw [← hJeq, ← hDeq, ← hD2eq]
  exact hJ1

private lemma D_D_identity (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T))
    (ht : t ∈ Icc 0 T) (k : ℝ) :
    D k (D k g) t = ∫ s in 0..t, (t - s) * Real.exp (-(k * (t - s))) * g s := by
  let g1 : ℝ → ℝ := fun x => g (clamp T x)
  have hg1 : Continuous g1 := continuous_comp_clamp hT hg
  let A : ℝ → ℝ := fun u => ∫ s in 0..u, Real.exp (k * s) * g1 s
  let B : ℝ → ℝ := fun u => ∫ s in 0..u, s * Real.exp (k * s) * g1 s
  have hA_deriv : ∀ u : ℝ, HasDerivAt A (Real.exp (k * u) * g1 u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right
      ((by fun_prop : Continuous fun s => Real.exp (k * s) * g1 s).intervalIntegrable 0 u)
      ((by fun_prop : Continuous fun s => Real.exp (k * s) * g1 s).stronglyMeasurableAtFilter _ _)
      ((by fun_prop : Continuous fun s => Real.exp (k * s) * g1 s).continuousAt)
  have hB_deriv : ∀ u : ℝ, HasDerivAt B (u * Real.exp (k * u) * g1 u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right
      ((by fun_prop : Continuous fun s => s * Real.exp (k * s) * g1 s).intervalIntegrable 0 u)
      ((by fun_prop : Continuous fun s => s * Real.exp (k * s) * g1 s).stronglyMeasurableAtFilter _ _)
      ((by fun_prop : Continuous fun s => s * Real.exp (k * s) * g1 s).continuousAt)
  let H : ℝ → ℝ := fun u => u * A u - B u
  have hH_deriv : ∀ u : ℝ, HasDerivAt H (A u) u := fun u =>
    (((hasDerivAt_id' u).mul (hA_deriv u)).sub (hB_deriv u)).congr_deriv (by ring)
  have hA_cont : Continuous A :=
    intervalIntegral.continuous_primitive (fun a b =>
      (by fun_prop : Continuous fun s => Real.exp (k * s) * g1 s).intervalIntegrable a b) 0
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hH_deriv u) (hA_cont.intervalIntegrable 0 t)
  have hH0 : H 0 = 0 := by simp [H, A, B]
  rw [hH0, sub_zero] at hFTC
  have hLHS : D k (D k g) t = Real.exp (-(k * t)) * ∫ u in 0..t, A u := by
    rw [factor]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    dsimp only
    rw [← D_clamp_eq hT huT g k, factor g1 k u]
    have hexp : Real.exp (k * u) * Real.exp (-(k * u)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← mul_assoc, hexp, one_mul]
  rw [hLHS, hFTC]
  have hI1 : IntervalIntegrable (fun s => Real.exp (k * s) * g1 s) volume 0 t :=
    (by fun_prop : Continuous fun s => Real.exp (k * s) * g1 s).intervalIntegrable 0 t
  have hI2 : IntervalIntegrable (fun s => s * Real.exp (k * s) * g1 s) volume 0 t :=
    (by fun_prop : Continuous fun s => s * Real.exp (k * s) * g1 s).intervalIntegrable 0 t
  have hH : H t = ∫ s in 0..t, (t - s) * Real.exp (k * s) * g1 s := by
    simp only [H, A, B]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hI1.const_mul t) hI2]
    congr 1
    funext s
    ring
  rw [hH, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  dsimp only [g1]
  rw [clamp_eq ⟨hs.1, hs.2.trans ht.2⟩]
  have hexp : Real.exp (-(k * t)) * Real.exp (k * s) = Real.exp (-(k * (t - s))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-(k * t)) * ((t - s) * Real.exp (k * s) * g s)
      = (t - s) * (Real.exp (-(k * t)) * Real.exp (k * s)) * g s := by ring
    _ = (t - s) * Real.exp (-(k * (t - s))) * g s := by rw [hexp]

private lemma D_J_identity (hT : 0 ≤ T) (hf : Data T f) (ht : t ∈ Icc 0 T) (k : ℝ) :
    D k (J k f) t = ∫ s in 0..t,
      ((1 + k * (t - s)) / 2) * Real.exp (-(k * (t - s))) * (D k f s) ^ 2 := by
  have hy : Data T (D k f) := dataD hT hf k
  have hy2 : ContinuousOn (fun u => (D k f u) ^ 2) (Icc 0 T) := hy.1.pow 2
  have h1 : D k (J k f) t = (1 / 2 : ℝ) * D k (fun u => (D k f u) ^ 2) t +
      (k / 2) * D k (D k (fun u => (D k f u) ^ 2)) t := by
    have hcongr : D k (J k f) t =
        ∫ u in 0..t, Real.exp (-(k * (t - u))) *
          ((1 / 2 : ℝ) * (D k f u) ^ 2 + (k / 2) * D k (fun s => (D k f s) ^ 2) u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      dsimp only
      rw [J_identity hT hf ⟨hu.1, hu.2.trans ht.2⟩ k]
    rw [hcongr]
    have hA : Data T (fun u => (D k f u) ^ 2) := ⟨hy2, fun u _ => sq_nonneg _⟩
    have hB : Data T (D k (fun u => (D k f u) ^ 2)) := dataD hT hA k
    have hi1 : IntervalIntegrable
        (fun u => (1 / 2 : ℝ) * (Real.exp (-(k * (t - u))) * (D k f u) ^ 2)) volume 0 t :=
      (intg (ker hA k t) le_rfl ht.1 ht.2).const_mul (1 / 2 : ℝ)
    have hi2 : IntervalIntegrable
        (fun u => (k / 2) * (Real.exp (-(k * (t - u))) *
          D k (fun s => (D k f s) ^ 2) u)) volume 0 t :=
      (intg (ker hB k t) le_rfl ht.1 ht.2).const_mul (k / 2)
    have hsplit : (fun u => Real.exp (-(k * (t - u))) *
        ((1 / 2 : ℝ) * (D k f u) ^ 2 + (k / 2) * D k (fun s => (D k f s) ^ 2) u)) =
        fun u => (1 / 2 : ℝ) * (Real.exp (-(k * (t - u))) * (D k f u) ^ 2) +
          (k / 2) * (Real.exp (-(k * (t - u))) * D k (fun s => (D k f s) ^ 2) u) := by
      funext u; ring
    rw [hsplit, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [h1, D_D_identity hT hy2 ht k, D, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have hI1 : IntervalIntegrable
      (fun s => (1 / 2 : ℝ) * (Real.exp (-(k * (t - s))) * (D k f s) ^ 2)) volume 0 t := by
    have hA : Data T (fun u => (D k f u) ^ 2) := ⟨hy2, fun u _ => sq_nonneg _⟩
    exact (intg (ker hA k t) le_rfl ht.1 ht.2).const_mul (1 / 2 : ℝ)
  have hI2 : IntervalIntegrable
      (fun s => (k / 2) * ((t - s) * Real.exp (-(k * (t - s))) * (D k f s) ^ 2)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact continuousOn_const.mul
      (((continuousOn_const.sub continuousOn_id).mul (by fun_prop)).mul
        (hy2.mono (Icc_subset_Icc le_rfl ht.2)))
  rw [← intervalIntegral.integral_add hI1 hI2]
  congr 1
  funext s
  ring

private lemma kernel_integral (hk : 0 < k) (t : ℝ) :
    ∫ s in 0..t, ((1 + k * (t - s)) / 2) * Real.exp (-(k * (t - s))) =
      phi (k * t) / k := by
  let P : ℝ → ℝ := fun s => ((2 + k * (t - s)) / (2 * k)) * Real.exp (-(k * (t - s)))
  have hP : ∀ s : ℝ, HasDerivAt P
      (((1 + k * (t - s)) / 2) * Real.exp (-(k * (t - s)))) s := by
    intro s
    have h1 : HasDerivAt (fun x => (2 + k * (t - x)) / (2 * k)) (-(1 / 2 : ℝ)) s := by
      have ha : HasDerivAt (fun x => 2 + k * (t - x)) (-k) s := by
        have hsub : HasDerivAt (fun x => t - x) (-1) s := by
          simpa using (hasDerivAt_id' s).const_sub t
        exact ((hsub.const_mul k).const_add 2).congr_deriv (by ring)
      exact (ha.div_const (2 * k)).congr_deriv (by field_simp [hk.ne'])
    have h2 : HasDerivAt (fun x => Real.exp (-(k * (t - x))))
        (Real.exp (-(k * (t - s))) * k) s := by
      have hb : HasDerivAt (fun x => -(k * (t - x))) k s := by
        have hsub : HasDerivAt (fun x => t - x) (-1) s := by
          simpa using (hasDerivAt_id' s).const_sub t
        exact ((hsub.const_mul k).neg).congr_deriv (by ring)
      exact hb.exp
    exact (h1.mul h2).congr_deriv (by field_simp [hk.ne']; ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P) (fun s _ => hP s)
    ((by fun_prop : Continuous fun s =>
      ((1 + k * (t - s)) / 2) * Real.exp (-(k * (t - s)))).intervalIntegrable 0 t)
  rw [hFTC]
  simp only [P, phi, sub_self, mul_zero, neg_zero, Real.exp_zero, sub_zero]
  field_simp [hk.ne']
  ring

/-! Properties of `phi`, `dampedSup`, and `dampedBound` -/

private lemma phi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ phi x := by
  unfold phi
  rw [sub_nonneg, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos x), one_mul]
  linarith [Real.add_one_le_exp x]

private lemma phi_lt_one {x : ℝ} (hx : 0 ≤ x) : phi x < 1 := by
  unfold phi
  have h : 0 < (1 + x / 2) * Real.exp (-x) := by positivity
  linarith

private lemma hasDerivAt_phi (x : ℝ) : HasDerivAt phi (((1 + x) / 2) * Real.exp (-x)) x := by
  have h1 : HasDerivAt (fun y => 1 + y / 2) (1 / 2 : ℝ) x := by
    simpa using ((hasDerivAt_id' x).div_const 2).const_add 1
  have h2 : HasDerivAt (fun y => Real.exp (-y)) (Real.exp (-x) * (-1)) x := by
    simpa using (hasDerivAt_id' x).neg.exp
  have h3 := (h1.mul h2).const_sub (1 : ℝ)
  exact h3.congr_deriv (by ring)

private lemma phi_mono : MonotoneOn phi (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · have : Continuous phi := by unfold phi; fun_prop
    exact this.continuousOn
  · exact fun x _ => (hasDerivAt_phi x).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    rw [(hasDerivAt_phi x).deriv]
    positivity

private lemma phi_le_half {x : ℝ} (hx : 0 ≤ x) : phi x ≤ x / 2 := by
  let g : ℝ → ℝ := fun y => y / 2 - phi y
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (1 / 2 - ((1 + y) / 2) * Real.exp (-y)) y := by
    intro y
    have h0 : HasDerivAt (fun z => z / 2) (1 / 2 : ℝ) y := by
      simpa using (hasDerivAt_id' y).div_const 2
    exact h0.sub (hasDerivAt_phi y)
  have hg_mono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · have : Continuous g := by
        change Continuous (fun y => y / 2 - (1 - (1 + y / 2) * Real.exp (-y)))
        fun_prop
      exact this.continuousOn
    · exact fun y _ => (hg_deriv y).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      rw [(hg_deriv y).deriv]
      have hle : (1 + y) * Real.exp (-y) ≤ 1 := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos y), one_mul]
        linarith [Real.add_one_le_exp y]
      linarith
  have h0 := hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [g, phi] at h0
  norm_num at h0
  unfold phi
  linarith

private lemma dampedSup_bddAbove (hT : 0 ≤ T) (ha : Data T a) (ht : t ∈ Icc 0 T) (k : ℝ) :
    BddAbove (D k a '' Icc 0 t) :=
  (isCompact_Icc.image_of_continuousOn
    ((dataD hT ha k).1.mono (Icc_subset_Icc le_rfl ht.2))).bddAbove

private lemma dampedSup_nonneg (hT : 0 ≤ T) (ha : Data T a) (ht : t ∈ Icc 0 T) (k : ℝ) :
    0 ≤ dampedSup k a t := by
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
  have hD0 : D k a 0 = 0 := by simp [D]
  rw [← hD0]
  exact le_csSup (dampedSup_bddAbove hT ha ht k) ⟨0, h0, rfl⟩

private lemma le_dampedSup (hT : 0 ≤ T) (ha : Data T a) (ht : t ∈ Icc 0 T)
    {s : ℝ} (hs : s ∈ Icc 0 t) (k : ℝ) : D k a s ≤ dampedSup k a t :=
  le_csSup (dampedSup_bddAbove hT ha ht k) ⟨s, hs, rfl⟩

private lemma dampedSup_le (ht : 0 ≤ t) {M : ℝ}
    (h : ∀ s ∈ Icc 0 t, D k a s ≤ M) : dampedSup k a t ≤ M := by
  unfold dampedSup
  refine csSup_le ⟨D k a 0, 0, ⟨le_rfl, ht⟩, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

private lemma quad_root_eq {α β : ℝ} (hdisc : 4 * β * α ≤ 1) :
    α + β * (2 * α / (1 + Real.sqrt (1 - 4 * β * α))) ^ 2 =
      2 * α / (1 + Real.sqrt (1 - 4 * β * α)) := by
  set r := Real.sqrt (1 - 4 * β * α)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 1 - 4 * β * α := Real.sq_sqrt (by linarith)
  have hpos : (0 : ℝ) < 1 + r := by linarith
  have hkey : (1 + r) ^ 2 + 4 * β * α = 2 * (1 + r) := by nlinarith
  have h1 : α + β * (2 * α / (1 + r)) ^ 2 =
      α * ((1 + r) ^ 2 + 4 * β * α) / (1 + r) ^ 2 := by
    field_simp [hpos.ne']
    ring
  rw [h1, hkey, sq]
  have h2 : α * (2 * (1 + r)) / ((1 + r) * (1 + r)) = 2 * α * (1 + r) / ((1 + r) * (1 + r)) := by
    ring
  rw [h2, mul_div_mul_right _ _ hpos.ne']

private lemma integral_lt_of_continuousOn_of_le_of_exists_lt {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hle : ∀ x ∈ Icc a b, f x ≤ g x) (hx : ∃ x ∈ Icc a b, f x < g x) :
    ∫ x in a..b, f x < ∫ x in a..b, g x := by
  obtain ⟨c, hc, hlt⟩ := hx
  have hsub_cont : ContinuousOn (fun x => g x - f x) (Icc a b) := hg.sub hf
  have hsub_nonneg : ∀ x ∈ Ioc a b, 0 ≤ g x - f x := fun x hx =>
    sub_nonneg.mpr (hle x ⟨hx.1.le, hx.2⟩)
  have hsub_pos : 0 < g c - f c := sub_pos.mpr hlt
  have hpos : 0 < ∫ x in a..b, (g x - f x) :=
    intervalIntegral.integral_pos hab hsub_cont hsub_nonneg ⟨c, hc, hsub_pos⟩
  have hfi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab.le
  have hgi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab.le
  rw [intervalIntegral.integral_sub hgi hfi] at hpos
  linarith

/-! Explicit bound proof -/

private lemma explicit_bound_proof {T C k : ℝ} {a p : ℝ → ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hk : 0 < k) (ha : Data T a)
    (hp : Subsolution T C k a p) (ht : t ∈ Icc 0 T) (hv : validAt C k a t) :
    p t ≤ explicitBound C k a t := by
  let y := D k p
  let α := dampedSup k a t
  let β := (C / k) * phi (k * t)
  let B := dampedBound C k a t
  have hα_nonneg : 0 ≤ α := dampedSup_nonneg hT ha ht k
  have hφ_nonneg : 0 ≤ phi (k * t) := phi_nonneg (mul_nonneg hk.le ht.1)
  have hβ_nonneg : 0 ≤ β := by positivity
  have hdisc : 4 * β * α ≤ 1 := by
    have : 4 * ((C / k) * phi (k * t)) * dampedSup k a t =
        4 * (C / k) * phi (k * t) * dampedSup k a t := by ring
    rw [this]
    exact hv
  have hB_eq : α + β * B ^ 2 = B := by
    have hBdef : B = 2 * α / (1 + Real.sqrt (1 - 4 * β * α)) := by
      simp only [B, dampedBound, α, β]
      congr 2; ring_nf
    rw [hBdef]
    exact quad_root_eq hdisc
  have hB_nonneg : 0 ≤ B := by
    have hpos : 0 < 1 + Real.sqrt (1 - 4 * (C / k) * phi (k * t) * dampedSup k a t) := by
      linarith [Real.sqrt_nonneg (1 - 4 * (C / k) * phi (k * t) * dampedSup k a t)]
    exact div_nonneg (by linarith) hpos.le
  have hy_data : Data T y := dataD hT hp.1 k
  have hy_le_B : ∀ s ∈ Icc 0 t, y s ≤ B := by
    rcases hα_nonneg.eq_or_lt with hα0 | hα_pos
    · intro s hs
      rcases ht.1.eq_or_lt with ht0 | ht_pos
      · have hs0 : s = 0 := le_antisymm (hs.2.trans_eq ht0.symm) hs.1
        subst hs0
        simp [y, D, hB_nonneg]
      · have ha0 : ∀ u ∈ Icc 0 t, a u = 0 := by
          intro u hu
          by_contra hne
          have hau_pos : 0 < a u := lt_of_le_of_ne (ha.2 u ⟨hu.1, hu.2.trans ht.2⟩) (Ne.symm hne)
          have hDt_pos : 0 < D k a t :=
            intervalIntegral.integral_pos ht_pos
              ((ker ha k t).1.mono (Icc_subset_Icc le_rfl ht.2))
              (fun x hx => (ker ha k t).2 x ⟨hx.1.le, hx.2.trans ht.2⟩)
              ⟨u, hu, mul_pos (Real.exp_pos _) hau_pos⟩
          have hDt_le : D k a t ≤ α := le_dampedSup hT ha ht ⟨ht.1, le_rfl⟩ k
          linarith
        have hp0 : ∀ u ∈ Icc 0 t, p u = 0 := by
          intro u hu
          apply le_antisymm _ (hp.1.2 u ⟨hu.1, hu.2.trans ht.2⟩)
          by_contra! hpu
          let ε := min (p u) (k ^ 2 / (2 * C))
          have hε_pos : 0 < ε := lt_min hpu (by positivity)
          have hε_le_pu : ε ≤ p u := min_le_left _ _
          have hε_lt : C * (ε / k) ^ 2 < ε := by
            have hε2 : ε ≤ k ^ 2 / (2 * C) := min_le_right _ _
            have h1 : C * ε ≤ k ^ 2 / 2 := by
              rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)] at hε2
              linarith
            have h2 : C * (ε / k) ^ 2 = (C * ε / k ^ 2) * ε := by field_simp [hk.ne']
            rw [h2]
            have h3 : C * ε / k ^ 2 ≤ 1 / 2 := by
              rw [div_le_iff₀ (by positivity : 0 < k ^ 2)]
              linarith
            nlinarith
          have hp_sub : Subsolution t C k a p :=
            ⟨⟨hp.1.1.mono (Icc_subset_Icc le_rfl ht.2),
              fun x hx => hp.1.2 x ⟨hx.1, hx.2.trans ht.2⟩⟩,
              fun x hx => hp.2 x ⟨hx.1, hx.2.trans ht.2⟩⟩
          have hcomp := comparison ht.1 hC hp_sub (con hε_pos.le t) (by
            intro x hx
            rw [ha0 x hx, zero_add]
            have hjc := jc hk hε_pos hx
            have hle1 : 1 - Real.exp (-(k * x)) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
            have h1 : J k (fun _ => ε) x ≤ (ε / k) ^ 2 :=
              hjc.trans (mul_le_of_le_one_right (by positivity) hle1)
            exact (mul_le_mul_of_nonneg_left h1 hC.le).trans_lt hε_lt)
          linarith [hcomp u hu]
        have hys : y s = 0 := by
          unfold y D
          have : ∫ u in 0..s, Real.exp (-(k * (s - u))) * p u = ∫ _ in 0..s, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro u hu
            rw [uIcc_of_le hs.1] at hu
            dsimp only
            rw [hp0 u ⟨hu.1, hu.2.trans hs.2⟩, mul_zero]
          rw [this, intervalIntegral.integral_zero]
        rw [hys]
        exact hB_nonneg
    · have hB_pos : 0 < B := by
        have hpos : 0 < 1 + Real.sqrt (1 - 4 * (C / k) * phi (k * t) * dampedSup k a t) := by
          linarith [Real.sqrt_nonneg (1 - 4 * (C / k) * phi (k * t) * dampedSup k a t)]
        exact div_pos (by linarith) hpos
      intro s hs
      by_contra! hgt
      have hy_cont_t : ContinuousOn y (Icc 0 t) := hy_data.1.mono (Icc_subset_Icc le_rfl ht.2)
      have hclosed : IsClosed (Icc 0 t ∩ y ⁻¹' Ici B) :=
        hy_cont_t.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hcomp : IsCompact (Icc 0 t ∩ y ⁻¹' Ici B) :=
        isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
      obtain ⟨s₀, hs₀, hleast⟩ := hcomp.exists_isLeast ⟨s, hs, hgt.le⟩
      have hs₀_mem : s₀ ∈ Icc 0 t := hs₀.1
      have hs₀_ge : B ≤ y s₀ := hs₀.2
      have hy0 : y 0 = 0 := by simp [y, D]
      have hs₀_pos : 0 < s₀ := by
        rcases hs₀_mem.1.eq_or_lt with h0 | hpos
        · exfalso; rw [← h0, hy0] at hs₀_ge; linarith
        · exact hpos
      have hs₀_le_B : ∀ u ∈ Icc 0 s₀, y u ≤ B := by
        intro u hu
        rcases hu.2.eq_or_lt with hEq | hlt
        · rw [hEq]
          by_contra! hltB
          have hmem : B ∈ Icc (y 0) (y s₀) := ⟨by rw [hy0]; exact hB_pos.le, hltB.le⟩
          obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hs₀_mem.1
            (hy_cont_t.mono (Icc_subset_Icc le_rfl hs₀_mem.2)) hmem
          have hx_mem : x ∈ Icc 0 t ∩ y ⁻¹' Ici B :=
            ⟨⟨hx.1, hx.2.trans hs₀_mem.2⟩, hxe.ge⟩
          have hs₀_le_x : s₀ ≤ x := hleast hx_mem
          have hxs₀ : x = s₀ := le_antisymm hx.2 hs₀_le_x
          rw [hxs₀] at hxe
          linarith
        · by_contra! hltB
          have hu_mem : u ∈ Icc 0 t ∩ y ⁻¹' Ici B :=
            ⟨⟨hu.1, hu.2.trans hs₀_mem.2⟩, hltB.le⟩
          exact hlt.not_ge (hleast hu_mem)
      have hys₀_eq : y s₀ = B := le_antisymm (hs₀_le_B s₀ ⟨hs₀_mem.1, le_rfl⟩) hs₀_ge
      have hs₀T : s₀ ∈ Icc 0 T := ⟨hs₀_mem.1, hs₀_mem.2.trans ht.2⟩
      have hD_step : y s₀ ≤ D k a s₀ + C * D k (J k p) s₀ := by
        have hJ_data : Data T (J k p) := dataD hT (prodD hT hp.1 k) k
        have hRHS_data : Data T (fun u => a u + C * J k p u) :=
          ⟨ha.1.add (continuousOn_const.mul hJ_data.1),
            fun u hu => add_nonneg (ha.2 u hu) (mul_nonneg hC.le (hJ_data.2 u hu))⟩
        have hm := monoD hp.1 hRHS_data hs₀T
          (fun u hu => hp.2 u ⟨hu.1, hu.2.trans hs₀T.2⟩) k
        have hlin : D k (fun u => a u + C * J k p u) s₀ = D k a s₀ + C * D k (J k p) s₀ := by
          unfold D
          have h1 : IntervalIntegrable
              (fun u => Real.exp (-(k * (s₀ - u))) * a u) volume 0 s₀ :=
            intg (ker ha k s₀) le_rfl hs₀T.1 hs₀T.2
          have h2 : IntervalIntegrable
              (fun u => C * (Real.exp (-(k * (s₀ - u))) * J k p u)) volume 0 s₀ :=
            (intg (ker hJ_data k s₀) le_rfl hs₀T.1 hs₀T.2).const_mul C
          have heq : (fun u => Real.exp (-(k * (s₀ - u))) * (a u + C * J k p u)) =
              fun u => Real.exp (-(k * (s₀ - u))) * a u +
                C * (Real.exp (-(k * (s₀ - u))) * J k p u) := by
            funext u; ring
          rw [heq, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
        rw [← hlin]
        exact hm
      have hDJ_lt : D k (J k p) s₀ < (phi (k * s₀) / k) * B ^ 2 := by
        rw [D_J_identity hT hp.1 hs₀T k, ← kernel_integral hk s₀,
          ← intervalIntegral.integral_mul_const]
        apply integral_lt_of_continuousOn_of_le_of_exists_lt hs₀_pos
        · exact ((by fun_prop : Continuous fun u =>
            ((1 + k * (s₀ - u)) / 2) * Real.exp (-(k * (s₀ - u)))).continuousOn).mul
            ((hy_cont_t.mono (Icc_subset_Icc le_rfl hs₀_mem.2)).pow 2)
        · exact ((by fun_prop : Continuous fun u =>
            ((1 + k * (s₀ - u)) / 2) * Real.exp (-(k * (s₀ - u)))).continuousOn).mul
            continuousOn_const
        · intro u hu
          have hK : 0 ≤ ((1 + k * (s₀ - u)) / 2) * Real.exp (-(k * (s₀ - u))) := by
            have : 0 ≤ k * (s₀ - u) := mul_nonneg hk.le (sub_nonneg.mpr hu.2)
            positivity
          have hyu_sq : (y u) ^ 2 ≤ B ^ 2 :=
            sq_le_sq' (by linarith [hy_data.2 u ⟨hu.1, hu.2.trans hs₀T.2⟩]) (hs₀_le_B u hu)
          exact mul_le_mul_of_nonneg_left hyu_sq hK
        · refine ⟨0, ⟨le_rfl, hs₀_pos.le⟩, ?_⟩
          have hK : 0 < ((1 + k * (s₀ - 0)) / 2) * Real.exp (-(k * (s₀ - 0))) := by
            have : 0 ≤ k * (s₀ - 0) := mul_nonneg hk.le (by linarith)
            positivity
          have hD0 : D k p 0 = 0 := by simp [D]
          rw [hD0]
          exact mul_lt_mul_of_pos_left
            (by rw [zero_pow (by norm_num)]; positivity : (0 : ℝ) ^ 2 < B ^ 2) hK
      have hphi_le : phi (k * s₀) ≤ phi (k * t) :=
        phi_mono (mul_nonneg hk.le hs₀_mem.1) (mul_nonneg hk.le ht.1)
          (mul_le_mul_of_nonneg_left hs₀_mem.2 hk.le)
      have hDJ_lt2 : D k (J k p) s₀ < (phi (k * t) / k) * B ^ 2 := by
        refine hDJ_lt.trans_le ?_
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hphi_le hk.le) (sq_nonneg B)
      have hDa_le : D k a s₀ ≤ α := le_dampedSup hT ha ht hs₀_mem k
      have hstrict : y s₀ < α + β * B ^ 2 := by
        have hmul : C * D k (J k p) s₀ < β * B ^ 2 := by
          have : β * B ^ 2 = C * ((phi (k * t) / k) * B ^ 2) := by
            simp only [β]; ring
          rw [this]
          exact mul_lt_mul_of_pos_left hDJ_lt2 hC
        linarith
      rw [hys₀_eq, hB_eq] at hstrict
      exact lt_irrefl B hstrict
  have hJ_bound : J k p t ≤ (1 - Real.exp (-(k * t)) / 2) * B ^ 2 := by
    rw [J_identity hT hp.1 ht k]
    have hyt_sq : (y t) ^ 2 ≤ B ^ 2 :=
      sq_le_sq' (by linarith [hy_data.2 t ht]) (hy_le_B t ⟨ht.1, le_rfl⟩)
    have hD_sq : D k (fun u => (y u) ^ 2) t ≤ D k (fun _ => B ^ 2) t := by
      have hy2 : Data T (fun u => (y u) ^ 2) := ⟨hy_data.1.pow 2, fun u _ => sq_nonneg _⟩
      exact monoD hy2 (con (sq_nonneg B) T) ht (fun u hu =>
        sq_le_sq' (by linarith [hy_data.2 u ⟨hu.1, hu.2.trans ht.2⟩]) (hy_le_B u hu)) k
    rw [dc hk] at hD_sq
    have h1 : (k / 2) * (B ^ 2 / k * (1 - Real.exp (-(k * t)))) =
        (1 / 2 - Real.exp (-(k * t)) / 2) * B ^ 2 := by
      field_simp [hk.ne']
    have h2 : (k / 2) * D k (fun u => (y u) ^ 2) t ≤
        (1 / 2 - Real.exp (-(k * t)) / 2) * B ^ 2 := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hD_sq (by positivity)
    linarith
  have hfinal := (hp.2 t ht).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hJ_bound hC.le) (a t))
  simpa only [explicitBound, B, mul_assoc] using hfinal

/-! Validity domain lemmas -/

private lemma validAt_downward {T C k : ℝ} {a : ℝ → ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hk : 0 < k) (ha : Data T a)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hv : validAt C k a t) :
    validAt C k a s := by
  unfold validAt at hv ⊢
  have hphi_le : phi (k * s) ≤ phi (k * t) :=
    phi_mono (mul_nonneg hk.le hs) (mul_nonneg hk.le (hs.trans hst))
      (mul_le_mul_of_nonneg_left hst hk.le)
  have hphi_nn : 0 ≤ phi (k * s) := phi_nonneg (mul_nonneg hk.le hs)
  have hsup_nn : 0 ≤ dampedSup k a s := dampedSup_nonneg hT ha ⟨hs, hst.trans ht⟩ k
  have hsup_le : dampedSup k a s ≤ dampedSup k a t :=
    csSup_le_csSup (dampedSup_bddAbove hT ha ⟨hs.trans hst, ht⟩ k)
      ⟨D k a 0, 0, ⟨le_rfl, hs⟩, rfl⟩
      (image_mono (Icc_subset_Icc le_rfl hst))
  have hC_nn : 0 ≤ 4 * (C / k) := by positivity
  calc
    4 * (C / k) * phi (k * s) * dampedSup k a s
      ≤ 4 * (C / k) * phi (k * t) * dampedSup k a t := by
        rw [mul_assoc (4 * (C / k)), mul_assoc (4 * (C / k))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hphi_le hsup_le hsup_nn (hphi_nn.trans hphi_le)) hC_nn
    _ ≤ 1 := hv

private lemma validAt_of_short_time {T C k : ℝ} {a : ℝ → ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hk : 0 < k) (ha : Data T a)
    (ht : t ∈ Icc 0 T) (hshort : 2 * C * sSup (a '' Icc 0 t) * t ^ 2 ≤ 1) :
    validAt C k a t := by
  unfold validAt
  set M := sSup (a '' Icc 0 t)
  have hbdd : BddAbove (a '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn (ha.1.mono (Icc_subset_Icc le_rfl ht.2))).bddAbove
  have hM_nn : 0 ≤ M := (ha.2 0 ⟨le_rfl, hT⟩).trans (le_csSup hbdd ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩)
  have hsup_le : dampedSup k a t ≤ M * t := by
    apply dampedSup_le ht.1
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hm : D k a s ≤ D k (fun _ => M) s :=
      monoD ha (con hM_nn T) hsT (fun u hu =>
        le_csSup hbdd ⟨u, ⟨hu.1, hu.2.trans hs.2⟩, rfl⟩) k
    rw [dc hk] at hm
    have hexp : 1 - Real.exp (-(k * s)) ≤ k * s := by
      have := Real.add_one_le_exp (-(k * s))
      linarith
    have h1 : M / k * (1 - Real.exp (-(k * s))) ≤ M * s := by
      have h2 : M / k * (1 - Real.exp (-(k * s))) ≤ M / k * (k * s) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      have h3 : M / k * (k * s) = M * s := by field_simp [hk.ne']
      linarith
    exact hm.trans (h1.trans (mul_le_mul_of_nonneg_left hs.2 hM_nn))
  have hphi_le : phi (k * t) ≤ (k * t) / 2 := phi_le_half (mul_nonneg hk.le ht.1)
  have hphi_nn : 0 ≤ phi (k * t) := phi_nonneg (mul_nonneg hk.le ht.1)
  have hsup_nn : 0 ≤ dampedSup k a t := dampedSup_nonneg hT ha ht k
  have ht0 : 0 ≤ t := ht.1
  calc
    4 * (C / k) * phi (k * t) * dampedSup k a t
      ≤ 4 * (C / k) * ((k * t) / 2) * (M * t) := by
        rw [mul_assoc (4 * (C / k)), mul_assoc (4 * (C / k))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hphi_le hsup_le hsup_nn (by positivity)) (by positivity)
    _ = 2 * C * M * t ^ 2 := by field_simp [hk.ne']; ring
    _ ≤ 1 := hshort

private lemma validAt_exists_subinterval {T C k : ℝ} {a : ℝ → ℝ}
    (hT : 0 < T) (hC : 0 < C) (hk : 0 < k) (ha : Data T a) :
    ∃ t₀ ∈ Ioc 0 T, ∀ t ∈ Icc 0 t₀, validAt C k a t := by
  set M := sSup (a '' Icc 0 T)
  have hbdd : BddAbove (a '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn ha.1).bddAbove
  have hM_nn : 0 ≤ M := (ha.2 0 ⟨le_rfl, hT.le⟩).trans (le_csSup hbdd ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
  let t₀ := min T (1 / (2 * C * M + 1))
  have ht₀_pos : 0 < t₀ := lt_min hT (by positivity)
  have ht₀_le_T : t₀ ≤ T := min_le_left _ _
  refine ⟨t₀, ⟨ht₀_pos, ht₀_le_T⟩, ?_⟩
  intro t ht
  apply validAt_of_short_time hT.le hC hk ha ⟨ht.1, ht.2.trans ht₀_le_T⟩
  have hMt_le : sSup (a '' Icc 0 t) ≤ M :=
    csSup_le_csSup hbdd ⟨a 0, 0, ⟨le_rfl, ht.1⟩, rfl⟩
      (image_mono (Icc_subset_Icc le_rfl (ht.2.trans ht₀_le_T)))
  have ht_le_inv : t ≤ 1 / (2 * C * M + 1) := ht.2.trans (min_le_right _ _)
  have ht_le_one : t ≤ 1 := by
    refine ht_le_inv.trans ?_
    rw [div_le_one (by positivity : (0 : ℝ) < 2 * C * M + 1)]
    nlinarith
  have ht_sq_le : t ^ 2 ≤ 1 / (2 * C * M + 1) := by
    nlinarith [ht.1]
  have hprod : 2 * C * M * t ^ 2 ≤ 1 := by
    calc
      2 * C * M * t ^ 2 ≤ 2 * C * M * (1 / (2 * C * M + 1)) :=
        mul_le_mul_of_nonneg_left ht_sq_le (by positivity)
      _ = 2 * C * M / (2 * C * M + 1) := by ring
      _ ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < 2 * C * M + 1)]
        linarith
  have hsub : 2 * C * sSup (a '' Icc 0 t) * t ^ 2 ≤ 2 * C * M * t ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMt_le (by positivity)) (sq_nonneg t)
  exact hsub.trans hprod

private lemma validAt_global_small_data {T C k : ℝ} {a : ℝ → ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hk : 0 < k) (ha : Data T a)
    (hsmall : ∀ t ∈ Icc 0 T, 4 * C * a t ≤ k ^ 2) :
    ∀ t ∈ Icc 0 T, validAt C k a t := by
  intro t ht
  unfold validAt
  have hsup_le : dampedSup k a t ≤ k / (4 * C) := by
    apply dampedSup_le ht.1
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hm : D k a s ≤ D k (fun _ => k ^ 2 / (4 * C)) s :=
      monoD ha (con (by positivity) T) hsT (fun u hu => by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C)]
        linarith [hsmall u ⟨hu.1, hu.2.trans hsT.2⟩]) k
    rw [dc hk] at hm
    have h1 : k ^ 2 / (4 * C) / k * (1 - Real.exp (-(k * s))) ≤ k / (4 * C) := by
      have h2 : k ^ 2 / (4 * C) / k = k / (4 * C) := by field_simp [hk.ne', hC.ne']
      rw [h2]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)
    exact hm.trans h1
  have hphi_le : phi (k * t) ≤ 1 := (phi_lt_one (mul_nonneg hk.le ht.1)).le
  have hsup_nn : 0 ≤ dampedSup k a t := dampedSup_nonneg hT ha ht k
  calc
    4 * (C / k) * phi (k * t) * dampedSup k a t
      ≤ 4 * (C / k) * 1 * (k / (4 * C)) := by
        rw [mul_assoc (4 * (C / k)), mul_assoc (4 * (C / k))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hphi_le hsup_le hsup_nn zero_le_one) (by positivity)
    _ = 1 := by field_simp [hk.ne', hC.ne']

/-! Sharp finite-time blowup above `k ^ 2 = 4 * C * M` -/

private lemma blowup_quad {C k M ε : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hε_pos : 0 < ε) (hε1 : 8 * C * ε ≤ 4 * C * M - k ^ 2) (hε2 : C * ε ≤ k ^ 2) (y : ℝ) :
    0 ≤ C * y ^ 2 - (k + C * ε / k) * y + (M - ε) := by
  have hmul : 0 < C * ε := mul_pos hC hε_pos
  have h3 : (C * ε / k) ^ 2 ≤ C * ε := by
    rw [div_pow, div_le_iff₀ (by positivity : 0 < k ^ 2)]
    have : (C * ε) ^ 2 ≤ k ^ 2 * (C * ε) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hε2 hmul.le
    linarith
  have hdisc_neg : (k + C * ε / k) ^ 2 - 4 * C * (M - ε) ≤ 0 := by
    have hexp : (k + C * ε / k) ^ 2 - 4 * C * (M - ε) =
        -(4 * C * M - k ^ 2) + 6 * C * ε + (C * ε / k) ^ 2 := by
      field_simp [hk.ne']
      ring
    rw [hexp]
    linarith
  have hsq : 0 ≤ (2 * C * y - (k + C * ε / k)) ^ 2 := sq_nonneg _
  have hid : 4 * C * (C * y ^ 2 - (k + C * ε / k) * y + (M - ε)) =
      (2 * C * y - (k + C * ε / k)) ^ 2 - ((k + C * ε / k) ^ 2 - 4 * C * (M - ε)) := by ring
  nlinarith

private lemma blowup_int_linear (hk : 0 < k) (t : ℝ) :
    ∫ u in 0..t, Real.exp (k * u) * (u + k * u ^ 2) =
      Real.exp (k * t) * (t ^ 2 - t / k + 1 / k ^ 2) - 1 / k ^ 2 := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.exp (k * x) * (x ^ 2 - x / k + 1 / k ^ 2))
    (a := 0) (b := t)
    (fun u _ => by
      have h1 : HasDerivAt (fun x => Real.exp (k * x)) (Real.exp (k * u) * k) u := by
        simpa using ((hasDerivAt_id' u).const_mul k).exp
      have ha : HasDerivAt (fun x => x ^ 2) (2 * u) u := by
        simpa [pow_one] using hasDerivAt_pow 2 u
      have hb : HasDerivAt (fun x => x / k) (1 / k) u := by
        simpa using (hasDerivAt_id' u).div_const k
      have h2 : HasDerivAt (fun x => x ^ 2 - x / k + 1 / k ^ 2) (2 * u - 1 / k) u :=
        (ha.sub hb).add_const (1 / k ^ 2)
      exact (h1.mul h2).congr_deriv (by field_simp [hk.ne']; ring))
    ((by fun_prop : Continuous fun u =>
      Real.exp (k * u) * (u + k * u ^ 2)).intervalIntegrable 0 t)
  rw [hFTC]
  simp

private noncomputable def blowupY (ε T₁' t : ℝ) : ℝ :=
  if t ≤ T₁' then ε * t else ε * T₁' ^ 2 / (2 * T₁' - t)

private noncomputable def blowupP (k ε T₁' t : ℝ) : ℝ :=
  if t ≤ T₁' then ε + k * ε * t
  else ε * T₁' ^ 2 / (2 * T₁' - t) ^ 2 + k * (ε * T₁' ^ 2 / (2 * T₁' - t))

private lemma blowupP_data {k ε T₁' T : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hT₁' : 0 < T₁') (hT₁'_lt : T₁' < T) (hT_lt : T < 2 * T₁') :
    Data T (blowupP k ε T₁') := by
  have hdenom_pos : ∀ u ∈ Icc 0 T, 0 < 2 * T₁' - u := fun u hu => by linarith [hu.2]
  constructor
  · have h1 : ContinuousOn (fun t => ε + k * ε * t) (Icc 0 T) := by fun_prop
    have h2 : ContinuousOn
        (fun t => ε * T₁' ^ 2 / (2 * T₁' - t) ^ 2 + k * (ε * T₁' ^ 2 / (2 * T₁' - t)))
        (Icc 0 T) := by
      refine ContinuousOn.add ?_ (continuousOn_const.mul ?_)
      · exact continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
          (fun u hu => pow_ne_zero 2 (hdenom_pos u hu).ne')
      · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          (fun u hu => (hdenom_pos u hu).ne')
    have hIcc_union : Icc 0 T = Icc 0 T₁' ∪ Icc T₁' T :=
      (Icc_union_Icc_eq_Icc hT₁'.le hT₁'_lt.le).symm
    rw [hIcc_union]
    have hp_left : ContinuousOn (blowupP k ε T₁') (Icc 0 T₁') :=
      (h1.mono (Icc_subset_Icc le_rfl hT₁'_lt.le)).congr (fun u hu => by
        simp [blowupP, hu.2])
    have hp_right : ContinuousOn (blowupP k ε T₁') (Icc T₁' T) :=
      (h2.mono (Icc_subset_Icc hT₁'.le le_rfl)).congr (fun u hu => by
        rcases hu.1.eq_or_lt with rfl | hlt
        · simp only [blowupP, le_rfl, ↓reduceIte]
          have hsub : 2 * T₁' - T₁' = T₁' := by ring
          rw [hsub]
          field_simp [hT₁'.ne']
        · simp [blowupP, not_le.mpr hlt])
    exact hp_left.union_of_isClosed hp_right isClosed_Icc isClosed_Icc
  · intro u hu
    simp only [blowupP]
    split_ifs with h
    · have : 0 ≤ u := hu.1; positivity
    · have hd := hdenom_pos u hu; positivity

private lemma blowup_D_eq {k ε T₁' T : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hT₁' : 0 < T₁') (hT₁'_lt : T₁' < T) (hT_lt : T < 2 * T₁')
    (ht : t ∈ Icc 0 T) :
    D k (blowupP k ε T₁') t = blowupY ε T₁' t := by
  have hp_cont : ContinuousOn (blowupP k ε T₁') (Icc 0 T) :=
    (blowupP_data hk hε hT₁' hT₁'_lt hT_lt).1
  have hdenom_pos : ∀ u ∈ Icc 0 T, 0 < 2 * T₁' - u := fun u hu => by linarith [hu.2]
  have hD_piece1 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T₁' →
      ∫ u in a..b, Real.exp (k * u) * blowupP k ε T₁' u =
        Real.exp (k * b) * (ε * b) - Real.exp (k * a) * (ε * a) := by
    intro a b ha hab hb
    have hcongr : ∫ u in a..b, Real.exp (k * u) * blowupP k ε T₁' u =
        ∫ u in a..b, Real.exp (k * u) * (ε + k * ε * u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hab] at hu
      simp [blowupP, hu.2.trans hb]
    rw [hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Real.exp (k * x) * (ε * x))
      (fun u _ => by
        have h1 : HasDerivAt (fun x => Real.exp (k * x)) (Real.exp (k * u) * k) u := by
          simpa using ((hasDerivAt_id' u).const_mul k).exp
        have h2 : HasDerivAt (fun x => ε * x) ε u := by
          simpa using (hasDerivAt_id' u).const_mul ε
        exact (h1.mul h2).congr_deriv (by ring))
      ((by fun_prop : Continuous fun u =>
        Real.exp (k * u) * (ε + k * ε * u)).intervalIntegrable a b)
  have hD_piece2 : ∀ a b : ℝ, T₁' ≤ a → a ≤ b → b ≤ T →
      ∫ u in a..b, Real.exp (k * u) * blowupP k ε T₁' u =
        Real.exp (k * b) * (ε * T₁' ^ 2 / (2 * T₁' - b)) -
        Real.exp (k * a) * (ε * T₁' ^ 2 / (2 * T₁' - a)) := by
    intro a b ha hab hb
    have hcongr : ∫ u in a..b, Real.exp (k * u) * blowupP k ε T₁' u =
        ∫ u in a..b, Real.exp (k * u) *
          (ε * T₁' ^ 2 / (2 * T₁' - u) ^ 2 + k * (ε * T₁' ^ 2 / (2 * T₁' - u))) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hab] at hu
      rcases (ha.trans hu.1).eq_or_lt with hEq | hlt
      · simp only [blowupP, ← hEq, le_rfl, ↓reduceIte]
        have hsub : 2 * T₁' - T₁' = T₁' := by ring
        rw [hsub]
        field_simp [hT₁'.ne']
      · simp [blowupP, not_le.mpr hlt]
    rw [hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Real.exp (k * x) * (ε * T₁' ^ 2 / (2 * T₁' - x)))
      (fun u hu => by
        rw [uIcc_of_le hab] at hu
        have hdu : 2 * T₁' - u ≠ 0 := (hdenom_pos u ⟨hT₁'.le.trans (ha.trans hu.1),
          hu.2.trans hb⟩).ne'
        have h1 : HasDerivAt (fun x => Real.exp (k * x)) (Real.exp (k * u) * k) u := by
          simpa using ((hasDerivAt_id' u).const_mul k).exp
        have hd : HasDerivAt (fun x => 2 * T₁' - x) (-1) u := by
          simpa using (hasDerivAt_id' u).const_sub (2 * T₁')
        have h2 : HasDerivAt (fun x => ε * T₁' ^ 2 / (2 * T₁' - x))
            (ε * T₁' ^ 2 / (2 * T₁' - u) ^ 2) u :=
          ((hasDerivAt_const u (ε * T₁' ^ 2)).div hd hdu).congr_deriv (by field_simp [hdu]; ring)
        exact (h1.mul h2).congr_deriv (by ring))
      (by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hab]
        refine ContinuousOn.mul (by fun_prop) (ContinuousOn.add ?_ (continuousOn_const.mul ?_))
        · exact continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
            (fun u hu => pow_ne_zero 2
              (hdenom_pos u ⟨hT₁'.le.trans (ha.trans hu.1), hu.2.trans hb⟩).ne')
        · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
            (fun u hu => (hdenom_pos u ⟨hT₁'.le.trans (ha.trans hu.1), hu.2.trans hb⟩).ne'))
  rw [factor]
  by_cases hle : t ≤ T₁'
  · rw [hD_piece1 0 t le_rfl ht.1 hle]
    simp only [blowupY, hle, ↓reduceIte, mul_zero, sub_zero]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · have hgt' : T₁' < t := not_le.mp hle
    have hI1 : IntervalIntegrable (fun u => Real.exp (k * u) * blowupP k ε T₁' u) volume 0 T₁' :=
      ((by fun_prop : ContinuousOn (fun u => Real.exp (k * u)) (Icc 0 T)).mul hp_cont
        |>.mono (Icc_subset_Icc le_rfl hT₁'_lt.le)).intervalIntegrable_of_Icc hT₁'.le
    have hI2 : IntervalIntegrable (fun u => Real.exp (k * u) * blowupP k ε T₁' u) volume T₁' t :=
      ((by fun_prop : ContinuousOn (fun u => Real.exp (k * u)) (Icc 0 T)).mul hp_cont
        |>.mono (Icc_subset_Icc hT₁'.le ht.2)).intervalIntegrable_of_Icc hgt'.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
      hD_piece1 0 T₁' le_rfl hT₁'.le le_rfl,
      hD_piece2 T₁' t le_rfl hgt'.le ht.2]
    have hmatch : ε * T₁' ^ 2 / (2 * T₁' - T₁') = ε * T₁' := by
      have hsub : 2 * T₁' - T₁' = T₁' := by ring
      rw [hsub]
      field_simp [hT₁'.ne']
    rw [hmatch]
    simp only [blowupY, hle, ↓reduceIte, mul_zero, sub_zero]
    have hcancel : Real.exp (k * T₁') * (ε * T₁') +
        (Real.exp (k * t) * (ε * T₁' ^ 2 / (2 * T₁' - t)) -
          Real.exp (k * T₁') * (ε * T₁')) =
        Real.exp (k * t) * (ε * T₁' ^ 2 / (2 * T₁' - t)) := by ring
    rw [hcancel, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private lemma sharp_blowup (C k M : ℝ) (hC : 0 < C) (hk : 0 < k) (hM : 0 < M)
    (hgt : k ^ 2 < 4 * C * M) :
    ∃ T : ℝ, 0 < T ∧ ∀ R : ℝ, ∃ p : ℝ → ℝ,
      Subsolution T C k (fun _ => M) p ∧ R < p T := by
  let η : ℝ := 4 * C * M - k ^ 2
  have hη : 0 < η := sub_pos.mpr hgt
  let ε : ℝ := min (η / (8 * C)) (k ^ 2 / C)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : 8 * C * ε ≤ 4 * C * M - k ^ 2 := by
    have h := min_le_left (η / (8 * C)) (k ^ 2 / C)
    change ε ≤ η / (8 * C) at h
    rwa [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * C), mul_comm] at h
  have hε2 : C * ε ≤ k ^ 2 := by
    have h := min_le_right (η / (8 * C)) (k ^ 2 / C)
    change ε ≤ k ^ 2 / C at h
    rwa [le_div_iff₀ hC, mul_comm] at h
  let T₁ : ℝ := max 1 (2 * (1 + k) / (C * ε))
  have hT₁_ge1 : 1 ≤ T₁ := le_max_left _ _
  have hT₁_pos : 0 < T₁ := by linarith
  have hT₁_ge : 2 * (1 + k) / (C * ε) ≤ T₁ := le_max_right _ _
  let T : ℝ := 2 * T₁
  have hT_pos : 0 < T := by positivity
  refine ⟨T, hT_pos, ?_⟩
  intro R
  let δ : ℝ := min (T₁ / 2) (k * ε * T₁ ^ 2 / (4 * (|R| + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le1 : δ ≤ T₁ / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ k * ε * T₁ ^ 2 / (4 * (|R| + 1)) := min_le_right _ _
  let T₁' : ℝ := T₁ + δ
  have hT₁'_gt : T₁ < T₁' := lt_add_of_pos_right T₁ hδ_pos
  have hT₁'_lt_T : T₁' < T := by simp only [T₁', T]; linarith
  have hT_lt : T < 2 * T₁' := by simp only [T₁', T]; linarith
  have hT₁'_pos : 0 < T₁' := by linarith
  have hp_data : Data T (blowupP k ε T₁') :=
    blowupP_data hk hε_pos hT₁'_pos hT₁'_lt_T hT_lt
  have hD_eq_y : ∀ u ∈ Icc 0 T, D k (blowupP k ε T₁') u = blowupY ε T₁' u := fun u hu =>
    blowup_D_eq hk hε_pos hT₁'_pos hT₁'_lt_T hT_lt hu
  refine ⟨blowupP k ε T₁', ⟨hp_data, ?_⟩, ?_⟩
  · intro t ht
    by_cases hle : t ≤ T₁'
    · have hJt : J k (blowupP k ε T₁') t =
          ε ^ 2 * t ^ 2 - ε ^ 2 / k * t + ε ^ 2 / k ^ 2 * (1 - Real.exp (-(k * t))) := by
        rw [J, factor]
        have hcongr : ∫ u in 0..t, Real.exp (k * u) *
            (blowupP k ε T₁' u * D k (blowupP k ε T₁') u) =
            ∫ u in 0..t, ε ^ 2 * (Real.exp (k * u) * (u + k * u ^ 2)) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le ht.1] at hu
          have hu_le : u ≤ T₁' := hu.2.trans hle
          dsimp only
          rw [hD_eq_y u ⟨hu.1, hu.2.trans ht.2⟩]
          simp only [blowupP, blowupY, hu_le, ↓reduceIte]
          ring
        rw [hcongr, intervalIntegral.integral_const_mul, blowup_int_linear hk t]
        have hexp : Real.exp (-(k * t)) * Real.exp (k * t) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc
          Real.exp (-(k * t)) *
              (ε ^ 2 * (Real.exp (k * t) * (t ^ 2 - t / k + 1 / k ^ 2) - 1 / k ^ 2))
            = ε ^ 2 * ((Real.exp (-(k * t)) * Real.exp (k * t)) *
                (t ^ 2 - t / k + 1 / k ^ 2) - Real.exp (-(k * t)) * (1 / k ^ 2)) := by ring
          _ = ε ^ 2 * (1 * (t ^ 2 - t / k + 1 / k ^ 2) - Real.exp (-(k * t)) * (1 / k ^ 2)) := by
                rw [hexp]
          _ = ε ^ 2 * t ^ 2 - ε ^ 2 / k * t + ε ^ 2 / k ^ 2 * (1 - Real.exp (-(k * t))) := by
                ring
      have hexp_le : Real.exp (-(k * t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg hk.le ht.1)
      have hJ_ge : (ε * t) ^ 2 - (ε / k) * (ε * t) ≤ J k (blowupP k ε T₁') t := by
        rw [hJt]
        have hrem : 0 ≤ ε ^ 2 / k ^ 2 * (1 - Real.exp (-(k * t))) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hexp_le)
        have hring : (ε * t) ^ 2 - (ε / k) * (ε * t) = ε ^ 2 * t ^ 2 - ε ^ 2 / k * t := by ring
        linarith
      have hq := blowup_quad hC hk hε_pos hε1 hε2 (ε * t)
      simp only [blowupP, hle, ↓reduceIte]
      have hmul : C * ((ε * t) ^ 2 - (ε / k) * (ε * t)) ≤ C * J k (blowupP k ε T₁') t :=
        mul_le_mul_of_nonneg_left hJ_ge hC.le
      have hring : C * ((ε * t) ^ 2 - ε / k * (ε * t)) =
          C * (ε * t) ^ 2 - (C * ε / k) * (ε * t) := by ring
      linarith
    · have hgt' : T₁' < t := not_le.mp hle
      have hJ_ge : (1 / 2 : ℝ) * (blowupY ε T₁' t) ^ 2 ≤ J k (blowupP k ε T₁') t := by
        rw [J_identity hT_pos.le hp_data ht k, hD_eq_y t ht]
        have hy2_data : Data T (fun u => (D k (blowupP k ε T₁') u) ^ 2) :=
          ⟨(dataD hT_pos.le hp_data k).1.pow 2, fun u _ => sq_nonneg _⟩
        have hnn : 0 ≤ (k / 2) * D k (fun u => (D k (blowupP k ε T₁') u) ^ 2) t :=
          mul_nonneg (by positivity) ((dataD hT_pos.le hy2_data k).2 t ht)
        linarith
      have hden : 0 < 2 * T₁' - t := by linarith [ht.2, hT_lt]
      have hden_le : 2 * T₁' - t ≤ T₁' := by linarith
      have hyt_eq : blowupY ε T₁' t = ε * T₁' ^ 2 / (2 * T₁' - t) := by simp [blowupY, hle]
      have hyt_ge : ε * T₁' ≤ blowupY ε T₁' t := by
        rw [hyt_eq, le_div_iff₀ hden]
        have := mul_le_mul_of_nonneg_left hden_le (mul_pos hε_pos hT₁'_pos).le
        linarith
      have hyt_pos : 0 < blowupY ε T₁' t := by linarith [mul_pos hε_pos hT₁'_pos]
      have hpt_eq : blowupP k ε T₁' t =
          (blowupY ε T₁' t) ^ 2 / (ε * T₁' ^ 2) + k * blowupY ε T₁' t := by
        simp only [blowupP, hle, ↓reduceIte, hyt_eq]
        field_simp [hε_pos.ne', hT₁'_pos.ne', hden.ne']
      have hcoeff : 1 / (ε * T₁' ^ 2) + k / (ε * T₁') ≤ C / 2 := by
        have hT₁'_ge1 : 1 ≤ T₁' := hT₁_ge1.trans hT₁'_gt.le
        have hsq : T₁' ≤ T₁' ^ 2 := by
          have := mul_le_mul_of_nonneg_right hT₁'_ge1 hT₁'_pos.le
          linarith
        have h1 : 1 / (ε * T₁' ^ 2) ≤ 1 / (ε * T₁') :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq hε_pos.le)
        have h2 : (1 + k) / (ε * T₁') ≤ (1 + k) / (ε * T₁) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hT₁'_gt.le hε_pos.le)
        have h3 : (1 + k) / (ε * T₁) ≤ C / 2 := by
          rw [div_le_iff₀ (by positivity : 0 < C * ε)] at hT₁_ge
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hsum : 1 / (ε * T₁') + k / (ε * T₁') = (1 + k) / (ε * T₁') := by ring
        linarith
      have hpt_le : blowupP k ε T₁' t ≤ (C / 2) * (blowupY ε T₁' t) ^ 2 := by
        rw [hpt_eq]
        have hk_le : k * blowupY ε T₁' t ≤ (k / (ε * T₁')) * (blowupY ε T₁' t) ^ 2 := by
          have hmul : k * blowupY ε T₁' t * (ε * T₁') ≤ k * (blowupY ε T₁' t) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hyt_ge (mul_pos hk hyt_pos).le
            linarith
          rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hε_pos hT₁'_pos)]
          exact hmul
        have hsum : (blowupY ε T₁' t) ^ 2 / (ε * T₁' ^ 2) +
            (k / (ε * T₁')) * (blowupY ε T₁' t) ^ 2 =
            (1 / (ε * T₁' ^ 2) + k / (ε * T₁')) * (blowupY ε T₁' t) ^ 2 := by ring
        have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (blowupY ε T₁' t))
        linarith
      have hCJ : (C / 2) * (blowupY ε T₁' t) ^ 2 ≤ C * J k (blowupP k ε T₁') t := by
        have := mul_le_mul_of_nonneg_left hJ_ge hC.le
        linarith
      linarith
  · have hnotle : ¬ T ≤ T₁' := not_le.mpr hT₁'_lt_T
    simp only [blowupP, hnotle, ↓reduceIte]
    have hsub : 2 * T₁' - T = 2 * δ := by simp only [T₁', T]; ring
    rw [hsub]
    have hterm1 : 0 ≤ ε * T₁' ^ 2 / (2 * δ) ^ 2 := by positivity
    have h2 : k * (ε * T₁ ^ 2 / (2 * δ)) ≤ k * (ε * T₁' ^ 2 / (2 * δ)) := by
      apply mul_le_mul_of_nonneg_left _ hk.le
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hsq : T₁ ^ 2 ≤ T₁' ^ 2 :=
        sq_le_sq' (by linarith) hT₁'_gt.le
      exact mul_le_mul_of_nonneg_left hsq hε_pos.le
    have h3 : 2 * (|R| + 1) ≤ k * (ε * T₁ ^ 2 / (2 * δ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (|R| + 1))] at hδ_le2
      have hrewrite : k * (ε * T₁ ^ 2 / (2 * δ)) = k * ε * T₁ ^ 2 / (2 * δ) := by ring
      rw [hrewrite, le_div_iff₀ (by positivity : 0 < 2 * δ)]
      linarith
    linarith [le_abs_self R, abs_nonneg R]

end OMA.P_mo_299520_c3

open OMA.P_mo_299520_c3

theorem OMA.solution : type_of% @OMA.S_mo_299520_c3.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro T C k a p hT hC hk ha hp
    exact ⟨fun t ht hv => explicit_bound_proof hT hC hk ha hp ht hv,
      fun b hb hs => comparison hT hC hp hb hs⟩
  · intro T C k a hT hC hk ha
    exact ⟨fun s t hs hst ht hv => validAt_downward hT hC hk ha hs hst ht hv,
      fun t ht hshort => validAt_of_short_time hT hC hk ha ht hshort,
      fun hTpos => validAt_exists_subinterval hTpos hC hk ha,
      fun hsmall => validAt_global_small_data hT hC hk ha hsmall⟩
  · intro C k M hC hk hM hgt
    exact sharp_blowup C k M hC hk hM hgt
