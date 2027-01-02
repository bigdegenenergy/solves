import OMAStatements.S_mo_203822_c3

/-!
The Gaussian estimates, root construction, and preliminary limits reuse
mo-203822-c2. The quantitative estimates identify the leading rates.
-/

open MeasureTheory Set Filter Real
open scoped Topology

namespace OMA.P_mo_203822_c3

open OMA.S_mo_203822_c3

noncomputable section

private def g (y : ℝ) := exp (-(y ^ 2))
private def a : ℝ := 2 / √π
private lemma ap : 0 < a := by unfold a; positivity
private lemma gc : Continuous g := by unfold g; fun_prop
private lemma gp (y : ℝ) : 0 < g y := exp_pos _

private lemma ed (z : ℝ) : HasDerivAt erfc (-(a * g z)) z :=
  (((gc.integral_hasStrictDerivAt 0 z).hasDerivAt.const_mul a).const_sub 1)

private lemma ec : Continuous erfc :=
  continuous_iff_continuousAt.2 fun z => (ed z).continuousAt

private lemma ea : StrictAnti erfc := by
  apply strictAnti_of_deriv_neg
  intro z
  rw [(ed z).deriv]
  exact neg_neg_of_pos (mul_pos ap (gp z))

private lemma elimTop : Tendsto erfc atTop (𝓝 0) := by
  have gi : Integrable g := by
    unfold g
    simpa using (integrable_exp_neg_mul_sq (b := (1:ℝ)) one_pos)
  have h := intervalIntegral_tendsto_integral_Ioi 0 gi.integrableOn
    (tendsto_id (α := ℝ) (x := atTop))
  have val : (∫ x in Ioi (0:ℝ), g x) = √π / 2 := by
    simpa [g] using integral_gaussian_Ioi (1:ℝ)
  rw [val] at h
  have he : (1:ℝ) - a * (√π / 2) = 0 := by
    unfold a
    have : 0 < √π := by positivity
    field_simp
    ring
  rw [← he]
  exact (h.const_mul a).const_sub 1

private lemma ep (z : ℝ) : 0 < erfc z := by
  have h : 0 ≤ erfc (z+1) :=
    le_of_tendsto elimTop ((eventually_ge_atTop (z+1)).mono fun _ hx => ea.antitone hx)
  exact h.trans_lt (ea (by linarith : z < z+1))

private lemma en (z : ℝ) : erfc (-z) = 2 - erfc z := by
  have h := intervalIntegral.integral_comp_neg g (a := (0:ℝ)) (b := z)
  simp only [neg_zero, show (fun x => g (-x)) = g from by ext x; simp [g]] at h
  rw [intervalIntegral.integral_symm 0 (-z)] at h
  change 1 - a * (∫ x in (0:ℝ)..-z, g x) = 2 - (1 - a * (∫ x in (0:ℝ)..z, g x))
  rw [h]
  ring

private def avg (x b : ℝ) := (1/2:ℝ) * erfc (x+b) + (1/2:ℝ) * erfc (x-b)

private lemma avg_pos (x b : ℝ) : 0 < avg x b :=
  add_pos (mul_pos (by norm_num) (ep _)) (mul_pos (by norm_num) (ep _))

private lemma avg_neg (x b : ℝ) : avg (-x) b = 2 - avg x b := by
  unfold avg
  rw [show -x+b = -(x-b) by ring, show -x-b = -(x+b) by ring, en, en]
  ring

private lemma avg_even (x b : ℝ) : avg x (-b) = avg x b := by
  simp [avg, sub_eq_add_neg, add_comm]

private lemma avg_zero (b : ℝ) : avg 0 b = 1 := by
  have := avg_neg 0 b
  rw [neg_zero] at this
  linarith

private lemma avg_x {x y : ℝ} (h : x ≤ y) (b : ℝ) : avg y b ≤ avg x b := by
  unfold avg
  exact add_le_add (mul_le_mul_of_nonneg_left (ea.antitone (by linarith)) (by norm_num))
    (mul_le_mul_of_nonneg_left (ea.antitone (by linarith)) (by norm_num))

private lemma avg_b {x : ℝ} (hx : 0 ≤ x) : MonotoneOn (avg x) (Ici 0) := by
  have h (b : ℝ) : HasDerivAt (avg x)
      (1/2 * (-(a * g (x+b)) * 1) + 1/2 * (-(a * g (x-b)) * -1)) b := by
    exact (((ed (x+b)).comp b ((hasDerivAt_id' b).const_add x)).const_mul (1/2:ℝ)).add
      (((ed (x-b)).comp b ((hasDerivAt_id' b).const_sub x)).const_mul (1/2:ℝ))
  have hd : Differentiable ℝ (avg x) := fun b => (h b).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn
    hd.differentiableOn ?_
  intro b hb
  have hb' : 0 ≤ b := interior_subset hb
  rw [(h b).deriv]
  have hg : g (x+b) ≤ g (x-b) := exp_le_exp.mpr (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left hg ap.le]

private lemma keq (n d x b : ℝ) : kernel n d x b = avg (d*x) (d*b) ^ n := by
  simp only [kernel, avg, mul_add, mul_sub]

private lemma kp (n d x b : ℝ) : 0 < kernel n d x b := by
  rw [keq]
  exact rpow_pos_of_pos (avg_pos _ _) _

private lemma kc (n d : ℝ) :
    Continuous (fun z : ℝ × ℝ => kernel n d z.1 z.2) := by
  simp only [keq]
  apply Continuous.rpow_const
  · unfold avg
    have h₁ : Continuous (fun z : ℝ × ℝ => d*z.1 + d*z.2) := by fun_prop
    have h₂ : Continuous (fun z : ℝ × ℝ => d*z.1 - d*z.2) := by fun_prop
    exact (continuous_const.mul (ec.comp h₁)).add (continuous_const.mul (ec.comp h₂))
  · exact fun _ => Or.inl (avg_pos _ _).ne'

private lemma kzero (n d b : ℝ) : kernel n d 0 b = 1 := by
  rw [keq, mul_zero, avg_zero, one_rpow]

private lemma kineg (n d x b : ℝ) : kernel n d x (-b) = kernel n d x b := by
  rw [keq, keq, mul_neg, avg_even]

private lemma kabs (n d x b : ℝ) : kernel n d x |b| = kernel n d x b := by
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, kineg]


private lemma korder {x y b c n d : ℝ} (hx : 0 ≤ y) (hxy : y ≤ x) (hb : 0 ≤ b)
    (hbc : b ≤ c) :
    (0 ≤ n*d → kernel n d x b ≤ kernel n d y c) ∧
    (n*d ≤ 0 → kernel n d y c ≤ kernel n d x b) := by
  rw [keq, keq]
  have base (v : ℝ) (hv : 0 ≤ v) : avg (v*x) (v*b) ≤ avg (v*y) (v*c) :=
    (avg_x (mul_le_mul_of_nonneg_left hxy hv) _).trans
      (avg_b (mul_nonneg hv hx) (mul_nonneg hv hb)
        (mul_nonneg hv (hb.trans hbc)) (mul_le_mul_of_nonneg_left hbc hv))
  rcases lt_trichotomy 0 d with hd|hd|hd
  · exact ⟨fun hn => rpow_le_rpow (avg_pos _ _).le (base d hd.le)
        (nonneg_of_mul_nonneg_left hn hd),
      fun hn => rpow_le_rpow_of_nonpos (avg_pos _ _) (base d hd.le)
        (nonpos_of_mul_nonpos_left hn hd)⟩
  · subst d; simp
  · have h := base (-d) (by linarith)
    simp only [neg_mul, avg_even, avg_neg] at h
    have h' : avg (d*y) (d*c) ≤ avg (d*x) (d*b) := by linarith
    exact ⟨fun hn => rpow_le_rpow_of_nonpos (avg_pos _ _) h'
        (nonpos_of_mul_nonpos_left (by rw [mul_neg]; linarith) (neg_pos.mpr hd)),
      fun hn => rpow_le_rpow (avg_pos _ _).le h'
        (nonneg_of_mul_nonneg_left (by rw [mul_neg]; linarith) (neg_pos.mpr hd))⟩

private lemma ic (n d b : ℝ) : Continuous (fun x => kernel n d x b * x) :=
  ((kc n d).comp (continuous_id.prodMk continuous_const)).mul continuous_id

private lemma jc (n d : ℝ) : Continuous (fun z : ℝ × ℝ => J n d z.1 z.2) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z : ℝ × ℝ => fun x => kernel n d x z.2 * x) ?_ continuous_fst
  exact ((kc n d).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).mul
    continuous_snd

private lemma jt (n d b : ℝ) : StrictMonoOn (fun t => J n d t b) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (((jc n d).comp (continuous_id.prodMk (continuous_const (y := b)))).continuousOn) ?_
  intro t ht
  rw [interior_Ici] at ht
  change 0 < deriv (fun z => ∫ x in (0:ℝ)..z, kernel n d x b * x) t
  rw [Continuous.deriv_integral _ (ic n d b)]
  exact mul_pos (kp _ _ _ _) ht

variable {n d x b c t u B m p R s : ℝ}

private lemma jb (ht : 0 ≤ t) (hb : 0 ≤ b) (hbc : b ≤ c) :
    (0 ≤ n*d → J n d t b ≤ J n d t c) ∧ (n*d ≤ 0 → J n d t c ≤ J n d t b) := by
  constructor
  · intro h
    refine intervalIntegral.integral_mono_on ht ((ic _ _ _).intervalIntegrable _ _)
      ((ic _ _ _).intervalIntegrable _ _) ?_
    exact fun _ hx => mul_le_mul_of_nonneg_right ((korder hx.1 le_rfl hb hbc).1 h) hx.1
  · intro h
    refine intervalIntegral.integral_mono_on ht ((ic _ _ _).intervalIntegrable _ _)
      ((ic _ _ _).intervalIntegrable _ _) ?_
    exact fun _ hx => mul_le_mul_of_nonneg_right ((korder hx.1 le_rfl hb hbc).2 h) hx.1

private lemma jt_le (n d b : ℝ) (ht : 0 ≤ t) (hu : t ≤ u) : J n d t b ≤ J n d u b :=
  (jt n d b).monotoneOn ht (ht.trans hu) hu

private lemma jtwo (h : n*d ≤ 0) (hb : 0 ≤ b) : 1 < J n d 2 b := by
  calc
    (1:ℝ) < ∫ x in (0:ℝ)..2, x := by rw [integral_id]; norm_num
    _ ≤ J n d 2 b := by
      refine intervalIntegral.integral_mono_on (by norm_num) (continuous_id.intervalIntegrable _ _)
        ((ic _ _ _).intervalIntegrable _ _) ?_
      intro x hx
      have hk := (korder (le_refl (0:ℝ)) hx.1 hb le_rfl).2 h
      rw [kzero] at hk
      exact le_mul_of_one_le_left hx.1 hk

private lemma avg_top (x : ℝ) : Tendsto (avg x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun b : ℝ => x+b) atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
  have h2 : Tendsto (fun b : ℝ => b-x) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_id.atTop_add tendsto_const_nhds
  have h := ((elimTop.comp h1).const_mul (1/2:ℝ)).add
    (((elimTop.comp h2).const_sub 2).const_mul (1/2:ℝ))
  norm_num [Function.comp_def] at h
  have ha : avg x = fun b => 1/2 * erfc (x+b) + 1/2 * (2 - erfc (b-x)) := by
    ext b
    unfold avg
    rw [← en, neg_sub]
  rw [ha]
  simpa using h

private lemma ktop (n x : ℝ) (hd : d ≠ 0) (hB : B ≠ 0) :
    Tendsto (fun t => kernel n d x (|B| * t)) atTop (𝓝 1) := by
  have hpos : 0 < |d| * |B| := mul_pos (abs_pos.mpr hd) (abs_pos.mpr hB)
  have h : Tendsto (fun t : ℝ => |d| * |B| * t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hpos).mpr tendsto_id
  have ha (t : ℝ) : avg (d*x) (d*(|B| * t)) = avg (d*x) (|d| * |B| * t) := by
    rw [← mul_assoc]
    rcases le_total 0 d with hd'|hd'
    · rw [abs_of_nonneg hd']
    · rw [abs_of_nonpos hd', neg_mul, neg_mul, avg_even]
  simp only [keq, ha]
  simpa only [Function.comp_def, one_rpow] using
    ((avg_top (d*x)).comp h).rpow_const (p := n) (Or.inl one_ne_zero)

private def H (n d B t : ℝ) := J n d t (|B| * t)
private def hit (n d B : ℝ) := {t : ℝ | 0 ≤ t ∧ 1 ≤ H n d B t}

private lemma hc (n d B : ℝ) : Continuous (H n d B) := by
  have h : Continuous (fun t : ℝ => (t, |B| * t)) := by fun_prop
  unfold H
  simpa only [Function.comp_def] using (jc n d).comp h

private lemma hzero (n d B : ℝ) : H n d B 0 = 0 := by simp [H, J]

private lemma hmono (h : 0 ≤ n*d ∨ B = 0) : StrictMonoOn (H n d B) (Ici 0) := by
  intro t ht u hu htu
  change 0 ≤ t at ht
  change 0 ≤ u at hu
  unfold H
  refine ((jt n d _) ht hu htu).trans_le ?_
  rcases h with h|rfl
  · exact (jb hu (mul_nonneg (abs_nonneg B) ht)
      (mul_le_mul_of_nonneg_left htu.le (abs_nonneg B))).1 h
  · simp

private lemma h_exists (hd : d ≠ 0) (hB : B ≠ 0) : (hit n d B).Nonempty := by
  rcases le_total (n*d) 0 with h|h
  · exact ⟨2, by norm_num, (jtwo h (by positivity : 0 ≤ |B| * 2)).le⟩
  obtain ⟨t, ht, hk⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((ktop n 2 hd hB).eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1)))).exists
  have ht0 : 0 ≤ t := by linarith
  refine ⟨t, ht0, ?_⟩
  apply le_trans _ (jt_le n d (|B| * t) (by norm_num : (0:ℝ) ≤ 2) ht)
  calc
    (1:ℝ) = ∫ x in (0:ℝ)..2, 1/2 * x := by
      rw [intervalIntegral.integral_const_mul, integral_id]; norm_num
    _ ≤ J n d 2 (|B| * t) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
        ((ic _ _ _).intervalIntegrable _ _) ?_
      intro x hx
      have hb : 0 ≤ |B| * t := by positivity
      exact mul_le_mul_of_nonneg_right (le_trans (le_of_lt hk)
        ((korder hx.1 hx.2 hb le_rfl).1 h)) hx.1


private lemma first (hne : (hit n d B).Nonempty) :
    0 < sInf (hit n d B) ∧ H n d B (sInf (hit n d B)) = 1 := by
  have hb : BddBelow (hit n d B) := ⟨0, fun _ ht => ht.1⟩
  have hcl : IsClosed (hit n d B) := isClosed_Ici.inter (isClosed_le continuous_const (hc _ _ _))
  obtain ⟨ht, ht'⟩ := hcl.csInf_mem hne hb
  refine ⟨ht.lt_of_ne (fun he => ?_), le_antisymm ?_ ht'⟩
  · rw [← he, hzero] at ht'; norm_num at ht'
  · by_contra! h
    obtain ⟨u, hu, he⟩ := intermediate_value_Ico ht (hc n d B).continuousOn
      (show (1:ℝ) ∈ Ico (H n d B 0) _ from ⟨by rw [hzero]; norm_num, h⟩)
    exact hu.2.not_ge (csInf_le hb (show u ∈ hit n d B from ⟨hu.1, he.ge⟩))

private lemma mag_iff : 0 < magnitude n d B ↔ (hit n d B).Nonempty := by
  change 0 < (sInf (hit n d B))⁻¹ ↔ _
  constructor
  · intro hp
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, Real.sInf_empty, inv_zero] at hp
    exact lt_irrefl _ hp
  · exact fun h => inv_pos.mpr (first h).1

private lemma mag_root (h : 0 < magnitude n d B) :
    H n d B (magnitude n d B)⁻¹ = 1 := by
  change H n d B ((sInf (hit n d B))⁻¹)⁻¹ = 1
  rw [inv_inv]
  exact (first (mag_iff.mp h)).2

private lemma mag_le (ht : 0 < t) (h : 1 ≤ H n d B t) : t⁻¹ ≤ magnitude n d B := by
  have hh : t ∈ hit n d B := ⟨ht.le, h⟩
  have hb : BddBelow (hit n d B) := ⟨0, fun _ hu => hu.1⟩
  exact (inv_le_inv₀ ht (first (show (hit n d B).Nonempty from ⟨t, hh⟩)).1).mpr
    (csInf_le hb hh)

private lemma mag_max (hp : 0 < m) (h : H n d B m⁻¹ = 1) : m ≤ magnitude n d B := by
  simpa only [inv_inv] using mag_le (inv_pos.mpr hp) h.ge

private lemma mag_eq (ho : 0 ≤ n*d ∨ B = 0) (hp : 0 < m) (h : H n d B m⁻¹ = 1) :
    m = magnitude n d B := by
  have hmag := hp.trans_le (mag_max hp h)
  exact inv_injective ((hmono ho).injOn (inv_pos.mpr hp).le (inv_pos.mpr hmag).le
    (h.trans (mag_root hmag).symm))

private lemma mag_ex (hd : d ≠ 0) :
    0 < magnitude n d B ↔ B ≠ 0 ∨ ∃ T : ℝ, 0 < T ∧ 1 < J n d T 0 := by
  rw [mag_iff]
  by_cases hB : B = 0
  · subst B
    simp only [ne_eq, not_true_eq_false, false_or]
    constructor
    · rintro ⟨t, ht, hh⟩
      simp only [H, abs_zero, zero_mul] at hh
      exact ⟨t+1, by linarith, hh.trans_lt ((jt n d 0) ht
        (show 0 ≤ t+1 by linarith) (by linarith))⟩
    · rintro ⟨t, ht, hh⟩
      exact ⟨t, ht.le, by simpa [H] using hh.le⟩
  · exact iff_of_true (h_exists hd hB) (Or.inl hB)

private lemma mag_lb (h : n*d ≤ 0) (B : ℝ) : 1/2 ≤ magnitude n d B := by
  rw [one_div]
  exact mag_le (by norm_num) (jtwo h (by positivity : 0 ≤ |B| * 2)).le

private lemma root_bound (h : n*d ≤ 0) (he : H n d B t = 1) : t < 2 := by
  by_contra! ht
  have ht0 : 0 ≤ t := by linarith
  have hgt := (jtwo h (by positivity : 0 ≤ |B| * t)).trans_le
    (jt_le n d (|B| * t) (by norm_num) ht)
  exact (ne_of_gt hgt) he


private lemma scpos (h : 1 < R*p) : 0 < scale p R :=
  Real.sqrt_pos.2 (mul_pos two_pos (sub_pos.mpr h))


private lemma scaled (hn : 1 < R*p) (hs : s = 1 ∨ s = -1) (hp : 0 < m) (B : ℝ) :
    Solves p R B (s*m) ↔ H (p-1) (s/scale p R) B m⁻¹ = 1 := by
  let n := p-1
  let d := s/scale p R
  let f := fun x : ℝ => kernel n d x (|B| * m⁻¹) * x
  have hsc := scpos hn
  have ht : 0 < m⁻¹ := by positivity
  have hs0 : s ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  have hsq : (s*m)^2 = m^2 := by rcases hs with rfl|rfl <;> ring
  have harg (x : ℝ) : x / (scale p R * (s*m)) = d * (x*m⁻¹) := by
    unfold d
    rcases hs with rfl|rfl <;> field_simp
  have haux (x : ℝ) :
      ((1/2:ℝ) * erfc ((x+B)/(scale p R * (s*m))) +
        1/2 * erfc ((x-B)/(scale p R * (s*m)))) ^ (p-1) * x = m * f (x*m⁻¹) := by
    unfold f
    rw [show |B| * m⁻¹ = |B*m⁻¹| by rw [abs_mul, abs_of_pos ht], kabs]
    unfold kernel n
    rw [harg, harg, add_mul, sub_mul]
    field_simp
  have hi := intervalIntegral.integral_comp_mul_right (a := (0:ℝ)) (b := 1) f ht.ne'
  rw [zero_mul, one_mul, inv_inv, smul_eq_mul] at hi
  unfold Solves
  simp only [ne_eq, mul_ne_zero hs0 hp.ne', not_false_eq_true, true_and, hsq, haux,
    intervalIntegral.integral_const_mul, hi]
  change m ^ 2 = m * (m * H n d B m⁻¹) ↔ H n d B m⁻¹ = 1
  rw [← mul_assoc, ← sq]
  exact ⟨fun he => mul_left_cancel₀ (pow_ne_zero 2 hp.ne') (he.symm.trans (mul_one _).symm),
    fun he => by rw [he, mul_one]⟩

private lemma mag_nn (n d B : ℝ) : 0 ≤ magnitude n d B := by
  by_cases h : (hit n d B).Nonempty
  · exact (mag_iff.mpr h).le
  · change 0 ≤ (sInf (hit n d B))⁻¹
    simp [not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]

private lemma jlim (n d u v : ℝ) :
    Tendsto (fun B : ℝ => J n d u (|B| * v)) (𝓝 0) (𝓝 (J n d u 0)) := by
  have hz : Continuous (fun B : ℝ => (u, |B| * v)) := by fun_prop
  have h : Continuous (fun B : ℝ => J n d u (|B| * v)) := by
    simpa only [Function.comp_def] using (jc n d).comp hz
  simpa using (h.tendsto 0)


private lemma upper {v : ℝ} (hv : magnitude n d 0 < v) :
    ∀ᶠ B : ℝ in 𝓝 0, ∀ m : ℝ, 0 < m → H n d B m⁻¹ = 1 → m < v := by
  have hv0 := (mag_nn n d 0).trans_lt hv
  have hv' := inv_pos.mpr hv0
  have hj : J n d v⁻¹ 0 < 1 := by
    by_contra! he
    have hm := mag_le (n := n) (d := d) (B := 0) hv' (by simpa [H] using he)
    rw [inv_inv] at hm
    exact hv.not_ge hm
  filter_upwards [(jlim n d v⁻¹ v⁻¹).eventually (gt_mem_nhds hj)] with B hB
  intro m hp he
  by_contra! hm
  have hmv := (inv_le_inv₀ hp hv0).mpr hm
  have ht := inv_pos.mpr hp
  unfold H at he
  have h₁ := he.ge.trans (jt_le n d _ ht.le hmv)
  rcases le_total 0 (n*d) with h|h
  · exact (not_le.mpr hB) (h₁.trans ((jb hv'.le (mul_nonneg (abs_nonneg B) ht.le)
      (mul_le_mul_of_nonneg_left hmv (abs_nonneg B))).1 h))
  · exact hj.not_ge (h₁.trans ((jb hv'.le le_rfl (mul_nonneg (abs_nonneg B) ht.le)).2 h))

private lemma lower {v : ℝ} (hv : v < magnitude n d 0) :
    ∀ᶠ B : ℝ in 𝓝 0, ∀ m : ℝ, 0 < m → H n d B m⁻¹ = 1 → v < m := by
  by_cases hv0 : 0 < v
  · have hv' := inv_pos.mpr hv0
    have hmag := hv0.trans hv
    have hj : 1 < J n d v⁻¹ 0 := by
      have he := mag_root hmag
      simp only [H, abs_zero, zero_mul] at he
      exact he.ge.trans_lt ((jt n d 0) (inv_pos.mpr hmag).le hv'.le
        ((inv_lt_inv₀ hmag hv0).mpr hv))
    filter_upwards [(jlim n d v⁻¹ 2).eventually (lt_mem_nhds hj)] with B hB
    intro m hp he
    by_contra! hm
    have hmv := (inv_le_inv₀ hv0 hp).mpr hm
    have ht := inv_pos.mpr hp
    have h₁ := (jt_le n d (|B| * m⁻¹) hv'.le hmv).trans he.le
    rcases le_total 0 (n*d) with h|h
    · exact hj.not_ge (((jb hv'.le le_rfl (mul_nonneg (abs_nonneg B) ht.le)).1 h).trans h₁)
    · exact (not_le.mpr hB) (((jb hv'.le (mul_nonneg (abs_nonneg B) ht.le)
        (mul_le_mul_of_nonneg_left (root_bound h he).le (abs_nonneg B))).2 h).trans h₁)
  · exact Eventually.of_forall fun _ _ hp _ => (le_of_not_gt hv0).trans_lt hp



private lemma e_exp (hx : 0 ≤ x) : erfc x ≤ exp (-(a*x)) := by
  let f := fun z : ℝ => erfc z - exp (-(a*z))
  have fd (z : ℝ) : HasDerivAt f (a * (exp (-(a*z)) - g z)) z := by
    have h := (ed z).sub (((hasDerivAt_id' z).const_mul a).neg.exp)
    rw [show a * (exp (-(a*z)) - g z) = -(a*g z) - exp (-(a*z)) * -(a*1) by ring]
    exact h
  have diff : Differentiable ℝ f := fun z => (fd z).differentiableAt
  apply sub_nonpos.mp
  change f x ≤ 0
  rcases le_total x a with h|h
  · have hm : AntitoneOn f (Icc 0 a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) diff.continuous.continuousOn
        diff.differentiableOn ?_
      intro z hz
      obtain ⟨hz0, hza⟩ := (show z ∈ Icc 0 a from interior_subset hz)
      rw [(fd z).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos ap.le (sub_nonpos.mpr
        (exp_le_exp.mpr (by nlinarith)))
    have h0 : f 0 = 0 := by simp [f, erfc]
    exact (hm ⟨le_rfl, ap.le⟩ ⟨hx, h⟩ hx).trans h0.le
  · have hm : MonotoneOn f (Ici a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) diff.continuous.continuousOn
        diff.differentiableOn ?_
      intro z hz
      have hz' : a ≤ z := interior_subset hz
      have hz0 := ap.le.trans hz'
      rw [(fd z).deriv]
      exact mul_nonneg ap.le (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith)))
    have hl : Tendsto (fun z : ℝ => a*z) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos ap).mpr tendsto_id
    have hf : Tendsto f atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_zero, f] using
        elimTop.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp hl)
    exact ge_of_tendsto hf ((eventually_ge_atTop x).mono fun _ hz => hm h (h.trans hz) hz)

private lemma exp_test (ht : 0 ≤ t)
    (hk : ∀ x ∈ Icc 0 t, kernel n d x b ≤ exp (-x)) : J n d t b < 1 := by
  let F := fun x : ℝ => (-x-1) * exp (-x)
  have hf (x : ℝ) : HasDerivAt F (exp (-x) * x) x := by
    have h := (hasDerivAt_id' x).neg
    rw [show exp (-x) * x = -1 * exp (-x) + (-x-1) * (exp (-x) * -1) by ring]
    exact (h.sub_const 1).mul h.exp
  have hi : Continuous (fun x : ℝ => exp (-x) * x) := by fun_prop
  calc
    J n d t b ≤ ∫ x in (0:ℝ)..t, exp (-x) * x := by
      refine intervalIntegral.integral_mono_on ht ((ic _ _ _).intervalIntegrable _ _)
        (hi.intervalIntegrable _ _) (fun x hx => mul_le_mul_of_nonneg_right (hk x hx) hx.1)
    _ = F t - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hf x) (hi.intervalIntegrable _ _)
    _ < 1 := by
      simp only [F, neg_zero, exp_zero, mul_one]
      linarith [mul_neg_of_neg_of_pos (show -t-1 < 0 by linarith) (exp_pos (-t))]

private lemma exp_compare {k : ℝ} (hx : 0 ≤ x) (hn : 0 ≤ n) (h : 1 ≤ n*d*k)
    (ha : avg (d*x) (d*b) ≤ exp (-(k*(d*x)))) :
    kernel n d x b ≤ exp (-x) := by
  rw [keq]
  apply le_trans (Real.rpow_le_rpow (avg_pos _ _).le ha hn)
  rw [← Real.exp_mul, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right h hx]

private lemma growth (hR : 0 < R) {k : ℝ} (hk : 0 < k) (C : ℝ) :
    ∀ᶠ p : ℝ in atTop, C ≤ (p-1)*(1/scale p R)*k := by
  let L := C/k
  have hlim : Tendsto (fun p : ℝ => R*p) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hR).mpr tendsto_id
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop (8*R*L^2),
    hlim.eventually_gt_atTop 1] with p hp hpl hr
  have hp' : 0 < p := by linarith
  have hsc := scpos hr
  have hs : scale p R ^ 2 = 2*(R*p-1) :=
    Real.sq_sqrt (by linarith)
  have hsq : (L * scale p R)^2 ≤ (p/2)^2 := by
    rw [mul_pow, hs]
    nlinarith only [mul_le_mul_of_nonneg_right hpl hp'.le, sq_nonneg L]
  have hle : L * scale p R ≤ p/2 := by
    by_contra! hgt
    nlinarith
  rw [← div_le_iff₀ hk, ← mul_div_assoc, mul_one, le_div_iff₀ hsc]
  exact hle.trans (by linarith)

private lemma pos_exists (h : 1 < R*p) (B : ℝ) (hn : 0 ≤ p-1)
    (hlarge : 1 ≤ (p-1)*(1/scale p R)*a) :
    (∃ m : ℝ, 0 < m ∧ Solves p R B m) ↔ B ≠ 0 := by
  have hd := one_div_pos.mpr (scpos h)
  constructor
  · rintro ⟨m, hp, hm⟩ rfl
    have he := (scaled h (Or.inl rfl) hp 0).mp (by simpa using hm)
    simp only [H, abs_zero, zero_mul] at he
    have hlt : J (p-1) (1/scale p R) m⁻¹ 0 < 1 := by
      apply exp_test (inv_pos.mpr hp).le
      intro x hx
      apply exp_compare hx.1 hn hlarge
      rw [mul_zero, avg, add_zero, sub_zero]
      linarith [e_exp (mul_nonneg hd.le hx.1)]
    exact hlt.ne he
  · intro hB
    have hmag : 0 < magnitude (p-1) (1/scale p R) B :=
      (mag_ex hd.ne').mpr (Or.inl hB)
    exact ⟨_, hmag, by simpa using (scaled h (Or.inl rfl) hmag B).mpr (mag_root hmag)⟩

/- The large exponent is controlled by the Gaussian density near the shift. -/
private lemma avg_deficit (y z : ℝ) :
    1 - avg y z = (a/2) * ∫ v in (z-y)..(z+y), g v := by
  unfold avg erfc
  rw [show y - z = -(z-y) by ring]
  have e := en (z-y)
  unfold erfc at e
  rw [e]
  change 1 - (1/2 * (1-a*(∫ v in (0:ℝ)..(y+z), g v)) +
    1/2 * (2-(1-a*(∫ v in (0:ℝ)..(z-y), g v)))) = (a/2) * _
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (gc.intervalIntegrable 0 (z-y)) (gc.intervalIntegrable (z-y) (z+y))
  unfold a at ha ⊢
  rw [add_comm y z, ← ha]
  ring

private lemma avg_deficit_lower {y z M : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hM : z+y ≤ M) :
    a * g M * y ≤ 1 - avg y z := by
  rw [avg_deficit]
  have h : (∫ _ in (z-y)..(z+y), g M) ≤ ∫ v in (z-y)..(z+y), g v := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (gc.intervalIntegrable _ _)
    intro v hv
    unfold g
    apply exp_le_exp.mpr
    have hv' : -M ≤ v := by linarith [hv.1]
    exact neg_le_neg (sq_le_sq' hv' (hv.2.trans hM))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  rw [show a * g M * y = (a/2) * ((z+y-(z-y))*g M) by ring]
  exact mul_le_mul_of_nonneg_left h (by positivity [ap])

private lemma avg_deficit_upper {y z M : ℝ} (hy : 0 ≤ y) (hM : 0 ≤ M)
    (h : M ≤ z-y) : 1 - avg y z ≤ a * g M * y := by
  rw [avg_deficit]
  have h' : (∫ v in (z-y)..(z+y), g v) ≤ ∫ _ in (z-y)..(z+y), g M := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (gc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    intro v hv
    unfold g
    apply exp_le_exp.mpr
    exact neg_le_neg (sq_le_sq' (by linarith [hv.1]) (h.trans hv.1))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h'
  rw [show a * g M * y = (a/2) * ((z+y-(z-y))*g M) by ring]
  exact mul_le_mul_of_nonneg_left h' (by positivity [ap])

private lemma g_sqrt_log {p q : ℝ} (hp : 1 ≤ p) (hq : 0 ≤ q) :
    g (√(q * log p)) = p ^ (-q) := by
  rw [g, Real.sq_sqrt (mul_nonneg hq (log_nonneg hp)), rpow_def_of_pos (by linarith : 0 < p)]
  congr 1
  ring

private lemma sqrt_scale_bounds (hp : 2 ≤ p) (hR : 0 < R) (hr : 2 ≤ R*p) :
    √p / (2 * √(2*R)) ≤ (p-1) * (1/scale p R) ∧
    (p-1) * (1/scale p R) ≤ √p / √R := by
  have hp0 : 0 < p := by linarith
  have hs := scpos (show 1 < R*p by linarith)
  have hs₁ : √R * √p ≤ scale p R := by
    rw [← Real.sqrt_mul hR.le]
    apply Real.sqrt_le_sqrt
    unfold scale at *
    linarith
  have hs₂ : scale p R ≤ √(2*R) * √p := by
    rw [← Real.sqrt_mul (show 0 ≤ 2*R by positivity)]
    apply Real.sqrt_le_sqrt
    linarith
  constructor
  · rw [mul_one_div, le_div_iff₀ hs, div_mul_eq_mul_div,
      div_le_iff₀ (show 0 < 2 * √(2*R) by positivity)]
    calc
      √p * scale p R ≤ √p * (√(2*R) * √p) :=
        mul_le_mul_of_nonneg_left hs₂ (Real.sqrt_nonneg _)
      _ = p * √(2*R) := by rw [show √p * (√(2*R) * √p) = (√p)^2 * √(2*R) by ring, Real.sq_sqrt hp0.le]
      _ ≤ (p-1) * (2*√(2*R)) := by
        nlinarith [mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (2*R))]
  · rw [mul_one_div, div_le_div_iff₀ hs (Real.sqrt_pos.2 hR)]
    calc
      (p-1) * √R ≤ p * √R := by gcongr; linarith
      _ = √p * (√R * √p) := by nth_rw 1 [← Real.sq_sqrt hp0.le]; ring
      _ ≤ √p * scale p R := mul_le_mul_of_nonneg_left hs₁ (Real.sqrt_nonneg _)

private lemma multiply_gaussian (hR : 0 < R) {q : ℝ} (hq : q < 1/2) (C k : ℝ)
    (hk : 0 < k) :
    ∀ᶠ p : ℝ in atTop, C ≤ (p-1) * (1/scale p R) * k * p ^ (-q) := by
  have lim : Tendsto (fun p : ℝ => (k / (2*√(2*R))) * p ^ ((1/2:ℝ)-q)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hq)).const_mul_atTop (by positivity)
  have hr : Tendsto (fun p : ℝ => R*p) atTop atTop := tendsto_id.const_mul_atTop hR
  filter_upwards [eventually_ge_atTop (2:ℝ), hr.eventually_ge_atTop 2,
    lim.eventually_ge_atTop C] with p hp hpr h
  have hp0 : 0 < p := by linarith
  apply h.trans
  rw [sub_eq_add_neg, rpow_add hp0, ← sqrt_eq_rpow]
  calc
    _ = (√p / (2*√(2*R))) * k * p ^ (-q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sqrt_scale_bounds hp hR hpr).1 hk.le)
        (rpow_nonneg hp0.le _)

private lemma damp_gaussian (hR : 0 < R) {q : ℝ} (hq : 1/2 < q) (k : ℝ)
    (hk : 0 < k) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ p : ℝ in atTop, (p-1) * (1/scale p R) * k * p ^ (-q) < C := by
  have lim : Tendsto (fun p : ℝ => (k / √R) * p ^ (- (q - 1/2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).const_mul (k / √R)
  have hr : Tendsto (fun p : ℝ => R*p) atTop atTop := tendsto_id.const_mul_atTop hR
  filter_upwards [eventually_ge_atTop (2:ℝ), hr.eventually_ge_atTop 2,
    lim.eventually (gt_mem_nhds hC)] with p hp hpr h
  have hp0 : 0 < p := by linarith
  apply lt_of_le_of_lt _ h
  rw [show -(q - 1/2) = (1/2:ℝ) + -q by ring, rpow_add hp0, ← sqrt_eq_rpow]
  calc
    _ ≤ (√p / √R) * k * p ^ (-q) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sqrt_scale_bounds hp hR hpr).2 hk.le)
        (rpow_nonneg hp0.le _)
    _ = _ := by ring

private def trial (R B q p : ℝ) : ℝ := scale p R * √(q * log p) / |B|

private lemma trial_tendsto (hR : 0 < R) (hB : B ≠ 0) {q : ℝ} (hq : 0 < q) :
    Tendsto (trial R B q) atTop atTop := by
  have hr : Tendsto (fun p : ℝ => R*p) atTop atTop := tendsto_id.const_mul_atTop hR
  have hs : Tendsto (fun p : ℝ => scale p R) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_atTop_add_const_right atTop (-1) hr).const_mul_atTop two_pos)
  have hl : Tendsto (fun p : ℝ => √(q * log p)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop hq)
  change Tendsto (fun p => scale p R * √(q * log p) / |B|) atTop atTop
  simpa only [div_eq_mul_inv] using
    (hs.atTop_mul_atTop₀ hl).atTop_mul_const (inv_pos.mpr (abs_pos.mpr hB))

private lemma trial_small (hR : 0 < R) (hB : B ≠ 0) {q : ℝ} (hq : 0 < q)
    (hq' : q < 1/2) :
    ∀ᶠ p : ℝ in atTop, H (p-1) (1/scale p R) B (trial R B q p) < 1 := by
  obtain ⟨r, hqr, hr⟩ := exists_between hq'
  let w := min 1 (((√r / √q) - 1) * |B|)
  have hw : 0 < w := by
    apply lt_min one_pos
    apply mul_pos _ (abs_pos.mpr hB)
    exact sub_pos.mpr ((one_lt_div (Real.sqrt_pos.2 hq)).mpr (Real.sqrt_lt_sqrt hq.le hqr))
  have hw₁ : w ≤ 1 := min_le_left _ _
  have hroot : √q + w * (√q / |B|) ≤ √r := by
    have hb := abs_pos.mpr hB
    have h' := mul_le_mul_of_nonneg_right (show w ≤ _ from min_le_right 1 (((√r / √q) - 1) * |B|)) (show 0 ≤ √q / |B| by positivity)
    have eq : (√r / √q - 1) * |B| * (√q / |B|) = √r - √q := by
      field_simp
    rw [eq] at h'
    linarith
  have hlim : Tendsto (fun p : ℝ => R*p) atTop atTop := tendsto_id.const_mul_atTop hR
  filter_upwards [eventually_ge_atTop (2:ℝ), hlim.eventually_ge_atTop 2,
    multiply_gaussian hR hr 1 (w*a) (mul_pos hw ap)] with p hp hrp hg
  have hsc := scpos (show 1 < R*p by linarith)
  have hl : 0 ≤ log p := log_nonneg (by linarith)
  let t := trial R B q p
  let d := 1/scale p R
  have hd : 0 < d := by positivity
  have ht : 0 ≤ t := by unfold t trial; positivity
  let b := |B| *t
  have hb : 0 ≤ b := by positivity
  have hdb : d*b = √q * √(log p) := by
    unfold d b t trial
    rw [Real.sqrt_mul hq.le]
    field_simp
  have hdt : d*t = (√q / |B|) * √(log p) := by
    unfold d t trial
    rw [Real.sqrt_mul hq.le]
    field_simp
  apply exp_test ht
  intro x hx
  apply exp_compare hx.1 (by linarith)
    (show 1 ≤ (p-1)*d*(w*a*p^(-r)) by
      calc
        1 ≤ (p-1)*d*(w*a)*p^(-r) := hg
        _ = _ := by ring)
  have hxy : w * (d*x) ≤ d*x := mul_le_of_le_one_left (mul_nonneg hd.le hx.1) hw₁
  have hh : d*b + w * (d*x) ≤ √(r * log p) := by
    calc
      _ ≤ d*b + w * (d*t) := by gcongr; exact hx.2
      _ = (√q + w * (√q / |B|)) * √(log p) := by rw [hdb, hdt]; ring
      _ ≤ _ := by rw [Real.sqrt_mul (hq.le.trans hqr.le)]; gcongr
  have hdef := avg_deficit_lower (mul_nonneg hw.le (mul_nonneg hd.le hx.1))
    (mul_nonneg hd.le hb) hh
  rw [g_sqrt_log (by linarith) (hq.le.trans hqr.le)] at hdef
  have hm := avg_x hxy (d*b)
  have he := add_one_le_exp (-(w*a*p^(-r)*(d*x)))
  linarith only [hdef, hm, he, show a*p^(-r)*(w*(d*x)) = w*a*p^(-r)*(d*x) by ring]

private lemma trial_large (hR : 0 < R) (hB : B ≠ 0) {q : ℝ} (hq : 1/2 < q) :
    ∀ᶠ p : ℝ in atTop, 1 < H (p-1) (1/scale p R) B (trial R B q p) := by
  obtain ⟨r, hr, hrq⟩ := exists_between hq
  have hr0 : 0 < r := by linarith
  have hq0 := hr0.trans hrq
  have hgap : 0 < √q - √r := sub_pos.mpr (Real.sqrt_lt_sqrt hr0.le hrq)
  have hlim : Tendsto (fun p : ℝ => R*p) atTop atTop := tendsto_id.const_mul_atTop hR
  have hs : Tendsto (fun p : ℝ => √(log p)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (2:ℝ), hlim.eventually_ge_atTop 2,
    (trial_tendsto hR hB hq0).eventually_ge_atTop 2,
    hs.eventually_ge_atTop (2 / (√q - √r)),
    damp_gaussian hR hr (2*a) (by positivity [ap]) (by norm_num : (0:ℝ) < 1/4)]
    with p hp hpr ht hs' hg
  have hsc := scpos (show 1 < R*p by linarith)
  let d := 1/scale p R
  let t := trial R B q p
  let b := |B| *t
  have hd : 0 < d := by positivity
  have hd₁ : d ≤ 1 := by
    apply (div_le_one hsc).2
    rw [scale, Real.one_le_sqrt]
    linarith
  have hdb : d*b = √q * √(log p) := by
    unfold d b t trial
    rw [Real.sqrt_mul hq0.le]
    field_simp
  have hbound : ∀ x ∈ Icc (0:ℝ) 2, (3/4:ℝ) ≤ kernel (p-1) d x b := by
    intro x hx
    have hdx : d*x ≤ 2 := (mul_le_of_le_one_left hx.1 hd₁).trans hx.2
    have hsmall : √(r * log p) ≤ d*b - d*x := by
      rw [Real.sqrt_mul hr0.le, hdb]
      have := (div_le_iff₀ hgap).mp hs'
      linarith only [this, hdx, show √(log p) * (√q - √r) =
        √q * √(log p) - √r * √(log p) by ring]
    have he := avg_deficit_upper (mul_nonneg hd.le hx.1) (Real.sqrt_nonneg _) hsmall
    rw [g_sqrt_log (by linarith) hr0.le] at he
    have he' : (p-1) * (1 - avg (d*x) (d*b)) ≤ 1/4 := by
      have hn : 0 ≤ p-1 := by linarith
      calc
        _ ≤ (p-1) * (a * p ^ (-r) * (d*x)) := mul_le_mul_of_nonneg_left he hn
        _ = ((p-1)*d*(2*a)*p^(-r)) * (x/2) := by ring
        _ ≤ (p-1)*d*(2*a)*p^(-r) := by
          apply mul_le_of_le_one_right (by positivity [ap])
          linarith [hx.2]
        _ ≤ _ := hg.le
    rw [keq]
    have bern := one_add_mul_self_le_rpow_one_add (s := avg (d*x) (d*b) - 1)
      (by linarith [avg_pos (d*x) (d*b)]) (show 1 ≤ p-1 by linarith)
    rw [show 1 + (avg (d*x) (d*b)-1) = avg (d*x) (d*b) by ring] at bern
    linarith only [bern, he', show (p-1)*(1 - avg (d*x) (d*b)) =
      -(p-1)*(avg (d*x) (d*b)-1) by ring]
  change 1 < J (p-1) d t b
  apply lt_of_lt_of_le _ (jt_le _ _ _ (show (0:ℝ) ≤ 2 by norm_num) ht)
  calc
    (1:ℝ) < ∫ x in (0:ℝ)..2, (3/4:ℝ)*x := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      norm_num
    _ ≤ _ := intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      ((ic _ _ _).intervalIntegrable _ _)
      (fun x hx => mul_le_mul_of_nonneg_right (hbound x hx) hx.1)

private lemma mag_trial {t : ℝ} (ht : 0 < t) (hB : B ≠ 0) (hd : d ≠ 0)
    (hnd : 0 ≤ n*d) :
    let m := magnitude n d B
    0 < m ∧ (H n d B t < 1 → m*t < 1) ∧ (1 < H n d B t → 1 < m*t) := by
  let m := magnitude n d B
  have hm : 0 < m := (mag_ex hd).mpr (Or.inl hB)
  have hroot : H n d B m⁻¹ = 1 := mag_root hm
  have mono := hmono (n := n) (d := d) (B := B) (Or.inl hnd)
  refine ⟨hm, ?_, ?_⟩
  · intro h
    have htt : t < m⁻¹ := by
      by_contra! hge
      exact h.not_ge (hroot.ge.trans (mono.monotoneOn (inv_nonneg.mpr hm.le) ht.le hge))
    rw [← mul_inv_cancel₀ hm.ne']
    exact mul_lt_mul_of_pos_left htt hm
  · intro h
    have htt : m⁻¹ < t := by
      by_contra! hle
      exact h.not_ge ((mono.monotoneOn ht.le (inv_nonneg.mpr hm.le) hle).trans hroot.le)
    rw [← mul_inv_cancel₀ hm.ne']
    exact mul_lt_mul_of_pos_left htt hm

private lemma large_rate (hR : 0 < R) (hB : B ≠ 0) :
    Tendsto (fun p : ℝ => magnitude (p-1) (1/scale p R) B *
          √((R*p-1) * log p)) atTop (𝓝 |B|) := by
  let L := fun p : ℝ => √((R*p-1) * log p)
  let m := fun p : ℝ => magnitude (p-1) (1/scale p R) B
  have hb := abs_pos.mpr hB
  have hrp : Tendsto (fun p : ℝ => R*p) atTop atTop := tendsto_id.const_mul_atTop hR
  have trial_eq (k : ℝ) (hk : 0 < k) {p : ℝ} (hp : 1 ≤ p) (hr : 1 < R*p) :
      trial R B ((|B| / k)^2/2) p * k = L p := by
    have hlog := log_nonneg hp
    have h := sub_pos.mpr hr
    have hk' : 0 ≤ |B| / k := by positivity
    unfold trial scale L
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_mul (show 0 ≤ (|B| /k)^2/2 by positivity),
      Real.sqrt_mul h.le, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hk']
    have hx : √(2 * (R*p-1)) = √2 * √(R*p-1) :=
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) _
    field_simp
  have bracket (k : ℝ) (hk : 0 < k) :
      ∀ᶠ p : ℝ in atTop,
        (H (p-1) (1/scale p R) B (trial R B ((|B| /k)^2/2) p) < 1 → m p * L p < k) ∧
        (1 < H (p-1) (1/scale p R) B (trial R B ((|B| /k)^2/2) p) → k < m p * L p) := by
    filter_upwards [eventually_gt_atTop (1:ℝ), hrp.eventually_gt_atTop 1] with p hp hr
    have hlog := log_pos hp
    have hsc := scpos hr
    have ht : 0 < trial R B ((|B| /k)^2/2) p := by unfold trial; positivity
    have hd : 0 < 1 / scale p R := one_div_pos.mpr hsc
    have h := mag_trial ht hB hd.ne' (mul_nonneg (sub_nonneg.mpr hp.le) hd.le)
    rw [← trial_eq k hk hp.le hr, ← mul_assoc]
    exact ⟨fun he => by simpa [m] using mul_lt_mul_of_pos_right (h.2.1 he) hk,
      fun he => by simpa [m] using mul_lt_mul_of_pos_right (h.2.2 he) hk⟩
  change Tendsto (fun p => m p * L p) atTop (𝓝 |B|)
  apply tendsto_order.2
  constructor
  · intro k hk
    by_cases hk0 : 0 < k
    · have qhi : 1/2 < (|B| /k)^2/2 := by
        have hh := (one_lt_div hk0).mpr hk
        nlinarith
      filter_upwards [bracket k hk0, trial_large hR hB qhi] with _ hh hj
      exact hh.2 hj
    · let z := |B| /2
      have hz : 0 < z := by positivity
      have qhi : 1/2 < (|B| /z)^2/2 := by
        have hh : 1 < |B| /z := (one_lt_div hz).mpr (by dsimp [z]; linarith)
        nlinarith
      filter_upwards [bracket z hz, trial_large hR hB qhi] with _ hh hj
      exact (le_trans (le_of_not_gt hk0) hz.le).trans_lt (hh.2 hj)
  · intro k hk
    have hk0 := hb.trans hk
    have hquot : 0 < |B| /k := by positivity
    have qlo : (|B| /k)^2/2 < 1/2 := by
      have hh := (div_lt_one hk0).mpr hk
      nlinarith
    filter_upwards [bracket k hk0, trial_small hR hB (by positivity : 0 < (|B| /k)^2/2) qlo]
      with _ hh hj
    exact hh.1 hj

private lemma gauss_tendsto {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℝ => exp (-k*t^2)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => k*t^2) atTop atTop := (tendsto_pow_atTop (by norm_num)).const_mul_atTop hk
  simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht

private lemma gaussian_erfc_upper {y : ℝ} (hy : 0 ≤ y) : erfc y ≤ g y := by
  let F := fun y => g y - erfc y
  have hD (x : ℝ) : HasDerivAt F ((a-2*x)*g x) x := by
    have h : HasDerivAt (fun x : ℝ => exp (-(x^2))) (g x * -(2*x)) x := by
      simpa only [g, Pi.neg_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, show (2:ℕ)-1=1 by decide, pow_one, mul_one]
        using (((hasDerivAt_id' x).pow 2).neg.exp)
    have heq : (a-2*x)*g x = g x * -(2*x) - -(a*g x) := by ring
    rw [heq]
    exact h.sub (ed x)
  have hF : Differentiable ℝ F := fun x => (hD x).differentiableAt
  have he : F 0 = 0 := by simp [F, g, erfc]
  have hg : Tendsto g atTop (𝓝 0) := by exact (show Tendsto (fun x : ℝ => exp (-(x^2))) atTop (𝓝 0) from by simpa only [neg_one_mul] using gauss_tendsto one_pos)
  have hf : Tendsto F atTop (𝓝 0) := by simpa [F] using hg.sub elimTop
  apply sub_nonneg.mp
  change 0 ≤ F y
  by_cases hy' : y ≤ a/2
  · have H : MonotoneOn F (Icc 0 (a/2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hF.continuous.continuousOn
        hF.differentiableOn ?_
      intro z hz
      have hz' : z ∈ Icc 0 (a/2) := interior_subset hz
      rw [(hD z).deriv]
      exact mul_nonneg (by linarith [hz'.2]) (gp _).le
    rw [← he]
    exact H ⟨le_rfl, by positivity [ap]⟩ ⟨hy, hy'⟩ hy
  · have H : AntitoneOn F (Ici (a/2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _) hF.continuous.continuousOn
        hF.differentiableOn ?_
      intro z hz
      have hz' : z ∈ Ici (a/2) := interior_subset hz
      rw [(hD z).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [mem_Ici.mp hz']) (gp _).le
    exact le_of_tendsto hf ((eventually_ge_atTop y).mono fun z hz =>
      H (le_of_not_ge hy') ((le_of_not_ge hy').trans hz) hz)

private lemma gaussian_erfc_lower {y : ℝ} (hy : 0 ≤ y) :
    a * g (y+1) ≤ erfc y := by
  have h : (∫ _ in y..(y+1), g (y+1)) ≤ ∫ v in y..(y+1), g v := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable _ _) (gc.intervalIntegrable _ _)
    intro v hv
    unfold g
    exact exp_le_exp.mpr (neg_le_neg (sq_le_sq' (by linarith [hv.1]) hv.2))
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at h
  have he : erfc y - erfc (y+1) = a * ∫ v in y..(y+1), g v := by
    change (1-a*(∫ v in (0:ℝ)..y, g v)) - (1-a*(∫ v in (0:ℝ)..(y+1), g v)) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (gc.intervalIntegrable 0 y) (gc.intervalIntegrable y (y+1))]
    ring
  linarith only [ep (y+1), he, mul_le_mul_of_nonneg_left h ap.le]

private lemma kernel_gauss (hn : 0 < n) (hd : 0 < d) (hxb : |b| ≤ x) :
    kernel n d x b ≤ exp (-(n*d^2)*(x-|b|)^2) := by
  rw [← kabs, keq]
  have hb := abs_nonneg b
  have hdx : 0 ≤ d * (x-|b|) := mul_nonneg hd.le (sub_nonneg.mpr hxb)
  have hbase : avg (d*x) (d*|b|) ≤ g (d*(x-|b|)) := by
    have h := gaussian_erfc_upper hdx
    have h' := ea.antitone (show d*(x-|b|) ≤ d*x + d*|b| by
      rw [mul_sub]; linarith [mul_nonneg hd.le hb])
    unfold avg
    rw [← mul_sub]
    linarith
  apply (rpow_le_rpow (avg_pos _ _).le hbase hn.le).trans
  unfold g
  rw [← Real.exp_mul, exp_le_exp]
  ring_nf
  exact le_rfl

private lemma moment_integrable (hn : 0 < n) (hd : 0 < d) (b : ℝ) :
    IntegrableOn (fun x => kernel n d x b * x) (Ioi (0:ℝ)) := by
  let U := 2*|b|
  have hb : 0 ≤ U := by positivity
  have hcoef : 0 < n*d^2/4 := by positivity
  have hlarge : IntegrableOn (fun x : ℝ => exp (-(n*d^2/4)*x^2) * x) (Ioi (0:ℝ)) := by
    simpa only [mul_comm (exp _)] using (integrable_mul_exp_neg_mul_sq hcoef).integrableOn
  have hI : IntegrableOn (fun x => kernel n d x b * x) (Ioi U) := by
    have hG := hlarge.mono_set (Ioi_subset_Ioi hb)
    refine hG.mono' (ic _ _ _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hx' : U < x := hx
    have hx0 : 0 ≤ x := hb.trans hx'.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kp _ _ _ _).le hx0)]
    apply mul_le_mul_of_nonneg_right _ hx0
    have hb' : |b| ≤ x := by dsimp [U] at hx'; linarith [abs_nonneg b]
    refine (kernel_gauss hn hd hb').trans (exp_le_exp.mpr ?_)
    have hh : (x/2)^2 ≤ (x-|b|)^2 := sq_le_sq' (by linarith) (by dsimp [U] at hx'; linarith)
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ n*d^2 by positivity)]
  rw [← Ioc_union_Ioi_eq_Ioi hb]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1
    ((ic _ _ _).intervalIntegrable _ _)).union hI

private lemma moment_lim (hn : 0 < n) (hd : 0 < d) (b : ℝ) :
    Tendsto (fun t => J n d t b) atTop (𝓝 (moment n d b)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (moment_integrable hn hd b) tendsto_id

private lemma J_lt_moment (hn : 0 < n) (hd : 0 < d) (ht : 0 ≤ t) :
    J n d t b < moment n d b := by
  have hh := jt n d b ht (show 0 ≤ t+1 by linarith) (show t < t+1 by linarith)
  exact hh.trans_le (ge_of_tendsto (moment_lim hn hd b)
    ((eventually_ge_atTop (t+1)).mono fun _ h => jt_le n d b (show 0 ≤ t+1 by linarith) h))

private lemma moment_cont (hn : 0 < n) (hd : 0 < d) :
    Continuous (moment n d) := by
  apply continuous_iff_continuousAt.2
  intro b
  let U := |b| + 1
  change Tendsto (fun v => ∫ x in Ioi (0:ℝ), kernel n d x v * x) (𝓝 b)
    (𝓝 (∫ x in Ioi (0:ℝ), kernel n d x b * x))
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => kernel n d x U * x)
  · exact Eventually.of_forall fun v => (ic _ _ _).aestronglyMeasurable
  · have h : Continuous (abs : ℝ → ℝ) := continuous_abs
    filter_upwards [(h.tendsto b).eventually (gt_mem_nhds (show |b| < U by dsimp [U]; linarith))]
      with v hv
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kp _ _ _ _).le hx'.le), ← kabs]
    exact mul_le_mul_of_nonneg_right
      ((korder hx'.le le_rfl (abs_nonneg v) hv.le).1 (mul_nonneg hn.le hd.le)) hx'.le
  · exact moment_integrable hn hd U
  · exact Filter.Eventually.of_forall fun x =>
      ((((kc n d).comp (continuous_const.prodMk continuous_id)).mul
        continuous_const).tendsto b : Tendsto (fun v => kernel n d x v * x) (𝓝 b) _)

private lemma avg_deriv (y z : ℝ) : HasDerivAt (avg y) ((a/2)*(g (y-z) - g (y+z))) z := by
  have h := (((ed (y+z)).comp z ((hasDerivAt_id' z).const_add y)).const_mul (1/2:ℝ)).add
    (((ed (y-z)).comp z ((hasDerivAt_id' z).const_sub y)).const_mul (1/2:ℝ))
  convert h using 1 <;> first | rfl | ring

private lemma avg_strict {y : ℝ} (hy : 0 < y) : StrictMonoOn (avg y) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun z _ => (avg_deriv y z).continuousAt.continuousWithinAt) ?_
  intro z hz
  rw [interior_Ici] at hz
  have hz' : 0 < z := hz
  rw [(avg_deriv y z).deriv]
  apply mul_pos (by positivity [ap])
  apply sub_pos.mpr
  unfold g
  apply exp_lt_exp.mpr
  nlinarith [mul_pos hy hz']

private lemma moment_strict (hn : 0 < n) (hd : 0 < d) :
    StrictMonoOn (moment n d) (Ici 0) := by
  intro b hb c hc hbc
  have hi (z : ℝ) := moment_integrable hn hd z
  have split (z : ℝ) : J n d 1 z + (∫ x in Ioi (1:ℝ), kernel n d x z * x) = moment n d z :=
    intervalIntegral.integral_interval_add_Ioi (hi z)
      ((hi z).mono_set (Ioi_subset_Ioi zero_le_one))
  have order (x : ℝ) (hx : 0 ≤ x) : kernel n d x b * x ≤ kernel n d x c * x :=
    mul_le_mul_of_nonneg_right ((korder hx le_rfl hb hbc.le).1 (mul_nonneg hn.le hd.le)) hx
  have ht : (∫ x in Ioi (1:ℝ), kernel n d x b*x) ≤
      ∫ x in Ioi (1:ℝ), kernel n d x c*x :=
    setIntegral_mono_on ((hi b).mono_set (Ioi_subset_Ioi zero_le_one))
      ((hi c).mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi
      (fun x hx => order x (zero_le_one.trans (mem_Ioi.mp hx).le))
  have hj : J n d 1 b < J n d 1 c := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
       (by norm_num) (ic _ _ _).continuousOn (ic _ _ _).continuousOn (fun x hx => order x hx.1.le)
    refine ⟨1/2, by norm_num, ?_⟩
    simp only [keq]
    apply mul_lt_mul_of_pos_right _ (by norm_num)
    apply rpow_lt_rpow (avg_pos _ _).le _ hn
    exact avg_strict (by positivity) (mul_nonneg hd.le hb) (mul_nonneg hd.le hc)
      (mul_lt_mul_of_pos_left hbc hd)
  linarith only [split b, split c, ht, hj]

private lemma moment_eventually_large (hn : 0 < n) (hd : 0 < d) :
    ∀ᶠ b : ℝ in atTop, 1 < moment n d b := by
  have hx : Tendsto (fun b => d*b) atTop atTop := tendsto_id.const_mul_atTop hd
  have hk : Tendsto (fun b => kernel n d 2 b) atTop (𝓝 1) := by
    simpa only [keq, Function.comp_def, one_rpow] using
      ((avg_top (d*2)).comp hx).rpow_const (p := n) (Or.inl one_ne_zero)
  filter_upwards [hk.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num))] with b hb
  apply lt_trans _ (J_lt_moment hn hd (show (0:ℝ) ≤ 2 by norm_num))
  calc
    (1:ℝ) < ∫ x in (0:ℝ)..2, kernel n d 2 b * x := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      norm_num
      linarith
    _ ≤ J n d 2 b := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _) ((ic _ _ _).intervalIntegrable _ _)
        (fun x hx => mul_le_mul_of_nonneg_right ?_ hx.1)
      simp only [keq]
      exact rpow_le_rpow (avg_pos _ _).le (avg_x (mul_le_mul_of_nonneg_left hx.2 hd.le) _) hn.le

private lemma mag_moment (hn : 0 < n) (hd : 0 < d) :
    0 < magnitude n d B ↔ B ≠ 0 ∨ 1 < moment n d 0 := by
  rw [mag_ex hd.ne']
  apply or_congr_right
  constructor
  · rintro ⟨t, ht, h⟩
    exact h.trans (J_lt_moment hn hd ht.le)
  · intro h
    have hs := (moment_lim hn hd 0).eventually (lt_mem_nhds h)
    obtain ⟨t, ht, hj⟩ := ((eventually_gt_atTop (0:ℝ)).and hs).exists
    exact ⟨t, ht, hj⟩

private lemma punctured_ne : ∀ᶠ B : ℝ in 𝓝[≠] 0, B ≠ 0 := by
  exact (self_mem_nhdsWithin : {(0:ℝ)}ᶜ ∈ 𝓝[≠] (0:ℝ))

private lemma inv_abs_top : Tendsto (fun B : ℝ => |B|⁻¹) (𝓝[≠] 0) atTop := by
  have hc := (continuous_abs.tendsto (0:ℝ)).mono_left
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have ha : Tendsto (abs : ℝ → ℝ) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hc, punctured_ne.mono fun _ h => abs_pos.mpr h⟩
  exact tendsto_inv_nhdsGT_zero.comp ha

/- Below the threshold, test at a fixed shift in the rescaled integral. -/
private lemma subcritical (hn : 0 < n) (hd : 0 < d) (hsub : moment n d 0 < 1) :
    ∃! β : ℝ, 0 < β ∧ moment n d β = 1 ∧
      Tendsto (fun B : ℝ => |B| / magnitude n d B) (𝓝[≠] 0) (𝓝 β) := by
  obtain ⟨u, hu, hu'⟩ := ((eventually_gt_atTop (0:ℝ)).and (moment_eventually_large hn hd)).exists
  obtain ⟨β, hβ, hm⟩ := intermediate_value_Icc hu.le (moment_cont hn hd).continuousOn
    (show (1:ℝ) ∈ Icc (moment n d 0) (moment n d u) from ⟨hsub.le, hu'.le⟩)
  have hβ' : 0 < β := lt_of_le_of_ne hβ.1 (by intro eq; rw [← eq] at hm; linarith)
  refine ⟨β, ⟨hβ', hm, ?_⟩, ?_⟩
  · have cmp (z : ℝ) (hz : 0 < z) :
        ∀ᶠ B : ℝ in 𝓝[≠] 0,
          (J n d (z/|B|) z < 1 → z < |B| / magnitude n d B) ∧
          (1 < J n d (z/|B|) z → |B| / magnitude n d B < z) := by
        filter_upwards [punctured_ne] with B hB
        have hB' := abs_pos.mpr hB
        have ht : 0 < z/|B| := div_pos hz hB'
        have hj : H n d B (z/|B|) = J n d (z/|B|) z := by
          unfold H
          rw [mul_div_cancel₀ _ hB'.ne']
        rw [← hj]
        have hh := mag_trial ht hB hd.ne' (mul_nonneg hn.le hd.le)
        refine ⟨fun h => (lt_div_iff₀ hh.1).2 ?_, fun h => (div_lt_iff₀ hh.1).2 ?_⟩
        · have h' := (div_lt_iff₀ hB').1 (by simpa only [mul_div_assoc] using hh.2.1 h : magnitude n d B * z / |B| < 1)
          simpa [mul_comm] using h'
        · have h' := (lt_div_iff₀ hB').1 (by simpa only [mul_div_assoc] using hh.2.2 h : 1 < magnitude n d B * z / |B|)
          simpa [mul_comm] using h'
    have lim (z : ℝ) (hz : 0 < z) :
        Tendsto (fun B : ℝ => J n d (z/|B|) z) (𝓝[≠] 0) (𝓝 (moment n d z)) := by
      simpa only [div_eq_mul_inv, Function.comp_def] using
        (moment_lim hn hd z).comp (inv_abs_top.const_mul_atTop hz)
    apply tendsto_order.2
    constructor
    · intro z hz
      by_cases hz0 : 0 < z
      · have hlt : moment n d z < 1 := hm ▸ moment_strict hn hd hz0.le hβ'.le hz
        filter_upwards [cmp z hz0, (lim z hz0).eventually (gt_mem_nhds hlt)] with B hc hj
        exact hc.1 hj
      · filter_upwards [punctured_ne] with B hB
        exact (le_of_not_gt hz0).trans_lt
          (div_pos (abs_pos.mpr hB) ((mag_ex hd.ne').mpr (Or.inl hB)))
    · intro z hz
      have hz0 := hβ'.trans hz
      have hgt : 1 < moment n d z := hm ▸ moment_strict hn hd hβ'.le hz0.le hz
      filter_upwards [cmp z hz0, (lim z hz0).eventually (lt_mem_nhds hgt)] with B hc hj
      exact hc.2 hj
  · intro z hz
    exact (moment_strict hn hd).injOn hz.1.le hβ'.le (hz.2.1.trans hm.symm)

/- At the threshold, compare the quadratic shift gain with the Gaussian tail. -/
private lemma avg_diff_integral (y z : ℝ) :
    avg y z - erfc y = ∫ v in (0:ℝ)..z, (a/2)*(g (y-v)-g (y+v)) := by
  have h : Continuous (fun v => (a/2)*(g (y-v)-g (y+v))) :=
    continuous_const.mul ((gc.comp (continuous_const.sub continuous_id)).sub
      (gc.comp (continuous_const.add continuous_id)))
  have he : avg y 0 = erfc y := by unfold avg; simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => avg_deriv y x)
    (h.intervalIntegrable _ _), he]

private lemma gaussian_diff_upper {y v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    g (y-v) - g (y+v) ≤ 4*y*v * (g (y+1) * exp (4*y+1)) := by
  have he : g (y+v) = g (y-v) * exp (-(4*y*v)) := by
    unfold g
    rw [← exp_add]
    congr 1
    ring
  rw [he, ← mul_one_sub]
  have h₁ : 1 - exp (-(4*y*v)) ≤ 4*y*v := by
    linarith only [add_one_le_exp (-(4*y*v))]
  have h₂ : g (y-v) ≤ g (y+1) * exp (4*y+1) := by
    unfold g
    rw [← exp_add, exp_le_exp]
    nlinarith only [mul_nonneg hy (sub_nonneg.mpr hv'), sq_nonneg v]
  calc
    _ ≤ g (y-v) * (4*y*v) := mul_le_mul_of_nonneg_left h₁ (gp _).le
    _ = (4*y*v) * g (y-v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

private lemma avg_shift_upper {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    avg y z ≤ erfc y * (1 + y * exp (4*y+1) * z^2) := by
  have h₁ : avg y z - erfc y ≤ a * g (y+1) * (y * exp (4*y+1) * z^2) := by
    rw [avg_diff_integral]
    let C := a * g (y+1) * (y * exp (4*y+1))
    have H : (∫ v in (0:ℝ)..z, (a/2)*(g (y-v)-g (y+v))) ≤
        ∫ v in (0:ℝ)..z, (2*C)*v := by
      apply intervalIntegral.integral_mono_on hz
      · exact (continuous_const.mul ((gc.comp (continuous_const.sub continuous_id)).sub
          (gc.comp (continuous_const.add continuous_id)))).intervalIntegrable _ _
      · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
      · intro v hv
        calc
          _ ≤ (a/2) * (4*y*v*(g (y+1)*exp (4*y+1))) :=
            mul_le_mul_of_nonneg_left (gaussian_diff_upper hy hv.1 (hv.2.trans hz'))
              (by positivity [ap])
          _ = _ := by unfold C; ring
    rw [intervalIntegral.integral_const_mul (r := 2*C), integral_id] at H
    convert H using 1 <;> first | rfl | (unfold C; ring)
  have he := mul_le_mul_of_nonneg_right (gaussian_erfc_lower hy)
    (show 0 ≤ y * exp (4*y+1) * z^2 by positivity)
  linarith only [h₁, he, show erfc y * (1 + y*exp (4*y+1)*z^2) =
    erfc y + erfc y * (y*exp (4*y+1)*z^2) by ring]

private lemma gaussian_diff_lower {y v Y : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v)
    (hY : y+v ≤ Y) : 4*y*v*g Y ≤ g (y-v) - g (y+v) := by
  have he : g (y-v) = g (y+v) * exp (4*y*v) := by
    unfold g
    rw [← exp_add]
    congr 1
    ring
  rw [he, ← mul_sub_one]
  have h₁ : 4*y*v ≤ exp (4*y*v)-1 := by linarith only [add_one_le_exp (4*y*v)]
  have h₂ : g Y ≤ g (y+v) := by
    unfold g
    exact exp_le_exp.mpr (neg_le_neg (sq_le_sq' (by linarith) hY))
  calc
    _ ≤ 4*y*v*g (y+v) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ * (4*y*v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (gp _).le

private lemma avg_shift_lower {y z Y : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hY : y+z ≤ Y) :
    a*y*g Y*z^2 ≤ avg y z - erfc y := by
  rw [avg_diff_integral]
  let C := a*y*g Y
  have H : (∫ v in (0:ℝ)..z, (2*C)*v) ≤
      ∫ v in (0:ℝ)..z, (a/2)*(g (y-v)-g (y+v)) := by
    apply intervalIntegral.integral_mono_on hz
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact (continuous_const.mul ((gc.comp (continuous_const.sub continuous_id)).sub
        (gc.comp (continuous_const.add continuous_id)))).intervalIntegrable _ _
    · intro v hv
      calc
        _ = (a/2) * (4*y*v*g Y) := by unfold C; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_diff_lower hy hv.1 (by linarith [hv.2]))
          (by positivity [ap])
  rw [intervalIntegral.integral_const_mul, integral_id] at H
  convert H using 1 <;> first | rfl | (unfold C; ring)

private lemma J_shift_upper (hn : 0 < n) (hd : 0 < d) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hb' : d*b ≤ 1) :
    J n d t b ≤ exp (n*d^3*t*exp (4*d*t+1)*b^2) * J n d t 0 := by
  unfold J
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ht ((ic _ _ _).intervalIntegrable _ _)
    ((continuous_const.mul (ic _ _ _)).intervalIntegrable _ _)
  intro x hx
  simp only [Pi.mul_apply]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hx.1
  have hy : 0 ≤ d*x := by exact mul_nonneg hd.le hx.1
  have hdt := mul_le_mul_of_nonneg_left hx.2 hd.le
  have hb0 : 0 ≤ d*b := mul_nonneg hd.le hb
  have he : avg (d*x) (d*b) ≤ erfc (d*x) * exp ((d*x)*exp (4*(d*x)+1)*(d*b)^2) :=
    (avg_shift_upper hy hb0 hb').trans (mul_le_mul_of_nonneg_left
      (by linarith only [add_one_le_exp ((d*x)*exp (4*(d*x)+1)*(d*b)^2)]) (ep _).le)
  rw [keq, keq, show avg (d*x) (d*0) = erfc (d*x) by unfold avg; simp; ring]
  have h' := rpow_le_rpow (avg_pos _ _).le he hn.le
  rw [Real.mul_rpow (ep _).le (exp_pos _).le, ← exp_mul] at h'
  rw [mul_comm (exp _)]
  apply h'.trans
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (ep _).le _)
  rw [exp_le_exp]
  calc
    _ ≤ ((d*t)*exp (4*(d*t)+1)*(d*b)^2)*n := by gcongr
    _ = _ := by ring

private lemma rpow_difference (hn : 0 < n) {L v w : ℝ}
    (hL : 0 < L) (hLv : L ≤ v) (hvw : v ≤ w) (hw : w ≤ 1) :
    (n * min 1 (L^(n-1))) * (w-v) ≤ w^n - v^n := by
  let F := fun x : ℝ => x^n
  have hf : ∀ x ∈ Icc L 1, HasDerivAt F (n*x^(n-1)) x := by
    intro x hx
    exact hasDerivAt_rpow_const (Or.inl (ne_of_gt (hL.trans_le hx.1)))
  apply (convex_Icc L 1).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    _ v ⟨hLv, hvw.trans hw⟩ w ⟨hLv.trans hvw, hw⟩ hvw
  intro x hx
  have hx' : x ∈ Icc L 1 := interior_subset hx
  rw [(hf x hx').deriv]
  apply mul_le_mul_of_nonneg_left _ hn.le
  by_cases h : 0 ≤ n-1
  · exact (min_le_right _ _).trans (rpow_le_rpow hL.le hx'.1 h)
  · exact (min_le_left _ _).trans (one_le_rpow_of_pos_of_le_one_of_nonpos
        (hL.trans_le hx'.1) hx'.2 (le_of_not_ge h))

private lemma J_shift_lower (hn : 0 < n) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t b : ℝ, 2 ≤ t → 0 ≤ b → b ≤ 1 →
      J n d t 0 + C*b^2 ≤ J n d t b := by
  let L := erfc (2*d)
  let K := n * min 1 (L^(n-1))
  have hL : 0 < L := ep _
  have hK : 0 < K := mul_pos hn (lt_min one_pos (rpow_pos_of_pos hL _))
  let C := K * (a*d*g (3*d)*d^2)
  have hC : 0 < C := by unfold C; positivity [ap, gp (3*d)]
  refine ⟨C, hC, fun t b ht hb hb' => ?_⟩
  have shift (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) :
      C*b^2 ≤ kernel n d x b * x - kernel n d x 0 * x := by
    have hx0 : 0 ≤ x := zero_le_one.trans hx.1
    have hh := avg_shift_lower (mul_nonneg hd.le hx0) (mul_nonneg hd.le hb)
      (show d*x + d*b ≤ 3*d by
        linarith only [mul_le_mul_of_nonneg_left hx.2 hd.le, mul_le_mul_of_nonneg_left hb' hd.le])
    have hl : L ≤ erfc (d*x) := ea.antitone (by nlinarith [mul_le_mul_of_nonneg_left hx.2 hd.le])
    have ha : erfc (d*x) ≤ avg (d*x) (d*b) := by
      linarith only [hh, show 0 ≤ a*(d*x)*g (3*d)*(d*b)^2 by positivity [ap, gp (3*d)]]
    have huv : avg (d*x) (d*b) ≤ 1 := by
      rw [← avg_zero (d*b)]
      exact avg_x (mul_nonneg hd.le hx0) _
    have hr := rpow_difference hn hL hl ha huv
    have he : avg (d*x) (d*0) = erfc (d*x) := by unfold avg; simp; ring
    rw [keq, keq, he, ← sub_mul]
    calc
      C*b^2 ≤ K * (a*(d*x)*g (3*d)*(d*b)^2) := by
        unfold C
        rw [show K * (a*d*g (3*d)*d^2) * b^2 = K * (a*d*g (3*d)*(d*b)^2) by ring]
        gcongr <;> first | exact le_mul_of_one_le_right hd.le hx.1 | exact (gp _).le | exact ap.le
      _ ≤ _ * (avg (d*x) (d*b) - erfc (d*x)) := mul_le_mul_of_nonneg_left hh hK.le
      _ ≤ avg (d*x) (d*b) ^ n - erfc (d*x) ^ n := hr
      _ ≤ _ := le_mul_of_one_le_right
        (sub_nonneg.mpr (rpow_le_rpow (ep _).le ha hn.le)) hx.1
  let F := fun x => kernel n d x b * x - kernel n d x 0 * x
  have hF : Continuous F := (ic _ _ _).sub (ic _ _ _)
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F x := by
    apply sub_nonneg.mpr
    exact mul_le_mul_of_nonneg_right ((korder hx le_rfl le_rfl hb).1 (mul_nonneg hn.le hd.le)) hx
  have h₀ : 0 ≤ ∫ x in (0:ℝ)..1, F x :=
    intervalIntegral.integral_nonneg (by norm_num) (fun x hx => hpos x hx.1)
  have h₂ : 0 ≤ ∫ x in (2:ℝ)..t, F x :=
    intervalIntegral.integral_nonneg ht (fun x hx => hpos x (by linarith [hx.1]))
  have h₁ : C*b^2 ≤ ∫ x in (1:ℝ)..2, F x := by
    have he := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1:ℝ) ≤ 2)
      (continuous_const.intervalIntegrable _ _) (hF.intervalIntegrable _ _) shift
    norm_num at he
    exact he
  have h01 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hF.intervalIntegrable 0 1) (hF.intervalIntegrable 1 2)
  have h02 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hF.intervalIntegrable 0 2) (hF.intervalIntegrable 2 t)
  have hdiff : (∫ x in (0:ℝ)..t, F x) = J n d t b - J n d t 0 :=
    intervalIntegral.integral_sub ((ic _ _ _).intervalIntegrable _ _) ((ic _ _ _).intervalIntegrable _ _)
  linarith only [h₀, h₁, h₂, h01, h02, hdiff]

private def tail (n d t : ℝ) : ℝ := ∫ x in Ioi t, kernel n d x 0 * x

private lemma tail_eq (hn : 0 < n) (hd : 0 < d) (ht : 0 ≤ t) :
    J n d t 0 + tail n d t = moment n d 0 := by
  have hi := moment_integrable hn hd 0
  exact intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi ht))

private lemma gaussian_integral_Ioi {K t : ℝ} (hK : 0 < K) :
    (∫ x in Ioi t, exp (-K*x^2)*x) = exp (-K*t^2)/(2*K) := by
  let F := fun x : ℝ => exp (-K*x^2) / (-2*K)
  have h (x : ℝ) : HasDerivAt F (exp (-K*x^2)*x) x := by
    have hd : HasDerivAt (fun x : ℝ => -K*x^2) (-K*(2*x)) x := by
      simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, show (2:ℕ)-1=1 by decide, pow_one, mul_one]
        using ((hasDerivAt_id' x).pow 2).const_mul (-K)
    have heq : exp (-K*x^2)*x = exp (-K*x^2)*(-K*(2*x))/(-2*K) := by field_simp
    rw [heq]
    exact hd.exp.div_const _
  have hi : Integrable (fun x : ℝ => exp (-K*x^2)*x) := by
    simpa only [mul_comm (exp _)] using integrable_mul_exp_neg_mul_sq hK
  have hf : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (gauss_tendsto hK).div_const (-2*K)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => h x) hi.integrableOn hf]
  unfold F
  ring

private lemma tail_upper (hn : 0 < n) (hd : 0 < d) (ht : 0 ≤ t) :
    tail n d t ≤ exp (-(n*d^2)*t^2)/(2*(n*d^2)) := by
  have hK : 0 < n*d^2 := by positivity
  rw [← gaussian_integral_Ioi hK, tail]
  have hi : Integrable (fun x : ℝ => exp (-(n*d^2)*x^2)*x) := by
    simpa only [mul_comm (exp _)] using integrable_mul_exp_neg_mul_sq hK
  refine setIntegral_mono_on ((moment_integrable hn hd 0).mono_set (Ioi_subset_Ioi ht))
    hi.integrableOn measurableSet_Ioi ?_
  intro x hx
  have hx0 := ht.trans (mem_Ioi.mp hx).le
  have hk := kernel_gauss hn hd (show |(0:ℝ)| ≤ x by simpa using hx0)
  simp only [abs_zero, sub_zero] at hk
  exact mul_le_mul_of_nonneg_right hk hx0

private lemma tail_lower (hn : 0 < n) (hd : 0 < d) (ht : 1 ≤ t) :
    a^n * exp (-n*(d*(t+1)+1)^2) ≤ tail n d t := by
  have hi := (moment_integrable hn hd 0).mono_set (Ioi_subset_Ioi (zero_le_one.trans ht))
  have h1 : ∫ x in t..(t+1), kernel n d x 0 * x ≤ tail n d t := by
    unfold tail
    rw [← intervalIntegral.integral_interval_add_Ioi hi
      (hi.mono_set (Ioi_subset_Ioi (show t ≤ t+1 by linarith))), le_add_iff_nonneg_right]
    exact setIntegral_nonneg measurableSet_Ioi (fun x hx =>
      mul_nonneg (kp _ _ _ _).le (by linarith [mem_Ioi.mp hx]))
  apply le_trans _ h1
  have h2 := intervalIntegral.integral_mono_on (μ := volume) (show t ≤ t+1 by linarith)
    (continuous_const.intervalIntegrable t (t+1)) ((ic n d 0).intervalIntegrable t (t+1))
    (show ∀ x ∈ Icc t (t+1), a^n * exp (-n*(d*(t+1)+1)^2) ≤ kernel n d x 0*x from by
      intro x hx
      have hx' := ht.trans hx.1
      have hdx : 0 ≤ d*x := mul_nonneg hd.le (zero_le_one.trans hx')
      have hg : g (d*(t+1)+1) ≤ g (d*x+1) := by
        unfold g
        exact exp_le_exp.mpr (neg_le_neg (sq_le_sq'
          (by linarith [mul_le_mul_of_nonneg_left hx.2 hd.le])
          (by linarith [mul_le_mul_of_nonneg_left hx.2 hd.le])))
      have h := (mul_le_mul_of_nonneg_left hg ap.le).trans (gaussian_erfc_lower hdx)
      have h' := rpow_le_rpow (mul_nonneg ap.le (gp _).le) h hn.le
      rw [Real.mul_rpow ap.le (gp _).le, g, ← exp_mul] at h'
      rw [keq, show avg (d*x) (d*0) = erfc (d*x) by unfold avg; simp; ring]
      rw [show -(d*(t+1)+1)^2*n = -n*(d*(t+1)+1)^2 by ring] at h'
      exact h'.trans (le_mul_of_one_le_right (rpow_nonneg (ep _).le _) hx'))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] using h2

private lemma quadratic_eventually {K : ℝ} (hK : 0 < K) (l c : ℝ) :
    ∀ᶠ t : ℝ in atTop, -K*t^2+l*t+c ≤ -t := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop ((|l|+|c|+1)/K)] with t ht hh
  have ht0 : 0 ≤ t := by linarith
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hK).1 hh) ht0
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self l) ht0
  have h₃ := mul_le_mul_of_nonneg_right ht (abs_nonneg c)
  nlinarith only [h₁, h₂, h₃, le_abs_self c]

private def shiftTest (q t : ℝ) : ℝ := t*exp (-q*t^2)

private lemma shift_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (shiftTest q) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun t : ℝ => t*exp (-t)) atTop (𝓝 0) from by
      simpa only [pow_one] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  · exact (eventually_ge_atTop (0:ℝ)).mono fun _ h => mul_nonneg h (exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0:ℝ), quadratic_eventually hq 0 0] with t ht h
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by simpa using h)) ht

private lemma critical_large (hn : 0 < n) (hd : 0 < d) (hm : moment n d 0 = 1)
    {q : ℝ} (hq : 0 < q) (h : 2*q < n*d^2) :
    ∀ᶠ t : ℝ in atTop, 1 < J n d t (shiftTest q t) := by
  obtain ⟨C, hC, hJ⟩ := J_shift_lower hn hd
  have hK : 0 < 2*(n*d^2) := by positivity
  have hlim : Tendsto (fun t : ℝ => exp (-(n*d^2-2*q)*t^2)/(2*(n*d^2))) atTop (𝓝 0) := by
    simpa using (gauss_tendsto (sub_pos.mpr h)).div_const (2*(n*d^2))
  filter_upwards [eventually_ge_atTop (2:ℝ), (shift_tendsto hq).eventually (gt_mem_nhds zero_lt_one),
    hlim.eventually (gt_mem_nhds hC)] with t ht ht' hh
  have hb : 0 ≤ shiftTest q t := mul_nonneg (by linarith) (exp_pos _).le
  have hrel : tail n d t < C * (shiftTest q t)^2 := by
    apply (tail_upper hn hd (by linarith)).trans_lt
    have hE : 0 < exp (-(2*q)*t^2) := exp_pos _
    have hh' := mul_lt_mul_of_pos_right hh hE
    rw [div_mul_eq_mul_div, ← exp_add,
      show -(n*d^2-2*q)*t^2 + -(2*q)*t^2 = -(n*d^2)*t^2 by ring] at hh'
    refine hh'.trans_le ?_
    have he : (shiftTest q t)^2 = t^2 * exp (-(2*q)*t^2) := by
      rw [shiftTest, mul_pow, pow_two (exp _), ← exp_add]
      congr 2
      ring
    rw [he]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le (by simpa using (sq_le_sq' (a := (1:ℝ)) (b := t) (by linarith) (by linarith)))) hE.le
  have hJ' := hJ t (shiftTest q t) ht hb ht'.le
  have hT := tail_eq hn hd (show 0 ≤ t by linarith)
  linarith only [hJ', hT, hm, hrel]

private lemma critical_small (hn : 0 < n) (hd : 0 < d) (hm : moment n d 0 = 1)
    {q : ℝ} (hq : 0 < q) (h : n*d^2 < 2*q) :
    ∀ᶠ t : ℝ in atTop, J n d t (shiftTest q t) < 1 := by
  let D := n*d^3
  let A := a^n
  have hD : 0 < D := by positivity
  have hA : 0 < A := rpow_pos_of_pos ap _
  have hpoly : Tendsto (fun t : ℝ => D * (t^3*exp (-t))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul D
  have hlimit := quadratic_eventually (sub_pos.mpr h) (4*d+2*n*d*(d+1))
    (1+n*(d+1)^2)
  have hshift : Tendsto (fun t => d*shiftTest q t) atTop (𝓝 0) := by
    simpa using (shift_tendsto hq).const_mul d
  filter_upwards [eventually_ge_atTop (1:ℝ), hshift.eventually (gt_mem_nhds zero_lt_one),
    hpoly.eventually (gt_mem_nhds hA), hlimit] with t ht hb' hp hq'
  have ht0 : 0 ≤ t := by linarith
  have hb : 0 ≤ shiftTest q t := mul_nonneg ht0 (exp_pos _).le
  let E := n*d^3*t*exp (4*d*t+1)*(shiftTest q t)^2
  have hExp : E < tail n d t := by
    apply lt_of_lt_of_le _ (tail_lower hn hd ht)
    have heq : E = (D*t^3) * exp (4*d*t+1 - (2*q)*t^2) := by
      unfold E shiftTest D
      rw [mul_pow, pow_two (exp _), ← exp_add]
      rw [show 4*d*t+1 - (2*q)*t^2 = (4*d*t+1) + (-q*t^2 + -q*t^2) by ring,
        exp_add (4*d*t+1)]
      ring
    have heq' : 4*d*t+1 - (2*q)*t^2 + n*(d*(t+1)+1)^2 =
        -(2*q-n*d^2)*t^2 + (4*d+2*n*d*(d+1))*t + (1+n*(d+1)^2) := by ring
    have hrel : exp (4*d*t+1 - (2*q)*t^2) ≤ exp (-t) * exp (-n*(d*(t+1)+1)^2) := by
      rw [← exp_add, exp_le_exp]
      linarith only [heq', hq']
    rw [heq]
    calc
      _ ≤ D*(t^3*exp (-t))*exp (-n*(d*(t+1)+1)^2) := by
        rw [show D*(t^3*exp (-t))*exp (-n*(d*(t+1)+1)^2) =
          (D*t^3)*(exp (-t)*exp (-n*(d*(t+1)+1)^2)) by ring]
        exact mul_le_mul_of_nonneg_left hrel (by positivity)
      _ < _ := mul_lt_mul_of_pos_right hp (exp_pos _)
  have hu := J_shift_upper hn hd ht0 hb hb'.le
  have hT := tail_eq hn hd ht0
  have he : J n d t 0 ≤ exp (-tail n d t) := by
    linarith only [hT, hm, add_one_le_exp (-tail n d t)]
  calc
    _ ≤ exp E * J n d t 0 := hu
    _ ≤ exp E * exp (-tail n d t) := mul_le_mul_of_nonneg_left he (exp_pos _).le
    _ < 1 := by rw [← exp_add, ← exp_zero]; gcongr; linarith

private lemma log_inv_abs_top : Tendsto (fun B : ℝ => log (|B|⁻¹)) (𝓝[≠] 0) atTop :=
  Real.tendsto_log_atTop.comp inv_abs_top

private def criticalTrial (q B : ℝ) : ℝ := √(log (|B|⁻¹)/q)

private lemma criticalTrial_top {q : ℝ} (hq : 0 < q) :
    Tendsto (criticalTrial q) (𝓝[≠] 0) atTop := by
  exact Real.tendsto_sqrt_atTop.comp
    (show Tendsto (fun B : ℝ => log (|B|⁻¹)/q) (𝓝[≠] 0) atTop from by
      simpa only [div_eq_mul_inv] using log_inv_abs_top.atTop_mul_const (inv_pos.mpr hq))

private lemma critical_bracket (hn : 0 < n) (hd : 0 < d) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ B : ℝ in 𝓝[≠] 0,
      let t := criticalTrial (k^2) B
      let m := magnitude n d B
      let L := √(log (|B|⁻¹))
      (J n d t (shiftTest (k^2) t) < 1 → m*L < k) ∧
      (1 < J n d t (shiftTest (k^2) t) → k < m*L) := by
  filter_upwards [punctured_ne, log_inv_abs_top.eventually_gt_atTop 0] with B hB hlog
  dsimp only
  let t := criticalTrial (k^2) B
  have hq : 0 < k^2 := sq_pos_of_pos hk
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos hlog hq)
  have hB' := abs_pos.mpr hB
  have hE : exp (-(k^2)*t^2) = |B| := by
    dsimp [t, criticalTrial]
    rw [Real.sq_sqrt (div_nonneg hlog.le hq.le),
      show -(k^2)*(log (|B|⁻¹)/k^2) = -log (|B|⁻¹) by field_simp,
      Real.exp_neg, Real.exp_log (inv_pos.mpr hB'), inv_inv]
  have hj : H n d B t = J n d t (shiftTest (k^2) t) := by
    unfold H shiftTest
    rw [hE, mul_comm t]
  have hscale : t*k = √(log (|B|⁻¹)) := by
    unfold t criticalTrial
    rw [Real.sqrt_div hlog.le, Real.sqrt_sq hk.le, div_mul_cancel₀ _ hk.ne']
  have hroot := mag_trial ht hB hd.ne' (mul_nonneg hn.le hd.le)
  rw [← hj, ← hscale, ← mul_assoc]
  exact ⟨fun he => by simpa using mul_lt_mul_of_pos_right (hroot.2.1 he) hk,
    fun he => by simpa using mul_lt_mul_of_pos_right (hroot.2.2 he) hk⟩

private lemma critical (hn : 0 < n) (hd : 0 < d) (hm : moment n d 0 = 1) :
    Tendsto (fun B : ℝ => magnitude n d B * √(log (|B|⁻¹))) (𝓝[≠] 0)
      (𝓝 (d * √(n/2))) := by
  let C := d * √(n/2)
  have hC : 0 < C := by unfold C; positivity
  have hCs : 2*C^2 = n*d^2 := by
    unfold C
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ n/2)]
    ring
  apply tendsto_order.2
  constructor
  · intro k hk
    by_cases hk0 : 0 < k
    · have hq : 2*k^2 < n*d^2 := by nlinarith
      have hh := (criticalTrial_top (sq_pos_of_pos hk0)).eventually
        (critical_large hn hd hm (sq_pos_of_pos hk0) hq)
      filter_upwards [critical_bracket hn hd hk0, hh] with _ hB hj
      exact hB.2 hj
    · let z := C/2
      have hz : 0 < z := by positivity
      have hq : 2*z^2 < n*d^2 := by dsimp [z]; nlinarith
      have hh := (criticalTrial_top (sq_pos_of_pos hz)).eventually
        (critical_large hn hd hm (sq_pos_of_pos hz) hq)
      filter_upwards [critical_bracket hn hd hz, hh] with _ hB hj
      exact ((le_of_not_gt hk0).trans hz.le).trans_lt (hB.2 hj)
  · intro k hk
    have hk0 := hC.trans hk
    have hq : n*d^2 < 2*k^2 := by nlinarith
    have hh := (criticalTrial_top (sq_pos_of_pos hk0)).eventually
      (critical_small hn hd hm (sq_pos_of_pos hk0) hq)
    filter_upwards [critical_bracket hn hd hk0, hh] with _ hB hj
    exact hB.1 hj

private lemma positive_roots (hr : 1 < R*p) :
    (∃ σ : ℝ, 0 < σ ∧ Solves p R B σ) ↔ 0 < magnitude (p-1) (1/scale p R) B := by
  constructor
  · rintro ⟨σ, hσ, he⟩
    have he' := (scaled hr (Or.inl rfl) hσ B).mp (by simpa using he)
    exact hσ.trans_le (mag_max hσ he')
  · intro hm
    exact ⟨_, hm, by simpa using (scaled hr (Or.inl rfl) hm B).mpr (mag_root hm)⟩

private lemma positive_unique (hr : 1 < R*p) (ho : p ≥ 1 ∨ B = 0) {σ : ℝ}
    (hσ : 0 < σ) :
    Solves p R B σ ↔ 0 < magnitude (p-1) (1/scale p R) B ∧
      σ = magnitude (p-1) (1/scale p R) B := by
  have hd := one_div_pos.mpr (scpos hr)
  have ho' := ho.imp (fun h => mul_nonneg (sub_nonneg.mpr h) hd.le) id
  have hh : Solves p R B σ ↔ H (p-1) (1/scale p R) B σ⁻¹ = 1 := by
    simpa using scaled hr (Or.inl rfl) hσ B
  rw [hh]
  constructor
  · intro h
    have he := mag_eq ho' hσ h
    exact ⟨he ▸ hσ, he⟩
  · rintro ⟨hm, he⟩
    rw [he]
    exact mag_root hm

private lemma positive_zero_limit (hr : 1 < R*p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℝ in 𝓝 0, ∀ σ : ℝ, 0 < σ → Solves p R B σ →
      |σ - magnitude (p-1) (1/scale p R) 0| < ε := by
  filter_upwards [lower (sub_lt_self (magnitude (p-1) (1/scale p R) 0) hε),
    upper (lt_add_of_pos_right (magnitude (p-1) (1/scale p R) 0) hε)] with B hl hu
  intro σ hσ hsol
  have he := (scaled hr (Or.inl rfl) hσ B).mp (by simpa using hsol)
  rw [abs_lt]
  exact ⟨by linarith only [hl σ hσ he], by linarith only [hu σ hσ he]⟩

private lemma positive_existence (hr : 1 < R*p) :
    (∃ σ : ℝ, 0 < σ ∧ Solves p R B σ) ↔
      B ≠ 0 ∨ p ≤ 1 ∨ 1 < moment (p-1) (1/scale p R) 0 := by
  rw [positive_roots hr]
  have hd := one_div_pos.mpr (scpos hr)
  by_cases hp : p ≤ 1
  · have hh := mag_lb (B := B) (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hd.le)
    exact iff_of_true (lt_of_lt_of_le (by norm_num) hh) (Or.inr (Or.inl hp))
  · simpa only [hp, false_or] using (mag_moment (B := B) (sub_pos.mpr (lt_of_not_ge hp)) hd)

private lemma eventual_existence (hR : 0 < R) (B : ℝ) :
    ∀ᶠ p : ℝ in atTop, 1 < R*p ∧
      ((∃! σ : ℝ, 0 < σ ∧ Solves p R B σ) ↔ B ≠ 0) := by
  have hlim : Tendsto (fun p : ℝ => R*p) atTop atTop := tendsto_id.const_mul_atTop hR
  filter_upwards [eventually_ge_atTop (1:ℝ), hlim.eventually_gt_atTop 1, growth hR ap 1]
    with p hp hr hlarge
  have hex := pos_exists hr B (sub_nonneg.mpr hp) hlarge
  refine ⟨hr, ⟨fun h => hex.mp h.exists, fun h => ?_⟩⟩
  obtain ⟨σ, hσ, he⟩ := hex.mpr h
  have he' := (positive_unique hr (Or.inl hp) hσ).mp he
  refine ⟨σ, ⟨hσ, he⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  exact ((positive_unique hr (Or.inl hp) hy).mp hy').2.trans he'.2.symm

end

end OMA.P_mo_203822_c3

open OMA.S_mo_203822_c3 OMA.P_mo_203822_c3

theorem OMA.solution : type_of% @OMA.S_mo_203822_c3.main := by
  constructor
  · intro p R hr
    have hd := one_div_pos.mpr (scpos hr)
    refine ⟨fun B => positive_existence (B := B) hr,
      fun B ho σ hσ => positive_unique hr ho hσ,
      fun ε hε => positive_zero_limit hr hε, ?_, ?_⟩
    · exact fun hp hm => subcritical (sub_pos.mpr hp) hd hm
    · exact fun hp hm => critical (sub_pos.mpr hp) hd hm
  · exact fun R B hR => ⟨eventual_existence hR B, large_rate hR⟩
