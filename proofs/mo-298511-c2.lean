import OMAStatements.S_mo_298511_c2

open OMA.S_mo_298511_c2 Set Filter
open scoped Topology ContDiff

private def radial (p : Plane) : Plane :=
  ((radiusSq p - 1) * p.1 - p.2, (radiusSq p - 1) * p.2 + p.1)

private theorem extendDisk (a b c d : ℝ) (G : Plane → Plane) (hG : ContDiff ℝ ∞ G) :
    ∃ v φ, grows φ ∧ ∀ p, radiusSq p ≤ 1 → planar a b c d v φ p = G p := by
  let L : Plane → Plane := fun p => (a * p.1 + b * p.2, c * p.1 + d * p.2)
  let Q : Plane → ℝ := radiusSq
  let H : Plane → Plane := fun p => ((G p).1 - (L p).1 - Q p, (G p).2 - (L p).2 - Q p)
  have hQ : ContDiff ℝ ∞ Q := by unfold Q radiusSq; fun_prop
  have hL : ContDiff ℝ ∞ L := by unfold L; fun_prop
  have hH : ContDiff ℝ ∞ H := by unfold H; fun_prop
  have hc : IsCompact (Metric.closedBall (0 : Plane) 1) := isCompact_closedBall _ _
  obtain ⟨p₁, _, hp₁⟩ := hc.exists_isMinOn ⟨0, by simp⟩ (hH.continuous.fst.continuousOn)
  obtain ⟨p₂, _, hp₂⟩ := hc.exists_isMinOn ⟨0, by simp⟩ (hH.continuous.snd.continuousOn)
  let k₁ := 1 - (H p₁).1
  let k₂ := 1 - (H p₂).2
  let f := fun x : ℝ => Real.smoothTransition x * x
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.mul contDiff_id
  have hf₀ (x : ℝ) : 0 ≤ f x := by
    by_cases hx : x ≤ 0
    · simp [f, Real.smoothTransition.zero_of_nonpos hx]
    · exact mul_nonneg (Real.smoothTransition.nonneg _) (le_of_not_ge hx)
  have hf₁ (x : ℝ) (hx : 1 ≤ x) : f x = x := by
    simp [f, Real.smoothTransition.one_of_one_le hx]
  let φ : Plane → Plane := fun p => (Q p + f ((H p).1 + k₁), Q p + f ((H p).2 + k₂))
  refine ⟨(-k₁, -k₂), φ, ⟨?_, fun p => ⟨le_add_of_nonneg_right (hf₀ _), le_add_of_nonneg_right (hf₀ _)⟩⟩, ?_⟩
  · exact (hQ.add (hf.comp (hH.fst.add contDiff_const))).prodMk
      (hQ.add (hf.comp (hH.snd.add contDiff_const)))
  · intro p hp
    have hb : p ∈ Metric.closedBall (0 : Plane) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
      constructor <;> rw [abs_le] <;> constructor <;> unfold radiusSq at hp <;>
        nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1 - 1), sq_nonneg (p.1 + 1),
          sq_nonneg (p.2 - 1), sq_nonneg (p.2 + 1)]
    have h₁ : 1 ≤ (H p).1 + k₁ := by have := hp₁ (a := p) hb; dsimp [k₁] at *; linarith
    have h₂ : 1 ≤ (H p).2 + k₂ := by have := hp₂ (a := p) hb; dsimp [k₂] at *; linarith
    apply Prod.ext
    · change a * p.1 + b * p.2 - k₁ + (Q p + f ((H p).1 + k₁)) = (G p).1
      rw [hf₁ _ h₁]
      dsimp [H, L]
      ring
    · change c * p.1 + d * p.2 - k₂ + (Q p + f ((H p).2 + k₂)) = (G p).2
      rw [hf₁ _ h₂]
      dsimp [H, L]
      ring

private theorem radiusDerivative {x : ℝ → Plane} {t : ℝ} {I : Set ℝ}
    (F : Plane → Plane) (hx : HasDerivWithinAt x (F (x t)) I t)
    (he : F (x t) = radial (x t)) :
    HasDerivWithinAt (fun u => radiusSq (x u)) (2 * radiusSq (x t) * (radiusSq (x t) - 1)) I t := by
  rw [he] at hx
  have h₁ : HasDerivWithinAt (fun q => (x q).1) (radial (x t)).1 I t :=
    by simpa using hx.hasFDerivWithinAt.fst.hasDerivWithinAt
  have h₂ : HasDerivWithinAt (fun q => (x q).2) (radial (x t)).2 I t :=
    by simpa using hx.hasFDerivWithinAt.snd.hasDerivWithinAt
  have hd := (h₁.pow 2).add (h₂.pow 2)
  convert hd using 1 <;> first | rfl | (simp [radial, radiusSq] <;> ring)

private theorem diskBounds (F : Plane → Plane) (hF : ∀ p, radiusSq p ≤ 1 → F p = radial p)
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → Plane}
    (hx : IsIntegralCurveOn x (fun _ => F) (Icc 0 T)) :
    (radiusSq (x 0) < 1 → radiusSq (x T) ≤ radiusSq (x 0)) ∧
    (radiusSq (x T) < 1 → radiusSq (x 0) < 1) := by
  let r : ℝ → ℝ := fun t => radiusSq (x t)
  let q : ℝ → ℝ := fun t => Real.exp (-2 * t) * (1 - r t)
  have hr : ContinuousOn r (Icc 0 T) := by
    have hc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
    exact (hc.fst.pow 2).add (hc.snd.pow 2)
  have hq : ContinuousOn q (Icc 0 T) := by
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_const.sub hr)
  have hn (t : ℝ) : 0 ≤ r t := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) (ht' : r t ≤ 1) :=
    radiusDerivative F (hx t ht) (hF _ ht')
  have mono (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ T) (hab : a ≤ b)
      (hin : ∀ t ∈ Ioo a b, r t < 1) :
      r b ≤ r a ∧ q b ≤ q a := by
    have hs : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
    have hr' : AntitoneOn r (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hr.mono hs)
      · rw [interior_Icc]
        intro t ht
        have h := (hd t (hs (Ioo_subset_Icc_self ht)) (hin t ht).le).mono hs
        exact (h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [((hd t (hs (Ioo_subset_Icc_self ht)) (hin t ht).le).mono hs |>.hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (hn t)) (by linarith [hin t ht])
    have hqd (t : ℝ) (ht : t ∈ Ioo a b) :
        HasDerivAt q (-(2 * Real.exp (-2 * t) * (1 - r t) ^ 2)) t := by
      have h := ((hd t (hs (Ioo_subset_Icc_self ht)) (hin t ht).le).mono hs).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
      have he : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (Real.exp (-2 * t) * (-2)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
      convert he.mul ((hasDerivAt_const t (1 : ℝ)).sub h) using 1 <;> first | rfl | (simp [q] <;> ring)
    have hq' : AntitoneOn q (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hq.mono hs)
      · rw [interior_Icc]
        exact fun t ht => (hqd t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hqd t ht).deriv]
        exact neg_nonpos.mpr (by positivity)
    exact ⟨hr' ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab, hq' ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab⟩
  let S := {t ∈ Icc (0 : ℝ) T | 1 ≤ r t}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset (hr.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  constructor
  · intro h0
    by_cases he : S.Nonempty
    · obtain ⟨b, hb, hm⟩ := hS.exists_isMinOn he continuous_id.continuousOn
      have hh := (mono 0 b le_rfl hb.1.2 hb.1.1 (fun t ht => by
        by_contra! h
        exact (not_le_of_gt ht.2) (hm (a := t) ⟨⟨ht.1.le, ht.2.le.trans hb.1.2⟩, h⟩))).1
      exact (not_lt_of_ge (hb.2.trans hh) h0).elim
    · exact (mono 0 T le_rfl le_rfl hT (fun t ht => by
        by_contra! h
        exact he ⟨t, Ioo_subset_Icc_self ht, h⟩)).1
  · intro h1
    by_contra! h0
    obtain ⟨a, ha, hm⟩ := hS.exists_isMaxOn ⟨0, ⟨le_rfl, hT⟩, h0⟩ continuous_id.continuousOn
    have hh := (mono a T ha.1.1 le_rfl ha.1.2 (fun t ht => by
      by_contra! h
      exact (not_le_of_gt ht.1) (hm (a := t) ⟨⟨ha.1.1.trans ht.1.le, ht.2.le⟩, h⟩))).2
    exact (not_le_of_gt (show 0 < q T from mul_pos (Real.exp_pos _) (by linarith))).elim
      (hh.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [ha.2])))

private theorem diskExample (F : Plane → Plane) (hF : ∀ p, radiusSq p ≤ 1 → F p = radial p) :
    diskDynamics F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF 0 (by norm_num [radiusSq])]
    norm_num [radial, radiusSq]
  · intro T hT x hx
    exact (diskBounds F hF hT hx).1
  · ext p
    constructor
    · rintro ⟨x, rfl, hx, hl⟩
      have hc : Continuous radiusSq := by unfold radiusSq; fun_prop
      have he : ∀ᶠ t in atTop, radiusSq (x t) < 1 := by
        have hnear : ∀ᶠ r in 𝓝 (radiusSq (0 : Plane)), r < 1 :=
          gt_mem_nhds (by norm_num [radiusSq])
        exact (hc.continuousAt.tendsto.comp hl).eventually hnear
      obtain ⟨T, hT, hr⟩ := ((eventually_ge_atTop 0).and he).exists
      exact (diskBounds F hF hT (fun t ht => (hx t ht.1).mono (fun _ hu => hu.1))).2 hr
    · intro hp
      change radiusSq p < 1 at hp
      let s := radiusSq p
      let D : ℝ → ℝ := fun t => s + (1 - s) * Real.exp (2 * t)
      let U : ℝ → ℝ := fun t => p.1 * Real.cos t - p.2 * Real.sin t
      let V : ℝ → ℝ := fun t => p.1 * Real.sin t + p.2 * Real.cos t
      let x : ℝ → Plane := fun t => (U t / Real.sqrt (D t), V t / Real.sqrt (D t))
      have hs : 0 ≤ s := add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hD (t : ℝ) : 0 < D t := add_pos_of_nonneg_of_pos hs (mul_pos (sub_pos.mpr hp) (Real.exp_pos _))
      have hrot (t : ℝ) : U t ^ 2 + V t ^ 2 = s := by
        dsimp [U, V, s, radiusSq]
        linear_combination (p.1 ^ 2 + p.2 ^ 2) * Real.sin_sq_add_cos_sq t
      have hr (t : ℝ) : radiusSq (x t) = s / D t := by
        dsimp [radiusSq, x]
        rw [div_pow, div_pow, ← add_div, hrot, Real.sq_sqrt (hD t).le]
      refine ⟨x, ?_, ?_, ?_⟩
      · have hz : D 0 = 1 := by simp [D]
        simp [x, U, V, hz]
      · intro t ht
        change HasDerivWithinAt x (F (x t)) (Ici 0) t
        have hle : radiusSq (x t) ≤ 1 := by
          rw [hr]
          exact (div_le_one (hD t)).2 (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp.le) (Real.exp_pos _).le))
        rw [hF _ hle]
        have du : HasDerivAt U (-V t) t := by
          convert ((Real.hasDerivAt_cos t).const_mul p.1).sub ((Real.hasDerivAt_sin t).const_mul p.2) using 1 <;> first | rfl | (dsimp [U, V] <;> ring)
        have dv : HasDerivAt V (U t) t := by
          convert ((Real.hasDerivAt_sin t).const_mul p.1).add ((Real.hasDerivAt_cos t).const_mul p.2) using 1 <;> first | rfl | (dsimp [U, V] <;> ring)
        have dd : HasDerivAt D (2 * (D t - s)) t := by
          convert (hasDerivAt_const t s).add ((((hasDerivAt_id t).const_mul 2).exp).const_mul (1 - s)) using 1 <;> first | rfl | (dsimp [D, id] <;> ring)
        have hz := (Real.sqrt_pos.2 (hD t)).ne'
        have dh : HasDerivAt (fun t => Real.sqrt (D t)) ((D t - s) / Real.sqrt (D t)) t := by
          convert dd.sqrt (hD t).ne' using 1
          field_simp
          <;> ring
        apply HasDerivAt.hasDerivWithinAt
        have hval (a b : ℝ) :
            (b * Real.sqrt (D t) - a * ((D t - s) / Real.sqrt (D t))) / Real.sqrt (D t) ^ 2 =
              (s / D t - 1) * (a / Real.sqrt (D t)) + b / Real.sqrt (D t) := by
          have hsq := Real.sq_sqrt (hD t).le
          generalize Real.sqrt (D t) = k at hsq hz ⊢
          rw [← hsq]
          field_simp
          <;> ring
        have hprod := (du.div dh hz).prodMk (dv.div dh hz)
        rw [hval, hval] at hprod
        rw [show radial (x t) = ((s / D t - 1) * (U t / Real.sqrt (D t)) +
              (-V t) / Real.sqrt (D t), (s / D t - 1) * (V t / Real.sqrt (D t)) +
              U t / Real.sqrt (D t)) by simp [radial, hr, x, sub_eq_add_neg, neg_div]]
        exact hprod
      · have hden : Tendsto (fun t => Real.sqrt (D t)) atTop atTop := by
          have he := Real.tendsto_exp_atTop.comp
            (Tendsto.const_mul_atTop (show (0 : ℝ) < 2 by norm_num) tendsto_id)
          have hh := tendsto_atTop_add_const_left atTop s
            (Tendsto.const_mul_atTop (sub_pos.mpr hp) he)
          exact Real.tendsto_sqrt_atTop.comp hh
        have hcoord (f : ℝ → ℝ) (hf : ∀ t, |f t| ≤ |p.1| + |p.2|) :
            Tendsto (fun t => f t / Real.sqrt (D t)) atTop (𝓝 0) := by
          refine squeeze_zero_norm
            (a := fun t => (|p.1| + |p.2|) / Real.sqrt (D t)) (fun t => ?_)
            (tendsto_const_nhds.div_atTop hden)
          rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact div_le_div_of_nonneg_right (hf t) (Real.sqrt_nonneg _)
        have hu := hcoord U (fun t => by
          calc
            |U t| ≤ |p.1 * Real.cos t| + |p.2 * Real.sin t| := abs_sub _ _
            _ ≤ _ := by
              rw [abs_mul, abs_mul]
              exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
                (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)))
        have hv := hcoord V (fun t => by
          calc
            |V t| ≤ |p.1 * Real.sin t| + |p.2 * Real.cos t| := abs_add_le _ _
            _ ≤ _ := by
              rw [abs_mul, abs_mul]
              exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
                (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))
        exact hu.prodMk_nhds hv
  · intro t
    have h : radiusSq (Real.cos t, Real.sin t) = 1 := by simpa [radiusSq, add_comm] using Real.sin_sq_add_cos_sq t
    change HasDerivAt _ (F (Real.cos t, Real.sin t)) t
    rw [hF _ h.le]
    simpa [radial, h] using (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)

private theorem expExample (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (v : Fin (n+1) → ℝ) (c : ℝ) (hc : 0 < c) (u w : Fin (n+1) → ℝ) (μ : ℝ)
    (hu : expField A v c u = 0) (hw : ∀ i, 0 ≤ w i)
    (he : ∀ z, proj w (fun i => A.mulVec z i + c * Real.exp (u i) * z i) = μ * proj w z) :
    (∀ x : ℝ → Fin (n+1) → ℝ, IsIntegralCurveOn x (fun _ => expField A v c) (Ici 0) →
      MonotoneOn (fun t => Real.exp (-μ * t) * proj w (x t - u)) (Ici 0)) ∧
    (∀ s, proj w (s - u) < 0 → basin (expField A v c) s ⊆ {p | proj w (p - u) < 0}) := by
  have hlin (z : Fin (n+1) → ℝ) : μ * proj w (z - u) ≤ proj w (expField A v c z) := by
    rw [← he]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    have hi := congrFun hu i
    have hh := Real.add_one_le_exp (z i - u i)
    have hmul := mul_le_mul_of_nonneg_left hh (mul_nonneg hc.le (Real.exp_pos (u i)).le)
    have hex : c * Real.exp (u i) * Real.exp (z i - u i) =
        c * Real.exp (u i + (z i - u i)) := by rw [mul_assoc, Real.exp_add]
    rw [hex] at hmul
    rw [show u i + (z i - u i) = z i by ring] at hmul
    simp only [expField, Pi.zero_apply] at hi ⊢
    rw [Matrix.mulVec_sub]
    simp only [Pi.sub_apply]
    linarith
  have hmono (x : ℝ → Fin (n+1) → ℝ) (hx : IsIntegralCurveOn x (fun _ => expField A v c) (Ici 0)) :
      MonotoneOn (fun t => Real.exp (-μ * t) * proj w (x t - u)) (Ici 0) := by
    have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
        HasDerivWithinAt (fun q => Real.exp (-μ * q) * proj w (x q - u))
          (Real.exp (-μ * t) * (proj w (expField A v c (x t)) - μ * proj w (x t - u))) (Ici 0) t := by
      have hp : HasDerivWithinAt (fun q => proj w (x q - u)) (proj w (expField A v c (x t))) (Ici 0) t := by
        rw [show (fun q => proj w (x q - u)) = ∑ i, (fun q => w i * (x q i - u i)) by
          funext q
          simp [proj, Finset.sum_apply]]
        exact HasDerivWithinAt.sum fun i _ =>
          ((hasDerivWithinAt_pi.mp (hx t ht) i).sub_const (u i)).const_mul (w i)
      have hg : HasDerivWithinAt (fun q => Real.exp (-μ * q))
          (Real.exp (-μ * t) * (-μ)) (Ici 0) t := by
        simpa using ((hasDerivAt_id t).const_mul (-μ)).exp.hasDerivWithinAt (s := Ici 0)
      convert hg.mul hp using 1 <;> first | rfl | ring
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (hd t ht).continuousWithinAt
    · rw [interior_Ici]
      exact fun t ht => ((hd t (show 0 ≤ t from le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [((hd t (show 0 ≤ t from le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)).deriv]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hlin _))
  refine ⟨hmono, ?_⟩
  intro s hs p hp
  obtain ⟨x, rfl, hx, hl⟩ := hp
  have hcont : Continuous (fun z : Fin (n+1) → ℝ => proj w (z - u)) := by unfold proj; fun_prop
  have hev : ∀ᶠ t in atTop, proj w (x t - u) < 0 :=
    ((hcont.continuousAt (x := s)).tendsto.comp hl).eventually (gt_mem_nhds hs)
  obtain ⟨T, hT, hneg⟩ := ((eventually_ge_atTop 0).and hev).exists
  have hh := hmono x hx (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hT) hT
  simp only [mul_zero, Real.exp_zero, one_mul] at hh
  exact lt_of_le_of_lt hh (mul_neg_of_pos_of_neg (Real.exp_pos _) hneg)

theorem OMA.solution : type_of% @OMA.S_mo_298511_c2.main := by
  constructor
  · intro a b c d _ _
    refine ⟨extendDisk a b c d, ?_⟩
    obtain ⟨v, φ, hφ, hF⟩ := extendDisk a b c d radial (by unfold radial radiusSq; fun_prop)
    exact ⟨v, φ, hφ, diskExample _ hF⟩
  · exact expExample
