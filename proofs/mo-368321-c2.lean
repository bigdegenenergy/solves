import OMAStatements.S_mo_368321_c2

open OMA.S_mo_368321_c2 Filter Set MeasureTheory
open scoped Topology ContDiff

private def diskDef (p : ℝ × ℝ) : ℝ := (p.1 - 4)^2 + p.2^2 - 1
private def disk : Set (ℝ × ℝ) := {p | diskDef p < 0}

private theorem diskSmooth : ContDiff ℝ ∞ diskDef := by
  unfold diskDef
  fun_prop

private theorem diskOpen : IsOpen disk :=
  isOpen_lt diskSmooth.continuous continuous_const

private theorem diskFront {p : ℝ × ℝ} (hp : p ∈ frontier disk) : diskDef p = 0 := by
  have hc : closure disk ⊆ {q | diskDef q ≤ 0} :=
    closure_minimal (fun q h => show diskDef q ≤ 0 from le_of_lt (show diskDef q < 0 from h)) (isClosed_le diskSmooth.continuous continuous_const)
  have hl := hc (frontier_subset_closure hp)
  have hr : p ∉ disk := by simpa [frontier, diskOpen.interior_eq] using hp.2
  exact le_antisymm hl (le_of_not_gt hr)

private theorem diskBoundary : SmoothBoundary disk := by
  intro p hp
  refine ⟨univ, diskDef, isOpen_univ, mem_univ _, diskSmooth.contDiffOn, diskFront hp, ?_,
    fun _ _ => Iff.rfl⟩
  have hx : HasDerivAt (fun x => diskDef (x, p.2)) (2 * (p.1 - 4)) p.1 := by
    unfold diskDef
    convert (((hasDerivAt_id p.1).sub_const 4).pow 2 |>.add_const (p.2 ^ 2) |>.sub_const 1) using 1
    all_goals first | rfl | (norm_num [id] <;> ring)
  have hy : HasDerivAt (fun y => diskDef (p.1, y)) (2 * p.2) p.2 := by
    unfold diskDef
    convert (((hasDerivAt_id p.2).pow 2).const_add ((p.1 - 4)^2) |>.sub_const 1) using 1
    all_goals first | rfl | (norm_num [id] <;> ring)
  rw [hx.deriv, hy.deriv]
  by_contra! h
  have hz := diskFront hp
  unfold diskDef at hz
  nlinarith [sq_nonneg (p.1 - 4), sq_nonneg p.2, show p.1 - 4 = 0 by linarith [h.1],
    show p.2 = 0 by linarith [h.2]]

private noncomputable def heat (t x : ℝ) : ℝ :=
  Real.exp (-(x^2) / (4*t) - Real.log t / 2)

private noncomputable def logHeat (t x : ℝ) : ℝ := Real.log (1 + heat t x)

private theorem heatX {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (heat t) (heat t x * (-x / (2*t))) x := by
  unfold heat
  convert (((((hasDerivAt_id x).pow 2).neg.div_const (4*t)).sub_const
    (Real.log t / 2)).exp) using 1
  all_goals try rfl
  simp [id]
  ring

private theorem logHeatX {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (logHeat t) (heat t x * (-x / (2*t)) / (1 + heat t x)) x := by
  apply ((heatX ht x).const_add 1).log
  exact ne_of_gt (by unfold heat; positivity)

private theorem heatEq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s => logHeat s x) t =
      deriv (deriv (logHeat t)) x + (deriv (logHeat t) x)^2 := by
  have ht' : t ≠ 0 := ne_of_gt ht
  have hp : 0 < heat t x := Real.exp_pos _
  have hn : 1 + heat t x ≠ 0 := ne_of_gt (by linarith)
  have htDeriv : HasDerivAt (fun s => heat s x)
      (heat t x * (x^2 / (4*t^2) - 1 / (2*t))) t := by
    unfold heat
    convert (((hasDerivAt_const t (-(x^2))).div ((hasDerivAt_id t).const_mul 4)
      (by positivity : 4*t ≠ 0)).sub ((Real.hasDerivAt_log ht').div_const 2)).exp using 1
    all_goals try rfl
    simp [id, mul_comm 4 t]
    field_simp
    <;> ring
  have htLog : HasDerivAt (fun s => logHeat s x)
      (heat t x * (x^2 / (4*t^2) - 1 / (2*t)) / (1 + heat t x)) t :=
    (htDeriv.const_add 1).log hn
  have hxx := (((heatX ht x).mul (((hasDerivAt_id x).neg).div_const (2*t))).div
    ((heatX ht x).const_add 1) hn)
  rw [htLog.deriv]
  have ha : deriv (logHeat t) = _ := funext fun z => (logHeatX ht z).deriv
  rw [ha]
  have he := hxx.deriv
  simp only [Pi.div_def, Pi.mul_def, Pi.neg_apply, id_eq] at he
  rw [he]
  simp only [Pi.div_apply, Pi.mul_apply, Pi.neg_apply, id_eq]
  field_simp
  <;> ring

private noncomputable def profile : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
private noncomputable def cutoff : ContDiffBump (4 : ℝ) := ⟨3/2, 2, by norm_num, by norm_num⟩
private noncomputable def traceFun (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  profile.normed volume ((p.1 - p.2) / t) / t
private noncomputable def pert (t : ℝ) (p : ℝ × ℝ) : ℝ := cutoff p.1 * logHeat t p.1

private theorem traceDelta : DeltaTrace traceFun := by
  intro f hf hfc
  let g := profile.normed volume
  let F (t : ℝ) (p : ℝ × ℝ) := g p.1 * f (t*p.1+p.2, p.2)
  let K := Metric.closedBall (0 : ℝ) profile.rOut ×ˢ (Prod.snd '' tsupport f)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (hfc.image continuous_snd)
  have hF (t : ℝ) : Continuous (F t) := by
    have hg := profile.continuous_normed (μ := volume)
    have hf' := hf.continuous
    dsimp [F, g]
    fun_prop
  have hzero (t : ℝ) {p : ℝ × ℝ} (hp : p ∉ K) : F t p = 0 := by
    by_cases h : p.1 ∈ Metric.closedBall (0 : ℝ) profile.rOut
    · have hp' : (t*p.1+p.2, p.2) ∉ tsupport f := fun h' => hp ⟨h, _, h', rfl⟩
      simp [F, image_eq_zero_of_notMem_tsupport hp']
    · have hg : g p.1 = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rwa [profile.tsupport_normed_eq]
      simp [F, hg]
  have hi (t : ℝ) : Integrable (F t) :=
    (hF t).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
      fun p hp => by
        by_contra hn
        exact hp (hzero t hn))
  have hchange (t : ℝ) (ht : 0 < t) :
      (∫ p, traceFun t p * f p) = ∫ p, F t p := by
    have hcont : Continuous (fun p : ℝ × ℝ => traceFun t p * f p) := by
      unfold traceFun
      have hg := profile.continuous_normed (μ := volume)
      have hf' := hf.continuous
      fun_prop
    have hI := hcont.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ).prod (volume : Measure ℝ)) (hfc.mul_left (f := traceFun t))
    change (∫ p, traceFun t p * f p ∂(volume.prod volume)) = ∫ p, F t p ∂(volume.prod volume)
    rw [integral_prod_symm _ hI, integral_prod_symm _ (hi t)]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [← integral_add_right_eq_self (fun x => traceFun t (x,y) * f (x,y)) y]
    have hscale := Measure.integral_comp_mul_left (fun x => traceFun t (x+y,y) * f (x+y,y)) t
    rw [abs_of_pos (inv_pos.mpr ht), smul_eq_mul] at hscale
    have he (x : ℝ) : traceFun t (t*x+y,y) * f (t*x+y,y) = t⁻¹ * F t (x,y) := by
      have htx : (t*x+y-y)/t = x := by field_simp; ring
      dsimp [traceFun, F, g]
      rw [htx]
      ring
    simp_rw [he] at hscale
    rw [integral_const_mul] at hscale
    exact mul_left_cancel₀ (inv_ne_zero ht.ne') hscale.symm
  obtain ⟨A, hA⟩ := profile.hasCompactSupport_normed (μ := volume)
    |>.exists_bound_of_continuous profile.continuous_normed
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hlimit : Tendsto (fun t => ∫ p, F t p) (𝓝[>] 0) (𝓝 (∫ p, F 0 p)) := by
    apply tendsto_integral_filter_of_dominated_convergence (K.indicator (fun _ => A*B))
    · exact Eventually.of_forall fun t => (hF t).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ae_of_all _ fun p => ?_
      by_cases hp : p ∈ K
      · rw [indicator_of_mem hp]
        exact (norm_mul _ _).le.trans (mul_le_mul (hA _) (hB _) (norm_nonneg _)
          ((norm_nonneg _).trans (hA 0)))
      · simp [indicator_of_notMem hp, hzero _ hp]
    · exact (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet
    · refine ae_of_all _ fun p => ?_
      have hf' := hf.continuous
      have hc : Continuous (fun t => F t p) := by dsimp [F]; fun_prop
      exact hc.continuousAt.mono_left nhdsWithin_le_nhds
  have hlim : (∫ p, F 0 p) = ∫ y : ℝ, f (y,y) := by
    change (∫ p, F 0 p ∂(volume.prod volume)) = _
    rw [integral_prod_symm _ (hi 0)]
    apply integral_congr_ae
    filter_upwards [] with y
    simp [F, g, integral_mul_const, profile.integral_normed]
  rw [← hlim]
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0 := self_mem_nhdsWithin
  exact hlimit.congr' (hn.mono fun t ht => (hchange t ht).symm)

private noncomputable def candidate (b : Bool) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  traceFun t p + if b then pert t p else 0

private noncomputable def model (b : Bool) (t x : ℝ) : ℝ :=
  if b then logHeat t x else 0

private def patch : Set (ℝ × ℝ) :=
  {p | |p.1-4| < 3/2 ∧ 1 < p.1-p.2}

private theorem patchOpen : IsOpen patch :=
  (isOpen_lt (f := fun p : ℝ × ℝ => |p.1-4|) (g := fun _ => 3/2)
    (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun _ => 1) (g := fun p : ℝ × ℝ => p.1-p.2) continuous_const (by fun_prop))

private theorem inPatch {p : ℝ × ℝ} (h : diskDef p ≤ 0) : p ∈ patch := by
  change |p.1-4| < 3/2 ∧ 1 < p.1-p.2
  unfold diskDef at h
  constructor
  · rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg p.2]
  · have hx : 3 ≤ p.1 := by nlinarith [sq_nonneg p.2]
    have hy : p.2 ≤ 1 := by nlinarith [sq_nonneg (p.1-4)]
    linarith

private theorem localModel (b : Bool) {t : ℝ} {p : ℝ × ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hp : p ∈ patch) :
    candidate b t p = model b t p.1 := by
  obtain ⟨hx, hy⟩ := hp
  have hz : profile.normed volume ((p.1-p.2)/t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    rw [profile.tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero,
      abs_of_pos (div_pos (by linarith) ht)]
    change ¬ (p.1-p.2)/t ≤ 1
    exact not_le.mpr ((lt_div_iff₀ ht).2 (by linarith))
  have hc := cutoff.one_of_mem_closedBall
    (show p.1 ∈ Metric.closedBall 4 cutoff.rIn by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hx.le)
  simp [candidate, model, pert, traceFun, hz, hc]

private theorem candidateSmooth (b : Bool) (q : ℝ × (ℝ × ℝ)) (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (Function.uncurry (candidate b)) q := by
  have hnorm := profile.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))
  have hcut : ContDiff ℝ ∞ cutoff := cutoff.contDiff
  have hlog : 1 + heat q.1 q.2.1 ≠ 0 := ne_of_gt (by unfold heat; positivity)
  have hne : q.1 ≠ 0 := hq.ne'
  have hnet : 4 * q.1 ≠ 0 := by positivity
  have ha : ContDiffAt ℝ ∞ (Function.uncurry traceFun) q := by
    unfold Function.uncurry traceFun
    fun_prop (disch := first | assumption | positivity)
  have hb : ContDiffAt ℝ ∞ (Function.uncurry pert) q := by
    unfold Function.uncurry pert logHeat heat
    fun_prop (disch := first | assumption | positivity | exact hlog)
  cases b
  · have he : Function.uncurry (candidate false) = Function.uncurry traceFun := by
      funext x
      simp [candidate, Function.uncurry]
    rwa [he]
  · have he : Function.uncurry (candidate true) = fun x => traceFun x.1 x.2 + pert x.1 x.2 := by
      funext x
      simp [candidate, Function.uncurry]
    rw [he]
    exact ha.add hb

private theorem candidatePDE (b : Bool) {t : ℝ} {p : ℝ × ℝ}
    (ht : t ∈ Ioo 0 1) (hp : p ∈ patch) :
    deriv (fun s => candidate b s p) t =
      deriv (fun x => deriv (fun z => candidate b t (z,p.2)) x) p.1 +
        (deriv (fun x => candidate b t (x,p.2)) p.1)^2 := by
  have htime : (fun s => candidate b s p) =ᶠ[𝓝 t] (fun s => model b s p.1) :=
    (show ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 1 from Ioo_mem_nhds ht.1 ht.2).mono fun s hs => localModel b hs.1 hs.2.le hp
  have hspace : (fun x => candidate b t (x,p.2)) =ᶠ[𝓝 p.1] model b t :=
    ((continuous_id.prodMk continuous_const).continuousAt.eventually (patchOpen.mem_nhds hp)).mono
      fun x hx => localModel b ht.1 ht.2.le hx
  have hspace' : (fun x => deriv (fun z => candidate b t (z,p.2)) x) =ᶠ[𝓝 p.1]
      deriv (model b t) := hspace.eventuallyEq_nhds.mono fun x hx => hx.deriv_eq
  rw [htime.deriv_eq, hspace'.deriv_eq, hspace.deriv_eq]
  cases b
  · change deriv (fun _ : ℝ => (0 : ℝ)) t = deriv (deriv (fun _ : ℝ => (0 : ℝ))) p.1 + _
    simp [show model false t = fun _ => 0 by rfl]
  · exact heatEq ht.1 p.1

private theorem candidateMixed (b : Bool) {p : ℝ × ℝ} (hp : p ∈ patch) :
    deriv (fun x => deriv (fun y => candidate b 1 (x,y)) p.2) p.1 = 0 := by
  have hx : ∀ᶠ x in 𝓝 p.1, (x,p.2) ∈ patch :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually (patchOpen.mem_nhds hp)
  have hh : (fun x => deriv (fun y => candidate b 1 (x,y)) p.2) =ᶠ[𝓝 p.1] fun _ => 0 := by
    filter_upwards [hx] with x hx'
    have hy : (fun y => candidate b 1 (x,y)) =ᶠ[𝓝 p.2] fun _ => model b 1 x :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually
        (patchOpen.mem_nhds hx')).mono fun y hy => localModel b zero_lt_one le_rfl hy
    simp [hy.deriv_eq]
  simp [hh.deriv_eq]

private theorem pertBound {t : ℝ} (ht : 0 < t) (p : ℝ × ℝ) :
    0 ≤ pert t p ∧ pert t p ≤ Real.sqrt t := by
  have hp : 0 < heat t p.1 := Real.exp_pos _
  have hlog : 0 ≤ logHeat t p.1 := Real.log_nonneg (by linarith)
  refine ⟨mul_nonneg cutoff.nonneg hlog, ?_⟩
  by_cases hx : 2 ≤ dist p.1 (4 : ℝ)
  · have hz := cutoff.zero_of_le_dist hx
    simp [pert, hz, Real.sqrt_nonneg]
  have hx' : 2 ≤ p.1 := by
    rw [Real.dist_eq, not_le, abs_lt] at hx
    linarith [hx.1]
  have hlogt : - (1/t) ≤ Real.log t := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at h
    simp only [one_div]
    linarith
  have hexp : heat t p.1 ≤ Real.sqrt t := by
    rw [heat, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]
    apply Real.exp_le_exp.mpr
    have hsq : 4 ≤ p.1^2 := by nlinarith
    have hdiv : 1/t ≤ p.1^2/(4*t) := by
      calc
        1/t = 4/(4*t) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hsq (by positivity)
    have hd := neg_le_neg hdiv
    rw [← neg_div] at hd
    have hh := hd.trans hlogt
    calc
      -(p.1^2)/(4*t) - Real.log t / 2 ≤ Real.log t - Real.log t / 2 :=
        sub_le_sub_right hh _
      _ = _ := by ring
  calc
    pert t p ≤ logHeat t p.1 := mul_le_of_le_one_left hlog cutoff.le_one
    _ ≤ heat t p.1 := by
      unfold logHeat
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + heat t p.1 by linarith)]
    _ ≤ _ := hexp

private theorem candidateTrace (b : Bool) : DeltaTrace (candidate b) := by
  cases b
  · simpa [DeltaTrace, candidate] using traceDelta
  intro f hf hfc
  have hbase := traceDelta f hf hfc
  have hs : Tendsto (fun t : ℝ => Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simpa using Real.continuous_sqrt.continuousAt (x := (0:ℝ)) |>.mono_left nhdsWithin_le_nhds
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hpert (t : ℝ) (hpos : 0 < t) : Continuous (pert t) := by
    unfold pert logHeat heat
    have hc : Continuous (cutoff : ℝ → ℝ) := cutoff.continuous
    fun_prop (disch := first | positivity | intro; positivity)
  have hlimit : Tendsto (fun t => ∫ p, pert t p * f p) (𝓝[>] 0) (𝓝 0) := by
    suffices Tendsto (fun t => ∫ p, pert t p * f p) (𝓝[>] (0:ℝ))
        (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ))) by simpa only [integral_zero] using this
    apply tendsto_integral_filter_of_dominated_convergence (fun p => ‖f p‖)
    · exact ht.mono fun t ht => ((hpert t ht.1).mul hf.continuous).aestronglyMeasurable
    · refine ht.mono fun t ht => ae_of_all _ fun p => ?_
      rw [norm_mul, Real.norm_of_nonneg (pertBound ht.1 p).1]
      exact mul_le_of_le_one_left (norm_nonneg _) ((pertBound ht.1 p).2.trans
        (Real.sqrt_le_one.mpr ht.2.le))
    · exact (hf.continuous.integrable_of_hasCompactSupport hfc).norm
    · refine ae_of_all _ fun p => ?_
      have hp := squeeze_zero' (ht.mono fun t ht => (pertBound ht.1 p).1)
        (ht.mono fun t ht => (pertBound ht.1 p).2) hs
      simpa using hp.mul (tendsto_const_nhds (x := f p))
  have hsum := hbase.add hlimit
  simp only [add_zero] at hsum
  apply hsum.congr'
  refine ht.mono fun t ht => ?_
  have hcont : Continuous (traceFun t) := by
    unfold traceFun
    have hg := profile.continuous_normed (μ := volume)
    fun_prop
  simp only [candidate, if_pos rfl, add_mul]
  exact (integral_add ((hcont.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)
    (((hpert t ht.1).mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)).symm

private theorem candidateSolution (b : Bool) : IsSolution disk 1 (candidate b) := by
  refine ⟨fun q hq => (candidateSmooth b q hq.1.1).contDiffWithinAt, ?_, ?_, candidateTrace b⟩
  · intro t ht p hp
    exact candidatePDE b ht (inPatch (le_of_lt (show diskDef p < 0 from hp)))
  · intro p hp
    exact ⟨((candidateSmooth b (1,p) zero_lt_one).of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt,
      candidateMixed b (inPatch (diskFront hp).le)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368321_c2.main) := by
  intro h
  have hb : Bornology.IsBounded disk := by
    apply (Metric.isBounded_ball (x := ((4, 0) : ℝ × ℝ)) (r := 2)).subset
    intro p hp
    change diskDef p < 0 at hp
    unfold diskDef at hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨abs_lt.mpr ⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
      abs_lt.mpr ⟨by nlinarith [sq_nonneg (p.1 - 4)], by nlinarith [sq_nonneg (p.1 - 4)]⟩⟩
  have he := h disk 1 diskOpen hb diskBoundary (by norm_num) _ _
    (candidateSolution false) (candidateSolution true)
    (1/2) (by constructor <;> norm_num) (4, 0) (by norm_num [disk, diskDef])
  have hc : cutoff 4 = 1 := cutoff.one_of_mem_closedBall (by norm_num [cutoff])
  have hp : 0 < pert (1/2) (4, 0) := by
    simp only [pert, hc, one_mul, logHeat]
    apply Real.log_pos
    have := Real.exp_pos (-((4:ℝ)^2) / (4*(1/2)) - Real.log (1/2) / 2)
    unfold heat
    linarith
  simp [candidate] at he
  linarith
