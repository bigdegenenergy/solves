import OMAStatements.S_mo_420260_c2

open OMA.S_mo_420260_c2
open Filter Topology Set
open scoped ContDiff

private noncomputable def X (x : ℝ) := Real.sin (x / 2)
private noncomputable def Y (y : ℝ) := Real.cos (y / 2)

private theorem cosX (x : ℝ) : Real.cos x = 1 - 2 * X x ^ 2 := by
  rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul]
  unfold X
  have := Real.sin_sq_add_cos_sq (x / 2)
  rw [show 2 * (x / 2) / 2 = x / 2 by ring]
  nlinarith

private theorem cosY (x : ℝ) : Real.cos x = 2 * Y x ^ 2 - 1 := by
  conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul]
  unfold Y
  ring

private theorem cosStrict : IsStrictMaxPoint Real.cos 0 ∧ IsStrictMinPoint Real.cos Real.pi := by
  have H : IsStrictMaxPoint Real.cos 0 := by
    refine ⟨Metric.ball 0 1, Metric.ball_mem_nhds _ zero_lt_one, ?_⟩
    intro x hx hn
    have hx' : |x| < 1 := by simpa [Real.dist_eq] using hx
    have hp := Real.pi_gt_three
    rw [Real.cos_zero]
    refine (Real.cos_le_one x).lt_of_ne fun h => hn ?_
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [(abs_lt.mp hx').1])
      (by linarith [(abs_lt.mp hx').2])).mp h
  refine ⟨H, ?_⟩
  obtain ⟨U, hU, hstrict⟩ := H
  refine ⟨(fun x : ℝ => x - Real.pi) ⁻¹' U,
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU), ?_⟩
  intro x hx hn
  have hs := hstrict (x - Real.pi) hx (sub_ne_zero.mpr hn)
  rw [Real.cos_sub, Real.cos_pi, Real.sin_pi, Real.cos_zero] at hs
  rw [Real.cos_pi]
  linarith

private theorem strict_not_extrema {f : ℝ → ℝ} {a b : ℝ}
    (ha : IsStrictMaxPoint f a) (hb : IsStrictMinPoint f b) :
    ¬ IsLocalMax (g f) (a, b) ∧ ¬ IsLocalMin (g f) (a, b) := by
  obtain ⟨U, hU, hUa⟩ := ha
  obtain ⟨V, hV, hVb⟩ := hb
  constructor <;> intro H
  · have hh : ∀ᶠ y in 𝓝 b, g f (a, y) ≤ g f (a, b) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually H
    have hv : ∀ᶠ y in 𝓝 b, y ∈ V := hV
    have hpunct : ∀ᶠ y in 𝓝[≠] b, y ∈ V ∧ g f (a, y) ≤ g f (a, b) :=
      nhdsWithin_le_nhds (hv.and hh)
    obtain ⟨y, ⟨hy, hle⟩, hne⟩ := (hpunct.and self_mem_nhdsWithin).exists
    have := hVb y hy hne
    dsimp [g] at hle
    linarith
  · have hh : ∀ᶠ x in 𝓝 a, g f (a, b) ≤ g f (x, b) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually H
    have hu : ∀ᶠ x in 𝓝 a, x ∈ U := hU
    have hpunct : ∀ᶠ x in 𝓝[≠] a, x ∈ U ∧ g f (a, b) ≤ g f (x, b) :=
      nhdsWithin_le_nhds (hu.and hh)
    obtain ⟨x, ⟨hx, hle⟩, hne⟩ := (hpunct.and self_mem_nhdsWithin).exists
    have := hUa x hx hne
    dsimp [g] at hle
    linarith

private noncomputable def bump (e : ℝ) (p : ℝ × ℝ) :=
  e * Real.arctan ((Y p.2 - X p.1) / e)

private theorem noCritical :
    ¬ (∀ f a b h, Setting f a b h → HasConvergingPoints IsCriticalPoint f a b h) := by
  intro H
  have hs := cosStrict
  have hX (x : ℝ) : HasDerivAt X (Real.cos (x / 2) / 2) x := by
    unfold X
    simpa [X, Function.comp_def, div_eq_mul_inv] using
      (Real.hasDerivAt_sin (x / 2)).comp x ((hasDerivAt_id x).div_const 2)
  have hY (y : ℝ) : HasDerivAt Y (-Real.sin (y / 2) / 2) y := by
    unfold Y
    simpa [Y, Function.comp_def, div_eq_mul_inv] using
      (Real.hasDerivAt_cos (y / 2)).comp y ((hasDerivAt_id y).div_const 2)
  have h0 : HasFDerivAt (g Real.cos) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, Real.pi) := by
    have u : HasFDerivAt Real.cos (0 : ℝ →L[ℝ] ℝ) 0 := by
      simpa using (Real.hasDerivAt_cos 0).hasFDerivAt
    have v : HasFDerivAt Real.cos (0 : ℝ →L[ℝ] ℝ) Real.pi := by
      simpa [Real.sin_pi] using (Real.hasDerivAt_cos Real.pi).hasFDerivAt
    change HasFDerivAt ((fun q : ℝ × ℝ => Real.cos q.1) + (fun q => Real.cos q.2))
      (0 : ℝ × ℝ →L[ℝ] ℝ) (0, Real.pi)
    simpa only [ContinuousLinearMap.zero_comp, zero_add, Function.comp_def] using
      (u.comp ((0 : ℝ), Real.pi) (hasFDerivAt_fst (𝕜 := ℝ))).add
      (v.comp ((0 : ℝ), Real.pi) (hasFDerivAt_snd (𝕜 := ℝ)))
  have hsm (e : ℝ) : ContDiff ℝ ∞ (bump e) := by
    unfold bump
    refine contDiff_const.mul (ContDiff.arctan ?_)
    unfold X Y
    fun_prop
  have hu : TendstoUniformly bump (fun _ => 0) (𝓝[>] 0) := by
    refine Metric.tendstoUniformly_iff.mpr ?_
    intro δ hd
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))] with e he hδ
    intro p
    rw [dist_comm, Real.dist_eq, sub_zero, bump, abs_mul, abs_of_pos he]
    change e < δ / 2 at hδ
    have hb : |Real.arctan ((Y p.2 - X p.1) / e)| < 2 :=
      (abs_lt.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan ((Y p.2 - X p.1) / e), Real.pi_lt_four],
        by linarith [Real.arctan_lt_pi_div_two ((Y p.2 - X p.1) / e), Real.pi_lt_four]⟩)
    exact (mul_lt_mul_of_pos_left hb (show 0 < e from he)).trans (by linarith)
  obtain ⟨e₀, he₀, p, hp, ht⟩ := H Real.cos 0 Real.pi bump
    ⟨Real.contDiff_cos, hs.1, hs.2, ⟨h0, strict_not_extrema hs.1 hs.2⟩, fun e _ => hsm e, hu⟩
  have hxnon : ∀ᶠ e in 𝓝[>] (0 : ℝ), Real.cos ((p e).1 / 2) ≠ 0 :=
    ht.eventually (IsOpen.mem_nhds (isOpen_ne_fun (f := fun q : ℝ × ℝ => Real.cos (q.1 / 2)) (by fun_prop) continuous_const) (by norm_num))
  have hynon : ∀ᶠ e in 𝓝[>] (0 : ℝ), Real.sin ((p e).2 / 2) ≠ 0 :=
    ht.eventually (IsOpen.mem_nhds (isOpen_ne_fun (f := fun q : ℝ × ℝ => Real.sin (q.2 / 2)) (by fun_prop) continuous_const) (by simp [Real.sin_pi_div_two]))
  have hxsmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), |X (p e).1| < 1 / 8 :=
    ht.eventually (IsOpen.mem_nhds (isOpen_lt (f := fun q : ℝ × ℝ => |X q.1|) (by unfold X; fun_prop) continuous_const)
      (by change |X 0| < 1 / 8; norm_num [X]))
  have ep : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  have eq : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < e₀ := nhdsWithin_le_nhds (Iio_mem_nhds he₀)
  obtain ⟨e, he, he', hx, hy, hsmall⟩ := (ep.and (eq.and (hxnon.and (hynon.and hxsmall)))).exists
  let x := (p e).1
  let y := (p e).2
  let w := (Y y - X x) / e
  let A := 1 / (1 + w ^ 2)
  have hc : HasFDerivAt (perturbed Real.cos bump e) (0 : ℝ × ℝ →L[ℝ] ℝ) (p e) := hp e he he'
  change HasFDerivAt (perturbed Real.cos bump e) (0 : ℝ × ℝ →L[ℝ] ℝ) (x,y) at hc
  have hx0 : HasDerivAt (fun t => perturbed Real.cos bump e (t, y)) 0 x := by
    have hh := hc.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) y x))
    simpa [Function.comp_def] using hh.hasDerivAt
  have hy0 : HasDerivAt (fun t => perturbed Real.cos bump e (x, t)) 0 y := by
    have hh := hc.comp y ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
    simpa [Function.comp_def] using hh.hasDerivAt
  have hx1 : HasDerivAt (fun t => perturbed Real.cos bump e (t, y))
      ((-4 * X x - A) * (Real.cos (x / 2) / 2)) x := by
    convert (((hasDerivAt_const x 1).sub (((hX x).pow 2).const_mul 2)).add
      (hasDerivAt_const x (1 - 2 * X y ^ 2))).add
      (((Real.hasDerivAt_arctan w).comp x
        (((hasDerivAt_const x (Y y)).sub (hX x)).div_const e)).const_mul e) using 1
    all_goals first
      | rfl
      | (funext t; simp only [perturbed, g, bump, Function.comp_def, cosX]; rfl)
      | (funext t; simp only [perturbed, g, bump, Function.comp_def, cosY]; rfl)
      | (dsimp [A, w]; field_simp [ne_of_gt he] <;> ring)
  have hy1 : HasDerivAt (fun t => perturbed Real.cos bump e (x, t))
      ((4 * Y y + A) * (-Real.sin (y / 2) / 2)) y := by
    convert ((hasDerivAt_const y (2 * Y x ^ 2 - 1)).add
      ((((hY y).pow 2).const_mul 2).sub (hasDerivAt_const y 1))).add
      (((Real.hasDerivAt_arctan w).comp y
        (((hY y).sub (hasDerivAt_const y (X x))).div_const e)).const_mul e) using 1
    all_goals first
      | rfl
      | (funext t; simp only [perturbed, g, bump, Function.comp_def, cosX]; rfl)
      | (funext t; simp only [perturbed, g, bump, Function.comp_def, cosY]; rfl)
      | (dsimp [A, w]; field_simp [ne_of_gt he] <;> ring)
  have hxe := (mul_eq_zero.mp (hx1.unique hx0)).resolve_right (div_ne_zero hx (by norm_num))
  have hye := (mul_eq_zero.mp (hy1.unique hy0)).resolve_right (div_ne_zero (neg_ne_zero.mpr hy) (by norm_num))
  have hxy : Y y = X x := by linarith
  have hA : A = 1 := by simp [A, w, hxy]
  have := (abs_lt.mp hsmall).1
  change -(1 / 8) < X x at this
  linarith

private theorem stable (f : ℝ → ℝ) (a b : ℝ) (h : ℝ → ℝ × ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (ha : IsStrictMaxPoint f a) (hb : IsStrictMinPoint f b)
    (hfa : deriv^[2] f a < 0) (hfb : 0 < deriv^[2] f b)
    (hh : ∀ ε, 0 < ε → ContDiff ℝ 2 (h ε))
    (hu : TendstoUniformly h (fun _ => 0) (𝓝[>] 0))
    (hux : TendstoUniformly (fun ε => d2x (h ε)) (fun _ => 0) (𝓝[>] 0))
    (huy : TendstoUniformly (fun ε => d2y (h ε)) (fun _ => 0) (𝓝[>] 0)) :
    HasConvergingPoints IsSaddlePoint f a b h := by
  have hcont : Continuous (deriv (deriv f)) :=
    (show ContDiff ℝ 1 (deriv f) from hf.deriv').continuous_deriv_one
  have hneg : ∀ᶠ x in 𝓝 a, deriv (deriv f) x < deriv (deriv f) a / 2 :=
    hcont.continuousAt.eventually_lt continuousAt_const (by simpa [Function.iterate_succ_apply'] using
      (show deriv^[2] f a < deriv^[2] f a / 2 by linarith))
  have hpos : ∀ᶠ y in 𝓝 b, deriv (deriv f) b / 2 < deriv (deriv f) y :=
    continuousAt_const.eventually_lt hcont.continuousAt (by simpa [Function.iterate_succ_apply'] using
      (show deriv^[2] f b / 2 < deriv^[2] f b by linarith))
  obtain ⟨U, hU, hUa⟩ := ha
  obtain ⟨V, hV, hVb⟩ := hb
  obtain ⟨r, hr, hra⟩ := Metric.eventually_nhds_iff_ball.mp (hneg.and (show ∀ᶠ x in 𝓝 a, x ∈ U from hU))
  obtain ⟨s, hs, hsb⟩ := Metric.eventually_nhds_iff_ball.mp (hpos.and (show ∀ᶠ y in 𝓝 b, y ∈ V from hV))
  let R := r / 2
  let S := s / 2
  let I := Icc (a - R) (a + R)
  let J := Icc (b - S) (b + S)
  have hR : 0 < R := by dsimp [R]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hai : a ∈ I := ⟨by linarith, by linarith⟩
  have hbj : b ∈ J := ⟨by linarith, by linarith⟩
  have hi {x} (hx : x ∈ I) := hra x (show x ∈ Metric.ball a r by
    change a - R ≤ x ∧ x ≤ a + R at hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [R] at hx
    constructor <;> linarith)
  have hj {y} (hy : y ∈ J) := hsb y (show y ∈ Metric.ball b s by
    change b - S ≤ y ∧ y ≤ b + S at hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [S] at hy
    constructor <;> linarith)
  change deriv (deriv f) a < 0 at hfa
  change 0 < deriv (deriv f) b at hfb
  let F (e x y : ℝ) := perturbed f h e (x,y)
  have smooth (e : ℝ) (he : 0 < e) : ContDiff ℝ 2 (perturbed f h e) := by
    unfold perturbed g
    have := hh e he
    fun_prop
  have slices (e : ℝ) (he : 0 < e) :
      ∀ (x y : ℝ), ContDiff ℝ 2 (fun t => h e (t,y)) ∧ ContDiff ℝ 2 (fun t => h e (x,t)) := by
    intro x y
    have := hh e he
    constructor <;> fun_prop
  have add2 (u v : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (c x : ℝ) :
      deriv (deriv (fun t => (u t + c) + v t)) x = deriv (deriv u) x + deriv (deriv v) x := by
    have eq : deriv (fun t => (u t + c) + v t) = fun t => deriv u t + deriv v t := by
      funext t
      have du : DifferentiableAt ℝ u t := hu.differentiable (by norm_num) t
      have dv : DifferentiableAt ℝ v t := hv.differentiable (by norm_num) t
      exact ((du.hasDerivAt.add_const c).add dv.hasDerivAt).deriv
    rw [eq]
    exact deriv_add (hu.differentiable_deriv_two x) (hv.differentiable_deriv_two x)
  have evt : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ x ∈ I, ∀ y ∈ J,
      deriv (deriv (fun t => F e t y)) x < 0 ∧ 0 < deriv (deriv (F e x)) y := by
    filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformly_iff.mp hux
      (-(deriv (deriv f) a) / 2) (by linarith), Metric.tendstoUniformly_iff.mp huy
      (deriv (deriv f) b / 2) (by linarith)] with e he hx hy x hxi y hyj
    specialize hx (x,y)
    specialize hy (x,y)
    simp only [Real.dist_eq, sub_zero, abs_sub_comm (0 : ℝ), d2x, d2y] at hx hy
    change |deriv (deriv (fun t => h e (t,y))) x| < _ at hx
    change |deriv (deriv (fun t => h e (x,t))) y| < _ at hy
    have h1 := add2 f _ hf (slices e he x y).1 (f y) x
    have h2 := add2 f _ hf (slices e he x y).2 (f x) y
    change deriv (deriv (fun t => f t + f y + h e (t,y))) x = _ at h1
    change deriv (deriv (fun t => f t + f x + h e (x,t))) y = _ at h2
    change deriv (deriv (fun t => f t + f y + h e (t,y))) x < 0 ∧
      0 < deriv (deriv (fun t => f x + f t + h e (x,t))) y
    rw [h1, show (fun t => f x + f t + h e (x,t)) = (fun t => f t + f x + h e (x,t)) from
      funext fun _ => by rw [add_comm (f x)], h2]
    exact ⟨by linarith [(hi hxi).1, (abs_lt.mp hx).2], by linarith [(hj hyj).1, (abs_lt.mp hy).1]⟩
  have hex : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ p : ℝ × ℝ,
      p.1 ∈ I ∧ p.2 ∈ J ∧ IsSaddlePointOn J I (fun y x => F e x y) p.2 p.1 := by
    filter_upwards [self_mem_nhdsWithin, evt] with e he hcurv
    have hs := (smooth e he).continuous
    have cx (y : ℝ) : Continuous (fun x => F e x y) :=
      hs.comp (continuous_id.prodMk continuous_const)
    have cy (x : ℝ) : Continuous (F e x) :=
      hs.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y, hy, x, hx, hxy⟩ := Sion.exists_isSaddlePointOn ⟨b,hbj⟩ (convex_Icc _ _) isCompact_Icc
      (fun x _ => (cy x).continuousOn.lowerSemicontinuousOn)
      (fun x hx => (strictConvexOn_of_deriv2_pos' (convex_Icc _ _) (cy x).continuousOn
        (fun y hy => (hcurv x hx y hy).2)).convexOn.quasiconvexOn)
      (convex_Icc _ _) ⟨a,hai⟩ isCompact_Icc
      (fun y _ => (cx y).continuousOn.upperSemicontinuousOn)
      (fun y hy => (strictConcaveOn_of_deriv2_neg' (convex_Icc _ _) (cx y).continuousOn
        (fun x hx => (hcurv x hx y hy).1)).concaveOn.quasiconcaveOn)
    exact ⟨(x,y), hx, hy, hxy⟩
  classical
  let p (e : ℝ) : ℝ × ℝ := if H : ∃ q : ℝ × ℝ,
      q.1 ∈ I ∧ q.2 ∈ J ∧ IsSaddlePointOn J I (fun y x => F e x y) q.2 q.1
    then H.choose else (a,b)
  have ep : ∀ᶠ e in 𝓝[>] (0 : ℝ), (p e).1 ∈ I ∧ (p e).2 ∈ J ∧
      IsSaddlePointOn J I (fun y x => F e x y) (p e).2 (p e).1 :=
    hex.mono fun e H => by
      have hp : p e = H.choose := dif_pos H
      rw [hp]
      exact H.choose_spec
  have gap (k : ℝ → ℝ) (hc : Continuous k) (K : Set ℝ) (hk : IsCompact K) (c δ : ℝ)
      (hδ : 0 < δ) (hmax : ∀ z ∈ K, z ≠ c → k z < k c) :
      ∃ η > 0, ∀ z ∈ K, η + k z > k c → dist z c < δ := by
    let L := K ∩ {z | δ ≤ dist z c}
    by_cases hn : L.Nonempty
    · obtain ⟨z, hz, hm⟩ := (hk.inter_right (isClosed_le continuous_const (by fun_prop))).exists_isMaxOn
        hn hc.continuousOn
      have hne : z ≠ c := by intro he; have := hz.2; simp [he, not_le.mpr hδ] at this
      refine ⟨k c - k z, sub_pos.mpr (hmax z hz.1 hne), ?_⟩
      intro w hw hw'
      by_contra! hw''
      have hwz : k w ≤ k z := hm (show w ∈ L from ⟨hw, hw''⟩)
      linarith
    · exact ⟨1, one_pos, fun z hz _ => lt_of_not_ge fun hd => hn ⟨z, hz, hd⟩⟩
  have ht : Tendsto p (𝓝[>] 0) (𝓝 (a,b)) := by
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    obtain ⟨η, hη, hgap⟩ := gap f hf.continuous I isCompact_Icc a δ hd (fun x hx => hUa x (hi hx).2)
    obtain ⟨θ, hθ, hgap'⟩ := gap (fun y => -f y) hf.continuous.neg J isCompact_Icc b δ hd
      (fun y hy hn => neg_lt_neg (hVb y (hj hy).2 hn))
    filter_upwards [ep, Metric.tendstoUniformly_iff.mp hu (min η θ / 2) (by positivity)] with e he hu'
    obtain ⟨hx, hy, hxy⟩ := he
    have h₁ := hxy (p e).2 hy a hai
    have h₂ := hxy b hbj (p e).1 hx
    change F e a (p e).2 ≤ F e (p e).1 (p e).2 at h₁
    change F e (p e).1 (p e).2 ≤ F e (p e).1 b at h₂
    have err (q) := hu' q
    have bound (q) : |h e q| < min η θ / 2 := by
      simpa [Real.dist_eq, abs_sub_comm (0 : ℝ)] using err q
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨hgap _ hx ?_, hgap' _ hy ?_⟩
    · dsimp [F, perturbed, g] at h₁
      linarith [(abs_lt.mp (bound (a,(p e).2))).1, (abs_lt.mp (bound (p e))).2, min_le_left η θ]
    · dsimp [F, perturbed, g] at h₂ ⊢
      linarith [(abs_lt.mp (bound ((p e).1,b))).2, (abs_lt.mp (bound (p e))).1, min_le_right η θ]
  have eInt : ∀ᶠ e in 𝓝[>] (0 : ℝ), (p e).1 ∈ Ioo (a-R) (a+R) ∧ (p e).2 ∈ Ioo (b-S) (b+S) := by
    have hia : a ∈ Ioo (a-R) (a+R) := ⟨by linarith, by linarith⟩
    have hjb : b ∈ Ioo (b-S) (b+S) := ⟨by linarith, by linarith⟩
    exact ht.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hia,hjb⟩)
  have eSad : ∀ᶠ e in 𝓝[>] (0 : ℝ), IsSaddlePoint (perturbed f h e) (p e) := by
    filter_upwards [self_mem_nhdsWithin, ep, evt, eInt] with e he hp hc hint
    obtain ⟨hx, hy, hxy⟩ := hp
    obtain ⟨hx',hy'⟩ := hint
    let x := (p e).1
    let y := (p e).2
    have hX : ∀ᶠ t in 𝓝 x, t ∈ I := mem_of_superset (isOpen_Ioo.mem_nhds hx') Ioo_subset_Icc_self
    have hY : ∀ᶠ t in 𝓝 y, t ∈ J := mem_of_superset (isOpen_Ioo.mem_nhds hy') Ioo_subset_Icc_self
    have lm : IsLocalMax (fun t => F e t y) x := hX.mono fun t ht => hxy y hy t ht
    have ln : IsLocalMin (F e x) y := hY.mono fun t ht => hxy t ht x hx
    have df := ((smooth e he).differentiable (by norm_num) (p e)).hasFDerivAt
    have dx := (df.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) y x))).hasDerivAt
    have dy := (df.comp y ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))).hasDerivAt
    have zx : fderiv ℝ (perturbed f h e) (p e) (1,0) = 0 := by
      apply lm.hasDerivAt_eq_zero
      exact dx
    have zy : fderiv ℝ (perturbed f h e) (p e) (0,1) = 0 := by
      apply ln.hasDerivAt_eq_zero
      exact dy
    refine ⟨?_, ?_, ?_⟩
    · have hz : fderiv ℝ (perturbed f h e) (p e) = 0 := by
        apply ContinuousLinearMap.ext
        rintro ⟨u,v⟩
        change _ = 0
        rw [show (u,v) = u • ((1,0) : ℝ × ℝ) + v • ((0,1) : ℝ × ℝ) by simp, map_add, map_smul, map_smul, zx, zy]
        simp
      rw [hz] at df
      exact df
    · intro H
      have lm' : IsLocalMax (F e x) y := (continuousAt_const.prodMk continuousAt_id).tendsto.eventually H
      have eq : (F e x) =ᶠ[𝓝 y] (fun _ => F e x y) :=
        (lm'.and ln).mono fun _ h => le_antisymm h.1 h.2
      have eq' : deriv (F e x) =ᶠ[𝓝 y] (fun _ => 0) :=
        (eventually_eventually_nhds.mpr eq).mono fun _ H' => by simpa using Filter.EventuallyEq.deriv_eq H'
      have hz := eq'.deriv_eq
      simp at hz
      linarith [(hc x hx y hy).2]
    · intro H
      have ln' : IsLocalMin (fun t => F e t y) x := (continuousAt_id.prodMk continuousAt_const).tendsto.eventually H
      have eq : (fun t => F e t y) =ᶠ[𝓝 x] (fun _ => F e x y) :=
        (lm.and ln').mono fun _ h => le_antisymm h.1 h.2
      have eq' : deriv (fun t => F e t y) =ᶠ[𝓝 x] (fun _ => 0) :=
        (eventually_eventually_nhds.mpr eq).mono fun _ H' => by simpa using Filter.EventuallyEq.deriv_eq H'
      have hz := eq'.deriv_eq
      simp at hz
      linarith [(hc x hx y hy).1]
  obtain ⟨e₀, he₀, h₀⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp eSad
  exact ⟨e₀, he₀, p, fun e h1 h2 => h₀ ⟨h1,h2⟩, ht⟩

theorem OMA.solution : type_of% @OMA.S_mo_420260_c2.main := by
  refine ⟨?_, noCritical, stable⟩
  intro H
  apply noCritical
  intro f a b h hs
  obtain ⟨e₀, he₀, p, hp, ht⟩ := H f a b h hs
  exact ⟨e₀, he₀, p, fun e he he' => (hp e he he').1, ht⟩
