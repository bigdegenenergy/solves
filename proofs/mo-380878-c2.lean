import OMAStatements.S_mo_380878_c2

open OMA.S_mo_380878_c2
open scoped ContDiff

namespace OMA.P_mo_380878_c2

section derivs
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem d1 {F : E 3 → V} (hF : ContDiff ℝ 3 F) (x u : E 3) :
    HasFDerivAt (fun y => fderiv ℝ F y u)
      ((ContinuousLinearMap.apply ℝ V u).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
  (ContinuousLinearMap.apply ℝ V u).hasFDerivAt.comp x
    (((hF.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt)

theorem d2 {F : E 3 → V} (hF : ContDiff ℝ 3 F) (x u v : E 3) :
    HasFDerivAt (fun y => fderiv ℝ (fderiv ℝ F) y u v)
      (((ContinuousLinearMap.apply ℝ V v).comp
        (ContinuousLinearMap.apply ℝ (E 3 →L[ℝ] V) u)).comp
          (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x)) x := by
  have h := ((((hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) x).hasFDerivAt)
  exact ((ContinuousLinearMap.apply ℝ V v).comp
        (ContinuousLinearMap.apply ℝ (E 3 →L[ℝ] V) u)).hasFDerivAt.comp x h

theorem sym2 {F : E 3 → V} (hF : ContDiff ℝ 2 F) (x u v : E 3) :
    fderiv ℝ (fderiv ℝ F) x u v = fderiv ℝ (fderiv ℝ F) x v u :=
  (hF.contDiffAt.isSymmSndFDerivAt (by simp)) u v

theorem sym3 {F : E 3 → V} (hF : ContDiff ℝ 3 F) (x z u v : E 3) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x z u v = fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x u z v :=
  congrArg (fun T : E 3 →L[ℝ] V => T v)
    (sym2 (hF.fderiv_right (m := 2) (by norm_num)) x z u)
end derivs

theorem metric_deriv {G : E 3 → E 4} {h : E 3 → ℝ} (hG : ContDiff ℝ 3 G) (hh : ContDiff ℝ 3 h)
    (hm : ∀ x u v, inner ℝ (fderiv ℝ G x u) (fderiv ℝ G x v)
      = inner ℝ u v + fderiv ℝ h x u * fderiv ℝ h x v) (x u v w : E 3) :
    inner ℝ (fderiv ℝ G x u) (fderiv ℝ (fderiv ℝ G) x v w)
      + inner ℝ (fderiv ℝ (fderiv ℝ G) x v u) (fderiv ℝ G x w)
    = fderiv ℝ h x u * fderiv ℝ (fderiv ℝ h) x v w
      + fderiv ℝ (fderiv ℝ h) x v u * fderiv ℝ h x w := by
  have h1 := (d1 hG x u).inner ℝ (d1 hG x w)
  have h2 := ((d1 hh x u).mul (d1 hh x w)).const_add (inner ℝ u w)
  have h3 := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (hm y u w).symm)
  have h4 := congrArg (fun T : E 3 →L[ℝ] ℝ => T v) (h3.unique h2)
  simp [fderivInnerCLM_apply] at h4
  linarith

theorem koszul {G : E 3 → E 4} {h : E 3 → ℝ} (hG : ContDiff ℝ 3 G) (hh : ContDiff ℝ 3 h)
    (hm : ∀ x u v, inner ℝ (fderiv ℝ G x u) (fderiv ℝ G x v)
      = inner ℝ u v + fderiv ℝ h x u * fderiv ℝ h x v) (x u v w : E 3) :
    inner ℝ (fderiv ℝ (fderiv ℝ G) x u v) (fderiv ℝ G x w)
      = fderiv ℝ (fderiv ℝ h) x u v * fderiv ℝ h x w := by
  have a := metric_deriv hG hh hm x v u w
  have b := metric_deriv hG hh hm x u v w
  have c := metric_deriv hG hh hm x u w v
  have sG := sym2 (hG.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) x
  have sh := sym2 (hh.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) x
  rw [real_inner_comm] at a b c
  rw [sG v u, sh v u] at b
  rw [sG w u, sh w u, sG w v, sh w v] at c
  have e1 := real_inner_comm (fderiv ℝ G x v) (fderiv ℝ (fderiv ℝ G) x u w)
  linarith

theorem gauss {G : E 3 → E 4} {h : E 3 → ℝ} (hG : ContDiff ℝ 3 G) (hh : ContDiff ℝ 3 h)
    (hm : ∀ x u v, inner ℝ (fderiv ℝ G x u) (fderiv ℝ G x v)
      = inner ℝ u v + fderiv ℝ h x u * fderiv ℝ h x v) (x u v z w : E 3) :
    inner ℝ (fderiv ℝ (fderiv ℝ G) x u v) (fderiv ℝ (fderiv ℝ G) x z w)
      - inner ℝ (fderiv ℝ (fderiv ℝ G) x z v) (fderiv ℝ (fderiv ℝ G) x u w)
    = fderiv ℝ (fderiv ℝ h) x u v * fderiv ℝ (fderiv ℝ h) x z w
      - fderiv ℝ (fderiv ℝ h) x z v * fderiv ℝ (fderiv ℝ h) x u w := by
  have key : ∀ u z, inner ℝ (fderiv ℝ (fderiv ℝ G) x u v) (fderiv ℝ (fderiv ℝ G) x z w)
      + inner ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x z u v) (fderiv ℝ G x w)
      = fderiv ℝ (fderiv ℝ h) x u v * fderiv ℝ (fderiv ℝ h) x z w
      + fderiv ℝ (fderiv ℝ (fderiv ℝ h)) x z u v * fderiv ℝ h x w := by
    intro u z
    have h1 := (d2 hG x u v).inner ℝ (d1 hG x w)
    have h2 := (d2 hh x u v).mul (d1 hh x w)
    have h3 := h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (koszul hG hh hm y u v w).symm)
    have h4 := congrArg (fun T : E 3 →L[ℝ] ℝ => T z) (h3.unique h2)
    simp [fderivInnerCLM_apply] at h4
    linarith
  have a := key u z
  have b := key z u
  rw [sym3 hG x u z v, sym3 hh x u z v] at b
  linarith

theorem expand3 (u : E 3) : u = u 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    + u 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    + u 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

theorem exists_orth (a : E 3 →L[ℝ] ℝ) : ∃ u : E 3, u ≠ 0 ∧ a u = 0 := by
  have h := LinearMap.ker_ne_bot_of_finrank_lt (f := (a : E 3 →ₗ[ℝ] ℝ)) (by simp)
  obtain ⟨u, hu, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨u, h0, by simpa using hu⟩

theorem mat_alg (L H : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (hc : c ≠ 0) (hH : H.det ≠ 0)
    (h : ∀ i j k l, L i k * L j l - L j k * L i l = c * (H i k * H j l - H j k * H i l)) :
    ∃ r : ℝ, ∀ i j, L i j = r * H i j := by
  have hadj : L.adjugate = c • H.adjugate := by
    rw [Matrix.adjugate_fin_three, Matrix.adjugate_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;>
      linarith [h 0 1 0 1, h 0 1 0 2, h 0 1 1 2, h 0 2 0 1, h 0 2 0 2, h 0 2 1 2,
        h 1 2 0 1, h 1 2 0 2, h 1 2 1 2]
  have h1 : (c * H.det) • L = L.det • H := by
    have e1 : L * L.adjugate * H = L.det • H := by
      rw [Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
    rw [← e1, hadj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.adjugate_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul]
  refine ⟨L.det / (c * H.det), fun i j => ?_⟩
  have h2 := congrFun (congrFun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h2
  field_simp
  linarith

theorem det_ne (H : E 3 →L[ℝ] E 3 →L[ℝ] ℝ) (Hpos : ∀ u, u ≠ 0 → 0 < H u u) :
    (Matrix.of fun i j : Fin 3 => H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det
      ≠ 0 := by
  intro h0
  obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set u : E 3 := WithLp.toLp 2 v with hu
  have hu0 : u ≠ 0 := by
    intro h
    apply hv
    ext i
    have := congrArg (fun z : E 3 => z i) h
    simpa [hu] using this
  have h2 := Hpos u hu0
  have e0 := congrFun h1 0
  have e1 := congrFun h1 1
  have e2 := congrFun h1 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.zero_apply]
    at e0 e1 e2
  have h3 : H u u = 0 := by
    have hx := expand3 u
    have c0 : u 0 = v 0 := rfl
    have c1 : u 1 = v 1 := rfl
    have c2 : u 2 = v 2 := rfl
    rw [c0, c1, c2] at hx
    rw [hx]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul]
    linear_combination v 0 * e0 + v 1 * e1 + v 2 * e2
  linarith

set_option maxHeartbeats 1000000 in
theorem beez (A : E 3 →L[ℝ] E 4) (a : E 3 →L[ℝ] ℝ) (P : E 3 →L[ℝ] E 3 →L[ℝ] E 4)
    (H : E 3 →L[ℝ] E 3 →L[ℝ] ℝ)
    (hA : ∀ u v, inner ℝ (A u) (A v) = inner ℝ u v + a u * a v)
    (Hs : ∀ u v, H u v = H v u)
    (Hpos : ∀ u, u ≠ 0 → 0 < H u u)
    (K : ∀ u v w, inner ℝ (P u v) (A w) = H u v * a w)
    (Gs : ∀ u v z w, inner ℝ (P u v) (P z w) - inner ℝ (P z v) (P u w)
      = H u v * H z w - H z v * H u w) :
    ∃ M : E 4, (∀ u v, P u v = H u v • M) ∧ (∀ w, inner ℝ M (A w) = a w) ∧ inner ℝ M M = 1 := by
  obtain ⟨p, hp⟩ : ∃ p : E 3, ∀ u, inner ℝ p u = a u :=
    ⟨(InnerProductSpace.toDual ℝ (E 3)).symm a, fun u => by simp⟩
  have hs : 0 ≤ a p := by rw [← hp p]; exact real_inner_self_nonneg
  have hs1 : (1 + a p) ≠ 0 := by positivity
  set T : E 4 := (1 + a p)⁻¹ • A p with hT
  have hTA : ∀ w, inner ℝ T (A w) = a w := by
    intro w
    rw [hT, real_inner_smul_left, hA, hp]
    field_simp
  have hTT : inner ℝ T T = a p / (1 + a p) := by
    conv_lhs => rw [hT, real_inner_smul_right, ← hT, hTA]
    field_simp
  have hinj : Function.Injective (A : E 3 →ₗ[ℝ] E 4) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h1 := hA u u
    have hu' : A u = 0 := hu
    rw [hu', inner_zero_left] at h1
    have h2 : 0 ≤ inner ℝ u u := real_inner_self_nonneg
    have h3 : inner ℝ u u = 0 := by nlinarith [mul_self_nonneg (a u)]
    exact inner_self_eq_zero.1 h3
  have hr : Module.finrank ℝ (LinearMap.range (A : E 3 →ₗ[ℝ] E 4)) = 3 := by
    rw [LinearMap.finrank_range_of_inj hinj]; simp
  have hr2 : Module.finrank ℝ (LinearMap.range (A : E 3 →ₗ[ℝ] E 4))ᗮ = 1 := by
    have := (LinearMap.range (A : E 3 →ₗ[ℝ] E 4)).finrank_add_finrank_orthogonal
    rw [hr] at this
    simp at this
    omega
  obtain ⟨⟨n, hnK⟩, hn0, hn⟩ := finrank_eq_one_iff'.1 hr2
  have hn0' : n ≠ 0 := fun h => hn0 (by simp [h])
  have hnA : ∀ w, inner ℝ n (A w) = 0 := fun w =>
    Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self (A : E 3 →ₗ[ℝ] E 4) w) hnK
  have hν : 0 < inner ℝ n n := real_inner_self_pos.2 hn0'
  have hnT : inner ℝ n T = 0 := by rw [hT, real_inner_smul_right, hnA, mul_zero]
  have hTn : inner ℝ T n = 0 := by rw [real_inner_comm]; exact hnT
  clear_value T
  have hP : ∀ u v, P u v = H u v • T + (inner ℝ n (P u v) / inner ℝ n n) • n := by
    intro u v
    have hmem : P u v - H u v • T ∈ (LinearMap.range (A : E 3 →ₗ[ℝ] E 4))ᗮ := by
      rw [Submodule.mem_orthogonal']
      rintro _ ⟨w, rfl⟩
      change inner ℝ (P u v - H u v • T) (A w) = 0
      rw [inner_sub_left, real_inner_smul_left, K, hTA, sub_self]
    obtain ⟨c, hc⟩ := hn ⟨_, hmem⟩
    have hc' : c • n = P u v - H u v • T := congrArg Subtype.val hc
    have h1 : P u v = H u v • T + c • n := by rw [hc']; abel
    have h2 : inner ℝ n (P u v) = c * inner ℝ n n := by
      rw [h1, inner_add_right, real_inner_smul_right, real_inner_smul_right, hnT]; ring
    rw [h2, mul_div_cancel_right₀ _ hν.ne']
    exact h1
  have hPP : ∀ u v z w, inner ℝ (P u v) (P z w) = H u v * H z w * (a p / (1 + a p))
      + inner ℝ n (P u v) * inner ℝ n (P z w) / inner ℝ n n := by
    intro u v z w
    conv_lhs => rw [hP u v, hP z w]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hnT,
      hTn, hTT]
    field_simp
    ring
  obtain ⟨r, hr⟩ := mat_alg
    (Matrix.of fun i j : Fin 3 =>
      inner ℝ n (P (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
    (Matrix.of fun i j : Fin 3 => H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (inner ℝ n n * (1 + a p)⁻¹) (mul_ne_zero hν.ne' (inv_ne_zero hs1)) (det_ne H Hpos) (by
      intro i j k l
      simp only [Matrix.of_apply]
      have g := Gs (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
        (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)
      rw [hPP, hPP] at g
      field_simp at g ⊢
      linear_combination g)
  simp only [Matrix.of_apply] at hr
  set M : E 4 := T + (r / inner ℝ n n) • n with hM
  have hb : ∀ i j : Fin 3, P (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      = H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) • M := by
    intro i j
    rw [hP, hr, hM]
    module
  have hall : ∀ u v, P u v = H u v • M := by
    intro u v
    rw [expand3 u, expand3 v]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, hb]
    module
  refine ⟨M, hall, fun w => ?_, ?_⟩
  · rw [hM, inner_add_left, real_inner_smul_left, hnA, hTA]; ring
  · have hu : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E 3) ≠ 0 := by simp
    obtain ⟨v, hv, hv0⟩ := exists_orth (H (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
    have g := Gs (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) v v
    simp only [hall, real_inner_smul_left, real_inner_smul_right, hv0] at g
    have p1 := Hpos _ hu
    have p2 := Hpos _ hv
    have p3 := mul_pos p1 p2
    have : (H (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      * H v v) * (inner ℝ M M - 1) = 0 := by linear_combination g
    have := (mul_eq_zero.1 this).resolve_left p3.ne'
    linarith

theorem exists_psi : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t ≤ 0, ψ t = 0) ∧
    ∀ t, HasDerivAt ψ (expNegInvGlue t) t := by
  have hc : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous
  have hd : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, expNegInvGlue s) (expNegInvGlue t) t :=
    fun t => intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ⟨_, ?_, ?_, hd⟩
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, ?_⟩
    have : deriv (fun t => ∫ s in (0 : ℝ)..t, expNegInvGlue s) = expNegInvGlue :=
      funext fun t => (hd t).deriv
    rw [this]
    exact expNegInvGlue.contDiff
  · intro t ht
    have : ∫ s in (0 : ℝ)..t, expNegInvGlue s = ∫ s in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_ge ht] at hs
      exact expNegInvGlue.zero_of_nonpos hs.2
    simpa using this

theorem hasFDerivAt_q (x : E 3) :
    HasFDerivAt (fun y : E 3 => ‖y‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
  (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1

theorem exists_h : ∃ h : E 3 → ℝ, ContDiff ℝ ∞ h ∧ (∀ x, ‖x‖ ≤ 1 → h x = 0) ∧
    (∀ x, ‖x‖ ≤ 1 → fderiv ℝ h x = 0) ∧
    (∀ x, 1 < ‖x‖ → ∀ u, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ h) x u u) := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_psi
  have hq : ContDiff ℝ ∞ (fun y : E 3 => ‖y‖ ^ 2 - 1) := (contDiff_norm_sq ℝ).sub contDiff_const
  have hh : ContDiff ℝ ∞ (fun y : E 3 => ψ (‖y‖ ^ 2 - 1)) := h1.comp hq
  have hD : ∀ x : E 3, HasFDerivAt (fun y : E 3 => ψ (‖y‖ ^ 2 - 1))
      (expNegInvGlue (‖x‖ ^ 2 - 1) • (2 • innerSL ℝ x)) x := fun x =>
    (h3 _).comp_hasFDerivAt x (hasFDerivAt_q x)
  have hle : ∀ x : E 3, ‖x‖ ≤ 1 → ‖x‖ ^ 2 - 1 ≤ 0 := fun x hx => by
    nlinarith [norm_nonneg x]
  refine ⟨_, hh, fun x hx => h2 _ (hle x hx), fun x hx => ?_, fun x hx u hu => ?_⟩
  · rw [(hD x).fderiv, expNegInvGlue.zero_of_nonpos (hle x hx), zero_smul]
  · have hpos : 0 < ‖x‖ ^ 2 - 1 := by nlinarith
    have e1 := d1 (by exact_mod_cast contDiff_infty.1 hh 3) x u
    have hfun : (fun y => fderiv ℝ (fun y : E 3 => ψ (‖y‖ ^ 2 - 1)) y u)
        = fun y => expNegInvGlue (‖y‖ ^ 2 - 1) * (2 * inner ℝ y u) := by
      funext y
      rw [(hD y).fderiv]
      simp
    rw [hfun] at e1
    have hde : HasDerivAt expNegInvGlue (deriv expNegInvGlue (‖x‖ ^ 2 - 1)) (‖x‖ ^ 2 - 1) :=
      (((expNegInvGlue.contDiff (n := 1)).differentiable (by norm_num)) _).hasDerivAt
    have hin : HasFDerivAt (fun y : E 3 => 2 * inner ℝ y u) ((2 : ℝ) • innerSL ℝ u) x := by
      have := ((innerSL ℝ u).hasFDerivAt (x := x)).const_mul (2 : ℝ)
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp [real_inner_comm]
    have e2 := (hde.comp_hasFDerivAt x (hasFDerivAt_q x)).mul hin
    have e3 := congrArg (fun T : E 3 →L[ℝ] ℝ => T u) (e1.unique e2)
    simp at e3
    have hmon : 0 ≤ deriv expNegInvGlue (‖x‖ ^ 2 - 1) := expNegInvGlue.monotone.deriv_nonneg
    have hep := expNegInvGlue.pos_of_pos hpos
    have huu : 0 < ‖u‖ := norm_pos_iff.2 hu
    have e4 : fderiv ℝ (fderiv ℝ (fun y : E 3 => ψ (‖y‖ ^ 2 - 1))) x u u
        = expNegInvGlue (‖x‖ ^ 2 - 1) * (2 * ‖u‖ ^ 2)
          + deriv expNegInvGlue (‖x‖ ^ 2 - 1) * (2 * inner ℝ x u) ^ 2 := by
      rw [e3]; ring
    rw [e4]
    have := mul_nonneg hmon (sq_nonneg (2 * inner ℝ x u))
    positivity

theorem exists_J : ∃ (J : E 3 →L[ℝ] E 4) (e : E 4) (π : E 4 →L[ℝ] E 3),
    (∀ u v, inner ℝ (J u) (J v) = inner ℝ u v) ∧ (∀ u, inner ℝ (J u) e = 0) ∧ inner ℝ e e = 1 ∧
    (∀ u, π (J u) = u) ∧ π e = 0 ∧ ∀ y, y = J (π y) + (inner ℝ e y : ℝ) • e := by
  let J : E 3 →ₗ[ℝ] E 4 :=
    { toFun := fun u => !₂[u 0, u 1, u 2, 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  let π : E 4 →ₗ[ℝ] E 3 :=
    { toFun := fun u => !₂[u 0, u 1, u 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  have hJ : ∀ u, LinearMap.toContinuousLinearMap J u = !₂[u 0, u 1, u 2, 0] := fun u => rfl
  have hπ : ∀ u, LinearMap.toContinuousLinearMap π u = !₂[u 0, u 1, u 2] := fun u => rfl
  refine ⟨LinearMap.toContinuousLinearMap J, EuclideanSpace.single 3 1,
    LinearMap.toContinuousLinearMap π, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp [hJ, PiLp.inner_apply, Fin.sum_univ_succ]
  · intro u
    simp [hJ, PiLp.inner_apply, Fin.sum_univ_succ]
  · simp
  · intro u
    rw [hJ, hπ]
    ext i; fin_cases i <;> simp
  · rw [hπ]
    ext i; fin_cases i <;> simp
  · intro y
    rw [hπ, hJ]
    ext i; fin_cases i <;> simp [PiLp.inner_apply]

theorem U_open : IsOpen {x : E 3 | 1 < ‖x‖} := isOpen_lt continuous_const continuous_norm

theorem U_conn : IsPreconnected {x : E 3 | 1 < ‖x‖} := by
  have h1 : IsPreconnected (Metric.sphere (0 : E 3) 1) :=
    isPreconnected_sphere (by
      have h : Module.rank ℝ (E 3) = 3 := by rw [← Module.finrank_eq_rank]; simp
      rw [h]; norm_num) 0 1
  have h2 := (isPreconnected_Ioi (a := (1 : ℝ))).prod h1
  have h3 := h2.image (fun p : ℝ × E 3 => p.1 • p.2) (by fun_prop)
  convert h3 using 1
  ext x
  constructor
  · intro hx
    have hx' : 1 < ‖x‖ := hx
    have h0 : ‖x‖ ≠ 0 := by positivity
    refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx', ?_⟩, ?_⟩
    · simp [norm_smul, h0]
    · simp [smul_smul, h0]
  · rintro ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
    have hr' : 1 < r := hr
    have hy' : ‖y‖ = 1 := by simpa using hy
    change 1 < ‖r • y‖
    rw [norm_smul, hy', mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact hr'

theorem U_closure {x : E 3} (hx : 1 ≤ ‖x‖) : x ∈ closure {x : E 3 | 1 < ‖x‖} := by
  have h1 : {x : E 3 | 1 < ‖x‖} = (Metric.closedBall (0 : E 3) 1)ᶜ := by ext y; simp
  rw [h1, closure_compl, interior_closedBall _ one_ne_zero]
  simpa using hx

set_option maxHeartbeats 1000000 in
theorem rigid {G : E 3 → E 4} {h : E 3 → ℝ} (hG : ContDiff ℝ 3 G) (hh : ContDiff ℝ 3 h)
    (h0 : ∀ x, ‖x‖ ≤ 1 → h x = 0) (h1 : ∀ x, ‖x‖ ≤ 1 → fderiv ℝ h x = 0)
    (hpos : ∀ x, 1 < ‖x‖ → ∀ u, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ h) x u u)
    (hm : ∀ x u v, inner ℝ (fderiv ℝ G x u) (fderiv ℝ G x v)
      = inner ℝ u v + fderiv ℝ h x u * fderiv ℝ h x v) :
    ∃ (B : E 3 →L[ℝ] E 4) (m b : E 4), (∀ u v, inner ℝ (B u) (B v) = inner ℝ u v) ∧
      (∀ u, inner ℝ m (B u) = 0) ∧ inner ℝ m m = 1 ∧ ∀ x, G x = B x + h x • m + b := by
  have sh := sym2 (hh.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))
  have pt : ∀ x : E 3, 1 < ‖x‖ → ∃ M : E 4,
      (∀ u v, fderiv ℝ (fderiv ℝ G) x u v = fderiv ℝ (fderiv ℝ h) x u v • M) ∧
      (∀ w, inner ℝ M (fderiv ℝ G x w) = fderiv ℝ h x w) ∧ inner ℝ M M = 1 := fun x hx =>
    beez (fderiv ℝ G x) (fderiv ℝ h x) _ _ (hm x) (sh x) (hpos x hx) (koszul hG hh hm x)
      (gauss hG hh hm x)
  choose! M hM1 hM2 hM3 using pt
  obtain ⟨e0, he0⟩ : ∃ e0 : E 3, e0 ≠ 0 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hdiff : ∀ x : E 3, 1 < ‖x‖ → DifferentiableAt ℝ M x := by
    intro x hx
    have a1 := (d2 hG x e0 e0).differentiableAt
    have a2 := (d2 hh x e0 e0).differentiableAt
    have a3 := (a2.inv (hpos x hx e0 he0).ne').smul a1
    refine a3.congr_of_eventuallyEq ?_
    filter_upwards [U_open.mem_nhds hx] with y hy
    have hy' : 1 < ‖y‖ := hy
    change M y = (fderiv ℝ (fderiv ℝ h) y e0 e0)⁻¹ • fderiv ℝ (fderiv ℝ G) y e0 e0
    rw [hM1 y hy', smul_smul, inv_mul_cancel₀ (hpos y hy' e0 he0).ne', one_smul]
  have hMd : ∀ x : E 3, 1 < ‖x‖ → fderiv ℝ M x = 0 := by
    intro x hx
    have key : ∀ u v w, fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x w u v
        = fderiv ℝ (fderiv ℝ h) x u v • fderiv ℝ M x w
          + fderiv ℝ (fderiv ℝ (fderiv ℝ h)) x w u v • M x := by
      intro u v w
      have b1 := d2 hG x u v
      have b2 := (d2 hh x u v).smul (hdiff x hx).hasFDerivAt
      have b3 := b2.congr_of_eventuallyEq (f₁ := fun y => fderiv ℝ (fderiv ℝ G) y u v) (by
        filter_upwards [U_open.mem_nhds hx] with y hy
        exact hM1 y hy u v)
      have b4 := congrArg (fun T : E 3 →L[ℝ] E 4 => T w) (b1.unique b3)
      simpa using b4
    ext1 w
    obtain ⟨u, hu, hwu⟩ := exists_orth (fderiv ℝ (fderiv ℝ h) x w)
    have k1 := key u u w
    have k2 := key w u u
    rw [sym3 hG x w u u, sym3 hh x w u u, k2, hwu, zero_smul, zero_add] at k1
    have k3 : fderiv ℝ (fderiv ℝ h) x u u • fderiv ℝ M x w = 0 := by
      have := congrArg (fun z => z - fderiv ℝ (fderiv ℝ (fderiv ℝ h)) x u w u • M x) k1
      simpa using this.symm
    simpa using (smul_eq_zero.1 k3).resolve_left (hpos x hx u hu).ne'
  obtain ⟨m, hmc⟩ := U_open.exists_is_const_of_fderiv_eq_zero (𝕜 := ℝ) U_conn
    (fun x hx => (hdiff x hx).differentiableWithinAt) (fun x hx => hMd x hx)
  have hmc' : ∀ x : E 3, 1 < ‖x‖ → M x = m := hmc
  obtain ⟨x0, hx0⟩ : ∃ x0 : E 3, 1 < ‖x0‖ := ⟨EuclideanSpace.single 0 2, by simp⟩
  have hB : ∀ x : E 3, 1 < ‖x‖ → ∀ u, fderiv ℝ G x u - fderiv ℝ h x u • m
      = fderiv ℝ G x0 u - fderiv ℝ h x0 u • m := by
    intro x hx u
    have hd : ∀ y : E 3, HasFDerivAt (fun y => fderiv ℝ G y u - fderiv ℝ h y u • m) _ y :=
      fun y => (d1 hG y u).sub ((d1 hh y u).smul_const m)
    refine U_open.is_const_of_fderiv_eq_zero (𝕜 := ℝ)
      (f := fun y => fderiv ℝ G y u - fderiv ℝ h y u • m) U_conn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) (fun y hy => ?_) hx hx0
    have hy' : 1 < ‖y‖ := hy
    rw [(hd y).fderiv]
    ext1 w
    simp [hM1 y hy', hmc' y hy']
  set B : E 3 →L[ℝ] E 4 := fderiv ℝ G x0 - (fderiv ℝ h x0).smulRight m with hBdef
  have hBu : ∀ u, B u = fderiv ℝ G x0 u - fderiv ℝ h x0 u • m := fun u => by simp [hBdef]
  have mm : inner ℝ m m = 1 := by rw [← hmc' x0 hx0]; exact hM3 x0 hx0
  have mG : ∀ u, inner ℝ m (fderiv ℝ G x0 u) = fderiv ℝ h x0 u := by
    rw [← hmc' x0 hx0]; exact hM2 x0 hx0
  have Gm : ∀ u, inner ℝ (fderiv ℝ G x0 u) m = fderiv ℝ h x0 u := fun u => by
    rw [real_inner_comm]; exact mG u
  have BB : ∀ u v, inner ℝ (B u) (B v) = inner ℝ u v := by
    intro u v
    rw [hBu, hBu, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, mm, mG, Gm, hm]
    ring
  have mB : ∀ u, inner ℝ m (B u) = 0 := by
    intro u
    rw [hBu, inner_sub_right, real_inner_smul_right, mm, mG]; ring
  have dG : ∀ x, HasFDerivAt G (fderiv ℝ G x) x := fun x =>
    (hG.differentiable (by norm_num) x).hasFDerivAt
  have dh : ∀ x, HasFDerivAt h (fderiv ℝ h x) x := fun x =>
    (hh.differentiable (by norm_num) x).hasFDerivAt
  obtain ⟨b, hb⟩ : ∃ b, ∀ x ∈ {x : E 3 | 1 < ‖x‖}, G x - (B x + h x • m) = b := by
    have hd : ∀ y : E 3, HasFDerivAt (fun y => G y - (B y + h y • m)) _ y :=
      fun y => (dG y).sub (B.hasFDerivAt.add ((dh y).smul_const m))
    refine U_open.exists_is_const_of_fderiv_eq_zero (𝕜 := ℝ) U_conn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
    rw [(hd y).fderiv]
    ext1 w
    have := hB y hy w
    rw [← hBu w] at this
    simp [← this]
  have hout : ∀ x : E 3, 1 ≤ ‖x‖ → G x = B x + h x • m + b := by
    have hcl : IsClosed {x : E 3 | G x = B x + h x • m + b} := by
      have c1 := hG.continuous
      have c2 := hh.continuous
      exact isClosed_eq c1 (by fun_prop)
    intro x hx
    refine closure_minimal (fun y hy => ?_) hcl (U_closure hx)
    have := hb y hy
    change G y = B y + h y • m + b
    rw [← this]; abel
  refine ⟨B, m, b, BB, mB, mm, fun x => ?_⟩
  rcases le_or_gt 1 ‖x‖ with hx | hx
  · exact hout x hx
  rw [h0 x hx.le, zero_smul, add_zero]
  obtain ⟨p, hp, hxp⟩ : ∃ p : E 3, ‖p‖ = 1 ∧ x = ‖x‖ • p := by
    by_cases hx0 : x = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [hx0]⟩
    · have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
      exact ⟨‖x‖⁻¹ • x, by simp [norm_smul, this], by simp [smul_smul, this]⟩
  set r := ‖x‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg x
  have hlip : ∀ y ∈ Metric.closedBall (0 : E 3) 1, ‖G x - G y‖ ≤ 1 * ‖x - y‖ := by
    intro y hy
    refine (convex_closedBall (0 : E 3) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => (dG z).differentiableAt) (fun z hz => ?_) hy (by simpa using hx.le)
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    have := hm z u u
    rw [h1 z hz', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    simp at this
    rw [one_mul, this]
  have q1 := hlip p (by simp [hp])
  have q2 := hlip (-p) (by simp [hp])
  have g1 := hout p hp.ge
  have g2 := hout (-p) (by simp [hp])
  rw [h0 p hp.le, zero_smul, add_zero] at g1
  rw [h0 (-p) (by simp [hp]), zero_smul, add_zero, map_neg] at g2
  have n1 : ‖x - p‖ = 1 - r := by
    have : x - p = (r - 1) • p := by rw [sub_smul, one_smul, ← hxp]
    rw [this, norm_smul, hp, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
  have n2 : ‖x - -p‖ = 1 + r := by
    have : x - -p = (r + 1) • p := by rw [add_smul, one_smul, ← hxp]; abel
    rw [this, norm_smul, hp, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; ring
  rw [n1, g1, one_mul] at q1
  rw [n2, g2, one_mul] at q2
  set z := G x - b with hz
  have z1 : G x - (B p + b) = z - B p := by rw [hz]; abel
  have z2 : G x - (-B p + b) = z + B p := by rw [hz]; abel
  clear_value z
  rw [z1] at q1
  rw [z2] at q2
  have hBp : inner ℝ (B p) (B p) = 1 := by rw [BB, real_inner_self_eq_norm_sq, hp]; norm_num
  have s1 : ‖z - B p‖ ^ 2 = inner ℝ z z - 2 * inner ℝ z (B p) + 1 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hBp]
  have s2 : ‖z + B p‖ ^ 2 = inner ℝ z z + 2 * inner ℝ z (B p) + 1 := by
    rw [norm_add_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hBp]
  have t1 : ‖z - B p‖ ^ 2 ≤ (1 - r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) q1 2
  have t2 : ‖z + B p‖ ^ 2 ≤ (1 + r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) q2 2
  have s3 : ‖z - r • B p‖ ^ 2 = inner ℝ z z - 2 * r * inner ℝ z (B p) + r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      hBp, real_inner_comm z (B p)]
    ring
  have s4 : ‖z - r • B p‖ ^ 2 ≤ 0 := by
    rw [s3]
    rw [s1] at t1
    rw [s2] at t2
    have u1 := mul_le_mul_of_nonneg_left t1 (by linarith : 0 ≤ 1 + r)
    have u2 := mul_le_mul_of_nonneg_left t2 (by linarith : 0 ≤ 1 - r)
    linarith
  have s5 : z - r • B p = 0 := by
    have : ‖z - r • B p‖ = 0 := 
      (pow_eq_zero_iff two_ne_zero).1 (le_antisymm s4 (sq_nonneg _))
    exact norm_eq_zero.1 this
  have s6 : B x = r • B p := by conv_lhs => rw [hxp, map_smul]
  rw [s6, ← sub_eq_zero.1 s5, hz]; abel

theorem cont_smul (r : ℝ) {q : ℝ → E 4} (hq : Continuous q) : Continuous fun t => r • q t :=
  (continuous_const_smul r).comp hq

theorem rigid' {G : E 3 → E 4} {h : E 3 → ℝ} (hG : ContDiff ℝ 3 G) (hh : ContDiff ℝ 3 h)
    (h0 : ∀ x, ‖x‖ ≤ 1 → h x = 0) (h1 : ∀ x, ‖x‖ ≤ 1 → fderiv ℝ h x = 0)
    (hpos : ∀ x, 1 < ‖x‖ → ∀ u, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ h) x u u)
    (hm : ∀ x u v, inner ℝ (fderiv ℝ G x u) (fderiv ℝ G x v)
      = inner ℝ u v + fderiv ℝ h x u * fderiv ℝ h x v)
    (J : E 3 →L[ℝ] E 4) (e : E 4) (π : E 4 →L[ℝ] E 3)
    (JJ : ∀ u v, inner ℝ (J u) (J v) = inner ℝ u v) (Je : ∀ u, inner ℝ (J u) e = 0)
    (ee : inner ℝ e e = 1) (πJ : ∀ u, π (J u) = u) (πe : π e = 0)
    (dec : ∀ y, y = J (π y) + (inner ℝ e y : ℝ) • e) :
    ∃ (L : E 4 ≃ₗᵢ[ℝ] E 4) (b : E 4), ∀ x, G x = L (J x + h x • e) + b := by
  obtain ⟨B, m, b, BB, mB, mm, hx⟩ := rigid hG hh h0 h1 hpos hm
  have Bm : ∀ u, inner ℝ (B u) m = 0 := fun u => by rw [real_inner_comm]; exact mB u
  have eJ : ∀ u, inner ℝ e (J u) = 0 := fun u => by rw [real_inner_comm]; exact Je u
  let Λ : E 4 →L[ℝ] E 4 := B.comp π + (innerSL ℝ e).smulRight m
  have hΛ : ∀ y, Λ y = B (π y) + (inner ℝ e y : ℝ) • m := fun y => by simp [Λ]
  have hin : ∀ y z, inner ℝ (Λ y) (Λ z) = inner ℝ y z := by
    intro y z
    have e1 : inner ℝ y z = inner ℝ (π y) (π z) + inner ℝ e y * inner ℝ e z := by
      conv_lhs => rw [dec y, dec z]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, JJ,
        Je, eJ, ee]
      ring
    rw [e1, hΛ, hΛ]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, BB,
      Bm, mB, mm]
    ring
  let Li : E 4 →ₗᵢ[ℝ] E 4 := LinearMap.isometryOfInner (Λ : E 4 →ₗ[ℝ] E 4) hin
  refine ⟨Li.toLinearIsometryEquiv rfl, b, fun x => ?_⟩
  have : (Li.toLinearIsometryEquiv rfl) (J x + h x • e) = Λ (J x + h x • e) := rfl
  rw [this, hΛ, hx x, map_add, map_smul, πJ, πe, inner_add_right, real_inner_smul_right, eJ, ee]
  simp

noncomputable def ip : E 3 →L[ℝ] E 3 →L[ℝ] ℝ :=
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E 3)).toContinuousLinearMap

theorem ip_apply (u v : E 3) : ip u v = inner ℝ u v := rfl

noncomputable def gg (h : E 3 → ℝ) (hh : ContDiff ℝ ∞ h) : Metric 3 where
  form := fun x => ip + (fderiv ℝ h x).smulRight (fderiv ℝ h x)
  smooth := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
    exact contDiff_const.add (h1.smulRight h1)
  symm := fun x u v => by
    change inner ℝ u v + fderiv ℝ h x u * fderiv ℝ h x v
      = inner ℝ v u + fderiv ℝ h x v * fderiv ℝ h x u
    rw [real_inner_comm, mul_comm]
  pos := fun x u hu => by
    have h1 : 0 < inner ℝ u u := real_inner_self_pos.2 hu
    have h2 := mul_self_nonneg (fderiv ℝ h x u)
    change 0 < inner ℝ u u + fderiv ℝ h x u * fderiv ℝ h x u
    linarith

theorem gg_form (h : E 3 → ℝ) (hh : ContDiff ℝ ∞ h) (x u v : E 3) :
    (gg h hh).form x u v = inner ℝ u v + fderiv ℝ h x u * fderiv ℝ h x v := rfl

set_option maxHeartbeats 1000000 in
theorem key : ∃ (g : Metric 3) (f : E 3 → E 4),
      IsIsometricImmersion ⊤ g f ∧ Topology.IsClosedEmbedding f ∧
      (∀ k : ℕ∞, 3 ≤ k → InfinitesimallyFlexible k f ∧ ¬ LocallyFlexible k g f) ∧
      (∀ G : E 3 → E 4, IsIsometricImmersion 3 g G →
        ∃ A : E 4 ≃ᵢ E 4, ∀ x, G x = A (f x)) := by
  obtain ⟨h, hh, h0, h1, hpos⟩ := exists_h
  obtain ⟨J, e, π, JJ, Je, ee, πJ, πe, dec⟩ := exists_J
  have eJ : ∀ u, inner ℝ e (J u) = 0 := fun u => by rw [real_inner_comm]; exact Je u
  have hh3 : ContDiff ℝ 3 h := by exact_mod_cast contDiff_infty.1 hh 3
  have hf : ContDiff ℝ ∞ (fun x => J x + h x • e) := J.contDiff.add (hh.smul contDiff_const)
  have df : ∀ x u, fderiv ℝ (fun x => J x + h x • e) x u = J u + fderiv ℝ h x u • e := by
    intro x u
    have a1 := J.hasFDerivAt.add
      (((hh3.differentiable (by norm_num)) x).hasFDerivAt.smul_const e)
    have a2 : fderiv ℝ (fun x => J x + h x • e) x = _ := a1.fderiv
    rw [a2]; simp
  have rig : ∀ G : E 3 → E 4, IsIsometricImmersion 3 (gg h hh) G →
      ∃ (L : E 4 ≃ₗᵢ[ℝ] E 4) (b : E 4), ∀ x, G x = L (J x + h x • e) + b := fun G hG =>
    rigid' (by exact_mod_cast hG.1) hh3 h0 h1 hpos (fun x u v => (hG.2 x u v).trans (gg_form h hh x u v))
      J e π JJ Je ee πJ πe dec
  refine ⟨gg h hh, fun x => J x + h x • e, ⟨hf, ?_⟩, ?_, ?_, ?_⟩
  · intro x u v
    rw [df, df, gg_form]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, JJ,
        Je, eJ, ee]
    ring
  · refine Function.LeftInverse.isClosedEmbedding (f := π) (fun x => ?_) π.continuous hf.continuous
    simp [πJ, πe]
  · intro k hk
    constructor
    · have hφ : ContDiff ℝ ∞ (fun x : E 3 => expNegInvGlue (1 - ‖x‖ ^ 2)) :=
        expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
      have dv : ∀ x u, fderiv ℝ (fun x : E 3 => expNegInvGlue (1 - ‖x‖ ^ 2) • e) x u
          = fderiv ℝ (fun x : E 3 => expNegInvGlue (1 - ‖x‖ ^ 2)) x u • e := by
        intro x u
        have a1 := (((hφ.differentiable (by simp)) x).hasFDerivAt.smul_const e).fderiv
        rw [a1]; simp
      have hz : ∀ x u w, fderiv ℝ h x u
          * fderiv ℝ (fun x : E 3 => expNegInvGlue (1 - ‖x‖ ^ 2)) x w = 0 := by
        intro x u w
        rcases le_or_gt ‖x‖ 1 with hx | hx
        · rw [h1 x hx]; simp
        · have : (fun x : E 3 => expNegInvGlue (1 - ‖x‖ ^ 2)) =ᶠ[nhds x] fun _ => 0 := by
            filter_upwards [U_open.mem_nhds hx] with y hy
            have hy' : 1 < ‖y‖ := hy
            exact expNegInvGlue.zero_of_nonpos (by nlinarith)
          rw [this.fderiv_eq]; simp
      refine ⟨fun x => expNegInvGlue (1 - ‖x‖ ^ 2) • e,
        (hφ.smul contDiff_const).of_le (by exact_mod_cast le_top), ?_, ?_⟩
      · intro x u w
        rw [df, df, dv, dv]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          Je, eJ, ee]
        linear_combination hz x u w + hz x w u
      · rintro ⟨S, b, -, hS⟩
        have p1 : ‖(EuclideanSpace.single 0 1 : E 3)‖ = 1 := by simp
        have s0 := hS 0
        have s1 := hS (EuclideanSpace.single 0 1)
        have s2 := hS (-EuclideanSpace.single 0 1)
        simp only [norm_neg, p1, h0 _ p1.le, h0 _ ((norm_neg _).trans p1).le, map_neg, zero_smul,
          add_zero] at s1 s2
        have h00 : h 0 = 0 := h0 0 (by simp)
        simp only [h00, norm_zero, map_zero, zero_smul, add_zero, zero_add] at s0
        have ez : expNegInvGlue (1 - 1 ^ 2) = 0 := expNegInvGlue.zero_of_nonpos (by norm_num)
        rw [ez, zero_smul] at s1 s2
        have s3 : (2 : ℝ) • b = 0 := by
          have : (2 : ℝ) • b = (S (J (EuclideanSpace.single 0 1)) + b)
            + (-S (J (EuclideanSpace.single 0 1)) + b) := by module
          rw [this, ← s1, ← s2, add_zero]
        have s4 : b = 0 := (smul_eq_zero.1 s3).resolve_left (by norm_num)
        rw [s4] at s0
        rcases smul_eq_zero.1 s0 with h5 | h5
        · exact (expNegInvGlue.pos_of_pos (by norm_num)).ne' h5
        · rw [h5] at ee; simp at ee
    · rintro ⟨c, -, hc, hcont, hno⟩
      apply hno
      have hc3 : ∀ t, IsIsometricImmersion 3 (gg h hh) (c t) := fun t =>
        ⟨(hc t).1.of_le (by exact_mod_cast hk), (hc t).2⟩
      choose L b hL using fun t => rig (c t) (hc3 t)
      have hb : ∀ t, b t = c t 0 := fun t => by rw [hL, h0 0 (by simp)]; simp
      have cb : Continuous b := by
        have : b = fun t => c t 0 := funext hb
        rw [this]; exact hcont 0
      have cJ : ∀ z, Continuous fun t => L t (J z) := by
        intro z
        have hz : 0 < ‖z‖ + 1 := by positivity
        have hn : ‖(‖z‖ + 1)⁻¹ • z‖ ≤ 1 := by
          rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hz, inv_mul_le_iff₀ hz]; linarith
        have : (fun t => L t (J z)) = fun t => (‖z‖ + 1) • (c t ((‖z‖ + 1)⁻¹ • z) - b t) := by
          funext t
          rw [hL, h0 _ hn, zero_smul, add_zero, add_sub_cancel_right, map_smul, map_smul, smul_smul,
            mul_inv_cancel₀ hz.ne', one_smul]
        rw [this]
        have q : Continuous fun t => c t ((‖z‖ + 1)⁻¹ • z) - b t := (hcont _).sub cb
        exact cont_smul _ q
      obtain ⟨p, hp⟩ : ∃ p, h p ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have hz : h = fun _ => 0 := funext hcon
        have := hpos (EuclideanSpace.single 0 2) (by simp) (EuclideanSpace.single 0 1) (by simp)
        rw [hz] at this
        simp at this
      have ce : Continuous fun t => L t e := by
        have : (fun t => L t e) = fun t => (h p)⁻¹ • (c t p - b t - L t (J p)) := by
          funext t
          rw [hL, map_add, map_smul, add_sub_cancel_right, add_sub_cancel_left, smul_smul,
            inv_mul_cancel₀ hp, one_smul]
        rw [this]
        have q : Continuous fun t => c t p - b t - L t (J p) := ((hcont _).sub cb).sub (cJ p)
        exact cont_smul _ q
      refine ⟨fun t => (L t).toIsometryEquiv.trans (IsometryEquiv.addRight (b t)), fun y => ?_,
        fun t x => hL t x⟩
      have q0 : ∀ t, L t (J (π y)) + (inner ℝ e y : ℝ) • L t e = L t y := by
        intro t
        rw [← map_smul, ← map_add, ← dec y]
      have q1 : Continuous fun t => (inner ℝ e y : ℝ) • L t e := cont_smul _ ce
      have q2 : Continuous fun t => L t (J (π y)) + (inner ℝ e y : ℝ) • L t e + b t :=
        ((cJ _).add q1).add cb
      refine q2.congr fun t => ?_
      change _ = L t y + b t
      rw [q0]
  · intro G hG
    obtain ⟨L, b, hL⟩ := rig G hG
    exact ⟨L.toIsometryEquiv.trans (IsometryEquiv.addRight b), hL⟩

end OMA.P_mo_380878_c2

theorem OMA.solution : type_of% @OMA.S_mo_380878_c2.main := by
  exact OMA.P_mo_380878_c2.key
