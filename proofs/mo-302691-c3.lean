import OMAStatements.S_mo_302691_c3

/-!
Proof of `OMA.S_mo_302691_c3.main`.

Section 1 adapts the projection-halving exponential obstruction lemmas from
`mo-302691-c2` so that they apply to any projection `p` and any continuous
tracial linear functional. Section 2 constructs and proves continuity and
multiplicativity of the Fuglede-Kadison determinant via the resolvent integral
representation of `CFC.log` and Fubini on compact rectangles, and builds a
continuous complex-valued multiplicative map attaining `-1`. Section 3 builds
spectral projections in `M` via `CFC` and `VonNeumannAlgebra.IsStarProjection.mem_iff`
and proves step-function approximation of self-adjoint elements. Section 4
shows that dyadic unitaries lie in `commutator Mˣ` by repeated projection
halving, establishing commutator density in the unitary group, unitary collapse
for continuous multiplicative maps, and positive-real rigidity. Section 5 proves
that every complex-differentiable multiplicative map on `Mˣ` is identically `1`.
-/

namespace OMA.P_mo_302691_c3

open OMA.S_mo_302691_c3
open NormedSpace Filter Topology MeasureTheory
open scoped ComplexOrder NNReal InnerProductSpace

/-! Section 0: Algebraic and order helpers -/

private lemma starOrderedRingSubalgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) :
    StarOrderedRing M.toStarSubalgebra :=
  StarOrderedRing.of_le_iff fun x y => by
    change (x : H →L[ℂ] H) ≤ (y : H →L[ℂ] H) ↔ _
    constructor
    · intro h
      have hpos := sub_nonneg.mpr h
      have hmem : CFC.sqrt (y.val - x.val) ∈ M.toStarSubalgebra := by
        rw [CFC.sqrt_eq_real_sqrt _ hpos]
        exact cfcₙ_mem (𝕜' := ℂ) Real.sqrt (M.toStarSubalgebra.sub_mem y.property x.property)
      refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
      change y.val = x.val + star (CFC.sqrt (y.val - x.val)) * CFC.sqrt (y.val - x.val)
      rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hpos, add_sub_cancel]
    · rintro ⟨z, rfl⟩
      exact le_add_of_nonneg_right (star_mul_self_nonneg z.val)

private noncomputable def normedAlgebraRat {E : Type*} [CStarAlgebra E] : NormedAlgebra ℚ E :=
  { Algebra.compHom E (algebraMap ℚ ℂ) with
    norm_smul_le := fun q x => by
      change ‖(algebraMap ℚ ℂ q) • x‖ ≤ ‖q‖ * ‖x‖
      rw [norm_smul, show algebraMap ℚ ℂ q = (q : ℂ) from rfl, Complex.norm_ratCast,
        ← Real.norm_eq_abs, Rat.norm_cast_real] }

/-! Section 1: Projection-halving exponential obstruction (adapted from mo-302691-c2) -/

private lemma exp_smul_proj_eq_one {E : Type*} [CStarAlgebra E] (p : E) (hp : IsStarProjection p)
    (z : ℂ) (hz : Complex.exp z = 1) : NormedSpace.exp (z • p) = 1 := by
  rw [Complex.exp_eq_exp_ℂ] at hz
  have hs := ((hasSum_nat_add_iff' 1).mpr
    (exp_series_hasSum_exp' (𝕂 := ℂ) z)).smul_const p
  have ha := (hasSum_nat_add_iff' 1).mpr
    (exp_series_hasSum_exp' (𝕂 := ℂ) (z • p))
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_mul, hz, sub_self, zero_smul, smul_eq_mul] at hs
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_mul, one_smul, smul_pow, hp.isIdempotentElem.pow_succ_eq, smul_smul] at ha
  exact sub_eq_zero.mp (ha.unique hs)

private lemma trace_proj_int {E : Type*} [CStarAlgebra E]
    (τ : E →L[ℂ] ℂ) (D : Eˣ →* ℂ)
    (law : ∀ (x : E) (u : Eˣ), (u : E) = NormedSpace.exp x → D u = Complex.exp (τ x))
    (p : E) (hp : IsStarProjection p) : ∃ n : ℤ, τ p = n := by
  let z : ℂ := 2 * Real.pi * Complex.I
  have hz : z ≠ 0 := by
    unfold z
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have h := law (z • p) 1 (exp_smul_proj_eq_one p hp z Complex.exp_two_pi_mul_I).symm
  rw [map_one, map_smul, smul_eq_mul] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h.symm
  exact ⟨n, mul_left_cancel₀ hz (hn.trans (mul_comm (n : ℂ) z))⟩

private lemma trace_proj_eq_zero {E : Type*} [CStarAlgebra E]
    (splitProj : ∀ p : E, IsStarProjection p → ∃ q r v : E,
      IsStarProjection q ∧ IsStarProjection r ∧ q * r = 0 ∧
      q + r = p ∧ star v * v = q ∧ v * star v = r)
    (τ : E →L[ℂ] ℂ) (cyclic : ∀ a b, τ (a * b) = τ (b * a))
    (D : Eˣ →* ℂ)
    (law : ∀ (x : E) (u : Eˣ), (u : E) = NormedSpace.exp x → D u = Complex.exp (τ x))
    (p : E) (hp : IsStarProjection p) : τ p = 0 := by
  have vanish : ∀ (k : ℕ) (p : E) (n : ℤ), IsStarProjection p →
      τ p = n → n.natAbs = k → τ p = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p n hp hn hk
      by_cases h : n = 0
      · simp [hn, h]
      obtain ⟨q, r, v, hq, _, _, e, ev, ew⟩ := splitProj p hp
      have eq : τ p = 2 * τ q := by
        rw [← e, map_add, ← ev, ← ew, cyclic v (star v), two_mul]
      obtain ⟨m, hm⟩ := trace_proj_int τ D law q hq
      have nm : n = 2 * m := by
        rw [hn, hm] at eq
        exact_mod_cast eq
      have lt : m.natAbs < k := by
        rw [← hk, nm, Int.natAbs_mul]
        change m.natAbs < 2 * m.natAbs
        omega
      rw [eq, ih _ lt q m hq hm rfl, mul_zero]
  obtain ⟨n, hn⟩ := trace_proj_int τ D law p hp
  exact vanish _ p n hp hn rfl

/-! Section 2: Fuglede-Kadison determinant continuity, multiplicativity, complex map -/

private lemma expUnit_def {E : Type*} [CStarAlgebra E] (x : E) :
    IsUnit (NormedSpace.exp x) := by
  letI := normedAlgebraRat (E := E)
  exact ⟨⟨NormedSpace.exp x, NormedSpace.exp (-x),
    by rw [← NormedSpace.exp_add_of_commute (Commute.neg_right rfl), add_neg_cancel,
        NormedSpace.exp_zero],
    by rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
        NormedSpace.exp_zero]⟩, rfl⟩

private lemma isStrictlyPositive_add_smul_one {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {h : E} (hh : IsStrictlyPositive h) {s : ℝ} (hs : 0 ≤ s) :
    IsStrictlyPositive (h + s • (1 : E)) :=
  hh.add_nonneg (smul_nonneg hs zero_le_one)

private lemma ringInverse_add_smul_eq_cfc {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {h : E} (hh : IsStrictlyPositive h) {s : ℝ} (hs : 0 ≤ s) :
    Ring.inverse (h + s • (1 : E)) = cfc (fun x : ℝ => (x + s)⁻¹) h := by
  have hpos : ∀ x ∈ spectrum ℝ h, 0 < x := fun x hx => hh.spectrum_pos hx
  have hne : ∀ x ∈ spectrum ℝ h, x + s ≠ 0 := fun x hx => by
    have := hpos x hx; linarith
  have hc : ContinuousOn (fun x : ℝ => (x + s)⁻¹) (spectrum ℝ h) :=
    ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) hne
  have hadd : h + s • (1 : E) = cfc (fun x : ℝ => x + s) h := by
    rw [show (fun x : ℝ => x + s) = fun x => id x + s from rfl,
      cfc_add (R := ℝ) (f := id) (g := fun _ => s) (a := h) continuousOn_id continuousOn_const,
      cfc_id ℝ h hh.isSelfAdjoint, cfc_const s h hh.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  have hmul : cfc (fun x : ℝ => (x + s)⁻¹) h * (h + s • (1 : E)) = 1 := by
    rw [hadd, ← cfc_mul (R := ℝ) (f := fun x : ℝ => (x + s)⁻¹) (g := fun x : ℝ => x + s) (a := h)
      hc (continuousOn_id.add continuousOn_const)]
    have hcongr : cfc (fun x : ℝ => (x + s)⁻¹ * (x + s)) h = cfc (fun _ : ℝ => (1 : ℝ)) h :=
      cfc_congr fun x hx => inv_mul_cancel₀ (hne x hx)
    rw [hcongr, cfc_const 1 h hh.isSelfAdjoint, map_one]
  have hmul' : (h + s • (1 : E)) * cfc (fun x : ℝ => (x + s)⁻¹) h = 1 := by
    rw [hadd, ← cfc_mul (R := ℝ) (f := fun x : ℝ => x + s) (g := fun x : ℝ => (x + s)⁻¹) (a := h)
      (continuousOn_id.add continuousOn_const) hc]
    have hcongr : cfc (fun x : ℝ => (x + s) * (x + s)⁻¹) h = cfc (fun _ : ℝ => (1 : ℝ)) h :=
      cfc_congr fun x hx => mul_inv_cancel₀ (hne x hx)
    rw [hcongr, cfc_const 1 h hh.isSelfAdjoint, map_one]
  let u : Eˣ := ⟨h + s • (1 : E), cfc (fun x : ℝ => (x + s)⁻¹) h, hmul', hmul⟩
  exact Ring.inverse_unit u

private lemma norm_ringInverse_add_smul_le {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {h : E} (hh : IsStrictlyPositive h) {N : ℝ} (hN : 0 < N) :
    ‖Ring.inverse (h + N • (1 : E))‖ ≤ N⁻¹ := by
  rw [ringInverse_add_smul_eq_cfc hh hN.le]
  refine norm_cfc_le (inv_nonneg.mpr hN.le) fun x hx => ?_
  have hxpos : 0 < x := hh.spectrum_pos hx
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
  exact inv_anti₀ hN (by linarith)

private lemma log_integral_eq_sub_cfc {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {h : E} (hh : IsStrictlyPositive h) {N : ℝ} (hN : 0 ≤ N) :
    (∫ s in (0 : ℝ)..N, ((1 + s)⁻¹ • (1 : E) - Ring.inverse (h + s • (1 : E)))) =
      CFC.log h - cfc (fun x : ℝ => Real.log ((x + N) / (1 + N))) h := by
  let S := spectrum ℝ h
  have hpos : ∀ x : S, 0 < (x : ℝ) := fun x => hh.spectrum_pos x.2
  have hne : ∀ (s : ℝ), 0 ≤ s → ∀ x : S, (x : ℝ) + s ≠ 0 := fun s hs x => by
    have := hpos x; linarith
  let g : ℝ → C(S, ℝ) := fun s =>
    ⟨fun x => (1 + max s 0)⁻¹ - ((x : ℝ) + max s 0)⁻¹,
      Continuous.sub continuous_const
        ((continuous_subtype_val.add continuous_const).inv₀ fun x =>
          hne (max s 0) (le_max_right s 0) x)⟩
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro s₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    by_cases hS : Nonempty S
    · have hcomp : IsCompact (spectrum ℝ h) := spectrum.isCompact h
      obtain ⟨m, hmS, hm_min⟩ := hcomp.exists_isMinOn (Set.nonempty_coe_sort.mp hS) continuousOn_id
      have hm_pos : 0 < m := hh.spectrum_pos hmS
      let c := min 1 m
      have hc_pos : 0 < c := lt_min zero_lt_one hm_pos
      refine ⟨ε * c ^ 2 / 2, by positivity, fun s hs => ?_⟩
      rw [dist_eq_norm] at hs ⊢
      refine (ContinuousMap.norm_lt_iff _ hε).mpr fun x => ?_
      change |(1 + max s 0)⁻¹ - ((x : ℝ) + max s 0)⁻¹ -
        ((1 + max s₀ 0)⁻¹ - ((x : ℝ) + max s₀ 0)⁻¹)| < ε
      have hmax : |max s 0 - max s₀ 0| ≤ |s - s₀| := by
        rcases le_total s 0 with h1 | h1 <;> rcases le_total s₀ 0 with h2 | h2
        · simp [max_eq_right h1, max_eq_right h2]
        · rw [max_eq_right h1, max_eq_left h2, zero_sub, abs_neg, abs_of_nonneg h2]
          rw [abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1]
          rw [abs_of_nonneg (by linarith)]; linarith
        · simp [max_eq_left h1, max_eq_left h2]
      have hmx : m ≤ (x : ℝ) := hm_min x.2
      have ha1 : c ≤ 1 + max s 0 := le_trans (min_le_left 1 m) (by linarith [le_max_right s 0])
      have ha2 : c ≤ 1 + max s₀ 0 := le_trans (min_le_left 1 m) (by linarith [le_max_right s₀ 0])
      have hb1 : c ≤ (x : ℝ) + max s 0 := le_trans (min_le_right 1 m) (by linarith [le_max_right s 0])
      have hb2 : c ≤ (x : ℝ) + max s₀ 0 := le_trans (min_le_right 1 m) (by linarith [le_max_right s₀ 0])
      have hd1 : |(1 + max s 0)⁻¹ - (1 + max s₀ 0)⁻¹| ≤ |s - s₀| / c ^ 2 := by
        have hden : 0 < (1 + max s 0) * (1 + max s₀ 0) := mul_pos (by linarith) (by linarith)
        rw [inv_sub_inv (by linarith) (by linarith), abs_div, abs_of_pos hden]
        have hnum : |1 + max s₀ 0 - (1 + max s 0)| = |max s 0 - max s₀ 0| := by
          rw [show 1 + max s₀ 0 - (1 + max s 0) = -(max s 0 - max s₀ 0) by ring, abs_neg]
        rw [hnum]
        refine div_le_div₀ (abs_nonneg _) hmax (by positivity) ?_
        nlinarith
      have hd2 : |((x : ℝ) + max s 0)⁻¹ - ((x : ℝ) + max s₀ 0)⁻¹| ≤ |s - s₀| / c ^ 2 := by
        have hden : 0 < ((x : ℝ) + max s 0) * ((x : ℝ) + max s₀ 0) :=
          mul_pos (by linarith) (by linarith)
        rw [inv_sub_inv (by linarith) (by linarith), abs_div, abs_of_pos hden]
        have hnum : |(x : ℝ) + max s₀ 0 - ((x : ℝ) + max s 0)| = |max s 0 - max s₀ 0| := by
          rw [show (x : ℝ) + max s₀ 0 - ((x : ℝ) + max s 0) = -(max s 0 - max s₀ 0) by ring, abs_neg]
        rw [hnum]
        refine div_le_div₀ (abs_nonneg _) hmax (by positivity) ?_
        nlinarith
      have htri : |(1 + max s 0)⁻¹ - ((x : ℝ) + max s 0)⁻¹ -
          ((1 + max s₀ 0)⁻¹ - ((x : ℝ) + max s₀ 0)⁻¹)| ≤
          |(1 + max s 0)⁻¹ - (1 + max s₀ 0)⁻¹| +
          |((x : ℝ) + max s 0)⁻¹ - ((x : ℝ) + max s₀ 0)⁻¹| := by
        have : (1 + max s 0)⁻¹ - ((x : ℝ) + max s 0)⁻¹ -
            ((1 + max s₀ 0)⁻¹ - ((x : ℝ) + max s₀ 0)⁻¹) =
            ((1 + max s 0)⁻¹ - (1 + max s₀ 0)⁻¹) -
            (((x : ℝ) + max s 0)⁻¹ - ((x : ℝ) + max s₀ 0)⁻¹) := by ring
        rw [this]
        exact abs_sub _ _
      have hs' : |s - s₀| < ε * c ^ 2 / 2 := hs
      have : |s - s₀| / c ^ 2 < ε / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      linarith
    · refine ⟨1, zero_lt_one, fun s _ => ?_⟩
      rw [dist_eq_norm]
      refine (ContinuousMap.norm_lt_iff _ hε).mpr fun x => (hS ⟨x⟩).elim
  let F : C(S, ℝ) :=
    ⟨fun x => Real.log (x : ℝ) - Real.log (((x : ℝ) + N) / (1 + N)),
      Continuous.sub
        (continuous_subtype_val.log fun x => (hpos x).ne')
        (((continuous_subtype_val.add continuous_const).div_const (1 + N)).log fun x =>
          div_ne_zero (hne N hN x) (by linarith))⟩
  have hint_g : IntervalIntegrable g volume 0 N := hg_cont.intervalIntegrable 0 N
  have hIg : (∫ s in (0 : ℝ)..N, g s) = F := by
    ext x
    let ev : C(S, ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun f => f x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1 (fun f => by simpa [one_mul] using ContinuousMap.norm_coe_le_norm f x)
    have hev := ev.intervalIntegral_comp_comm hint_g
    change ev (∫ s in (0 : ℝ)..N, g s) = F x
    rw [← hev]
    have hcongr : Set.EqOn (fun s => ev (g s)) (fun s => (1 + s)⁻¹ - ((x : ℝ) + s)⁻¹)
        (Set.uIcc 0 N) := by
      intro s hs
      rw [Set.uIcc_of_le hN] at hs
      change (1 + max s 0)⁻¹ - ((x : ℝ) + max s 0)⁻¹ = (1 + s)⁻¹ - ((x : ℝ) + s)⁻¹
      rw [max_eq_left hs.1]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ s ∈ Set.uIcc 0 N,
        HasDerivAt (fun t : ℝ => Real.log (1 + t) - Real.log ((x : ℝ) + t))
          ((1 + s)⁻¹ - ((x : ℝ) + s)⁻¹) s := by
      intro s hs
      rw [Set.uIcc_of_le hN] at hs
      have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 + s)⁻¹) s := by
        simpa using ((hasDerivAt_id s).const_add 1).log (by dsimp; linarith [hs.1])
      have h2 : HasDerivAt (fun t : ℝ => Real.log ((x : ℝ) + t)) (((x : ℝ) + s)⁻¹) s := by
        simpa using ((hasDerivAt_id s).const_add (x : ℝ)).log (by dsimp; exact hne s hs.1 x)
      exact h1.sub h2
    have hcont_ev : ContinuousOn (fun s : ℝ => (1 + s)⁻¹ - ((x : ℝ) + s)⁻¹) (Set.uIcc 0 N) := by
      refine ContinuousOn.sub ?_ ?_
      · exact (continuousOn_const.add continuousOn_id).inv₀ fun s hs => by
          rw [Set.uIcc_of_le hN] at hs; dsimp; linarith [hs.1]
      · exact (continuousOn_const.add continuousOn_id).inv₀ fun s hs => by
          rw [Set.uIcc_of_le hN] at hs; dsimp; exact hne s hs.1 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_ev.intervalIntegrable)]
    change (Real.log (1 + N) - Real.log ((x : ℝ) + N)) - (Real.log (1 + 0) - Real.log ((x : ℝ) + 0)) =
      Real.log (x : ℝ) - Real.log (((x : ℝ) + N) / (1 + N))
    rw [add_zero, add_zero, Real.log_one, Real.log_div (hne N hN x) (by linarith)]
    ring
  let Φ : C(S, ℝ) →L[ℝ] E := cfcL (R := ℝ) (a := h) hh.isSelfAdjoint
  have hΦ := Φ.intervalIntegral_comp_comm hint_g
  rw [hIg] at hΦ
  have hLHS : Set.EqOn (fun s => Φ (g s))
      (fun s => (1 + s)⁻¹ • (1 : E) - Ring.inverse (h + s • (1 : E))) (Set.uIcc 0 N) := by
    intro s hs
    rw [Set.uIcc_of_le hN] at hs
    change cfcHom (R := ℝ) hh.isSelfAdjoint (g s) = _
    have h1 : g s = ContinuousMap.const S (1 + s)⁻¹ -
        ⟨fun x : S => ((x : ℝ) + s)⁻¹,
          (continuous_subtype_val.add continuous_const).inv₀ fun x => hne s hs.1 x⟩ := by
      ext x; simp [g, max_eq_left hs.1]
    rw [h1, map_sub]
    congr 1
    · rw [show ContinuousMap.const S (1 + s)⁻¹ = (1 + s)⁻¹ • (1 : C(S, ℝ)) by ext; simp,
        map_smul, map_one]
    · rw [ringInverse_add_smul_eq_cfc hh hs.1,
        cfc_apply (fun x : ℝ => (x + s)⁻¹) h hh.isSelfAdjoint
          ((continuousOn_id.add continuousOn_const).inv₀ fun x hx => hne s hs.1 ⟨x, hx⟩)]
      rfl
  rw [← intervalIntegral.integral_congr hLHS, hΦ]
  change cfcHom (R := ℝ) hh.isSelfAdjoint F =
    CFC.log h - cfc (fun x : ℝ => Real.log ((x + N) / (1 + N))) h
  have hlog_cont : ContinuousOn Real.log (spectrum ℝ h) :=
    Real.continuousOn_log.mono fun x hx => (hh.spectrum_pos hx).ne'
  have hdiv_cont : ContinuousOn (fun x : ℝ => Real.log ((x + N) / (1 + N))) (spectrum ℝ h) := by
    refine Real.continuousOn_log.comp
      ((continuousOn_id.add continuousOn_const).div_const (1 + N)) fun x hx => ?_
    exact div_ne_zero (hne N hN ⟨x, hx⟩) (by linarith)
  rw [show CFC.log h = cfc Real.log h from rfl,
    cfc_apply Real.log h hh.isSelfAdjoint hlog_cont,
    cfc_apply (fun x : ℝ => Real.log ((x + N) / (1 + N))) h hh.isSelfAdjoint hdiv_cont,
    ← map_sub]
  rfl

private lemma tendsto_log_ratio_zero (a : ℝ) :
    Tendsto (fun N : ℝ => Real.log ((a + N) / (1 + N))) atTop (𝓝 0) := by
  have hratio : Tendsto (fun N : ℝ => (a + N) / (1 + N)) atTop (𝓝 1) := by
    have h' : (fun N : ℝ => (a + N) / (1 + N)) =ᶠ[atTop]
        fun N : ℝ => (a / N + 1) / (1 / N + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
      field_simp [hN.ne']
    rw [tendsto_congr' h']
    have ha0 : Tendsto (fun N : ℝ => a / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h10 : Tendsto (fun N : ℝ => (1 : ℝ) / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hnum : Tendsto (fun N : ℝ => a / N + 1) atTop (𝓝 (0 + 1)) := ha0.add tendsto_const_nhds
    have hden : Tendsto (fun N : ℝ => (1 : ℝ) / N + 1) atTop (𝓝 (0 + 1)) := h10.add tendsto_const_nhds
    have hdiv : Tendsto (fun N : ℝ => (a / N + 1) / (1 / N + 1)) atTop (𝓝 ((0 + 1) / (0 + 1))) :=
      hnum.div hden (by norm_num : (0 : ℝ) + 1 ≠ 0)
    simpa only [zero_add, div_one] using hdiv
  have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  simpa [Real.log_one, Function.comp_def] using hcomp

private lemma tendsto_log_integral {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {h : E} (hh : IsStrictlyPositive h) :
    Tendsto (fun N : ℝ => ∫ s in (0 : ℝ)..N, ((1 + s)⁻¹ • (1 : E) - Ring.inverse (h + s • (1 : E))))
      atTop (𝓝 (CFC.log h)) := by
  have hev : (fun N : ℝ => ∫ s in (0 : ℝ)..N, ((1 + s)⁻¹ • (1 : E) - Ring.inverse (h + s • (1 : E))))
      =ᶠ[atTop] fun N : ℝ => CFC.log h - cfc (fun x : ℝ => Real.log ((x + N) / (1 + N))) h := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
    exact log_integral_eq_sub_cfc hh hN
  rw [tendsto_congr' hev]
  suffices Tendsto (fun N : ℝ => cfc (fun x : ℝ => Real.log ((x + N) / (1 + N))) h) atTop (𝓝 0) by
    simpa using tendsto_const_nhds.sub this
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hne : (spectrum ℝ h).Nonempty
  · have hcomp : IsCompact (spectrum ℝ h) := spectrum.isCompact h
    obtain ⟨m, hmS, hm_min⟩ := hcomp.exists_isMinOn hne continuousOn_id
    obtain ⟨M, hMS, hM_max⟩ := hcomp.exists_isMaxOn hne continuousOn_id
    have hm_pos : 0 < m := hh.spectrum_pos hmS
    have hM_pos : 0 < M := hh.spectrum_pos hMS
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (tendsto_log_ratio_zero m)) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (tendsto_log_ratio_zero M)) (ε / 2) (half_pos hε)
    refine ⟨max 1 (max N₁ N₂), fun N hN => ?_⟩
    have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hN)
    have hN1' : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN2' : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    rw [dist_zero_right]
    refine lt_of_le_of_lt (norm_cfc_le (half_pos hε).le fun x hx => ?_) (half_lt_self hε)
    have hxm : m ≤ x := hm_min hx
    have hxM : x ≤ M := hM_max hx
    have hlo : Real.log ((m + N) / (1 + N)) ≤ Real.log ((x + N) / (1 + N)) :=
      Real.log_le_log (div_pos (by linarith) (by linarith))
        (div_le_div_of_nonneg_right (by linarith) (by linarith))
    have hhi : Real.log ((x + N) / (1 + N)) ≤ Real.log ((M + N) / (1 + N)) :=
      Real.log_le_log (div_pos (by linarith) (by linarith))
        (div_le_div_of_nonneg_right (by linarith) (by linarith))
    have b1 : |Real.log ((m + N) / (1 + N))| < ε / 2 := by
      simpa [Real.dist_eq] using hN₁ N hN1'
    have b2 : |Real.log ((M + N) / (1 + N))| < ε / 2 := by
      simpa [Real.dist_eq] using hN₂ N hN2'
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [abs_lt.mp b1, abs_lt.mp b2]
  · refine ⟨0, fun N _ => ?_⟩
    rw [dist_zero_right]
    refine lt_of_le_of_lt (norm_cfc_le (le_refl 0) fun x hx => (hne ⟨x, hx⟩).elim) hε

private lemma trace_resolvent_inner_t {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] (τ : E →L[ℂ] ℂ) (cyclic : ∀ a b, τ (a * b) = τ (b * a))
    (h h' : ℝ → E) (hh_pos : ∀ t : ℝ, IsStrictlyPositive (h t))
    (hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t)
    {s : ℝ} (hs : 0 ≤ s)
    (hK_int : IntervalIntegrable
      (fun t : ℝ => τ (Ring.inverse (h t + s • (1 : E)) * Ring.inverse (h t + s • (1 : E)) * h' t))
      volume 0 1) :
    τ (Ring.inverse (h 0 + s • (1 : E))) - τ (Ring.inverse (h 1 + s • (1 : E))) =
      ∫ t in (0 : ℝ)..1,
        τ (Ring.inverse (h t + s • (1 : E)) * Ring.inverse (h t + s • (1 : E)) * h' t) := by
  let τR : E →L[ℝ] ℂ := τ.restrictScalars ℝ
  have hderiv_t : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => -τ (Ring.inverse (h x + s • (1 : E))))
        (τ (Ring.inverse (h t + s • (1 : E)) * Ring.inverse (h t + s • (1 : E)) * h' t)) t := by
    intro t _
    obtain ⟨u, hu⟩ := (isStrictlyPositive_add_smul_one (hh_pos t) hs).isUnit
    have hinv_eq : ((u⁻¹ : Eˣ) : E) = Ring.inverse (h t + s • (1 : E)) := by
      rw [← hu, Ring.inverse_unit]
    have h1 : HasDerivAt (fun x : ℝ => h x + s • (1 : E)) (h' t) t :=
      (hh_deriv t).add_const (s • (1 : E))
    have h2 : HasFDerivAt (Ring.inverse : E → E)
        (-ContinuousLinearMap.mulLeftRight ℝ E ((u⁻¹ : Eˣ) : E) ((u⁻¹ : Eˣ) : E))
        (h t + s • (1 : E)) := by
      rw [← hu]; exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
    have h3 : HasDerivAt (fun x : ℝ => Ring.inverse (h x + s • (1 : E)))
        (-(Ring.inverse (h t + s • (1 : E)) * h' t * Ring.inverse (h t + s • (1 : E)))) t := by
      have hc := h2.comp_hasDerivAt t h1
      change HasDerivAt (fun x : ℝ => Ring.inverse (h x + s • (1 : E))) _ t at hc
      have hval : (-ContinuousLinearMap.mulLeftRight ℝ E ((u⁻¹ : Eˣ) : E) ((u⁻¹ : Eˣ) : E)) (h' t) =
          -(Ring.inverse (h t + s • (1 : E)) * h' t * Ring.inverse (h t + s • (1 : E))) := by
        simp [ContinuousLinearMap.mulLeftRight_apply, hinv_eq, mul_assoc]
      rwa [hval] at hc
    have h4 : HasDerivAt (fun x : ℝ => -τR (Ring.inverse (h x + s • (1 : E))))
        (τR (Ring.inverse (h t + s • (1 : E)) * h' t * Ring.inverse (h t + s • (1 : E)))) t := by
      have hc := (τR.hasFDerivAt.comp_hasDerivAt t h3).neg
      change HasDerivAt (fun x : ℝ => -τR (Ring.inverse (h x + s • (1 : E)))) _ t at hc
      simpa using hc
    have hcyc : τR (Ring.inverse (h t + s • (1 : E)) * h' t * Ring.inverse (h t + s • (1 : E))) =
        τ (Ring.inverse (h t + s • (1 : E)) * Ring.inverse (h t + s • (1 : E)) * h' t) := by
      change τ _ = τ _
      rw [cyclic (Ring.inverse (h t + s • (1 : E)) * h' t) (Ring.inverse (h t + s • (1 : E))),
        ← mul_assoc]
    rwa [hcyc] at h4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hK_int]
  ring

private lemma trace_resolvent_inner_s {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] (τ : E →L[ℂ] ℂ)
    (ht v : E) (hpos : IsStrictlyPositive ht) (c : ℂ) (hconst : τ (Ring.inverse ht * v) = c)
    {N : ℝ} (hN : 0 ≤ N)
    (hK_int : IntervalIntegrable
      (fun s : ℝ => τ (Ring.inverse (ht + s • (1 : E)) * Ring.inverse (ht + s • (1 : E)) * v))
      volume 0 N) :
    (∫ s in (0 : ℝ)..N,
      τ (Ring.inverse (ht + s • (1 : E)) * Ring.inverse (ht + s • (1 : E)) * v)) =
      c - τ (Ring.inverse (ht + N • (1 : E)) * v) := by
  let τR : E →L[ℝ] ℂ := τ.restrictScalars ℝ
  have hderiv_s : ∀ s ∈ Set.uIcc 0 N,
      HasDerivAt (fun r : ℝ => -τ (Ring.inverse (ht + r • (1 : E)) * v))
        (τ (Ring.inverse (ht + s • (1 : E)) * Ring.inverse (ht + s • (1 : E)) * v)) s := by
    intro s hs
    rw [Set.uIcc_of_le hN] at hs
    obtain ⟨u, hu⟩ := (isStrictlyPositive_add_smul_one hpos hs.1).isUnit
    have hinv_eq : ((u⁻¹ : Eˣ) : E) = Ring.inverse (ht + s • (1 : E)) := by
      rw [← hu, Ring.inverse_unit]
    have h1 : HasDerivAt (fun r : ℝ => ht + r • (1 : E)) (1 : E) s := by
      simpa using ((hasDerivAt_id s).smul_const (1 : E)).const_add ht
    have h2 : HasFDerivAt (Ring.inverse : E → E)
        (-ContinuousLinearMap.mulLeftRight ℝ E ((u⁻¹ : Eˣ) : E) ((u⁻¹ : Eˣ) : E))
        (ht + s • (1 : E)) := by
      rw [← hu]; exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
    have h3 : HasDerivAt (fun r : ℝ => Ring.inverse (ht + r • (1 : E)))
        (-(Ring.inverse (ht + s • (1 : E)) * Ring.inverse (ht + s • (1 : E)))) s := by
      have hc := h2.comp_hasDerivAt s h1
      change HasDerivAt (fun r : ℝ => Ring.inverse (ht + r • (1 : E))) _ s at hc
      have hval : (-ContinuousLinearMap.mulLeftRight ℝ E ((u⁻¹ : Eˣ) : E) ((u⁻¹ : Eˣ) : E)) (1 : E) =
          -(Ring.inverse (ht + s • (1 : E)) * Ring.inverse (ht + s • (1 : E))) := by
        simp [ContinuousLinearMap.mulLeftRight_apply, hinv_eq]
      rwa [hval] at hc
    have h4 := (τR.hasFDerivAt.comp_hasDerivAt s (h3.mul_const v)).neg
    change HasDerivAt (fun r : ℝ => -τ (Ring.inverse (ht + r • (1 : E)) * v)) _ s at h4
    simpa [τR] using h4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s hK_int]
  simp only [zero_smul, add_zero, hconst]
  ring

private lemma continuousOn_slice_left {K : ℝ → ℝ → ℂ} {a b c d : ℝ}
    (hK : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d))
    {s : ℝ} (hs : s ∈ Set.Icc c d) :
    ContinuousOn (fun t => K t s) (Set.Icc a b) :=
  hK.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht => ⟨ht, hs⟩

private lemma continuousOn_slice_right {K : ℝ → ℝ → ℂ} {a b c d : ℝ}
    (hK : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ContinuousOn (fun s => K t s) (Set.Icc c d) :=
  hK.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs => ⟨ht, hs⟩

private lemma intervalIntegral_swap_continuousOn {K : ℝ → ℝ → ℂ} {N : ℝ} (hN : 0 ≤ N)
    (hK : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 N)) :
    (∫ s in (0 : ℝ)..N, ∫ t in (0 : ℝ)..1, K t s) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..N, K t s := by
  have hK_int : IntegrableOn (Function.uncurry fun s t => K t s)
      (Set.uIoc (0 : ℝ) N ×ˢ Set.uIoc (0 : ℝ) 1) := by
    have hsub : Set.uIoc (0 : ℝ) N ×ˢ Set.uIoc (0 : ℝ) 1 ⊆
        Set.Icc (0 : ℝ) N ×ˢ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le hN, Set.uIoc_of_le zero_le_one]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    refine (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_).mono_set hsub
    exact hK.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
  exact intervalIntegral_intervalIntegral_swap hK_int

private lemma trace_resolvent_diff_eq {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] (τ : E →L[ℂ] ℂ) (cyclic : ∀ a b, τ (a * b) = τ (b * a))
    (h h' : ℝ → E) (hh_pos : ∀ t : ℝ, IsStrictlyPositive (h t))
    (hh_cont : Continuous h) (hh'_cont : Continuous h')
    (hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t)
    (c : ℂ) (htrace_const : ∀ t : ℝ, τ (Ring.inverse (h t) * h' t) = c)
    {N : ℝ} (hN : 0 ≤ N) :
    τ (∫ s in (0 : ℝ)..N, ((1 + s)⁻¹ • (1 : E) - Ring.inverse (h 1 + s • (1 : E)))) -
    τ (∫ s in (0 : ℝ)..N, ((1 + s)⁻¹ • (1 : E) - Ring.inverse (h 0 + s • (1 : E)))) =
      c - ∫ t in (0 : ℝ)..1, τ (Ring.inverse (h t + N • (1 : E)) * h' t) := by
  let τR : E →L[ℝ] ℂ := τ.restrictScalars ℝ
  have hcont_inv : ContinuousOn (fun p : ℝ × ℝ => Ring.inverse (h p.1 + p.2 • (1 : E)))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 N) := by
    intro p hp
    obtain ⟨u, hu⟩ := (isStrictlyPositive_add_smul_one (hh_pos p.1) hp.2.1).isUnit
    have h1 : ContinuousAt Ring.inverse (h p.1 + p.2 • (1 : E)) := by
      rw [← hu]; exact NormedRing.inverse_continuousAt u
    have h2 : Continuous (fun q : ℝ × ℝ => h q.1 + q.2 • (1 : E)) :=
      (hh_cont.comp continuous_fst).add (continuous_snd.smul continuous_const)
    exact (ContinuousAt.comp (g := Ring.inverse) (f := fun q : ℝ × ℝ => h q.1 + q.2 • (1 : E))
      h1 h2.continuousAt).continuousWithinAt
  have hstep1_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun s : ℝ => (1 + s)⁻¹ • (1 : E) - Ring.inverse (h t + s • (1 : E)))
        (Set.uIcc 0 N) := by
    intro t ht
    rw [Set.uIcc_of_le hN]
    refine ContinuousOn.sub ?_ ?_
    · exact ((continuousOn_const.add continuousOn_id).inv₀ fun s hs => by
        dsimp; linarith [hs.1]).smul continuousOn_const
    · exact hcont_inv.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨ht, hs⟩
  have hτ_sub :
      τ (∫ s in (0 : ℝ)..N, ((1 + s)⁻¹ • (1 : E) - Ring.inverse (h 1 + s • (1 : E)))) -
      τ (∫ s in (0 : ℝ)..N, ((1 + s)⁻¹ • (1 : E) - Ring.inverse (h 0 + s • (1 : E)))) =
      ∫ s in (0 : ℝ)..N, (τ (Ring.inverse (h 0 + s • (1 : E))) -
        τ (Ring.inverse (h 1 + s • (1 : E)))) := by
    have hi1 : IntervalIntegrable (fun s : ℝ => (1 + s)⁻¹ • (1 : E) - Ring.inverse (h 1 + s • (1 : E)))
        volume 0 N := (hstep1_cont 1 ⟨zero_le_one, le_rfl⟩).intervalIntegrable (μ := volume)
    have hi0 : IntervalIntegrable (fun s : ℝ => (1 + s)⁻¹ • (1 : E) - Ring.inverse (h 0 + s • (1 : E)))
        volume 0 N := (hstep1_cont 0 ⟨le_rfl, zero_le_one⟩).intervalIntegrable (μ := volume)
    have hi1' : IntervalIntegrable
        (fun s : ℝ => τR ((1 + s)⁻¹ • (1 : E) - Ring.inverse (h 1 + s • (1 : E)))) volume 0 N :=
      (τR.continuous.comp_continuousOn (hstep1_cont 1 ⟨zero_le_one, le_rfl⟩)).intervalIntegrable (μ := volume)
    have hi0' : IntervalIntegrable
        (fun s : ℝ => τR ((1 + s)⁻¹ • (1 : E) - Ring.inverse (h 0 + s • (1 : E)))) volume 0 N :=
      (τR.continuous.comp_continuousOn (hstep1_cont 0 ⟨le_rfl, zero_le_one⟩)).intervalIntegrable (μ := volume)
    change τR _ - τR _ = _
    rw [← τR.intervalIntegral_comp_comm hi1, ← τR.intervalIntegral_comp_comm hi0,
        ← intervalIntegral.integral_sub hi1' hi0']
    refine intervalIntegral.integral_congr fun s _ => ?_
    change τ ((1 + s)⁻¹ • (1 : E) - Ring.inverse (h 1 + s • (1 : E))) -
      τ ((1 + s)⁻¹ • (1 : E) - Ring.inverse (h 0 + s • (1 : E))) = _
    simp only [map_sub]
    ring
  rw [hτ_sub]
  let K : ℝ → ℝ → ℂ := fun t s =>
    τ (Ring.inverse (h t + s • (1 : E)) * Ring.inverse (h t + s • (1 : E)) * h' t)
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 N) := by
    refine τR.continuous.comp_continuousOn ?_
    exact (hcont_inv.mul hcont_inv).mul
      (hh'_cont.continuousOn.comp continuousOn_fst (Set.mapsTo_univ _ _))
  have hinner_t : ∀ s ∈ Set.uIcc 0 N,
      τ (Ring.inverse (h 0 + s • (1 : E))) - τ (Ring.inverse (h 1 + s • (1 : E))) =
        ∫ t in (0 : ℝ)..1, K t s := by
    intro s hs
    rw [Set.uIcc_of_le hN] at hs
    have hint_K : IntervalIntegrable (fun t => K t s) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact continuousOn_slice_left hK_cont hs
    exact trace_resolvent_inner_t τ cyclic h h' hh_pos hh_deriv hs.1 hint_K
  rw [intervalIntegral.integral_congr hinner_t, intervalIntegral_swap_continuousOn hN hK_cont]
  have hinner_s : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..N, K t s) = c - τ (Ring.inverse (h t + N • (1 : E)) * h' t) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hint_Ks : IntervalIntegrable (fun s => K t s) volume 0 N := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hN]
      exact continuousOn_slice_right hK_cont ht
    exact trace_resolvent_inner_s τ (h t) (h' t) (hh_pos t) c (htrace_const t) hN hint_Ks
  rw [intervalIntegral.integral_congr hinner_s]
  have hint_rem : IntervalIntegrable (fun t : ℝ => τ (Ring.inverse (h t + N • (1 : E)) * h' t))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    refine τR.continuous.comp_continuousOn ?_
    exact (hcont_inv.comp (continuousOn_id.prodMk (continuousOn_const (c := N)))
      fun t ht => ⟨ht, ⟨hN, le_rfl⟩⟩).mul hh'_cont.continuousOn
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_rem,
    intervalIntegral.integral_const, sub_zero, one_smul]

private lemma trace_log_mul_add {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] (τ : E →L[ℂ] ℂ) (cyclic : ∀ a b, τ (a * b) = τ (b * a))
    (a b : Eˣ) :
    τ (CFC.log (star ((a * b : Eˣ) : E) * ((a * b : Eˣ) : E))) =
      τ (CFC.log (star (a : E) * (a : E))) + τ (CFC.log (star (b : E) * (b : E))) := by
  letI := normedAlgebraRat (E := E)
  have ha_pos : IsStrictlyPositive (star (a : E) * (a : E)) :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mpr ⟨a, a.isUnit, rfl⟩
  let y : E := CFC.log (star (a : E) * (a : E))
  have hy_sa : IsSelfAdjoint y := cfc_predicate Real.log (star (a : E) * (a : E))
  let h : ℝ → E := fun t => star (b : E) * NormedSpace.exp (t • y) * (b : E)
  let h' : ℝ → E := fun t => star (b : E) * (NormedSpace.exp (t • y) * y) * (b : E)
  have hh_pos : ∀ t : ℝ, IsStrictlyPositive (h t) := by
    intro t
    have hst : IsSelfAdjoint ((t / 2 : ℝ) • y) := by
      simp [IsSelfAdjoint, star_smul, hy_sa.star_eq]
    have hexp_sa : star (NormedSpace.exp ((t / 2 : ℝ) • y)) = NormedSpace.exp ((t / 2 : ℝ) • y) :=
      hst.exp.star_eq
    have hprod : NormedSpace.exp ((t / 2 : ℝ) • y) * NormedSpace.exp ((t / 2 : ℝ) • y) =
        NormedSpace.exp (t • y) := by
      rw [← NormedSpace.exp_add_of_commute rfl, ← add_smul, add_halves]
    have hu : IsUnit (NormedSpace.exp ((t / 2 : ℝ) • y) * (b : E)) :=
      (expUnit_def _).mul b.isUnit
    refine CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mpr
      ⟨NormedSpace.exp ((t / 2 : ℝ) • y) * (b : E), hu, ?_⟩
    simp only [h, star_mul, hexp_sa, mul_assoc]
    rw [← mul_assoc (NormedSpace.exp ((t / 2 : ℝ) • y)), hprod]
  have hh0 : h 0 = star (b : E) * (b : E) := by
    simp [h, NormedSpace.exp_zero]
  have hh1 : h 1 = star ((a * b : Eˣ) : E) * ((a * b : Eˣ) : E) := by
    simp only [h, one_smul, Units.val_mul, star_mul, mul_assoc]
    rw [CFC.exp_log (star (a : E) * (a : E)) ha_pos]
    simp [mul_assoc]
  have hh_cont : Continuous h :=
    (continuous_const.mul (NormedSpace.exp_continuous.comp
      (continuous_id.smul continuous_const))).mul continuous_const
  have hh'_cont : Continuous h' :=
    (continuous_const.mul ((NormedSpace.exp_continuous.comp
      (continuous_id.smul continuous_const)).mul continuous_const)).mul continuous_const
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t =>
    ((hasDerivAt_exp_smul_const y t).const_mul (star (b : E))).mul_const (b : E)
  have hinv_h : ∀ t : ℝ, Ring.inverse (h t) =
      ((b⁻¹ : Eˣ) : E) * NormedSpace.exp (-(t • y)) * star ((b⁻¹ : Eˣ) : E) := by
    intro t
    have hb1 : (b : E) * ((b⁻¹ : Eˣ) : E) = 1 := by exact_mod_cast b.mul_inv
    have hb1' : ((b⁻¹ : Eˣ) : E) * (b : E) = 1 := by exact_mod_cast b.inv_mul
    have hb2 : star (b : E) * star ((b⁻¹ : Eˣ) : E) = 1 := by
      rw [← star_mul, hb1', star_one]
    have hb2' : star ((b⁻¹ : Eˣ) : E) * star (b : E) = 1 := by
      rw [← star_mul, hb1, star_one]
    have he1 : NormedSpace.exp (t • y) * NormedSpace.exp (-(t • y)) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_right rfl), add_neg_cancel, NormedSpace.exp_zero]
    have he1' : NormedSpace.exp (-(t • y)) * NormedSpace.exp (t • y) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel, NormedSpace.exp_zero]
    have hmul1 : (h t) * (((b⁻¹ : Eˣ) : E) * NormedSpace.exp (-(t • y)) * star ((b⁻¹ : Eˣ) : E)) = 1 := by
      calc star (b : E) * NormedSpace.exp (t • y) * (b : E) *
            (((b⁻¹ : Eˣ) : E) * NormedSpace.exp (-(t • y)) * star ((b⁻¹ : Eˣ) : E))
          = star (b : E) * (NormedSpace.exp (t • y) * (((b : E) * ((b⁻¹ : Eˣ) : E)) *
            (NormedSpace.exp (-(t • y)) * star ((b⁻¹ : Eˣ) : E)))) := by simp only [mul_assoc]
        _ = star (b : E) * ((NormedSpace.exp (t • y) * NormedSpace.exp (-(t • y))) *
            star ((b⁻¹ : Eˣ) : E)) := by rw [hb1, one_mul, mul_assoc]
        _ = 1 := by rw [he1, one_mul, hb2]
    have hmul2 : (((b⁻¹ : Eˣ) : E) * NormedSpace.exp (-(t • y)) * star ((b⁻¹ : Eˣ) : E)) * (h t) = 1 := by
      calc ((b⁻¹ : Eˣ) : E) * NormedSpace.exp (-(t • y)) * star ((b⁻¹ : Eˣ) : E) *
            (star (b : E) * NormedSpace.exp (t • y) * (b : E))
          = ((b⁻¹ : Eˣ) : E) * (NormedSpace.exp (-(t • y)) * ((star ((b⁻¹ : Eˣ) : E) * star (b : E)) *
            (NormedSpace.exp (t • y) * (b : E)))) := by simp only [mul_assoc]
        _ = ((b⁻¹ : Eˣ) : E) * ((NormedSpace.exp (-(t • y)) * NormedSpace.exp (t • y)) * (b : E)) := by
            rw [hb2', one_mul, mul_assoc]
        _ = 1 := by rw [he1', one_mul, hb1']
    exact Ring.inverse_unit ⟨h t, _, hmul1, hmul2⟩
  have htrace_const : ∀ t : ℝ, τ (Ring.inverse (h t) * h' t) = τ y := by
    intro t
    rw [hinv_h t]
    have hb1 : (b : E) * ((b⁻¹ : Eˣ) : E) = 1 := by exact_mod_cast b.mul_inv
    have hb2 : star ((b⁻¹ : Eˣ) : E) * star (b : E) = 1 := by
      rw [← star_mul, hb1, star_one]
    have he1 : NormedSpace.exp (-(t • y)) * NormedSpace.exp (t • y) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel, NormedSpace.exp_zero]
    have hsimp : (((b⁻¹ : Eˣ) : E) * NormedSpace.exp (-(t • y)) * star ((b⁻¹ : Eˣ) : E)) * h' t =
        ((b⁻¹ : Eˣ) : E) * y * (b : E) := by
      calc ((b⁻¹ : Eˣ) : E) * NormedSpace.exp (-(t • y)) * star ((b⁻¹ : Eˣ) : E) *
            (star (b : E) * (NormedSpace.exp (t • y) * y) * (b : E))
          = ((b⁻¹ : Eˣ) : E) * (NormedSpace.exp (-(t • y)) * ((star ((b⁻¹ : Eˣ) : E) * star (b : E)) *
            (NormedSpace.exp (t • y) * (y * (b : E))))) := by simp only [mul_assoc]
        _ = ((b⁻¹ : Eˣ) : E) * ((NormedSpace.exp (-(t • y)) * NormedSpace.exp (t • y)) * (y * (b : E))) := by
            rw [hb2, one_mul, mul_assoc]
        _ = ((b⁻¹ : Eˣ) : E) * y * (b : E) := by rw [he1, one_mul, mul_assoc]
    rw [hsimp, cyclic, ← mul_assoc, hb1, one_mul]
  have hL : Tendsto (fun N : ℝ =>
      τ (∫ s in (0 : ℝ)..N, ((1 + s)⁻¹ • (1 : E) - Ring.inverse (h 1 + s • (1 : E)))) -
      τ (∫ s in (0 : ℝ)..N, ((1 + s)⁻¹ • (1 : E) - Ring.inverse (h 0 + s • (1 : E)))))
      atTop (𝓝 (τ (CFC.log (h 1)) - τ (CFC.log (h 0)))) :=
    ((τ.continuous.tendsto _).comp (tendsto_log_integral (hh_pos 1))).sub
      ((τ.continuous.tendsto _).comp (tendsto_log_integral (hh_pos 0)))
  have hR : Tendsto (fun N : ℝ =>
      τ y - ∫ t in (0 : ℝ)..1, τ (Ring.inverse (h t + N • (1 : E)) * h' t))
      atTop (𝓝 (τ y)) := by
    suffices Tendsto (fun N : ℝ => ∫ t in (0 : ℝ)..1, τ (Ring.inverse (h t + N • (1 : E)) * h' t))
        atTop (𝓝 0) by
      simpa using tendsto_const_nhds.sub this
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
      hh'_cont.norm.continuousOn
    let C := ‖h' t₀‖
    have hbound : ∀ N : ℝ, 0 < N →
        ‖∫ t in (0 : ℝ)..1, τ (Ring.inverse (h t + N • (1 : E)) * h' t)‖ ≤ ‖τ‖ * C * N⁻¹ := by
      intro N hN
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := ‖τ‖ * C * N⁻¹) fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          have hht : ‖h' t‖ ≤ C := ht₀ ⟨ht.1.le, ht.2⟩
          have hinv_b : ‖Ring.inverse (h t + N • (1 : E))‖ ≤ N⁻¹ :=
            norm_ringInverse_add_smul_le (hh_pos t) hN
          calc ‖τ (Ring.inverse (h t + N • (1 : E)) * h' t)‖
              ≤ ‖τ‖ * ‖Ring.inverse (h t + N • (1 : E)) * h' t‖ := τ.le_opNorm _
            _ ≤ ‖τ‖ * (‖Ring.inverse (h t + N • (1 : E))‖ * ‖h' t‖) :=
                mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
            _ ≤ ‖τ‖ * (N⁻¹ * C) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hinv_b hht (norm_nonneg _) (inv_nonneg.mpr hN.le))
                  (norm_nonneg _)
            _ = ‖τ‖ * C * N⁻¹ := by ring
      simpa using h1
    refine squeeze_zero_norm' (a := fun N : ℝ => ‖τ‖ * C * N⁻¹) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
      exact hbound N hN
    · simpa using (tendsto_const_nhds (x := ‖τ‖ * C)).mul tendsto_inv_atTop_zero
  have heq : τ (CFC.log (h 1)) - τ (CFC.log (h 0)) = τ y :=
    tendsto_nhds_unique hL (hR.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
      exact (trace_resolvent_diff_eq τ cyclic h h' hh_pos hh_cont hh'_cont hh_deriv (τ y)
        htrace_const hN).symm))
  rw [hh0, hh1] at heq
  exact eq_add_of_sub_eq heq

/-! Section 3: Spectral projections and step approximation in `VonNeumannAlgebra H` -/

private lemma isSelfAdjoint_subalgebra_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    (T : M.toStarSubalgebra) :
    IsSelfAdjoint T ↔ IsSelfAdjoint (T : H →L[ℂ] H) := by
  simp [IsSelfAdjoint, Subtype.ext_iff]

private lemma selfAdjoint_inner_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x y : H) :
    ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
  have h1 := ContinuousLinearMap.adjoint_inner_right T x y
  have h2 : ContinuousLinearMap.adjoint T = T := hT.star_eq
  rw [h2] at h1
  exact h1.symm

private lemma conjugate_le_subalgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {X Y P : M.toStarSubalgebra} (hP : IsSelfAdjoint P) (hXY : X ≤ Y) :
    P * X * P ≤ P * Y * P := by
  rw [← sub_nonneg] at hXY ⊢
  have hEq : P * Y * P - P * X * P = P * (Y - X) * P := by
    rw [mul_sub, sub_mul]
  rw [hEq]
  change (0 : H →L[ℂ] H) ≤ ((P * (Y - X) * P : M.toStarSubalgebra) : H →L[ℂ] H)
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  have hpos : ((Y - X : M.toStarSubalgebra) : H →L[ℂ] H).IsPositive :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).mp hXY
  have hPsa : IsSelfAdjoint (P : H →L[ℂ] H) := (isSelfAdjoint_subalgebra_iff P).mp hP
  have hsa : IsSelfAdjoint ((P * (Y - X) * P : M.toStarSubalgebra) : H →L[ℂ] H) := by
    rw [← isSelfAdjoint_subalgebra_iff]
    change star (P * (Y - X) * P) = P * (Y - X) * P
    rw [star_mul, star_mul, hP.star_eq,
      ((isSelfAdjoint_subalgebra_iff (Y - X)).mpr hpos.isSelfAdjoint).star_eq, mul_assoc]
  refine ⟨hsa.isSymmetric, fun v => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  change 0 ≤ RCLike.re ⟪(P : H →L[ℂ] H) (((Y - X : M.toStarSubalgebra) : H →L[ℂ] H) ((P : H →L[ℂ] H) v)), v⟫_ℂ
  rw [selfAdjoint_inner_left hPsa]
  exact hpos.re_inner_nonneg_left ((P : H →L[ℂ] H) v)

private noncomputable def specProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (T : M.toStarSubalgebra) (r : ℝ) : M.toStarSubalgebra :=
  let S : M.toStarSubalgebra := cfc (fun x : ℝ => max (x - r) 0) T
  let K : Submodule ℂ H := LinearMap.ker (S : H →L[ℂ] H).toLinearMap
  have hclosed : IsClosed (K : Set H) :=
    isClosed_eq (S : H →L[ℂ] H).continuous continuous_const
  letI : CompleteSpace K := hclosed.completeSpace_coe
  have hmem : K.starProjection ∈ M := by
    rw [VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M]
    intro y hy v hv
    rw [Submodule.range_starProjection] at hv ⊢
    have hv' : (S : H →L[ℂ] H) v = 0 := hv
    have hcomm : (S : H →L[ℂ] H) * y = y * (S : H →L[ℂ] H) :=
      hy (S : H →L[ℂ] H) (Or.inl S.2)
    change ((S : H →L[ℂ] H) * y) v = 0
    rw [hcomm]
    change y ((S : H →L[ℂ] H) v) = 0
    rw [hv', map_zero]
  ⟨K.starProjection, hmem⟩

private lemma specProj_isStarProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (T : M.toStarSubalgebra) (r : ℝ) :
    IsStarProjection (specProj M T r) := by
  have h : IsStarProjection ((specProj M T r : M.toStarSubalgebra) : H →L[ℂ] H) :=
    isStarProjection_starProjection
  exact ⟨Subtype.ext h.isIdempotentElem, Subtype.ext h.isSelfAdjoint⟩

private lemma specProj_commute {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (T B : M.toStarSubalgebra) (hB : IsSelfAdjoint B) (hcomm : Commute B T) (r : ℝ) :
    Commute B (specProj M T r) := by
  let S : M.toStarSubalgebra := cfc (fun x : ℝ => max (x - r) 0) T
  let K : Submodule ℂ H := LinearMap.ker (S : H →L[ℂ] H).toLinearMap
  have hclosed : IsClosed (K : Set H) :=
    isClosed_eq (S : H →L[ℂ] H).continuous continuous_const
  haveI : CompleteSpace K := hclosed.completeSpace_coe
  have hSB : Commute S B := Commute.cfc_real hcomm.symm (fun x : ℝ => max (x - r) 0)
  have hinv : ∀ v ∈ K, (B : H →L[ℂ] H) v ∈ K := by
    intro v hv
    have hv' : (S : H →L[ℂ] H) v = 0 := hv
    change ((S : H →L[ℂ] H) * (B : H →L[ℂ] H)) v = 0
    rw [show (S : H →L[ℂ] H) * (B : H →L[ℂ] H) = (B : H →L[ℂ] H) * (S : H →L[ℂ] H) from
      congrArg Subtype.val hSB]
    change (B : H →L[ℂ] H) ((S : H →L[ℂ] H) v) = 0
    rw [hv', map_zero]
  have hBsa : IsSelfAdjoint (B : H →L[ℂ] H) := (isSelfAdjoint_subalgebra_iff B).mp hB
  have hinv_orth : ∀ v ∈ Kᗮ, (B : H →L[ℂ] H) v ∈ Kᗮ := by
    intro v hv w hw
    rw [← selfAdjoint_inner_left hBsa w v]
    exact hv _ (hinv w hw)
  apply Subtype.ext
  ext v
  change (B : H →L[ℂ] H) (K.starProjection v) = K.starProjection ((B : H →L[ℂ] H) v)
  have hdecomp : v = K.starProjection v + (v - K.starProjection v) := by abel
  have h1 : (B : H →L[ℂ] H) (K.starProjection v) ∈ K :=
    hinv _ (Submodule.starProjection_apply_mem K v)
  have h2 : (B : H →L[ℂ] H) (v - K.starProjection v) ∈ Kᗮ :=
    hinv_orth _ (Submodule.sub_starProjection_mem_orthogonal v)
  have h3 : (B : H →L[ℂ] H) v = (B : H →L[ℂ] H) (K.starProjection v) +
      (B : H →L[ℂ] H) (v - K.starProjection v) := by
    rw [← map_add, ← hdecomp]
  rw [h3, map_add, Submodule.starProjection_eq_self_iff.mpr h1,
    (Submodule.starProjection_apply_eq_zero_iff (K := K)).mpr h2, add_zero]

private lemma specProj_mono {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (T : M.toStarSubalgebra) (hT : IsSelfAdjoint T) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    specProj M T r₁ * specProj M T r₂ = specProj M T r₁ ∧
    specProj M T r₂ * specProj M T r₁ = specProj M T r₁ := by
  haveI := starOrderedRingSubalgebra M
  let S₁ : M.toStarSubalgebra := cfc (fun x : ℝ => max (x - r₁) 0) T
  let S₂ : M.toStarSubalgebra := cfc (fun x : ℝ => max (x - r₂) 0) T
  have hle : S₂ ≤ S₁ :=
    cfc_mono (fun x _ => max_le_max_right 0 (by linarith))
  have hnonneg : 0 ≤ S₂ :=
    cfc_nonneg (fun x _ => le_max_right _ _)
  have hker : ∀ v : H, (S₁ : H →L[ℂ] H) v = 0 → (S₂ : H →L[ℂ] H) v = 0 := by
    intro v hv
    have h1 : 0 ≤ RCLike.re ⟪v, (S₂ : H →L[ℂ] H) v⟫_ℂ :=
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hnonneg).re_inner_nonneg_right v
    have h2 : 0 ≤ RCLike.re ⟪v, ((S₁ : H →L[ℂ] H) - (S₂ : H →L[ℂ] H)) v⟫_ℂ :=
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr hle)).re_inner_nonneg_right v
    have h3 : RCLike.re ⟪v, (S₂ : H →L[ℂ] H) v⟫_ℂ = 0 := by
      rw [sub_apply, hv, zero_sub, inner_neg_right, map_neg] at h2
      linarith
    have hsq : ‖CFC.sqrt (S₂ : H →L[ℂ] H) v‖ ^ 2 = 0 := by
      have hsq_sa : IsSelfAdjoint (CFC.sqrt (S₂ : H →L[ℂ] H)) := (CFC.sqrt_nonneg _).isSelfAdjoint
      have hmul : CFC.sqrt (S₂ : H →L[ℂ] H) * CFC.sqrt (S₂ : H →L[ℂ] H) = (S₂ : H →L[ℂ] H) :=
        CFC.sqrt_mul_sqrt_self _ hnonneg
      have hre : RCLike.re ⟪CFC.sqrt (S₂ : H →L[ℂ] H) v, CFC.sqrt (S₂ : H →L[ℂ] H) v⟫_ℂ =
          RCLike.re ⟪v, (S₂ : H →L[ℂ] H) v⟫_ℂ := by
        rw [selfAdjoint_inner_left hsq_sa,
          show (CFC.sqrt (S₂ : H →L[ℂ] H)) (CFC.sqrt (S₂ : H →L[ℂ] H) v) =
          (CFC.sqrt (S₂ : H →L[ℂ] H) * CFC.sqrt (S₂ : H →L[ℂ] H)) v from rfl, hmul]
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hre, h3]
    have hsq0 : CFC.sqrt (S₂ : H →L[ℂ] H) v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hmul : CFC.sqrt (S₂ : H →L[ℂ] H) * CFC.sqrt (S₂ : H →L[ℂ] H) = (S₂ : H →L[ℂ] H) :=
      CFC.sqrt_mul_sqrt_self _ hnonneg
    rw [← hmul]
    change CFC.sqrt (S₂ : H →L[ℂ] H) (CFC.sqrt (S₂ : H →L[ℂ] H) v) = 0
    rw [hsq0, map_zero]
  have hright : specProj M T r₂ * specProj M T r₁ = specProj M T r₁ := by
    apply Subtype.ext; ext v
    let K₁ : Submodule ℂ H := LinearMap.ker (S₁ : H →L[ℂ] H).toLinearMap
    let K₂ : Submodule ℂ H := LinearMap.ker (S₂ : H →L[ℂ] H).toLinearMap
    change K₂.starProjection (K₁.starProjection v) = K₁.starProjection v
    have hmem1 : (S₁ : H →L[ℂ] H) (K₁.starProjection v) = 0 :=
      Submodule.starProjection_apply_mem K₁ v
    exact Submodule.starProjection_eq_self_iff.mpr (hker _ hmem1)
  have hleft : specProj M T r₁ * specProj M T r₂ = specProj M T r₁ := by
    have hst := congrArg star hright
    rw [star_mul, (specProj_isStarProjection M T r₁).isSelfAdjoint.star_eq,
      (specProj_isStarProjection M T r₂).isSelfAdjoint.star_eq] at hst
    exact hst
  exact ⟨hleft, hright⟩

private lemma specProj_eq_one_of_gt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (T : M.toStarSubalgebra) (hT : IsSelfAdjoint T) {b : ℝ} (hb : ‖T‖ < b) :
    specProj M T b = 1 := by
  have hS0 : cfc (fun x : ℝ => max (x - b) 0) T = 0 := by
    rw [← cfc_zero (R := ℝ) (a := T)]
    refine cfc_congr fun x hx => ?_
    have hxb : x ≤ ‖T‖ := by
      have := IsometricContinuousFunctionalCalculus.norm_spectrum_le (𝕜 := ℝ) T hx hT
      exact le_trans (le_abs_self x) this
    exact max_eq_right (by linarith)
  apply Subtype.ext; ext v
  change (LinearMap.ker ((cfc (fun x : ℝ => max (x - b) 0) T : M.toStarSubalgebra) : H →L[ℂ] H).toLinearMap).starProjection v = v
  exact Submodule.starProjection_eq_self_iff.mpr (by rw [hS0]; simp)

private lemma specProj_eq_zero_of_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (T : M.toStarSubalgebra) (hT : IsSelfAdjoint T) {a : ℝ} (ha : a < -‖T‖) :
    specProj M T a = 0 := by
  haveI := starOrderedRingSubalgebra M
  let S : M.toStarSubalgebra := cfc (fun x : ℝ => max (x - a) 0) T
  have hS_unit : IsUnit S := by
    have hpos : IsStrictlyPositive S := by
      rw [cfc_isStrictlyPositive_iff (R := ℝ) (f := fun x : ℝ => max (x - a) 0) (a := T)
        (by fun_prop) hT]
      intro x hx
      have hxa : -‖T‖ ≤ x := by
        have := IsometricContinuousFunctionalCalculus.norm_spectrum_le (𝕜 := ℝ) T hx hT
        linarith [(abs_le.mp this).1]
      exact lt_max_of_lt_left (by linarith)
    exact hpos.isUnit
  apply Subtype.ext; ext v
  let K : Submodule ℂ H := LinearMap.ker (S : H →L[ℂ] H).toLinearMap
  change K.starProjection v = 0
  have hw : (S : H →L[ℂ] H) (K.starProjection v) = 0 := Submodule.starProjection_apply_mem K v
  obtain ⟨u, hu⟩ := hS_unit
  have hu' : ((u : M.toStarSubalgebraˣ) : H →L[ℂ] H) = (S : H →L[ℂ] H) := congrArg Subtype.val hu
  have h1 : ((u⁻¹ : M.toStarSubalgebraˣ) : H →L[ℂ] H)
      (((u : M.toStarSubalgebraˣ) : H →L[ℂ] H) (K.starProjection v)) = K.starProjection v := by
    change (((u⁻¹ : M.toStarSubalgebraˣ) * u : M.toStarSubalgebraˣ) : H →L[ℂ] H)
      (K.starProjection v) = K.starProjection v
    simp
  rw [← h1, hu', hw, map_zero]

private lemma specProj_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (T : M.toStarSubalgebra) (hT : IsSelfAdjoint T) (r : ℝ) :
    T * specProj M T r ≤ r • specProj M T r ∧
    r • (1 - specProj M T r) ≤ T * (1 - specProj M T r) := by
  haveI := starOrderedRingSubalgebra M
  let S : M.toStarSubalgebra := cfc (fun x : ℝ => max (x - r) 0) T
  let S' : M.toStarSubalgebra := cfc (fun x : ℝ => max (r - x) 0) T
  let E := specProj M T r
  have hE_proj := specProj_isStarProjection M T r
  have hcomm : Commute T E := specProj_commute M T T hT rfl r
  have hsplit : T - r • (1 : M.toStarSubalgebra) = S - S' := by
    have h1 : T - r • (1 : M.toStarSubalgebra) = cfc (fun x : ℝ => x - r) T := by
      rw [show (fun x : ℝ => x - r) = fun x => id x - r from rfl,
        cfc_sub (R := ℝ) (f := id) (g := fun _ => r) (a := T) continuousOn_id continuousOn_const,
        cfc_id ℝ T hT, cfc_const r T hT, Algebra.algebraMap_eq_smul_one]
    have h2 : S - S' = cfc (fun x : ℝ => max (x - r) 0 - max (r - x) 0) T := by
      rw [cfc_sub (R := ℝ) (f := fun x : ℝ => max (x - r) 0) (g := fun x : ℝ => max (r - x) 0)
        (a := T) (by fun_prop) (by fun_prop)]
    rw [h1, h2]
    refine cfc_congr fun x _ => ?_
    rcases le_total x r with hxr | hrx
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hS_pos : (0 : M.toStarSubalgebra) ≤ S := cfc_nonneg fun x _ => le_max_right _ _
  have hS'_pos : (0 : M.toStarSubalgebra) ≤ S' := cfc_nonneg fun x _ => le_max_right _ _
  have hSS' : S * S' = 0 := by
    rw [← cfc_mul (R := ℝ) (f := fun x : ℝ => max (x - r) 0) (g := fun x : ℝ => max (r - x) 0)
      (a := T) (by fun_prop) (by fun_prop), ← cfc_zero (R := ℝ) (a := T)]
    refine cfc_congr fun x _ => ?_
    simp only [Pi.zero_apply]
    rcases le_total x r with hxr | hrx
    · rw [max_eq_right (sub_nonpos.mpr hxr), zero_mul]
    · rw [max_eq_right (sub_nonpos.mpr hrx), mul_zero]
  let K : Submodule ℂ H := LinearMap.ker (S : H →L[ℂ] H).toLinearMap
  constructor
  · rw [← sub_nonneg]
    change (0 : H →L[ℂ] H) ≤ ((r • E - T * E : M.toStarSubalgebra) : H →L[ℂ] H)
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    have hEq : r • E - T * E = E * (S' - S) * E := by
      have hEE : E * E = E := hE_proj.isIdempotentElem
      calc r • E - T * E = -(T - r • 1) * E := by simp [sub_mul]
        _ = (S' - S) * E := by rw [hsplit, neg_sub]
        _ = (S' - S) * (E * E) := by rw [hEE]
        _ = E * (S' - S) * E := by
            have h1 : Commute (S' - S) E := by
              rw [← neg_sub, ← hsplit]
              exact (hcomm.sub_left (Commute.smul_left (Commute.one_left _) _)).neg_left
            rw [← mul_assoc, h1.eq]
    have hsa : IsSelfAdjoint ((r • E - T * E : M.toStarSubalgebra) : H →L[ℂ] H) := by
      rw [← isSelfAdjoint_subalgebra_iff, hEq]
      change star (E * (S' - S) * E) = E * (S' - S) * E
      have hS_sa : IsSelfAdjoint S :=
        (isSelfAdjoint_subalgebra_iff _).mpr ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hS_pos).isSelfAdjoint
      have hS'_sa : IsSelfAdjoint S' :=
        (isSelfAdjoint_subalgebra_iff _).mpr ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hS'_pos).isSelfAdjoint
      rw [star_mul, star_mul, hE_proj.isSelfAdjoint.star_eq, (hS'_sa.sub hS_sa).star_eq, mul_assoc]
    refine ⟨hsa.isSymmetric, fun v => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, hEq]
    let w : H := (E : H →L[ℂ] H) v
    have hw : (S : H →L[ℂ] H) w = 0 := Submodule.starProjection_apply_mem K v
    have hEsa : IsSelfAdjoint (E : H →L[ℂ] H) := (isSelfAdjoint_subalgebra_iff E).mp hE_proj.isSelfAdjoint
    have h1 : ⟪((E * (S' - S) * E : M.toStarSubalgebra) : H →L[ℂ] H) v, v⟫_ℂ =
        ⟪(S' : H →L[ℂ] H) w, w⟫_ℂ := by
      change ⟪(E : H →L[ℂ] H) (((S' : H →L[ℂ] H) - (S : H →L[ℂ] H)) w), v⟫_ℂ = _
      rw [selfAdjoint_inner_left hEsa]
      simp [w, hw]
    rw [h1]
    exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hS'_pos).re_inner_nonneg_left w
  · rw [← sub_nonneg]
    change (0 : H →L[ℂ] H) ≤ ((T * (1 - E) - r • (1 - E) : M.toStarSubalgebra) : H →L[ℂ] H)
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    have h1E_proj : IsStarProjection (1 - E) := hE_proj.one_sub
    have hEq : T * (1 - E) - r • (1 - E) = (1 - E) * (S - S') * (1 - E) := by
      have hEE : (1 - E) * (1 - E) = 1 - E := h1E_proj.isIdempotentElem
      calc T * (1 - E) - r • (1 - E) = (T - r • 1) * (1 - E) := by simp [sub_mul]
        _ = (S - S') * ((1 - E) * (1 - E)) := by rw [hsplit, hEE]
        _ = (1 - E) * (S - S') * (1 - E) := by
            have h1 : Commute (S - S') (1 - E) := by
              rw [← hsplit]
              exact (Commute.one_right (T - r • 1)).sub_right
                (hcomm.sub_left (Commute.smul_left (Commute.one_left _) _))
            rw [← mul_assoc, h1.eq]
    have hsa : IsSelfAdjoint ((T * (1 - E) - r • (1 - E) : M.toStarSubalgebra) : H →L[ℂ] H) := by
      rw [← isSelfAdjoint_subalgebra_iff, hEq]
      change star ((1 - E) * (S - S') * (1 - E)) = (1 - E) * (S - S') * (1 - E)
      have hS_sa : IsSelfAdjoint S :=
        (isSelfAdjoint_subalgebra_iff _).mpr ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hS_pos).isSelfAdjoint
      have hS'_sa : IsSelfAdjoint S' :=
        (isSelfAdjoint_subalgebra_iff _).mpr ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hS'_pos).isSelfAdjoint
      rw [star_mul, star_mul, h1E_proj.isSelfAdjoint.star_eq, (hS_sa.sub hS'_sa).star_eq, mul_assoc]
    refine ⟨hsa.isSymmetric, fun v => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, hEq]
    let w : H := ((1 - E : M.toStarSubalgebra) : H →L[ℂ] H) v
    have h1Esa : IsSelfAdjoint ((1 - E : M.toStarSubalgebra) : H →L[ℂ] H) :=
      (isSelfAdjoint_subalgebra_iff _).mp h1E_proj.isSelfAdjoint
    have hS'w_mem : (S' : H →L[ℂ] H) w ∈ K := by
      change ((S * S' : M.toStarSubalgebra) : H →L[ℂ] H) w = 0
      rw [hSS']; simp
    have hw_orth : w ∈ Kᗮ := by
      change v - K.starProjection v ∈ Kᗮ
      exact Submodule.sub_starProjection_mem_orthogonal v
    have hinner0 : ⟪(S' : H →L[ℂ] H) w, w⟫_ℂ = 0 := by
      rw [← inner_conj_symm]
      simp [hw_orth _ hS'w_mem]
    have h1 : ⟪(((1 - E) * (S - S') * (1 - E) : M.toStarSubalgebra) : H →L[ℂ] H) v, v⟫_ℂ =
        ⟪(S : H →L[ℂ] H) w, w⟫_ℂ := by
      change ⟪((1 - E : M.toStarSubalgebra) : H →L[ℂ] H) (((S : H →L[ℂ] H) - (S' : H →L[ℂ] H)) w), v⟫_ℂ = _
      rw [selfAdjoint_inner_left h1Esa]
      change ⟪((S : H →L[ℂ] H) - (S' : H →L[ℂ] H)) w, w⟫_ℂ = _
      rw [sub_apply, inner_sub_left, hinner0, sub_zero]
    rw [h1]
    exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hS_pos).re_inner_nonneg_left w

private lemma norm_le_of_selfAdjoint_bounds {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {d : E} (hd : IsSelfAdjoint d) {c : ℝ} (hc : 0 ≤ c)
    (hlo : -(c • (1 : E)) ≤ d) (hhi : d ≤ c • (1 : E)) : ‖d‖ ≤ c := by
  have h1 : ∀ x ∈ spectrum ℝ d, -c ≤ x := by
    intro x hx
    have hpos : (0 : E) ≤ d + c • (1 : E) := by
      have := sub_nonneg.mpr hlo
      rwa [sub_neg_eq_add] at this
    have h2 := (cfc_nonneg_iff (f := fun t : ℝ => t + c) (a := d)
      (continuousOn_id.add continuousOn_const) hd).mp (by
        rw [show (fun t : ℝ => t + c) = fun t => id t + c from rfl,
          cfc_add (R := ℝ) (f := id) (g := fun _ => c) (a := d) continuousOn_id continuousOn_const,
          cfc_id ℝ d hd, cfc_const c d hd, Algebra.algebraMap_eq_smul_one]
        exact hpos) x hx
    linarith
  have h2 : ∀ x ∈ spectrum ℝ d, x ≤ c := by
    intro x hx
    have hpos : (0 : E) ≤ c • (1 : E) - d := sub_nonneg.mpr hhi
    have h3 := (cfc_nonneg_iff (f := fun t : ℝ => c - t) (a := d)
      (continuousOn_const.sub continuousOn_id) hd).mp (by
        rw [show (fun t : ℝ => c - t) = fun t => c - id t from rfl,
          cfc_sub (R := ℝ) (f := fun _ => c) (g := id) (a := d) continuousOn_const continuousOn_id,
          cfc_id ℝ d hd, cfc_const c d hd, Algebra.algebraMap_eq_smul_one]
        exact hpos) x hx
    linarith
  rw [← cfc_id ℝ d hd]
  refine norm_cfc_le hc fun x hx => ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨h1 x hx, h2 x hx⟩

private lemma approx_selfAdjoint_by_projections {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (T : M.toStarSubalgebra) (hT : IsSelfAdjoint T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (P : Fin n → M.toStarSubalgebra) (c : Fin n → ℝ),
      (∀ i, IsStarProjection (P i)) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧
      (∑ i, P i = 1) ∧
      (∀ B : M.toStarSubalgebra, IsSelfAdjoint B → Commute B T → ∀ i, Commute B (P i)) ∧
      ‖T - ∑ i, c i • P i‖ < ε := by
  haveI := starOrderedRingSubalgebra M
  let R : ℝ := ‖T‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * R / ε)
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    simp only [Nat.cast_zero] at hn
    have : 0 < 2 * R / ε := by positivity
    linarith
  have hstep_pos : 0 < 2 * R / (n : ℝ) := by positivity
  have hstep_lt : 2 * R / (n : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
    have := (div_lt_iff₀ hε).mp hn
    linarith
  let r : ℕ → ℝ := fun k => -R + (k : ℝ) * (2 * R / (n : ℝ))
  let E : ℕ → M.toStarSubalgebra := fun k => specProj M T (r k)
  let P : Fin n → M.toStarSubalgebra := fun i => E (i.1 + 1) - E i.1
  let c : Fin n → ℝ := fun i => r (i.1 + 1)
  have hr_mono : Monotone r := fun j k hjk => by
    dsimp only [r]
    have : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
    nlinarith
  have hE_mul : ∀ j k, j ≤ k → E j * E k = E j ∧ E k * E j = E j :=
    fun j k hjk => specProj_mono M T hT (hr_mono hjk)
  have hE0 : E 0 = 0 := specProj_eq_zero_of_lt M T hT (by simp [r, R])
  have hEn : E n = 1 := by
    refine specProj_eq_one_of_gt M T hT ?_
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have : r n = R := by simp only [r]; field_simp [hn0]; ring
    rw [this]; dsimp only [R]; linarith
  have hP_proj : ∀ i : Fin n, IsStarProjection (P i) := by
    intro i
    have h1 := specProj_isStarProjection M T (r (i.1 + 1))
    have h2 := specProj_isStarProjection M T (r i.1)
    have hm := hE_mul i.1 (i.1 + 1) (Nat.le_succ _)
    refine ⟨?_, h1.isSelfAdjoint.sub h2.isSelfAdjoint⟩
    change (E (i.1 + 1) - E i.1) * (E (i.1 + 1) - E i.1) = E (i.1 + 1) - E i.1
    rw [sub_mul, mul_sub, mul_sub, h1.isIdempotentElem, h2.isIdempotentElem, hm.1, hm.2]
    abel
  have hP_orth : ∀ i j : Fin n, i ≠ j → P i * P j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have h1 := hE_mul (i.1 + 1) j.1 hlt
      have h2 := hE_mul (i.1 + 1) (j.1 + 1) (Nat.le_succ_of_le hlt)
      have h3 := hE_mul i.1 j.1 hlt.le
      have h4 := hE_mul i.1 (j.1 + 1) (Nat.le_succ_of_le hlt.le)
      change (E (i.1 + 1) - E i.1) * (E (j.1 + 1) - E j.1) = 0
      rw [sub_mul, mul_sub, mul_sub, h2.1, h1.1, h4.1, h3.1]
      abel
    · have h1 := hE_mul (j.1 + 1) i.1 hgt
      have h2 := hE_mul (j.1 + 1) (i.1 + 1) (Nat.le_succ_of_le hgt)
      have h3 := hE_mul j.1 i.1 hgt.le
      have h4 := hE_mul j.1 (i.1 + 1) (Nat.le_succ_of_le hgt.le)
      change (E (i.1 + 1) - E i.1) * (E (j.1 + 1) - E j.1) = 0
      rw [sub_mul, mul_sub, mul_sub, h2.2, h4.2, h1.2, h3.2]
      abel
  have hP_sum : ∑ i : Fin n, P i = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => E (k + 1) - E k) n,
      Finset.sum_range_sub E n, hEn, hE0, sub_zero]
  have hP_comm : ∀ B : M.toStarSubalgebra, IsSelfAdjoint B → Commute B T → ∀ i, Commute B (P i) :=
    fun B hB hBT i => (specProj_commute M T B hB hBT _).sub_right (specProj_commute M T B hB hBT _)
  have hP_bounds : ∀ i : Fin n, r i.1 • P i ≤ T * P i ∧ T * P i ≤ r (i.1 + 1) • P i := by
    intro i
    have hPi := hP_proj i
    have hm := hE_mul i.1 (i.1 + 1) (Nat.le_succ _)
    have hPE1 : P i * E (i.1 + 1) = P i := by
      change (E (i.1 + 1) - E i.1) * E (i.1 + 1) = E (i.1 + 1) - E i.1
      rw [sub_mul, (specProj_isStarProjection M T _).isIdempotentElem, hm.1]
    have hPE0 : P i * (1 - E i.1) = P i := by
      change (E (i.1 + 1) - E i.1) * (1 - E i.1) = E (i.1 + 1) - E i.1
      rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one,
        (specProj_isStarProjection M T _).isIdempotentElem, hm.2]
      abel
    have hcomm_i : Commute T (P i) := hP_comm T hT rfl i
    constructor
    · have hb := (specProj_bounds M T hT (r i.1)).2
      have hc := conjugate_le_subalgebra hPi.isSelfAdjoint hb
      have hL : P i * (r i.1 • (1 - E i.1)) * P i = r i.1 • P i := by
        rw [mul_smul_comm, smul_mul_assoc, hPE0, hPi.isIdempotentElem]
      have hR' : P i * (T * (1 - E i.1)) * P i = T * P i := by
        rw [← mul_assoc, ← hcomm_i.eq, mul_assoc T (P i) (1 - E i.1), hPE0, mul_assoc, hPi.isIdempotentElem]
      rwa [hL, hR'] at hc
    · have hb := (specProj_bounds M T hT (r (i.1 + 1))).1
      have hc := conjugate_le_subalgebra hPi.isSelfAdjoint hb
      have hL : P i * (T * E (i.1 + 1)) * P i = T * P i := by
        rw [← mul_assoc, ← hcomm_i.eq, mul_assoc T (P i) (E (i.1 + 1)), hPE1, mul_assoc, hPi.isIdempotentElem]
      have hR' : P i * (r (i.1 + 1) • E (i.1 + 1)) * P i = r (i.1 + 1) • P i := by
        rw [mul_smul_comm, smul_mul_assoc, hPE1, hPi.isIdempotentElem]
      rwa [hL, hR'] at hc
  have hsum_sa : IsSelfAdjoint (∑ i, c i • P i) := by
    change star (∑ i, c i • P i) = ∑ i, c i • P i
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_smul, star_trivial, (hP_proj i).isSelfAdjoint.star_eq]
  have hdiff_sa : IsSelfAdjoint (T - ∑ i, c i • P i) := hT.sub hsum_sa
  have hdiff_le : T - ∑ i, c i • P i ≤ (2 * R / (n : ℝ)) • (1 : M.toStarSubalgebra) := by
    have h1 : T = ∑ i : Fin n, T * P i := by rw [← Finset.mul_sum, hP_sum, mul_one]
    have h2 : T - ∑ i, c i • P i ≤ 0 := by
      rw [h1, sub_nonpos]
      exact Finset.sum_le_sum fun i _ => (hP_bounds i).2
    exact le_trans h2 (smul_nonneg hstep_pos.le zero_le_one)
  have hdiff_ge : -((2 * R / (n : ℝ)) • (1 : M.toStarSubalgebra)) ≤ T - ∑ i, c i • P i := by
    have h1 : T = ∑ i : Fin n, T * P i := by rw [← Finset.mul_sum, hP_sum, mul_one]
    have h2 : -((2 * R / (n : ℝ)) • (1 : M.toStarSubalgebra)) =
        ∑ i : Fin n, (-(2 * R / (n : ℝ))) • P i := by
      rw [← Finset.smul_sum, hP_sum, neg_smul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hgap : c i - r i.1 = 2 * R / (n : ℝ) := by
      simp only [c, r, Nat.cast_add, Nat.cast_one]; ring
    have h3 : (-(2 * R / (n : ℝ))) • P i = r i.1 • P i - c i • P i := by
      rw [← sub_smul]; congr 1; linarith
    rw [h3]
    exact sub_le_sub_right (hP_bounds i).1 _
  have hnorm : ‖T - ∑ i, c i • P i‖ ≤ 2 * R / (n : ℝ) :=
    norm_le_of_selfAdjoint_bounds hdiff_sa hstep_pos.le hdiff_ge hdiff_le
  exact ⟨n, P, c, hP_proj, hP_orth, hP_sum, hP_comm, lt_of_le_of_lt hnorm hstep_lt⟩

/-! Section 4: Dyadic unitary commutators and commutator density -/

private lemma isomProj_mul_orth {E : Type*} [CStarAlgebra E] {v p q : E}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h1 : star v * v = p) (h2 : v * star v = q) :
    v * p = v ∧ q * v = v := by
  have hv1' : star (v - v * p) * (v - v * p) = 0 := by
    have hst : star (v - v * p) = star v - p * star v := by
      rw [star_sub, star_mul, hp.isSelfAdjoint.star_eq]
    rw [hst, sub_mul, mul_sub, mul_sub]
    have t1 : star v * (v * p) = p := by rw [← mul_assoc, h1, hp.isIdempotentElem]
    have t2 : p * star v * v = p := by rw [mul_assoc, h1, hp.isIdempotentElem]
    have t3 : p * star v * (v * p) = p := by
      rw [mul_assoc p (star v) (v * p), t1, hp.isIdempotentElem]
    rw [h1, t1, t2, t3]
    abel
  have hvp : v * p = v := by
    have hnorm : ‖v - v * p‖ ^ 2 = 0 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hv1', norm_zero]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))).symm
  have hv2' : (v - q * v) * star (v - q * v) = 0 := by
    have hst : star (v - q * v) = star v - star v * q := by
      rw [star_sub, star_mul, hq.isSelfAdjoint.star_eq]
    rw [hst, sub_mul, mul_sub, mul_sub]
    have t1 : v * (star v * q) = q := by rw [← mul_assoc, h2, hq.isIdempotentElem]
    have t2 : q * v * star v = q := by rw [mul_assoc, h2, hq.isIdempotentElem]
    have t3 : q * v * (star v * q) = q := by
      rw [mul_assoc q v (star v * q), t1, hq.isIdempotentElem]
    rw [h2, t1, t2, t3]
    abel
  have hqv : q * v = v := by
    have hnorm : ‖v - q * v‖ ^ 2 = 0 := by
      rw [sq, ← CStarRing.norm_self_mul_star, hv2', norm_zero]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))).symm
  exact ⟨hvp, hqv⟩

private lemma split_pow_two {E : Type*} [CStarAlgebra E]
    (splitProj : ∀ p : E, IsStarProjection p → ∃ q r v : E,
      IsStarProjection q ∧ IsStarProjection r ∧ q * r = 0 ∧
      q + r = p ∧ star v * v = q ∧ v * star v = r)
    (k : ℕ) (q : E) (hq : IsStarProjection q) :
    ∃ (p e : Fin (2 ^ k) → E),
      (∀ i, IsStarProjection (p i)) ∧
      (∀ i j, i ≠ j → p i * p j = 0) ∧
      (∑ i, p i = q) ∧
      (∀ i, star (e i) * e i = p ⟨0, by positivity⟩ ∧ e i * star (e i) = p i) := by
  induction k with
  | zero =>
    refine ⟨fun _ => q, fun _ => q, fun _ => hq, fun i j hij => ?_, by simp, fun _ =>
      ⟨by rw [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem],
       by rw [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem]⟩⟩
    exact (hij (Fin.ext (by have hi := i.2; have hj := j.2; norm_num at hi hj; omega))).elim
  | succ k ih =>
    obtain ⟨p, e, hp, horth, hsum, he⟩ := ih
    let z0 : Fin (2 ^ k) := ⟨0, by positivity⟩
    have he_src : ∀ i, star (e i) * e i = p z0 := fun i => (he i).1
    obtain ⟨r₀, r₁, v, hr₀, hr₁, hr01, hrsum, hv0, hv1⟩ := splitProj (p z0) (hp z0)
    have hr10 : r₁ * r₀ = 0 := by
      have := congrArg star hr01
      simpa [star_mul, hr₀.isSelfAdjoint.star_eq, hr₁.isSelfAdjoint.star_eq] using this
    have hr0p : r₀ * p z0 = r₀ := by rw [← hrsum, mul_add, hr₀.isIdempotentElem, hr01, add_zero]
    have hpr0 : p z0 * r₀ = r₀ := by rw [← hrsum, add_mul, hr₀.isIdempotentElem, hr10, add_zero]
    have hr1p : r₁ * p z0 = r₁ := by rw [← hrsum, mul_add, hr10, zero_add, hr₁.isIdempotentElem]
    have hv_rel := isomProj_mul_orth hr₀ hr₁ hv0 hv1
    have hvp0 : p z0 * v = v := by
      have hr0v : r₀ * v = 0 := by rw [← hv_rel.2, ← mul_assoc, hr01, zero_mul]
      rw [← hrsum, add_mul, hr0v, zero_add, hv_rel.2]
    have he_rel : ∀ i, e i * p z0 = e i ∧ p i * e i = e i :=
      fun i => isomProj_mul_orth (hp z0) (hp i) (he_src i) (he i).2
    let halfIdx : Fin (2 ^ (k + 1)) → Fin (2 ^ k) := fun idx =>
      ⟨idx.1 / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using idx.2)⟩
    let p' : Fin (2 ^ (k + 1)) → E := fun idx =>
      let i := halfIdx idx
      if idx.1 % 2 = 0 then e i * r₀ * star (e i) else e i * r₁ * star (e i)
    let e' : Fin (2 ^ (k + 1)) → E := fun idx =>
      let i := halfIdx idx
      if idx.1 % 2 = 0 then e i * r₀ else e i * v
    have he'0_eq : p' ⟨0, by positivity⟩ = e z0 * r₀ * star (e z0) := by simp [p', halfIdx, z0]
    have he'_star_mul : ∀ idx, star (e' idx) * e' idx = r₀ := by
      intro idx
      dsimp only [e']
      split_ifs
      · calc star (e (halfIdx idx) * r₀) * (e (halfIdx idx) * r₀)
            = r₀ * ((star (e (halfIdx idx)) * e (halfIdx idx)) * r₀) := by
                rw [star_mul, hr₀.isSelfAdjoint.star_eq]; simp only [mul_assoc]
          _ = r₀ * (p z0 * r₀) := by rw [he_src]
          _ = r₀ := by rw [hpr0, hr₀.isIdempotentElem]
      · calc star (e (halfIdx idx) * v) * (e (halfIdx idx) * v)
            = star v * ((star (e (halfIdx idx)) * e (halfIdx idx)) * v) := by
                rw [star_mul]; simp only [mul_assoc]
          _ = star v * (p z0 * v) := by rw [he_src]
          _ = r₀ := by rw [hvp0, hv0]
    have he'_mul_star : ∀ idx, e' idx * star (e' idx) = p' idx := by
      intro idx
      dsimp only [e', p']
      split_ifs
      · rw [star_mul, hr₀.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc (e _) r₀ r₀,
          hr₀.isIdempotentElem]
      · rw [star_mul, ← mul_assoc, mul_assoc (e _) v (star v), hv1]
    let e'' : Fin (2 ^ (k + 1)) → E := fun idx => e' idx * star (e z0)
    have hp'_proj : ∀ idx, IsStarProjection (p' idx) := by
      intro idx
      refine ⟨?_, ?_⟩
      · change p' idx * p' idx = p' idx
        rw [← he'_mul_star idx, mul_assoc, ← mul_assoc (star (e' idx)) (e' idx), he'_star_mul idx]
        dsimp only [e', p']
        split_ifs
        · rw [star_mul, hr₀.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc (e _) r₀ r₀,
            hr₀.isIdempotentElem]
        · rw [star_mul, ← mul_assoc, mul_assoc (e _) v r₀, hv_rel.1]
      · dsimp only [p']
        split_ifs <;> simp [IsSelfAdjoint, star_mul, hr₀.isSelfAdjoint.star_eq,
          hr₁.isSelfAdjoint.star_eq, mul_assoc]
    have hp'_orth : ∀ idx₁ idx₂, idx₁ ≠ idx₂ → p' idx₁ * p' idx₂ = 0 := by
      intro idx₁ idx₂ hne
      let i₁ := halfIdx idx₁
      let i₂ := halfIdx idx₂
      by_cases hi : i₁ = i₂
      · have hmod : idx₁.1 % 2 ≠ idx₂.1 % 2 := by
          intro hm
          apply hne
          apply Fin.ext
          have hdiv : idx₁.1 / 2 = idx₂.1 / 2 := congrArg Fin.val hi
          omega
        have hst : star (e i₁) * e i₂ = p z0 := by rw [hi]; exact he_src i₂
        change (if idx₁.1 % 2 = 0 then e i₁ * r₀ * star (e i₁) else e i₁ * r₁ * star (e i₁)) *
          (if idx₂.1 % 2 = 0 then e i₂ * r₀ * star (e i₂) else e i₂ * r₁ * star (e i₂)) = 0
        split_ifs with h1 h2
        · exact (hmod (h1.trans h2.symm)).elim
        · calc e i₁ * r₀ * star (e i₁) * (e i₂ * r₁ * star (e i₂))
              = e i₁ * ((r₀ * (star (e i₁) * e i₂)) * (r₁ * star (e i₂))) := by simp only [mul_assoc]
            _ = e i₁ * ((r₀ * r₁) * star (e i₂)) := by rw [hst, hr0p, mul_assoc]
            _ = 0 := by rw [hr01, zero_mul, mul_zero]
        · calc e i₁ * r₁ * star (e i₁) * (e i₂ * r₀ * star (e i₂))
              = e i₁ * ((r₁ * (star (e i₁) * e i₂)) * (r₀ * star (e i₂))) := by simp only [mul_assoc]
            _ = e i₁ * ((r₁ * r₀) * star (e i₂)) := by rw [hst, hr1p, mul_assoc]
            _ = 0 := by rw [hr10, zero_mul, mul_zero]
        · omega
      · have hst0 : star (e i₁) * e i₂ = 0 := by
          rw [← (he_rel i₁).2, star_mul, (hp i₁).isSelfAdjoint.star_eq, mul_assoc,
            ← (he_rel i₂).2, ← mul_assoc (p i₁) (p i₂), horth i₁ i₂ hi, zero_mul, mul_zero]
        change (if idx₁.1 % 2 = 0 then e i₁ * r₀ * star (e i₁) else e i₁ * r₁ * star (e i₁)) *
          (if idx₂.1 % 2 = 0 then e i₂ * r₀ * star (e i₂) else e i₂ * r₁ * star (e i₂)) = 0
        split_ifs <;>
          simp only [mul_assoc, ← mul_assoc (star (e i₁)) (e i₂), hst0, zero_mul, mul_zero]
    have hp'_sum : ∑ idx : Fin (2 ^ (k + 1)), p' idx = q := by
      rw [← hsum]
      have hbij : ∑ idx : Fin (2 ^ (k + 1)), p' idx =
          ∑ i : Fin (2 ^ k), (e i * r₀ * star (e i) + e i * r₁ * star (e i)) := by
        let f : Fin (2 ^ k) × Fin 2 → Fin (2 ^ (k + 1)) := fun x =>
          ⟨2 * x.1.1 + x.2.1, by
            have h1 := x.1.2; have h2 := x.2.2; rw [pow_succ']; omega⟩
        have hf_bij : Function.Bijective f := by
          constructor
          · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
            have hv : 2 * a₁.1 + b₁.1 = 2 * a₂.1 + b₂.1 := congrArg Fin.val h
            have hb1 : b₁.1 < 2 := b₁.2
            have hb2 : b₂.1 < 2 := b₂.2
            exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
          · intro idx
            refine ⟨(halfIdx idx, ⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩), Fin.ext ?_⟩
            change 2 * (idx.1 / 2) + idx.1 % 2 = idx.1
            omega
        rw [← Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_two]
        simp only [f, p', halfIdx, Fin.val_zero, Fin.val_one, add_zero, Nat.mul_mod_right,
          ↓reduceIte, Nat.mul_div_right _ (by norm_num : 0 < 2)]
        have h1 : (2 * i.1 + 1) % 2 = 1 := by omega
        have h2 : (2 * i.1 + 1) / 2 = i.1 := by omega
        simp [h1, h2]
      rw [hbij]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_mul, ← mul_add, hrsum, (he_rel i).1, (he i).2]
    have he''_prop : ∀ idx, star (e'' idx) * e'' idx = p' ⟨0, by positivity⟩ ∧
        e'' idx * star (e'' idx) = p' idx := by
      intro idx
      constructor
      · simp only [e'', star_mul, star_star, mul_assoc, ← mul_assoc (star (e' idx)) (e' idx),
          he'_star_mul idx, he'0_eq]
      · simp only [e'', star_mul, star_star]
        rw [mul_assoc, ← mul_assoc (star (e z0)) (e z0), he_src z0]
        have h1 : e' idx * p z0 = e' idx := by
          dsimp only [e']
          split_ifs
          · rw [mul_assoc, hr0p]
          · rw [← hv_rel.1, mul_assoc, mul_assoc, hr0p]
        rw [← mul_assoc, h1, he'_mul_star idx]
    exact ⟨p', e'', hp'_proj, hp'_orth, hp'_sum, he''_prop⟩

private lemma dyadic_proj_mem_commutator {E : Type*} [CStarAlgebra E]
    (splitProj : ∀ p : E, IsStarProjection p → ∃ q r v : E,
      IsStarProjection q ∧ IsStarProjection r ∧ q * r = 0 ∧
      q + r = p ∧ star v * v = q ∧ v * star v = r)
    (q : E) (hq : IsStarProjection q) (k : ℕ) :
    ∃ u : Eˣ, u ∈ commutator Eˣ ∧
      (u : E) = (1 - q) + Complex.exp (2 * Real.pi * Complex.I / (2 ^ k : ℂ)) • q := by
  let N : ℕ := 2 ^ k
  have hN : 0 < N := by positivity
  obtain ⟨p, e, hp, horth, hsum, he⟩ := split_pow_two splitProj k q hq
  let z0 : Fin N := ⟨0, hN⟩
  have he_src : ∀ i, star (e i) * e i = p z0 := fun i => (he i).1
  have he_rel : ∀ i, e i * p z0 = e i ∧ p i * e i = e i :=
    fun i => isomProj_mul_orth (hp z0) (hp i) (he_src i) (he i).2
  have hpq : ∀ i, (1 - q) * p i = 0 ∧ p i * (1 - q) = 0 := by
    intro i
    have hqp : q * p i = p i := by
      rw [← hsum, Finset.sum_mul, Finset.sum_eq_single i
        (fun j _ hji => horth j i hji) (fun h => (h (Finset.mem_univ i)).elim),
        (hp i).isIdempotentElem]
    have hpq' : p i * q = p i := by
      rw [← hsum, Finset.mul_sum, Finset.sum_eq_single i
        (fun j _ hji => horth i j hji.symm) (fun h => (h (Finset.mem_univ i)).elim),
        (hp i).isIdempotentElem]
    exact ⟨by rw [sub_mul, one_mul, hqp, sub_self], by rw [mul_sub, mul_one, hpq', sub_self]⟩
  let next : Fin N → Fin N := fun i => ⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩
  let prev : Fin N → Fin N := fun i => ⟨(i.1 + N - 1) % N, Nat.mod_lt _ hN⟩
  have hnext_prev : ∀ i : Fin N, next (prev i) = i := by
    intro i; apply Fin.ext; dsimp only [next, prev]
    have hi := i.2
    by_cases h0 : i.1 = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N), Nat.sub_add_cancel hN, Nat.mod_self]
    · have hm : (i.1 + N - 1) % N = i.1 - 1 := by
        rw [show i.1 + N - 1 = (i.1 - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]
  have hprev_next : ∀ i : Fin N, prev (next i) = i := by
    intro i; apply Fin.ext; dsimp only [next, prev]
    have hi := i.2
    by_cases h1 : i.1 + 1 = N
    · rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have hm : (i.1 + 1) % N = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm, show i.1 + 1 + N - 1 = i.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  let v : Fin N → E := fun i => e (next i) * star (e i)
  have hv_star : ∀ i, star (v i) = e i * star (e (next i)) := by
    intro i; simp [v, star_mul]
  have hv_mul : ∀ i j, v i * star (v j) = if i = j then p (next i) else 0 := by
    intro i j
    rw [hv_star]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, v]
      calc e (next i) * star (e i) * (e i * star (e (next i)))
          = e (next i) * (star (e i) * e i) * star (e (next i)) := by simp only [mul_assoc]
        _ = e (next i) * p z0 * star (e (next i)) := by rw [he_src i]
        _ = p (next i) := by rw [(he_rel (next i)).1, (he (next i)).2]
    · simp only [hij, ↓reduceIte, v]
      have h0 : star (e i) * e j = 0 := by
        rw [← (he_rel i).2, star_mul, (hp i).isSelfAdjoint.star_eq, mul_assoc,
          ← (he_rel j).2, ← mul_assoc (p i) (p j), horth i j hij, zero_mul, mul_zero]
      rw [mul_assoc, ← mul_assoc (star (e i)) (e j), h0, zero_mul, mul_zero]
  have hv_star_mul : ∀ i j, star (v i) * v j = if i = j then p i else 0 := by
    intro i j
    rw [hv_star]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, v]
      calc e i * star (e (next i)) * (e (next i) * star (e i))
          = e i * (star (e (next i)) * e (next i)) * star (e i) := by simp only [mul_assoc]
        _ = e i * p z0 * star (e i) := by rw [he_src (next i)]
        _ = p i := by rw [(he_rel i).1, (he i).2]
    · simp only [hij, ↓reduceIte, v]
      have hne : next i ≠ next j := fun h => hij (by rw [← hprev_next i, ← hprev_next j, h])
      have h0 : star (e (next i)) * e (next j) = 0 := by
        rw [← (he_rel (next i)).2, star_mul, (hp (next i)).isSelfAdjoint.star_eq, mul_assoc,
          ← (he_rel (next j)).2, ← mul_assoc (p (next i)) (p (next j)), horth _ _ hne,
          zero_mul, mul_zero]
      rw [mul_assoc, ← mul_assoc (star (e (next i))) (e (next j)), h0, zero_mul, mul_zero]
  have hv_orth1 : ∀ i, (1 - q) * v i = 0 ∧ v i * (1 - q) = 0 := by
    intro i
    constructor
    · rw [show v i = p (next i) * v i by
        simp only [v, ← mul_assoc, (he_rel (next i)).2], ← mul_assoc, (hpq (next i)).1, zero_mul]
    · rw [show v i = v i * p i by
        simp only [v, mul_assoc, show star (e i) * p i = star (e i) by
          have := congrArg star (he_rel i).2
          simpa [star_mul, (hp i).isSelfAdjoint.star_eq] using this],
        mul_assoc, (hpq i).2, mul_zero]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  let α : Fin N → ℂ := fun i => Complex.exp (2 * Real.pi * Complex.I * (i.1 : ℂ) / (N : ℂ))
  let α' : Fin N → ℂ := fun i => Complex.exp (-(2 * Real.pi * Complex.I * (i.1 : ℂ) / (N : ℂ)))
  have hα_mul : ∀ i, α i * α' i = 1 := fun i => by
    simp only [α, α', ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hα_step : ∀ i : Fin N, α i * α' (prev i) = ζ := by
    intro i
    simp only [α, α', ζ, ← Complex.exp_add]
    have hdiff : 2 * Real.pi * Complex.I * (i.1 : ℂ) / (N : ℂ) +
        -(2 * Real.pi * Complex.I * ((prev i).1 : ℂ) / (N : ℂ)) -
        2 * Real.pi * Complex.I / (N : ℂ) =
        if i.1 = 0 then -(2 * Real.pi * Complex.I) else 0 := by
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      split_ifs with h0
      · have hp0 : (prev i).1 = N - 1 := by
          dsimp only [prev]; rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [h0, hp0, Nat.cast_zero, Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
        field_simp [hN0]; ring
      · have hpi : (prev i).1 = i.1 - 1 := by
          dsimp only [prev]
          have hi := i.2
          rw [show i.1 + N - 1 = (i.1 - 1) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hpi, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0), Nat.cast_one]
        field_simp [hN0]; ring
    have h1 : 2 * Real.pi * Complex.I * (i.1 : ℂ) / (N : ℂ) +
        -(2 * Real.pi * Complex.I * ((prev i).1 : ℂ) / (N : ℂ)) =
        2 * Real.pi * Complex.I / (N : ℂ) +
        (if i.1 = 0 then -(2 * Real.pi * Complex.I) else 0) := by
      rw [← hdiff]; ring
    rw [h1, Complex.exp_add]
    split_ifs
    · rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
    · rw [Complex.exp_zero, mul_one]
  let Uval : E := (1 - q) + ∑ i : Fin N, α i • p i
  let Uinv : E := (1 - q) + ∑ i : Fin N, α' i • p i
  let Wval : E := (1 - q) + ∑ i : Fin N, v i
  let Winv : E := (1 - q) + ∑ i : Fin N, star (v i)
  have h1q_id : (1 - q) * (1 - q) = 1 - q := hq.one_sub.isIdempotentElem
  have hU1 : Uval * Uinv = 1 := by
    have hprod : (∑ i : Fin N, α i • p i) * (∑ j : Fin N, α' j • p j) = q := by
      rw [Finset.sum_mul]
      rw [← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i
        (fun j _ hji => by rw [smul_mul_assoc, mul_smul_comm, horth i j hji.symm, smul_zero, smul_zero])
        (fun h => (h (Finset.mem_univ i)).elim),
        smul_mul_assoc, mul_smul_comm, smul_smul, hα_mul i, one_smul, (hp i).isIdempotentElem]
    have h1 : (1 - q) * (∑ j : Fin N, α' j • p j) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [mul_smul_comm, (hpq j).1, smul_zero]
    have h2 : (∑ i : Fin N, α i • p i) * (1 - q) = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_mul_assoc, (hpq i).2, smul_zero]
    calc Uval * Uinv = (1 - q) * (1 - q) + (1 - q) * (∑ j : Fin N, α' j • p j) +
          ((∑ i : Fin N, α i • p i) * (1 - q) + (∑ i : Fin N, α i • p i) * (∑ j : Fin N, α' j • p j)) := by
            simp only [Uval, Uinv, add_mul, mul_add]; abel
      _ = 1 := by rw [h1q_id, h1, h2, hprod, add_zero, zero_add, sub_add_cancel]
  have hU2 : Uinv * Uval = 1 := by
    have hprod : (∑ i : Fin N, α' i • p i) * (∑ j : Fin N, α j • p j) = q := by
      rw [Finset.sum_mul, ← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i
        (fun j _ hji => by rw [smul_mul_assoc, mul_smul_comm, horth i j hji.symm, smul_zero, smul_zero])
        (fun h => (h (Finset.mem_univ i)).elim),
        smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm, hα_mul i, one_smul, (hp i).isIdempotentElem]
    have h1 : (1 - q) * (∑ j : Fin N, α j • p j) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [mul_smul_comm, (hpq j).1, smul_zero]
    have h2 : (∑ i : Fin N, α' i • p i) * (1 - q) = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_mul_assoc, (hpq i).2, smul_zero]
    calc Uinv * Uval = (1 - q) * (1 - q) + (1 - q) * (∑ j : Fin N, α j • p j) +
          ((∑ i : Fin N, α' i • p i) * (1 - q) + (∑ i : Fin N, α' i • p i) * (∑ j : Fin N, α j • p j)) := by
            simp only [Uval, Uinv, add_mul, mul_add]; abel
      _ = 1 := by rw [h1q_id, h1, h2, hprod, add_zero, zero_add, sub_add_cancel]
  have hv_star_orth : ∀ i, (1 - q) * star (v i) = 0 ∧ star (v i) * (1 - q) = 0 := by
    intro i
    constructor
    · have := congrArg star (hv_orth1 i).2
      simpa [star_mul, hq.one_sub.isSelfAdjoint.star_eq] using this
    · have := congrArg star (hv_orth1 i).1
      simpa [star_mul, hq.one_sub.isSelfAdjoint.star_eq] using this
  have hW1 : Wval * Winv = 1 := by
    have hprod : (∑ i : Fin N, v i) * (∑ j : Fin N, star (v j)) = q := by
      rw [Finset.sum_mul]
      calc ∑ i : Fin N, v i * (∑ j : Fin N, star (v j))
          = ∑ i : Fin N, ∑ j : Fin N, v i * star (v j) := Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
        _ = ∑ i : Fin N, p (next i) := Finset.sum_congr rfl fun i _ => by simp [hv_mul]
        _ = ∑ i : Fin N, p i := Fintype.sum_bijective next
              ⟨fun a b h => by rw [← hprev_next a, ← hprev_next b, h],
               fun b => ⟨prev b, hnext_prev b⟩⟩ _ _ (fun _ => rfl)
        _ = q := hsum
    have h1 : (1 - q) * (∑ j : Fin N, star (v j)) = 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j _ => (hv_star_orth j).1
    have h2 : (∑ i : Fin N, v i) * (1 - q) = 0 := by
      rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ => (hv_orth1 i).2
    calc Wval * Winv = (1 - q) * (1 - q) + (1 - q) * (∑ j : Fin N, star (v j)) +
          ((∑ i : Fin N, v i) * (1 - q) + (∑ i : Fin N, v i) * (∑ j : Fin N, star (v j))) := by
            simp only [Wval, Winv, add_mul, mul_add]; abel
      _ = 1 := by rw [h1q_id, h1, h2, hprod, add_zero, zero_add, sub_add_cancel]
  have hW2 : Winv * Wval = 1 := by
    have hprod : (∑ i : Fin N, star (v i)) * (∑ j : Fin N, v j) = q := by
      rw [Finset.sum_mul]
      calc ∑ i : Fin N, star (v i) * (∑ j : Fin N, v j)
          = ∑ i : Fin N, ∑ j : Fin N, star (v i) * v j := Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
        _ = ∑ i : Fin N, p i := Finset.sum_congr rfl fun i _ => by simp [hv_star_mul]
        _ = q := hsum
    have h1 : (1 - q) * (∑ j : Fin N, v j) = 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j _ => (hv_orth1 j).1
    have h2 : (∑ i : Fin N, star (v i)) * (1 - q) = 0 := by
      rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ => (hv_star_orth i).2
    calc Winv * Wval = (1 - q) * (1 - q) + (1 - q) * (∑ j : Fin N, v j) +
          ((∑ i : Fin N, star (v i)) * (1 - q) + (∑ i : Fin N, star (v i)) * (∑ j : Fin N, v j)) := by
            simp only [Wval, Winv, add_mul, mul_add]; abel
      _ = 1 := by rw [h1q_id, h1, h2, hprod, add_zero, zero_add, sub_add_cancel]
  let U : Eˣ := ⟨Uval, Uinv, hU1, hU2⟩
  let W : Eˣ := ⟨Wval, Winv, hW1, hW2⟩
  have hcomm_mem : U * W * U⁻¹ * W⁻¹ ∈ commutator Eˣ := by
    rw [commutator_eq_closure]
    exact Subgroup.subset_closure ⟨U, W, rfl⟩
  refine ⟨U * W * U⁻¹ * W⁻¹, hcomm_mem, ?_⟩
  have hconj : Wval * Uinv * Winv = (1 - q) + ∑ i : Fin N, α' (prev i) • p i := by
    have hvp : ∀ i j, v i * p j = if i = j then v i else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, v, mul_assoc]
        have := congrArg star (he_rel i).2
        rw [star_mul, (hp i).isSelfAdjoint.star_eq] at this
        rw [this]
      · simp only [hij, ↓reduceIte, v, mul_assoc]
        have h0 : star (e i) * p j = 0 := by
          rw [← (he_rel i).2, star_mul, (hp i).isSelfAdjoint.star_eq, mul_assoc,
            horth i j hij, mul_zero]
        rw [h0, mul_zero]
    have hWU : Wval * Uinv = (1 - q) + ∑ i : Fin N, α' i • v i := by
      have h1 : (1 - q) * (∑ j : Fin N, α' j • p j) = 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j _ => by rw [mul_smul_comm, (hpq j).1, smul_zero]
      have h2 : (∑ i : Fin N, v i) * (1 - q) = 0 := by
        rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ => (hv_orth1 i).2
      have h3 : (∑ i : Fin N, v i) * (∑ j : Fin N, α' j • p j) = ∑ i : Fin N, α' i • v i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single i
          (fun j _ hji => by rw [mul_smul_comm, hvp i j, if_neg hji.symm, smul_zero])
          (fun h => (h (Finset.mem_univ i)).elim), mul_smul_comm, hvp i i, if_pos rfl]
      calc Wval * Uinv = (1 - q) * (1 - q) + (1 - q) * (∑ j : Fin N, α' j • p j) +
            ((∑ i : Fin N, v i) * (1 - q) + (∑ i : Fin N, v i) * (∑ j : Fin N, α' j • p j)) := by
              simp only [Wval, Uinv, add_mul, mul_add]; abel
        _ = (1 - q) + ∑ i : Fin N, α' i • v i := by rw [h1q_id, h1, h2, h3, add_zero, zero_add]
    rw [hWU]
    have h1 : (1 - q) * (∑ j : Fin N, star (v j)) = 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j _ => (hv_star_orth j).1
    have h2 : (∑ i : Fin N, α' i • v i) * (1 - q) = 0 := by
      rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ => by rw [smul_mul_assoc, (hv_orth1 i).2, smul_zero]
    have h3 : (∑ i : Fin N, α' i • v i) * (∑ j : Fin N, star (v j)) =
        ∑ i : Fin N, α' (prev i) • p i := by
      rw [Finset.sum_mul]
      calc ∑ i : Fin N, (α' i • v i) * (∑ j : Fin N, star (v j))
          = ∑ i : Fin N, ∑ j : Fin N, α' i • (v i * star (v j)) := Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => smul_mul_assoc ..
        _ = ∑ i : Fin N, α' i • p (next i) := Finset.sum_congr rfl fun i _ => by simp [hv_mul]
        _ = ∑ i : Fin N, α' (prev i) • p i := Fintype.sum_bijective next
              ⟨fun a b h => by rw [← hprev_next a, ← hprev_next b, h],
               fun b => ⟨prev b, hnext_prev b⟩⟩ _ _ (fun a => by rw [hprev_next])
    calc ((1 - q) + ∑ i : Fin N, α' i • v i) * Winv
        = (1 - q) * (1 - q) + (1 - q) * (∑ j : Fin N, star (v j)) +
          ((∑ i : Fin N, α' i • v i) * (1 - q) + (∑ i : Fin N, α' i • v i) * (∑ j : Fin N, star (v j))) := by
            simp only [Winv, add_mul, mul_add]; abel
      _ = (1 - q) + ∑ i : Fin N, α' (prev i) • p i := by rw [h1q_id, h1, h2, h3, add_zero, zero_add]
  have hval_comm : ((U * W * U⁻¹ * W⁻¹ : Eˣ) : E) = Uval * Wval * Uinv * Winv := by
    simp only [Units.val_mul]; rfl
  rw [hval_comm, mul_assoc Uval Wval Uinv, mul_assoc Uval (Wval * Uinv) Winv, hconj]
  have h1 : (1 - q) * (∑ j : Fin N, α' (prev j) • p j) = 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j _ => by rw [mul_smul_comm, (hpq j).1, smul_zero]
  have h2 : (∑ i : Fin N, α i • p i) * (1 - q) = 0 := by
    rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ => by rw [smul_mul_assoc, (hpq i).2, smul_zero]
  have h3 : (∑ i : Fin N, α i • p i) * (∑ j : Fin N, α' (prev j) • p j) = ζ • q := by
    rw [Finset.sum_mul]
    calc ∑ i : Fin N, (α i • p i) * (∑ j : Fin N, α' (prev j) • p j)
        = ∑ i : Fin N, (α i * α' (prev i)) • p i := Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum, Finset.sum_eq_single i
              (fun j _ hji => by rw [smul_mul_assoc, mul_smul_comm, horth i j hji.symm, smul_zero, smul_zero])
              (fun h => (h (Finset.mem_univ i)).elim),
              smul_mul_assoc, mul_smul_comm, smul_smul, (hp i).isIdempotentElem]
      _ = ∑ i : Fin N, ζ • p i := Finset.sum_congr rfl fun i _ => by rw [hα_step i]
      _ = ζ • q := by rw [← Finset.smul_sum, hsum]
  have hres : Uval * ((1 - q) + ∑ i : Fin N, α' (prev i) • p i) = (1 - q) + ζ • q := by
    calc Uval * ((1 - q) + ∑ i : Fin N, α' (prev i) • p i)
        = (1 - q) * (1 - q) + (1 - q) * (∑ j : Fin N, α' (prev j) • p j) +
          ((∑ i : Fin N, α i • p i) * (1 - q) + (∑ i : Fin N, α i • p i) * (∑ j : Fin N, α' (prev j) • p j)) := by
            simp only [Uval, add_mul, mul_add]; abel
      _ = (1 - q) + ζ • q := by rw [h1q_id, h1, h2, h3, add_zero, zero_add]
  simpa only [ζ, N, Nat.cast_pow, Nat.cast_ofNat] using hres

private lemma proj_unit_zpow_val {E : Type*} [CStarAlgebra E] (q : E) (hq : IsStarProjection q)
    (ζ : ℂ) (hζ : ζ ≠ 0) (g : Eˣ) (hg : (g : E) = (1 - q) + ζ • q) (m : ℤ) :
    ((g ^ m : Eˣ) : E) = (1 - q) + (ζ ^ m) • q := by
  have h1q : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.isIdempotentElem, sub_self]
  have hq1 : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq.isIdempotentElem, sub_self]
  have hstep : ∀ a b : ℂ, ((1 - q) + a • q) * ((1 - q) + b • q) = (1 - q) + (a * b) • q := by
    intro a b
    calc ((1 - q) + a • q) * ((1 - q) + b • q)
        = (1 - q) * (1 - q) + (1 - q) * (b • q) + (a • q * (1 - q) + a • q * (b • q)) := by
            simp only [add_mul, mul_add]; abel
      _ = (1 - q) + (a * b) • q := by
            rw [hq.one_sub.isIdempotentElem, mul_smul_comm, h1q, smul_zero, add_zero,
              smul_mul_assoc, hq1, smul_zero, zero_add, smul_mul_assoc, mul_smul_comm, smul_smul,
              hq.isIdempotentElem]
  have hpow_nat : ∀ (u : Eˣ) (c : ℂ), (u : E) = (1 - q) + c • q →
      ∀ n : ℕ, ((u ^ n : Eˣ) : E) = (1 - q) + (c ^ n) • q := by
    intro u c hu n
    induction n with
    | zero => simp [sub_add_cancel]
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ih, hu, hstep, pow_succ]
  have hinv_val : ((g⁻¹ : Eˣ) : E) = (1 - q) + ζ⁻¹ • q := by
    have hmul : (g : E) * ((1 - q) + ζ⁻¹ • q) = 1 := by
      rw [hg, hstep, mul_inv_cancel₀ hζ, one_smul, sub_add_cancel]
    have := congrArg (fun x => ((g⁻¹ : Eˣ) : E) * x) hmul
    rw [mul_one, ← mul_assoc, show ((g⁻¹ : Eˣ) : E) * (g : E) = 1 from by exact_mod_cast g.inv_mul,
      one_mul] at this
    exact this.symm
  cases m with
  | ofNat n => simpa using hpow_nat g ζ hg n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    exact hpow_nat g⁻¹ ζ⁻¹ hinv_val (n + 1)

private lemma list_prod_orth_proj_val {E : Type*} [CStarAlgebra E] {ι : Type*} [DecidableEq ι]
    (R : ι → E) (ω : ι → ℂ) (cf : ι → Eˣ)
    (hR_orth : ∀ p q, p ≠ q → R p * R q = 0)
    (hcf_val : ∀ p, (cf p : E) = (1 - R p) + ω p • R p)
    (s : List ι) (hs : s.Nodup) :
    (((s.map cf).prod : Eˣ) : E) =
      (1 - ∑ p ∈ s.toFinset, R p) + ∑ p ∈ s.toFinset, ω p • R p := by
  induction s with
  | nil => simp
  | cons p t ih =>
    rw [List.nodup_cons] at hs
    have ih' := ih hs.2
    rw [List.map_cons, List.prod_cons, Units.val_mul, hcf_val p, ih', List.toFinset_cons,
      Finset.sum_insert (by simpa using hs.1), Finset.sum_insert (by simpa using hs.1)]
    let Qs := ∑ q ∈ t.toFinset, R q
    let W := ∑ q ∈ t.toFinset, ω q • R q
    have hRpQs : R p * Qs = 0 := by
      simp only [Qs, Finset.mul_sum]
      refine Finset.sum_eq_zero fun q hq => hR_orth p q (fun h => hs.1 (by simpa [h] using hq))
    have hRpW : R p * W = 0 := by
      simp only [W, Finset.mul_sum]
      refine Finset.sum_eq_zero fun q hq => by
        rw [mul_smul_comm, hR_orth p q (fun h => hs.1 (by simpa [h] using hq)), smul_zero]
    have h1Qs : (1 - R p) * (1 - Qs) = 1 - (R p + Qs) := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, hRpQs, sub_zero]; simp only [one_mul]; abel
    have h1W : (1 - R p) * W = W := by rw [sub_mul, one_mul, hRpW, sub_zero]
    have hR1 : R p * (1 - Qs) = R p := by rw [mul_sub, mul_one, hRpQs, sub_zero]
    rw [add_mul, mul_add, mul_add, h1Qs, h1W, smul_mul_assoc, smul_mul_assoc, hR1, hRpW,
      smul_zero, add_zero]
    abel

private lemma pythagoras_finset {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (s : Finset ι) (f : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ⟪∑ i ∈ s, f i, ∑ i ∈ s, f i⟫_ℂ = ∑ i ∈ s, ⟪f i, f i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j hj hji => horth i hi j hj hji.symm)
      (fun h => (h hi).elim)]
  have h2 := congrArg RCLike.re h1
  simpa only [inner_self_eq_norm_sq (𝕜 := ℂ), map_sum] using h2

private lemma norm_sum_orth_proj_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} [Fintype ι]
    (P : ι → H →L[ℂ] H) (hP : ∀ i, IsStarProjection (P i))
    (horth : ∀ i j, i ≠ j → P i * P j = 0)
    (hsum : ∑ i, P i = 1) (c : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C) :
    ‖∑ i, c i • P i‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  have hinner_orth : ∀ i j, i ≠ j → ⟪P i v, P j v⟫_ℂ = 0 := by
    intro i j hij
    rw [selfAdjoint_inner_left (hP i).isSelfAdjoint,
      show P i (P j v) = (P i * P j) v from rfl, horth i j hij]
    simp
  have hsum_v : ∑ i, P i v = v := by
    have := congrArg (fun T : H →L[ℂ] H => T v) hsum
    simpa [FunLike.coe_sum, Finset.sum_apply] using this
  have hpyth : ∑ i, ‖P i v‖ ^ 2 = ‖v‖ ^ 2 := by
    conv_rhs => rw [← hsum_v]
    exact (pythagoras_finset Finset.univ (fun i => P i v) fun i _ j _ hij => hinner_orth i j hij).symm
  have hpyth_c : ‖(∑ i, c i • P i) v‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 * ‖P i v‖ ^ 2 := by
    have heq : (∑ i, c i • P i) v = ∑ i, c i • P i v := by
      simp [FunLike.coe_sum]
    rw [heq, pythagoras_finset Finset.univ (fun i => c i • P i v) fun i _ j _ hij => by
      rw [inner_smul_left, inner_smul_right, hinner_orth i j hij, mul_zero, mul_zero]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul, mul_pow]
  have hle : ‖(∑ i, c i • P i) v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [hpyth_c, mul_pow, ← hpyth, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (c i)]) (hc i))
      (sq_nonneg _)
  exact le_of_sq_le_sq hle (mul_nonneg hC (norm_nonneg v))

private lemma exists_dyadic_root_approx {z : ℂ} {δ : ℝ} {k : ℕ}
    (hk : 2 * Real.pi / (2 ^ k : ℝ) < δ) (hz_close : |1 - ‖z‖| < 2 * δ) :
    ∃ m : ℤ, ‖z - Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (2 ^ k : ℂ))‖ < 3 * δ := by
  let θ : ℝ := Complex.arg z
  let m : ℤ := ⌊θ * (2 ^ k : ℝ) / (2 * Real.pi)⌋
  refine ⟨m, ?_⟩
  let ζ₀ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (2 ^ k : ℂ))
  have hz_polar : z = (‖z‖ : ℂ) * ζ₀ := by
    simpa [ζ₀, θ] using (Complex.norm_mul_exp_arg_mul_I z).symm
  have hd1 : ‖z - ζ₀‖ < 2 * δ := by
    rw [hz_polar, show (‖z‖ : ℂ) * ζ₀ - ζ₀ = ((‖z‖ - 1 : ℝ) : ℂ) * ζ₀ by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖ζ₀‖ = 1 from Complex.norm_exp_ofReal_mul_I θ, mul_one, abs_sub_comm]
    exact hz_close
  have hd2 : ‖ζ₀ - ω‖ < δ := by
    let φ : ℝ := 2 * Real.pi * (m : ℝ) / (2 ^ k : ℝ)
    have hω_eq : ω = Complex.exp ((φ : ℂ) * Complex.I) := by
      simp only [ω, φ]; congr 1; push_cast; ring
    rw [hω_eq]
    have hφ_close : |θ - φ| < δ := by
      have hfl := Int.floor_le (θ * (2 ^ k : ℝ) / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (θ * (2 ^ k : ℝ) / (2 * Real.pi))
      have h2pi : 0 < 2 * Real.pi := by positivity
      have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      have h1 : φ ≤ θ := by
        dsimp only [φ, m]
        rw [div_le_iff₀ h2k]
        have := (le_div_iff₀ h2pi).mp hfl
        linarith
      have h2 : θ - φ < 2 * Real.pi / (2 ^ k : ℝ) := by
        dsimp only [φ, m]
        have := (div_lt_iff₀ h2pi).mp hlt
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2k]
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      exact lt_trans h2 hk
    have hlip : ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I)‖ ≤ |θ - φ| := by
      have hdiff_eq : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I) =
          Complex.exp ((φ : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hdiff_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ - φ)
    exact lt_of_le_of_lt hlip hφ_close
  calc ‖z - ω‖ = ‖(z - ζ₀) + (ζ₀ - ω)‖ := by abel_nf
    _ ≤ ‖z - ζ₀‖ + ‖ζ₀ - ω‖ := norm_add_le _ _
    _ < 2 * δ + δ := add_lt_add hd1 hd2
    _ = 3 * δ := by ring

private lemma unitary_mem_closure_commutator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (hII : TypeII₁ M)
    (u : M.toStarSubalgebraˣ) (hu : star (u : M.toStarSubalgebra) * (u : M.toStarSubalgebra) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ commutator M.toStarSubalgebraˣ,
      ‖(u : M.toStarSubalgebra) - (c : M.toStarSubalgebra)‖ < ε := by
  classical
  let A := M.toStarSubalgebra
  have hu_right : (u : A) * star (u : A) = 1 := hII.1 u hu
  let h₁ : A := (1 / 2 : ℂ) • ((u : A) + star (u : A))
  let h₂ : A := (-(Complex.I / 2)) • ((u : A) - star (u : A))
  have hh₁_sa : IsSelfAdjoint h₁ := by
    simp only [IsSelfAdjoint, h₁, star_smul, star_add, star_star, add_comm]
    congr 1; simp
  have hh₂_sa : IsSelfAdjoint h₂ := by
    simp only [IsSelfAdjoint, h₂, star_smul, star_sub, star_star]
    rw [show star (-(Complex.I / 2)) = Complex.I / 2 by simp; ring,
      show star (u : A) - (u : A) = -((u : A) - star (u : A)) by abel, smul_neg, neg_smul]
  have hu_eq : (u : A) = h₁ + Complex.I • h₂ := by
    simp only [h₁, h₂, smul_smul]
    have hI : Complex.I * -(Complex.I / 2) = 1 / 2 := by
      rw [mul_neg, mul_div_assoc', Complex.I_mul_I]; ring
    rw [hI, smul_add, smul_sub]
    calc (u : A) = (1 / 2 : ℂ) • (u : A) + (1 / 2 : ℂ) • (u : A) := by
          rw [← add_smul]; norm_num
      _ = (1 / 2 : ℂ) • (u : A) + (1 / 2 : ℂ) • star (u : A) +
          ((1 / 2 : ℂ) • (u : A) - (1 / 2 : ℂ) • star (u : A)) := by abel
  have hcomm12 : Commute h₁ h₂ := by
    have hcu : Commute (u : A) (star (u : A)) := hu_right.trans hu.symm
    have h1 : Commute ((u : A) + star (u : A)) ((u : A) - star (u : A)) := by
      change ((u : A) + star (u : A)) * ((u : A) - star (u : A)) =
        ((u : A) - star (u : A)) * ((u : A) + star (u : A))
      rw [add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add, hcu.eq]
      abel
    exact (h1.smul_left _).smul_right _
  let δ : ℝ := min (ε / 6) (1 / 8)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨n₁, P, a, hP_proj, hP_orth, hP_sum, hP_comm, hP_app⟩ :=
    approx_selfAdjoint_by_projections M h₁ hh₁_sa hδ
  obtain ⟨n₂, Q, b, hQ_proj, hQ_orth, hQ_sum, hQ_comm, hQ_app⟩ :=
    approx_selfAdjoint_by_projections M h₂ hh₂_sa hδ
  have hPQ_comm : ∀ i j, Commute (P i) (Q j) := fun i j =>
    hQ_comm (P i) (hP_proj i).isSelfAdjoint (hP_comm h₂ hh₂_sa hcomm12.symm i).symm j
  let R : Fin n₁ × Fin n₂ → A := fun p => P p.1 * Q p.2
  have hR_proj : ∀ p, IsStarProjection (R p) := fun p => by
    refine ⟨?_, ?_⟩
    · calc P p.1 * Q p.2 * (P p.1 * Q p.2)
          = P p.1 * (Q p.2 * P p.1) * Q p.2 := by simp only [mul_assoc]
        _ = P p.1 * (P p.1 * Q p.2) * Q p.2 := by rw [← (hPQ_comm p.1 p.2).eq]
        _ = (P p.1 * P p.1) * (Q p.2 * Q p.2) := by simp only [mul_assoc]
        _ = P p.1 * Q p.2 := by rw [(hP_proj p.1).isIdempotentElem, (hQ_proj p.2).isIdempotentElem]
    · change star (P p.1 * Q p.2) = P p.1 * Q p.2
      rw [star_mul, (hP_proj p.1).isSelfAdjoint.star_eq, (hQ_proj p.2).isSelfAdjoint.star_eq,
        (hPQ_comm p.1 p.2).eq]
  have hR_orth : ∀ p q, p ≠ q → R p * R q = 0 := by
    intro p q hpq
    calc P p.1 * Q p.2 * (P q.1 * Q q.2)
        = P p.1 * (Q p.2 * P q.1) * Q q.2 := by simp only [mul_assoc]
      _ = P p.1 * (P q.1 * Q p.2) * Q q.2 := by rw [← (hPQ_comm q.1 p.2).eq]
      _ = (P p.1 * P q.1) * (Q p.2 * Q q.2) := by simp only [mul_assoc]
      _ = 0 := by
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1 h)
          rw [hQ_orth p.2 q.2 h2, mul_zero]
        · rw [hP_orth p.1 q.1 h1, zero_mul]
  have hR_sum : ∑ p : Fin n₁ × Fin n₂, R p = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [R, ← Finset.mul_sum, hQ_sum, mul_one, hP_sum]
  let z : Fin n₁ × Fin n₂ → ℂ := fun p => (a p.1 : ℂ) + Complex.I * (b p.2 : ℂ)
  have hu_approx : ‖(u : A) - ∑ p, z p • R p‖ < 2 * δ := by
    have hsum1 : ∑ p : Fin n₁ × Fin n₂, (a p.1 : ℂ) • R p = ∑ i, a i • P i := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [R, ← Finset.smul_sum, ← Finset.mul_sum, hQ_sum, mul_one]
      exact Complex.coe_smul (a i) (P i)
    have hsum2 : ∑ p : Fin n₁ × Fin n₂, (Complex.I * (b p.2 : ℂ)) • R p =
        Complex.I • ∑ j, b j • Q j := by
      rw [Fintype.sum_prod_type_right, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [R, ← Finset.smul_sum, ← Finset.sum_mul, hP_sum, one_mul, mul_smul]
      rw [Complex.coe_smul (b j) (Q j)]
    have hsplit : (u : A) - ∑ p, z p • R p =
        (h₁ - ∑ i, a i • P i) + Complex.I • (h₂ - ∑ j, b j • Q j) := by
      simp only [z, add_smul, Finset.sum_add_distrib, hsum1, hsum2, hu_eq, smul_sub]
      abel
    rw [hsplit]
    calc ‖(h₁ - ∑ i, a i • P i) + Complex.I • (h₂ - ∑ j, b j • Q j)‖
        ≤ ‖h₁ - ∑ i, a i • P i‖ + ‖Complex.I • (h₂ - ∑ j, b j • Q j)‖ := norm_add_le _ _
      _ = ‖h₁ - ∑ i, a i • P i‖ + ‖h₂ - ∑ j, b j • Q j‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      _ < δ + δ := add_lt_add hP_app hQ_app
      _ = 2 * δ := by ring
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * Real.pi / (2 ^ k : ℝ) < δ := by
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * Real.pi / δ)
    refine ⟨k, ?_⟩
    have hpow : (k : ℝ) < (2 ^ k : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    have h2pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    rw [div_lt_iff₀ h2pos]
    have := (div_lt_iff₀ hδ).mp hk
    nlinarith
  have hω_exists : ∀ p : Fin n₁ × Fin n₂, ∃ m : ℤ,
      R p ≠ 0 → ‖z p - Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (2 ^ k : ℂ))‖ < 3 * δ := by
    intro p
    by_cases hRp : R p = 0
    · exact ⟨0, fun h => (h hRp).elim⟩
    · have hnorm_Rp : ‖R p‖ = 1 := by
        have hsq : ‖R p‖ ^ 2 = ‖R p‖ := by
          rw [sq, ← CStarRing.norm_star_mul_self, (hR_proj p).isSelfAdjoint.star_eq,
            (hR_proj p).isIdempotentElem]
        have hpos : 0 < ‖R p‖ := norm_pos_iff.mpr hRp
        nlinarith
      have hnorm_uRp : ‖(u : A) * R p‖ = 1 := by
        have hsq : ‖(u : A) * R p‖ ^ 2 = 1 := by
          rw [sq, ← CStarRing.norm_star_mul_self, star_mul, mul_assoc, ← mul_assoc (star (u : A)),
            hu, one_mul, (hR_proj p).isSelfAdjoint.star_eq, (hR_proj p).isIdempotentElem,
            hnorm_Rp]
        nlinarith [norm_nonneg ((u : A) * R p)]
      have hdiff_Rp : ‖((u : A) - z p • (1 : A)) * R p‖ < 2 * δ := by
        have heq : ((u : A) - ∑ q, z q • R q) * R p = ((u : A) - z p • (1 : A)) * R p := by
          rw [sub_mul, sub_mul, Finset.sum_mul, Finset.sum_eq_single p
            (fun q _ hqp => by rw [smul_mul_assoc, hR_orth q p hqp, smul_zero])
            (fun h => (h (Finset.mem_univ p)).elim), smul_mul_assoc, smul_mul_assoc,
            (hR_proj p).isIdempotentElem, one_mul]
        rw [← heq]
        calc ‖((u : A) - ∑ q, z q • R q) * R p‖
            ≤ ‖(u : A) - ∑ q, z q • R q‖ * ‖R p‖ := norm_mul_le _ _
          _ = ‖(u : A) - ∑ q, z q • R q‖ := by rw [hnorm_Rp, mul_one]
          _ < 2 * δ := hu_approx
      have hz_close : |1 - ‖z p‖| < 2 * δ := by
        have h1 : ‖z p • R p‖ = ‖z p‖ := by rw [norm_smul, hnorm_Rp, mul_one]
        have h2 : (u : A) * R p - z p • R p = ((u : A) - z p • (1 : A)) * R p := by
          rw [sub_mul, smul_mul_assoc, one_mul]
        have h3 := abs_norm_sub_norm_le ((u : A) * R p) (z p • R p)
        rw [hnorm_uRp, h1, h2] at h3
        exact lt_of_le_of_lt h3 hdiff_Rp
      obtain ⟨m, hm⟩ := exists_dyadic_root_approx hk hz_close
      exact ⟨m, fun _ => hm⟩
  choose m hm using hω_exists
  let ω : Fin n₁ × Fin n₂ → ℂ := fun p =>
    Complex.exp (2 * Real.pi * Complex.I * (m p : ℂ) / (2 ^ k : ℂ))
  have hfactor : ∀ p, ∃ c : Aˣ, c ∈ commutator Aˣ ∧ (c : A) = (1 - R p) + ω p • R p := by
    intro p
    obtain ⟨g, hg_comm, hg_val⟩ := dyadic_proj_mem_commutator hII.2 (R p) (hR_proj p) k
    refine ⟨g ^ (m p), Subgroup.zpow_mem _ hg_comm (m p), ?_⟩
    have hz := proj_unit_zpow_val (R p) (hR_proj p)
      (Complex.exp (2 * Real.pi * Complex.I / (2 ^ k : ℂ))) (Complex.exp_ne_zero _) g hg_val (m p)
    have hω_eq : (Complex.exp (2 * Real.pi * Complex.I / (2 ^ k : ℂ))) ^ (m p) = ω p := by
      dsimp only [ω]; rw [← Complex.exp_int_mul]; congr 1; ring
    rwa [hω_eq] at hz
  choose cf hcf_mem hcf_val using hfactor
  let l : List (Fin n₁ × Fin n₂) := Finset.univ.toList
  let C : Aˣ := (l.map cf).prod
  have hC_mem : C ∈ commutator Aˣ :=
    Subgroup.list_prod_mem _ fun x hx => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      exact hcf_mem p
  have hC_val : (C : A) = ∑ p : Fin n₁ × Fin n₂, ω p • R p := by
    have h := list_prod_orth_proj_val R ω cf hR_orth hcf_val l (Finset.nodup_toList _)
    have hfin : l.toFinset = Finset.univ := by ext p; simp [l]
    rw [hfin, hR_sum, sub_self, zero_add] at h
    exact h
  refine ⟨C, hC_mem, ?_⟩
  rw [hC_val]
  have hdiff2 : ‖∑ p, z p • R p - ∑ p, ω p • R p‖ ≤ 3 * δ := by
    rw [← Finset.sum_sub_distrib]
    have hrewrite : ∑ p, (z p • R p - ω p • R p) =
        ∑ p, (if R p = 0 then (0 : ℂ) else z p - ω p) • R p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with h0
      · simp [h0]
      · rw [sub_smul]
    rw [hrewrite]
    have hcoe : ((∑ p, (if R p = 0 then (0 : ℂ) else z p - ω p) • R p : A) : H →L[ℂ] H) =
        ∑ p, (if R p = 0 then (0 : ℂ) else z p - ω p) • (R p : H →L[ℂ] H) := by
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    change ‖((∑ p, (if R p = 0 then (0 : ℂ) else z p - ω p) • R p : A) : H →L[ℂ] H)‖ ≤ 3 * δ
    rw [hcoe]
    refine norm_sum_orth_proj_le (fun p => (R p : H →L[ℂ] H))
      (fun p => ⟨congrArg Subtype.val (hR_proj p).isIdempotentElem,
        congrArg Subtype.val (hR_proj p).isSelfAdjoint⟩)
      (fun p q hpq => congrArg Subtype.val (hR_orth p q hpq))
      (by rw [← AddSubmonoidClass.coe_finsetSum, hR_sum]; rfl)
      (fun p => if R p = 0 then 0 else z p - ω p) (by positivity) fun p => ?_
    split_ifs with h0
    · simp; positivity
    · exact (hm p h0).le
  calc ‖(u : A) - ∑ p, ω p • R p‖
      = ‖((u : A) - ∑ p, z p • R p) + (∑ p, z p • R p - ∑ p, ω p • R p)‖ := by congr 1; abel
    _ ≤ ‖(u : A) - ∑ p, z p • R p‖ + ‖∑ p, z p • R p - ∑ p, ω p • R p‖ := norm_add_le _ _
    _ < 2 * δ + 3 * δ := add_lt_add_of_lt_of_le hu_approx hdiff2
    _ = 5 * δ := by ring
    _ < ε := by
      have : δ ≤ ε / 6 := min_le_left _ _
      linarith

private lemma continuous_hom_unitary_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (hII : TypeII₁ M)
    (D : M.toStarSubalgebraˣ →* ℂ) (hD : Continuous D)
    (u : M.toStarSubalgebraˣ) (hu : star (u : M.toStarSubalgebra) * (u : M.toStarSubalgebra) = 1) :
    D u = 1 := by
  let A := M.toStarSubalgebra
  have hD_comm : ∀ c ∈ commutator Aˣ, D c = 1 := by
    let D' : Aˣ →* ℂˣ :=
      { toFun := fun x => Units.mk0 (D x) (fun h0 => by
          have h1 : D x * D x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
          rw [h0, zero_mul] at h1
          exact zero_ne_one h1)
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp }
    have hle : commutator Aˣ ≤ D'.ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨x, y, rfl⟩
      change D' (x * y * x⁻¹ * y⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (D' x) (D' y),
        mul_assoc (D' y), mul_inv_cancel, mul_one, mul_inv_cancel]
    intro c hc
    exact congrArg Units.val (hle hc)
  have hex : ∀ n : ℕ, ∃ c ∈ commutator Aˣ, ‖(u : A) - (c : A)‖ < 1 / ((n : ℝ) + 1) :=
    fun n => unitary_mem_closure_commutator M hII u hu (by positivity)
  choose c hc_mem hc_dist using hex
  have ht_val : Tendsto (fun n : ℕ => (c n : A)) atTop (𝓝 (u : A)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine lt_trans (hc_dist n) ?_
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 / ε < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have := (div_lt_iff₀ hε).mp h1
    linarith
  have ht_inv : Tendsto (fun n : ℕ => (((c n)⁻¹ : Aˣ) : A)) atTop (𝓝 ((u⁻¹ : Aˣ) : A)) := by
    have h1 := (NormedRing.inverse_continuousAt u).tendsto.comp ht_val
    simpa only [Function.comp_def, Ring.inverse_unit] using h1
  have ht_units : Tendsto c atTop (𝓝 u) := by
    rw [(Units.isInducing_embedProduct (M := A)).tendsto_nhds_iff]
    exact ht_val.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp ht_inv)
  have ht_D : Tendsto (fun n => D (c n)) atTop (𝓝 (D u)) := (hD.tendsto u).comp ht_units
  have hconst : (fun n => D (c n)) = fun _ => (1 : ℂ) := funext fun n => hD_comm (c n) (hc_mem n)
  rw [hconst] at ht_D
  exact tendsto_nhds_unique ht_D tendsto_const_nhds

private lemma polar_unitary_decomp {E : Type*} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] (a : Eˣ) :
    ∃ (u hUnit : Eˣ), a = u * hUnit ∧ star (u : E) * (u : E) = 1 ∧
      IsStrictlyPositive (hUnit : E) := by
  have ha_pos : IsStrictlyPositive (star (a : E) * (a : E)) :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mpr ⟨a, a.isUnit, rfl⟩
  have hsq_pos : IsStrictlyPositive (CFC.sqrt (star (a : E) * (a : E))) := ha_pos.sqrt
  obtain ⟨hUnit, hhUnit⟩ := hsq_pos.isUnit
  let u : Eˣ := a * hUnit⁻¹
  have hh_sa : IsSelfAdjoint (hUnit : E) := by rw [hhUnit]; exact hsq_pos.isSelfAdjoint
  have hhinv_sa : IsSelfAdjoint ((hUnit⁻¹ : Eˣ) : E) := by
    change star ((hUnit⁻¹ : Eˣ) : E) = ((hUnit⁻¹ : Eˣ) : E)
    have hmul1 : (hUnit : E) * ((hUnit⁻¹ : Eˣ) : E) = 1 := by exact_mod_cast hUnit.mul_inv
    have h1 : star ((hUnit⁻¹ : Eˣ) : E) * (hUnit : E) = 1 := by
      rw [← hh_sa.star_eq, ← star_mul, hmul1, star_one]
    have h2 := congrArg (· * ((hUnit⁻¹ : Eˣ) : E)) h1
    simpa [mul_assoc, hmul1] using h2
  have hh_sq : (hUnit : E) * (hUnit : E) = star (a : E) * (a : E) := by
    rw [hhUnit, CFC.sqrt_mul_sqrt_self _ ha_pos.nonneg]
  have hinv_mul : ((hUnit⁻¹ : Eˣ) : E) * (hUnit : E) = 1 := by exact_mod_cast hUnit.inv_mul
  have hmul_inv : (hUnit : E) * ((hUnit⁻¹ : Eˣ) : E) = 1 := by exact_mod_cast hUnit.mul_inv
  have hu_unitary : star (u : E) * (u : E) = 1 := by
    calc star (u : E) * (u : E)
        = ((hUnit⁻¹ : Eˣ) : E) * (star (a : E) * (a : E)) * ((hUnit⁻¹ : Eˣ) : E) := by
            simp only [u, Units.val_mul, star_mul, hhinv_sa.star_eq, mul_assoc]
      _ = (((hUnit⁻¹ : Eˣ) : E) * (hUnit : E)) * ((hUnit : E) * ((hUnit⁻¹ : Eˣ) : E)) := by
            rw [← hh_sq]; simp only [mul_assoc]
      _ = 1 := by rw [hinv_mul, hmul_inv, one_mul]
  exact ⟨u, hUnit, by simp [u], hu_unitary, by rwa [hhUnit]⟩

/-! Section 5: Holomorphic triviality -/

private lemma holomorphic_hom_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (hII : TypeII₁ M)
    (D : M.toStarSubalgebraˣ →* ℂ) (f : M.toStarSubalgebra → ℂ)
    (hf : ∀ u : M.toStarSubalgebraˣ, f (u : M.toStarSubalgebra) = D u)
    (hdiff : ∀ u : M.toStarSubalgebraˣ, DifferentiableAt ℂ f (u : M.toStarSubalgebra)) :
    ∀ u : M.toStarSubalgebraˣ, D u = 1 := by
  let A := M.toStarSubalgebra
  haveI := starOrderedRingSubalgebra M
  letI := normedAlgebraRat (E := A)
  have hD_cont : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro u
    have h1 : ContinuousAt (fun x : Aˣ => f (x : A)) u :=
      (hdiff u).continuousAt.comp Units.continuous_val.continuousAt
    have hEq : (fun x : Aˣ => f (x : A)) = D := funext hf
    rwa [hEq] at h1
  let L : A →L[ℂ] ℂ := fderiv ℂ f 1
  have hL_fderiv : HasFDerivAt f L 1 := (hdiff 1).hasFDerivAt
  have hexp_law : ∀ (x : A) (u : Aˣ), (u : A) = NormedSpace.exp x → D u = Complex.exp (L x) := by
    intro x u hu
    let expU : ℂ → Aˣ := fun z =>
      ⟨NormedSpace.exp (z • x), NormedSpace.exp (-(z • x)),
        by rw [← NormedSpace.exp_add_of_commute (Commute.neg_right rfl), add_neg_cancel,
            NormedSpace.exp_zero],
        by rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
            NormedSpace.exp_zero]⟩
    let g : ℂ → ℂ := fun z => f (NormedSpace.exp (z • x))
    have hg_eq : ∀ z, g z = D (expU z) := fun z => hf (expU z)
    have hg_zero : g 0 = 1 := by
      have h0 : expU 0 = 1 := by apply Units.ext; simp [expU, NormedSpace.exp_zero]
      rw [hg_eq, h0, map_one]
    have hg_add : ∀ z w, g (z + w) = g z * g w := by
      intro z w
      rw [hg_eq, hg_eq, hg_eq, ← map_mul]
      congr 1; apply Units.ext
      change NormedSpace.exp ((z + w) • x) = NormedSpace.exp (z • x) * NormedSpace.exp (w • x)
      rw [add_smul, NormedSpace.exp_add_of_commute (Commute.smul_left (Commute.smul_right rfl _) _)]
    have hg_deriv0 : HasDerivAt g (L x) 0 := by
      have hd : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • x)) x 0 := by
        simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℂ) x 0
      have hL0 : HasFDerivAt f L (NormedSpace.exp ((0 : ℂ) • x)) := by
        simpa [NormedSpace.exp_zero] using hL_fderiv
      exact hL0.comp_hasDerivAt (0 : ℂ) hd
    have hg_deriv : ∀ z : ℂ, HasDerivAt g (g z * L x) z := by
      intro z
      have hshift : HasDerivAt (fun w : ℂ => g z * g (w - z)) (g z * L x) z := by
        have h1 : HasDerivAt (fun w : ℂ => w - z) 1 z := (hasDerivAt_id z).sub_const z
        have h0' : HasDerivAt g (L x) (z - z) := by simpa [sub_self] using hg_deriv0
        have h2 : HasDerivAt (fun w : ℂ => g (w - z)) (L x) z := by
          have hc := HasDerivAt.comp (h := fun w : ℂ => w - z) z h0' h1
          rw [mul_one] at hc
          exact hc
        exact h2.const_mul (g z)
      refine hshift.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      change g w = g z * g (w - z)
      rw [← hg_add, add_sub_cancel]
    let φ : ℂ → ℂ := fun z => g z * Complex.exp (-(z * L x))
    have hφ_deriv : ∀ z : ℂ, HasDerivAt φ 0 z := by
      intro z
      have he : HasDerivAt (fun w : ℂ => Complex.exp (-(w * L x)))
          (Complex.exp (-(z * L x)) * (-L x)) z := by
        have h1 : HasDerivAt (fun w : ℂ => -(w * L x)) (-L x) z := by
          have := ((hasDerivAt_id z).mul_const (L x)).neg
          change HasDerivAt (fun w : ℂ => -(w * L x)) (-(1 * L x)) z at this
          simpa using this
        simpa using h1.cexp
      have hm := (hg_deriv z).mul he
      have hzero : g z * L x * Complex.exp (-(z * L x)) +
          g z * (Complex.exp (-(z * L x)) * -L x) = 0 := by ring
      rwa [hzero] at hm
    have hφ_const : φ 1 = φ 0 :=
      is_const_of_deriv_eq_zero (fun z => (hφ_deriv z).differentiableAt)
        (fun z => (hφ_deriv z).deriv) 1 0
    have h1 : g 1 * Complex.exp (-L x) = 1 := by
      simpa [φ, hg_zero, Complex.exp_zero] using hφ_const
    have hg1 : g 1 = Complex.exp (L x) := by
      have := congrArg (· * Complex.exp (L x)) h1
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, one_mul] at this
      exact this
    have hu_eq : u = expU 1 := by
      apply Units.ext; simp [expU, hu]
    rw [hu_eq, ← hg_eq 1, hg1]
  have hL_conj : ∀ (u : Aˣ) (x : A), L ((u : A) * x * ((u⁻¹ : Aˣ) : A)) = L x := by
    intro u x
    let g₁ : ℂ → ℂ := fun z => Complex.exp (z * L ((u : A) * x * ((u⁻¹ : Aˣ) : A)))
    let g₂ : ℂ → ℂ := fun z => Complex.exp (z * L x)
    have hEq : g₁ = g₂ := by
      funext z
      let exp1 : Aˣ :=
        ⟨NormedSpace.exp (z • x), NormedSpace.exp (-(z • x)),
          by rw [← NormedSpace.exp_add_of_commute (Commute.neg_right rfl), add_neg_cancel,
              NormedSpace.exp_zero],
          by rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
              NormedSpace.exp_zero]⟩
      have hconj_exp : ((u * exp1 * u⁻¹ : Aˣ) : A) =
          NormedSpace.exp (z • ((u : A) * x * ((u⁻¹ : Aˣ) : A))) := by
        have hsmul : z • ((u : A) * x * ((u⁻¹ : Aˣ) : A)) =
            (u : A) * (z • x) * ((u⁻¹ : Aˣ) : A) := by
          rw [mul_smul_comm, smul_mul_assoc]
        rw [hsmul, NormedSpace.exp_units_conj u (z • x)]
        rfl
      have hL1 := hexp_law (z • ((u : A) * x * ((u⁻¹ : Aˣ) : A))) (u * exp1 * u⁻¹) hconj_exp
      have hL2 := hexp_law (z • x) exp1 rfl
      have hD_conj : D (u * exp1 * u⁻¹) = D exp1 := by
        rw [map_mul, map_mul, mul_comm (D u * D exp1), ← mul_assoc, ← map_mul, inv_mul_cancel,
          map_one, one_mul]
      rw [hD_conj, hL2] at hL1
      simpa [g₁, g₂, map_smul, smul_eq_mul] using hL1.symm
    have hd1 : HasDerivAt g₁ (L ((u : A) * x * ((u⁻¹ : Aˣ) : A))) 0 := by
      have h1 : HasDerivAt (fun z : ℂ => z * L ((u : A) * x * ((u⁻¹ : Aˣ) : A)))
          (L ((u : A) * x * ((u⁻¹ : Aˣ) : A))) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).mul_const _
      simpa [g₁] using h1.cexp
    have hd2 : HasDerivAt g₂ (L x) 0 := by
      have h1 : HasDerivAt (fun z : ℂ => z * L x) (L x) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).mul_const _
      simpa [g₂] using h1.cexp
    rw [hEq] at hd1
    exact hd1.unique hd2
  have hL_cyclic : ∀ a b : A, L (a * b) = L (b * a) := by
    intro a b
    let φ : ℂ → ℂ := fun z => L (NormedSpace.exp (z • a) * b * NormedSpace.exp (-(z • a)))
    have hφ_const : φ = fun _ => L b := by
      funext z
      let uz : Aˣ :=
        ⟨NormedSpace.exp (z • a), NormedSpace.exp (-(z • a)),
          by rw [← NormedSpace.exp_add_of_commute (Commute.neg_right rfl), add_neg_cancel,
              NormedSpace.exp_zero],
          by rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
              NormedSpace.exp_zero]⟩
      exact hL_conj uz b
    have hd_path : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • a) * b * NormedSpace.exp (-(z • a)))
        (a * b - b * a) 0 := by
      have h1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • a)) a 0 := by
        simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℂ) a 0
      have h2 : HasDerivAt (fun z : ℂ => NormedSpace.exp (-(z • a))) (-a) 0 := by
        have : (fun z : ℂ => NormedSpace.exp (-(z • a))) =
            fun z : ℂ => NormedSpace.exp (z • (-a)) := by ext z; rw [smul_neg]
        rw [this]
        simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℂ) (-a) 0
      have hm := (h1.mul_const b).mul h2
      have hval : a * b * NormedSpace.exp (-((0 : ℂ) • a)) +
          NormedSpace.exp ((0 : ℂ) • a) * b * -a = a * b - b * a := by
        rw [zero_smul, neg_zero, NormedSpace.exp_zero, mul_one, one_mul, mul_neg, sub_eq_add_neg]
      rwa [hval] at hm
    have hd1 : HasDerivAt φ (L (a * b - b * a)) 0 := L.hasFDerivAt.comp_hasDerivAt 0 hd_path
    have hd2 : HasDerivAt φ 0 0 := by rw [hφ_const]; exact hasDerivAt_const 0 (L b)
    have h0 := hd1.unique hd2
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hL_proj : ∀ p : A, IsStarProjection p → L p = 0 :=
    trace_proj_eq_zero hII.2 L hL_cyclic D hexp_law
  have hL_sa : ∀ T : A, IsSelfAdjoint T → L T = 0 := by
    intro T hT
    by_contra hne
    have hpos : 0 < ‖L T‖ := norm_pos_iff.mpr hne
    have hLnorm : 0 < ‖L‖ + 1 := by positivity
    obtain ⟨n, P, c, hP_proj, _, _, _, happ⟩ :=
      approx_selfAdjoint_by_projections M T hT (ε := ‖L T‖ / (‖L‖ + 1)) (by positivity)
    have hLsum : L (∑ i : Fin n, c i • P i) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show c i • P i = (c i : ℂ) • P i from (Complex.coe_smul ..).symm, map_smul,
        hL_proj (P i) (hP_proj i), smul_zero]
    have hbound : ‖L T‖ ≤ ‖L‖ * ‖T - ∑ i, c i • P i‖ := by
      rw [show L T = L (T - ∑ i, c i • P i) by rw [map_sub, hLsum, sub_zero]]
      exact L.le_opNorm _
    have hlt : ‖L‖ * ‖T - ∑ i, c i • P i‖ < ‖L T‖ := by
      calc ‖L‖ * ‖T - ∑ i, c i • P i‖
          ≤ (‖L‖ + 1) * ‖T - ∑ i, c i • P i‖ := by nlinarith [norm_nonneg (T - ∑ i, c i • P i)]
        _ < (‖L‖ + 1) * (‖L T‖ / (‖L‖ + 1)) := mul_lt_mul_of_pos_left happ hLnorm
        _ = ‖L T‖ := mul_div_cancel₀ _ hLnorm.ne'
    linarith
  have hL_zero : ∀ x : A, L x = 0 := by
    intro x
    let h₁ : A := (1 / 2 : ℂ) • (x + star x)
    let h₂ : A := (-(Complex.I / 2)) • (x - star x)
    have hh₁ : IsSelfAdjoint h₁ := by
      simp only [IsSelfAdjoint, h₁, star_smul, star_add, star_star, add_comm]
      congr 1; simp
    have hh₂ : IsSelfAdjoint h₂ := by
      simp only [IsSelfAdjoint, h₂, star_smul, star_sub, star_star]
      rw [show star (-(Complex.I / 2)) = Complex.I / 2 by simp; ring,
        show star x - x = -(x - star x) by abel, smul_neg, neg_smul]
    have hx : x = h₁ + Complex.I • h₂ := by
      simp only [h₁, h₂, smul_smul]
      have hI : Complex.I * -(Complex.I / 2) = 1 / 2 := by
        rw [mul_neg, mul_div_assoc', Complex.I_mul_I]; ring
      rw [hI, smul_add, smul_sub]
      calc x = (1 / 2 : ℂ) • x + (1 / 2 : ℂ) • x := by rw [← add_smul]; norm_num
        _ = (1 / 2 : ℂ) • x + (1 / 2 : ℂ) • star x + ((1 / 2 : ℂ) • x - (1 / 2 : ℂ) • star x) := by abel
    have hL1 : L h₁ = 0 := hL_sa h₁ hh₁
    have hL2 : L h₂ = 0 := hL_sa h₂ hh₂
    rw [hx, map_add, hL1, zero_add, map_smul, hL2, smul_zero]
  intro a
  obtain ⟨u, hUnit, ha_eq, hu_unitary, hh_pos⟩ := polar_unitary_decomp a
  have hDu : D u = 1 := continuous_hom_unitary_eq_one M hII D hD_cont u hu_unitary
  have hDh : D hUnit = 1 := by
    have hexp : (hUnit : A) = NormedSpace.exp (CFC.log (hUnit : A)) :=
      (CFC.exp_log (hUnit : A) hh_pos).symm
    rw [hexp_law (CFC.log (hUnit : A)) hUnit hexp, hL_zero, Complex.exp_zero]
  rw [ha_eq, map_mul, hDu, hDh, one_mul]

end OMA.P_mo_302691_c3

open OMA.S_mo_302691_c3 OMA.P_mo_302691_c3
open scoped ComplexOrder NNReal

theorem OMA.solution : type_of% @OMA.S_mo_302691_c3.main := by
  intro H _ _ _ M hII τ hcyc hpos hne
  let A := M.toStarSubalgebra
  haveI := starOrderedRingSubalgebra M
  have hlog_cont : Continuous (fun u : Aˣ => CFC.log (star (u : A) * (u : A))) := by
    refine CFC.continuousOn_log.comp_continuous
      (Units.continuous_val.star.mul Units.continuous_val) fun u => ?_
    exact ⟨IsSelfAdjoint.star_mul_self (u : A), u.isUnit.star.mul u.isUnit⟩
  have hdet_cont : Continuous (fugledeKadisonDet τ) := by
    unfold fugledeKadisonDet
    exact Real.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_re.comp (τ.continuous.comp hlog_cont)))
  have hlog_add : ∀ a b : Aˣ,
      (τ (CFC.log (star ((a * b : Aˣ) : A) * ((a * b : Aˣ) : A)))).re =
        (τ (CFC.log (star (a : A) * (a : A)))).re +
        (τ (CFC.log (star (b : A) * (b : A)))).re := by
    intro a b
    have h := congrArg Complex.re (trace_log_mul_add τ hcyc a b)
    simpa using h
  have hdet_mul : ∀ a b : Aˣ,
      fugledeKadisonDet τ (a * b) = fugledeKadisonDet τ a * fugledeKadisonDet τ b := by
    intro a b
    simp only [fugledeKadisonDet, hlog_add, mul_add, Real.exp_add]
  have hD_exists : ∃ D : Aˣ →* ℂ, Continuous D ∧
      ∃ u : Aˣ, D u ∉ Set.range (fun t : ℝ≥0 => (t : ℂ)) := by
    let D : Aˣ →* ℂ :=
      { toFun := fun u => Complex.exp
          ((((1 / 2 : ℝ) * (τ (CFC.log (star (u : A) * (u : A)))).re : ℝ) : ℂ) * Complex.I)
        map_one' := by simp [CFC.log_one]
        map_mul' := fun a b => by
          simp only [hlog_add, mul_add, ← Complex.exp_add]
          congr 1; push_cast; ring }
    have hD_cont : Continuous D :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (Complex.continuous_re.comp (τ.continuous.comp hlog_cont)))).mul
          continuous_const)
    have hτ1_nonneg : (0 : ℂ) ≤ τ 1 := by
      simpa using hpos 1
    have hτ1_re_pos : 0 < (τ 1).re := by
      have hre : 0 ≤ (τ 1).re := (Complex.le_def.mp hτ1_nonneg).1
      have him : (τ 1).im = 0 := ((Complex.le_def.mp hτ1_nonneg).2).symm
      refine lt_of_le_of_ne hre fun h0 => hne ?_
      exact Complex.ext h0.symm him
    let t : ℝ := Real.exp (Real.pi / (τ 1).re)
    have ht_pos : 0 < t := Real.exp_pos _
    let u : Aˣ :=
      ⟨t • (1 : A), t⁻¹ • (1 : A),
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ ht_pos.ne', one_mul, one_smul],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ ht_pos.ne', one_mul, one_smul]⟩
    refine ⟨D, hD_cont, u, ?_⟩
    have hDu : D u = -1 := by
      change Complex.exp
        ((((1 / 2 : ℝ) * (τ (CFC.log (star (t • (1 : A)) * (t • (1 : A))))).re : ℝ) : ℂ) * Complex.I) = -1
      have hst : star (t • (1 : A)) * (t • (1 : A)) = (t ^ 2) • (1 : A) := by
        rw [star_smul, star_one, star_trivial, smul_mul_smul_comm, one_mul, sq]
      rw [hst, CFC.log_smul' (1 : A) (sq_pos_of_pos ht_pos) isStrictlyPositive_one,
        CFC.log_one, add_zero, Algebra.algebraMap_eq_smul_one,
        show (Real.log (t ^ 2) : ℝ) • (1 : A) = ((Real.log (t ^ 2) : ℝ) : ℂ) • (1 : A) from
          (Complex.coe_smul ..).symm,
        map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Real.log_pow, Nat.cast_ofNat, Real.log_exp]
      have hcalc : (1 / 2 : ℝ) * (2 * (Real.pi / (τ 1).re) * (τ 1).re) = Real.pi := by
        field_simp [hτ1_re_pos.ne']
      rw [hcalc]
      exact Complex.exp_pi_mul_I
    rw [hDu]
    rintro ⟨r, hr⟩
    have hre := congrArg Complex.re hr
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
    linarith [r.2]
  refine ⟨⟨hdet_cont, hdet_mul, hD_exists⟩, ?_, ?_, ?_⟩
  · refine ⟨fun u hu ε hε => unitary_mem_closure_commutator M hII u hu hε,
      fun D hD u hu => continuous_hom_unitary_eq_one M hII D hD u hu, ?_⟩
    intro D hD hposD a
    obtain ⟨u, hUnit, ha_eq, hu_unitary, hh_pos⟩ := polar_unitary_decomp a
    have hDu : D u = 1 := continuous_hom_unitary_eq_one M hII D hD u hu_unitary
    rw [ha_eq, map_mul, hDu, one_mul]
    exact hposD hUnit hh_pos.nonneg
  · exact fun D f hf hdiff => holomorphic_hom_eq_one M hII D f hf hdiff
  · rintro ⟨D, hlaw⟩
    exact hne (trace_proj_eq_zero hII.2 τ hcyc D hlaw 1 (IsStarProjection.one A))
