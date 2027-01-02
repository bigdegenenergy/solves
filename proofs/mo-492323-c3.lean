import OMAStatements.S_mo_492323_c3

/-!
Disproof of `OMA.S_mo_492323_c3.main`: none of the five categories of spaces
(`TopCat.{0}`, `CompactlyGenerated.{0, 0}`, `CGWH`, `CondensedSetCS`,
`Locale.{0}`) has a Quillen model category structure whose weak equivalences
are either C-homotopy equivalences or pseudo-homotopy equivalences.

The marking construction (`mark_compHaus`), the complete densely ordered
linear order construction (`largeOrder`), and the `split` / `extend` /
`universal` categorical obstruction strategy build on `mo-492323-c2`.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra OMA.S_mo_492323_c3
open scoped OnePoint Cardinal

namespace OMA.P_mo_492323_c3

/-! Part 1: Compact Hausdorff helpers (marking and large complete linear orders) -/

/-- Typecheck a continuous map as a morphism in `CompHaus.{0}`. -/
private abbrev chHom {X Y : CompHaus.{0}} (f : C(X, Y)) : X ⟶ Y :=
  ConcreteCategory.ofHom (C := CompHaus.{0}) f

/-- The constant map to a point in `CompHaus`. -/
private def chToPt (X : CompHaus.{0}) : X ⟶ CompHaus.of PUnit :=
  chHom (ContinuousMap.const X PUnit.unit)

/-- The constant map from a point to `x` in `CompHaus`. -/
private def chPt {X : CompHaus.{0}} (x : X) : CompHaus.of PUnit ⟶ X :=
  chHom (ContinuousMap.const PUnit x)

/-- Product of two compact Hausdorff spaces in `CompHaus.{0}`. -/
private def chProd (A B : CompHaus.{0}) : CompHaus.{0} :=
  CompHaus.of (A × B)

private def chFst (A B : CompHaus.{0}) : chProd A B ⟶ A :=
  chHom ContinuousMap.fst

private def chSnd (A B : CompHaus.{0}) : chProd A B ⟶ B :=
  chHom ContinuousMap.snd

/-- Compact Hausdorff marking space, adapted from `mo-492323-c2` so that the
marked space `Y` stays inside `CompHaus.{0}`. -/
private lemma mark_compHaus (X : CompHaus.{0}) :
    ∃ (Y : CompHaus.{0}) (e : X ⟶ Y) (r : Y ⟶ X),
      ∀ (f : Y ⟶ Y),
        (∀ (y : Y) (χ : Y ⟶ CompHaus.of Bool), χ (f y) = χ y) →
        e ≫ f ≫ r = 𝟙 X := by
  classical
  let S : Set (X × (X → OnePoint ℕ)) := {p | ∀ x, p.2 x ≠ ∞ → p.1 = x}
  have hS_closed : IsClosed S := by
    have hEq : S = ⋂ x : X, ({p : X × (X → OnePoint ℕ) | p.2 x = ∞} ∪
        {p : X × (X → OnePoint ℕ) | p.1 = x}) := by
      ext p
      simp only [S, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union]
      constructor
      · intro hp x
        by_cases hx : p.2 x = ∞
        · exact Or.inl hx
        · exact Or.inr (hp x hx)
      · intro hp x hx
        rcases hp x with h1 | h2
        · exact (hx h1).elim
        · exact h2
    rw [hEq]
    haveI : T1Space X := T2Space.t1Space
    refine isClosed_iInter fun x => IsClosed.union ?_ ?_
    · exact isClosed_singleton.preimage ((continuous_apply x).comp continuous_snd)
    · exact isClosed_singleton.preimage continuous_fst
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp hS_closed.isCompact
  let Y : CompHaus.{0} := CompHaus.of S
  let e : X ⟶ Y := chHom
    ⟨fun x => ⟨(x, fun _ => ∞), fun _ h => (h rfl).elim⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let r : Y ⟶ X := chHom ⟨fun y => y.val.1, continuous_fst.comp continuous_subtype_val⟩
  refine ⟨Y, e, r, fun f hfix => ?_⟩
  ext x
  let seq : OnePoint ℕ → S := fun s =>
    ⟨(x, fun y => if y = x then s else ∞), by
      intro y h
      by_cases hy : y = x
      · exact hy.symm
      · exact (h (if_neg hy)).elim⟩
  have hs : Continuous seq := by
    apply Continuous.subtype_mk
    refine continuous_const.prodMk (continuous_pi fun y => ?_)
    by_cases hy : y = x
    · simp only [if_pos hy]; exact continuous_id
    · simp only [if_neg hy]; exact continuous_const
  have hlim : seq ∞ = e x := by
    apply Subtype.ext
    refine Prod.ext rfl (funext fun y => ?_)
    change (if y = x then (∞ : OnePoint ℕ) else ∞) = ∞
    simp
  change r (f (e x)) = x
  rw [← hlim]
  suffices h : (fun s => r (f (seq s))) = (fun _ : OnePoint ℕ => x) from congrFun h ∞
  apply (OnePoint.denseRange_coe (X := ℕ)).equalizer
    (r.hom.hom.continuous.comp (f.hom.hom.continuous.comp hs)) continuous_const
  funext n
  let y : Y := seq (↑n)
  have ho : IsOpen ({(↑n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    simpa only [Set.image_singleton] using
      (OnePoint.isOpenMap_coe (X := ℕ) {n} (isOpen_discrete _))
  have hc : IsClopen ({(↑n : OnePoint ℕ)} : Set (OnePoint ℕ)) :=
    ⟨isClosed_singleton, ho⟩
  let tag : S → OnePoint ℕ := fun p => p.val.2 x
  have htag : Continuous tag := (continuous_apply x).comp (continuous_snd.comp continuous_subtype_val)
  have hχ_cont : Continuous (fun p : S => decide (tag p = ↑n)) := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have hpre : (fun p : S => decide (tag p = ↑n)) ⁻¹' {false} =
          (tag ⁻¹' {(↑n : OnePoint ℕ)})ᶜ := by
        ext p; simp
      rw [hpre]
      exact (hc.isClosed.preimage htag).isOpen_compl
    · have hpre : (fun p : S => decide (tag p = ↑n)) ⁻¹' {true} =
          tag ⁻¹' {(↑n : OnePoint ℕ)} := by
        ext p; simp
      rw [hpre]
      exact hc.isOpen.preimage htag
  let χ : Y ⟶ CompHaus.of Bool := chHom ⟨fun p => decide (tag p = ↑n), hχ_cont⟩
  have hEq := hfix y χ
  have hy_val : χ y = true := by
    change decide (tag y = ↑n) = true
    have : tag y = ↑n := if_pos rfl
    simp [this]
  rw [hy_val] at hEq
  have hfy : tag (f y) = ↑n := by
    change decide (tag (f y) = ↑n) = true at hEq
    exact of_decide_eq_true hEq
  exact (f y).property x (fun h => OnePoint.coe_ne_infty n (hfy.symm.trans h))

/-- Every type embeds into a complete densely ordered nontrivial linear order
(from `mo-492323-c2`). -/
private lemma largeOrder (S : Type) [Nonempty S] :
    ∃ (L : Type) (_ : CompleteLinearOrder L),
      DenselyOrdered L ∧ Nontrivial L ∧ Nonempty (S ↪ L) := by
  letI : LinearOrder S := IsWellOrder.linearOrder WellOrderingRel
  let A := S ×ₗ ℚ
  let L := DedekindCut A
  refine ⟨L, inferInstance, inferInstance, ?_, ?_⟩
  · obtain ⟨s0⟩ := ‹Nonempty S›
    have hne : toLex (s0, (0 : ℚ)) ≠ toLex (s0, (1 : ℚ)) := by
      intro h
      have := congrArg Prod.snd (toLex.injective h)
      norm_num at this
    exact ⟨⟨DedekindCut.principalEmbedding (toLex (s0, (0 : ℚ))),
      DedekindCut.principalEmbedding (toLex (s0, (1 : ℚ))),
      fun h => hne (DedekindCut.principalEmbedding.injective h)⟩⟩
  · refine ⟨⟨fun s => DedekindCut.principalEmbedding (toLex (s, (0 : ℚ))), ?_⟩⟩
    intro s t h
    exact congrArg Prod.fst (toLex.injective (DedekindCut.principalEmbedding.injective h))

/-! Part 2: Pseudo-homotopy obstruction via twisted torus-cone monoids `XSpace α` -/

/-- Auxiliary continuous multiplication on `[0, 1]` satisfying
`star (1 / (s + 1)) (1 / (t + 1)) = 1 / (s + t + 1)` and `star 0 v = star u 0 = 0`. -/
private noncomputable def starMul (u v : ℝ) : ℝ :=
  if u = 0 ∨ v = 0 then 0 else u * v / (u + v - u * v)

private lemma starMul_nonneg {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) : 0 ≤ starMul u v := by
  unfold starMul
  split_ifs with h
  · exact le_rfl
  · push_neg at h
    have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm h.1)
    have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm h.2)
    have hden : 0 < u + v - u * v := by nlinarith
    exact div_nonneg (mul_nonneg hu hv) (le_of_lt hden)

private lemma starMul_le_left {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) : starMul u v ≤ u := by
  unfold starMul
  split_ifs with h
  · exact hu
  · push_neg at h
    have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm h.1)
    have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm h.2)
    have hden : 0 < u + v - u * v := by nlinarith
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg (mul_nonneg hu hu) (sub_nonneg.mpr hv1)]

private lemma starMul_le_right {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) : starMul u v ≤ v := by
  unfold starMul
  split_ifs with h
  · exact hv
  · push_neg at h
    have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm h.1)
    have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm h.2)
    have hden : 0 < u + v - u * v := by nlinarith
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg (mul_nonneg hv hv) (sub_nonneg.mpr hu1)]

private lemma continuousOn_starMul :
    ContinuousOn (fun p : ℝ × ℝ => starMul p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  intro ⟨u, v⟩ ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
  by_cases h : u = 0 ∨ v = 0
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    rintro ⟨u', v'⟩ ⟨⟨hu'0, hu'1⟩, ⟨hv'0, hv'1⟩⟩ hdist
    have h0 : starMul u v = 0 := if_pos h
    rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (starMul_nonneg hu'0 hu'1 hv'0 hv'1)]
    rcases h with rfl | rfl
    · have h1 : |u' - 0| < ε := lt_of_le_of_lt (le_max_left _ _) hdist
      rw [sub_zero, abs_of_nonneg hu'0] at h1
      exact lt_of_le_of_lt (starMul_le_left hu'0 hu'1 hv'0 hv'1) h1
    · have h1 : |v' - 0| < ε := lt_of_le_of_lt (le_max_right _ _) hdist
      rw [sub_zero, abs_of_nonneg hv'0] at h1
      exact lt_of_le_of_lt (starMul_le_right hu'0 hu'1 hv'0 hv'1) h1
  · push_neg at h
    have hu' : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h.1)
    have hv' : 0 < v := lt_of_le_of_ne hv0 (Ne.symm h.2)
    have hden : u + v - u * v ≠ 0 := ne_of_gt (by nlinarith)
    have hcont : ContinuousAt (fun p : ℝ × ℝ => p.1 * p.2 / (p.1 + p.2 - p.1 * p.2)) (u, v) := by
      fun_prop (disch := exact hden)
    refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · have hopen : IsOpen {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0} :=
        (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h)] with p hp
      exact if_neg (by push_neg; exact hp)
    · exact if_neg (by push_neg; exact h)

private lemma starMul_inv_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    starMul (s + 1)⁻¹ (t + 1)⁻¹ = (s + t + 1)⁻¹ := by
  have hs1 : s + 1 ≠ 0 := ne_of_gt (by linarith)
  have ht1 : t + 1 ≠ 0 := ne_of_gt (by linarith)
  have hst1 : s + t + 1 ≠ 0 := ne_of_gt (by linarith)
  unfold starMul
  rw [if_neg (by push_neg; exact ⟨inv_ne_zero hs1, inv_ne_zero ht1⟩)]
  have hden : (s + 1)⁻¹ + (t + 1)⁻¹ - (s + 1)⁻¹ * (t + 1)⁻¹ = (s + t + 1) / ((s + 1) * (t + 1)) := by
    field_simp [hs1, ht1]; ring
  rw [hden]
  field_simp [hs1, ht1, hst1]

/-- The continuum `XSpace α ⊆ ℂ × ℂ × [0, 1]`, consisting of the closed cone
over the 2-torus union a ray spiraling at slope `(1, α)`. It is a compact
connected metric monoid with zero `(0, 0, 0)` and identity `(1, 1, 1)`. -/
private def XSet (α : ℝ) : Set (ℂ × ℂ × ℝ) :=
  {p | (p.2.2 = 0 ∧ ‖p.1‖ = ‖p.2.1‖ ∧ ‖p.1‖ ≤ 1) ∨
       (∃ t : ℝ, 0 ≤ t ∧ p.2.2 = (t + 1)⁻¹ ∧
         p.1 = Complex.exp (2 * Real.pi * Complex.I * t) ∧
         p.2.1 = Complex.exp (2 * Real.pi * Complex.I * (α * t)))}

private abbrev XSpace (α : ℝ) : Type := XSet α

private noncomputable def xZero (α : ℝ) : XSpace α :=
  ⟨(0, 0, 0), Or.inl ⟨rfl, by simp, by simp⟩⟩

private noncomputable def xOne (α : ℝ) : XSpace α :=
  ⟨(1, 1, 1), Or.inr ⟨0, le_rfl, by norm_num, by simp, by simp⟩⟩

private lemma norm_exp_two_pi_I (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * r)‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * (r : ℂ)) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_exp_two_pi_I_mul (a b : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (b : ℂ)))‖ = 1 := by
  rw [← Complex.ofReal_mul]
  exact norm_exp_two_pi_I (a * b)

private lemma xSet_bounds {α : ℝ} {p : ℂ × ℂ × ℝ} (hp : p ∈ XSet α) :
    ‖p.1‖ ≤ 1 ∧ ‖p.2.1‖ ≤ 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 1 ∧ ‖p.1‖ = ‖p.2.1‖ := by
  rcases hp with ⟨h0, heq, hle⟩ | ⟨t, ht, hu, hz1, hz2⟩
  · refine ⟨hle, heq ▸ hle, h0 ▸ le_rfl, h0 ▸ zero_le_one, heq⟩
  · rw [hz1, hz2, hu, norm_exp_two_pi_I, norm_exp_two_pi_I_mul]
    refine ⟨le_rfl, le_rfl, inv_nonneg.mpr (by linarith), ?_, rfl⟩
    exact inv_le_one_of_one_le₀ (by linarith)

private lemma isClosed_XSet (α : ℝ) : IsClosed (XSet α) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu hlim
  have hlim1 : Filter.Tendsto (fun n => (u n).1) Filter.atTop (nhds p.1) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hlim2 : Filter.Tendsto (fun n => (u n).2.1) Filter.atTop (nhds p.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hlim3 : Filter.Tendsto (fun n => (u n).2.2) Filter.atTop (nhds p.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim
  have hnorm1 : Filter.Tendsto (fun n => ‖(u n).1‖) Filter.atTop (nhds ‖p.1‖) :=
    continuous_norm.continuousAt.tendsto.comp hlim1
  have hnorm2 : Filter.Tendsto (fun n => ‖(u n).2.1‖) Filter.atTop (nhds ‖p.2.1‖) :=
    continuous_norm.continuousAt.tendsto.comp hlim2
  have hnorm_eq : ‖p.1‖ = ‖p.2.1‖ :=
    tendsto_nhds_unique hnorm1 (hnorm2.congr fun n => (xSet_bounds (hu n)).2.2.2.2.symm)
  have hnorm_le : ‖p.1‖ ≤ 1 :=
    le_of_tendsto hnorm1 (Filter.Eventually.of_forall fun n => (xSet_bounds (hu n)).1)
  by_cases hp3 : p.2.2 = 0
  · exact Or.inl ⟨hp3, hnorm_eq, hnorm_le⟩
  · have hp3_pos : 0 < p.2.2 :=
      lt_of_le_of_ne (ge_of_tendsto hlim3 (Filter.Eventually.of_forall fun n =>
        (xSet_bounds (hu n)).2.2.1)) (Ne.symm hp3)
    have hp3_le : p.2.2 ≤ 1 :=
      le_of_tendsto hlim3 (Filter.Eventually.of_forall fun n => (xSet_bounds (hu n)).2.2.2.1)
    let t : ℝ := p.2.2⁻¹ - 1
    have ht0 : 0 ≤ t := by
      have : 1 ≤ p.2.2⁻¹ := one_le_inv₀ hp3_pos |>.mpr hp3_le
      linarith
    have htu : p.2.2 = (t + 1)⁻¹ := by
      simp [t, inv_inv]
    have hev : ∀ᶠ n in Filter.atTop, 0 < (u n).2.2 :=
      hlim3.eventually (lt_mem_nhds hp3_pos)
    have ht_lim : Filter.Tendsto (fun n => (u n).2.2⁻¹ - 1) Filter.atTop (nhds t) :=
      ((hlim3.inv₀ (ne_of_gt hp3_pos)).sub tendsto_const_nhds)
    have hz1_lim : Filter.Tendsto
        (fun n => Complex.exp (2 * Real.pi * Complex.I * (((u n).2.2⁻¹ - 1 : ℝ) : ℂ)))
        Filter.atTop (nhds (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))) := by
      have hc : Continuous (fun r : ℝ => Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      exact hc.continuousAt.tendsto.comp ht_lim
    have hz2_lim : Filter.Tendsto
        (fun n => Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (((u n).2.2⁻¹ - 1 : ℝ) : ℂ))))
        Filter.atTop (nhds (Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (t : ℂ))))) := by
      have hc : Continuous
          (fun r : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (r : ℂ)))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
      exact hc.continuousAt.tendsto.comp ht_lim
    have heq1 : ∀ᶠ n in Filter.atTop,
        (u n).1 = Complex.exp (2 * Real.pi * Complex.I * (((u n).2.2⁻¹ - 1 : ℝ) : ℂ)) := by
      filter_upwards [hev] with n hn
      rcases hu n with ⟨h0, _, _⟩ | ⟨tn, htn, htnu, hz1, _⟩
      · linarith
      · have : (u n).2.2⁻¹ - 1 = tn := by rw [htnu, inv_inv]; ring
        rw [this, hz1]
    have heq2 : ∀ᶠ n in Filter.atTop,
        (u n).2.1 = Complex.exp (2 * Real.pi * Complex.I * ((α : ℂ) * (((u n).2.2⁻¹ - 1 : ℝ) : ℂ))) := by
      filter_upwards [hev] with n hn
      rcases hu n with ⟨h0, _, _⟩ | ⟨tn, htn, htnu, _, hz2⟩
      · linarith
      · have : (u n).2.2⁻¹ - 1 = tn := by rw [htnu, inv_inv]; ring
        rw [this, hz2]
    refine Or.inr ⟨t, ht0, htu, ?_, ?_⟩
    · exact tendsto_nhds_unique hlim1 (hz1_lim.congr' (heq1.mono fun _ h => h.symm))
    · exact tendsto_nhds_unique hlim2 (hz2_lim.congr' (heq2.mono fun _ h => h.symm))

private instance compactSpace_XSpace (α : ℝ) : CompactSpace (XSpace α) := by
  have hsub : XSet α ⊆ Metric.closedBall (0 : ℂ) 1 ×ˢ
      (Metric.closedBall (0 : ℂ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, _⟩ := xSet_bounds hp
    exact ⟨by simpa [Metric.mem_closedBall], by simpa [Metric.mem_closedBall], ⟨h3, h4⟩⟩
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 1 ×ˢ
      (Metric.closedBall (0 : ℂ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (isCompact_closedBall (0 : ℂ) 1).prod ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc)
  exact isCompact_iff_compactSpace.mp (hcomp.of_isClosed_subset (isClosed_XSet α) hsub)

private instance connectedSpace_XSpace (α : ℝ) : ConnectedSpace (XSpace α) := by
  refine { toPreconnectedSpace := ?_, toNonempty := ⟨xZero α⟩ }
  rw [preconnectedSpace_iff_univ]
  let cone : Set (XSpace α) := {p | p.1.2.2 = 0}
  let rayFn : ℝ → XSpace α := fun t =>
    ⟨(Complex.exp (2 * Real.pi * Complex.I * max t 0),
      Complex.exp (2 * Real.pi * Complex.I * (α * max t 0)),
      (max t 0 + 1)⁻¹),
      Or.inr ⟨max t 0, le_max_right _ _, rfl, rfl, rfl⟩⟩
  have hray_cont : Continuous rayFn := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · fun_prop
    · fun_prop
    · apply Continuous.inv₀
      · fun_prop
      · intro t; exact ne_of_gt (by linarith [le_max_right t 0])
  let ray : Set (XSpace α) := Set.range rayFn
  have hcone_conn : IsPreconnected cone := by
    have h0 : xZero α ∈ cone := rfl
    refine isPreconnected_iff_subset_of_disjoint_closed.mpr ?_
    intro U V hU hV hsub hdisj
    have hjoin : ∀ p ∈ cone, (xZero α ∈ U → p ∈ U) ∧ (xZero α ∈ V → p ∈ V) := by
      intro p hp
      let γ : ℝ → XSpace α := fun s =>
        ⟨(max 0 (min s 1) * p.1.1, max 0 (min s 1) * p.1.2.1, 0), by
          obtain ⟨h1, _, _, _, heq⟩ := xSet_bounds p.2
          refine Or.inl ⟨rfl, ?_, ?_⟩
          · simp [norm_mul, heq]
          · have hs0 : 0 ≤ max (0 : ℝ) (min s 1) := le_max_left _ _
            have hs1 : max (0 : ℝ) (min s 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
            nlinarith [norm_nonneg p.1.1]⟩
      have hγ_cont : Continuous γ := by
        apply Continuous.subtype_mk
        refine Continuous.prodMk ?_ (Continuous.prodMk ?_ continuous_const)
        · fun_prop
        · fun_prop
      have hγ_sub : Set.range γ ⊆ cone := by rintro _ ⟨s, rfl⟩; rfl
      have hγ_conn : IsPreconnected (Set.range γ) := by
        rw [← Set.image_univ]
        exact isPreconnected_univ.image γ hγ_cont.continuousOn
      have hγ0 : γ 0 = xZero α := by
        apply Subtype.ext; simp [γ, xZero]
      have hγ1 : γ 1 = p := by
        apply Subtype.ext
        exact Prod.ext (by simp [γ]) (Prod.ext (by simp [γ]) hp.symm)
      have hdisj' : Set.range γ ∩ (U ∩ V) = ∅ :=
        Set.subset_eq_empty (Set.inter_subset_inter_left _ hγ_sub) hdisj
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hγ_conn U V hU hV
          (hγ_sub.trans hsub) hdisj' with
        hGU | hGV
      · exact ⟨fun _ => hGU ⟨1, hγ1⟩, fun h0V => by
          have : xZero α ∈ cone ∩ (U ∩ V) := ⟨h0, hGU ⟨0, hγ0⟩, h0V⟩
          exact (Set.eq_empty_iff_forall_notMem.mp hdisj _ this).elim⟩
      · exact ⟨fun h0U => by
          have : xZero α ∈ cone ∩ (U ∩ V) := ⟨h0, h0U, hGV ⟨0, hγ0⟩⟩
          exact (Set.eq_empty_iff_forall_notMem.mp hdisj _ this).elim,
          fun _ => hGV ⟨1, hγ1⟩⟩
    rcases hsub h0 with h0U | h0V
    · exact Or.inl fun p hp => (hjoin p hp).1 h0U
    · exact Or.inr fun p hp => (hjoin p hp).2 h0V
  have hray_conn : IsPreconnected ray := by
    dsimp only [ray]
    rw [← Set.image_univ]
    exact isPreconnected_univ.image rayFn hray_cont.continuousOn
  have hcl : ∃ q : XSpace α, q ∈ cone ∧ q ∈ closure ray := by
    obtain ⟨q, -, hq⟩ := isCompact_univ.tendsto_subseq (x := fun n : ℕ => rayFn n)
      (fun _ => Set.mem_univ _)
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := hq
    refine ⟨q, ?_, mem_closure_of_tendsto hφ_lim (Filter.Eventually.of_forall fun n => ⟨φ n, rfl⟩)⟩
    have h3 : Filter.Tendsto (fun n => (rayFn (φ n)).1.2.2) Filter.atTop (nhds q.1.2.2) :=
      ((continuous_snd.comp continuous_snd).comp continuous_subtype_val).continuousAt.tendsto.comp
        hφ_lim
    have h0 : Filter.Tendsto (fun n : ℕ => ((φ n : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
      have hinf : Filter.Tendsto (fun n : ℕ => (φ n : ℝ) + 1) Filter.atTop Filter.atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      exact tendsto_inv_atTop_zero.comp hinf
    have heq : (fun n : ℕ => (rayFn (φ n)).1.2.2) = fun n : ℕ => ((φ n : ℝ) + 1)⁻¹ := by
      funext n
      change (max (φ n : ℝ) 0 + 1)⁻¹ = ((φ n : ℝ) + 1)⁻¹
      rw [max_eq_left (Nat.cast_nonneg _)]
    rw [heq] at h3
    exact tendsto_nhds_unique h3 h0
  obtain ⟨q, hq_cone, hq_cl⟩ := hcl
  have hrayq : IsPreconnected (ray ∪ {q}) :=
    hray_conn.subset_closure Set.subset_union_left
      (Set.union_subset subset_closure (Set.singleton_subset_iff.mpr hq_cl))
  have hunion : cone ∪ (ray ∪ {q}) = Set.univ := by
    ext p
    simp only [Set.mem_univ, iff_true, Set.mem_union]
    rcases p.2 with ⟨h0, _, _⟩ | ⟨t, ht, hu, hz1, hz2⟩
    · exact Or.inl h0
    · refine Or.inr (Or.inl ⟨t, ?_⟩)
      apply Subtype.ext
      simp only [rayFn, max_eq_left ht]
      exact Prod.ext hz1.symm (Prod.ext hz2.symm hu.symm)
  rw [← hunion]
  exact hcone_conn.union q hq_cone (Or.inr rfl) hrayq

/-- Continuous commutative monoid multiplication on `XSpace α` with zero
`xZero α` and identity `xOne α`. -/
private noncomputable def mulX (α : ℝ) : C(XSpace α × XSpace α, XSpace α) where
  toFun p :=
    ⟨(p.1.1.1 * p.2.1.1, p.1.1.2.1 * p.2.1.2.1, starMul p.1.1.2.2 p.2.1.2.2), by
      rcases p.1.2 with ⟨h0, heq1, hle1⟩ | ⟨s, hs, hu1, hz11, hz12⟩
      · obtain ⟨hle2, _, _, _, heq2⟩ := xSet_bounds p.2.2
        refine Or.inl ⟨by simp [starMul, h0], ?_, ?_⟩
        · simp [norm_mul, heq1, heq2]
        · rw [norm_mul]
          nlinarith [norm_nonneg p.1.1.1, norm_nonneg p.2.1.1]
      · rcases p.2.2 with ⟨h0, heq2, hle2⟩ | ⟨t, ht, hu2, hz21, hz22⟩
        · refine Or.inl ⟨by simp [starMul, h0], ?_, ?_⟩
          · rw [norm_mul, norm_mul, hz11, hz12, norm_exp_two_pi_I, norm_exp_two_pi_I_mul,
              one_mul, one_mul, heq2]
          · rw [norm_mul, hz11, norm_exp_two_pi_I, one_mul]
            exact hle2
        · refine Or.inr ⟨s + t, add_nonneg hs ht, ?_, ?_, ?_⟩
          · rw [hu1, hu2, starMul_inv_add hs ht]
          · rw [hz11, hz21, ← Complex.exp_add]
            congr 1; push_cast; ring
          · rw [hz12, hz22, ← Complex.exp_add]
            congr 1; push_cast; ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    · exact ((continuous_fst.comp continuous_snd).comp (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_fst.comp continuous_snd).comp (continuous_subtype_val.comp continuous_snd))
    · let g : XSpace α × XSpace α → ℝ × ℝ :=
        fun p => (p.1.1.2.2, p.2.1.2.2)
      have hg : Continuous g :=
        ((continuous_snd.comp continuous_snd).comp (continuous_subtype_val.comp continuous_fst)).prodMk
          ((continuous_snd.comp continuous_snd).comp (continuous_subtype_val.comp continuous_snd))
      have hmem : ∀ p, g p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := fun p =>
        ⟨⟨(xSet_bounds p.1.2).2.2.1, (xSet_bounds p.1.2).2.2.2.1⟩,
         ⟨(xSet_bounds p.2.2).2.2.1, (xSet_bounds p.2.2).2.2.2.1⟩⟩
      exact continuousOn_starMul.comp_continuous hg hmem

private lemma mulX_zero (α : ℝ) (x : XSpace α) : mulX α (xZero α, x) = xZero α := by
  apply Subtype.ext
  simp [mulX, xZero, starMul]

private lemma mulX_one (α : ℝ) (x : XSpace α) : mulX α (xOne α, x) = x := by
  apply Subtype.ext
  ext
  · simp [mulX, xOne]
  · simp [mulX, xOne]
  · change starMul 1 x.1.2.2 = x.1.2.2
    unfold starMul
    split_ifs with h
    · rcases h with h1 | h2
      · norm_num at h1
      · exact h2.symm
    · push_neg at h
      have : (1 : ℝ) + x.1.2.2 - 1 * x.1.2.2 = 1 := by ring
      rw [this]; simp

/-- Boundary bumping (closed version): in a compact connected Hausdorff space
`W`, if `U` is a nonempty proper open set with `w₁ ∉ U`, then the connected
component of `w₁` in `Uᶜ` intersects `closure U`. -/
private lemma boundary_bumping_closed {W : Type} [TopologicalSpace W] [CompactSpace W]
    [T2Space W] [ConnectedSpace W] {U : Set W} (hU : IsOpen U) (hU_ne : U.Nonempty)
    {w₁ : W} (hw₁ : w₁ ∉ U) :
    ((Subtype.val '' connectedComponent (⟨w₁, hw₁⟩ : (Uᶜ : Set W))) ∩ closure U).Nonempty := by
  classical
  let Uc : Set W := Uᶜ
  haveI : CompactSpace Uc := isCompact_iff_compactSpace.mp hU.isClosed_compl.isCompact
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  let F : Set Uc := Subtype.val ⁻¹' closure U
  have hF_comp : IsCompact F :=
    (isClosed_closure.preimage continuous_subtype_val).isCompact
  have hK : connectedComponent (⟨w₁, hw₁⟩ : Uc) =
      ⋂ (C : {s : Set Uc // IsClopen s ∧ ⟨w₁, hw₁⟩ ∈ s}), C.1 := by
    rw [connectedComponent_eq_iInter_isClopen]
  have hcov : F ⊆ ⋃ (C : {s : Set Uc // IsClopen s ∧ ⟨w₁, hw₁⟩ ∈ s}), C.1ᶜ := by
    intro y hy
    have hnot : y ∉ connectedComponent (⟨w₁, hw₁⟩ : Uc) := by
      intro hmem
      have : y.1 ∈ (Subtype.val '' connectedComponent (⟨w₁, hw₁⟩ : Uc)) ∩ closure U :=
        ⟨⟨y, hmem, rfl⟩, hy⟩
      rw [hdisj] at this
      exact this
    rw [hK, Set.mem_iInter] at hnot
    push_neg at hnot
    obtain ⟨C, hC⟩ := hnot
    exact Set.mem_iUnion.mpr ⟨C, hC⟩
  obtain ⟨fin, hfin⟩ := hF_comp.elim_finite_subcover
    (fun C : {s : Set Uc // IsClopen s ∧ ⟨w₁, hw₁⟩ ∈ s} => C.1ᶜ)
    (fun C => C.2.1.isClosed.isOpen_compl) hcov
  let E : Set Uc := ⋂ C ∈ fin, C.1
  have hE_clopen : IsClopen E := by
    refine ⟨?_, ?_⟩
    · exact isClosed_biInter fun C _ => C.2.1.isClosed
    · exact isOpen_biInter_finset fun C _ => C.2.1.isOpen
  have hw₁_E : (⟨w₁, hw₁⟩ : Uc) ∈ E := by
    simp only [E, Set.mem_iInter]
    intro C _; exact C.2.2
  have hEF : E ∩ F = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hyE hyF
    have := hfin hyF
    simp only [Set.mem_iUnion] at this
    obtain ⟨C, hCfin, hyC⟩ := this
    exact hyC (Set.mem_iInter₂.mp hyE C hCfin)
  let E' : Set W := Subtype.val '' E
  have hE'_closed : IsClosed E' :=
    hU.isClosed_compl.isClosedMap_subtype_val E hE_clopen.isClosed
  have hE'_open : IsOpen E' := by
    obtain ⟨V, hV_open, hVE⟩ := isOpen_induced_iff.mp hE_clopen.isOpen
    have hEq : E' = V ∩ (closure U)ᶜ := by
      ext z
      constructor
      · rintro ⟨⟨z, hz⟩, hzE, rfl⟩
        refine ⟨?_, fun hcl => ?_⟩
        · rw [← hVE] at hzE; exact hzE
        · have : (⟨z, hz⟩ : Uc) ∈ E ∩ F := ⟨hzE, hcl⟩
          rw [hEF] at this; exact this
      · rintro ⟨hzV, hzcl⟩
        have hzU : z ∉ U := fun hzU => hzcl (subset_closure hzU)
        refine ⟨⟨z, hzU⟩, ?_, rfl⟩
        rw [← hVE]; exact hzV
    rw [hEq]
    exact hV_open.inter isClosed_closure.isOpen_compl
  have hE'_clopen : IsClopen E' := ⟨hE'_closed, hE'_open⟩
  have hE'_univ := hE'_clopen.eq_univ ⟨w₁, ⟨⟨w₁, hw₁⟩, hw₁_E, rfl⟩⟩
  obtain ⟨u, hu⟩ := hU_ne
  have huE : u ∈ E' := hE'_univ.symm ▸ Set.mem_univ u
  rcases huE with ⟨⟨u', hu'⟩, _, rfl⟩
  exact hu' hu

/-- Boundary bumping (open version): in a compact connected Hausdorff space
`K`, if `A` is a proper open set with `w₁ ∈ A`, then the closure of the
connected component of `w₁` in `A` meets `Aᶜ`. -/
private lemma boundary_bumping_open {K : Type} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [ConnectedSpace K] {A : Set K} (hA : IsOpen A) {w₁ : K} (hw₁ : w₁ ∈ A)
    (hAc_ne : Aᶜ.Nonempty) :
    (closure (Subtype.val '' connectedComponent (⟨w₁, hw₁⟩ : A)) ∩ Aᶜ).Nonempty := by
  classical
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  let C : Set K := Subtype.val '' connectedComponent (⟨w₁, hw₁⟩ : A)
  have hC_sub_A : closure C ⊆ A := by
    intro x hx
    by_contra hxA
    have : x ∈ closure C ∩ Aᶜ := ⟨hx, hxA⟩
    rw [hdisj] at this; exact this
  have hC_cl : IsClosed C := by
    have hcl_conn : IsPreconnected (closure C) :=
      (isConnected_connectedComponent.isPreconnected.image Subtype.val
        continuous_subtype_val.continuousOn).closure
    have hcl_sub : closure C ⊆ C := by
      let S : Set A := Subtype.val ⁻¹' closure C
      have hS_conn : IsPreconnected S := by
        rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
        have : Subtype.val '' S = closure C := by
          ext x; constructor
          · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
          · intro hx; exact ⟨⟨x, hC_sub_A hx⟩, hx, rfl⟩
        rw [this]; exact hcl_conn
      have hw₁_S : (⟨w₁, hw₁⟩ : A) ∈ S := subset_closure ⟨⟨w₁, hw₁⟩, mem_connectedComponent, rfl⟩
      have hS_sub : S ⊆ connectedComponent (⟨w₁, hw₁⟩ : A) :=
        hS_conn.subset_connectedComponent hw₁_S
      intro x hx
      exact ⟨⟨x, hC_sub_A hx⟩, hS_sub hx, rfl⟩
    exact closure_subset_iff_isClosed.mp hcl_sub
  obtain ⟨U, V, hU, hV, hCU, hAcV, hUV⟩ := normal_separation hC_cl hA.isClosed_compl
    (Set.disjoint_iff.mpr fun x ⟨hxC, hxAc⟩ => hxAc (hC_sub_A (subset_closure hxC)))
  have hclU_sub_A : closure U ⊆ A := by
    intro x hx
    by_contra hxAc
    have hxV : x ∈ V := hAcV hxAc
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hx V hV hxV
    exact Set.disjoint_left.mp hUV hyU hyV
  have hw₁_clU : w₁ ∈ closure U := subset_closure (hCU ⟨⟨w₁, hw₁⟩, mem_connectedComponent, rfl⟩)
  have hD_sub_U : Subtype.val '' connectedComponent (⟨w₁, hw₁_clU⟩ : closure U) ⊆ U := by
    let D : Set K := Subtype.val '' connectedComponent (⟨w₁, hw₁_clU⟩ : closure U)
    have hD_sub_A : D ⊆ A := fun x ⟨y, _, hy⟩ => hy ▸ hclU_sub_A y.2
    have hD_conn : IsPreconnected D :=
      isConnected_connectedComponent.isPreconnected.image Subtype.val
        continuous_subtype_val.continuousOn
    let D' : Set A := Subtype.val ⁻¹' D
    have hD'_conn : IsPreconnected D' := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have : Subtype.val '' D' = D := by
        ext x; constructor
        · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
        · intro hx; exact ⟨⟨x, hD_sub_A hx⟩, hx, rfl⟩
      rw [this]; exact hD_conn
    have hw₁_D' : (⟨w₁, hw₁⟩ : A) ∈ D' := ⟨⟨w₁, hw₁_clU⟩, mem_connectedComponent, rfl⟩
    have hD'_sub : D' ⊆ connectedComponent (⟨w₁, hw₁⟩ : A) :=
      hD'_conn.subset_connectedComponent hw₁_D'
    intro x hx
    exact hCU ⟨⟨x, hD_sub_A hx⟩, hD'_sub hx, rfl⟩
  have hV_ne : (closure U)ᶜ.Nonempty := by
    obtain ⟨a, ha⟩ := hAc_ne
    exact ⟨a, fun h => ha (hclU_sub_A h)⟩
  have hI : ((Subtype.val '' connectedComponent (⟨w₁, hw₁_clU⟩ : closure U)) ∩
      closure (closure U)ᶜ).Nonempty := by
    let Vc : Set K := (closure U)ᶜ
    let Vcc : Set K := Vcᶜ
    have h := boundary_bumping_closed (W := K) isClosed_closure.isOpen_compl hV_ne
      (show w₁ ∉ Vc from not_not.mpr hw₁_clU)
    obtain ⟨x, ⟨⟨y, hyc⟩, hy, rfl⟩, hxcl⟩ := h
    let e : Vcc ≃ₜ closure U := Homeomorph.setCongr (compl_compl (closure U))
    refine ⟨y, ⟨⟨y, not_not.mp hyc⟩, ?_, rfl⟩, hxcl⟩
    have hcc : e '' connectedComponent (⟨w₁, not_not.mpr hw₁_clU⟩ : Vcc) ⊆
        connectedComponent (⟨w₁, hw₁_clU⟩ : closure U) :=
      (isConnected_connectedComponent.isPreconnected.image e e.continuous.continuousOn).subset_connectedComponent
        ⟨⟨w₁, not_not.mpr hw₁_clU⟩, mem_connectedComponent, rfl⟩
    exact hcc ⟨⟨y, hyc⟩, hy, rfl⟩
  obtain ⟨x, hxD, hxcl⟩ := hI
  have hxU : x ∈ U := hD_sub_U hxD
  obtain ⟨y, hyU, hycompl⟩ := mem_closure_iff.mp hxcl U hU hxU
  exact hycompl (subset_closure hyU)

/-- Two unit-circle-valued continuous maps on `K` within sup-distance `1` have a
continuous real phase difference. -/
private lemma phase_diff_of_dist_lt_one {K : Type} [TopologicalSpace K]
    (g₁ g₂ : C(K, ℂ)) (hg₁ : ∀ x, ‖g₁ x‖ = 1) (hg₂ : ∀ x, ‖g₂ x‖ = 1)
    (hdist : ∀ x, ‖g₁ x - g₂ x‖ < 1) :
    ∃ θ : C(K, ℝ), ∀ x, g₁ x = Complex.exp (2 * Real.pi * Complex.I * θ x) * g₂ x := by
  have hg₂_ne : ∀ x, g₂ x ≠ 0 := fun x h => by
    have := hg₂ x; rw [h, norm_zero] at this; norm_num at this
  have hratio_slit : ∀ x, g₁ x / g₂ x ∈ Complex.slitPlane := by
    intro x
    left
    have h1 : ‖g₁ x / g₂ x - 1‖ < 1 := by
      have : g₁ x / g₂ x - 1 = (g₁ x - g₂ x) / g₂ x := by field_simp [hg₂_ne x]
      rw [this, norm_div, hg₂ x, div_one]
      exact hdist x
    have hre : |(g₁ x / g₂ x - 1).re| ≤ ‖g₁ x / g₂ x - 1‖ := Complex.abs_re_le_norm _
    have hre2 : (g₁ x / g₂ x - 1).re = (g₁ x / g₂ x).re - 1 := by simp
    linarith [(abs_lt.mp (lt_of_le_of_lt hre h1)).1]
  have hlog_cont : Continuous (fun x => Complex.log (g₁ x / g₂ x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hdiv : ContinuousAt (fun y => g₁ y / g₂ y) x :=
      g₁.continuous.continuousAt.div g₂.continuous.continuousAt (hg₂_ne x)
    exact ContinuousAt.comp (f := fun y => g₁ y / g₂ y) (g := Complex.log)
      (continuousAt_clog (hratio_slit x)) hdiv
  let θ : C(K, ℝ) :=
    ⟨fun x => (Complex.log (g₁ x / g₂ x)).im / (2 * Real.pi),
      (Complex.continuous_im.comp hlog_cont).div_const _⟩
  refine ⟨θ, fun x => ?_⟩
  have hnorm_q : ‖g₁ x / g₂ x‖ = 1 := by rw [norm_div, hg₁ x, hg₂ x, div_one]
  have hre_log : (Complex.log (g₁ x / g₂ x)).re = 0 := by
    rw [Complex.log_re, hnorm_q, Real.log_one]
  have hlog_eq : Complex.log (g₁ x / g₂ x) = 2 * Real.pi * Complex.I * θ x := by
    apply Complex.ext
    · simp [hre_log]
    · simp only [θ, ContinuousMap.coe_mk, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
      field_simp [hpi]
      ring
  have hexp : Complex.exp (2 * Real.pi * Complex.I * θ x) = g₁ x / g₂ x := by
    rw [← hlog_eq, Complex.exp_log (div_ne_zero (fun h => by
      have := hg₁ x; rw [h, norm_zero] at this; norm_num at this) (hg₂_ne x))]
  rw [hexp, div_mul_cancel₀ _ (hg₂_ne x)]

/-- A continuous real function on a preconnected space taking only integer
values is constant. -/
private lemma const_of_int_valued {C : Type*} [TopologicalSpace C] [PreconnectedSpace C]
    {h : C → ℝ} (hc : Continuous h) (hint : ∀ x, ∃ n : ℤ, h x = n) (x y : C) :
    h x = h y := by
  obtain ⟨n, hn⟩ := hint x
  let S : Set C := {z | h z = n}
  have hS_closed : IsClosed S := isClosed_singleton.preimage hc
  have hS_open : IsOpen S := by
    have hEq : S = h ⁻¹' Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := by
      ext z
      simp only [S, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioo]
      constructor
      · intro hz; rw [hz]; constructor <;> linarith
      · intro ⟨h1, h2⟩
        obtain ⟨m, hm⟩ := hint z
        rw [hm] at h1 h2 ⊢
        have hlt1 : (n : ℝ) - 1 < (m : ℝ) := by linarith
        have hlt2 : (m : ℝ) < (n : ℝ) + 1 := by linarith
        have hm1 : n - 1 < m := by exact_mod_cast hlt1
        have hm2 : m < n + 1 := by exact_mod_cast hlt2
        exact_mod_cast (show m = n by omega)
    rw [hEq]
    exact isOpen_Ioo.preimage hc
  have hcl : IsClopen S := ⟨hS_closed, hS_open⟩
  have huniv := hcl.eq_univ ⟨x, hn⟩
  have hy : h y = n := Set.eq_univ_iff_forall.mp huniv y
  exact hn.trans hy.symm

/-- Core topological obstruction for pseudo-homotopy: no single compact
connected metric space `W` with two points `w₀, w₁` maps continuously into
every `XSpace α` sending `w₀ ↦ xZero α` and `w₁ ↦ xOne α`. -/
private lemma pseudo_no_universal (W : Type) [MetricSpace W] [CompactSpace W]
    [ConnectedSpace W] (w₀ w₁ : W) :
    ¬ (∀ α : ℝ, ∃ f : C(W, XSpace α), f w₀ = xZero α ∧ f w₁ = xOne α) := by
  classical
  intro hall
  choose f hf0 hf1 using hall
  obtain ⟨B, hBc, hBne, hB⟩ := TopologicalSpace.exists_countable_basis W
  haveI : Countable B := hBc.to_subtype
  let U_of (F : Finset B) : Set W := ⋃ b ∈ F, b.1
  have hU_open : ∀ F : Finset B, IsOpen (U_of F) := fun F =>
    isOpen_biUnion fun b _ => hB.isOpen b.2
  have hexF : ∀ α : ℝ, ∃ F : Finset B,
      w₀ ∈ U_of F ∧ w₁ ∉ U_of F ∧
      (∀ x ∈ U_of F, ‖(f α x).1.1‖ < 1 / 2) ∧
      (∀ x, (f α x).1.1 = 0 → x ∈ U_of F) := by
    intro α
    let Z : Set W := {x | (f α x).1.1 = 0}
    let O : Set W := {x | ‖(f α x).1.1‖ < 1 / 2}
    have hZ_closed : IsClosed Z :=
      isClosed_singleton.preimage (continuous_fst.comp (continuous_subtype_val.comp (f α).continuous))
    have hO_open : IsOpen O :=
      isOpen_Iio.preimage (continuous_norm.comp
        (continuous_fst.comp (continuous_subtype_val.comp (f α).continuous)))
    have hZO : Z ⊆ O := fun x hx => by change ‖(f α x).1.1‖ < 1 / 2; rw [hx]; norm_num
    have hcov : Z ⊆ ⋃ (b : {b : B // b.1 ⊆ O}), b.1.1 := by
      intro x hx
      obtain ⟨U, hUB, hxU, hUO⟩ := hB.exists_subset_of_mem_open (hZO hx) hO_open
      exact Set.mem_iUnion.mpr ⟨⟨⟨U, hUB⟩, hUO⟩, hxU⟩
    obtain ⟨fin, hfin⟩ := hZ_closed.isCompact.elim_finite_subcover
      (fun b : {b : B // b.1 ⊆ O} => b.1.1)
      (fun b => hB.isOpen b.1.2) hcov
    let F : Finset B := fin.image Subtype.val
    have hF_sub_O : U_of F ⊆ O := by
      intro x hx
      simp only [U_of, F, Set.mem_iUnion, Finset.mem_image] at hx
      obtain ⟨_, ⟨⟨b, hbO⟩, _, rfl⟩, hxb⟩ := hx
      exact hbO hxb
    have hZ_sub_F : Z ⊆ U_of F := by
      intro x hx
      have := hfin hx
      simp only [Set.mem_iUnion] at this
      obtain ⟨b, hbfin, hxb⟩ := this
      exact Set.mem_iUnion₂.mpr ⟨b.1, Finset.mem_image_of_mem _ hbfin, hxb⟩
    refine ⟨F, hZ_sub_F (by simp [Z, hf0 α, xZero]), ?_, fun x hx => hF_sub_O hx, hZ_sub_F⟩
    intro hw₁
    have := hF_sub_O hw₁
    simp only [O, Set.mem_setOf_eq, hf1 α, xOne, norm_one] at this
    norm_num at this
  choose F hFw0 hFw1 hFO hFZ using hexF
  let Uc_of (Fs : Finset B) : Set W := (U_of Fs)ᶜ
  let K_of (Fs : {Fs : Finset B // w₁ ∉ U_of Fs}) : Type :=
    connectedComponent (⟨w₁, Fs.2⟩ : Uc_of Fs.1)
  have hK_sep : ∀ Fs : {Fs : Finset B // w₁ ∉ U_of Fs},
      ∃ d : ℕ → C(K_of Fs, ℂ), DenseRange d := by
    intro Fs
    haveI : CompactSpace (Uc_of Fs.1) :=
      isCompact_iff_compactSpace.mp (hU_open Fs.1).isClosed_compl.isCompact
    haveI : CompactSpace (K_of Fs) :=
      isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
    haveI : TopologicalSpace.SeparableSpace C(K_of Fs, ℂ) := inferInstance
    exact TopologicalSpace.exists_dense_seq C(K_of Fs, ℂ)
  choose denseSeq hdense using hK_sep
  let g1 (α : ℝ) : C(K_of ⟨F α, hFw1 α⟩, ℂ) :=
    ⟨fun x => (f α x.1.1).1.1 / ‖(f α x.1.1).1.1‖, by
      have hne : ∀ x : K_of ⟨F α, hFw1 α⟩, (f α x.1.1).1.1 ≠ 0 := fun x h =>
        x.1.2 (hFZ α x.1.1 h)
      have hc : Continuous (fun x : K_of ⟨F α, hFw1 α⟩ => (f α x.1.1).1.1) :=
        continuous_fst.comp (continuous_subtype_val.comp
          ((f α).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)))
      refine hc.div (Complex.continuous_ofReal.comp (continuous_norm.comp hc)) fun x => ?_
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne x))⟩
  let g2 (α : ℝ) : C(K_of ⟨F α, hFw1 α⟩, ℂ) :=
    ⟨fun x => (f α x.1.1).1.2.1 / ‖(f α x.1.1).1.2.1‖, by
      have hne : ∀ x : K_of ⟨F α, hFw1 α⟩, (f α x.1.1).1.2.1 ≠ 0 := fun x h => by
        have heq := (xSet_bounds (f α x.1.1).2).2.2.2.2
        rw [h, norm_zero, norm_eq_zero] at heq
        exact x.1.2 (hFZ α x.1.1 heq)
      have hc : Continuous (fun x : K_of ⟨F α, hFw1 α⟩ => (f α x.1.1).1.2.1) :=
        (continuous_fst.comp continuous_snd).comp (continuous_subtype_val.comp
          ((f α).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)))
      refine hc.div (Complex.continuous_ofReal.comp (continuous_norm.comp hc)) fun x => ?_
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne x))⟩
  have hpick : ∀ α : ℝ, ∃ m1 m2 : ℕ,
      (∀ x, ‖g1 α x - denseSeq ⟨F α, hFw1 α⟩ m1 x‖ < 1 / 2) ∧
      (∀ x, ‖g2 α x - denseSeq ⟨F α, hFw1 α⟩ m2 x‖ < 1 / 2) := by
    intro α
    haveI : CompactSpace (Uc_of (F α)) :=
      isCompact_iff_compactSpace.mp (hU_open (F α)).isClosed_compl.isCompact
    haveI : CompactSpace (K_of ⟨F α, hFw1 α⟩) :=
      isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
    obtain ⟨_, ⟨m1, rfl⟩, hm1⟩ :=
      Metric.mem_closure_iff.mp (hdense ⟨F α, hFw1 α⟩ (g1 α)) (1 / 2) (by norm_num)
    obtain ⟨_, ⟨m2, rfl⟩, hm2⟩ :=
      Metric.mem_closure_iff.mp (hdense ⟨F α, hFw1 α⟩ (g2 α)) (1 / 2) (by norm_num)
    refine ⟨m1, m2, fun x => ?_, fun x => ?_⟩
    · rw [← dist_eq_norm]
      exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) hm1
    · rw [← dist_eq_norm]
      exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) hm2
  choose m1 m2 hm1 hm2 using hpick
  let code : ℝ → Finset B × ℕ × ℕ := fun α => (F α, m1 α, m2 α)
  have hnot_inj : ¬ Function.Injective code := by
    intro hinj
    haveI : Countable ℝ := hinj.countable
    exact not_countable_iff.mpr inferInstance ‹Countable ℝ›
  unfold Function.Injective at hnot_inj
  push_neg at hnot_inj
  obtain ⟨α, β, hcode, hne⟩ := hnot_inj
  have hF_eq : F α = F β := congrArg Prod.fst hcode
  have hm1_eq : m1 α = m1 β := congrArg (fun p => p.2.1) hcode
  have hm2_eq : m2 α = m2 β := congrArg (fun p => p.2.2) hcode
  let Fs : {Fs : Finset B // w₁ ∉ U_of Fs} := ⟨F α, hFw1 α⟩
  let K := K_of Fs
  haveI : CompactSpace (Uc_of Fs.1) :=
    isCompact_iff_compactSpace.mp (hU_open Fs.1).isClosed_compl.isCompact
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  haveI : ConnectedSpace K := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let fα : C(K, XSpace α) := (f α).comp
    ⟨fun x : K => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩
  let fβ : C(K, XSpace β) := (f β).comp
    ⟨fun x : K => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩
  let g1α : C(K, ℂ) := g1 α
  let g2α : C(K, ℂ) := g2 α
  have hβ_ne1 : ∀ x : K, (f β x.1.1).1.1 ≠ 0 := fun x h => by
    have hxα : x.1.1 ∉ U_of (F α) := x.1.2
    exact (hF_eq ▸ hxα) (hFZ β x.1.1 h)
  have hβ_ne2 : ∀ x : K, (f β x.1.1).1.2.1 ≠ 0 := fun x h => by
    have hxα : x.1.1 ∉ U_of (F α) := x.1.2
    have heq := (xSet_bounds (f β x.1.1).2).2.2.2.2
    rw [h, norm_zero, norm_eq_zero] at heq
    exact (hF_eq ▸ hxα) (hFZ β x.1.1 heq)
  let g1β : C(K, ℂ) :=
    ⟨fun x => (f β x.1.1).1.1 / ‖(f β x.1.1).1.1‖, by
      have hc : Continuous (fun x : K => (f β x.1.1).1.1) :=
        continuous_fst.comp (continuous_subtype_val.comp fβ.continuous)
      exact hc.div (Complex.continuous_ofReal.comp (continuous_norm.comp hc)) fun x =>
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hβ_ne1 x))⟩
  let g2β : C(K, ℂ) :=
    ⟨fun x => (f β x.1.1).1.2.1 / ‖(f β x.1.1).1.2.1‖, by
      have hc : Continuous (fun x : K => (f β x.1.1).1.2.1) :=
        (continuous_fst.comp continuous_snd).comp (continuous_subtype_val.comp fβ.continuous)
      exact hc.div (Complex.continuous_ofReal.comp (continuous_norm.comp hc)) fun x =>
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hβ_ne2 x))⟩
  have hg1_norm : ∀ x : K, ‖g1α x‖ = 1 := fun x => by
    have hne0 : (f α x.1.1).1.1 ≠ 0 := fun h => x.1.2 (hFZ α x.1.1 h)
    change ‖(f α x.1.1).1.1 / ‖(f α x.1.1).1.1‖‖ = 1
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hne0)]
  have hg2_norm : ∀ x : K, ‖g2α x‖ = 1 := fun x => by
    have hne0 : (f α x.1.1).1.2.1 ≠ 0 := fun h => by
      have heq := (xSet_bounds (f α x.1.1).2).2.2.2.2
      rw [h, norm_zero, norm_eq_zero] at heq
      exact x.1.2 (hFZ α x.1.1 heq)
    change ‖(f α x.1.1).1.2.1 / ‖(f α x.1.1).1.2.1‖‖ = 1
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hne0)]
  have hg1β_norm : ∀ x : K, ‖g1β x‖ = 1 := fun x => by
    change ‖(f β x.1.1).1.1 / ‖(f β x.1.1).1.1‖‖ = 1
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr (hβ_ne1 x))]
  have hg2β_norm : ∀ x : K, ‖g2β x‖ = 1 := fun x => by
    change ‖(f β x.1.1).1.2.1 / ‖(f β x.1.1).1.2.1‖‖ = 1
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr (hβ_ne2 x))]
  have hβ_dense1 : ∀ x : K, ‖g1β x - denseSeq Fs (m1 α) x‖ < 1 / 2 := by
    have haux : ∀ (F1 F2 : Finset B) (h1 : w₁ ∉ U_of F1) (h2 : w₁ ∉ U_of F2)
        (hEq : F1 = F2) (m : ℕ) (hbound : ∀ y : K_of ⟨F2, h2⟩,
          ‖(f β y.1.1).1.1 / ‖(f β y.1.1).1.1‖ - denseSeq ⟨F2, h2⟩ m y‖ < 1 / 2)
        (x : K_of ⟨F1, h1⟩),
        ‖(f β x.1.1).1.1 / ‖(f β x.1.1).1.1‖ - denseSeq ⟨F1, h1⟩ m x‖ < 1 / 2 := by
      rintro F1 _ h1 h2 rfl m hbound x
      exact hbound x
    intro x
    exact haux (F α) (F β) (hFw1 α) (hFw1 β) hF_eq (m1 α) (hm1_eq ▸ hm1 β) x
  have hβ_dense2 : ∀ x : K, ‖g2β x - denseSeq Fs (m2 α) x‖ < 1 / 2 := by
    have haux : ∀ (F1 F2 : Finset B) (h1 : w₁ ∉ U_of F1) (h2 : w₁ ∉ U_of F2)
        (hEq : F1 = F2) (m : ℕ) (hbound : ∀ y : K_of ⟨F2, h2⟩,
          ‖(f β y.1.1).1.2.1 / ‖(f β y.1.1).1.2.1‖ - denseSeq ⟨F2, h2⟩ m y‖ < 1 / 2)
        (x : K_of ⟨F1, h1⟩),
        ‖(f β x.1.1).1.2.1 / ‖(f β x.1.1).1.2.1‖ - denseSeq ⟨F1, h1⟩ m x‖ < 1 / 2 := by
      rintro F1 _ h1 h2 rfl m hbound x
      exact hbound x
    intro x
    exact haux (F α) (F β) (hFw1 α) (hFw1 β) hF_eq (m2 α) (hm2_eq ▸ hm2 β) x
  have hdist1 : ∀ x : K, ‖g1α x - g1β x‖ < 1 := fun x => by
    have h1 := hm1 α x
    have h2 := hβ_dense1 x
    calc ‖g1α x - g1β x‖
        = ‖(g1α x - denseSeq Fs (m1 α) x) - (g1β x - denseSeq Fs (m1 α) x)‖ := by ring_nf
      _ ≤ ‖g1α x - denseSeq Fs (m1 α) x‖ + ‖g1β x - denseSeq Fs (m1 α) x‖ := norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  have hdist2 : ∀ x : K, ‖g2α x - g2β x‖ < 1 := fun x => by
    have h1 := hm2 α x
    have h2 := hβ_dense2 x
    calc ‖g2α x - g2β x‖
        = ‖(g2α x - denseSeq Fs (m2 α) x) - (g2β x - denseSeq Fs (m2 α) x)‖ := by ring_nf
      _ ≤ ‖g2α x - denseSeq Fs (m2 α) x‖ + ‖g2β x - denseSeq Fs (m2 α) x‖ := norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  obtain ⟨θ1, hθ1⟩ := phase_diff_of_dist_lt_one g1α g1β hg1_norm hg1β_norm hdist1
  obtain ⟨θ2, hθ2⟩ := phase_diff_of_dist_lt_one g2α g2β hg2_norm hg2β_norm hdist2
  let k1 : K := ⟨⟨w₁, hFw1 α⟩, mem_connectedComponent⟩
  let A : Set K := {x | 0 < (fα x).1.2.2 ∧ 0 < (fβ x).1.2.2}
  have hA_open : IsOpen A :=
    (isOpen_Ioi.preimage ((continuous_snd.comp continuous_snd).comp
      (continuous_subtype_val.comp fα.continuous))).inter
    (isOpen_Ioi.preimage ((continuous_snd.comp continuous_snd).comp
      (continuous_subtype_val.comp fβ.continuous)))
  have hk1_A : k1 ∈ A := by
    refine ⟨?_, ?_⟩
    · change 0 < (f α w₁).1.2.2; rw [hf1 α]; norm_num [xOne]
    · change 0 < (f β w₁).1.2.2; rw [hf1 β]; norm_num [xOne]
  have hAc_ne : Aᶜ.Nonempty := by
    obtain ⟨w, ⟨⟨y, hyc⟩, hyK, rfl⟩, hw_cl⟩ :=
      boundary_bumping_closed (hU_open (F α)) ⟨w₀, hFw0 α⟩ (hFw1 α)
    refine ⟨⟨⟨y, hyc⟩, hyK⟩, fun hmem => ?_⟩
    have hle : ‖(f α y).1.1‖ ≤ 1 / 2 := by
      have hcont : Continuous (fun z => ‖(f α z).1.1‖) :=
        continuous_norm.comp (continuous_fst.comp (continuous_subtype_val.comp (f α).continuous))
      have hsub : U_of (F α) ⊆ {z | ‖(f α z).1.1‖ ≤ 1 / 2} :=
        fun z hz => le_of_lt (hFO α z hz)
      exact (isClosed_Iic.preimage hcont).closure_subset_iff.mpr hsub hw_cl
    rcases (f α y).2 with ⟨h0, _, _⟩ | ⟨t, _, _, hz1, _⟩
    · exact lt_irrefl 0 (h0 ▸ hmem.1)
    · rw [hz1, norm_exp_two_pi_I] at hle
      norm_num at hle
  obtain ⟨xstar, hxstar_cl, hxstar_notA⟩ := boundary_bumping_open hA_open hk1_A hAc_ne
  let C := connectedComponent (⟨k1, hk1_A⟩ : A)
  haveI : PreconnectedSpace C :=
    isPreconnected_iff_preconnectedSpace.mp isConnected_connectedComponent.isPreconnected
  let tα : C → ℝ := fun x => (fα x.1.1).1.2.2⁻¹ - 1
  let tβ : C → ℝ := fun x => (fβ x.1.1).1.2.2⁻¹ - 1
  have htα_cont : Continuous tα := by
    refine Continuous.sub (Continuous.inv₀ ?_ fun x => ne_of_gt x.1.2.1) continuous_const
    exact (continuous_snd.comp continuous_snd).comp
      (continuous_subtype_val.comp (fα.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)))
  have htβ_cont : Continuous tβ := by
    refine Continuous.sub (Continuous.inv₀ ?_ fun x => ne_of_gt x.1.2.2) continuous_const
    exact (continuous_snd.comp continuous_snd).comp
      (continuous_subtype_val.comp (fβ.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)))
  have hray_eq : ∀ (γ : ℝ) (p : XSpace γ), 0 < p.1.2.2 →
      p.1.1 = Complex.exp (2 * Real.pi * Complex.I * ((p.1.2.2⁻¹ - 1 : ℝ) : ℂ)) ∧
      p.1.2.1 = Complex.exp (2 * Real.pi * Complex.I * ((γ * (p.1.2.2⁻¹ - 1) : ℝ) : ℂ)) := by
    intro γ p hp
    rcases p.2 with ⟨h0, _, _⟩ | ⟨t, _, hu, hz1, hz2⟩
    · linarith
    · have ht : p.1.2.2⁻¹ - 1 = t := by rw [hu, inv_inv]; ring
      rw [ht]; exact ⟨hz1, by rw [Complex.ofReal_mul]; exact hz2⟩
  have hg1α_C : ∀ x : C, g1α x.1.1 = Complex.exp (2 * Real.pi * Complex.I * (tα x : ℂ)) := by
    intro x
    obtain ⟨h1, _⟩ := hray_eq α (fα x.1.1) x.1.2.1
    change (fα x.1.1).1.1 / ‖(fα x.1.1).1.1‖ = _
    rw [h1, norm_exp_two_pi_I]; simp [tα]
  have hg2α_C : ∀ x : C,
      g2α x.1.1 = Complex.exp (2 * Real.pi * Complex.I * ((α * tα x : ℝ) : ℂ)) := by
    intro x
    obtain ⟨_, h2⟩ := hray_eq α (fα x.1.1) x.1.2.1
    change (fα x.1.1).1.2.1 / ‖(fα x.1.1).1.2.1‖ = _
    rw [h2, norm_exp_two_pi_I]; simp [tα]
  have hg1β_C : ∀ x : C, g1β x.1.1 = Complex.exp (2 * Real.pi * Complex.I * (tβ x : ℂ)) := by
    intro x
    obtain ⟨h1, _⟩ := hray_eq β (fβ x.1.1) x.1.2.2
    change (fβ x.1.1).1.1 / ‖(fβ x.1.1).1.1‖ = _
    rw [h1, norm_exp_two_pi_I]; simp [tβ]
  have hg2β_C : ∀ x : C,
      g2β x.1.1 = Complex.exp (2 * Real.pi * Complex.I * ((β * tβ x : ℝ) : ℂ)) := by
    intro x
    obtain ⟨_, h2⟩ := hray_eq β (fβ x.1.1) x.1.2.2
    change (fβ x.1.1).1.2.1 / ‖(fβ x.1.1).1.2.1‖ = _
    rw [h2, norm_exp_two_pi_I]; simp [tβ]
  have hint1 : ∀ x : C, ∃ n : ℤ, tα x - tβ x - θ1 x.1.1 = n := by
    intro x
    have h1 := hθ1 x.1.1
    rw [hg1α_C x, hg1β_C x, ← Complex.exp_add] at h1
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * ((tα x - tβ x - θ1 x.1.1 : ℝ) : ℂ)) = 1 := by
      have harg : 2 * Real.pi * Complex.I * ((tα x - tβ x - θ1 x.1.1 : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (tα x : ℂ) -
            (2 * Real.pi * Complex.I * (θ1 x.1.1 : ℂ) + 2 * Real.pi * Complex.I * (tβ x : ℂ)) := by
        push_cast; ring
      rw [harg, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hEqC : ((tα x - tβ x - θ1 x.1.1 : ℝ) : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      rw [hn]; ring
    exact_mod_cast hEqC
  have hint2 : ∀ x : C, ∃ n : ℤ, α * tα x - β * tβ x - θ2 x.1.1 = n := by
    intro x
    have h2 := hθ2 x.1.1
    rw [hg2α_C x, hg2β_C x, ← Complex.exp_add] at h2
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * ((α * tα x - β * tβ x - θ2 x.1.1 : ℝ) : ℂ)) = 1 := by
      have harg : 2 * Real.pi * Complex.I * ((α * tα x - β * tβ x - θ2 x.1.1 : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * ((α * tα x : ℝ) : ℂ) -
            (2 * Real.pi * Complex.I * (θ2 x.1.1 : ℂ) + 2 * Real.pi * Complex.I * ((β * tβ x : ℝ) : ℂ)) := by
        push_cast; ring
      rw [harg, Complex.exp_sub, h2, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hEqC : ((α * tα x - β * tβ x - θ2 x.1.1 : ℝ) : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      rw [hn]; ring
    exact_mod_cast hEqC
  let c0 : C := ⟨⟨k1, hk1_A⟩, mem_connectedComponent⟩
  have hc1 : ∀ x : C, tα x - tβ x - θ1 x.1.1 = tα c0 - tβ c0 - θ1 c0.1.1 := fun x =>
    const_of_int_valued
      ((htα_cont.sub htβ_cont).sub
        (θ1.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)))
      hint1 x c0
  have hc2 : ∀ x : C, α * tα x - β * tβ x - θ2 x.1.1 = α * tα c0 - β * tβ c0 - θ2 c0.1.1 :=
    fun x => const_of_int_valued
      (((continuous_const.mul htα_cont).sub (continuous_const.mul htβ_cont)).sub
        (θ2.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)))
      hint2 x c0
  obtain ⟨B1, hB1⟩ := (isCompact_univ.image (continuous_abs.comp θ1.continuous)).bddAbove
  obtain ⟨B2, hB2⟩ := (isCompact_univ.image (continuous_abs.comp θ2.continuous)).bddAbove
  have hθ1_bd : ∀ x : K, |θ1 x| ≤ B1 := fun x => hB1 ⟨x, Set.mem_univ _, rfl⟩
  have hθ2_bd : ∀ x : K, |θ2 x| ≤ B2 := fun x => hB2 ⟨x, Set.mem_univ _, rfl⟩
  let N1 := tα c0 - tβ c0 - θ1 c0.1.1
  let N2 := α * tα c0 - β * tβ c0 - θ2 c0.1.1
  have hnotA' : (fα xstar).1.2.2 = 0 ∨ (fβ xstar).1.2.2 = 0 := by
    have h1 := (xSet_bounds (fα xstar).2).2.2.1
    have h2 := (xSet_bounds (fβ xstar).2).2.2.1
    by_contra h
    push_neg at h
    exact hxstar_notA ⟨lt_of_le_of_ne h1 (Ne.symm h.1), lt_of_le_of_ne h2 (Ne.symm h.2)⟩
  rcases hnotA' with hα0 | hβ0
  · let M : ℝ := (|N2| + B2 + |β| * (|N1| + B1)) / |α - β| + 1
    have hM_pos : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
    have hopen : IsOpen {x : K | (fα x).1.2.2 < (max M 0 + 1)⁻¹} :=
      isOpen_Iio.preimage ((continuous_snd.comp continuous_snd).comp
        (continuous_subtype_val.comp fα.continuous))
    have hxstar_in : xstar ∈ {x : K | (fα x).1.2.2 < (max M 0 + 1)⁻¹} := by
      change (fα xstar).1.2.2 < _
      rw [hα0]; exact inv_pos.mpr hM_pos
    obtain ⟨y, hy_open, hy_im⟩ := mem_closure_iff.mp hxstar_cl _ hopen hxstar_in
    obtain ⟨yA, hyC, rfl⟩ := hy_im
    let x : C := ⟨yA, hyC⟩
    have ht_big : max M 0 < tα x := by
      change max M 0 < (fα x.1.1).1.2.2⁻¹ - 1
      have hinv : max M 0 + 1 < (fα x.1.1).1.2.2⁻¹ :=
        (lt_inv_comm₀ x.1.2.1 hM_pos).mp hy_open
      linarith
    have hid : (α - β) * tα x = (N2 + θ2 x.1.1) - β * (N1 + θ1 x.1.1) := by
      have e1 := hc1 x
      have e2 := hc2 x
      dsimp only [N1, N2] at *
      linear_combination e2 - β * e1
    have hbd : |(α - β) * tα x| ≤ |N2| + B2 + |β| * (|N1| + B1) := by
      rw [hid]
      calc |(N2 + θ2 x.1.1) - β * (N1 + θ1 x.1.1)|
          ≤ |N2 + θ2 x.1.1| + |β * (N1 + θ1 x.1.1)| := abs_sub _ _
        _ ≤ (|N2| + |θ2 x.1.1|) + |β| * (|N1| + |θ1 x.1.1|) := by
            gcongr
            · exact abs_add_le _ _
            · rw [abs_mul]; gcongr; exact abs_add_le _ _
        _ ≤ |N2| + B2 + |β| * (|N1| + B1) := by
            gcongr
            · exact hθ2_bd x.1.1
            · exact hθ1_bd x.1.1
    have hαβ_pos : 0 < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have ht_nonneg : 0 ≤ tα x := le_of_lt (lt_of_le_of_lt (le_max_right M 0) ht_big)
    have hbig : |N2| + B2 + |β| * (|N1| + B1) < |(α - β) * tα x| := by
      rw [abs_mul, abs_of_nonneg ht_nonneg]
      have hM_le : M < tα x := lt_of_le_of_lt (le_max_left M 0) ht_big
      have h1 : |α - β| * M = |N2| + B2 + |β| * (|N1| + B1) + |α - β| := by
        dsimp only [M]; field_simp [ne_of_gt hαβ_pos]
      nlinarith
    linarith
  · let M : ℝ := (|N2| + B2 + |α| * (|N1| + B1)) / |α - β| + 1
    have hM_pos : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
    have hopen : IsOpen {x : K | (fβ x).1.2.2 < (max M 0 + 1)⁻¹} :=
      isOpen_Iio.preimage ((continuous_snd.comp continuous_snd).comp
        (continuous_subtype_val.comp fβ.continuous))
    have hxstar_in : xstar ∈ {x : K | (fβ x).1.2.2 < (max M 0 + 1)⁻¹} := by
      change (fβ xstar).1.2.2 < _
      rw [hβ0]; exact inv_pos.mpr hM_pos
    obtain ⟨y, hy_open, hy_im⟩ := mem_closure_iff.mp hxstar_cl _ hopen hxstar_in
    obtain ⟨yA, hyC, rfl⟩ := hy_im
    let x : C := ⟨yA, hyC⟩
    have ht_big : max M 0 < tβ x := by
      change max M 0 < (fβ x.1.1).1.2.2⁻¹ - 1
      have hinv : max M 0 + 1 < (fβ x.1.1).1.2.2⁻¹ :=
        (lt_inv_comm₀ x.1.2.2 hM_pos).mp hy_open
      linarith
    have hid : (α - β) * tβ x = (N2 + θ2 x.1.1) - α * (N1 + θ1 x.1.1) := by
      have e1 := hc1 x
      have e2 := hc2 x
      dsimp only [N1, N2] at *
      linear_combination e2 - α * e1
    have hbd : |(α - β) * tβ x| ≤ |N2| + B2 + |α| * (|N1| + B1) := by
      rw [hid]
      calc |(N2 + θ2 x.1.1) - α * (N1 + θ1 x.1.1)|
          ≤ |N2 + θ2 x.1.1| + |α * (N1 + θ1 x.1.1)| := abs_sub _ _
        _ ≤ (|N2| + |θ2 x.1.1|) + |α| * (|N1| + |θ1 x.1.1|) := by
            gcongr
            · exact abs_add_le _ _
            · rw [abs_mul]; gcongr; exact abs_add_le _ _
        _ ≤ |N2| + B2 + |α| * (|N1| + B1) := by
            gcongr
            · exact hθ2_bd x.1.1
            · exact hθ1_bd x.1.1
    have hαβ_pos : 0 < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have ht_nonneg : 0 ≤ tβ x := le_of_lt (lt_of_le_of_lt (le_max_right M 0) ht_big)
    have hbig : |N2| + B2 + |α| * (|N1| + B1) < |(α - β) * tβ x| := by
      rw [abs_mul, abs_of_nonneg ht_nonneg]
      have hM_le : M < tβ x := lt_of_le_of_lt (le_max_left M 0) ht_big
      have h1 : |α - β| * M = |N2| + B2 + |α| * (|N1| + B1) + |α - β| := by
        dsimp only [M]; field_simp [ne_of_gt hαβ_pos]
      nlinarith
    linarith

/-! Part 3: Abstract categorical obstruction engine -/

section AbstractEngine

variable {C : Type*} [Category C] (emb : CompHaus.{0} ⥤ C)

/-- Any `Param`-homotopic maps from `emb.obj Y` to `emb.obj Y` have the same
evaluations under every `CompHaus` map to `Bool`. -/
private lemma chomotopic_preserves_bool
    (hfaith : emb.Faithful)
    (hterm : IsTerminal (emb.obj (CompHaus.of PUnit)))
    (Param : C → Prop)
    (hconn : ∀ (Z : C), Param Z →
      ∀ (z₀ z₁ : emb.obj (CompHaus.of PUnit) ⟶ Z) (φ : Z ⟶ emb.obj (CompHaus.of Bool)),
        z₀ ≫ φ = z₁ ≫ φ)
    {Y : CompHaus.{0}} {f g : Y ⟶ Y}
    (h : CatHomotopicVia Param (emb.map f) (emb.map g))
    (y : Y) (χ : Y ⟶ CompHaus.of Bool) : χ (f y) = χ (g y) := by
  obtain ⟨Z, T, P, hPZ, ⟨hT⟩, z₀, z₁, tY, π₁, π₂, ⟨hP⟩, i₀, i₁, H,
    hi01, hi02, hi11, hi12, hH0, hH1⟩ := h
  let isoT : emb.obj (CompHaus.of PUnit) ≅ T := hterm.uniqueUpToIso hT
  let z₀' : emb.obj (CompHaus.of PUnit) ⟶ Z := isoT.hom ≫ z₀
  let z₁' : emb.obj (CompHaus.of PUnit) ⟶ Z := isoT.hom ≫ z₁
  let py : emb.obj (CompHaus.of PUnit) ⟶ emb.obj Y := emb.map (chPt y)
  let tZ : Z ⟶ emb.obj (CompHaus.of PUnit) := hterm.from Z
  let k : Z ⟶ P := hP.lift (BinaryFan.mk (𝟙 Z) (tZ ≫ py))
  have hk1 : k ≫ π₁ = 𝟙 Z := hP.fac _ ⟨WalkingPair.left⟩
  have hk2 : k ≫ π₂ = tZ ≫ py := hP.fac _ ⟨WalkingPair.right⟩
  have hzk0 : z₀' ≫ k = py ≫ i₀ := by
    apply hP.hom_ext
    rintro ⟨_ | _⟩
    · change (z₀' ≫ k) ≫ π₁ = (py ≫ i₀) ≫ π₁
      rw [Category.assoc, hk1, Category.comp_id, Category.assoc, hi01, ← Category.assoc]
      have : py ≫ tY = isoT.hom := hT.hom_ext _ _
      rw [this]
    · change (z₀' ≫ k) ≫ π₂ = (py ≫ i₀) ≫ π₂
      rw [Category.assoc, hk2, ← Category.assoc]
      have : z₀' ≫ tZ = 𝟙 (emb.obj (CompHaus.of PUnit)) := hterm.hom_ext _ _
      rw [this, Category.id_comp, Category.assoc, hi02, Category.comp_id]
  have hzk1 : z₁' ≫ k = py ≫ i₁ := by
    apply hP.hom_ext
    rintro ⟨_ | _⟩
    · change (z₁' ≫ k) ≫ π₁ = (py ≫ i₁) ≫ π₁
      rw [Category.assoc, hk1, Category.comp_id, Category.assoc, hi11, ← Category.assoc]
      have : py ≫ tY = isoT.hom := hT.hom_ext _ _
      rw [this]
    · change (z₁' ≫ k) ≫ π₂ = (py ≫ i₁) ≫ π₂
      rw [Category.assoc, hk2, ← Category.assoc]
      have : z₁' ≫ tZ = 𝟙 (emb.obj (CompHaus.of PUnit)) := hterm.hom_ext _ _
      rw [this, Category.id_comp, Category.assoc, hi12, Category.comp_id]
  have heq := hconn Z hPZ z₀' z₁' (k ≫ H ≫ emb.map χ)
  have heq' : emb.map (chPt y ≫ f ≫ χ) = emb.map (chPt y ≫ g ≫ χ) := by
    calc emb.map (chPt y ≫ f ≫ χ)
        = py ≫ emb.map f ≫ emb.map χ := by simp only [Functor.map_comp, Category.assoc, py]
      _ = py ≫ (i₀ ≫ H) ≫ emb.map χ := by rw [hH0]
      _ = (py ≫ i₀) ≫ H ≫ emb.map χ := by simp only [Category.assoc]
      _ = (z₀' ≫ k) ≫ H ≫ emb.map χ := by rw [hzk0]
      _ = z₀' ≫ k ≫ H ≫ emb.map χ := by simp only [Category.assoc]
      _ = z₁' ≫ k ≫ H ≫ emb.map χ := heq
      _ = (z₁' ≫ k) ≫ H ≫ emb.map χ := by simp only [Category.assoc]
      _ = (py ≫ i₁) ≫ H ≫ emb.map χ := by rw [hzk1]
      _ = py ≫ (i₁ ≫ H) ≫ emb.map χ := by simp only [Category.assoc]
      _ = py ≫ emb.map g ≫ emb.map χ := by rw [hH1]
      _ = emb.map (chPt y ≫ g ≫ χ) := by simp only [Functor.map_comp, Category.assoc, py]
  have hcomp := hfaith.map_injective heq'
  exact congrArg (fun u : CompHaus.of PUnit ⟶ CompHaus.of Bool => u PUnit.unit) hcomp

/-- A `CompHaus` object with a continuous binary operation having a left zero
and a left identity is `Param`-contractible whenever `Param (emb.obj X)`. -/
private lemma contract_of_monoid
    (hterm : IsTerminal (emb.obj (CompHaus.of PUnit)))
    (hprod : ∀ A B : CompHaus.{0},
      IsLimit (BinaryFan.mk (emb.map (chFst A B)) (emb.map (chSnd A B))))
    (Param : C → Prop)
    {X : CompHaus.{0}} (hPX : Param (emb.obj X))
    (x₀ x₁ : X) (μ : chProd X X ⟶ X)
    (h0 : ∀ x : X, μ (x₀, x) = x₀) (h1 : ∀ x : X, μ (x₁, x) = x) :
    CatHomotopyEquivVia Param (emb.map (chToPt X)) := by
  refine ⟨emb.map (chPt x₀), ?_, ?_⟩
  · -- `chPt x₀ ≫ chToPt X = 𝟙 *`
    have hid : emb.map (chPt x₀) ≫ emb.map (chToPt X) = 𝟙 (emb.obj (CompHaus.of PUnit)) :=
      hterm.hom_ext _ _
    rw [hid]
    refine ⟨emb.obj X, emb.obj (CompHaus.of PUnit), emb.obj (chProd X (CompHaus.of PUnit)),
      hPX, ⟨hterm⟩, emb.map (chPt x₀), emb.map (chPt x₀), 𝟙 _,
      emb.map (chFst X (CompHaus.of PUnit)), emb.map (chSnd X (CompHaus.of PUnit)),
      ⟨hprod X (CompHaus.of PUnit)⟩,
      emb.map (chHom ⟨fun _ => (x₀, PUnit.unit), continuous_const⟩),
      emb.map (chHom ⟨fun _ => (x₀, PUnit.unit), continuous_const⟩),
      emb.map (chSnd X (CompHaus.of PUnit)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Category.id_comp, ← Functor.map_comp]; congr 1
    · rw [← Functor.map_comp, ← emb.map_id]; congr 1
    · rw [Category.id_comp, ← Functor.map_comp]; congr 1
    · rw [← Functor.map_comp, ← emb.map_id]; congr 1
    · rw [← Functor.map_comp, ← emb.map_id]; congr 1
    · rw [← Functor.map_comp, ← emb.map_id]; congr 1
  · -- `chToPt X ≫ chPt x₀ ~ 𝟙 X` via `μ`
    refine ⟨emb.obj X, emb.obj (CompHaus.of PUnit), emb.obj (chProd X X),
      hPX, ⟨hterm⟩, emb.map (chPt x₀), emb.map (chPt x₁), emb.map (chToPt X),
      emb.map (chFst X X), emb.map (chSnd X X), ⟨hprod X X⟩,
      emb.map (chHom ⟨fun x => (x₀, x), continuous_const.prodMk continuous_id⟩),
      emb.map (chHom ⟨fun x => (x₁, x), continuous_const.prodMk continuous_id⟩),
      emb.map μ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
    · rw [← Functor.map_comp, ← emb.map_id]; congr 1
    · rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
    · rw [← Functor.map_comp, ← emb.map_id]; congr 1
    · rw [← Functor.map_comp, ← Functor.map_comp]; congr 1; ext x; exact h0 x
    · rw [← Functor.map_comp, ← emb.map_id]; congr 1; ext x; exact h1 x

variable (hfull : emb.Full) (hfaith : emb.Faithful)
variable (hterm : IsTerminal (emb.obj (CompHaus.of PUnit)))
variable (Param : C → Prop)
variable (hconn : ∀ (Z : C), Param Z →
    ∀ (z₀ z₁ : emb.obj (CompHaus.of PUnit) ⟶ Z) (φ : Z ⟶ emb.obj (CompHaus.of Bool)),
      z₀ ≫ φ = z₁ ≫ φ)
variable [ModelCategory C]
variable (hw : ∀ {X Y : C} (f : X ⟶ Y), WeakEquivalence f ↔ CatHomotopyEquivVia Param f)

include hfull hfaith hterm hconn hw

/-- Abstract `split`: any trivial cofibration out of `emb.obj X` has a strict
retraction. -/
private lemma abstract_split (X : CompHaus.{0}) {E : C} (j : emb.obj X ⟶ E)
    [Cofibration j] [WeakEquivalence j] :
    ∃ r : E ⟶ emb.obj X, j ≫ r = 𝟙 (emb.obj X) := by
  obtain ⟨Y, e, r, hmark⟩ := mark_compHaus X
  let d := MorphismProperty.factorizationData (trivialCofibrations C)
    (fibrations C) (emb.map (chToPt Y))
  haveI : Fibration d.p := ⟨d.hp⟩
  haveI : WeakEquivalence d.i := ⟨d.hi.2⟩
  obtain ⟨g, _, hg⟩ := (hw d.i).mp inferInstance
  have sq : CommSq (emb.map e ≫ d.i) j d.p (hterm.from E) :=
    ⟨hterm.hom_ext _ _⟩
  refine ⟨sq.lift ≫ g ≫ emb.map r, ?_⟩
  rw [← Category.assoc, sq.fac_left, Category.assoc]
  haveI : emb.Full := hfull
  let f₀ : Y ⟶ Y := emb.preimage (d.i ≫ g)
  have hf₀ : emb.map f₀ = d.i ≫ g := emb.map_preimage _
  rw [← Category.assoc d.i g, ← hf₀]
  have hg' : CatHomotopicVia Param (emb.map f₀) (emb.map (𝟙 Y)) := by
    rw [hf₀, emb.map_id]; exact hg
  have hfix : ∀ (y : Y) (χ : Y ⟶ CompHaus.of Bool), χ (f₀ y) = χ y := fun y χ =>
    chomotopic_preserves_bool emb hfaith hterm Param hconn hg' y χ
  have hcomp := hmark f₀ hfix
  rw [← Functor.map_comp, ← Functor.map_comp, hcomp, emb.map_id]

/-- Abstract `extend`: maps into a `Param`-contractible `emb.obj X` extend along
every cofibration. -/
private lemma abstract_extend (X : CompHaus.{0})
    (hx : CatHomotopyEquivVia Param (emb.map (chToPt X)))
    {A I : C} (i : A ⟶ I) [Cofibration i] (f : A ⟶ emb.obj X) :
    ∃ k : I ⟶ emb.obj X, i ≫ k = f := by
  let p := emb.map (chToPt X)
  let d := MorphismProperty.factorizationData (trivialCofibrations C)
    (fibrations C) p
  haveI : WeakEquivalence p := (hw p).mpr hx
  haveI : Cofibration d.i := ⟨d.hi.1⟩
  haveI : WeakEquivalence d.i := ⟨d.hi.2⟩
  haveI : Fibration d.p := ⟨d.hp⟩
  haveI : WeakEquivalence d.p := weakEquivalence_of_precomp_of_fac d.fac
  obtain ⟨r, hr⟩ := abstract_split emb hfull hfaith hterm Param hconn hw X d.i
  have sq : CommSq (f ≫ d.i) i d.p (hterm.from I) := ⟨hterm.hom_ext _ _⟩
  refine ⟨sq.lift ≫ r, ?_⟩
  rw [← Category.assoc, sq.fac_left, Category.assoc, hr, Category.comp_id]

/-- Abstract `universal`: factoring `Bool → *` yields a single `Param`-contractible
object `I` whose two marked points cannot be separated by `Bool` and which
extends maps into every `Param`-contractible `emb.obj X`. -/
private lemma abstract_universal :
    ∃ (I : C) (i : emb.obj (CompHaus.of Bool) ⟶ I) (p : I ⟶ emb.obj (CompHaus.of PUnit)),
      CatHomotopyEquivVia Param p ∧
      (∀ φ : I ⟶ emb.obj (CompHaus.of Bool),
        emb.map (chPt false) ≫ i ≫ φ = emb.map (chPt true) ≫ i ≫ φ) ∧
      (∀ (X : CompHaus.{0}), CatHomotopyEquivVia Param (emb.map (chToPt X)) →
        ∀ (x₀ x₁ : X), ∃ k : I ⟶ emb.obj X,
          emb.map (chPt false) ≫ i ≫ k = emb.map (chPt x₀) ∧
          emb.map (chPt true) ≫ i ≫ k = emb.map (chPt x₁)) := by
  let d := MorphismProperty.factorizationData (cofibrations C)
    (trivialFibrations C) (emb.map (chToPt (CompHaus.of Bool)))
  haveI : Cofibration d.i := ⟨d.hi⟩
  haveI : WeakEquivalence d.p := ⟨d.hp.2⟩
  have hp : CatHomotopyEquivVia Param d.p := (hw d.p).mp inferInstance
  refine ⟨d.Z, d.i, d.p, hp, ?_, ?_⟩
  · intro φ
    obtain ⟨g, _, Z, T, P, hPZ, ⟨hT⟩, z₀, z₁, tI, π₁, π₂, ⟨hP⟩, i₀, i₁, H,
      hi01, hi02, hi11, hi12, hH0, hH1⟩ := hp
    let isoT : emb.obj (CompHaus.of PUnit) ≅ T := hterm.uniqueUpToIso hT
    let z₀' : emb.obj (CompHaus.of PUnit) ⟶ Z := isoT.hom ≫ z₀
    let z₁' : emb.obj (CompHaus.of PUnit) ⟶ Z := isoT.hom ≫ z₁
    let tZ : Z ⟶ emb.obj (CompHaus.of PUnit) := hterm.from Z
    have hpt_eq : ∀ q : emb.obj (CompHaus.of PUnit) ⟶ d.Z,
        q ≫ φ = g ≫ φ := by
      intro q
      let k : Z ⟶ P := hP.lift (BinaryFan.mk (𝟙 Z) (tZ ≫ q))
      have hk1 : k ≫ π₁ = 𝟙 Z := hP.fac _ ⟨WalkingPair.left⟩
      have hk2 : k ≫ π₂ = tZ ≫ q := hP.fac _ ⟨WalkingPair.right⟩
      have hzk0 : z₀' ≫ k = q ≫ i₀ := by
        apply hP.hom_ext
        rintro ⟨_ | _⟩
        · change (z₀' ≫ k) ≫ π₁ = (q ≫ i₀) ≫ π₁
          rw [Category.assoc, hk1, Category.comp_id, Category.assoc, hi01, ← Category.assoc]
          have : q ≫ tI = isoT.hom := hT.hom_ext _ _
          rw [this]
        · change (z₀' ≫ k) ≫ π₂ = (q ≫ i₀) ≫ π₂
          rw [Category.assoc, hk2, ← Category.assoc]
          have : z₀' ≫ tZ = 𝟙 _ := hterm.hom_ext _ _
          rw [this, Category.id_comp, Category.assoc, hi02, Category.comp_id]
      have hzk1 : z₁' ≫ k = q ≫ i₁ := by
        apply hP.hom_ext
        rintro ⟨_ | _⟩
        · change (z₁' ≫ k) ≫ π₁ = (q ≫ i₁) ≫ π₁
          rw [Category.assoc, hk1, Category.comp_id, Category.assoc, hi11, ← Category.assoc]
          have : q ≫ tI = isoT.hom := hT.hom_ext _ _
          rw [this]
        · change (z₁' ≫ k) ≫ π₂ = (q ≫ i₁) ≫ π₂
          rw [Category.assoc, hk2, ← Category.assoc]
          have : z₁' ≫ tZ = 𝟙 _ := hterm.hom_ext _ _
          rw [this, Category.id_comp, Category.assoc, hi12, Category.comp_id]
      have heq := hconn Z hPZ z₀' z₁' (k ≫ H ≫ φ)
      have hqp : q ≫ d.p = 𝟙 (emb.obj (CompHaus.of PUnit)) := hterm.hom_ext _ _
      calc q ≫ φ
          = (q ≫ 𝟙 d.Z) ≫ φ := by rw [Category.comp_id]
        _ = (q ≫ i₁ ≫ H) ≫ φ := by rw [hH1]
        _ = (q ≫ i₁) ≫ H ≫ φ := by simp only [Category.assoc]
        _ = (z₁' ≫ k) ≫ H ≫ φ := by rw [hzk1]
        _ = z₁' ≫ k ≫ H ≫ φ := by simp only [Category.assoc]
        _ = z₀' ≫ k ≫ H ≫ φ := heq.symm
        _ = (z₀' ≫ k) ≫ H ≫ φ := by simp only [Category.assoc]
        _ = (q ≫ i₀) ≫ H ≫ φ := by rw [hzk0]
        _ = (q ≫ i₀ ≫ H) ≫ φ := by simp only [Category.assoc]
        _ = (q ≫ d.p ≫ g) ≫ φ := by rw [hH0]
        _ = ((q ≫ d.p) ≫ g) ≫ φ := by simp only [Category.assoc]
        _ = g ≫ φ := by rw [hqp, Category.id_comp]
    have h1 := hpt_eq (emb.map (chPt false) ≫ d.i)
    have h2 := hpt_eq (emb.map (chPt true) ≫ d.i)
    rw [Category.assoc] at h1 h2
    exact h1.trans h2.symm
  · intro X hX x₀ x₁
    let f : CompHaus.of Bool ⟶ X :=
      chHom ⟨fun b => if b then x₁ else x₀, continuous_of_discreteTopology⟩
    obtain ⟨k, hk⟩ := abstract_extend emb hfull hfaith hterm Param hconn hw X hX d.i (emb.map f)
    refine ⟨k, ?_, ?_⟩
    · rw [hk, ← Functor.map_comp]; congr 1
    · rw [hk, ← Functor.map_comp]; congr 1

/-- Unified pseudo-homotopy obstruction: rules out ANY category `C` satisfying
the abstract assumptions when `Param` consists of compact connected metrizable
objects via `emb`. -/
private lemma abstract_pseudo_obstruction
    (hprod : ∀ A B : CompHaus.{0},
      IsLimit (BinaryFan.mk (emb.map (chFst A B)) (emb.map (chSnd A B))))
    (hParam_cont : ∀ Z, Param Z →
      ∃ (M : Type) (_ : MetricSpace M) (_ : CompactSpace M),
        ConnectedSpace M ∧ Nonempty (Z ≅ emb.obj (CompHaus.of M)))
    (hParam_of_cont : ∀ (M : Type) [MetricSpace M] [CompactSpace M] [ConnectedSpace M],
      Param (emb.obj (CompHaus.of M))) : False := by
  classical
  obtain ⟨I, i, p, hp, -, hI_ext⟩ :=
    abstract_universal emb hfull hfaith hterm Param hconn hw
  obtain ⟨g, _, Z, T, P, hPZ, ⟨hT⟩, z₀, z₁, tI, π₁, π₂, ⟨hP⟩, i₀, i₁, H,
    hi01, hi02, hi11, hi12, hH0, hH1⟩ := hp
  obtain ⟨M, _, _, _, ⟨isoZ⟩⟩ := hParam_cont Z hPZ
  haveI : emb.Full := hfull
  let isoT : emb.obj (CompHaus.of PUnit) ≅ T := hterm.uniqueUpToIso hT
  let m₀ : M := (emb.preimage (isoT.hom ≫ z₀ ≫ isoZ.hom)) PUnit.unit
  let m₁ : M := (emb.preimage (isoT.hom ≫ z₁ ≫ isoZ.hom)) PUnit.unit
  have hm₀ : emb.map (chPt m₀) = isoT.hom ≫ z₀ ≫ isoZ.hom := by
    have hEq : chPt m₀ = emb.preimage (isoT.hom ≫ z₀ ≫ isoZ.hom) := by
      ext ⟨⟩; rfl
    rw [hEq, emb.map_preimage]
  have hm₁ : emb.map (chPt m₁) = isoT.hom ≫ z₁ ≫ isoZ.hom := by
    have hEq : chPt m₁ = emb.preimage (isoT.hom ≫ z₁ ≫ isoZ.hom) := by
      ext ⟨⟩; rfl
    rw [hEq, emb.map_preimage]
  let tM : emb.obj (CompHaus.of M) ⟶ emb.obj (CompHaus.of PUnit) := hterm.from _
  let q0 : emb.obj (CompHaus.of PUnit) ⟶ I := emb.map (chPt false) ≫ i
  let q1 : emb.obj (CompHaus.of PUnit) ⟶ I := emb.map (chPt true) ≫ i
  let k0 : emb.obj (CompHaus.of M) ⟶ P := hP.lift (BinaryFan.mk isoZ.inv (tM ≫ q0))
  let k1 : emb.obj (CompHaus.of M) ⟶ P := hP.lift (BinaryFan.mk isoZ.inv (tM ≫ q1))
  let γ0 : emb.obj (CompHaus.of M) ⟶ I := k0 ≫ H
  let γ1 : emb.obj (CompHaus.of M) ⟶ I := k1 ≫ H
  have hγ_end : ∀ (q : emb.obj (CompHaus.of PUnit) ⟶ I),
      let k := hP.lift (BinaryFan.mk isoZ.inv (tM ≫ q))
      emb.map (chPt m₀) ≫ k ≫ H = g ∧ emb.map (chPt m₁) ≫ k ≫ H = q := by
    intro q
    dsimp only
    let k := hP.lift (BinaryFan.mk isoZ.inv (tM ≫ q))
    have hk1 : k ≫ π₁ = isoZ.inv := hP.fac _ ⟨WalkingPair.left⟩
    have hk2 : k ≫ π₂ = tM ≫ q := hP.fac _ ⟨WalkingPair.right⟩
    have h0 : emb.map (chPt m₀) ≫ k = q ≫ i₀ := by
      apply hP.hom_ext
      rintro ⟨_ | _⟩
      · change (emb.map (chPt m₀) ≫ k) ≫ π₁ = (q ≫ i₀) ≫ π₁
        rw [Category.assoc, hk1, hm₀, Category.assoc, Category.assoc, isoZ.hom_inv_id,
            Category.comp_id, Category.assoc, hi01, ← Category.assoc]
        have : q ≫ tI = isoT.hom := hT.hom_ext _ _
        rw [this]
      · change (emb.map (chPt m₀) ≫ k) ≫ π₂ = (q ≫ i₀) ≫ π₂
        rw [Category.assoc, hk2, ← Category.assoc]
        have : emb.map (chPt m₀) ≫ tM = 𝟙 _ := hterm.hom_ext _ _
        rw [this, Category.id_comp, Category.assoc, hi02, Category.comp_id]
    have h1 : emb.map (chPt m₁) ≫ k = q ≫ i₁ := by
      apply hP.hom_ext
      rintro ⟨_ | _⟩
      · change (emb.map (chPt m₁) ≫ k) ≫ π₁ = (q ≫ i₁) ≫ π₁
        rw [Category.assoc, hk1, hm₁, Category.assoc, Category.assoc, isoZ.hom_inv_id,
            Category.comp_id, Category.assoc, hi11, ← Category.assoc]
        have : q ≫ tI = isoT.hom := hT.hom_ext _ _
        rw [this]
      · change (emb.map (chPt m₁) ≫ k) ≫ π₂ = (q ≫ i₁) ≫ π₂
        rw [Category.assoc, hk2, ← Category.assoc]
        have : emb.map (chPt m₁) ≫ tM = 𝟙 _ := hterm.hom_ext _ _
        rw [this, Category.id_comp, Category.assoc, hi12, Category.comp_id]
    refine ⟨?_, ?_⟩
    · rw [← Category.assoc, h0, Category.assoc, hH0, ← Category.assoc]
      have : q ≫ p = 𝟙 _ := hterm.hom_ext _ _
      rw [this, Category.id_comp]
    · rw [← Category.assoc, h1, Category.assoc, hH1, Category.comp_id]
  obtain ⟨hγ0_0, hγ0_1⟩ := hγ_end q0
  obtain ⟨hγ1_0, hγ1_1⟩ := hγ_end q1
  -- Build the compact connected metric wedge `W = {(a, b) ∈ M × M | a = m₀ ∨ b = m₀}`
  let WSet : Set (M × M) := {ab | ab.1 = m₀ ∨ ab.2 = m₀}
  have hW_closed : IsClosed WSet :=
    (isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd)
  haveI : CompactSpace WSet := isCompact_iff_compactSpace.mp hW_closed.isCompact
  haveI : ConnectedSpace WSet := by
    refine { toPreconnectedSpace := ?_, toNonempty := ⟨⟨(m₀, m₀), Or.inl rfl⟩⟩ }
    rw [preconnectedSpace_iff_univ]
    let L : Set WSet := {p | p.1.2 = m₀}
    let R : Set WSet := {p | p.1.1 = m₀}
    have hL : IsPreconnected L := by
      let φ : M → WSet := fun a => ⟨(a, m₀), Or.inr rfl⟩
      have hφ : Continuous φ := (continuous_id.prodMk continuous_const).subtype_mk _
      have hEq : Set.range φ = L := by
        ext ⟨⟨a, b⟩, hab⟩
        simp only [Set.mem_range, L, Set.mem_setOf_eq, φ]
        constructor
        · rintro ⟨a', h⟩; exact (congrArg (fun p : WSet => p.1.2) h).symm
        · intro hb; exact ⟨a, Subtype.ext (Prod.ext rfl hb.symm)⟩
      rw [← hEq, ← Set.image_univ]
      exact isPreconnected_univ.image φ hφ.continuousOn
    have hR : IsPreconnected R := by
      let φ : M → WSet := fun b => ⟨(m₀, b), Or.inl rfl⟩
      have hφ : Continuous φ := (continuous_const.prodMk continuous_id).subtype_mk _
      have hEq : Set.range φ = R := by
        ext ⟨⟨a, b⟩, hab⟩
        simp only [Set.mem_range, R, Set.mem_setOf_eq, φ]
        constructor
        · rintro ⟨b', h⟩; exact (congrArg (fun p : WSet => p.1.1) h).symm
        · intro ha; exact ⟨b, Subtype.ext (Prod.ext ha.symm rfl)⟩
      rw [← hEq, ← Set.image_univ]
      exact isPreconnected_univ.image φ hφ.continuousOn
    have huniv : L ∪ R = Set.univ := by
      ext ⟨⟨a, b⟩, hab⟩
      simp only [L, R, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact hab.symm
    rw [← huniv]
    exact hL.union ⟨(m₀, m₀), Or.inl rfl⟩ rfl rfl hR
  let w₀ : WSet := ⟨(m₁, m₀), Or.inr rfl⟩
  let w₁ : WSet := ⟨(m₀, m₁), Or.inl rfl⟩
  refine pseudo_no_universal WSet w₀ w₁ fun α => ?_
  let Xα : CompHaus.{0} := CompHaus.of (XSpace α)
  have hXα_c : CatHomotopyEquivVia Param (emb.map (chToPt Xα)) :=
    contract_of_monoid emb hterm hprod Param (hParam_of_cont (XSpace α))
      (xZero α) (xOne α) (chHom (mulX α)) (mulX_zero α) (mulX_one α)
  obtain ⟨k, hk0, hk1⟩ := hI_ext Xα hXα_c (xZero α) (xOne α)
  let f0 : CompHaus.of M ⟶ Xα := emb.preimage (γ0 ≫ k)
  let f1 : CompHaus.of M ⟶ Xα := emb.preimage (γ1 ≫ k)
  have hf0 : emb.map f0 = γ0 ≫ k := emb.map_preimage _
  have hf1 : emb.map f1 = γ1 ≫ k := emb.map_preimage _
  have hmatch : f0 m₀ = f1 m₀ := by
    have hEq : emb.map (chPt m₀ ≫ f0) = emb.map (chPt m₀ ≫ f1) := by
      calc emb.map (chPt m₀ ≫ f0)
          = emb.map (chPt m₀) ≫ γ0 ≫ k := by rw [Functor.map_comp, hf0]
        _ = (emb.map (chPt m₀) ≫ k0 ≫ H) ≫ k := by simp only [γ0, Category.assoc]
        _ = g ≫ k := by rw [hγ0_0]
        _ = (emb.map (chPt m₀) ≫ k1 ≫ H) ≫ k := by rw [hγ1_0]
        _ = emb.map (chPt m₀) ≫ γ1 ≫ k := by simp only [γ1, Category.assoc]
        _ = emb.map (chPt m₀ ≫ f1) := by rw [Functor.map_comp, hf1]
    exact congrArg (fun u : CompHaus.of PUnit ⟶ Xα => u PUnit.unit)
      (hfaith.map_injective hEq)
  have hf0_1 : f0 m₁ = xZero α := by
    have hEq : emb.map (chPt m₁ ≫ f0) = emb.map (chPt (xZero α)) := by
      rw [Functor.map_comp, hf0, ← Category.assoc]
      change (emb.map (chPt m₁) ≫ k0 ≫ H) ≫ k = emb.map (chPt (xZero α))
      rw [hγ0_1]
      simpa only [q0, Category.assoc] using hk0
    exact congrArg (fun u : CompHaus.of PUnit ⟶ Xα => u PUnit.unit)
      (hfaith.map_injective hEq)
  have hf1_1 : f1 m₁ = xOne α := by
    have hEq : emb.map (chPt m₁ ≫ f1) = emb.map (chPt (xOne α)) := by
      rw [Functor.map_comp, hf1, ← Category.assoc]
      change (emb.map (chPt m₁) ≫ k1 ≫ H) ≫ k = emb.map (chPt (xOne α))
      rw [hγ1_1]
      simpa only [q1, Category.assoc] using hk1
    exact congrArg (fun u : CompHaus.of PUnit ⟶ Xα => u PUnit.unit)
      (hfaith.map_injective hEq)
  let glue : WSet → XSpace α := fun p => if p.1.2 = m₀ then f0 p.1.1 else f1 p.1.2
  have hglue_cont : Continuous glue := by
    let L : Set WSet := {p | p.1.2 = m₀}
    let R : Set WSet := {p | p.1.1 = m₀}
    have hL_cl : IsClosed L := isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
    have hR_cl : IsClosed R := isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
    have hcov : L ∪ R = Set.univ := by
      ext ⟨⟨a, b⟩, hab⟩; exact ⟨fun _ => trivial, fun _ => hab.symm⟩
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hL_cl hR_cl
    · have hc : Continuous (fun p : WSet => f0 p.1.1) :=
        f0.hom.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)
      refine hc.continuousOn.congr fun p hp => ?_
      change (if p.1.2 = m₀ then f0 p.1.1 else f1 p.1.2) = f0 p.1.1
      exact if_pos hp
    · have hc : Continuous (fun p : WSet => f1 p.1.2) :=
        f1.hom.hom.continuous.comp (continuous_snd.comp continuous_subtype_val)
      refine hc.continuousOn.congr fun p hp => ?_
      change (if p.1.2 = m₀ then f0 p.1.1 else f1 p.1.2) = f1 p.1.2
      split_ifs with h2
      · rw [hp, h2, hmatch]
      · rfl
  refine ⟨⟨glue, hglue_cont⟩, ?_, ?_⟩
  · change (if m₀ = m₀ then f0 m₁ else f1 m₀) = xZero α
    rw [if_pos rfl, hf0_1]
  · change (if m₁ = m₀ then f0 m₀ else f1 m₁) = xOne α
    split_ifs with h
    · rw [hmatch, ← h, hf1_1]
    · exact hf1_1

end AbstractEngine

/-! Part 4: Concrete embeddings `CompHaus.{0} ⥤ C` for all five categories -/

/-- Helper: complete densely ordered nontrivial linear order is a `CompHaus`
monoid under `min`. -/
private lemma ch_complete_order_contract {C : Type*} [Category C] (emb : CompHaus.{0} ⥤ C)
    (hterm : IsTerminal (emb.obj (CompHaus.of PUnit)))
    (hprod : ∀ A B : CompHaus.{0},
      IsLimit (BinaryFan.mk (emb.map (chFst A B)) (emb.map (chSnd A B))))
    (Param : C → Prop)
    (L : Type) [CompleteLinearOrder L] [DenselyOrdered L]
    [TopologicalSpace L] [OrderTopology L]
    (hPL : Param (emb.obj (CompHaus.of L))) :
    CatHomotopyEquivVia Param (emb.map (chToPt (CompHaus.of L))) :=
  contract_of_monoid emb hterm hprod Param hPL (⊥ : L) (⊤ : L)
    (chHom ⟨fun p => min p.1 p.2, continuous_fst.min continuous_snd⟩)
    (fun _ => min_eq_left bot_le)
    (fun _ => min_eq_right le_top)

/-- Shared C-homotopy contradiction for categories whose objects have underlying
topological spaces (handles `TopCat.{0}`, `CompactlyGenerated.{0, 0}`, `CGWH`). -/
private lemma chomotopy_top_obstruction {C : Type*} [Category C]
    (emb : CompHaus.{0} ⥤ C) (U : C ⥤ TopCat.{0})
    (eU : ∀ X : CompHaus.{0}, U.obj (emb.obj X) ≅ X.toTop)
    (heU_nat : ∀ {X Y : CompHaus.{0}} (f : X ⟶ Y),
      U.map (emb.map f) ≫ (eU Y).hom = (eU X).hom ≫ compHausToTop.{0}.map f)
    (hfull : emb.Full) (hfaith : emb.Faithful)
    (hterm : IsTerminal (emb.obj (CompHaus.of PUnit)))
    (hprod : ∀ A B : CompHaus.{0},
      IsLimit (BinaryFan.mk (emb.map (chFst A B)) (emb.map (chSnd A B))))
    (Param : C → Prop)
    (hParam_conn : ∀ Z, Param Z → ConnectedSpace (U.obj Z))
    (hParam_of_conn : ∀ X : CompHaus.{0}, ConnectedSpace X → Param (emb.obj X))
    (hBool_lift : ∀ (I : C) (f : C(U.obj I, Bool)),
      ∃ φ : I ⟶ emb.obj (CompHaus.of Bool),
        ∀ x : U.obj I, ((eU (CompHaus.of Bool)).hom (U.map φ x) : Bool) = f x)
    (hM : HasModelStructureWith C Param) : False := by
  obtain ⟨M, hw⟩ := hM
  letI : ModelCategory C := M
  have hconn : ∀ (Z : C), Param Z →
      ∀ (z₀ z₁ : emb.obj (CompHaus.of PUnit) ⟶ Z) (φ : Z ⟶ emb.obj (CompHaus.of Bool)),
        z₀ ≫ φ = z₁ ≫ φ := by
    intro Z hPZ z₀ z₁ φ
    haveI : ConnectedSpace (U.obj Z) := hParam_conn Z hPZ
    have hconst : ∀ a b : U.obj Z,
        ((eU (CompHaus.of Bool)).hom (U.map φ a) : Bool) =
        ((eU (CompHaus.of Bool)).hom (U.map φ b) : Bool) := fun a b =>
      PreconnectedSpace.constant inferInstance
        ((U.map φ ≫ (eU (CompHaus.of Bool)).hom).hom.continuous) (x := a) (y := b)
    haveI : emb.Full := hfull
    let g0 := emb.preimage (z₀ ≫ φ)
    let g1 := emb.preimage (z₁ ≫ φ)
    have hg0 : emb.map g0 = z₀ ≫ φ := emb.map_preimage _
    have hg1 : emb.map g1 = z₁ ≫ φ := emb.map_preimage _
    rw [← hg0, ← hg1]
    congr 1
    ext ⟨⟩
    have h0 : ((eU (CompHaus.of Bool)).hom (U.map (emb.map g0) ((eU (CompHaus.of PUnit)).inv PUnit.unit)) : Bool) =
        g0 PUnit.unit := by
      have := congrArg (fun u : U.obj (emb.obj (CompHaus.of PUnit)) ⟶ (CompHaus.of Bool).toTop =>
        (u ((eU (CompHaus.of PUnit)).inv PUnit.unit) : Bool)) (heU_nat g0)
      change ((eU (CompHaus.of Bool)).hom (U.map (emb.map g0) ((eU (CompHaus.of PUnit)).inv PUnit.unit)) : Bool) =
        g0 ((eU (CompHaus.of PUnit)).hom ((eU (CompHaus.of PUnit)).inv PUnit.unit)) at this
      exact this.trans (congrArg g0 (Subsingleton.elim (α := PUnit) _ _))
    have h1 : ((eU (CompHaus.of Bool)).hom (U.map (emb.map g1) ((eU (CompHaus.of PUnit)).inv PUnit.unit)) : Bool) =
        g1 PUnit.unit := by
      have := congrArg (fun u : U.obj (emb.obj (CompHaus.of PUnit)) ⟶ (CompHaus.of Bool).toTop =>
        (u ((eU (CompHaus.of PUnit)).inv PUnit.unit) : Bool)) (heU_nat g1)
      change ((eU (CompHaus.of Bool)).hom (U.map (emb.map g1) ((eU (CompHaus.of PUnit)).inv PUnit.unit)) : Bool) =
        g1 ((eU (CompHaus.of PUnit)).hom ((eU (CompHaus.of PUnit)).inv PUnit.unit)) at this
      exact this.trans (congrArg g1 (Subsingleton.elim (α := PUnit) _ _))
    rw [hg0, Functor.map_comp] at h0
    rw [hg1, Functor.map_comp] at h1
    exact h0.symm.trans ((hconst _ _).trans h1)
  obtain ⟨I, i, -, -, hI_conn, hI_ext⟩ :=
    abstract_universal emb hfull hfaith hterm Param hconn hw
  obtain ⟨L, ord, dense, nontriv, ⟨eL⟩⟩ := largeOrder (Set (U.obj I))
  letI : TopologicalSpace L := Preorder.topology L
  haveI : OrderTopology L := ⟨rfl⟩
  haveI : ConnectedSpace L := { toPreconnectedSpace := inferInstance, toNonempty := ⟨⊥⟩ }
  let XL : CompHaus.{0} := CompHaus.of L
  have hXL : CatHomotopyEquivVia Param (emb.map (chToPt XL)) :=
    ch_complete_order_contract emb hterm hprod Param L (hParam_of_conn XL inferInstance)
  obtain ⟨k, hk0, hk1⟩ := hI_ext XL hXL (⊥ : L) (⊤ : L)
  let pt0 : U.obj I := U.map (emb.map (chPt false) ≫ i) ((eU (CompHaus.of PUnit)).inv PUnit.unit)
  let pt1 : U.obj I := U.map (emb.map (chPt true) ≫ i) ((eU (CompHaus.of PUnit)).inv PUnit.unit)
  let kf : U.obj I → L := fun x => (eU XL).hom (U.map k x)
  have hkf_cont : Continuous kf := (U.map k ≫ (eU XL).hom).hom.continuous
  have hkf0 : kf pt0 = ⊥ := by
    have h1 : U.map k pt0 = U.map (emb.map (chPt (⊥ : L))) ((eU (CompHaus.of PUnit)).inv PUnit.unit) := by
      have hmap : U.map (emb.map (chPt false) ≫ i ≫ k) = U.map (emb.map (chPt (⊥ : L))) :=
        congrArg U.map hk0
      have := congrArg (fun u : U.obj (emb.obj (CompHaus.of PUnit)) ⟶ U.obj (emb.obj XL) =>
        u ((eU (CompHaus.of PUnit)).inv PUnit.unit)) hmap
      simpa only [pt0, Functor.map_comp, TopCat.hom_comp, ContinuousMap.comp_apply] using this
    change (eU XL).hom (U.map k pt0) = ⊥
    rw [h1]
    have hnat := congrArg (fun u : U.obj (emb.obj (CompHaus.of PUnit)) ⟶ XL.toTop =>
      (u ((eU (CompHaus.of PUnit)).inv PUnit.unit) : L)) (heU_nat (chPt (X := XL) (⊥ : L)))
    exact hnat
  have hkf1 : kf pt1 = ⊤ := by
    have h1 : U.map k pt1 = U.map (emb.map (chPt (⊤ : L))) ((eU (CompHaus.of PUnit)).inv PUnit.unit) := by
      have hmap : U.map (emb.map (chPt true) ≫ i ≫ k) = U.map (emb.map (chPt (⊤ : L))) :=
        congrArg U.map hk1
      have := congrArg (fun u : U.obj (emb.obj (CompHaus.of PUnit)) ⟶ U.obj (emb.obj XL) =>
        u ((eU (CompHaus.of PUnit)).inv PUnit.unit)) hmap
      simpa only [pt1, Functor.map_comp, TopCat.hom_comp, ContinuousMap.comp_apply] using this
    change (eU XL).hom (U.map k pt1) = ⊤
    rw [h1]
    have hnat := congrArg (fun u : U.obj (emb.obj (CompHaus.of PUnit)) ⟶ XL.toTop =>
      (u ((eU (CompHaus.of PUnit)).inv PUnit.unit) : L)) (heU_nat (chPt (X := XL) (⊤ : L)))
    exact hnat
  have hsurj : Function.Surjective kf := by
    intro y
    by_cases hy0 : y = ⊥
    · exact ⟨pt0, hkf0.trans hy0.symm⟩
    by_cases hy1 : y = ⊤
    · exact ⟨pt1, hkf1.trans hy1.symm⟩
    by_contra hmiss
    push_neg at hmiss
    have hopen_gt : IsOpen {x : U.obj I | y < kf x} := isOpen_Ioi.preimage hkf_cont
    have hopen_lt : IsOpen {x : U.obj I | kf x < y} := isOpen_Iio.preimage hkf_cont
    have hcompl : {x : U.obj I | ¬ y < kf x} = {x : U.obj I | kf x < y} := by
      ext x
      simp only [Set.mem_setOf_eq, not_lt]
      exact ⟨fun h => lt_of_le_of_ne h (hmiss x), le_of_lt⟩
    have hdec_cont : Continuous (fun x : U.obj I => decide (y < kf x)) := by
      rw [continuous_discrete_rng]
      intro b
      cases b
      · have : (fun x : U.obj I => decide (y < kf x)) ⁻¹' {false} = {x | ¬ y < kf x} := by
          ext x; simp
        rw [this, hcompl]; exact hopen_lt
      · have : (fun x : U.obj I => decide (y < kf x)) ⁻¹' {true} = {x | y < kf x} := by
          ext x; simp
        rw [this]; exact hopen_gt
    obtain ⟨φ, hφ⟩ := hBool_lift I ⟨fun x => decide (y < kf x), hdec_cont⟩
    have heq := congrArg (fun u : emb.obj (CompHaus.of PUnit) ⟶ emb.obj (CompHaus.of Bool) =>
      ((eU (CompHaus.of Bool)).hom (U.map u ((eU (CompHaus.of PUnit)).inv PUnit.unit)) : Bool))
      (hI_conn φ)
    have hL0 : ((eU (CompHaus.of Bool)).hom
        (U.map (emb.map (chPt false) ≫ i ≫ φ) ((eU (CompHaus.of PUnit)).inv PUnit.unit)) : Bool) =
        false := by
      have : U.map (emb.map (chPt false) ≫ i ≫ φ) ((eU (CompHaus.of PUnit)).inv PUnit.unit) =
          U.map φ pt0 := by simp [pt0, Functor.map_comp]
      rw [this, hφ pt0]
      change decide (y < kf pt0) = false
      rw [hkf0]
      exact decide_eq_false (not_lt.mpr bot_le)
    have hL1 : ((eU (CompHaus.of Bool)).hom
        (U.map (emb.map (chPt true) ≫ i ≫ φ) ((eU (CompHaus.of PUnit)).inv PUnit.unit)) : Bool) =
        true := by
      have : U.map (emb.map (chPt true) ≫ i ≫ φ) ((eU (CompHaus.of PUnit)).inv PUnit.unit) =
          U.map φ pt1 := by simp [pt1, Functor.map_comp]
      rw [this, hφ pt1]
      change decide (y < kf pt1) = true
      rw [hkf1]
      exact decide_eq_true (lt_of_le_of_ne le_top hy1)
    rw [hL0, hL1] at heq
    exact Bool.false_ne_true heq
  exact Function.cantor_injective (Function.surjInv hsurj ∘ eL)
    ((Function.injective_surjInv hsurj).comp eL.injective)

/-! Category 1: `TopCat.{0}` -/

private def top_isTerminal : IsTerminal (compHausToTop.{0}.obj (CompHaus.of PUnit)) :=
  IsTerminal.ofUniqueHom (fun X => TopCat.ofHom (ContinuousMap.const X PUnit.unit))
    (fun _ _ => TopCat.ext fun _ => Subsingleton.elim (α := PUnit) _ _)

private def top_isProduct (A B : CompHaus.{0}) :
    IsLimit (BinaryFan.mk (compHausToTop.{0}.map (chFst A B))
      (compHausToTop.{0}.map (chSnd A B))) :=
  BinaryFan.IsLimit.mk _
    (fun f g => TopCat.ofHom ⟨fun x => (f x, g x), f.hom.continuous.prodMk g.hom.continuous⟩)
    (fun _ _ => TopCat.ext fun _ => rfl)
    (fun _ _ => TopCat.ext fun _ => rfl)
    (fun f g m h1 h2 => TopCat.ext fun x => Prod.ext
      (show (m x).1 = f x from congrArg (fun u : _ ⟶ A.toTop => u x) h1)
      (show (m x).2 = g x from congrArg (fun u : _ ⟶ B.toTop => u x) h2))

private lemma disproof_top_chomotopy :
    ¬ HasModelStructureWith TopCat.{0} (fun Z => ConnectedSpace Z) :=
  chomotopy_top_obstruction compHausToTop.{0} (𝟭 TopCat.{0})
    (fun _ => Iso.refl _) (fun _ => by simp; rfl)
    inferInstance inferInstance top_isTerminal top_isProduct
    (fun Z => ConnectedSpace Z) (fun _ h => h) (fun _ h => h)
    (fun _ f => ⟨TopCat.ofHom f, fun _ => rfl⟩)

private lemma disproof_top_pseudo :
    ¬ HasModelStructureWith TopCat.{0} IsContinuumTop := by
  rintro ⟨M, hw⟩
  letI : ModelCategory TopCat.{0} := M
  refine abstract_pseudo_obstruction compHausToTop.{0} inferInstance inferInstance
    top_isTerminal IsContinuumTop ?_ hw top_isProduct ?_ ?_
  · rintro Z ⟨M, _, _, hM, ⟨iso⟩⟩ z₀ z₁ φ
    haveI : ConnectedSpace M := hM
    ext ⟨⟩
    let f : M → Bool := fun m => (iso.inv ≫ φ) m
    have hc : Continuous f := (iso.inv ≫ φ).hom.continuous
    have : DiscreteTopology Bool := ⟨rfl⟩
    have h : f (iso.hom (z₀ PUnit.unit)) = f (iso.hom (z₁ PUnit.unit)) :=
      PreconnectedSpace.constant inferInstance hc
    have hinv : ∀ z : Z, iso.inv (iso.hom z) = z := fun z =>
      congrArg (fun u : Z ⟶ Z => u z) iso.hom_inv_id
    change φ (iso.inv (iso.hom (z₀ PUnit.unit))) = φ (iso.inv (iso.hom (z₁ PUnit.unit))) at h
    rw [hinv, hinv] at h
    exact h
  · rintro Z ⟨M, _, _, hM, ⟨iso⟩⟩
    exact ⟨M, inferInstance, inferInstance, hM, ⟨iso⟩⟩
  · intro M _ _ hM
    exact ⟨M, inferInstance, inferInstance, hM, ⟨Iso.refl _⟩⟩

/-! Category 2: `CompactlyGenerated.{0, 0}` -/

private lemma compHaus_uCompactlyGenerated (X : CompHaus.{0}) :
    UCompactlyGeneratedSpace.{0, 0} X.toTop :=
  uCompactlyGeneratedSpace_of_isClosed fun _ h => h X ⟨id, continuous_id⟩

private def compHausToCG : CompHaus.{0} ⥤ CompactlyGenerated.{0, 0} where
  obj X := { toTop := X.toTop, is_compactly_generated := compHaus_uCompactlyGenerated X }
  map f := InducedCategory.homMk f.hom

private instance : compHausToCG.Full where
  map_surjective f := ⟨chHom f.hom.hom, rfl⟩

private instance : compHausToCG.Faithful where
  map_injective {X Y} {f g} h := by
    ext x
    exact congrArg (fun u : compHausToCG.obj X ⟶ compHausToCG.obj Y => u.hom x) h

private def cg_isTerminal : IsTerminal (compHausToCG.obj (CompHaus.of PUnit)) :=
  IsTerminal.ofUniqueHom
    (fun X => InducedCategory.homMk (TopCat.ofHom (ContinuousMap.const X PUnit.unit)))
    (fun _ _ => by ext x; rfl)

private def cg_isProduct (A B : CompHaus.{0}) :
    IsLimit (BinaryFan.mk (compHausToCG.map (chFst A B)) (compHausToCG.map (chSnd A B))) :=
  BinaryFan.IsLimit.mk _
    (fun f g => InducedCategory.homMk (TopCat.ofHom
      ⟨fun x => (f.hom x, g.hom x), f.hom.hom.continuous.prodMk g.hom.hom.continuous⟩))
    (fun _ _ => by ext x; rfl)
    (fun _ _ => by ext x; rfl)
    (fun f g m h1 h2 => by
      ext x
      have e1 : (m.hom x : A × B).1 = f.hom x :=
        congrArg (fun u : _ ⟶ compHausToCG.obj A => u.hom x) h1
      have e2 : (m.hom x : A × B).2 = g.hom x :=
        congrArg (fun u : _ ⟶ compHausToCG.obj B => u.hom x) h2
      exact Prod.ext e1 e2)

private lemma disproof_cg_chomotopy :
    ¬ HasModelStructureWith CompactlyGenerated.{0, 0} (fun Z => ConnectedSpace Z) :=
  chomotopy_top_obstruction compHausToCG CompactlyGenerated.compactlyGeneratedToTop.{0, 0}
    (fun _ => Iso.refl _) (fun _ => by simp; rfl)
    inferInstance inferInstance cg_isTerminal cg_isProduct
    (fun Z => ConnectedSpace Z) (fun _ h => h) (fun _ h => h)
    (fun _ f => ⟨InducedCategory.homMk (TopCat.ofHom f), fun _ => rfl⟩)

private lemma disproof_cg_pseudo :
    ¬ HasModelStructureWith CompactlyGenerated.{0, 0} IsContinuumCG := by
  rintro ⟨M, hw⟩
  letI : ModelCategory CompactlyGenerated.{0, 0} := M
  refine abstract_pseudo_obstruction compHausToCG inferInstance inferInstance
    cg_isTerminal IsContinuumCG ?_ hw cg_isProduct ?_ ?_
  · rintro Z ⟨M, _, _, hM, ⟨iso⟩⟩ z₀ z₁ φ
    haveI : ConnectedSpace M := hM
    ext x
    let f : M → Bool := fun m => (iso.inv ≫ CompactlyGenerated.compactlyGeneratedToTop.map φ) m
    have hc : Continuous f :=
      (iso.inv ≫ CompactlyGenerated.compactlyGeneratedToTop.map φ).hom.continuous
    have : DiscreteTopology Bool := ⟨rfl⟩
    have h : f (iso.hom (z₀.hom x)) = f (iso.hom (z₁.hom x)) :=
      PreconnectedSpace.constant inferInstance hc
    have hinv : ∀ z : Z.toTop, iso.inv (iso.hom z) = z := fun z =>
      congrArg (fun u : Z.toTop ⟶ Z.toTop => u z) iso.hom_inv_id
    change φ.hom (iso.inv (iso.hom (z₀.hom x))) = φ.hom (iso.inv (iso.hom (z₁.hom x))) at h
    rw [hinv, hinv] at h
    exact h
  · rintro Z ⟨M, _, _, hM, ⟨iso⟩⟩
    exact ⟨M, inferInstance, inferInstance, hM,
      ⟨CompactlyGenerated.fullyFaithfulCompactlyGeneratedToTop.preimageIso iso⟩⟩
  · intro M _ _ hM
    exact ⟨M, inferInstance, inferInstance, hM, ⟨Iso.refl _⟩⟩

/-! Category 3: `CGWH` -/

private lemma isWeaklyHausdorff_of_t2 (X : Type) [TopologicalSpace X] [T2Space X] :
    IsWeaklyHausdorff X :=
  fun _ _ _ _ f => (isCompact_range f.continuous).isClosed

private def compHausToCGWH : CompHaus.{0} ⥤ CGWH where
  obj X := ⟨compHausToCG.obj X, isWeaklyHausdorff_of_t2 X⟩
  map f := ObjectProperty.homMk (compHausToCG.map f)

private def cgwhToTop : CGWH ⥤ TopCat.{0} :=
  ObjectProperty.ι _ ⋙ CompactlyGenerated.compactlyGeneratedToTop.{0, 0}

private instance : compHausToCGWH.Full where
  map_surjective f := ⟨chHom f.hom.hom.hom, rfl⟩

private instance : compHausToCGWH.Faithful where
  map_injective {X Y} {f g} h :=
    compHausToCG.map_injective (congrArg (ObjectProperty.ι _).map h)

private def cgwh_isTerminal : IsTerminal (compHausToCGWH.obj (CompHaus.of PUnit)) :=
  IsTerminal.ofUniqueHom
    (fun X => ObjectProperty.homMk
      (InducedCategory.homMk (TopCat.ofHom (ContinuousMap.const X.obj PUnit.unit))))
    (fun _ _ => by
      apply ObjectProperty.hom_ext
      ext x; rfl)

private def cgwh_isProduct (A B : CompHaus.{0}) :
    IsLimit (BinaryFan.mk (compHausToCGWH.map (chFst A B)) (compHausToCGWH.map (chSnd A B))) :=
  BinaryFan.IsLimit.mk _
    (fun f g => ObjectProperty.homMk (InducedCategory.homMk (TopCat.ofHom
      ⟨fun x => (f.hom.hom x, g.hom.hom x),
        f.hom.hom.hom.continuous.prodMk g.hom.hom.hom.continuous⟩)))
    (fun _ _ => by apply ObjectProperty.hom_ext; ext x; rfl)
    (fun _ _ => by apply ObjectProperty.hom_ext; ext x; rfl)
    (fun f g m h1 h2 => by
      apply ObjectProperty.hom_ext
      ext x
      have e1 : (m.hom.hom x : A × B).1 = f.hom.hom x :=
        congrArg (fun u : _ ⟶ compHausToCGWH.obj A => u.hom.hom x) h1
      have e2 : (m.hom.hom x : A × B).2 = g.hom.hom x :=
        congrArg (fun u : _ ⟶ compHausToCGWH.obj B => u.hom.hom x) h2
      exact Prod.ext e1 e2)

private lemma disproof_cgwh_chomotopy :
    ¬ HasModelStructureWith CGWH (fun Z => ConnectedSpace Z.obj) :=
  chomotopy_top_obstruction compHausToCGWH cgwhToTop
    (fun _ => Iso.refl _) (fun _ => by simp; rfl)
    inferInstance inferInstance cgwh_isTerminal cgwh_isProduct
    (fun Z => ConnectedSpace Z.obj) (fun _ h => h) (fun _ h => h)
    (fun _ f => ⟨ObjectProperty.homMk (InducedCategory.homMk (TopCat.ofHom f)), fun _ => rfl⟩)

private lemma disproof_cgwh_pseudo :
    ¬ HasModelStructureWith CGWH IsContinuumCGWH := by
  rintro ⟨M, hw⟩
  letI : ModelCategory CGWH := M
  refine abstract_pseudo_obstruction compHausToCGWH inferInstance inferInstance
    cgwh_isTerminal IsContinuumCGWH ?_ hw cgwh_isProduct ?_ ?_
  · rintro Z ⟨M, _, _, hM, ⟨iso⟩⟩ z₀ z₁ φ
    haveI : ConnectedSpace M := hM
    apply ObjectProperty.hom_ext
    ext x
    let f : M → Bool := fun m => (iso.inv ≫ cgwhToTop.map φ) m
    have hc : Continuous f := (iso.inv ≫ cgwhToTop.map φ).hom.continuous
    have : DiscreteTopology Bool := ⟨rfl⟩
    have h : f (iso.hom (z₀.hom.hom x)) = f (iso.hom (z₁.hom.hom x)) :=
      PreconnectedSpace.constant inferInstance hc
    have hinv : ∀ z : Z.obj.toTop, iso.inv (iso.hom z) = z := fun z =>
      congrArg (fun u : Z.obj.toTop ⟶ Z.obj.toTop => u z) iso.hom_inv_id
    change φ.hom.hom (iso.inv (iso.hom (z₀.hom.hom x))) =
      φ.hom.hom (iso.inv (iso.hom (z₁.hom.hom x))) at h
    rw [hinv, hinv] at h
    exact h
  · rintro Z ⟨M, _, _, hM, ⟨iso⟩⟩
    have isoCG : Z.obj ≅ compHausToCG.obj (CompHaus.of M) :=
      CompactlyGenerated.fullyFaithfulCompactlyGeneratedToTop.preimageIso iso
    exact ⟨M, inferInstance, inferInstance, hM,
      ⟨(ObjectProperty.fullyFaithfulι _).preimageIso isoCG⟩⟩
  · intro M _ _ hM
    exact ⟨M, inferInstance, inferInstance, hM, ⟨Iso.refl _⟩⟩

/-! Category 4: `CondensedSetCS` -/

/-- Iterative powerset cardinal `iterPow μ n`, whose supremum is an uncountable
strong limit cardinal strictly above `μ`. -/
private noncomputable def iterPow (μ : Cardinal.{0}) : ℕ → Cardinal.{0}
  | 0 => max Cardinal.aleph0 μ
  | n + 1 => (2 : Cardinal.{0}) ^ iterPow μ n

private lemma iterPow_lt_succ (μ : Cardinal.{0}) (n : ℕ) :
    iterPow μ n < iterPow μ (n + 1) :=
  Cardinal.cantor (iterPow μ n)

private lemma exists_strong_limit_gt (μ : Cardinal.{0}) :
    ∃ κ : Cardinal.{0}, Cardinal.aleph0 < κ ∧ μ < κ ∧
      ∀ ν : Cardinal.{0}, ν < κ → (2 : Cardinal.{0}) ^ ν < κ := by
  let κ : Cardinal.{0} := iSup (iterPow μ)
  have hbdd : BddAbove (Set.range (iterPow μ)) := Cardinal.bddAbove_range _
  have hle : ∀ n, iterPow μ n ≤ κ := fun n => le_ciSup hbdd n
  refine ⟨κ, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le (iterPow_lt_succ μ 0) (hle 1))
  · exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le (iterPow_lt_succ μ 0) (hle 1))
  · intro ν hν
    obtain ⟨n, hn⟩ := (lt_ciSup_iff hbdd).mp hν
    have hpow : (2 : Cardinal.{0}) ^ ν ≤ (2 : Cardinal.{0}) ^ iterPow μ n :=
      Cardinal.power_le_power_left (by norm_num) (le_of_lt hn)
    exact lt_of_le_of_lt hpow (lt_of_lt_of_le (iterPow_lt_succ μ (n + 1)) (hle (n + 2)))

private lemma isSmallCondensed_rep (X : CompHaus.{0}) :
    IsSmallCondensed (topToSheaf0.obj X.toTop) := by
  obtain ⟨κ, hκ_inf, hX_lt, hκ_sl⟩ := exists_strong_limit_gt (Cardinal.mk X)
  refine ⟨κ, hκ_inf, hκ_sl, fun S => ⟨?_, ?_⟩⟩
  · intro f
    let f' : C(S, X) := f
    refine ⟨X, hX_lt, chHom f', ContinuousMap.id X, ?_⟩
    change ContinuousMap.comp (ContinuousMap.id X) f' = f'
    ext s; rfl
  · intro T₁ T₂ hT₁ hT₂ u₁ u₂ g₁ g₂ hEq
    let g₁' : C(T₁, X) := g₁
    let g₂' : C(T₂, X) := g₂
    let E : Set (T₁ × T₂) := {p | g₁' p.1 = g₂' p.2}
    have hE_closed : IsClosed E :=
      isClosed_eq (g₁'.continuous.comp continuous_fst) (g₂'.continuous.comp continuous_snd)
    haveI : CompactSpace E := isCompact_iff_compactSpace.mp hE_closed.isCompact
    let T₃ : CompHaus.{0} := CompHaus.of E
    have hT₃_lt : Cardinal.mk T₃ < κ := by
      have hsub : Cardinal.mk T₃ ≤ Cardinal.mk (T₁ × T₂) :=
        Cardinal.mk_subtype_le E
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id] at hsub
      let m := max (Cardinal.mk T₁) (Cardinal.mk T₂)
      have hm_lt : m < κ := max_lt hT₁ hT₂
      have hm_inf : Cardinal.aleph0 ≤ max Cardinal.aleph0 m := le_max_left _ _
      have hmul : Cardinal.mk T₁ * Cardinal.mk T₂ ≤
          max Cardinal.aleph0 m * max Cardinal.aleph0 m :=
        mul_le_mul' (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_trans (le_max_right _ _) (le_max_right _ _))
      rw [Cardinal.mul_eq_self hm_inf] at hmul
      exact lt_of_le_of_lt (le_trans hsub hmul) (max_lt hκ_inf hm_lt)
    have hu_mem : ∀ s : S, (u₁ s, u₂ s) ∈ E := fun s => by
      have := congrArg (fun f : C(S, X) => f s) hEq
      exact this
    let u₃ : S ⟶ T₃ := chHom
      ⟨fun s => ⟨(u₁ s, u₂ s), hu_mem s⟩,
        (u₁.hom.hom.continuous.prodMk u₂.hom.hom.continuous).subtype_mk _⟩
    let p₁ : T₃ ⟶ T₁ := chHom ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩
    let p₂ : T₃ ⟶ T₂ := chHom ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩
    refine ⟨T₃, hT₃_lt, u₃, p₁, p₂, by ext s; rfl, by ext s; rfl, ?_⟩
    change ContinuousMap.comp g₁' p₁.hom.hom = ContinuousMap.comp g₂' p₂.hom.hom
    ext p
    exact p.2

private noncomputable def compHausToCS : CompHaus.{0} ⥤ CondensedSetCS where
  obj X := ⟨topToSheaf0.obj X.toTop, isSmallCondensed_rep X⟩
  map f := ObjectProperty.homMk (topToSheaf0.map (compHausToTop.map f))

private abbrev csEval {I : CondensedSetCS} {X : CompHaus.{0}}
    (f : I ⟶ compHausToCS.obj X) (S : CompHaus.{0}) (a : I.obj.obj.obj ⟨S⟩) : C(S, X) :=
  f.hom.hom.app ⟨S⟩ a

private instance : compHausToCS.Full where
  map_surjective {X Y} φ := by
    let f0 : C(X, Y) := csEval φ X (ContinuousMap.id X)
    refine ⟨chHom f0, ?_⟩
    apply ObjectProperty.hom_ext
    apply Sheaf.hom_ext
    ext ⟨S⟩ g
    let g' : C(S, X) := g
    have hnat := congrArg (fun u => u (ContinuousMap.id X)) (φ.hom.hom.naturality (chHom g').op)
    exact hnat.symm

private instance : compHausToCS.Faithful where
  map_injective {X Y} {f g} h := by
    have h1 := congrArg (fun u : compHausToCS.obj X ⟶ compHausToCS.obj Y =>
      csEval u X (ContinuousMap.id X)) h
    ext x
    exact congrArg (fun k : C(X, Y) => k x) h1

private noncomputable def cs_isTerminal : IsTerminal (compHausToCS.obj (CompHaus.of PUnit)) :=
  IsTerminal.ofUniqueHom
    (fun F => ObjectProperty.homMk
      ⟨⟨fun _ => ↾fun _ => ContinuousMap.const _ PUnit.unit,
        fun _ _ _ => by ext x; rfl⟩⟩)
    (fun F m => by
      apply ObjectProperty.hom_ext
      apply Sheaf.hom_ext
      ext ⟨S⟩ x
      change csEval m S x = ContinuousMap.const _ PUnit.unit
      ext s)

private noncomputable def cs_isProduct (A B : CompHaus.{0}) :
    IsLimit (BinaryFan.mk (compHausToCS.map (chFst A B)) (compHausToCS.map (chSnd A B))) :=
  BinaryFan.IsLimit.mk _
    (fun {F} f g => ObjectProperty.homMk
      ⟨⟨fun ⟨S⟩ => ↾fun x =>
          let fx : C(S, A) := csEval f S x
          let gx : C(S, B) := csEval g S x
          ⟨fun s => (fx s, gx s), fx.continuous.prodMk gx.continuous⟩,
        fun {S T} u => by
          ext x
          change (ContinuousMap.mk _ _ : C(T.unop, A × B)) = ContinuousMap.mk _ _
          ext t
          · exact congrArg (fun h => (h x : C(T.unop, A)) t) (f.hom.hom.naturality u)
          · exact congrArg (fun h => (h x : C(T.unop, B)) t) (g.hom.hom.naturality u)⟩⟩)
    (fun f g => by
      apply ObjectProperty.hom_ext; apply Sheaf.hom_ext; ext ⟨S⟩ x
      change (ContinuousMap.comp _ _ : C(S, A)) = csEval f S x
      ext s; rfl)
    (fun f g => by
      apply ObjectProperty.hom_ext; apply Sheaf.hom_ext; ext ⟨S⟩ x
      change (ContinuousMap.comp _ _ : C(S, B)) = csEval g S x
      ext s; rfl)
    (fun f g m h1 h2 => by
      apply ObjectProperty.hom_ext; apply Sheaf.hom_ext; ext ⟨S⟩ x
      change csEval m S x = ContinuousMap.mk _ _
      ext s
      have e1 := congrArg (fun u : _ ⟶ compHausToCS.obj A => csEval u S x s) h1
      have e2 := congrArg (fun u : _ ⟶ compHausToCS.obj B => csEval u S x s) h2
      exact Prod.ext e1 e2)

/-- `compHausToCS.obj (CompHaus.of Bool)` is a binary coproduct of two terminal
objects in `CondensedSetCS`. -/
private noncomputable def cs_bool_isCoproduct :
    IsColimit (BinaryCofan.mk (compHausToCS.map (chPt (X := CompHaus.of Bool) false))
      (compHausToCS.map (chPt (X := CompHaus.of Bool) true))) := by
  let bF : CompHaus.of PUnit ⟶ CompHaus.of Bool := chPt (X := CompHaus.of Bool) false
  let bT : CompHaus.of PUnit ⟶ CompHaus.of Bool := chPt (X := CompHaus.of Bool) true
  have hBool_coprod : IsColimit (BinaryCofan.mk bF bT) :=
    BinaryCofan.IsColimit.mk _
      (fun {T} f g => chHom (X := CompHaus.of Bool) (Y := T)
        ⟨fun (b : Bool) => if b then g PUnit.unit else f PUnit.unit, by
          have : DiscreteTopology Bool := ⟨rfl⟩
          exact continuous_of_discreteTopology⟩)
      (fun _ _ => by ext ⟨⟩; rfl)
      (fun _ _ => by ext ⟨⟩; rfl)
      (fun _ _ m h1 h2 => by
        ext b
        cases b
        · exact congrArg (fun u : CompHaus.of PUnit ⟶ _ => u PUnit.unit) h1
        · exact congrArg (fun u : CompHaus.of PUnit ⟶ _ => u PUnit.unit) h2)
  have hBool_prod_op : IsLimit (BinaryFan.mk bF.op bT.op) := by
    refine BinaryFan.IsLimit.mk _ (fun {S} f g => (hBool_coprod.desc (BinaryCofan.mk f.unop g.unop)).op)
      (fun _ _ => Quiver.Hom.unop_inj (hBool_coprod.fac _ ⟨WalkingPair.left⟩))
      (fun _ _ => Quiver.Hom.unop_inj (hBool_coprod.fac _ ⟨WalkingPair.right⟩))
      (fun _ _ m h1 h2 => Quiver.Hom.unop_inj (hBool_coprod.uniq (BinaryCofan.mk _ _) m.unop
        (by rintro ⟨_ | _⟩
            · exact congrArg Quiver.Hom.unop h1
            · exact congrArg Quiver.Hom.unop h2)))
  let mkLim : ∀ W : CondensedSetCS,
      IsLimit (BinaryFan.mk (W.obj.obj.map bF.op) (W.obj.obj.map bT.op)) := fun W => by
    have hP : PreservesFiniteProducts W.obj.obj :=
      (Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition W.obj.obj).mp
        W.obj.property |>.1
    have h1 := isLimitOfPreserves W.obj.obj hBool_prod_op
    exact (IsLimit.equivOfNatIsoOfIso
      (pairComp _ _ W.obj.obj)
      (W.obj.obj.mapCone (BinaryFan.mk bF.op bT.op))
      (BinaryFan.mk (W.obj.obj.map bF.op) (W.obj.obj.map bT.op))
      (BinaryFan.ext (Iso.refl _)
        (by dsimp [BinaryFan.fst]; simp; exact Category.comp_id _)
        (by dsimp [BinaryFan.snd]; simp; exact Category.comp_id _))).toFun h1
  refine BinaryCofan.IsColimit.mk _ (fun {W} f g => ?_) ?_ ?_ ?_
  · let hlim := mkLim W
    let x0 : W.obj.obj.obj ⟨CompHaus.of PUnit⟩ :=
      f.hom.hom.app ⟨CompHaus.of PUnit⟩ (ContinuousMap.id _)
    let x1 : W.obj.obj.obj ⟨CompHaus.of PUnit⟩ :=
      g.hom.hom.app ⟨CompHaus.of PUnit⟩ (ContinuousMap.id _)
    let xb : W.obj.obj.obj ⟨CompHaus.of Bool⟩ :=
      (hlim.lift (BinaryFan.mk (↾fun _ : PUnit => x0) (↾fun _ : PUnit => x1))) PUnit.unit
    refine ObjectProperty.homMk ⟨⟨fun ⟨S⟩ => ↾fun b => W.obj.obj.map (chHom b).op xb, ?_⟩⟩
    intro ⟨S⟩ ⟨T⟩ u
    ext b
    change W.obj.obj.map (chHom (b.comp u.unop.hom.hom)).op xb =
      W.obj.obj.map u (W.obj.obj.map (chHom b).op xb)
    have hcomp : (chHom (b.comp u.unop.hom.hom) : T ⟶ CompHaus.of Bool) =
        u.unop ≫ chHom b := by ext t; rfl
    rw [hcomp, op_comp, Functor.map_comp]
    rfl
  · intro W f g
    let hlim := mkLim W
    let c := BinaryFan.mk
      (↾fun _ : PUnit => f.hom.hom.app ⟨CompHaus.of PUnit⟩ (ContinuousMap.id _))
      (↾fun _ : PUnit => g.hom.hom.app ⟨CompHaus.of PUnit⟩ (ContinuousMap.id _))
    apply ObjectProperty.hom_ext
    apply Sheaf.hom_ext
    ext ⟨S⟩ u
    have hfac : W.obj.obj.map bF.op ((hlim.lift c) PUnit.unit) =
        f.hom.hom.app ⟨CompHaus.of PUnit⟩ (ContinuousMap.id _) :=
      congrArg (fun k => k PUnit.unit) (hlim.fac c ⟨WalkingPair.left⟩)
    have hu : (chHom (bF.hom.hom.comp u) : S ⟶ CompHaus.of Bool) =
        (chHom u) ≫ bF := by ext s; rfl
    change W.obj.obj.map (chHom (bF.hom.hom.comp u)).op ((hlim.lift c) PUnit.unit) =
      f.hom.hom.app ⟨S⟩ u
    rw [hu, op_comp, Functor.map_comp]
    change W.obj.obj.map (chHom u).op (W.obj.obj.map bF.op ((hlim.lift c) PUnit.unit)) = _
    rw [hfac]
    have hnat := congrArg (fun h => h (ContinuousMap.id _)) (f.hom.hom.naturality (chHom u).op)
    exact hnat.symm
  · intro W f g
    let hlim := mkLim W
    let c := BinaryFan.mk
      (↾fun _ : PUnit => f.hom.hom.app ⟨CompHaus.of PUnit⟩ (ContinuousMap.id _))
      (↾fun _ : PUnit => g.hom.hom.app ⟨CompHaus.of PUnit⟩ (ContinuousMap.id _))
    apply ObjectProperty.hom_ext
    apply Sheaf.hom_ext
    ext ⟨S⟩ u
    have hfac : W.obj.obj.map bT.op ((hlim.lift c) PUnit.unit) =
        g.hom.hom.app ⟨CompHaus.of PUnit⟩ (ContinuousMap.id _) :=
      congrArg (fun k => k PUnit.unit) (hlim.fac c ⟨WalkingPair.right⟩)
    have hu : (chHom (bT.hom.hom.comp u) : S ⟶ CompHaus.of Bool) =
        (chHom u) ≫ bT := by ext s; rfl
    change W.obj.obj.map (chHom (bT.hom.hom.comp u)).op ((hlim.lift c) PUnit.unit) =
      g.hom.hom.app ⟨S⟩ u
    rw [hu, op_comp, Functor.map_comp]
    change W.obj.obj.map (chHom u).op (W.obj.obj.map bT.op ((hlim.lift c) PUnit.unit)) = _
    rw [hfac]
    have hnat := congrArg (fun h => h (ContinuousMap.id _)) (g.hom.hom.naturality (chHom u).op)
    exact hnat.symm
  · intro W f g m h1 h2
    let hlim := mkLim W
    let c := BinaryFan.mk
      (↾fun _ : PUnit => f.hom.hom.app ⟨CompHaus.of PUnit⟩ (ContinuousMap.id _))
      (↾fun _ : PUnit => g.hom.hom.app ⟨CompHaus.of PUnit⟩ (ContinuousMap.id _))
    have hmb : m.hom.hom.app ⟨CompHaus.of Bool⟩ (ContinuousMap.id _) =
        (hlim.lift c) PUnit.unit := by
      have hm_eq : (↾fun _ : PUnit => m.hom.hom.app ⟨CompHaus.of Bool⟩ (ContinuousMap.id _)) =
          hlim.lift c := by
        apply hlim.uniq c
        rintro ⟨_ | _⟩
        · ext ⟨⟩
          have hnat := congrArg (fun h => h (ContinuousMap.id _)) (m.hom.hom.naturality bF.op)
          have hf1 := congrArg (fun u : compHausToCS.obj (CompHaus.of PUnit) ⟶ W =>
            u.hom.hom.app ⟨CompHaus.of PUnit⟩ (ContinuousMap.id _)) h1
          exact hnat.symm.trans hf1
        · ext ⟨⟩
          have hnat := congrArg (fun h => h (ContinuousMap.id _)) (m.hom.hom.naturality bT.op)
          have hg1 := congrArg (fun u : compHausToCS.obj (CompHaus.of PUnit) ⟶ W =>
            u.hom.hom.app ⟨CompHaus.of PUnit⟩ (ContinuousMap.id _)) h2
          exact hnat.symm.trans hg1
      exact congrArg (fun k => k PUnit.unit) hm_eq
    apply ObjectProperty.hom_ext
    apply Sheaf.hom_ext
    ext ⟨S⟩ b
    change m.hom.hom.app ⟨S⟩ b = W.obj.obj.map (chHom b).op ((hlim.lift c) PUnit.unit)
    rw [← hmb]
    have hnat := congrArg (fun h => h (ContinuousMap.id _)) (m.hom.hom.naturality (chHom b).op)
    exact hnat

private lemma cs_isCatConnected_of_connected (X : CompHaus.{0}) [ConnectedSpace X] :
    IsCatConnected (compHausToCS.obj X) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hInit⟩
    have h0 : (hInit.to (compHausToCS.obj (CompHaus.of Bool))) =
        compHausToCS.map (chHom (ContinuousMap.const X false)) := hInit.hom_ext _ _
    have h1 : (hInit.to (compHausToCS.obj (CompHaus.of Bool))) =
        compHausToCS.map (chHom (ContinuousMap.const X true)) := hInit.hom_ext _ _
    have heq := (compHausToCS.map_injective (h0.symm.trans h1))
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact Bool.false_ne_true (congrArg (fun u : X ⟶ CompHaus.of Bool => u x) heq)
  · intro T B hT inl inr hB φ
    let isoT : T ≅ compHausToCS.obj (CompHaus.of PUnit) := hT.uniqueUpToIso cs_isTerminal
    let hB' : IsColimit (BinaryCofan.mk (isoT.inv ≫ inl) (isoT.inv ≫ inr)) :=
      BinaryCofan.IsColimit.mk (BinaryCofan.mk (isoT.inv ≫ inl) (isoT.inv ≫ inr))
        (fun {T'} f g => (hB.desc (BinaryCofan.mk (isoT.hom ≫ f) (isoT.hom ≫ g)) : B ⟶ T'))
        (fun {T'} f g => by
          let d : B ⟶ T' := hB.desc (BinaryCofan.mk (isoT.hom ≫ f) (isoT.hom ≫ g))
          have h1 : inl ≫ d = isoT.hom ≫ f :=
            hB.fac (BinaryCofan.mk (isoT.hom ≫ f) (isoT.hom ≫ g)) ⟨WalkingPair.left⟩
          change (isoT.inv ≫ inl) ≫ d = f
          rw [Category.assoc, h1, Iso.inv_hom_id_assoc])
        (fun {T'} f g => by
          let d : B ⟶ T' := hB.desc (BinaryCofan.mk (isoT.hom ≫ f) (isoT.hom ≫ g))
          have h2 : inr ≫ d = isoT.hom ≫ g :=
            hB.fac (BinaryCofan.mk (isoT.hom ≫ f) (isoT.hom ≫ g)) ⟨WalkingPair.right⟩
          change (isoT.inv ≫ inr) ≫ d = g
          rw [Category.assoc, h2, Iso.inv_hom_id_assoc])
        (fun {T'} f g m hm1 hm2 => hB.uniq (BinaryCofan.mk (isoT.hom ≫ f) (isoT.hom ≫ g)) m
          (by rintro ⟨_ | _⟩
              · let m' : B ⟶ T' := m
                change inl ≫ m' = isoT.hom ≫ f
                have hm1' : (isoT.inv ≫ inl) ≫ m' = f := hm1
                rw [Category.assoc] at hm1'
                rw [← hm1', Iso.hom_inv_id_assoc]
              · let m' : B ⟶ T' := m
                change inr ≫ m' = isoT.hom ≫ g
                have hm2' : (isoT.inv ≫ inr) ≫ m' = g := hm2
                rw [Category.assoc] at hm2'
                rw [← hm2', Iso.hom_inv_id_assoc]))
    let isoB : B ≅ compHausToCS.obj (CompHaus.of Bool) :=
      IsColimit.coconePointUniqueUpToIso hB' cs_bool_isCoproduct
    have hiso_l : inl ≫ isoB.hom = isoT.hom ≫ compHausToCS.map (chPt false) := by
      have hl : (isoT.inv ≫ inl) ≫ isoB.hom = compHausToCS.map (chPt false) :=
        IsColimit.comp_coconePointUniqueUpToIso_hom hB' cs_bool_isCoproduct ⟨WalkingPair.left⟩
      calc inl ≫ isoB.hom = (isoT.hom ≫ isoT.inv) ≫ inl ≫ isoB.hom := by
            rw [Iso.hom_inv_id, Category.id_comp]
        _ = isoT.hom ≫ (isoT.inv ≫ inl) ≫ isoB.hom := by simp only [Category.assoc]
        _ = isoT.hom ≫ compHausToCS.map (chPt false) := by rw [hl]
    have hiso_r : inr ≫ isoB.hom = isoT.hom ≫ compHausToCS.map (chPt true) := by
      have hr : (isoT.inv ≫ inr) ≫ isoB.hom = compHausToCS.map (chPt true) :=
        IsColimit.comp_coconePointUniqueUpToIso_hom hB' cs_bool_isCoproduct ⟨WalkingPair.right⟩
      calc inr ≫ isoB.hom = (isoT.hom ≫ isoT.inv) ≫ inr ≫ isoB.hom := by
            rw [Iso.hom_inv_id, Category.id_comp]
        _ = isoT.hom ≫ (isoT.inv ≫ inr) ≫ isoB.hom := by simp only [Category.assoc]
        _ = isoT.hom ≫ compHausToCS.map (chPt true) := by rw [hr]
    let f : X ⟶ CompHaus.of Bool := compHausToCS.preimage (φ ≫ isoB.hom)
    have hf : compHausToCS.map f = φ ≫ isoB.hom := compHausToCS.map_preimage _
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    have hconst : ∀ x : X, f x = f x₀ := fun x =>
      PreconnectedSpace.constant inferInstance f.hom.hom.continuous
    cases hb : f x₀
    · left
      refine ⟨hT.from _, ?_⟩
      apply (cancel_mono isoB.hom).mp
      rw [← hf, Category.assoc, hiso_l, ← Category.assoc]
      have hterm_eq : hT.from (compHausToCS.obj X) ≫ isoT.hom = compHausToCS.map (chToPt X) :=
        cs_isTerminal.hom_ext _ _
      rw [hterm_eq, ← Functor.map_comp]
      congr 1; ext x; exact (hconst x).trans hb
    · right
      refine ⟨hT.from _, ?_⟩
      apply (cancel_mono isoB.hom).mp
      rw [← hf, Category.assoc, hiso_r, ← Category.assoc]
      have hterm_eq : hT.from (compHausToCS.obj X) ≫ isoT.hom = compHausToCS.map (chToPt X) :=
        cs_isTerminal.hom_ext _ _
      rw [hterm_eq, ← Functor.map_comp]
      congr 1; ext x; exact (hconst x).trans hb

private lemma disproof_cs_chomotopy :
    ¬ HasModelStructureWith CondensedSetCS IsCatConnected := by
  rintro ⟨M, hw⟩
  letI : ModelCategory CondensedSetCS := M
  have hconn : ∀ (Z : CondensedSetCS), IsCatConnected Z →
      ∀ (z₀ z₁ : compHausToCS.obj (CompHaus.of PUnit) ⟶ Z)
        (φ : Z ⟶ compHausToCS.obj (CompHaus.of Bool)),
        z₀ ≫ φ = z₁ ≫ φ := by
    intro Z hZ z₀ z₁ φ
    rcases hZ.2 _ _ cs_isTerminal _ _ cs_bool_isCoproduct φ with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht, ← Category.assoc, ← Category.assoc]
      have : z₀ ≫ t = z₁ ≫ t := cs_isTerminal.hom_ext _ _
      rw [this]
    · rw [ht, ← Category.assoc, ← Category.assoc]
      have : z₀ ≫ t = z₁ ≫ t := cs_isTerminal.hom_ext _ _
      rw [this]
  obtain ⟨I, i, -, -, hI_conn, hI_ext⟩ :=
    abstract_universal compHausToCS inferInstance inferInstance cs_isTerminal
      IsCatConnected hconn hw
  let Ipt : Type := I.obj.obj.obj ⟨CompHaus.of PUnit⟩
  obtain ⟨L, ord, dense, nontriv, ⟨eL⟩⟩ := largeOrder (Set Ipt)
  letI : TopologicalSpace L := Preorder.topology L
  haveI : OrderTopology L := ⟨rfl⟩
  haveI : ConnectedSpace L := { toPreconnectedSpace := inferInstance, toNonempty := ⟨⊥⟩ }
  let XL : CompHaus.{0} := CompHaus.of L
  have hXL : CatHomotopyEquivVia IsCatConnected (compHausToCS.map (chToPt XL)) :=
    ch_complete_order_contract compHausToCS cs_isTerminal cs_isProduct IsCatConnected L
      (cs_isCatConnected_of_connected XL)
  obtain ⟨k, hk0, hk1⟩ := hI_ext XL hXL (⊥ : L) (⊤ : L)
  let kpt : Ipt → L := fun a => csEval k (CompHaus.of PUnit) a PUnit.unit
  let a0 : Ipt := (compHausToCS.map (chPt false) ≫ i).hom.hom.app ⟨CompHaus.of PUnit⟩
    (ContinuousMap.id _)
  let a1 : Ipt := (compHausToCS.map (chPt true) ≫ i).hom.hom.app ⟨CompHaus.of PUnit⟩
    (ContinuousMap.id _)
  have hkpt0 : kpt a0 = ⊥ := by
    have := congrArg (fun u : compHausToCS.obj (CompHaus.of PUnit) ⟶ compHausToCS.obj XL =>
      csEval u (CompHaus.of PUnit) (ContinuousMap.id _) PUnit.unit) hk0
    exact this
  have hkpt1 : kpt a1 = ⊤ := by
    have := congrArg (fun u : compHausToCS.obj (CompHaus.of PUnit) ⟶ compHausToCS.obj XL =>
      csEval u (CompHaus.of PUnit) (ContinuousMap.id _) PUnit.unit) hk1
    exact this
  have hsurj : Function.Surjective kpt := by
    intro y
    by_cases hy0 : y = ⊥
    · exact ⟨a0, hkpt0.trans hy0.symm⟩
    by_cases hy1 : y = ⊤
    · exact ⟨a1, hkpt1.trans hy1.symm⟩
    by_contra hmiss
    push_neg at hmiss
    have hmiss_all : ∀ (S : CompHaus.{0}) (a : I.obj.obj.obj ⟨S⟩) (s : S),
        csEval k S a s ≠ y := by
      intro S a s
      have hnat := congrArg (fun h => (h a : C(PUnit, L)) PUnit.unit)
        (k.hom.hom.naturality (chPt s).op)
      change kpt (I.obj.obj.map (chPt s).op a) = csEval k S a s at hnat
      rw [← hnat]
      exact hmiss _
    let φFun (S : CompHaus.{0}) (a : I.obj.obj.obj ⟨S⟩) : C(S, Bool) :=
      let g : C(S, L) := csEval k S a
      ⟨fun s => decide (y < g s), by
        have : DiscreteTopology Bool := ⟨rfl⟩
        rw [continuous_discrete_rng]
        intro b
        cases b
        · have hEq : (fun s => decide (y < g s)) ⁻¹' {false} = g ⁻¹' Set.Iio y := by
            ext s
            simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not,
              not_lt, Set.mem_Iio]
            exact ⟨fun h => lt_of_le_of_ne h (hmiss_all S a s), le_of_lt⟩
          change IsOpen ((fun s => decide (y < g s)) ⁻¹' {false})
          rw [hEq]
          exact isOpen_Iio.preimage g.continuous
        · have hEq : (fun s => decide (y < g s)) ⁻¹' {true} = g ⁻¹' Set.Ioi y := by
            ext s; simp
          change IsOpen ((fun s => decide (y < g s)) ⁻¹' {true})
          rw [hEq]
          exact isOpen_Ioi.preimage g.continuous⟩
    let φ : I ⟶ compHausToCS.obj (CompHaus.of Bool) :=
      ObjectProperty.homMk ⟨⟨fun ⟨S⟩ => ↾fun a => φFun S a,
        fun {S T} u => by
          ext a
          change (φFun T.unop (I.obj.obj.map u a) : C(T.unop, Bool)) =
            (φFun S.unop a).comp u.unop.hom.hom
          ext t
          have hnat := congrArg (fun h => (h a : C(T.unop, L)) t) (k.hom.hom.naturality u)
          exact congrArg (fun z => decide (y < z)) hnat⟩⟩
    have heq := congrArg (fun u : compHausToCS.obj (CompHaus.of PUnit) ⟶
        compHausToCS.obj (CompHaus.of Bool) =>
      csEval u (CompHaus.of PUnit) (ContinuousMap.id _) PUnit.unit) (hI_conn φ)
    change decide (y < kpt a0) = decide (y < kpt a1) at heq
    rw [hkpt0, hkpt1, decide_eq_false (not_lt.mpr bot_le),
        decide_eq_true (lt_of_le_of_ne le_top hy1)] at heq
    exact Bool.false_ne_true heq
  exact Function.cantor_injective (Function.surjInv hsurj ∘ eL)
    ((Function.injective_surjInv hsurj).comp eL.injective)

private lemma disproof_cs_pseudo :
    ¬ HasModelStructureWith CondensedSetCS IsContinuumCS := by
  rintro ⟨M, hw⟩
  letI : ModelCategory CondensedSetCS := M
  refine abstract_pseudo_obstruction compHausToCS inferInstance inferInstance
    cs_isTerminal IsContinuumCS ?_ hw cs_isProduct ?_ ?_
  · rintro Z ⟨M, _, _, hM, ⟨iso⟩⟩ z₀ z₁ φ
    haveI : ConnectedSpace M := hM
    let isoCS : Z ≅ compHausToCS.obj (CompHaus.of M) :=
      (ObjectProperty.fullyFaithfulι _).preimageIso iso
    have hZ_conn : IsCatConnected Z := by
      have hM_conn := cs_isCatConnected_of_connected (CompHaus.of M)
      refine ⟨fun ⟨hInit⟩ => hM_conn.1 ⟨hInit.ofIso isoCS⟩, fun T B hT inl inr hB ψ => ?_⟩
      rcases hM_conn.2 T B hT inl inr hB (isoCS.inv ≫ ψ) with ⟨t, ht⟩ | ⟨t, ht⟩
      · left; exact ⟨isoCS.hom ≫ t, by rw [Category.assoc, ← ht, Iso.hom_inv_id_assoc]⟩
      · right; exact ⟨isoCS.hom ≫ t, by rw [Category.assoc, ← ht, Iso.hom_inv_id_assoc]⟩
    rcases hZ_conn.2 _ _ cs_isTerminal _ _ cs_bool_isCoproduct φ with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht, ← Category.assoc, ← Category.assoc, cs_isTerminal.hom_ext (z₀ ≫ t) (z₁ ≫ t)]
    · rw [ht, ← Category.assoc, ← Category.assoc, cs_isTerminal.hom_ext (z₀ ≫ t) (z₁ ≫ t)]
  · rintro Z ⟨M, _, _, hM, ⟨iso⟩⟩
    exact ⟨M, inferInstance, inferInstance, hM,
      ⟨(ObjectProperty.fullyFaithfulι _).preimageIso iso⟩⟩
  · intro M _ _ hM
    exact ⟨M, inferInstance, inferInstance, hM, ⟨Iso.refl _⟩⟩

/-! Category 5: `Locale.{0}` -/

private abbrev compHausToLocale : CompHaus.{0} ⥤ Locale.{0} :=
  compHausToTop.{0} ⋙ topToLocale.{0}

private lemma frameHom_map_top {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (φ : FrameHom α β) : φ ⊤ = ⊤ :=
  φ.map_top'

private lemma frameHom_map_inf {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (φ : FrameHom α β) (a b : α) : φ (a ⊓ b) = φ a ⊓ φ b :=
  φ.map_inf' a b

private lemma frameHom_map_bot {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (φ : FrameHom α β) : φ ⊥ = ⊥ := by
  have h : φ (sSup ∅) = sSup (φ '' ∅) := φ.map_sSup' ∅
  simpa [sSup_empty, Set.image_empty] using h

private lemma frameHom_map_sup {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (φ : FrameHom α β) (a b : α) : φ (a ⊔ b) = φ a ⊔ φ b := by
  have h : φ (sSup {a, b}) = sSup (φ '' {a, b}) := φ.map_sSup' {a, b}
  simpa [sSup_insert, sSup_singleton, Set.image_insert_eq, Set.image_singleton] using h

/-- Every Hausdorff space is sober: any frame homomorphism `Opens Y → Opens X`
comes from a continuous map `X → Y`. -/
private lemma sober_of_t2 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (φ : FrameHom (TopologicalSpace.Opens Y) (TopologicalSpace.Opens X)) :
    ∃ f : C(X, Y), TopologicalSpace.Opens.comap f = φ := by
  classical
  have hex : ∀ x : X, ∃ y : Y, ∀ U : TopologicalSpace.Opens Y, y ∈ U → x ∈ φ U := by
    intro x
    by_contra h
    push_neg at h
    choose U hyU hxU using h
    have htop : (⨆ y : Y, U y) = ⊤ := by
      ext z
      exact ⟨fun _ => trivial, fun _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hyU z⟩⟩
    have hx_top : x ∈ φ (⨆ y : Y, U y) := by
      rw [htop, frameHom_map_top]; trivial
    rw [map_iSup] at hx_top
    obtain ⟨y, hy⟩ := TopologicalSpace.Opens.mem_iSup.mp hx_top
    exact hxU y hy
  choose f hf using hex
  have hiff : ∀ (x : X) (U : TopologicalSpace.Opens Y), x ∈ φ U ↔ f x ∈ U := by
    intro x U
    refine ⟨fun hxU => ?_, hf x U⟩
    by_contra hnot
    have hsep : ∀ z ∈ U, ∃ (A B : TopologicalSpace.Opens Y),
        z ∈ A ∧ f x ∈ B ∧ Disjoint A B := by
      intro z hz
      have hne : z ≠ f x := fun h => hnot (h ▸ hz)
      obtain ⟨A, B, hA, hB, hzA, hfxB, hAB⟩ := t2_separation hne
      exact ⟨⟨A, hA⟩, ⟨B, hB⟩, hzA, hfxB, by
        rw [disjoint_iff]
        ext w
        exact ⟨fun ⟨hwA, hwB⟩ => Set.disjoint_left.mp hAB hwA hwB, False.elim⟩⟩
    choose A B hA hB hAB using hsep
    have hUeq : U = ⨆ z : U, A z.1 z.2 ⊓ U := by
      ext w
      exact ⟨fun hw => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨w, hw⟩, hA w hw, hw⟩,
        fun hw => by obtain ⟨⟨z, hz⟩, _, hwu⟩ := TopologicalSpace.Opens.mem_iSup.mp hw; exact hwu⟩
    rw [hUeq, map_iSup] at hxU
    obtain ⟨⟨z, hz⟩, hxz⟩ := TopologicalSpace.Opens.mem_iSup.mp hxU
    have hxA : x ∈ φ (A z hz) := (OrderHomClass.monotone φ inf_le_left) hxz
    have hxB : x ∈ φ (B z hz) := hf x (B z hz) (hB z hz)
    have hxBot : x ∈ φ (A z hz ⊓ B z hz) := by
      rw [frameHom_map_inf]; exact ⟨hxA, hxB⟩
    rw [disjoint_iff.mp (hAB z hz), frameHom_map_bot] at hxBot
    exact hxBot
  have hf_cont : Continuous f := by
    rw [continuous_def]
    intro s hs
    have hpre : f ⁻¹' s = (φ ⟨s, hs⟩ : Set X) := by
      ext x
      exact (hiff x ⟨s, hs⟩).symm
    rw [hpre]
    exact (φ ⟨s, hs⟩).isOpen
  refine ⟨⟨f, hf_cont⟩, ?_⟩
  ext U x
  exact (hiff x U).symm

private instance : compHausToLocale.Full where
  map_surjective {X Y} φ := by
    obtain ⟨f, hf⟩ := sober_of_t2 φ.unop.hom
    refine ⟨chHom f, ?_⟩
    apply Quiver.Hom.unop_inj
    apply Frm.hom_ext
    exact hf

private noncomputable def locale_isTerminal : IsTerminal (compHausToLocale.obj (CompHaus.of PUnit)) := by
  classical
  refine IsTerminal.ofUniqueHom (fun X => ?_) (fun X m => ?_)
  · let t₀ : FrameHom (TopologicalSpace.Opens PUnit.{1}) X :=
      { toFun := fun U => if (PUnit.unit : PUnit.{1}) ∈ U then ⊤ else ⊥
        map_inf' := fun U V => by
          have hUV : ((PUnit.unit : PUnit.{1}) ∈ U ⊓ V) ↔
              ((PUnit.unit : PUnit.{1}) ∈ U ∧ (PUnit.unit : PUnit.{1}) ∈ V) := Iff.rfl
          rw [hUV]
          by_cases hU : (PUnit.unit : PUnit.{1}) ∈ U <;>
          by_cases hV : (PUnit.unit : PUnit.{1}) ∈ V <;>
          simp [hU, hV]
        map_top' := by
          have htop : (PUnit.unit : PUnit.{1}) ∈ (⊤ : TopologicalSpace.Opens PUnit.{1}) := trivial
          exact if_pos htop
        map_sSup' := fun s => by
          by_cases h : (PUnit.unit : PUnit.{1}) ∈ sSup s
          · rw [if_pos h]
            obtain ⟨U, hUs, hU⟩ := TopologicalSpace.Opens.mem_sSup.mp h
            have hmem : (⊤ : X) ∈ (fun U : TopologicalSpace.Opens PUnit.{1} =>
                if (PUnit.unit : PUnit.{1}) ∈ U then (⊤ : X) else ⊥) '' s :=
              ⟨U, hUs, if_pos hU⟩
            exact le_antisymm (le_sSup hmem) le_top
          · rw [if_neg h]
            refine le_antisymm bot_le (sSup_le ?_)
            rintro _ ⟨U, hUs, rfl⟩
            have hU : (PUnit.unit : PUnit.{1}) ∉ U := fun hU =>
              h (TopologicalSpace.Opens.mem_sSup.mpr ⟨U, hUs, hU⟩)
            dsimp only
            rw [if_neg hU] }
    exact Quiver.Hom.op (Frm.ofHom t₀)
  · apply Quiver.Hom.unop_inj
    apply Frm.hom_ext
    apply FrameHom.ext
    intro (U : TopologicalSpace.Opens PUnit.{1})
    let m' : FrameHom (TopologicalSpace.Opens PUnit.{1}) X := m.unop.hom
    by_cases hU : (PUnit.unit : PUnit.{1}) ∈ U
    · have htop : U = ⊤ := by
        ext ⟨⟩; exact ⟨fun _ => trivial, fun _ => hU⟩
      change m' U = if (PUnit.unit : PUnit.{1}) ∈ U then ⊤ else ⊥
      rw [if_pos hU, htop, frameHom_map_top]
    · have hbot : U = ⊥ := by
        ext ⟨⟩; exact ⟨fun h => (hU h).elim, False.elim⟩
      change m' U = if (PUnit.unit : PUnit.{1}) ∈ U then ⊤ else ⊥
      rw [if_neg hU, hbot, frameHom_map_bot]

private lemma exists_open_closure_subset_of_compact_t2 {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {U : TopologicalSpace.Opens X} {a : X} (ha : a ∈ U) :
    ∃ O : TopologicalSpace.Opens X, a ∈ O ∧ closure (O : Set X) ⊆ (U : Set X) := by
  classical
  have hsep : ∀ x ∈ (U : Set X)ᶜ, ∃ (A B : Set X),
      IsOpen A ∧ IsOpen B ∧ a ∈ A ∧ x ∈ B ∧ Disjoint A B := fun x hx =>
    t2_separation (fun h => hx (h ▸ ha))
  choose A B hAo hBo haA hxB hAB using hsep
  let K : Set X := (U : Set X)ᶜ
  have hK : IsCompact K := U.isOpen.isClosed_compl.isCompact
  have hcov : K ⊆ ⋃ x : K, B x.1 x.2 :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxB x hx⟩
  obtain ⟨fin, hfin⟩ := hK.elim_finite_subcover (fun x : K => B x.1 x.2)
    (fun x => hBo x.1 x.2) hcov
  let O : Set X := ⋂ x ∈ fin, A x.1 x.2
  let V : Set X := ⋃ x ∈ fin, B x.1 x.2
  have hO_open : IsOpen O := isOpen_biInter_finset fun x _ => hAo x.1 x.2
  have hV_open : IsOpen V := isOpen_biUnion fun x _ => hBo x.1 x.2
  have haO : a ∈ O := Set.mem_iInter₂.mpr fun x _ => haA x.1 x.2
  have hOV : Disjoint O V := Set.disjoint_left.mpr fun z hzO hzV => by
    obtain ⟨x, hxfin, hzB⟩ := Set.mem_iUnion₂.mp hzV
    exact Set.disjoint_left.mp (hAB x.1 x.2) (Set.mem_iInter₂.mp hzO x hxfin) hzB
  have hcl : closure O ⊆ Vᶜ := closure_minimal hOV.subset_compl_right hV_open.isClosed_compl
  refine ⟨⟨O, hO_open⟩, haO, hcl.trans fun z hz => ?_⟩
  by_contra hzU
  exact hz (hfin hzU)

/-- `compHausToLocale` preserves binary products of compact Hausdorff spaces
(via the tube lemma / regularity of compact Hausdorff spaces). -/
private noncomputable def locale_isProduct (A B : CompHaus.{0}) :
    IsLimit (BinaryFan.mk (compHausToLocale.map (chFst A B))
      (compHausToLocale.map (chSnd A B))) := by
  refine BinaryFan.IsLimit.mk _ (fun {Z} f g => ?_) ?_ ?_ ?_
  · let φ₁ : FrameHom (TopologicalSpace.Opens A) Z := f.unop.hom
    let φ₂ : FrameHom (TopologicalSpace.Opens B) Z := g.unop.hom
    let ψFun : TopologicalSpace.Opens (A × B) → Z := fun W =>
      ⨆ (U : TopologicalSpace.Opens A) (V : TopologicalSpace.Opens B)
        (_ : (U : Set A) ×ˢ (V : Set B) ⊆ (W : Set (A × B))), φ₁ U ⊓ φ₂ V
    have hψ_le : ∀ (W : TopologicalSpace.Opens (A × B))
        (U : TopologicalSpace.Opens A) (V : TopologicalSpace.Opens B),
        (U : Set A) ×ˢ (V : Set B) ⊆ (W : Set (A × B)) → φ₁ U ⊓ φ₂ V ≤ ψFun W :=
      fun W U V hsub => le_iSup_of_le U (le_iSup_of_le V (le_iSup (fun _ => φ₁ U ⊓ φ₂ V) hsub))
    have hψ_mono : Monotone ψFun := fun W₁ W₂ hW =>
      iSup₂_le fun U V => iSup_le fun hsub => hψ_le W₂ U V (hsub.trans hW)
    have hψ_top : ψFun ⊤ = ⊤ := by
      refine le_antisymm le_top ?_
      have hsub : ((⊤ : TopologicalSpace.Opens A) : Set A) ×ˢ
          ((⊤ : TopologicalSpace.Opens B) : Set B) ⊆
          ((⊤ : TopologicalSpace.Opens (A × B)) : Set (A × B)) := fun _ _ => trivial
      have hle := hψ_le ⊤ ⊤ ⊤ hsub
      rw [frameHom_map_top, frameHom_map_top, top_inf_eq] at hle
      exact hle
    have hψ_inf : ∀ W₁ W₂, ψFun (W₁ ⊓ W₂) = ψFun W₁ ⊓ ψFun W₂ := fun W₁ W₂ => by
      refine le_antisymm (le_inf (hψ_mono inf_le_left) (hψ_mono inf_le_right)) ?_
      dsimp only [ψFun]
      rw [iSup_inf_eq]
      refine iSup_le fun U₁ => ?_; rw [iSup_inf_eq]
      refine iSup_le fun V₁ => ?_; rw [iSup_inf_eq]
      refine iSup_le fun h1 => ?_; rw [inf_iSup_eq]
      refine iSup_le fun U₂ => ?_; rw [inf_iSup_eq]
      refine iSup_le fun V₂ => ?_; rw [inf_iSup_eq]
      refine iSup_le fun h2 => ?_
      have hsub : ((U₁ ⊓ U₂ : TopologicalSpace.Opens A) : Set A) ×ˢ
          ((V₁ ⊓ V₂ : TopologicalSpace.Opens B) : Set B) ⊆
          ((W₁ ⊓ W₂ : TopologicalSpace.Opens (A × B)) : Set (A × B)) := by
        rintro ⟨a, b⟩ ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
        exact ⟨h1 ⟨ha1, hb1⟩, h2 ⟨ha2, hb2⟩⟩
      have hle : (φ₁ U₁ ⊓ φ₂ V₁) ⊓ (φ₁ U₂ ⊓ φ₂ V₂) = φ₁ (U₁ ⊓ U₂) ⊓ φ₂ (V₁ ⊓ V₂) := by
        rw [frameHom_map_inf, frameHom_map_inf]; ac_rfl
      rw [hle]
      exact hψ_le (W₁ ⊓ W₂) (U₁ ⊓ U₂) (V₁ ⊓ V₂) hsub
    have hψ_sSup : ∀ s : Set (TopologicalSpace.Opens (A × B)),
        ψFun (sSup s) = sSup (ψFun '' s) := fun s => by
      refine le_antisymm ?_ (sSup_le fun _ ⟨W, hWs, hEq⟩ => hEq ▸ hψ_mono (le_sSup hWs))
      refine iSup_le fun U => iSup_le fun V => iSup_le fun hsub => ?_
      have hU_eq : U = ⨆ (U' : {U' : TopologicalSpace.Opens A // closure (U' : Set A) ⊆ U}), U'.1 := by
        ext a
        constructor
        · intro ha
          obtain ⟨O, haO, hclO⟩ := exists_open_closure_subset_of_compact_t2 ha
          exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨O, hclO⟩, haO⟩
        · intro ha
          obtain ⟨⟨U', hcl⟩, ha'⟩ := TopologicalSpace.Opens.mem_iSup.mp ha
          exact hcl (subset_closure ha')
      have hV_eq : V = ⨆ (V' : {V' : TopologicalSpace.Opens B // closure (V' : Set B) ⊆ V}), V'.1 := by
        ext b
        constructor
        · intro hb
          obtain ⟨O, hbO, hclO⟩ := exists_open_closure_subset_of_compact_t2 hb
          exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨O, hclO⟩, hbO⟩
        · intro hb
          obtain ⟨⟨V', hcl⟩, hb'⟩ := TopologicalSpace.Opens.mem_iSup.mp hb
          exact hcl (subset_closure hb')
      rw [hU_eq, hV_eq, map_iSup, map_iSup, iSup_inf_eq]
      refine iSup_le fun ⟨U', hU'⟩ => ?_
      rw [inf_iSup_eq]
      refine iSup_le fun ⟨V', hV'⟩ => ?_
      have hK2 : IsCompact (closure (V' : Set B)) := isClosed_closure.isCompact
      have hfin_inf_sup : ∀ {ι : Type} (t : Finset ι) (u : Z) (v : ι → Z),
          u ⊓ t.sup v = t.sup (fun i => u ⊓ v i) := by
        intro ι t u v
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sup_insert, inf_sup_left, ih]
      have htube : ∀ a ∈ closure (U' : Set A), ∃ Oa : TopologicalSpace.Opens A,
          a ∈ Oa ∧ φ₁ Oa ⊓ φ₂ V' ≤ sSup (ψFun '' s) := by
        intro a ha
        have hpt : ∀ b ∈ closure (V' : Set B),
            ∃ (W : TopologicalSpace.Opens (A × B)) (_ : W ∈ s)
              (Oa : TopologicalSpace.Opens A) (Pb : TopologicalSpace.Opens B),
              a ∈ Oa ∧ b ∈ Pb ∧ (Oa : Set A) ×ˢ (Pb : Set B) ⊆ (W : Set (A × B)) := by
          intro b hb
          have hab : (a, b) ∈ (sSup s : TopologicalSpace.Opens (A × B)) :=
            hsub ⟨hU' ha, hV' hb⟩
          obtain ⟨W, hWs, habW⟩ := TopologicalSpace.Opens.mem_sSup.mp hab
          obtain ⟨Oa, Pb, hOa, hPb, haO, hbP, hOPW⟩ :=
            isOpen_prod_iff.mp W.isOpen a b habW
          exact ⟨W, hWs, ⟨Oa, hOa⟩, ⟨Pb, hPb⟩, haO, hbP, hOPW⟩
        choose W hWs Oa Pb haO hbP hOPW using hpt
        have hcov : closure (V' : Set B) ⊆ ⋃ b : closure (V' : Set B), (Pb b.1 b.2 : Set B) :=
          fun b hb => Set.mem_iUnion.mpr ⟨⟨b, hb⟩, hbP b hb⟩
        obtain ⟨fin, hfin⟩ := hK2.elim_finite_subcover
          (fun b : closure (V' : Set B) => (Pb b.1 b.2 : Set B))
          (fun b => (Pb b.1 b.2).isOpen) hcov
        let O : TopologicalSpace.Opens A := fin.inf (fun b => Oa b.1 b.2)
        have ha_mem_inf : ∀ t : Finset (closure (V' : Set B)),
            a ∈ t.inf (fun b => Oa b.1 b.2) := by
          intro t
          classical
          induction t using Finset.induction_on with
          | empty => change a ∈ (⊤ : TopologicalSpace.Opens A); trivial
          | insert b t hb ih =>
              rw [Finset.inf_insert]
              exact ⟨haO b.1 b.2, ih⟩
        refine ⟨O, ha_mem_inf fin, ?_⟩
        have hV'le : V' ≤ fin.sup (fun b => Pb b.1 b.2) := fun b hb => by
          have := hfin (subset_closure hb)
          simp only [Set.mem_iUnion] at this
          obtain ⟨b0, hb0fin, hbP0⟩ := this
          exact (Finset.le_sup (f := fun b : closure (V' : Set B) => Pb b.1 b.2) hb0fin) hbP0
        calc φ₁ O ⊓ φ₂ V'
            ≤ φ₁ O ⊓ φ₂ (fin.sup (fun b => Pb b.1 b.2)) :=
              inf_le_inf_left _ (OrderHomClass.monotone φ₂ hV'le)
          _ = φ₁ O ⊓ fin.sup (fun b => φ₂ (Pb b.1 b.2)) := by
              rw [map_finset_sup]; rfl
          _ = fin.sup (fun b => φ₁ O ⊓ φ₂ (Pb b.1 b.2)) :=
              hfin_inf_sup fin (φ₁ O) (fun b => φ₂ (Pb b.1 b.2))
          _ ≤ sSup (ψFun '' s) := by
              refine Finset.sup_le fun b hbfin => ?_
              have hO_le : (O : Set A) ⊆ (Oa b.1 b.2 : Set A) :=
                Finset.inf_le (f := fun b : closure (V' : Set B) => Oa b.1 b.2) hbfin
              have hrect : (O : Set A) ×ˢ (Pb b.1 b.2 : Set B) ⊆
                  (W b.1 b.2 : Set (A × B)) :=
                (Set.prod_mono hO_le Set.Subset.rfl).trans (hOPW b.1 b.2)
              exact le_trans (hψ_le (W b.1 b.2) O (Pb b.1 b.2) hrect)
                (le_sSup ⟨W b.1 b.2, hWs b.1 b.2, rfl⟩)
      choose Oa haO hOa_le using htube
      have hU'le : U' ≤ ⨆ a : closure (U' : Set A), Oa a.1 a.2 := fun a ha =>
        TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨a, subset_closure ha⟩, haO a (subset_closure ha)⟩
      calc φ₁ U' ⊓ φ₂ V'
          ≤ φ₁ (⨆ a : closure (U' : Set A), Oa a.1 a.2) ⊓ φ₂ V' :=
            inf_le_inf_right _ (OrderHomClass.monotone φ₁ hU'le)
        _ = ⨆ a : closure (U' : Set A), φ₁ (Oa a.1 a.2) ⊓ φ₂ V' := by
            rw [map_iSup, iSup_inf_eq]
        _ ≤ sSup (ψFun '' s) := iSup_le fun a => hOa_le a.1 a.2
    refine Quiver.Hom.op (Frm.ofHom
      { toFun := ψFun
        map_inf' := hψ_inf
        map_top' := hψ_top
        map_sSup' := hψ_sSup })
  · intro Z f g
    apply Quiver.Hom.unop_inj
    apply Frm.hom_ext
    apply FrameHom.ext
    intro (U : TopologicalSpace.Opens A)
    let f' : FrameHom (TopologicalSpace.Opens A) Z := f.unop.hom
    let g' : FrameHom (TopologicalSpace.Opens B) Z := g.unop.hom
    change (⨆ (U' : TopologicalSpace.Opens A) (V' : TopologicalSpace.Opens B)
      (_ : (U' : Set A) ×ˢ (V' : Set B) ⊆
        ((TopologicalSpace.Opens.comap (ContinuousMap.fst (α := A) (β := B)) U :
          TopologicalSpace.Opens (A × B)) : Set (A × B))),
      f' U' ⊓ g' V') = f' U
    refine le_antisymm ?_ ?_
    · refine iSup_le fun U' => iSup_le fun V' => iSup_le fun hsub => ?_
      by_cases hV' : (V' : Set B).Nonempty
      · obtain ⟨b, hb⟩ := hV'
        have hU'le : U' ≤ U := fun a ha =>
          hsub (show (a, b) ∈ (U' : Set A) ×ˢ (V' : Set B) from ⟨ha, hb⟩)
        exact le_trans inf_le_left (OrderHomClass.monotone f' hU'le)
      · have hV'bot : V' = ⊥ := by
          ext b; exact ⟨fun hb => (hV' ⟨b, hb⟩).elim, False.elim⟩
        rw [hV'bot, frameHom_map_bot, inf_bot_eq]; exact bot_le
    · have hsub : (U : Set A) ×ˢ ((⊤ : TopologicalSpace.Opens B) : Set B) ⊆
          ((TopologicalSpace.Opens.comap (ContinuousMap.fst (α := A) (β := B)) U :
            TopologicalSpace.Opens (A × B)) : Set (A × B)) :=
        fun _ ⟨ha, _⟩ => ha
      refine le_trans ?_ (le_iSup_of_le U (le_iSup_of_le (⊤ : TopologicalSpace.Opens B)
        (le_iSup (fun _ => f' U ⊓ g' ⊤) hsub)))
      rw [frameHom_map_top, inf_top_eq]
  · intro Z f g
    apply Quiver.Hom.unop_inj
    apply Frm.hom_ext
    apply FrameHom.ext
    intro (V : TopologicalSpace.Opens B)
    let f' : FrameHom (TopologicalSpace.Opens A) Z := f.unop.hom
    let g' : FrameHom (TopologicalSpace.Opens B) Z := g.unop.hom
    change (⨆ (U' : TopologicalSpace.Opens A) (V' : TopologicalSpace.Opens B)
      (_ : (U' : Set A) ×ˢ (V' : Set B) ⊆
        ((TopologicalSpace.Opens.comap (ContinuousMap.snd (α := A) (β := B)) V :
          TopologicalSpace.Opens (A × B)) : Set (A × B))),
      f' U' ⊓ g' V') = g' V
    refine le_antisymm ?_ ?_
    · refine iSup_le fun U' => iSup_le fun V' => iSup_le fun hsub => ?_
      by_cases hU' : (U' : Set A).Nonempty
      · obtain ⟨a, ha⟩ := hU'
        have hV'le : V' ≤ V := fun b hb =>
          hsub (show (a, b) ∈ (U' : Set A) ×ˢ (V' : Set B) from ⟨ha, hb⟩)
        exact le_trans inf_le_right (OrderHomClass.monotone g' hV'le)
      · have hU'bot : U' = ⊥ := by
          ext a; exact ⟨fun ha => (hU' ⟨a, ha⟩).elim, False.elim⟩
        rw [hU'bot, frameHom_map_bot, bot_inf_eq]; exact bot_le
    · have hsub : ((⊤ : TopologicalSpace.Opens A) : Set A) ×ˢ (V : Set B) ⊆
          ((TopologicalSpace.Opens.comap (ContinuousMap.snd (α := A) (β := B)) V :
            TopologicalSpace.Opens (A × B)) : Set (A × B)) :=
        fun _ ⟨_, hb⟩ => hb
      refine le_trans ?_ (le_iSup_of_le (⊤ : TopologicalSpace.Opens A) (le_iSup_of_le V
        (le_iSup (fun _ => f' ⊤ ⊓ g' V) hsub)))
      rw [frameHom_map_top, top_inf_eq]
  · intro Z f g m h1 h2
    apply Quiver.Hom.unop_inj
    apply Frm.hom_ext
    apply FrameHom.ext
    intro (W : TopologicalSpace.Opens (A × B))
    let m' : FrameHom (TopologicalSpace.Opens (A × B)) Z := m.unop.hom
    let f' : FrameHom (TopologicalSpace.Opens A) Z := f.unop.hom
    let g' : FrameHom (TopologicalSpace.Opens B) Z := g.unop.hom
    have hm1 : ∀ U : TopologicalSpace.Opens A,
        m' (TopologicalSpace.Opens.comap ContinuousMap.fst U) = f' U :=
      fun U => congrArg (fun u : Z ⟶ compHausToLocale.obj A => u.unop.hom U) h1
    have hm2 : ∀ V : TopologicalSpace.Opens B,
        m' (TopologicalSpace.Opens.comap ContinuousMap.snd V) = g' V :=
      fun V => congrArg (fun u : Z ⟶ compHausToLocale.obj B => u.unop.hom V) h2
    have hWeq : W = ⨆ (U : TopologicalSpace.Opens A) (V : TopologicalSpace.Opens B)
        (_ : (U : Set A) ×ˢ (V : Set B) ⊆ (W : Set (A × B))),
        TopologicalSpace.Opens.comap ContinuousMap.fst U ⊓
        TopologicalSpace.Opens.comap ContinuousMap.snd V := by
      ext ⟨a, b⟩
      constructor
      · intro hab
        obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := isOpen_prod_iff.mp W.isOpen a b hab
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩,
          TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩,
            TopologicalSpace.Opens.mem_iSup.mpr ⟨hUV, haU, hbV⟩⟩⟩
      · intro hab
        obtain ⟨U, h1'⟩ := TopologicalSpace.Opens.mem_iSup.mp hab
        obtain ⟨V, h2'⟩ := TopologicalSpace.Opens.mem_iSup.mp h1'
        obtain ⟨hUV, haU, hbV⟩ := TopologicalSpace.Opens.mem_iSup.mp h2'
        exact hUV ⟨haU, hbV⟩
    change m' W = ⨆ (U : TopologicalSpace.Opens A) (V : TopologicalSpace.Opens B)
      (_ : (U : Set A) ×ˢ (V : Set B) ⊆ (W : Set (A × B))), f' U ⊓ g' V
    conv_lhs => rw [hWeq]
    rw [map_iSup]; refine iSup_congr fun U => ?_
    rw [map_iSup]; refine iSup_congr fun V => ?_
    rw [map_iSup]; refine iSup_congr fun _ => ?_
    rw [frameHom_map_inf, hm1 U, hm2 V]

private lemma locale_connected_of_connected (X : CompHaus.{0}) [ConnectedSpace X] :
    IsConnectedLocale (compHausToLocale.obj X) := by
  refine ⟨⟨⟨⊥, ⊤, fun h => ?_⟩⟩, ?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have : x ∈ (⊥ : TopologicalSpace.Opens X) := h.symm ▸ trivial
    exact this
  · intro U0 V0 hinf0 hsup0
    let U : TopologicalSpace.Opens X := U0
    let V : TopologicalSpace.Opens X := V0
    have hinf : U ⊓ V = ⊥ := hinf0
    have hsup : U ⊔ V = ⊤ := hsup0
    have hcl : IsClopen (U : Set X) := by
      refine ⟨?_, U.isOpen⟩
      have hcompl : (U : Set X)ᶜ = (V : Set X) := by
        ext x
        simp only [Set.mem_compl_iff]
        constructor
        · intro hxU
          have hx : x ∈ (U ⊔ V : TopologicalSpace.Opens X) := hsup.symm ▸ trivial
          rcases hx with h1 | h2
          · exact (hxU h1).elim
          · exact h2
        · intro hxV hxU
          have hx : x ∈ (U ⊓ V : TopologicalSpace.Opens X) := ⟨hxU, hxV⟩
          rw [hinf] at hx; exact hx
      rw [← isOpen_compl_iff, hcompl]
      exact V.isOpen
    rcases isClopen_iff.mp hcl with hU | hU
    · left
      change U = ⊥
      ext x; simp [hU]
    · right
      change V = ⊥
      ext x
      simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      intro hxV
      have hxU : x ∈ U := by change x ∈ (U : Set X); rw [hU]; trivial
      have hx : x ∈ (U ⊓ V : TopologicalSpace.Opens X) := ⟨hxU, hxV⟩
      rw [hinf] at hx; exact hx

private lemma locale_conn_const {Z : Locale.{0}} (hZ : IsConnectedLocale Z)
    (z₀ z₁ : compHausToLocale.obj (CompHaus.of PUnit) ⟶ Z)
    (φ : Z ⟶ compHausToLocale.obj (CompHaus.of Bool)) :
    z₀ ≫ φ = z₁ ≫ φ := by
  let φ' : FrameHom (TopologicalSpace.Opens Bool) Z := φ.unop.hom
  let z₀' : FrameHom Z (TopologicalSpace.Opens PUnit) := z₀.unop.hom
  let z₁' : FrameHom Z (TopologicalSpace.Opens PUnit) := z₁.unop.hom
  let uF : TopologicalSpace.Opens Bool := ⟨{false}, @isOpen_discrete Bool _ ⟨rfl⟩ _⟩
  let uT : TopologicalSpace.Opens Bool := ⟨{true}, @isOpen_discrete Bool _ ⟨rfl⟩ _⟩
  have hinf : φ' uF ⊓ φ' uT = ⊥ := by
    rw [← frameHom_map_inf]
    have : uF ⊓ uT = ⊥ := by ext b; cases b <;> simp [uF, uT]
    rw [this, frameHom_map_bot]
  have hsup : φ' uF ⊔ φ' uT = ⊤ := by
    rw [← frameHom_map_sup]
    have : uF ⊔ uT = ⊤ := by ext b; cases b <;> simp [uF, uT]
    rw [this, frameHom_map_top]
  apply Quiver.Hom.unop_inj
  apply Frm.hom_ext
  apply FrameHom.ext
  intro (U : TopologicalSpace.Opens Bool)
  have hU_eq : U = (⨆ (_ : false ∈ U), uF) ⊔ (⨆ (_ : true ∈ U), uT) := by
    ext b
    cases b <;> simp [uF, uT]
  rcases hZ.2 _ _ hinf hsup with huF | huT
  · have huT' : φ' uT = ⊤ := by rw [huF, bot_sup_eq] at hsup; exact hsup
    have hφU : φ' U = ⨆ (_ : true ∈ U), (⊤ : Z) := by
      conv_lhs => rw [hU_eq]
      rw [frameHom_map_sup, map_iSup, map_iSup]
      simp [huF, huT']
    change z₀' (φ' U) = z₁' (φ' U)
    rw [hφU, map_iSup, map_iSup]
    simp [frameHom_map_top]
  · have huF' : φ' uF = ⊤ := by rw [huT, sup_bot_eq] at hsup; exact hsup
    have hφU : φ' U = ⨆ (_ : false ∈ U), (⊤ : Z) := by
      conv_lhs => rw [hU_eq]
      rw [frameHom_map_sup, map_iSup, map_iSup]
      simp [huF', huT]
    change z₀' (φ' U) = z₁' (φ' U)
    rw [hφU, map_iSup, map_iSup]
    simp [frameHom_map_top]

private lemma disproof_locale_chomotopy :
    ¬ HasModelStructureWith Locale.{0} IsConnectedLocale := by
  classical
  rintro ⟨M, hw⟩
  letI : ModelCategory Locale.{0} := M
  have hconn : ∀ (Z : Locale.{0}), IsConnectedLocale Z →
      ∀ (z₀ z₁ : compHausToLocale.obj (CompHaus.of PUnit) ⟶ Z)
        (φ : Z ⟶ compHausToLocale.obj (CompHaus.of Bool)),
        z₀ ≫ φ = z₁ ≫ φ := fun _ hZ => locale_conn_const hZ
  obtain ⟨I, i, -, -, hI_conn, hI_ext⟩ :=
    abstract_universal compHausToLocale inferInstance inferInstance locale_isTerminal
      IsConnectedLocale hconn hw
  obtain ⟨L, ord, dense, nontriv, ⟨eL⟩⟩ := largeOrder (Set I)
  letI : TopologicalSpace L := Preorder.topology L
  haveI : OrderTopology L := ⟨rfl⟩
  haveI : ConnectedSpace L := { toPreconnectedSpace := inferInstance, toNonempty := ⟨⊥⟩ }
  let XL : CompHaus.{0} := CompHaus.of L
  have hXL : CatHomotopyEquivVia IsConnectedLocale (compHausToLocale.map (chToPt XL)) :=
    ch_complete_order_contract compHausToLocale locale_isTerminal locale_isProduct
      IsConnectedLocale L (locale_connected_of_connected XL)
  obtain ⟨k, hk0, hk1⟩ := hI_ext XL hXL (⊥ : L) (⊤ : L)
  let k' : FrameHom (TopologicalSpace.Opens L) I := k.unop.hom
  let F : L → I := fun x => k' ⟨Set.Iio x, isOpen_Iio⟩
  have hFinj : Function.Injective F := by
    intro x y hxy
    by_contra hne
    wlog hlt : x < y generalizing x y
    · exact this hxy.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    let u : I := k' ⟨Set.Iio y, isOpen_Iio⟩
    let v : I := k' ⟨Set.Ioi x, isOpen_Ioi⟩
    have huv_inf : u ⊓ v = ⊥ := by
      have hu : u = k' ⟨Set.Iio x, isOpen_Iio⟩ := hxy.symm
      rw [hu, ← frameHom_map_inf]
      have hbot : (⟨Set.Iio x, isOpen_Iio⟩ ⊓ ⟨Set.Ioi x, isOpen_Ioi⟩ :
          TopologicalSpace.Opens L) = ⊥ := by
        ext z
        exact ⟨fun ⟨h1, h2⟩ => lt_asymm h1 h2, False.elim⟩
      rw [hbot, frameHom_map_bot]
    have hvu_inf : v ⊓ u = ⊥ := by rw [inf_comm]; exact huv_inf
    have huv_sup : u ⊔ v = ⊤ := by
      rw [← frameHom_map_sup]
      have htop : (⟨Set.Iio y, isOpen_Iio⟩ ⊔ ⟨Set.Ioi x, isOpen_Ioi⟩ :
          TopologicalSpace.Opens L) = ⊤ := by
        ext z
        exact ⟨fun _ => trivial,
          fun _ => if hz : z < y then Or.inl hz else Or.inr (lt_of_lt_of_le hlt (not_lt.mp hz))⟩
      rw [htop, frameHom_map_top]
    let φ₀ : FrameHom (TopologicalSpace.Opens Bool) I :=
      { toFun := fun U =>
          (if false ∈ U then u else ⊥) ⊔ (if true ∈ U then v else ⊥)
        map_inf' := fun U V => by
          have hUVf : (false ∈ U ⊓ V) ↔ (false ∈ U ∧ false ∈ V) := Iff.rfl
          have hUVt : (true ∈ U ⊓ V) ↔ (true ∈ U ∧ true ∈ V) := Iff.rfl
          rw [hUVf, hUVt]
          by_cases hUf : false ∈ U <;> by_cases hUt : true ∈ U <;>
          by_cases hVf : false ∈ V <;> by_cases hVt : true ∈ V <;>
          simp only [hUf, hUt, hVf, hVt, and_self, and_false, false_and, ↓reduceIte,
            bot_sup_eq, sup_bot_eq, inf_bot_eq, bot_inf_eq, inf_idem,
            huv_inf, hvu_inf, huv_sup, inf_top_eq, top_inf_eq]
          all_goals try exact inf_le_left.eq_of_ge (le_inf le_rfl le_sup_left)
          all_goals try exact inf_le_right.eq_of_ge (le_inf le_sup_left le_rfl)
          all_goals try exact inf_le_left.eq_of_ge (le_inf le_rfl le_sup_right)
          all_goals try exact inf_le_right.eq_of_ge (le_inf le_sup_right le_rfl)
        map_top' := by
          have hf : false ∈ (⊤ : TopologicalSpace.Opens Bool) := trivial
          have ht : true ∈ (⊤ : TopologicalSpace.Opens Bool) := trivial
          rw [if_pos hf, if_pos ht, huv_sup]
        map_sSup' := fun s => by
          have h1 : (if false ∈ sSup s then u else ⊥) =
              ⨆ U ∈ s, (if false ∈ U then u else ⊥) := by
            by_cases h : false ∈ sSup s
            · rw [if_pos h]
              obtain ⟨U, hUs, hUf⟩ := TopologicalSpace.Opens.mem_sSup.mp h
              refine le_antisymm ?_ (iSup₂_le fun V _ => by split_ifs <;> simp)
              exact le_iSup_of_le U (le_iSup_of_le hUs (by rw [if_pos hUf]))
            · rw [if_neg h]
              refine le_antisymm bot_le (iSup₂_le fun V hVs => ?_)
              have hVf : false ∉ V := fun hVf =>
                h (TopologicalSpace.Opens.mem_sSup.mpr ⟨V, hVs, hVf⟩)
              rw [if_neg hVf]
          have h2 : (if true ∈ sSup s then v else ⊥) =
              ⨆ U ∈ s, (if true ∈ U then v else ⊥) := by
            by_cases h : true ∈ sSup s
            · rw [if_pos h]
              obtain ⟨U, hUs, hUt⟩ := TopologicalSpace.Opens.mem_sSup.mp h
              refine le_antisymm ?_ (iSup₂_le fun V _ => by split_ifs <;> simp)
              exact le_iSup_of_le U (le_iSup_of_le hUs (by rw [if_pos hUt]))
            · rw [if_neg h]
              refine le_antisymm bot_le (iSup₂_le fun V hVs => ?_)
              have hVt : true ∉ V := fun hVt =>
                h (TopologicalSpace.Opens.mem_sSup.mpr ⟨V, hVs, hVt⟩)
              rw [if_neg hVt]
          rw [h1, h2, sSup_image]
          refine le_antisymm (sup_le (iSup₂_le fun U hUs => le_iSup_of_le U
            (le_iSup_of_le hUs le_sup_left))
            (iSup₂_le fun U hUs => le_iSup_of_le U (le_iSup_of_le hUs le_sup_right)))
            (iSup₂_le fun U hUs => sup_le
              (le_trans (le_iSup₂ (f := fun U (_ : U ∈ s) => if false ∈ U then u else ⊥) U hUs)
                le_sup_left)
              (le_trans (le_iSup₂ (f := fun U (_ : U ∈ s) => if true ∈ U then v else ⊥) U hUs)
                le_sup_right)) }
    let φ : I ⟶ compHausToLocale.obj (CompHaus.of Bool) :=
      Quiver.Hom.op (Frm.ofHom φ₀)
    let uF : TopologicalSpace.Opens Bool := ⟨{false}, @isOpen_discrete Bool _ ⟨rfl⟩ _⟩
    let evalPt (m : compHausToLocale.obj (CompHaus.of PUnit.{1}) ⟶
        compHausToLocale.obj (CompHaus.of Bool)) : Prop :=
      let m' : FrameHom (TopologicalSpace.Opens Bool) (TopologicalSpace.Opens PUnit.{1}) :=
        m.unop.hom
      (PUnit.unit : PUnit.{1}) ∈ m' uF
    have hEq : evalPt (compHausToLocale.map (chPt false) ≫ i ≫ φ) =
        evalPt (compHausToLocale.map (chPt true) ≫ i ≫ φ) :=
      congrArg evalPt (hI_conn φ)
    have hφF : φ₀ uF = u := by
      change (if false ∈ uF then u else ⊥) ⊔ (if true ∈ uF then v else ⊥) = u
      have hf : false ∈ uF := rfl
      have ht : true ∉ uF := fun h => by cases h
      rw [if_pos hf, if_neg ht, sup_bot_eq]
    let i0' : FrameHom I (TopologicalSpace.Opens PUnit.{1}) :=
      (compHausToLocale.map (chPt false) ≫ i).unop.hom
    let i1' : FrameHom I (TopologicalSpace.Opens PUnit.{1}) :=
      (compHausToLocale.map (chPt true) ≫ i).unop.hom
    have h0 : evalPt (compHausToLocale.map (chPt false) ≫ i ≫ φ) := by
      change (PUnit.unit : PUnit.{1}) ∈ i0' (φ₀ uF)
      rw [hφF]
      have := congrArg (fun m : compHausToLocale.obj (CompHaus.of PUnit.{1}) ⟶
          compHausToLocale.obj XL =>
        let m' : FrameHom (TopologicalSpace.Opens L) (TopologicalSpace.Opens PUnit.{1}) :=
          m.unop.hom
        (PUnit.unit : PUnit.{1}) ∈ m' ⟨Set.Iio y, isOpen_Iio⟩) hk0
      change ((PUnit.unit : PUnit.{1}) ∈ i0' u) = ((⊥ : L) < y) at this
      rw [this]
      exact lt_of_le_of_lt bot_le hlt
    have h1 : ¬ evalPt (compHausToLocale.map (chPt true) ≫ i ≫ φ) := by
      change (PUnit.unit : PUnit.{1}) ∉ i1' (φ₀ uF)
      rw [hφF]
      have := congrArg (fun m : compHausToLocale.obj (CompHaus.of PUnit.{1}) ⟶
          compHausToLocale.obj XL =>
        let m' : FrameHom (TopologicalSpace.Opens L) (TopologicalSpace.Opens PUnit.{1}) :=
          m.unop.hom
        (PUnit.unit : PUnit.{1}) ∈ m' ⟨Set.Iio y, isOpen_Iio⟩) hk1
      change ((PUnit.unit : PUnit.{1}) ∈ i1' u) = ((⊤ : L) < y) at this
      rw [this]
      exact not_lt.mpr le_top
    exact h1 (hEq.mp h0)
  exact Function.cantor_injective (F ∘ eL) (hFinj.comp eL.injective)

private lemma disproof_locale_pseudo :
    ¬ HasModelStructureWith Locale.{0} IsContinuumLocale := by
  rintro ⟨M, hw⟩
  letI : ModelCategory Locale.{0} := M
  refine abstract_pseudo_obstruction compHausToLocale inferInstance inferInstance
    locale_isTerminal IsContinuumLocale ?_ hw locale_isProduct ?_ ?_
  · rintro Z ⟨M, _, _, hM, ⟨iso⟩⟩ z₀ z₁ φ
    haveI : ConnectedSpace M := hM
    have hM_conn : IsConnectedLocale (compHausToLocale.obj (CompHaus.of M)) :=
      locale_connected_of_connected (CompHaus.of M)
    let iso' : Z ≅ compHausToLocale.obj (CompHaus.of M) := iso
    have heq := locale_conn_const hM_conn (z₀ ≫ iso'.hom) (z₁ ≫ iso'.hom) (iso'.inv ≫ φ)
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using heq
  · rintro Z ⟨M, _, _, hM, ⟨iso⟩⟩
    exact ⟨M, inferInstance, inferInstance, hM, ⟨iso⟩⟩
  · intro M _ _ hM
    exact ⟨M, inferInstance, inferInstance, hM, ⟨Iso.refl _⟩⟩

end OMA.P_mo_492323_c3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492323_c3.main) := by
  rintro (h | h | h | h | h | h | h | h | h | h)
  · exact OMA.P_mo_492323_c3.disproof_top_chomotopy h
  · exact OMA.P_mo_492323_c3.disproof_cg_chomotopy h
  · exact OMA.P_mo_492323_c3.disproof_cgwh_chomotopy h
  · exact OMA.P_mo_492323_c3.disproof_cs_chomotopy h
  · exact OMA.P_mo_492323_c3.disproof_locale_chomotopy h
  · exact OMA.P_mo_492323_c3.disproof_top_pseudo h
  · exact OMA.P_mo_492323_c3.disproof_cg_pseudo h
  · exact OMA.P_mo_492323_c3.disproof_cgwh_pseudo h
  · exact OMA.P_mo_492323_c3.disproof_cs_pseudo h
  · exact OMA.P_mo_492323_c3.disproof_locale_pseudo h

