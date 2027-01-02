import OMAStatements.S_mo_360355_c3

/-!
Proof of `OMA.S_mo_360355_c3.main`.

Part 1 (Question 3, smooth 2-dimensional local biholomorphism):
We construct an explicit degree-4 endomorphism `Φ = G ⊗ G` of `ℂℙ⁸` preserving the Segre image
`X = Segre(E × E) ⊂ ℂℙ⁸` of the product of two Fermat cubics `E = {x₀³ + x₁³ + x₂³ = 0} ⊂ ℂℙ²`,
where `G(x₀, x₁, x₂) = (x₀(x₀³ + 2x₁³), x₁(x₁³ + 2x₂³), x₂(x₂³ + 2x₀³))` extends multiplication by
`-2` on `E`. We prove that `X` is a proper irreducible algebraic subset of Krull dimension at least
`2`, that `Φ(X) = X`, and that `Φ|_X : X → X` is everywhere a local biholomorphism and hence a
covering map with least covering deletion set `∅`.

Part 2 (Question 2 and non-degenerate refutation of Question 1):
We take the cyclic quotient surface `X = (E × E) / μ₃ ⊂ ℂℙ⁴` under the diagonal action
`α([x₀ : x₁ : x₂], [y₀ : y₁ : y₂]) = ([x₀ : ω x₁ : x₂], [y₀ : ω² y₁ : y₂])`, embedded as the
complete intersection `{u₀ u₃ = u₁ u₂, u₀³ + u₁³ + u₂³ + u₃³ = u₄³} ⊂ ℂℙ⁴`. The map `G × G`
descends to an explicit degree-4 endomorphism `fQuot : ℂℙ⁴ → ℂℙ⁴` preserving `X`. The image `V` of
the `9` fixed points of `α` is a nonempty finite (0-dimensional) projective algebraic subset of `X`
of codimension at least `2` in `X`. We prove that `gQuot : X \ gQuot⁻¹(V) → X \ V` is a 16-sheeted
covering map, while every point of `V` has fiber cardinality `6 ≠ 16`, so `V` is the exact least
covering deletion set.
-/

namespace OMA.P_mo_360355_c3

open Set MvPolynomial OMA.S_mo_360355_c3

/-! Part A: Topology of `ProjectiveSpace n` and covering helpers -/

lemma continuous_mk' (n : ℕ) :
    Continuous (Projectivization.mk' ℂ : {v : Coordinates n // v ≠ 0} → ProjectiveSpace n) :=
  continuous_coinduced_rng

lemma isOpen_iff_preimage_mk' {n : ℕ} {U : Set (ProjectiveSpace n)} :
    IsOpen U ↔ IsOpen ((Projectivization.mk' ℂ : {v : Coordinates n // v ≠ 0} → ProjectiveSpace n) ⁻¹' U) :=
  Iff.rfl

lemma isClosed_iff_preimage_mk' {n : ℕ} {C : Set (ProjectiveSpace n)} :
    IsClosed C ↔ IsClosed ((Projectivization.mk' ℂ : {v : Coordinates n // v ≠ 0} → ProjectiveSpace n) ⁻¹' C) := by
  rw [← isOpen_compl_iff, ← isOpen_compl_iff, isOpen_iff_preimage_mk', preimage_compl]

lemma eval_smul_hom {n k : ℕ} {p : CoordinatePolynomial n} (hp : p.IsHomogeneous k)
    (c : ℂ) (v : Coordinates n) :
    MvPolynomial.eval (c • v) p = c ^ k * MvPolynomial.eval v p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hk : ∑ i, e i = k := by
    rw [hp.degree_eq_sum_deg_support he]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hk]
  ring

lemma rep_coord_ne_zero_iff {n : ℕ} (i : Fin (n + 1)) (v : Coordinates n) (hv : v ≠ 0) :
    (Projectivization.mk ℂ v hv).rep i ≠ 0 ↔ v i ≠ 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← hc, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  exact ⟨fun h hv0 => h (by simp [hv0]), fun hv0 => mul_ne_zero c.ne_zero hv0⟩

lemma rep_div_eq {n : ℕ} (i j : Fin (n + 1)) (v : Coordinates n) (hv : v ≠ 0) :
    (Projectivization.mk ℂ v hv).rep j / (Projectivization.mk ℂ v hv).rep i = v j / v i := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← hc, Pi.smul_apply, Pi.smul_apply, Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul]
  exact mul_div_mul_left (v j) (v i) c.ne_zero

def affineChartSet (n : ℕ) (i : Fin (n + 1)) : Set (ProjectiveSpace n) :=
  {p | p.rep i ≠ 0}

lemma isOpen_affineChartSet (n : ℕ) (i : Fin (n + 1)) : IsOpen (affineChartSet n i) := by
  rw [isOpen_iff_preimage_mk']
  have hpre : (Projectivization.mk' ℂ : {v : Coordinates n // v ≠ 0} → ProjectiveSpace n) ⁻¹'
      affineChartSet n i = {v : {v : Coordinates n // v ≠ 0} | v.1 i ≠ 0} := by
    ext v
    simp only [mem_preimage, affineChartSet, mem_ofPred_eq, Projectivization.mk'_eq_mk]
    exact rep_coord_ne_zero_iff i v.1 v.2
  rw [hpre]
  exact isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)

noncomputable def affineChartCoord {n : ℕ} (i : Fin (n + 1)) (p : ProjectiveSpace n) : Fin n → ℂ :=
  Fin.removeNth i (fun j => p.rep j / p.rep i)

lemma continuousOn_affineChartCoord {n : ℕ} (i : Fin (n + 1)) :
    ContinuousOn (affineChartCoord i) (affineChartSet n i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hopen : IsOpen (affineChartSet n i) := isOpen_affineChartSet n i
  let π : {v : Coordinates n // v ≠ 0} → ProjectiveSpace n := Projectivization.mk' ℂ
  have hsurj : Function.Surjective π := fun p => ⟨⟨p.rep, p.rep_nonzero⟩, Projectivization.mk_rep p⟩
  have hquot : Topology.IsQuotientMap (fun v : {v : {v : Coordinates n // v ≠ 0} // π v ∈ affineChartSet n i} =>
      (⟨π v.1, v.2⟩ : affineChartSet n i)) :=
    (Topology.IsQuotientMap.mk ⟨rfl⟩ hsurj).restrictPreimage_isOpen hopen
  rw [hquot.continuous_iff]
  have heq : (affineChartSet n i).domRestrict (affineChartCoord i) ∘
      (fun v : {v : {v : Coordinates n // v ≠ 0} // π v ∈ affineChartSet n i} =>
        (⟨π v.1, v.2⟩ : affineChartSet n i)) =
      fun v : {v : {v : Coordinates n // v ≠ 0} // π v ∈ affineChartSet n i} =>
        Fin.removeNth i (fun j => v.1.1 j / v.1.1 i) := by
    ext v k
    change (Projectivization.mk ℂ v.1.1 v.1.2).rep (i.succAbove k) /
      (Projectivization.mk ℂ v.1.1 v.1.2).rep i = v.1.1 (i.succAbove k) / v.1.1 i
    exact rep_div_eq i (i.succAbove k) v.1.1 v.1.2
  rw [heq]
  refine continuous_pi fun k => Continuous.div ?_ ?_ ?_
  · exact ((continuous_apply (i.succAbove k)).comp continuous_subtype_val).comp continuous_subtype_val
  · exact ((continuous_apply i).comp continuous_subtype_val).comp continuous_subtype_val
  · intro v
    have hv : (Projectivization.mk ℂ v.1.1 v.1.2).rep i ≠ 0 := v.2
    exact (rep_coord_ne_zero_iff i v.1.1 v.1.2).mp hv

lemma continuous_insertNth_one {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun z : Fin n → ℂ => (Fin.insertNth i (1 : ℂ) z : Coordinates n)) := by
  refine continuous_pi fun j => ?_
  by_cases hj : j = i
  · subst hj; simpa using continuous_const
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simpa using continuous_apply k

lemma continuous_affineEmbed {n : ℕ} (i : Fin (n + 1)) :
    Continuous (affineEmbed i : (Fin n → ℂ) → ProjectiveSpace n) :=
  (continuous_mk' n).comp ((continuous_insertNth_one i).subtype_mk _)

lemma affineEmbed_mem_affineChartSet {n : ℕ} (i : Fin (n + 1)) (z : Fin n → ℂ) :
    affineEmbed i z ∈ affineChartSet n i := by
  simp only [affineChartSet, mem_ofPred_eq, affineEmbed]
  rw [rep_coord_ne_zero_iff]; simp

lemma affineChartCoord_affineEmbed {n : ℕ} (i : Fin (n + 1)) (z : Fin n → ℂ) :
    affineChartCoord i (affineEmbed i z) = z := by
  ext k
  simp only [affineChartCoord, affineEmbed, Fin.removeNth]
  rw [rep_div_eq]; simp

lemma affineEmbed_affineChartCoord {n : ℕ} (i : Fin (n + 1)) {p : ProjectiveSpace n}
    (hp : p ∈ affineChartSet n i) :
    affineEmbed i (affineChartCoord i p) = p := by
  have hpi : p.rep i ≠ 0 := hp
  conv_rhs => rw [← Projectivization.mk_rep p]
  simp only [affineEmbed]
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (p.rep i)⁻¹ (inv_ne_zero hpi), ?_⟩
  ext j
  simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = i
  · subst hj; simp [inv_mul_cancel₀ hpi]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [affineChartCoord, Fin.removeNth, div_eq_inv_mul]

noncomputable def affineHomeo {n : ℕ} (i : Fin (n + 1)) :
    (Fin n → ℂ) ≃ₜ affineChartSet n i where
  toFun z := ⟨affineEmbed i z, affineEmbed_mem_affineChartSet i z⟩
  invFun p := affineChartCoord i p.1
  left_inv z := affineChartCoord_affineEmbed i z
  right_inv p := Subtype.ext (affineEmbed_affineChartCoord i p.2)
  continuous_toFun := (continuous_affineEmbed i).subtype_mk _
  continuous_invFun := continuousOn_iff_continuous_domRestrict.mp (continuousOn_affineChartCoord i)

lemma compactSpace_projectiveSpace (n : ℕ) : CompactSpace (ProjectiveSpace n) := by
  refine ⟨?_⟩
  let S : Set (Coordinates n) := Metric.sphere 0 1
  have hSc : IsCompact S := isCompact_sphere 0 1
  have hS0 : ∀ v ∈ S, v ≠ 0 := by
    intro v hv h0
    simp only [S, Metric.mem_sphere, dist_zero_right] at hv
    rw [h0, norm_zero] at hv; norm_num at hv
  let f : S → ProjectiveSpace n := fun v => Projectivization.mk ℂ v.1 (hS0 v.1 v.2)
  have hf : Continuous f :=
    (continuous_mk' n).comp (continuous_subtype_val.subtype_mk (fun v => hS0 v.1 v.2))
  have hsurj : Function.Surjective f := by
    intro p
    have hnorm : ‖p.rep‖ ≠ 0 := norm_ne_zero_iff.mpr p.rep_nonzero
    let c : ℂ := ((‖p.rep‖ : ℝ) : ℂ)⁻¹
    have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hnorm)
    let w : Coordinates n := c • p.rep
    have hwS : w ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, w, norm_smul, c, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact inv_mul_cancel₀ hnorm
    refine ⟨⟨w, hwS⟩, ?_⟩
    conv_rhs => rw [← Projectivization.mk_rep p]
    exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨Units.mk0 c hc, rfl⟩
  have hcomp : IsCompact (Set.range f) := isCompact_range hf
  simpa [hsurj.range_eq] using hcomp

lemma t2Space_projectiveSpace (n : ℕ) : T2Space (ProjectiveSpace n) := by
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, p.rep i ≠ 0 := Function.ne_iff.mp p.rep_nonzero
  obtain ⟨j, hj⟩ : ∃ j, q.rep j ≠ 0 := Function.ne_iff.mp q.rep_nonzero
  by_cases hqi : q.rep i ≠ 0
  · let e := affineHomeo (n := n) i
    have hne : e.symm ⟨p, hi⟩ ≠ e.symm ⟨q, hqi⟩ := fun h =>
      hpq (congrArg Subtype.val (e.symm.injective h))
    obtain ⟨U, V, hUo, hVo, hpU, hqV, hdisj⟩ := t2_separation hne
    refine ⟨Subtype.val '' (e.symm ⁻¹' U), Subtype.val '' (e.symm ⁻¹' V),
      (isOpen_affineChartSet n i).isOpenMap_subtype_val _ (hUo.preimage e.symm.continuous),
      (isOpen_affineChartSet n i).isOpenMap_subtype_val _ (hVo.preimage e.symm.continuous),
      ⟨⟨p, hi⟩, hpU, rfl⟩, ⟨⟨q, hqi⟩, hqV, rfl⟩, ?_⟩
    rw [Set.disjoint_iff]
    rintro x ⟨⟨a, haU, rfl⟩, ⟨b, hbV, hba⟩⟩
    have hab : a = b := Subtype.ext hba.symm
    subst hab; exact Set.disjoint_left.mp hdisj haU hbV
  · push Not at hqi
    by_cases hpj0 : p.rep j ≠ 0
    · let e := affineHomeo (n := n) j
      have hne : e.symm ⟨p, hpj0⟩ ≠ e.symm ⟨q, hj⟩ := fun h =>
        hpq (congrArg Subtype.val (e.symm.injective h))
      obtain ⟨U', V', hUo', hVo', hpU', hqV', hdisj⟩ := t2_separation hne
      refine ⟨Subtype.val '' (e.symm ⁻¹' U'), Subtype.val '' (e.symm ⁻¹' V'),
        (isOpen_affineChartSet n j).isOpenMap_subtype_val _ (hUo'.preimage e.symm.continuous),
        (isOpen_affineChartSet n j).isOpenMap_subtype_val _ (hVo'.preimage e.symm.continuous),
        ⟨⟨p, hpj0⟩, hpU', rfl⟩, ⟨⟨q, hj⟩, hqV', rfl⟩, ?_⟩
      rw [Set.disjoint_iff]
      rintro x ⟨⟨a, haU, rfl⟩, ⟨b, hbV, hba⟩⟩
      have hab : a = b := Subtype.ext hba.symm
      subst hab; exact Set.disjoint_left.mp hdisj haU hbV
    · push Not at hpj0
      let U : Set (ProjectiveSpace n) := {r | ‖r.rep j‖ < ‖r.rep i‖}
      let V : Set (ProjectiveSpace n) := {r | ‖r.rep i‖ < ‖r.rep j‖}
      have hnorm_iff : ∀ (a b : Fin (n + 1)) (v : Coordinates n) (hv : v ≠ 0),
          ‖(Projectivization.mk ℂ v hv).rep a‖ < ‖(Projectivization.mk ℂ v hv).rep b‖ ↔
          ‖v a‖ < ‖v b‖ := by
        intro a b v hv
        obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
        rw [← hc, Pi.smul_apply, Pi.smul_apply, Units.smul_def, Units.smul_def,
          smul_eq_mul, smul_eq_mul, norm_mul, norm_mul]
        exact mul_lt_mul_iff_right₀ (norm_pos_iff.mpr c.ne_zero)
      have hUo : IsOpen U := by
        rw [isOpen_iff_preimage_mk']
        have hpre : (Projectivization.mk' ℂ : {v : Coordinates n // v ≠ 0} → ProjectiveSpace n) ⁻¹' U =
            {v | ‖v.1 j‖ < ‖v.1 i‖} := by ext v; exact hnorm_iff j i v.1 v.2
        rw [hpre]
        exact isOpen_lt (((continuous_apply j).comp continuous_subtype_val).norm)
          (((continuous_apply i).comp continuous_subtype_val).norm)
      have hVo : IsOpen V := by
        rw [isOpen_iff_preimage_mk']
        have hpre : (Projectivization.mk' ℂ : {v : Coordinates n // v ≠ 0} → ProjectiveSpace n) ⁻¹' V =
            {v | ‖v.1 i‖ < ‖v.1 j‖} := by ext v; exact hnorm_iff i j v.1 v.2
        rw [hpre]
        exact isOpen_lt (((continuous_apply i).comp continuous_subtype_val).norm)
          (((continuous_apply j).comp continuous_subtype_val).norm)
      refine ⟨U, V, hUo, hVo, by simp [U, hpj0, norm_pos_iff.mpr hi],
        by simp [V, hqi, norm_pos_iff.mpr hj],
        Set.disjoint_left.mpr fun r h1 h2 =>
          lt_asymm (show ‖r.rep j‖ < ‖r.rep i‖ from h1) (show ‖r.rep i‖ < ‖r.rep j‖ from h2)⟩

lemma isClosed_of_isProjectiveAlgebraic {n : ℕ} {X : Set (ProjectiveSpace n)}
    (hX : IsProjectiveAlgebraic X) : IsClosed X := by
  obtain ⟨S, -, hS⟩ := hX
  rw [isClosed_iff_preimage_mk']
  have hpre : (Projectivization.mk' ℂ : {v : Coordinates n // v ≠ 0} → ProjectiveSpace n) ⁻¹' X =
      ⋂ p ∈ S, {v : {v : Coordinates n // v ≠ 0} | MvPolynomial.eval v.1 p = 0} := by
    ext v
    simp only [mem_preimage, mem_iInter, mem_ofPred_eq, Projectivization.mk'_eq_mk]
    exact hS v.1 v.2
  rw [hpre]
  exact isClosed_biInter fun p _ =>
    isClosed_eq ((MvPolynomial.continuous_eval p).comp continuous_subtype_val) continuous_const

lemma isProjectiveAlgebraic_empty (n : ℕ) : IsProjectiveAlgebraic (∅ : Set (ProjectiveSpace n)) := by
  refine ⟨{1}, fun p hp => ?_, fun _ _ => by simp⟩
  rw [mem_singleton_iff.mp hp]
  exact ⟨0, isHomogeneous_one (Fin (n + 1)) ℂ⟩

lemma isLeast_empty_coveringDeletions {n : ℕ} {X : Set (ProjectiveSpace n)} {g : X → X}
    (hg : IsCoveringMap g) : IsLeast (CoveringDeletions g) ∅ := by
  refine ⟨⟨empty_subset X, isProjectiveAlgebraic_empty n, ?_⟩, fun V _ => empty_subset V⟩
  let S : Set X := ((Subtype.val : X → ProjectiveSpace n) ⁻¹' (∅ : Set (ProjectiveSpace n)))ᶜ
  have hS : ∀ x : X, x ∈ S := fun x => by simp [S]
  let e1 : (g ⁻¹' S : Set X) ≃ₜ X := {
    toFun := Subtype.val
    invFun := fun x => ⟨x, hS (g x)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_subtype_val
    continuous_invFun := continuous_id.subtype_mk _
  }
  let e2 : S ≃ₜ X := {
    toFun := Subtype.val
    invFun := fun x => ⟨x, hS x⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_subtype_val
    continuous_invFun := continuous_id.subtype_mk _
  }
  have heq : S.restrictPreimage g = e2.symm ∘ g ∘ e1 := by ext x; rfl
  change IsCoveringMap (S.restrictPreimage g)
  rw [heq]
  exact (hg.comp_homeomorph e1).homeomorph_comp e2.symm

lemma isLocalHomeomorph_of_isLocalBiholomorphism {n k : ℕ} {X : Set (ProjectiveSpace n)}
    {g : X → X} (h : IsLocalBiholomorphism X k g) : IsLocalHomeomorph g := by
  classical
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  intro p _
  obtain ⟨c₁, c₂, U, V, φh, φhInv, hU_sub, hUo, h0U, hVo, h0V, hV_sub, hDiff, hDiffInv,
    hMaps, hMapsInv, hLeft, hRight, hEq⟩ := h p
  let U' : Set c₁.domain := Subtype.val ⁻¹' U
  let V' : Set c₂.domain := Subtype.val ⁻¹' V
  let src : Set X := Subtype.val '' (c₁.toHomeomorph '' U')
  let tgt : Set X := Subtype.val '' (c₂.toHomeomorph '' V')
  have hU'o : IsOpen U' := hUo.preimage continuous_subtype_val
  have hV'o : IsOpen V' := hVo.preimage continuous_subtype_val
  have hsrc_o : IsOpen src :=
    c₁.isOpen_target.isOpenMap_subtype_val _ (c₁.toHomeomorph.isOpenMap _ hU'o)
  have htgt_o : IsOpen tgt :=
    c₂.isOpen_target.isOpenMap_subtype_val _ (c₂.toHomeomorph.isOpenMap _ hV'o)
  have hp_src : p ∈ src := by
    refine ⟨c₁.toHomeomorph ⟨0, c₁.zero_mem⟩, ⟨⟨0, c₁.zero_mem⟩, h0U, rfl⟩, ?_⟩
    exact Subtype.ext (c₁.toHomeomorph_apply ⟨0, c₁.zero_mem⟩ ▸ c₁.map_zero)
  let invFun : X → X := fun q =>
    if hq : q ∈ c₂.target then
      let z := (c₂.toHomeomorph.symm ⟨q, hq⟩).1
      let w := φhInv z
      if hw : w ∈ c₁.domain then (c₁.toHomeomorph ⟨w, hw⟩).1 else p
    else p
  have hg_at : ∀ (z : Fin k → ℂ) (hzD : z ∈ c₁.domain) (hzU : z ∈ U),
      g (c₁.toHomeomorph ⟨z, hzD⟩).1 = (c₂.toHomeomorph ⟨φh z, hV_sub (hMaps hzU)⟩).1 := by
    intro z hzD hzU
    apply Subtype.ext
    have h1 : (c₁.toHomeomorph ⟨z, hzD⟩).1 = ⟨affineEmbed c₁.idx (c₁.φ z), c₁.mapsTo z hzD⟩ :=
      Subtype.ext (c₁.toHomeomorph_apply ⟨z, hzD⟩)
    rw [h1, hEq z hzU, c₂.toHomeomorph_apply]
  have hmaps_g : MapsTo g src tgt := by
    rintro _ ⟨_, ⟨⟨z, hzD⟩, hzU, rfl⟩, rfl⟩
    have hzU' : z ∈ U := hzU
    refine ⟨c₂.toHomeomorph ⟨φh z, hV_sub (hMaps hzU')⟩, ⟨⟨φh z, hV_sub (hMaps hzU')⟩, hMaps hzU', rfl⟩, ?_⟩
    exact (hg_at z hzD hzU').symm
  have hmaps_inv : MapsTo invFun tgt src := by
    rintro _ ⟨_, ⟨⟨w, hwD⟩, hwV, rfl⟩, rfl⟩
    have hwV' : w ∈ V := hwV
    have hwU : φhInv w ∈ U := hMapsInv hwV'
    have hwU1 : φhInv w ∈ c₁.domain := hU_sub hwU
    have hmem : (c₂.toHomeomorph ⟨w, hwD⟩).1 ∈ c₂.target := (c₂.toHomeomorph ⟨w, hwD⟩).2
    have hsymm : c₂.toHomeomorph.symm ⟨(c₂.toHomeomorph ⟨w, hwD⟩).1, hmem⟩ = ⟨w, hwD⟩ :=
      c₂.toHomeomorph.symm_apply_apply ⟨w, hwD⟩
    simp only [invFun, dif_pos hmem, hsymm, dif_pos hwU1]
    exact ⟨c₁.toHomeomorph ⟨φhInv w, hwU1⟩, ⟨⟨φhInv w, hwU1⟩, hwU, rfl⟩, rfl⟩
  have hleft_inv : LeftInvOn invFun g src := by
    rintro _ ⟨_, ⟨⟨z, hzD⟩, hzU, rfl⟩, rfl⟩
    have hzU' : z ∈ U := hzU
    have hzV : φh z ∈ V := hMaps hzU'
    have hzV2 : φh z ∈ c₂.domain := hV_sub hzV
    have hg_eq := hg_at z hzD hzU'
    have hmem : (c₂.toHomeomorph ⟨φh z, hzV2⟩).1 ∈ c₂.target := (c₂.toHomeomorph ⟨φh z, hzV2⟩).2
    have hsymm : c₂.toHomeomorph.symm ⟨(c₂.toHomeomorph ⟨φh z, hzV2⟩).1, hmem⟩ = ⟨φh z, hzV2⟩ :=
      c₂.toHomeomorph.symm_apply_apply ⟨φh z, hzV2⟩
    have hL : φhInv (φh z) = z := hLeft hzU'
    simp only [hg_eq, invFun, dif_pos hmem, hsymm, hL, dif_pos hzD]
  have hright_inv : RightInvOn invFun g tgt := by
    rintro _ ⟨_, ⟨⟨w, hwD⟩, hwV, rfl⟩, rfl⟩
    have hwV' : w ∈ V := hwV
    have hwU : φhInv w ∈ U := hMapsInv hwV'
    have hwU1 : φhInv w ∈ c₁.domain := hU_sub hwU
    have hmem : (c₂.toHomeomorph ⟨w, hwD⟩).1 ∈ c₂.target := (c₂.toHomeomorph ⟨w, hwD⟩).2
    have hsymm : c₂.toHomeomorph.symm ⟨(c₂.toHomeomorph ⟨w, hwD⟩).1, hmem⟩ = ⟨w, hwD⟩ :=
      c₂.toHomeomorph.symm_apply_apply ⟨w, hwD⟩
    simp only [invFun, dif_pos hmem, hsymm, dif_pos hwU1]
    rw [hg_at (φhInv w) hwU1 hwU]
    have hsub : (⟨φh (φhInv w), hV_sub (hMaps hwU)⟩ : c₂.domain) = ⟨w, hwD⟩ := Subtype.ext (hRight hwV')
    rw [hsub]
  have hsrc_sub : src ⊆ c₁.target := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have htgt_sub : tgt ⊆ c₂.target := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hcont_g : ContinuousOn g src := by
    rw [continuousOn_iff_continuous_domRestrict]
    let toU : src → Fin k → ℂ := fun x => (c₁.toHomeomorph.symm ⟨x.1, hsrc_sub x.2⟩).1
    have htoU_cont : Continuous toU :=
      continuous_subtype_val.comp (c₁.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    have htoU_mem : ∀ x : src, toU x ∈ U := by
      rintro ⟨_, ⟨_, ⟨⟨z, hzD⟩, hzU, rfl⟩, rfl⟩⟩
      have hsymm := c₁.toHomeomorph.symm_apply_apply ⟨z, hzD⟩
      have hzU' : z ∈ U := hzU
      simpa [toU, hsymm] using hzU'
    have heq : src.domRestrict g =
        fun x : src => (c₂.toHomeomorph ⟨φh (toU x), hV_sub (hMaps (htoU_mem x))⟩).1 := by
      funext ⟨_, ⟨_, ⟨⟨z, hzD⟩, hzU, rfl⟩, rfl⟩⟩
      have hzU' : z ∈ U := hzU
      have hsymm := c₁.toHomeomorph.symm_apply_apply ⟨z, hzD⟩
      have htu : toU ⟨(c₁.toHomeomorph ⟨z, hzD⟩).1, ⟨_, ⟨⟨z, hzD⟩, hzU, rfl⟩, rfl⟩⟩ = z := by
        simp [toU, hsymm]
      change g (c₁.toHomeomorph ⟨z, hzD⟩).1 = _
      rw [hg_at z hzD hzU']
      congr 1; apply Subtype.ext; simp [htu]
    rw [heq]
    exact continuous_subtype_val.comp (c₂.toHomeomorph.continuous.comp
      ((hDiff.continuousOn.comp_continuous htoU_cont htoU_mem).subtype_mk _))
  have hcont_inv : ContinuousOn invFun tgt := by
    rw [continuousOn_iff_continuous_domRestrict]
    let toV : tgt → Fin k → ℂ := fun y => (c₂.toHomeomorph.symm ⟨y.1, htgt_sub y.2⟩).1
    have htoV_cont : Continuous toV :=
      continuous_subtype_val.comp (c₂.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    have htoV_mem : ∀ y : tgt, toV y ∈ V := by
      rintro ⟨_, ⟨_, ⟨⟨w, hwD⟩, hwV, rfl⟩, rfl⟩⟩
      have hsymm := c₂.toHomeomorph.symm_apply_apply ⟨w, hwD⟩
      have hwV' : w ∈ V := hwV
      simpa [toV, hsymm] using hwV'
    have heq : tgt.domRestrict invFun =
        fun y : tgt => (c₁.toHomeomorph ⟨φhInv (toV y), hU_sub (hMapsInv (htoV_mem y))⟩).1 := by
      funext ⟨_, ⟨_, ⟨⟨w, hwD⟩, hwV, rfl⟩, rfl⟩⟩
      have hwV' : w ∈ V := hwV
      have hmem : (c₂.toHomeomorph ⟨w, hwD⟩).1 ∈ c₂.target := (c₂.toHomeomorph ⟨w, hwD⟩).2
      have hsymm := c₂.toHomeomorph.symm_apply_apply ⟨w, hwD⟩
      have htv : toV ⟨(c₂.toHomeomorph ⟨w, hwD⟩).1, ⟨_, ⟨⟨w, hwD⟩, hwV, rfl⟩, rfl⟩⟩ = w := by
        simp [toV, hsymm]
      change invFun (c₂.toHomeomorph ⟨w, hwD⟩).1 = _
      simp only [invFun, dif_pos hmem, hsymm, dif_pos (hU_sub (hMapsInv hwV'))]
      congr 1; apply Subtype.ext; simp [htv]
    rw [heq]
    exact continuous_subtype_val.comp (c₁.toHomeomorph.continuous.comp
      ((hDiffInv.continuousOn.comp_continuous htoV_cont htoV_mem).subtype_mk _))
  refine ⟨{
    toFun := g
    invFun := invFun
    source := src
    target := tgt
    map_source' := hmaps_g
    map_target' := hmaps_inv
    left_inv' := hleft_inv
    right_inv' := hright_inv
    open_source := hsrc_o
    open_target := htgt_o
    continuousOn_toFun := hcont_g
    continuousOn_invFun := hcont_inv
  }, hp_src, rfl⟩

lemma isCoveringMap_of_isLocalBiholomorphism {n k : ℕ} {X : Set (ProjectiveSpace n)}
    {g : X → X} (hX : IsProjectiveAlgebraic X) (h : IsLocalBiholomorphism X k g) :
    IsCoveringMap g := by
  have : CompactSpace (ProjectiveSpace n) := compactSpace_projectiveSpace n
  have : T2Space (ProjectiveSpace n) := t2Space_projectiveSpace n
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isClosed_of_isProjectiveAlgebraic hX).isCompact
  exact (isLocalHomeomorph_iff_isCoveringMap).mp (isLocalHomeomorph_of_isLocalBiholomorphism h)

/-! Part B: The Fermat cubic `E ⊂ ℂℙ²`, irreducibility, connectedness -/

noncomputable def fermatPoly : CoordinatePolynomial 2 :=
  X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3

lemma fermatPoly_isHomogeneous : fermatPoly.IsHomogeneous 3 := by
  refine IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_
  · simpa using (isHomogeneous_X ℂ (0 : Fin 3)).pow 3
  · simpa using (isHomogeneous_X ℂ (1 : Fin 3)).pow 3
  · simpa using (isHomogeneous_X ℂ (2 : Fin 3)).pow 3

def fermatCurve : Set (ProjectiveSpace 2) :=
  {p | p.rep 0 ^ 3 + p.rep 1 ^ 3 + p.rep 2 ^ 3 = 0}

lemma mem_fermatCurve_mk (v : Coordinates 2) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ fermatCurve ↔ v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  simp only [fermatCurve, mem_ofPred_eq, ← hc, Pi.smul_apply, Units.smul_def, smul_eq_mul, mul_pow]
  have hfact : (c : ℂ) ^ 3 * v 0 ^ 3 + (c : ℂ) ^ 3 * v 1 ^ 3 + (c : ℂ) ^ 3 * v 2 ^ 3 =
      (c : ℂ) ^ 3 * (v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3) := by ring
  rw [hfact, mul_eq_zero]
  simp [pow_eq_zero_iff (by norm_num : 3 ≠ 0), c.ne_zero]

lemma isProjectiveAlgebraic_fermatCurve : IsProjectiveAlgebraic fermatCurve := by
  refine ⟨{fermatPoly}, ?_, ?_⟩
  · intro p hp
    rw [mem_singleton_iff.mp hp]
    exact ⟨3, fermatPoly_isHomogeneous⟩
  · intro v hv
    simp [mem_fermatCurve_mk, fermatPoly]

noncomputable def cbrt (z : ℂ) : ℂ := Complex.exp ((1 / 3 : ℂ) * Complex.log z)

lemma cbrt_pow_three {z : ℂ} (hz : z ≠ 0) : cbrt z ^ 3 = z := by
  unfold cbrt
  rw [← Complex.exp_nat_mul]
  have h3 : (3 : ℕ) * ((1 / 3 : ℂ) * Complex.log z) = Complex.log z := by ring
  rw [h3, Complex.exp_log hz]

lemma cbrt_one : cbrt 1 = 1 := by simp [cbrt]

lemma hasStrictDerivAt_cbrt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasStrictDerivAt cbrt ((1 / 3 : ℂ) * z⁻¹ * cbrt z) z := by
  have hlog : HasStrictDerivAt Complex.log (1 / z) z := (hasStrictDerivAt_id z).clog hz
  have hmul : HasStrictDerivAt (fun w => (1 / 3 : ℂ) * Complex.log w) ((1 / 3 : ℂ) * (1 / z)) z :=
    hlog.const_mul (1 / 3 : ℂ)
  change HasStrictDerivAt (fun w => Complex.exp ((1 / 3 : ℂ) * Complex.log w)) _ z
  exact hmul.cexp.congr_deriv (by unfold cbrt; ring)

lemma continuousOn_cbrt : ContinuousOn cbrt Complex.slitPlane :=
  fun _ hz => (hasStrictDerivAt_cbrt hz).hasDerivAt.continuousAt.continuousWithinAt

lemma cube_eq_of_near {y₀ y y' : ℂ} (hy₀ : y₀ ≠ 0)
    (hy : ‖y - y₀‖ < ‖y₀‖ / 4) (hy' : ‖y' - y₀‖ < ‖y₀‖ / 4) (heq : y ^ 3 = y' ^ 3) :
    y = y' := by
  have hfact : (y - y') * (y ^ 2 + y * y' + y' ^ 2) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hfact with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hnorm0 : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
    have hny : ‖y‖ ≤ 5 / 4 * ‖y₀‖ := by have := norm_sub_norm_le y y₀; linarith
    have hny' : ‖y'‖ ≤ 5 / 4 * ‖y₀‖ := by have := norm_sub_norm_le y' y₀; linarith
    have h1 : ‖y ^ 2 - y₀ ^ 2‖ < 9 / 16 * ‖y₀‖ ^ 2 := by
      rw [show y ^ 2 - y₀ ^ 2 = (y - y₀) * (y + y₀) by ring, norm_mul]
      have hadd : ‖y + y₀‖ ≤ 9 / 4 * ‖y₀‖ := by
        calc ‖y + y₀‖ ≤ ‖y‖ + ‖y₀‖ := norm_add_le _ _
          _ ≤ 5 / 4 * ‖y₀‖ + ‖y₀‖ := by linarith
          _ = 9 / 4 * ‖y₀‖ := by ring
      calc ‖y - y₀‖ * ‖y + y₀‖ ≤ ‖y - y₀‖ * (9 / 4 * ‖y₀‖) :=
            mul_le_mul_of_nonneg_left hadd (norm_nonneg _)
        _ < (‖y₀‖ / 4) * (9 / 4 * ‖y₀‖) := mul_lt_mul_of_pos_right hy (by positivity)
        _ = 9 / 16 * ‖y₀‖ ^ 2 := by ring
    have h2 : ‖y' ^ 2 - y₀ ^ 2‖ < 9 / 16 * ‖y₀‖ ^ 2 := by
      rw [show y' ^ 2 - y₀ ^ 2 = (y' - y₀) * (y' + y₀) by ring, norm_mul]
      have hadd : ‖y' + y₀‖ ≤ 9 / 4 * ‖y₀‖ := by
        calc ‖y' + y₀‖ ≤ ‖y'‖ + ‖y₀‖ := norm_add_le _ _
          _ ≤ 5 / 4 * ‖y₀‖ + ‖y₀‖ := by linarith
          _ = 9 / 4 * ‖y₀‖ := by ring
      calc ‖y' - y₀‖ * ‖y' + y₀‖ ≤ ‖y' - y₀‖ * (9 / 4 * ‖y₀‖) :=
            mul_le_mul_of_nonneg_left hadd (norm_nonneg _)
        _ < (‖y₀‖ / 4) * (9 / 4 * ‖y₀‖) := mul_lt_mul_of_pos_right hy' (by positivity)
        _ = 9 / 16 * ‖y₀‖ ^ 2 := by ring
    have h3 : ‖y * y' - y₀ ^ 2‖ < 9 / 16 * ‖y₀‖ ^ 2 := by
      rw [show y * y' - y₀ ^ 2 = (y - y₀) * y' + y₀ * (y' - y₀) by ring]
      have ht := norm_add_le ((y - y₀) * y') (y₀ * (y' - y₀))
      rw [norm_mul, norm_mul] at ht
      have hm1 : ‖y - y₀‖ * ‖y'‖ < 5 / 16 * ‖y₀‖ ^ 2 := by
        calc ‖y - y₀‖ * ‖y'‖ ≤ ‖y - y₀‖ * (5 / 4 * ‖y₀‖) :=
              mul_le_mul_of_nonneg_left hny' (norm_nonneg _)
          _ < (‖y₀‖ / 4) * (5 / 4 * ‖y₀‖) := mul_lt_mul_of_pos_right hy (by positivity)
          _ = 5 / 16 * ‖y₀‖ ^ 2 := by ring
      have hm2 : ‖y₀‖ * ‖y' - y₀‖ < 4 / 16 * ‖y₀‖ ^ 2 := by
        calc ‖y₀‖ * ‖y' - y₀‖ < ‖y₀‖ * (‖y₀‖ / 4) := mul_lt_mul_of_pos_left hy' hnorm0
          _ = 4 / 16 * ‖y₀‖ ^ 2 := by ring
      linarith
    have hsum : ‖(y ^ 2 + y * y' + y' ^ 2) - 3 * y₀ ^ 2‖ < 3 * ‖y₀‖ ^ 2 := by
      have hid : (y ^ 2 + y * y' + y' ^ 2) - 3 * y₀ ^ 2 =
          (y ^ 2 - y₀ ^ 2) + (y * y' - y₀ ^ 2) + (y' ^ 2 - y₀ ^ 2) := by ring
      rw [hid]
      have ht1 := norm_add_le ((y ^ 2 - y₀ ^ 2) + (y * y' - y₀ ^ 2)) (y' ^ 2 - y₀ ^ 2)
      have ht2 := norm_add_le (y ^ 2 - y₀ ^ 2) (y * y' - y₀ ^ 2)
      nlinarith
    rw [h, zero_sub, norm_neg, norm_mul, norm_pow, show ‖(3 : ℂ)‖ = 3 by norm_num] at hsum
    linarith

lemma cubic_norm_zero_imp (p₀ p₁ p₂ : Polynomial ℂ) :
    let R : Polynomial ℂ := -(Polynomial.X ^ 3 + 1)
    p₀ ^ 3 + R * p₁ ^ 3 + R ^ 2 * p₂ ^ 3 - 3 * R * p₀ * p₁ * p₂ = 0 →
    p₀ = 0 ∧ p₁ = 0 ∧ p₂ = 0 := by
  intro R
  suffices ∀ n : ℕ, ∀ a b c : Polynomial ℂ,
      a.natDegree + b.natDegree + c.natDegree ≤ n →
      a ^ 3 + R * b ^ 3 + R ^ 2 * c ^ 3 - 3 * R * a * b * c = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 from
    fun h => this _ p₀ p₁ p₂ le_rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c hdeg hN
    let L : Polynomial ℂ := Polynomial.X + 1
    let S : Polynomial ℂ := -(Polynomial.X ^ 2 - Polynomial.X + 1)
    have hR : R = L * S := by simp only [R, L, S]; ring
    have hL_ne : L ≠ 0 := by
      intro h0; have := congrArg (Polynomial.eval 0) h0; simp [L] at this
    have hL_deg : L.natDegree = 1 := by
      have h1 : L = Polynomial.X - Polynomial.C (-1 : ℂ) := by simp [L, sub_neg_eq_add]
      rw [h1, Polynomial.natDegree_X_sub_C]
    have hSeval : S.eval (-1) = -3 := by simp [S]; norm_num
    have hR_eval : R.eval (-1) = 0 := by simp [R]; norm_num
    have ha_root : a.eval (-1) = 0 := by
      have h0 := congrArg (Polynomial.eval (-1)) hN
      simp [hR_eval] at h0; exact h0
    have hdvd_a : L ∣ a := by
      have h1 : L = Polynomial.X - Polynomial.C (-1 : ℂ) := by simp [L, sub_neg_eq_add]
      rw [h1, Polynomial.dvd_iff_isRoot]; exact ha_root
    obtain ⟨a', rfl⟩ := hdvd_a
    have hN1 : L * (L ^ 2 * a' ^ 3 + S * b ^ 3 + L * S ^ 2 * c ^ 3 - 3 * L * S * a' * b * c) = 0 := by
      have : L * (L ^ 2 * a' ^ 3 + S * b ^ 3 + L * S ^ 2 * c ^ 3 - 3 * L * S * a' * b * c) =
          (L * a') ^ 3 + R * b ^ 3 + R ^ 2 * c ^ 3 - 3 * R * (L * a') * b * c := by
        rw [hR]; ring
      rw [this, hN]
    have hN1' : L ^ 2 * a' ^ 3 + S * b ^ 3 + L * S ^ 2 * c ^ 3 - 3 * L * S * a' * b * c = 0 :=
      (mul_eq_zero.mp hN1).resolve_left hL_ne
    have hL_eval : L.eval (-1) = 0 := by simp [L]
    have hb_root : b.eval (-1) = 0 := by
      have h0 := congrArg (Polynomial.eval (-1)) hN1'
      simp [hL_eval, hSeval] at h0; exact h0
    have hdvd_b : L ∣ b := by
      have h1 : L = Polynomial.X - Polynomial.C (-1 : ℂ) := by simp [L, sub_neg_eq_add]
      rw [h1, Polynomial.dvd_iff_isRoot]; exact hb_root
    obtain ⟨b', rfl⟩ := hdvd_b
    have hN2 : L * (L * a' ^ 3 + L ^ 2 * S * b' ^ 3 + S ^ 2 * c ^ 3 - 3 * L * S * a' * b' * c) = 0 := by
      have : L * (L * a' ^ 3 + L ^ 2 * S * b' ^ 3 + S ^ 2 * c ^ 3 - 3 * L * S * a' * b' * c) =
          L ^ 2 * a' ^ 3 + S * (L * b') ^ 3 + L * S ^ 2 * c ^ 3 - 3 * L * S * a' * (L * b') * c := by ring
      rw [this, hN1']
    have hN2' : L * a' ^ 3 + L ^ 2 * S * b' ^ 3 + S ^ 2 * c ^ 3 - 3 * L * S * a' * b' * c = 0 :=
      (mul_eq_zero.mp hN2).resolve_left hL_ne
    have hc_root : c.eval (-1) = 0 := by
      have h0 := congrArg (Polynomial.eval (-1)) hN2'
      simp [hL_eval, hSeval] at h0; exact h0
    have hdvd_c : L ∣ c := by
      have h1 : L = Polynomial.X - Polynomial.C (-1 : ℂ) := by simp [L, sub_neg_eq_add]
      rw [h1, Polynomial.dvd_iff_isRoot]; exact hc_root
    obtain ⟨c', rfl⟩ := hdvd_c
    have hN3 : L * (a' ^ 3 + R * b' ^ 3 + R ^ 2 * c' ^ 3 - 3 * R * a' * b' * c') = 0 := by
      have : L * (a' ^ 3 + R * b' ^ 3 + R ^ 2 * c' ^ 3 - 3 * R * a' * b' * c') =
          L * a' ^ 3 + L ^ 2 * S * b' ^ 3 + S ^ 2 * (L * c') ^ 3 - 3 * L * S * a' * b' * (L * c') := by
        rw [hR]; ring
      rw [this, hN2']
    have hN3' : a' ^ 3 + R * b' ^ 3 + R ^ 2 * c' ^ 3 - 3 * R * a' * b' * c' = 0 :=
      (mul_eq_zero.mp hN3).resolve_left hL_ne
    by_cases hall : a' = 0 ∧ b' = 0 ∧ c' = 0
    · rcases hall with ⟨rfl, rfl, rfl⟩; simp
    · have hlt : a'.natDegree + b'.natDegree + c'.natDegree < n := by
        have hda : a'.natDegree ≤ (L * a').natDegree := by
          by_cases ha0 : a' = 0
          · simp [ha0]
          · rw [Polynomial.natDegree_mul hL_ne ha0, hL_deg]; omega
        have hdb : b'.natDegree ≤ (L * b').natDegree := by
          by_cases hb0 : b' = 0
          · simp [hb0]
          · rw [Polynomial.natDegree_mul hL_ne hb0, hL_deg]; omega
        have hdc : c'.natDegree ≤ (L * c').natDegree := by
          by_cases hc0 : c' = 0
          · simp [hc0]
          · rw [Polynomial.natDegree_mul hL_ne hc0, hL_deg]; omega
        have hstrict : a'.natDegree < (L * a').natDegree ∨
            b'.natDegree < (L * b').natDegree ∨ c'.natDegree < (L * c').natDegree := by
          by_cases ha0 : a' = 0
          · by_cases hb0 : b' = 0
            · have hc0 : c' ≠ 0 := fun h => hall ⟨ha0, hb0, h⟩
              right; right; rw [Polynomial.natDegree_mul hL_ne hc0, hL_deg]; omega
            · right; left; rw [Polynomial.natDegree_mul hL_ne hb0, hL_deg]; omega
          · left; rw [Polynomial.natDegree_mul hL_ne ha0, hL_deg]; omega
        omega
      obtain ⟨ha', hb', hc'⟩ := ih _ hlt a' b' c' le_rfl hN3'
      exact absurd ⟨ha', hb', hc'⟩ hall

/-- Reduce `P(x, y, 1)` modulo `y³ = -(x³ + 1)` into `p₀(x) + p₁(x) y + p₂(x) y²` by polynomial induction. -/
lemma exists_cubic_decomp (P : CoordinatePolynomial 2) :
    ∃ p₀ p₁ p₂ : Polynomial ℂ, ∀ x y : ℂ, x ^ 3 + y ^ 3 + 1 = 0 →
      MvPolynomial.eval ![x, y, 1] P = p₀.eval x + p₁.eval x * y + p₂.eval x * y ^ 2 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Polynomial.C c, 0, 0, fun x y _ => by simp⟩
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨a₀, a₁, a₂, h₁⟩ := ih₁
    obtain ⟨b₀, b₁, b₂, h₂⟩ := ih₂
    refine ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, fun x y hxy => ?_⟩
    simp only [map_add, h₁ x y hxy, h₂ x y hxy, Polynomial.eval_add]
    ring
  | mul_X P i ih =>
    obtain ⟨a₀, a₁, a₂, h⟩ := ih
    fin_cases i
    · refine ⟨Polynomial.X * a₀, Polynomial.X * a₁, Polynomial.X * a₂, fun x y hxy => ?_⟩
      simp only [map_mul, eval_X, h x y hxy, Polynomial.eval_mul, Polynomial.eval_X]
      change (a₀.eval x + a₁.eval x * y + a₂.eval x * y ^ 2) * x = _
      ring
    · refine ⟨-(Polynomial.X ^ 3 + 1) * a₂, a₀, a₁, fun x y hxy => ?_⟩
      simp only [map_mul, eval_X, h x y hxy, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      change (a₀.eval x + a₁.eval x * y + a₂.eval x * y ^ 2) * y = _
      linear_combination a₂.eval x * hxy
    · refine ⟨a₀, a₁, a₂, fun x y hxy => ?_⟩
      simp only [map_mul, eval_X, h x y hxy]
      change (a₀.eval x + a₁.eval x * y + a₂.eval x * y ^ 2) * 1 = _
      ring

lemma fermatCurve_zero_or_finite {P : CoordinatePolynomial 2} {d : ℕ} (hP : P.IsHomogeneous d) :
    (∀ p ∈ fermatCurve, MvPolynomial.eval p.rep P = 0) ∨
    {p ∈ fermatCurve | MvPolynomial.eval p.rep P = 0}.Finite := by
  obtain ⟨p₀, p₁, p₂, heval_aff⟩ := exists_cubic_decomp P
  by_cases hall : p₀ = 0 ∧ p₁ = 0 ∧ p₂ = 0
  · left
    rcases hall with ⟨hp0, hp1, hp2⟩
    have haff0 : ∀ x y : ℂ, x ^ 3 + y ^ 3 + 1 = 0 → MvPolynomial.eval ![x, y, 1] P = 0 := by
      intro x y hxy; rw [heval_aff x y hxy, hp0, hp1, hp2]; simp
    have hall_v : ∀ v : Coordinates 2, v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0 →
        MvPolynomial.eval v P = 0 := by
      intro v hv
      by_cases hv2 : v 2 ≠ 0
      · have hxy : (v 0 / v 2) ^ 3 + (v 1 / v 2) ^ 3 + 1 = 0 := by
          field_simp [hv2]; linear_combination hv
        have hvec : v = v 2 • ![v 0 / v 2, v 1 / v 2, 1] := by
          ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hv2]
        rw [hvec, eval_smul_hom hP, haff0 _ _ hxy, mul_zero]
      · push Not at hv2
        by_cases hv1 : v 1 = 0
        · have hv0 : v 0 = 0 := by
            have : v 0 ^ 3 = 0 := by rw [hv1, hv2] at hv; simpa using hv
            exact pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this
          have h0 : v = 0 := by ext i; fin_cases i <;> simp [hv0, hv1, hv2]
          by_cases hd0 : d = 0
          · have h1 : MvPolynomial.eval ![-1, 0, 1] P = 0 := haff0 (-1) 0 (by norm_num)
            have h0s : MvPolynomial.eval ((0 : ℂ) • (![-1, 0, 1] : Coordinates 2)) P =
                (0 : ℂ) ^ d * MvPolynomial.eval ![-1, 0, 1] P :=
              eval_smul_hom hP (0 : ℂ) ![-1, 0, 1]
            simpa [h0, hd0, h1] using h0s
          · have h0s : MvPolynomial.eval ((0 : ℂ) • v) P = (0 : ℂ) ^ d * MvPolynomial.eval v P :=
              eval_smul_hom hP (0 : ℂ) v
            simpa [h0, hd0] using h0s
        · let γ : ℝ → Coordinates 2 := fun t =>
            ![v 0, v 1 * cbrt (1 - ((t : ℂ) ^ 3 / v 1 ^ 3)), (t : ℂ)]
          have hγ0 : γ 0 = v := by ext i; fin_cases i <;> simp [γ, cbrt_one, hv2]
          have hlim : Filter.Tendsto (fun t : ℝ => MvPolynomial.eval (γ t) P) (nhdsWithin 0 (Ioi 0))
              (nhds (MvPolynomial.eval v P)) := by
            have hcont_arg : ContinuousAt (fun t : ℝ => 1 - ((t : ℂ) ^ 3 / v 1 ^ 3)) 0 := by fun_prop
            have hcont_cbrt : ContinuousAt (fun t : ℝ => cbrt (1 - ((t : ℂ) ^ 3 / v 1 ^ 3))) 0 := by
              have hc : ContinuousAt cbrt (1 - ((0 : ℝ) : ℂ) ^ 3 / v 1 ^ 3) := by
                simpa using continuousOn_cbrt.continuousAt (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
              exact ContinuousAt.comp (g := cbrt) (f := fun t : ℝ => 1 - ((t : ℂ) ^ 3 / v 1 ^ 3)) hc hcont_arg
            have hcont_γ : ContinuousAt γ 0 := by
              refine continuousAt_pi.mpr fun i => ?_
              fin_cases i
              · exact continuousAt_const
              · exact continuousAt_const.mul hcont_cbrt
              · exact Complex.continuous_ofReal.continuousAt
            have hcont_ev : ContinuousAt (fun t : ℝ => MvPolynomial.eval (γ t) P) 0 :=
              (MvPolynomial.continuous_eval P).continuousAt.comp hcont_γ
            simpa [hγ0] using hcont_ev.tendsto.mono_left nhdsWithin_le_nhds
          have hev_zero : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), MvPolynomial.eval (γ t) P = 0 := by
            have harg_ne : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 1 - ((t : ℂ) ^ 3 / v 1 ^ 3) ≠ 0 := by
              have hcont_arg : ContinuousAt (fun t : ℝ => 1 - ((t : ℂ) ^ 3 / v 1 ^ 3)) 0 := by fun_prop
              exact (hcont_arg.eventually_ne (by simp)).filter_mono nhdsWithin_le_nhds
            filter_upwards [harg_ne, self_mem_nhdsWithin] with t hne ht
            have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
            have hcub : (γ t 0) ^ 3 + (γ t 1) ^ 3 + (γ t 2) ^ 3 = 0 := by
              simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              rw [mul_pow, cbrt_pow_three hne]
              have hv1p : v 1 ^ 3 ≠ 0 := pow_ne_zero 3 hv1
              have hv' : v 0 ^ 3 + v 1 ^ 3 = 0 := by rw [hv2] at hv; simpa using hv
              have hm : v 1 ^ 3 * (1 - (t : ℂ) ^ 3 / v 1 ^ 3) = v 1 ^ 3 - (t : ℂ) ^ 3 := by
                rw [mul_sub, mul_one, mul_div_cancel₀ _ hv1p]
              rw [hm]; linear_combination hv'
            have hxy : (γ t 0 / γ t 2) ^ 3 + (γ t 1 / γ t 2) ^ 3 + 1 = 0 := by
              have ht2 : γ t 2 ≠ 0 := ht0
              field_simp [ht2]; linear_combination hcub
            have hvec : γ t = γ t 2 • ![γ t 0 / γ t 2, γ t 1 / γ t 2, 1] := by
              have ht2 : γ t 2 ≠ 0 := ht0
              ext i; fin_cases i <;> simp [mul_div_cancel₀ _ ht2]
            rw [hvec, eval_smul_hom hP, haff0 _ _ hxy, mul_zero]
          have hlim0 : Filter.Tendsto (fun t : ℝ => MvPolynomial.eval (γ t) P) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
            tendsto_const_nhds.congr' (hev_zero.mono fun _ h => h.symm)
          exact tendsto_nhds_unique hlim hlim0
    intro p hp
    exact hall_v p.rep hp
  · right
    let R : Polynomial ℂ := -(Polynomial.X ^ 3 + 1)
    let N : Polynomial ℂ := p₀ ^ 3 + R * p₁ ^ 3 + R ^ 2 * p₂ ^ 3 - 3 * R * p₀ * p₁ * p₂
    have hN_ne : N ≠ 0 := fun h0 => hall (cubic_norm_zero_imp p₀ p₁ p₂ h0)
    have hN_fin : {x : ℂ | N.eval x = 0}.Finite := by
      have hsub : {x : ℂ | N.eval x = 0} ⊆ (N.roots.toFinset : Set ℂ) := by
        intro x hx
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hN_ne]
        exact hx
      exact (N.roots.toFinset.finite_toSet).subset hsub
    let Z0 : Set (ProjectiveSpace 2) := {p ∈ fermatCurve | p.rep 2 = 0}
    let Z1 : Set (ProjectiveSpace 2) := {p ∈ fermatCurve | p.rep 2 ≠ 0 ∧ MvPolynomial.eval p.rep P = 0}
    have hsub_union : {p ∈ fermatCurve | MvPolynomial.eval p.rep P = 0} ⊆ Z0 ∪ Z1 := by
      intro p ⟨hpE, hpP⟩
      by_cases h2 : p.rep 2 = 0
      · exact Or.inl ⟨hpE, h2⟩
      · exact Or.inr ⟨hpE, h2, hpP⟩
    have hZ0_fin : Z0.Finite := by
      let Q : Polynomial ℂ := Polynomial.X ^ 3 + 1
      have hQ_ne : Q ≠ 0 := by
        intro h0; have := congrArg (Polynomial.eval 0) h0; simp [Q] at this
      let f0 : ℂ → ProjectiveSpace 2 := fun t =>
        Projectivization.mk ℂ ![1, t, 0] (fun h => by have := congrFun h 0; simp at this)
      refine ((Q.roots.toFinset.finite_toSet).image f0).subset ?_
      intro p ⟨hpE, hp2⟩
      have hpE' : p.rep 0 ^ 3 + p.rep 1 ^ 3 = 0 := by
        have h : p.rep 0 ^ 3 + p.rep 1 ^ 3 + p.rep 2 ^ 3 = 0 := hpE
        rw [hp2] at h; simpa using h
      have hp0 : p.rep 0 ≠ 0 := by
        intro h0
        have hp1 : p.rep 1 = 0 := by
          have : p.rep 1 ^ 3 = 0 := by rw [h0] at hpE'; simpa using hpE'
          exact pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this
        exact p.rep_nonzero (by ext i; fin_cases i <;> simp [h0, hp1, hp2])
      refine ⟨p.rep 1 / p.rep 0, ?_, ?_⟩
      · simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne,
          Polynomial.IsRoot, Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        field_simp [hp0]; linear_combination hpE'
      · conv_rhs => rw [← Projectivization.mk_rep p]
        exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨Units.mk0 (p.rep 0)⁻¹ (inv_ne_zero hp0), by
          ext i; fin_cases i <;> simp [inv_mul_cancel₀ hp0, div_eq_inv_mul, hp2]⟩
    have hZ1_fin : Z1.Finite := by
      let pairs : Set (ℂ × ℂ) := ⋃ x ∈ {x : ℂ | N.eval x = 0},
        (fun y => (x, y)) '' ((Polynomial.X ^ 3 + Polynomial.C (x ^ 3 + 1) : Polynomial ℂ).roots.toFinset : Set ℂ)
      have hpairs_fin : pairs.Finite := hN_fin.biUnion fun x _ =>
        ((Polynomial.X ^ 3 + Polynomial.C (x ^ 3 + 1) : Polynomial ℂ).roots.toFinset.finite_toSet).image _
      let f1 : ℂ × ℂ → ProjectiveSpace 2 := fun xy =>
        Projectivization.mk ℂ ![xy.1, xy.2, 1] (fun h => by have := congrFun h 2; simp at this)
      refine (hpairs_fin.image f1).subset ?_
      intro p ⟨hpE, hp2, hpP⟩
      let x := p.rep 0 / p.rep 2
      let y := p.rep 1 / p.rep 2
      have hpEc : p.rep 0 ^ 3 + p.rep 1 ^ 3 + p.rep 2 ^ 3 = 0 := hpE
      have hxy : x ^ 3 + y ^ 3 + 1 = 0 := by
        simp only [x, y]; field_simp [hp2]; linear_combination hpEc
      have hPxy : MvPolynomial.eval ![x, y, 1] P = 0 := by
        have hvec : p.rep = p.rep 2 • ![x, y, 1] := by
          ext i; fin_cases i <;> simp [x, y, mul_div_cancel₀ _ hp2]
        rw [hvec, eval_smul_hom hP] at hpP
        exact (mul_eq_zero.mp hpP).resolve_left (pow_ne_zero d hp2)
      have hlin : p₀.eval x + p₁.eval x * y + p₂.eval x * y ^ 2 = 0 := by
        rw [← heval_aff x y hxy, hPxy]
      have hNx : N.eval x = 0 := by
        have hy3 : y ^ 3 = R.eval x := by
          simp only [R, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_one]
          linear_combination hxy
        have hN_eval : N.eval x = p₀.eval x ^ 3 + y ^ 3 * p₁.eval x ^ 3 +
            (y ^ 3) ^ 2 * p₂.eval x ^ 3 - 3 * y ^ 3 * p₀.eval x * p₁.eval x * p₂.eval x := by
          simp only [N, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_ofNat, hy3]
        rw [hN_eval]
        have hfact : p₀.eval x ^ 3 + y ^ 3 * p₁.eval x ^ 3 + (y ^ 3) ^ 2 * p₂.eval x ^ 3 -
            3 * y ^ 3 * p₀.eval x * p₁.eval x * p₂.eval x =
            (p₀.eval x + p₁.eval x * y + p₂.eval x * y ^ 2) *
              (p₀.eval x ^ 2 + p₁.eval x ^ 2 * y ^ 2 + p₂.eval x ^ 2 * y ^ 4 -
               p₀.eval x * p₁.eval x * y - p₀.eval x * p₂.eval x * y ^ 2 -
               p₁.eval x * p₂.eval x * y ^ 3) := by ring
        rw [hfact, hlin, zero_mul]
      refine ⟨(x, y), ?_, ?_⟩
      · refine mem_biUnion hNx ⟨y, ?_, rfl⟩
        have hQx_ne : (Polynomial.X ^ 3 + Polynomial.C (x ^ 3 + 1) : Polynomial ℂ) ≠ 0 :=
          (Polynomial.monic_X_pow_add_C (x ^ 3 + 1) (by norm_num : 3 ≠ 0)).ne_zero
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQx_ne,
          Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C]
        linear_combination hxy
      · conv_rhs => rw [← Projectivization.mk_rep p]
        exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨Units.mk0 (p.rep 2)⁻¹ (inv_ne_zero hp2), by
          ext i; fin_cases i <;> simp [x, y, inv_mul_cancel₀ hp2, div_eq_inv_mul]⟩
    exact (hZ0_fin.union hZ1_fin).subset hsub_union

lemma fermatCurve_infinite : fermatCurve.Infinite := by
  let f : ℝ → ProjectiveSpace 2 := fun t =>
    Projectivization.mk ℂ ![(t : ℂ), -cbrt (1 + (t : ℂ) ^ 3), 1] (fun h => by
      have := congrFun h 2; simp at this)
  have hf_mem : ∀ t : ℝ, 0 ≤ t → f t ∈ fermatCurve := by
    intro t ht
    rw [mem_fermatCurve_mk]
    have hpos : (1 + (t : ℂ) ^ 3) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      have h1 : (1 + (t : ℂ) ^ 3).re = 1 + t ^ 3 := by norm_cast
      rw [h1, Complex.zero_re] at hre
      have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
      linarith
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show (-cbrt (1 + (t : ℂ) ^ 3)) ^ 3 = -(cbrt (1 + (t : ℂ) ^ 3) ^ 3) by ring,
      cbrt_pow_three hpos]
    ring
  have hf_inj : InjOn f (Ici 0) := by
    intro t₁ _ t₂ _ heq
    have hdiv := congrArg (fun p : ProjectiveSpace 2 => p.rep 0 / p.rep 2) heq
    simp only [f] at hdiv
    rw [rep_div_eq, rep_div_eq] at hdiv
    simp only [Matrix.cons_val_zero, Matrix.cons_val, div_one] at hdiv
    exact Complex.ofReal_injective hdiv
  exact (Set.Ici_infinite (0 : ℝ)).image hf_inj |>.mono (by rintro _ ⟨t, ht, rfl⟩; exact hf_mem t ht)

lemma connectedSpace_fermatCurve : ConnectedSpace fermatCurve := by
  have hseg : ∀ (z : ℂ), z ∈ Complex.slitPlane → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      1 + (t : ℂ) ^ 3 * (z - 1) ∈ Complex.slitPlane := by
    intro z hz t ht0 ht1
    by_cases ht : t = 0
    · simp [ht, Complex.one_mem_slitPlane]
    · have htpos : 0 < t ^ 3 := pow_pos (lt_of_le_of_ne ht0 (Ne.symm ht)) 3
      have h1t : 0 ≤ 1 - t ^ 3 := by nlinarith [pow_le_one₀ ht0 ht1 (n := 3)]
      rw [Complex.mem_slitPlane_iff] at hz ⊢
      have htc : ((t : ℂ) ^ 3) = ((t ^ 3 : ℝ) : ℂ) := (Complex.ofReal_pow t 3).symm
      have hre : (1 + (t : ℂ) ^ 3 * (z - 1)).re = (1 - t ^ 3) + t ^ 3 * z.re := by
        rw [htc, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, Complex.one_re]; ring
      have him : (1 + (t : ℂ) ^ 3 * (z - 1)).im = t ^ 3 * z.im := by
        rw [htc, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, Complex.one_im]; ring
      rcases hz with hzr | hzi
      · left; rw [hre]; nlinarith
      · right; rw [him]; exact mul_ne_zero (ne_of_gt htpos) hzi
  let ePt (x y : ℂ) (h : x ^ 3 + y ^ 3 + 1 = 0) : fermatCurve :=
    ⟨Projectivization.mk ℂ ![x, y, 1] (fun h0 => by have := congrFun h0 2; simp at this),
      (mem_fermatCurve_mk _ _).mpr (by simpa using h)⟩
  have hjoin_y : ∀ (x y : ℂ) (h : x ^ 3 + y ^ 3 + 1 = 0) (hslit : 1 + y ^ 3 ∈ Complex.slitPlane),
      Joined (ePt (-(-x / cbrt (1 + y ^ 3))) 0 (by
        have hne : 1 + y ^ 3 ≠ 0 := Complex.slitPlane_ne_zero hslit
        have hcb : cbrt (1 + y ^ 3) ≠ 0 := Complex.exp_ne_zero _
        field_simp [hcb]; rw [cbrt_pow_three hne]; linear_combination h)) (ePt x y h) := by
    intro x y h hslit
    let ζ := -x / cbrt (1 + y ^ 3)
    have hne : 1 + y ^ 3 ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hcb : cbrt (1 + y ^ 3) ≠ 0 := Complex.exp_ne_zero _
    have hζ3 : ζ ^ 3 = 1 := by
      simp only [ζ]; field_simp [hcb]; rw [cbrt_pow_three hne]; linear_combination -h
    let γ : unitInterval → fermatCurve := fun t =>
      ePt (-ζ * cbrt (1 + (t.1 : ℂ) ^ 3 * y ^ 3)) ((t.1 : ℂ) * y) (by
        have hs : 1 + (t.1 : ℂ) ^ 3 * y ^ 3 ∈ Complex.slitPlane := by
          simpa [add_sub_cancel_left] using hseg (1 + y ^ 3) hslit t.1 t.2.1 t.2.2
        have hneq : 1 + (t.1 : ℂ) ^ 3 * y ^ 3 ≠ 0 := Complex.slitPlane_ne_zero hs
        have h1 : (-ζ * cbrt (1 + (t.1 : ℂ) ^ 3 * y ^ 3)) ^ 3 = -(1 + (t.1 : ℂ) ^ 3 * y ^ 3) := by
          rw [mul_pow, show (-ζ) ^ 3 = -(ζ ^ 3) by ring, hζ3, cbrt_pow_three hneq]; ring
        rw [h1]; ring)
    have hγ_cont : Continuous γ := by
      refine Continuous.subtype_mk ((continuous_mk' 2).comp (Continuous.subtype_mk ?_ _)) _
      refine continuous_pi fun i => ?_
      fin_cases i
      · refine continuous_const.mul (continuousOn_cbrt.comp_continuous ?_ fun t => ?_)
        · exact continuous_const.add (((Complex.continuous_ofReal.comp continuous_subtype_val).pow 3).mul continuous_const)
        · simpa [add_sub_cancel_left] using hseg (1 + y ^ 3) hslit t.1 t.2.1 t.2.2
      · exact (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const
      · exact continuous_const
    refine ⟨{
      toFun := γ
      continuous_toFun := hγ_cont
      source' := by apply Subtype.ext; simp [γ, ePt, cbrt_one, ζ]
      target' := by
        apply Subtype.ext
        have hx : -ζ * cbrt (1 + y ^ 3) = x := by simp [ζ, div_mul_cancel₀ _ hcb]
        simp [γ, ePt, hx]
    }⟩
  have hjoin_x : ∀ (x y : ℂ) (h : x ^ 3 + y ^ 3 + 1 = 0) (hslit : 1 + x ^ 3 ∈ Complex.slitPlane),
      Joined (ePt 0 (-(-y / cbrt (1 + x ^ 3))) (by
        have hne : 1 + x ^ 3 ≠ 0 := Complex.slitPlane_ne_zero hslit
        have hcb : cbrt (1 + x ^ 3) ≠ 0 := Complex.exp_ne_zero _
        field_simp [hcb]; rw [cbrt_pow_three hne]; linear_combination h)) (ePt x y h) := by
    intro x y h hslit
    let η := -y / cbrt (1 + x ^ 3)
    have hne : 1 + x ^ 3 ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hcb : cbrt (1 + x ^ 3) ≠ 0 := Complex.exp_ne_zero _
    have hη3 : η ^ 3 = 1 := by
      simp only [η]; field_simp [hcb]; rw [cbrt_pow_three hne]; linear_combination -h
    let γ : unitInterval → fermatCurve := fun t =>
      ePt ((t.1 : ℂ) * x) (-η * cbrt (1 + (t.1 : ℂ) ^ 3 * x ^ 3)) (by
        have hs : 1 + (t.1 : ℂ) ^ 3 * x ^ 3 ∈ Complex.slitPlane := by
          simpa [add_sub_cancel_left] using hseg (1 + x ^ 3) hslit t.1 t.2.1 t.2.2
        have hneq : 1 + (t.1 : ℂ) ^ 3 * x ^ 3 ≠ 0 := Complex.slitPlane_ne_zero hs
        have h1 : (-η * cbrt (1 + (t.1 : ℂ) ^ 3 * x ^ 3)) ^ 3 = -(1 + (t.1 : ℂ) ^ 3 * x ^ 3) := by
          rw [mul_pow, show (-η) ^ 3 = -(η ^ 3) by ring, hη3, cbrt_pow_three hneq]; ring
        rw [h1]; ring)
    have hγ_cont : Continuous γ := by
      refine Continuous.subtype_mk ((continuous_mk' 2).comp (Continuous.subtype_mk ?_ _)) _
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const
      · refine continuous_const.mul (continuousOn_cbrt.comp_continuous ?_ fun t => ?_)
        · exact continuous_const.add (((Complex.continuous_ofReal.comp continuous_subtype_val).pow 3).mul continuous_const)
        · simpa [add_sub_cancel_left] using hseg (1 + x ^ 3) hslit t.1 t.2.1 t.2.2
      · exact continuous_const
    refine ⟨{
      toFun := γ
      continuous_toFun := hγ_cont
      source' := by apply Subtype.ext; simp [γ, ePt, cbrt_one, η]
      target' := by
        apply Subtype.ext
        have hy : -η * cbrt (1 + x ^ 3) = y := by simp [η, div_mul_cancel₀ _ hcb]
        simp [γ, ePt, hy]
    }⟩
  have hI_slit : Complex.I ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have h1mI_slit : (1 - Complex.I : ℂ) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have hI3 : (1 + Complex.I ^ 3 : ℂ) = 1 - Complex.I := by
    rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]; ring
  let basePt : fermatCurve := ePt 0 (-(-Complex.I / cbrt Complex.I)) (by
    have hcb : cbrt Complex.I ≠ 0 := Complex.exp_ne_zero _
    field_simp [hcb]
    rw [cbrt_pow_three Complex.I_ne_zero, show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring,
      Complex.I_sq]; ring)
  have hjoin_zeta : ∀ ζ : ℂ, (hζ : ζ ^ 3 = 1) →
      Joined basePt (ePt (-ζ) 0 (by rw [show (-ζ) ^ 3 = -(ζ ^ 3) by ring, hζ]; ring)) := by
    intro ζ hζ
    let xζ := -ζ * cbrt (1 - Complex.I)
    have h1mI_ne : (1 - Complex.I : ℂ) ≠ 0 := Complex.slitPlane_ne_zero h1mI_slit
    have hxζ3 : xζ ^ 3 = -(1 - Complex.I) := by
      simp only [xζ, mul_pow, show (-ζ) ^ 3 = -(ζ ^ 3) by ring, hζ, cbrt_pow_three h1mI_ne]; ring
    have heq : xζ ^ 3 + Complex.I ^ 3 + 1 = 0 := by
      rw [hxζ3, show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]; ring
    have h1 : Joined basePt (ePt xζ Complex.I heq) := by
      have h1x : 1 + xζ ^ 3 = Complex.I := by rw [hxζ3]; ring
      have h := hjoin_x xζ Complex.I heq (by rw [h1x]; exact hI_slit)
      convert h using 1; apply Subtype.ext; simp [basePt, ePt, h1x]
    have h2 : Joined (ePt (-ζ) 0 (by rw [show (-ζ) ^ 3 = -(ζ ^ 3) by ring, hζ]; ring))
        (ePt xζ Complex.I heq) := by
      have h := hjoin_y xζ Complex.I heq (by rw [hI3]; exact h1mI_slit)
      have hcb : cbrt (1 - Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hdiv : -xζ / cbrt (1 + Complex.I ^ 3) = ζ := by
        rw [hI3]; simp [xζ, mul_div_cancel_right₀ _ hcb]
      convert h using 1; apply Subtype.ext; simp only [ePt, hdiv]
    exact h1.trans h2.symm
  have hjoin_eta : ∀ η : ℂ, (hη : η ^ 3 = 1) →
      Joined basePt (ePt 0 (-η) (by rw [show (-η) ^ 3 = -(η ^ 3) by ring, hη]; ring)) := by
    intro η hη
    let yη := -η * cbrt (1 - Complex.I)
    have h1mI_ne : (1 - Complex.I : ℂ) ≠ 0 := Complex.slitPlane_ne_zero h1mI_slit
    have hyη3 : yη ^ 3 = -(1 - Complex.I) := by
      simp only [yη, mul_pow, show (-η) ^ 3 = -(η ^ 3) by ring, hη, cbrt_pow_three h1mI_ne]; ring
    have heq : Complex.I ^ 3 + yη ^ 3 + 1 = 0 := by
      rw [hyη3, show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]; ring
    have h1 : Joined (ePt (-(-Complex.I / cbrt Complex.I)) 0 (by
        have hcb : cbrt Complex.I ≠ 0 := Complex.exp_ne_zero _
        field_simp [hcb]
        rw [cbrt_pow_three Complex.I_ne_zero, show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring,
          Complex.I_sq]; ring)) (ePt Complex.I yη heq) := by
      have h := hjoin_y Complex.I yη heq (by rw [hyη3]; simpa [add_sub_cancel_left] using hI_slit)
      have h1y : 1 + yη ^ 3 = Complex.I := by rw [hyη3]; ring
      convert h using 1; apply Subtype.ext; simp [ePt, h1y]
    have h0 :=
      hjoin_zeta (-Complex.I / cbrt Complex.I) (by
        have hcb : cbrt Complex.I ≠ 0 := Complex.exp_ne_zero _
        field_simp [hcb]
        rw [cbrt_pow_three Complex.I_ne_zero, show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring,
          Complex.I_sq]; ring)
    have h2 : Joined (ePt 0 (-η) (by rw [show (-η) ^ 3 = -(η ^ 3) by ring, hη]; ring))
        (ePt Complex.I yη heq) := by
      have h := hjoin_x Complex.I yη heq (by rw [hI3]; exact h1mI_slit)
      have hcb : cbrt (1 - Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hdiv : -yη / cbrt (1 + Complex.I ^ 3) = η := by
        rw [hI3]; simp [yη, mul_div_cancel_right₀ _ hcb]
      convert h using 1; apply Subtype.ext; simp only [ePt, hdiv]
    exact (h0.trans h1).trans h2.symm
  have hjoin_aff : ∀ (x y : ℂ) (h : x ^ 3 + y ^ 3 + 1 = 0), Joined basePt (ePt x y h) := by
    intro x y h
    by_cases hys : 1 + y ^ 3 ∈ Complex.slitPlane
    · have hcb : cbrt (1 + y ^ 3) ≠ 0 := Complex.exp_ne_zero _
      have hne : 1 + y ^ 3 ≠ 0 := Complex.slitPlane_ne_zero hys
      have hζ3 : (-x / cbrt (1 + y ^ 3)) ^ 3 = 1 := by
        field_simp [hcb]; rw [cbrt_pow_three hne]; linear_combination -h
      exact (hjoin_zeta _ hζ3).trans (hjoin_y x y h hys)
    · have hxs : 1 + x ^ 3 ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hys ⊢
        push Not at hys
        left
        have h1 : (1 + x ^ 3).re = 1 - (1 + y ^ 3).re := by
          have : 1 + x ^ 3 = 1 - (1 + y ^ 3) := by linear_combination h
          rw [this]; simp
        linarith
      have hcb : cbrt (1 + x ^ 3) ≠ 0 := Complex.exp_ne_zero _
      have hne : 1 + x ^ 3 ≠ 0 := Complex.slitPlane_ne_zero hxs
      have hη3 : (-y / cbrt (1 + x ^ 3)) ^ 3 = 1 := by
        field_simp [hcb]; rw [cbrt_pow_three hne]; linear_combination -h
      exact (hjoin_eta _ hη3).trans (hjoin_x x y h hxs)
  have hjoin_all : ∀ p : fermatCurve, Joined basePt p := by
    intro p
    have hpEc : p.1.rep 0 ^ 3 + p.1.rep 1 ^ 3 + p.1.rep 2 ^ 3 = 0 := p.2
    by_cases hp2 : p.1.rep 2 ≠ 0
    · let x := p.1.rep 0 / p.1.rep 2
      let y := p.1.rep 1 / p.1.rep 2
      have hxy : x ^ 3 + y ^ 3 + 1 = 0 := by
        simp only [x, y]; field_simp [hp2]; linear_combination hpEc
      have hp_eq : ePt x y hxy = p := by
        apply Subtype.ext
        conv_rhs => rw [← Projectivization.mk_rep p.1]
        exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨Units.mk0 (p.1.rep 2)⁻¹ (inv_ne_zero hp2), by
          ext i; fin_cases i <;> simp [x, y, inv_mul_cancel₀ hp2, div_eq_inv_mul]⟩
      rw [← hp_eq]; exact hjoin_aff x y hxy
    · push Not at hp2
      have hpE' : p.1.rep 0 ^ 3 + p.1.rep 1 ^ 3 = 0 := by rw [hp2] at hpEc; simpa using hpEc
      have hp0 : p.1.rep 0 ≠ 0 := by
        intro h0
        have hp1 : p.1.rep 1 = 0 := by
          have : p.1.rep 1 ^ 3 = 0 := by rw [h0] at hpE'; simpa using hpE'
          exact pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this
        exact p.1.rep_nonzero (by ext i; fin_cases i <;> simp [h0, hp1, hp2])
      let ζ := -(p.1.rep 1 / p.1.rep 0)
      have hζ3 : ζ ^ 3 = 1 := by
        simp only [ζ]; field_simp [hp0]; linear_combination -hpE'
      let γ : unitInterval → fermatCurve := fun t =>
        ⟨Projectivization.mk ℂ ![1, -ζ * cbrt (1 + (t.1 : ℂ) ^ 3), (t.1 : ℂ)]
          (fun h0 => by have := congrFun h0 0; simp at this),
          (mem_fermatCurve_mk _ _).mpr (by
            have hpos : (1 + (t.1 : ℂ) ^ 3) ≠ 0 := by
              intro h0
              have hre := congrArg Complex.re h0
              have h1 : (1 + (t.1 : ℂ) ^ 3).re = 1 + t.1 ^ 3 := by norm_cast
              rw [h1, Complex.zero_re] at hre
              have : 0 ≤ t.1 ^ 3 := pow_nonneg t.2.1 3
              linarith
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [mul_pow, show (-ζ) ^ 3 = -(ζ ^ 3) by ring, hζ3, cbrt_pow_three hpos]; ring)⟩
      have hγ_cont : Continuous γ := by
        refine Continuous.subtype_mk ((continuous_mk' 2).comp (Continuous.subtype_mk ?_ _)) _
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact continuous_const
        · refine continuous_const.mul (continuousOn_cbrt.comp_continuous ?_ fun t => ?_)
          · exact continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).pow 3)
          · rw [Complex.mem_slitPlane_iff]
            left
            have h1 : (1 + (t.1 : ℂ) ^ 3).re = 1 + t.1 ^ 3 := by norm_cast
            rw [h1]
            have : 0 ≤ t.1 ^ 3 := pow_nonneg t.2.1 3
            linarith
        · exact Complex.continuous_ofReal.comp continuous_subtype_val
      have hγ0 : γ 0 = p := by
        apply Subtype.ext
        conv_rhs => rw [← Projectivization.mk_rep p.1]
        exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨Units.mk0 (p.1.rep 0)⁻¹ (inv_ne_zero hp0), by
          ext i; fin_cases i <;> simp [ζ, cbrt_one, inv_mul_cancel₀ hp0, div_eq_inv_mul, hp2]⟩
      have h1_cub : (1 : ℂ) ^ 3 + (-ζ * cbrt 2) ^ 3 + 1 = 0 := by
        rw [mul_pow, show (-ζ) ^ 3 = -(ζ ^ 3) by ring, hζ3, cbrt_pow_three (by norm_num : (2 : ℂ) ≠ 0)]
        ring
      have hγ1_eq : γ 1 = ePt 1 (-ζ * cbrt 2) h1_cub := by
        apply Subtype.ext; simp [γ, ePt]; norm_num
      have hjp : Joined p (γ 1) := ⟨{
        toFun := γ
        continuous_toFun := hγ_cont
        source' := hγ0
        target' := rfl
      }⟩
      exact (hjoin_aff 1 (-ζ * cbrt 2) h1_cub).trans (hγ1_eq ▸ hjp.symm)
  have : PathConnectedSpace fermatCurve :=
    ⟨⟨basePt⟩, fun x y => (hjoin_all x).symm.trans (hjoin_all y)⟩
  exact this.connectedSpace

/-! Part C: Endomorphism `G` on `ℂℙ²`, charts, and local biholomorphism on `E` -/

def cyc (i : Fin 3) : Fin 3 := ![1, 2, 0] i

noncomputable def Gpoly (i : Fin 3) : CoordinatePolynomial 2 :=
  X i * (X i ^ 3 + C 2 * X (cyc i) ^ 3)

lemma Gpoly_isHomogeneous (i : Fin 3) : (Gpoly i).IsHomogeneous 4 := by
  unfold Gpoly
  have h1 : (X i : CoordinatePolynomial 2).IsHomogeneous 1 := isHomogeneous_X ℂ i
  have h2 : (X i ^ 3 + C 2 * X (cyc i) ^ 3 : CoordinatePolynomial 2).IsHomogeneous 3 := by
    refine IsHomogeneous.add ?_ ?_
    · simpa using (isHomogeneous_X ℂ i).pow 3
    · simpa using ((isHomogeneous_X ℂ (cyc i)).pow 3).C_mul 2
  simpa using h1.mul h2

noncomputable def Gvec (v : Coordinates 2) : Coordinates 2 :=
  fun i => MvPolynomial.eval v (Gpoly i)

lemma Gvec_apply (v : Coordinates 2) (i : Fin 3) :
    Gvec v i = v i * (v i ^ 3 + 2 * v (cyc i) ^ 3) := by
  simp [Gvec, Gpoly]

lemma Gvec_smul (c : ℂ) (v : Coordinates 2) : Gvec (c • v) = c ^ 4 • Gvec v := by
  ext i; simp only [Gvec, Pi.smul_apply, smul_eq_mul]
  exact eval_smul_hom (Gpoly_isHomogeneous i) c v

lemma Gvec_ne_zero {v : Coordinates 2} (hv : v ≠ 0) : Gvec v ≠ 0 := by
  intro h0
  have h00 : v 0 * (v 0 ^ 3 + 2 * v 1 ^ 3) = 0 := by simpa [Gvec_apply, cyc] using congrFun h0 0
  have h01 : v 1 * (v 1 ^ 3 + 2 * v 2 ^ 3) = 0 := by simpa [Gvec_apply, cyc] using congrFun h0 1
  have h02 : v 2 * (v 2 ^ 3 + 2 * v 0 ^ 3) = 0 := by simpa [Gvec_apply, cyc] using congrFun h0 2
  have hz0 : v 0 = 0 := by
    rcases mul_eq_zero.mp h00 with h | h
    · exact h
    · rcases mul_eq_zero.mp h01 with h1 | h1
      · have : v 0 ^ 3 = 0 := by rw [h1] at h; simpa using h
        exact pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this
      · rcases mul_eq_zero.mp h02 with h2 | h2
        · have h1' : v 1 ^ 3 = 0 := by rw [h2] at h1; simpa using h1
          have : v 0 ^ 3 = 0 := by linear_combination h - 2 * h1'
          exact pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this
        · have : 9 * v 0 ^ 3 = 0 := by linear_combination h - 2 * h1 + 4 * h2
          have : v 0 ^ 3 = 0 := (mul_eq_zero.mp this).resolve_left (by norm_num)
          exact pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this
  have hz2 : v 2 = 0 := by
    rcases mul_eq_zero.mp h02 with h | h
    · exact h
    · have : v 2 ^ 3 = 0 := by rw [hz0] at h; simpa using h
      exact pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this
  have hz1 : v 1 = 0 := by
    rcases mul_eq_zero.mp h01 with h | h
    · exact h
    · have : v 1 ^ 3 = 0 := by rw [hz2] at h; simpa using h
      exact pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this
  exact hv (by ext i; fin_cases i <;> simp [hz0, hz1, hz2])

lemma Gvec_maps_fermat {v : Coordinates 2} (hv : v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0) :
    Gvec v 0 ^ 3 + Gvec v 1 ^ 3 + Gvec v 2 ^ 3 = 0 := by
  simp only [Gvec_apply, cyc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h0 : v 0 ^ 3 + 2 * v 1 ^ 3 = v 1 ^ 3 - v 2 ^ 3 := by linear_combination hv
  have h1 : v 1 ^ 3 + 2 * v 2 ^ 3 = v 2 ^ 3 - v 0 ^ 3 := by linear_combination hv
  have h2 : v 2 ^ 3 + 2 * v 0 ^ 3 = v 0 ^ 3 - v 1 ^ 3 := by linear_combination hv
  rw [h0, h1, h2]
  have hid : (v 0 * (v 1 ^ 3 - v 2 ^ 3)) ^ 3 + (v 1 * (v 2 ^ 3 - v 0 ^ 3)) ^ 3 +
      (v 2 * (v 0 ^ 3 - v 1 ^ 3)) ^ 3 =
      (v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3) * (v 0 ^ 3 - v 1 ^ 3) *
        (v 1 ^ 3 - v 2 ^ 3) * (v 2 ^ 3 - v 0 ^ 3) := by ring
  rw [hid, hv, zero_mul, zero_mul, zero_mul]

noncomputable def gE : ProjectiveSpace 2 → ProjectiveSpace 2 :=
  fun p => Projectivization.mk ℂ (Gvec p.rep) (Gvec_ne_zero p.rep_nonzero)

lemma gE_mk (v : Coordinates 2) (hv : v ≠ 0) :
    gE (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ (Gvec v) (Gvec_ne_zero hv) := by
  unfold gE
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ((c : ℂ) ^ 4) (pow_ne_zero 4 c.ne_zero), ?_⟩
  simp only [Units.smul_def, Units.val_mk0, ← Gvec_smul]
  rw [← Units.smul_def, hc]

noncomputable def gE_restr : fermatCurve → fermatCurve :=
  fun p => ⟨gE p.1, by
    unfold gE; rw [mem_fermatCurve_mk]; exact Gvec_maps_fermat p.2⟩

lemma G_tangent_cross (v w : Coordinates 2)
    (hv : v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0)
    (hw : v 0 ^ 2 * w 0 + v 1 ^ 2 * w 1 + v 2 ^ 2 * w 2 = 0) (k i : Fin 3) :
    let a := Gvec v
    let a' : Coordinates 2 := fun j =>
      4 * v j ^ 3 * w j + 2 * v (cyc j) ^ 3 * w j + 6 * v j * v (cyc j) ^ 2 * w (cyc j)
    let cross (u₁ u₂ : Coordinates 2) : Coordinates 2 :=
      ![u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1, u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2, u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0]
    cross a a' k * v i ^ 2 = -2 * a k ^ 2 * cross v w i := by
  intro a a' cross
  have hbase : ∀ (x0 x1 x2 u0 u1 u2 : ℂ),
      x0 ^ 3 + x1 ^ 3 + x2 ^ 3 = 0 → x0 ^ 2 * u0 + x1 ^ 2 * u1 + x2 ^ 2 * u2 = 0 →
      let b0 := x0 * (x0 ^ 3 + 2 * x1 ^ 3)
      let b1 := x1 * (x1 ^ 3 + 2 * x2 ^ 3)
      let b2 := x2 * (x2 ^ 3 + 2 * x0 ^ 3)
      let b1' := 4 * x1 ^ 3 * u1 + 2 * x2 ^ 3 * u1 + 6 * x1 * x2 ^ 2 * u2
      let b2' := 4 * x2 ^ 3 * u2 + 2 * x0 ^ 3 * u2 + 6 * x2 * x0 ^ 2 * u0
      (b1 * b2' - b2 * b1') * x0 ^ 2 = -2 * b0 ^ 2 * (x1 * u2 - x2 * u1) := by
    intro x0 x1 x2 u0 u1 u2 h3 h2 b0 b1 b2 b1' b2'
    linear_combination
      2 * x0 ^ 2 * (-u1 * x0 ^ 3 * x2 - 7 * u1 * x1 ^ 3 * x2 - u1 * x2 ^ 4 +
        u2 * x0 ^ 3 * x1 + 4 * u2 * x1 ^ 4 - 5 * u2 * x1 * x2 ^ 3) * h3 +
      6 * x0 ^ 2 * x1 * x2 * (x1 ^ 3 + 2 * x2 ^ 3) * h2
  have hcross_prop : ∀ p q : Fin 3, cross v w p * v q ^ 2 = cross v w q * v p ^ 2 := by
    intro p q
    fin_cases p <;> fin_cases q <;> dsimp [cross]
    · linear_combination w 2 * hv - v 2 * hw
    · linear_combination -w 1 * hv + v 1 * hw
    · linear_combination -w 2 * hv + v 2 * hw
    · linear_combination w 0 * hv - v 0 * hw
    · linear_combination w 1 * hv - v 1 * hw
    · linear_combination -w 0 * hv + v 0 * hw
  have hk_diag : ∀ m : Fin 3, cross a a' m * v m ^ 2 = -2 * a m ^ 2 * cross v w m := by
    intro m
    fin_cases m
    · simpa [a, a', cross, Gvec_apply, cyc] using hbase (v 0) (v 1) (v 2) (w 0) (w 1) (w 2) hv hw
    · have := hbase (v 1) (v 2) (v 0) (w 1) (w 2) (w 0) (by linear_combination hv) (by linear_combination hw)
      simpa [a, a', cross, Gvec_apply, cyc] using this
    · have := hbase (v 2) (v 0) (v 1) (w 2) (w 0) (w 1) (by linear_combination hv) (by linear_combination hw)
      simpa [a, a', cross, Gvec_apply, cyc] using this
  by_cases hvk : v k ≠ 0
  · have hvk2 : v k ^ 2 ≠ 0 := pow_ne_zero 2 hvk
    apply mul_right_cancel₀ hvk2
    calc cross a a' k * v i ^ 2 * v k ^ 2
        = (cross a a' k * v k ^ 2) * v i ^ 2 := by ring
      _ = (-2 * a k ^ 2 * cross v w k) * v i ^ 2 := by rw [hk_diag k]
      _ = -2 * a k ^ 2 * (cross v w k * v i ^ 2) := by ring
      _ = -2 * a k ^ 2 * (cross v w i * v k ^ 2) := by rw [hcross_prop k i]
      _ = -2 * a k ^ 2 * cross v w i * v k ^ 2 := by ring
  · push Not at hvk
    have hak : a k = 0 := by simp [a, Gvec_apply, hvk]
    rw [hak]
    have hcaa : cross a a' k = 0 := by
      have hzero : ∀ (x1 x2 u1 u2 : ℂ),
          x1 ^ 3 + x2 ^ 3 = 0 → x1 ^ 2 * u1 + x2 ^ 2 * u2 = 0 →
          let b1 := x1 * (x1 ^ 3 + 2 * x2 ^ 3)
          let b2 := x2 * x2 ^ 3
          let b1' := 4 * x1 ^ 3 * u1 + 2 * x2 ^ 3 * u1 + 6 * x1 * x2 ^ 2 * u2
          let b2' := 4 * x2 ^ 3 * u2
          b1 * b2' - b2 * b1' = 0 := by
        intro x1 x2 u1 u2 h3 h2 b1 b2 b1' b2'
        linear_combination (4 * x1 * x2 ^ 3 * u2 - 2 * x2 ^ 4 * u1) * h3 + (-2 * x1 * x2 ^ 4) * h2
      fin_cases k
      · have hv0 : v 0 = 0 := hvk
        have hv' : v 1 ^ 3 + v 2 ^ 3 = 0 := by rw [hv0] at hv; simpa using hv
        have hw' : v 1 ^ 2 * w 1 + v 2 ^ 2 * w 2 = 0 := by rw [hv0] at hw; simpa using hw
        simpa [a, a', cross, Gvec_apply, cyc, hv0] using hzero (v 1) (v 2) (w 1) (w 2) hv' hw'
      · have hv1 : v 1 = 0 := hvk
        have hv' : v 2 ^ 3 + v 0 ^ 3 = 0 := by rw [hv1] at hv; linear_combination hv
        have hw' : v 2 ^ 2 * w 2 + v 0 ^ 2 * w 0 = 0 := by rw [hv1] at hw; linear_combination hw
        simpa [a, a', cross, Gvec_apply, cyc, hv1] using hzero (v 2) (v 0) (w 2) (w 0) hv' hw'
      · have hv2 : v 2 = 0 := hvk
        have hv' : v 0 ^ 3 + v 1 ^ 3 = 0 := by rw [hv2] at hv; simpa using hv
        have hw' : v 0 ^ 2 * w 0 + v 1 ^ 2 * w 1 = 0 := by rw [hv2] at hw; simpa using hw
        simpa [a, a', cross, Gvec_apply, cyc, hv2] using hzero (v 0) (v 1) (w 0) (w 1) hv' hw'
    simp [hcaa]

/-- Standalone permutation cross-product helper (avoids unfolding chart data). -/
lemma perm_cross_tangent_ne (s : Equiv.Perm (Fin 3)) (x₀ y₀ b' : ℂ) :
    let v : Coordinates 2 := fun k => ![x₀, y₀, 1] (s.symm k)
    let w : Coordinates 2 := fun k => ![1, b', 0] (s.symm k)
    ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0] (s 1) ≠ 0 := by
  intro v w
  have hsq : (![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0] (s 1)) ^ 2 = 1 := by
    have hs0 : s.symm (s 0) = 0 := s.symm_apply_apply 0
    have hs1 : s.symm (s 1) = 1 := s.symm_apply_apply 1
    have hs2 : s.symm (s 2) = 2 := s.symm_apply_apply 2
    have h01 : s 0 ≠ s 1 := fun h => by have := s.injective h; omega
    have h02 : s 0 ≠ s 2 := fun h => by have := s.injective h; omega
    have h12 : s 1 ≠ s 2 := fun h => by have := s.injective h; omega
    generalize ha : s 0 = a at h01 h02 hs0
    generalize hb : s 1 = b at h01 h12 hs1
    generalize hc : s 2 = c at h02 h12 hs2
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [v, w]
  intro h0; rw [h0] at hsq; norm_num at hsq

lemma perm_cross_minor_ne (s : Equiv.Perm (Fin 3)) (a a' : Coordinates 2)
    (h : ![a 1 * a' 2 - a 2 * a' 1, a 2 * a' 0 - a 0 * a' 2, a 0 * a' 1 - a 1 * a' 0] (s 1) ≠ 0) :
    a' (s 0) * a (s 2) - a (s 0) * a' (s 2) ≠ 0 := by
  have h01 : s 0 ≠ s 1 := fun h1 => by have := s.injective h1; omega
  have h02 : s 0 ≠ s 2 := fun h1 => by have := s.injective h1; omega
  have h12 : s 1 ≠ s 2 := fun h1 => by have := s.injective h1; omega
  generalize s 0 = i at h01 h02 ⊢
  generalize s 1 = j at h01 h12 h
  generalize s 2 = k at h02 h12 ⊢
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all only [ne_eq, not_true_eq_false]
  all_goals (intro h0; dsimp at h h0; first | exact h (by linear_combination h0) | exact h (by linear_combination -h0))

lemma exists_perm_fermat (p : fermatCurve) :
    ∃ σ : Equiv.Perm (Fin 3), p.1.rep (σ 1) ≠ 0 ∧ p.1.rep (σ 2) ≠ 0 := by
  by_cases h12 : p.1.rep 1 ≠ 0 ∧ p.1.rep 2 ≠ 0
  · exact ⟨1, h12⟩
  · by_cases h02 : p.1.rep 0 ≠ 0 ∧ p.1.rep 2 ≠ 0
    · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
      · simpa using h02.1
      · have hsw : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
        rw [hsw]; exact h02.2
    · by_cases h01 : p.1.rep 0 ≠ 0 ∧ p.1.rep 1 ≠ 0
      · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
        · have hsw : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          rw [hsw]; exact h01.2
        · simpa using h01.1
      · exfalso
        have hp : p.1.rep 0 ^ 3 + p.1.rep 1 ^ 3 + p.1.rep 2 ^ 3 = 0 := p.2
        by_cases h0 : p.1.rep 0 = 0
        · by_cases h1 : p.1.rep 1 = 0
          · have h2 : p.1.rep 2 = 0 := by
              have : p.1.rep 2 ^ 3 = 0 := by rw [h0, h1] at hp; simpa using hp
              exact pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this
            exact p.1.rep_nonzero (by ext i; fin_cases i <;> simp [h0, h1, h2])
          · have h2 : p.1.rep 2 = 0 := by tauto
            have : p.1.rep 1 ^ 3 = 0 := by rw [h0, h2] at hp; simpa using hp
            exact h1 (pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this)
        · have h1 : p.1.rep 1 = 0 := by tauto
          have h2 : p.1.rep 2 = 0 := by tauto
          have : p.1.rep 0 ^ 3 = 0 := by rw [h1, h2] at hp; simpa using hp
          exact h0 (pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this)

structure FermatChartData (p : fermatCurve) where
  σ : Equiv.Perm (Fin 3)
  h1 : p.1.rep (σ 1) ≠ 0
  h2 : p.1.rep (σ 2) ≠ 0
  δ : ℝ
  hδ : 0 < δ
  hslit : ∀ t ∈ Metric.ball (0 : ℂ) δ,
    let x₀ := p.1.rep (σ 0) / p.1.rep (σ 2)
    let y₀ := p.1.rep (σ 1) / p.1.rep (σ 2)
    ‖(1 - ((x₀ + t) ^ 3 - x₀ ^ 3) / y₀ ^ 3) - 1‖ < 1 / 2
  hnear : ∀ t ∈ Metric.ball (0 : ℂ) δ,
    let x₀ := p.1.rep (σ 0) / p.1.rep (σ 2)
    let y₀ := p.1.rep (σ 1) / p.1.rep (σ 2)
    ‖y₀ * cbrt (1 - ((x₀ + t) ^ 3 - x₀ ^ 3) / y₀ ^ 3) - y₀‖ < ‖y₀‖ / 4

noncomputable def mkFermatChartData (p : fermatCurve) : FermatChartData p := by
  let σ := (exists_perm_fermat p).choose
  have h12 := (exists_perm_fermat p).choose_spec
  let x₀ := p.1.rep (σ 0) / p.1.rep (σ 2)
  let y₀ := p.1.rep (σ 1) / p.1.rep (σ 2)
  have hy₀ : y₀ ≠ 0 := div_ne_zero h12.1 h12.2
  let u : ℂ → ℂ := fun t => 1 - ((x₀ + t) ^ 3 - x₀ ^ 3) / y₀ ^ 3
  let β : ℂ → ℂ := fun t => y₀ * cbrt (u t)
  have hu0 : u 0 = 1 := by simp [u]
  have hβ0 : β 0 = y₀ := by simp [β, hu0, cbrt_one]
  have hcu : ContinuousAt u 0 := by unfold u; fun_prop
  have hcβ : ContinuousAt β 0 := by
    refine continuousAt_const.mul ?_
    have hc : ContinuousAt cbrt (u 0) := by
      rw [hu0]; exact continuousOn_cbrt.continuousAt (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
    exact hc.comp hcu
  have hev1 : ∀ᶠ t in nhds (0 : ℂ), ‖u t - 1‖ < 1 / 2 := by
    have h : ContinuousAt (fun t => ‖u t - 1‖) 0 := (hcu.sub continuousAt_const).norm
    exact h.eventually (gt_mem_nhds (by simp [hu0]))
  have hev2 : ∀ᶠ t in nhds (0 : ℂ), ‖β t - y₀‖ < ‖y₀‖ / 4 := by
    have h : ContinuousAt (fun t => ‖β t - y₀‖) 0 := (hcβ.sub continuousAt_const).norm
    exact h.eventually (gt_mem_nhds (by simp [hβ0, norm_pos_iff.mpr hy₀]))
  have hev := hev1.and hev2
  rw [Metric.eventually_nhds_iff] at hev
  exact {
    σ := σ
    h1 := h12.1
    h2 := h12.2
    δ := hev.choose
    hδ := hev.choose_spec.1
    hslit := fun t ht => (hev.choose_spec.2 (by simpa [Metric.mem_ball] using ht)).1
    hnear := fun t ht => (hev.choose_spec.2 (by simpa [Metric.mem_ball] using ht)).2
  }

noncomputable def FermatChartData.x₀ {p : fermatCurve} (d : FermatChartData p) : ℂ :=
  p.1.rep (d.σ 0) / p.1.rep (d.σ 2)

noncomputable def FermatChartData.y₀ {p : fermatCurve} (d : FermatChartData p) : ℂ :=
  p.1.rep (d.σ 1) / p.1.rep (d.σ 2)

lemma FermatChartData.y₀_ne_zero {p : fermatCurve} (d : FermatChartData p) : d.y₀ ≠ 0 :=
  div_ne_zero d.h1 d.h2

lemma FermatChartData.cub_eq {p : fermatCurve} (d : FermatChartData p) :
    d.x₀ ^ 3 + d.y₀ ^ 3 + 1 = 0 := by
  have hp : p.1.rep 0 ^ 3 + p.1.rep 1 ^ 3 + p.1.rep 2 ^ 3 = 0 := p.2
  have hsum : ∑ k : Fin 3, p.1.rep (d.σ k) ^ 3 = 0 := by
    rw [Equiv.sum_comp d.σ (fun k => p.1.rep k ^ 3)]
    simpa [Fin.sum_univ_three] using hp
  rw [Fin.sum_univ_three] at hsum
  simp only [FermatChartData.x₀, FermatChartData.y₀]
  field_simp [d.h2]
  linear_combination hsum

noncomputable def FermatChartData.u {p : fermatCurve} (d : FermatChartData p) (t : ℂ) : ℂ :=
  1 - ((d.x₀ + t) ^ 3 - d.x₀ ^ 3) / d.y₀ ^ 3

noncomputable def FermatChartData.β {p : fermatCurve} (d : FermatChartData p) (t : ℂ) : ℂ :=
  d.y₀ * cbrt (d.u t)

noncomputable def FermatChartData.γ {p : fermatCurve} (d : FermatChartData p) (t : ℂ) : Coordinates 2 :=
  fun k => ![d.x₀ + t, d.β t, 1] (d.σ.symm k)

lemma FermatChartData.u_mem_slitPlane {p : fermatCurve} (d : FermatChartData p)
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) d.δ) : d.u t ∈ Complex.slitPlane := by
  have h := d.hslit t ht
  have hlt : ‖d.u t - 1‖ < 1 := lt_trans h (by norm_num)
  simpa [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one hlt

lemma FermatChartData.β_near {p : fermatCurve} (d : FermatChartData p)
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) d.δ) : ‖d.β t - d.y₀‖ < ‖d.y₀‖ / 4 :=
  d.hnear t ht

lemma FermatChartData.γ_cub {p : fermatCurve} (d : FermatChartData p)
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) d.δ) :
    d.γ t 0 ^ 3 + d.γ t 1 ^ 3 + d.γ t 2 ^ 3 = 0 := by
  have hsum : ∑ k : Fin 3, d.γ t k ^ 3 = ∑ k : Fin 3, ![d.x₀ + t, d.β t, 1] k ^ 3 := by
    simpa [FermatChartData.γ] using Equiv.sum_comp d.σ.symm (fun k => ![d.x₀ + t, d.β t, 1] k ^ 3)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
  rw [hsum]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, FermatChartData.β, mul_pow]
  have hu_ne : d.u t ≠ 0 := Complex.slitPlane_ne_zero (d.u_mem_slitPlane ht)
  rw [cbrt_pow_three hu_ne]
  simp only [FermatChartData.u]
  have hy3 : d.y₀ ^ 3 ≠ 0 := pow_ne_zero 3 d.y₀_ne_zero
  have hmul : d.y₀ ^ 3 * (1 - ((d.x₀ + t) ^ 3 - d.x₀ ^ 3) / d.y₀ ^ 3) =
      d.y₀ ^ 3 - ((d.x₀ + t) ^ 3 - d.x₀ ^ 3) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hy3]
  rw [hmul]
  linear_combination d.cub_eq

lemma FermatChartData.hasStrictDerivAt_β {p : fermatCurve} (d : FermatChartData p)
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) d.δ) :
    HasStrictDerivAt d.β
      (d.y₀ * ((1 / 3 : ℂ) * (d.u t)⁻¹ * cbrt (d.u t)) * (-3 * (d.x₀ + t) ^ 2 / d.y₀ ^ 3)) t := by
  have hu_deriv : HasStrictDerivAt d.u (-3 * (d.x₀ + t) ^ 2 / d.y₀ ^ 3) t := by
    have h1 : HasStrictDerivAt (fun s : ℂ => d.x₀ + s) 1 t :=
      ((hasStrictDerivAt_const t d.x₀).add (hasStrictDerivAt_id t)).congr_deriv (by ring)
    have h3 : HasStrictDerivAt (fun s : ℂ => (d.x₀ + s) ^ 3) (3 * (d.x₀ + t) ^ 2) t :=
      (h1.pow 3).congr_deriv (by ring)
    have hsub : HasStrictDerivAt (fun s : ℂ => (d.x₀ + s) ^ 3 - d.x₀ ^ 3) (3 * (d.x₀ + t) ^ 2) t :=
      (h3.sub (hasStrictDerivAt_const t (d.x₀ ^ 3))).congr_deriv (by ring)
    have hdiv : HasStrictDerivAt (fun s : ℂ => ((d.x₀ + s) ^ 3 - d.x₀ ^ 3) / d.y₀ ^ 3)
        (3 * (d.x₀ + t) ^ 2 / d.y₀ ^ 3) t := hsub.div_const (d.y₀ ^ 3)
    exact ((hasStrictDerivAt_const t (1 : ℂ)).sub hdiv).congr_deriv (by ring)
  have hc := (hasStrictDerivAt_cbrt (d.u_mem_slitPlane ht)).comp t hu_deriv
  exact (hc.const_mul d.y₀).congr_deriv (by ring)

lemma FermatChartData.hasStrictDerivAt_γ {p : fermatCurve} (d : FermatChartData p)
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) d.δ) :
    let β' := d.y₀ * ((1 / 3 : ℂ) * (d.u t)⁻¹ * cbrt (d.u t)) * (-3 * (d.x₀ + t) ^ 2 / d.y₀ ^ 3)
    HasStrictDerivAt d.γ (fun k => ![1, β', 0] (d.σ.symm k)) t := by
  intro β'
  rw [hasStrictDerivAt_pi]
  intro k
  change HasStrictDerivAt (fun s => ![d.x₀ + s, d.β s, 1] (d.σ.symm k)) (![1, β', 0] (d.σ.symm k)) t
  generalize d.σ.symm k = j
  fin_cases j
  · exact ((hasStrictDerivAt_const t d.x₀).add (hasStrictDerivAt_id t)).congr_deriv (by simp)
  · exact d.hasStrictDerivAt_β ht
  · exact hasStrictDerivAt_const t (1 : ℂ)

lemma FermatChartData.γ_tangent_eq {p : fermatCurve} (d : FermatChartData p)
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) d.δ) :
    let β' := d.y₀ * ((1 / 3 : ℂ) * (d.u t)⁻¹ * cbrt (d.u t)) * (-3 * (d.x₀ + t) ^ 2 / d.y₀ ^ 3)
    let w : Coordinates 2 := fun k => ![1, β', 0] (d.σ.symm k)
    d.γ t 0 ^ 2 * w 0 + d.γ t 1 ^ 2 * w 1 + d.γ t 2 ^ 2 * w 2 = 0 := by
  intro β' w
  have hsum : ∑ k : Fin 3, d.γ t k ^ 2 * w k =
      ∑ k : Fin 3, ![d.x₀ + t, d.β t, 1] k ^ 2 * ![1, β', 0] k := by
    simpa [FermatChartData.γ, w] using
      Equiv.sum_comp d.σ.symm (fun k => ![d.x₀ + t, d.β t, 1] k ^ 2 * ![1, β', 0] k)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
  rw [hsum]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero]
  have hu_ne : d.u t ≠ 0 := Complex.slitPlane_ne_zero (d.u_mem_slitPlane ht)
  have hy3 : d.y₀ ^ 3 ≠ 0 := pow_ne_zero 3 d.y₀_ne_zero
  have hcb3 : cbrt (d.u t) ^ 3 = d.u t := cbrt_pow_three hu_ne
  simp only [FermatChartData.β, β']
  have h1 : (d.y₀ * cbrt (d.u t)) ^ 2 *
      (d.y₀ * ((1 / 3 : ℂ) * (d.u t)⁻¹ * cbrt (d.u t)) * (-3 * (d.x₀ + t) ^ 2 / d.y₀ ^ 3)) =
      -(d.x₀ + t) ^ 2 * (cbrt (d.u t) ^ 3 * (d.u t)⁻¹) * (d.y₀ ^ 3 / d.y₀ ^ 3) := by ring
  rw [h1, hcb3, mul_inv_cancel₀ hu_ne, div_self hy3]
  ring

lemma FermatChartData.insert_remove_γ {p : fermatCurve} (d : FermatChartData p) (t : ℂ) :
    Fin.insertNth (d.σ 2) (1 : ℂ) (Fin.removeNth (d.σ 2) (d.γ t)) = d.γ t := by
  ext k
  by_cases hk : k = d.σ 2
  · subst hk; simp [FermatChartData.γ]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [Fin.removeNth]

noncomputable def FermatChartData.toChart {p : fermatCurve} (d : FermatChartData p) :
    SubmanifoldChart fermatCurve 1 p := by
  let dom : Set (Fin 1 → ℂ) := {z | z 0 ∈ Metric.ball (0 : ℂ) d.δ}
  let φ : (Fin 1 → ℂ) → (Fin 2 → ℂ) := fun z => Fin.removeNth (d.σ 2) (d.γ (z 0))
  have hdom_open : IsOpen dom := Metric.isOpen_ball.preimage (continuous_apply 0)
  have h0_mem : (0 : Fin 1 → ℂ) ∈ dom := by simp [dom, Metric.mem_ball, d.hδ]
  have hφ_diff : DifferentiableOn ℂ φ dom := by
    intro z hz
    have hγ : DifferentiableAt ℂ d.γ (z 0) := (d.hasStrictDerivAt_γ hz).hasDerivAt.differentiableAt
    have h0 : DifferentiableAt ℂ (fun w : Fin 1 → ℂ => w 0) z :=
      differentiableAt_pi.mp differentiableAt_id 0
    have h2 : DifferentiableAt ℂ φ z := by
      refine differentiableAt_pi.mpr fun j => ?_
      have hγj : DifferentiableAt ℂ (fun t => d.γ t ((d.σ 2).succAbove j)) (z 0) :=
        differentiableAt_pi.mp hγ ((d.σ 2).succAbove j)
      exact DifferentiableAt.comp (g := fun t : ℂ => d.γ t ((d.σ 2).succAbove j))
        (f := fun w : Fin 1 → ℂ => w 0) z hγj h0
    exact h2.differentiableWithinAt
  have hne02 : d.σ 0 ≠ d.σ 2 := fun h => by have := d.σ.injective h; omega
  have hne12 : d.σ 1 ≠ d.σ 2 := fun h => by have := d.σ.injective h; omega
  let k₀ : Fin 2 := (Fin.exists_succAbove_eq hne02).choose
  have hk₀ : (d.σ 2).succAbove k₀ = d.σ 0 := (Fin.exists_succAbove_eq hne02).choose_spec
  let k₁ : Fin 2 := (Fin.exists_succAbove_eq hne12).choose
  have hk₁ : (d.σ 2).succAbove k₁ = d.σ 1 := (Fin.exists_succAbove_eq hne12).choose_spec
  have hφ_imm : ∀ z ∈ dom, Function.Injective (fderiv ℂ φ z) := by
    intro z hz
    let proj : (Fin 2 → ℂ) →L[ℂ] (Fin 1 → ℂ) :=
      ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj k₀
    have hcomp : proj ∘ φ = fun w => (fun _ => d.x₀) + w := by
      ext w i
      fin_cases i
      change d.γ (w 0) ((d.σ 2).succAbove k₀) = d.x₀ + w 0
      rw [hk₀]; simp [FermatChartData.γ]
    have hdiff_z : DifferentiableAt ℂ φ z := (hφ_diff z hz).differentiableAt (hdom_open.mem_nhds hz)
    have hfd : proj.comp (fderiv ℂ φ z) = ContinuousLinearMap.id ℂ (Fin 1 → ℂ) := by
      have h1 := HasFDerivAt.comp z proj.hasFDerivAt hdiff_z.hasFDerivAt
      rw [hcomp] at h1
      have h2 : HasFDerivAt (fun w : Fin 1 → ℂ => (fun _ => d.x₀) + w)
          (ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) z := by
        have h := (hasFDerivAt_const (𝕜 := ℂ) (fun _ : Fin 1 => d.x₀) z).add (hasFDerivAt_id (𝕜 := ℂ) z)
        rw [zero_add] at h
        exact h
      exact h1.unique h2
    intro v₁ v₂ hv
    have h3 : (proj.comp (fderiv ℂ φ z)) v₁ = (proj.comp (fderiv ℂ φ z)) v₂ := by
      simp [ContinuousLinearMap.comp_apply, hv]
    simpa [hfd] using h3
  have hmaps : ∀ z ∈ dom, affineEmbed (d.σ 2) (φ z) ∈ fermatCurve := by
    intro z hz
    simp only [affineEmbed, φ, d.insert_remove_γ]
    rw [mem_fermatCurve_mk]
    exact d.γ_cub hz
  have hmap0 : affineEmbed (d.σ 2) (φ 0) = p.1 := by
    simp only [affineEmbed, φ, d.insert_remove_γ]
    conv_rhs => rw [← Projectivization.mk_rep p.1]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (p.1.rep (d.σ 2))⁻¹ (inv_ne_zero d.h2), ?_⟩
    ext k
    simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul, FermatChartData.γ,
      Pi.zero_apply, add_zero, FermatChartData.β, FermatChartData.u, sub_self, zero_div, sub_zero,
      cbrt_one, mul_one]
    have hk : k = d.σ (d.σ.symm k) := (d.σ.apply_symm_apply k).symm
    conv_lhs => rw [hk]
    generalize d.σ.symm k = j
    fin_cases j
    · simp [FermatChartData.x₀, div_eq_inv_mul]
    · simp [FermatChartData.y₀, div_eq_inv_mul]
    · simp [inv_mul_cancel₀ d.h2]
  let tgt : Set fermatCurve :=
    {q | q.1 ∈ affineChartSet 2 (d.σ 2) ∧
      q.1.rep (d.σ 0) / q.1.rep (d.σ 2) - d.x₀ ∈ Metric.ball (0 : ℂ) d.δ ∧
      ‖q.1.rep (d.σ 1) / q.1.rep (d.σ 2) - d.y₀‖ < ‖d.y₀‖ / 4}
  have htgt_open : IsOpen tgt := by
    let Uopen : Set fermatCurve := Subtype.val ⁻¹' affineChartSet 2 (d.σ 2)
    have hUo : IsOpen Uopen := (isOpen_affineChartSet 2 (d.σ 2)).preimage continuous_subtype_val
    have hc_coord : ContinuousOn (fun q : fermatCurve => affineChartCoord (d.σ 2) q.1) Uopen :=
      (continuousOn_affineChartCoord (d.σ 2)).comp continuous_subtype_val.continuousOn (fun _ h => h)
    have hc0 : ContinuousOn (fun q : fermatCurve => affineChartCoord (d.σ 2) q.1 k₀ - d.x₀) Uopen :=
      ((continuous_apply k₀).comp_continuousOn hc_coord).sub continuousOn_const
    have hc1 : ContinuousOn (fun q : fermatCurve => ‖affineChartCoord (d.σ 2) q.1 k₁ - d.y₀‖) Uopen :=
      (((continuous_apply k₁).comp_continuousOn hc_coord).sub continuousOn_const).norm
    have htgt_eq : tgt =
        (Uopen ∩ ((fun q : fermatCurve => affineChartCoord (d.σ 2) q.1 k₀ - d.x₀) ⁻¹' Metric.ball 0 d.δ)) ∩
        (Uopen ∩ ((fun q : fermatCurve => ‖affineChartCoord (d.σ 2) q.1 k₁ - d.y₀‖) ⁻¹' Iio (‖d.y₀‖ / 4))) := by
      ext q
      simp only [tgt, Uopen, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio,
        affineChartCoord, Fin.removeNth, hk₀, hk₁]
      tauto
    rw [htgt_eq]
    exact (hc0.isOpen_inter_preimage hUo Metric.isOpen_ball).inter
      (hc1.isOpen_inter_preimage hUo isOpen_Iio)
  let toFun : dom → tgt := fun z =>
    ⟨⟨affineEmbed (d.σ 2) (φ z.1), hmaps z.1 z.2⟩, by
      have hz0 : z.1 0 ∈ Metric.ball (0 : ℂ) d.δ := z.2
      refine ⟨affineEmbed_mem_affineChartSet (d.σ 2) (φ z.1), ?_, ?_⟩
      · have hdiv := rep_div_eq (d.σ 2) (d.σ 0) (d.γ (z.1 0)) (by
          intro h0; have := congrFun h0 (d.σ 2); simp [FermatChartData.γ] at this)
        simp only [affineEmbed, φ, d.insert_remove_γ]; rw [hdiv]
        simpa [FermatChartData.γ] using hz0
      · have hdiv := rep_div_eq (d.σ 2) (d.σ 1) (d.γ (z.1 0)) (by
          intro h0; have := congrFun h0 (d.σ 2); simp [FermatChartData.γ] at this)
        simp only [affineEmbed, φ, d.insert_remove_γ]; rw [hdiv]
        simpa [FermatChartData.γ] using d.β_near hz0⟩
  let invFun : tgt → dom := fun q =>
    ⟨fun _ => q.1.1.rep (d.σ 0) / q.1.1.rep (d.σ 2) - d.x₀, q.2.2.1⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro z
    apply Subtype.ext; ext i; fin_cases i
    simp only [invFun, toFun, affineEmbed, φ, d.insert_remove_γ]
    rw [rep_div_eq]; simp [FermatChartData.γ]
  have hright : Function.RightInverse invFun toFun := by
    intro q
    apply Subtype.ext; apply Subtype.ext
    simp only [toFun, invFun, affineEmbed, φ, d.insert_remove_γ]
    let t := q.1.1.rep (d.σ 0) / q.1.1.rep (d.σ 2) - d.x₀
    let y := q.1.1.rep (d.σ 1) / q.1.1.rep (d.σ 2)
    have hq2 : q.1.1.rep (d.σ 2) ≠ 0 := q.2.1
    have hqEc : q.1.1.rep 0 ^ 3 + q.1.1.rep 1 ^ 3 + q.1.1.rep 2 ^ 3 = 0 := q.1.2
    have hsum : ∑ k : Fin 3, q.1.1.rep (d.σ k) ^ 3 = 0 := by
      rw [Equiv.sum_comp d.σ (fun k => q.1.1.rep k ^ 3)]
      simpa [Fin.sum_univ_three] using hqEc
    rw [Fin.sum_univ_three] at hsum
    have hy_cub : (d.x₀ + t) ^ 3 + y ^ 3 + 1 = 0 := by
      have hx : d.x₀ + t = q.1.1.rep (d.σ 0) / q.1.1.rep (d.σ 2) := by simp [t]
      rw [hx]; simp only [y]; field_simp [hq2]; linear_combination hsum
    have hβ_cub : (d.x₀ + t) ^ 3 + d.β t ^ 3 + 1 = 0 := by
      have hu_ne : d.u t ≠ 0 := Complex.slitPlane_ne_zero (d.u_mem_slitPlane q.2.2.1)
      have hy3 : d.y₀ ^ 3 ≠ 0 := pow_ne_zero 3 d.y₀_ne_zero
      rw [FermatChartData.β, mul_pow, cbrt_pow_three hu_ne, FermatChartData.u]
      have hmul : d.y₀ ^ 3 * (1 - ((d.x₀ + t) ^ 3 - d.x₀ ^ 3) / d.y₀ ^ 3) =
          d.y₀ ^ 3 - ((d.x₀ + t) ^ 3 - d.x₀ ^ 3) := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hy3]
      rw [hmul]; linear_combination d.cub_eq
    have hy_eq : d.β t = y :=
      cube_eq_of_near d.y₀_ne_zero (d.β_near q.2.2.1) q.2.2.2 (by linear_combination hβ_cub - hy_cub)
    conv_rhs => rw [← Projectivization.mk_rep q.1.1]
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (q.1.1.rep (d.σ 2))⁻¹ (inv_ne_zero hq2), ?_⟩
    ext k
    simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul, FermatChartData.γ]
    have hk : k = d.σ (d.σ.symm k) := (d.σ.apply_symm_apply k).symm
    conv_lhs => rw [hk]
    generalize d.σ.symm k = j
    fin_cases j
    · change (q.1.1.rep (d.σ 2))⁻¹ * q.1.1.rep (d.σ 0) = d.x₀ + t
      simp [t, div_eq_inv_mul]
    · change (q.1.1.rep (d.σ 2))⁻¹ * q.1.1.rep (d.σ 1) = d.β t
      rw [hy_eq]; simp [y, div_eq_inv_mul]
    · simp [inv_mul_cancel₀ hq2]
  have hcont_to : Continuous toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_affineEmbed (d.σ 2)).comp (hφ_diff.continuousOn.comp_continuous continuous_subtype_val (fun z => z.2))
  have hcont_inv : Continuous invFun := by
    refine Continuous.subtype_mk (continuous_pi fun _ => ?_) _
    have hc : Continuous (fun q : tgt => affineChartCoord (d.σ 2) q.1.1 k₀ - d.x₀) := by
      have hc1 : ContinuousOn (fun p : ProjectiveSpace 2 => affineChartCoord (d.σ 2) p k₀ - d.x₀)
          (affineChartSet 2 (d.σ 2)) :=
        ((continuous_apply k₀).comp_continuousOn (continuousOn_affineChartCoord (d.σ 2))).sub continuousOn_const
      exact hc1.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) (fun q => q.2.1)
    simpa [affineChartCoord, Fin.removeNth, hk₀] using hc
  exact {
    idx := d.σ 2
    domain := dom
    isOpen_domain := hdom_open
    zero_mem := h0_mem
    φ := φ
    differentiableOn := hφ_diff
    immersion := hφ_imm
    mapsTo := hmaps
    map_zero := hmap0
    target := tgt
    isOpen_target := htgt_open
    toHomeomorph := {
      toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv
    }
    toHomeomorph_apply := fun _ => rfl
  }

lemma gE_localBiholo_data (p : fermatCurve) :
    let d₁ := mkFermatChartData p
    let d₂ := mkFermatChartData (gE_restr p)
    ∃ (U₁ V₁ : Set ℂ) (h hInv : ℂ → ℂ) (hU₁_sub : U₁ ⊆ Metric.ball (0 : ℂ) d₁.δ),
      IsOpen U₁ ∧ (0 : ℂ) ∈ U₁ ∧
      IsOpen V₁ ∧ (0 : ℂ) ∈ V₁ ∧ V₁ ⊆ Metric.ball (0 : ℂ) d₂.δ ∧
      DifferentiableOn ℂ h U₁ ∧ DifferentiableOn ℂ hInv V₁ ∧
      MapsTo h U₁ V₁ ∧ MapsTo hInv V₁ U₁ ∧
      LeftInvOn hInv h U₁ ∧ RightInvOn hInv h V₁ ∧
      ∀ t (ht : t ∈ U₁),
        (gE_restr ⟨affineEmbed (d₁.σ 2) (Fin.removeNth (d₁.σ 2) (d₁.γ t)),
          d₁.toChart.mapsTo (fun _ => t) (hU₁_sub ht)⟩).1 =
          affineEmbed (d₂.σ 2) (Fin.removeNth (d₂.σ 2) (d₂.γ (h t))) := by
  intro d₁ d₂
  let Gγ : ℂ → Coordinates 2 := fun t => Gvec (d₁.γ t)
  let h : ℂ → ℂ := fun t => Gγ t (d₂.σ 0) / Gγ t (d₂.σ 2) - d₂.x₀
  have hγ0_ne : d₁.γ 0 ≠ 0 := by
    intro h0; have := congrFun h0 (d₁.σ 2); simp [FermatChartData.γ] at this
  have hGγ0_eq : Projectivization.mk ℂ (Gγ 0) (Gvec_ne_zero hγ0_ne) = (gE_restr p).1 := by
    have hp0 : Projectivization.mk ℂ (d₁.γ 0) hγ0_ne = p.1 := by
      simpa [FermatChartData.toChart, affineEmbed, d₁.insert_remove_γ] using d₁.toChart.map_zero
    change Projectivization.mk ℂ (Gvec (d₁.γ 0)) _ = gE p.1
    rw [← hp0, gE_mk]
  obtain ⟨c_sc, hc_sc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp
    (hGγ0_eq.trans (Projectivization.mk_rep (gE_restr p).1).symm)
  have hGγ0_2 : Gγ 0 (d₂.σ 2) ≠ 0 := by
    rw [← hc_sc, Pi.smul_apply, Units.smul_def, smul_eq_mul]
    exact mul_ne_zero c_sc.ne_zero d₂.h2
  have hGγ0_1 : Gγ 0 (d₂.σ 1) ≠ 0 := by
    rw [← hc_sc, Pi.smul_apply, Units.smul_def, smul_eq_mul]
    exact mul_ne_zero c_sc.ne_zero d₂.h1
  have hh0 : h 0 = 0 := by
    simp only [h, ← hc_sc, Pi.smul_apply, Units.smul_def, smul_eq_mul,
      mul_div_mul_left _ _ c_sc.ne_zero, FermatChartData.x₀, sub_self]
  have hGγ0_y : Gγ 0 (d₂.σ 1) / Gγ 0 (d₂.σ 2) = d₂.y₀ := by
    simp only [← hc_sc, Pi.smul_apply, Units.smul_def, smul_eq_mul,
      mul_div_mul_left _ _ c_sc.ne_zero, FermatChartData.y₀]
  let β' : ℂ → ℂ := fun t =>
    d₁.y₀ * ((1 / 3 : ℂ) * (d₁.u t)⁻¹ * cbrt (d₁.u t)) * (-3 * (d₁.x₀ + t) ^ 2 / d₁.y₀ ^ 3)
  let γ' : ℂ → Coordinates 2 := fun t k => ![1, β' t, 0] (d₁.σ.symm k)
  let Gγ' : ℂ → Coordinates 2 := fun t j =>
    4 * d₁.γ t j ^ 3 * γ' t j + 2 * d₁.γ t (cyc j) ^ 3 * γ' t j +
      6 * d₁.γ t j * d₁.γ t (cyc j) ^ 2 * γ' t (cyc j)
  let h' : ℂ → ℂ := fun t =>
    (Gγ' t (d₂.σ 0) * Gγ t (d₂.σ 2) - Gγ t (d₂.σ 0) * Gγ' t (d₂.σ 2)) / Gγ t (d₂.σ 2) ^ 2
  have hGγ_deriv : ∀ t ∈ Metric.ball (0 : ℂ) d₁.δ, HasStrictDerivAt Gγ (Gγ' t) t := by
    intro t ht
    rw [hasStrictDerivAt_pi]
    intro j
    have hγj := (hasStrictDerivAt_pi.mp (d₁.hasStrictDerivAt_γ ht)) j
    have hγc := (hasStrictDerivAt_pi.mp (d₁.hasStrictDerivAt_γ ht)) (cyc j)
    have h1 : HasStrictDerivAt (fun s => d₁.γ s j ^ 3 + 2 * d₁.γ s (cyc j) ^ 3)
        (3 * d₁.γ t j ^ 2 * γ' t j + 2 * (3 * d₁.γ t (cyc j) ^ 2 * γ' t (cyc j))) t := by
      have hp1 : HasStrictDerivAt (fun s => d₁.γ s j ^ 3) (3 * d₁.γ t j ^ 2 * γ' t j) t :=
        (hγj.pow 3).congr_deriv (by ring)
      have hp2 : HasStrictDerivAt (fun s => 2 * d₁.γ s (cyc j) ^ 3)
          (2 * (3 * d₁.γ t (cyc j) ^ 2 * γ' t (cyc j))) t :=
        ((hγc.pow 3).const_mul (2 : ℂ)).congr_deriv (by ring)
      exact hp1.add hp2
    have hmul : HasStrictDerivAt (fun s => d₁.γ s j * (d₁.γ s j ^ 3 + 2 * d₁.γ s (cyc j) ^ 3)) (Gγ' t j) t :=
      (hγj.mul h1).congr_deriv (by dsimp only [Gγ']; ring)
    have heq : (fun s => Gγ s j) = fun s => d₁.γ s j * (d₁.γ s j ^ 3 + 2 * d₁.γ s (cyc j) ^ 3) := by
      ext s; exact Gvec_apply (d₁.γ s) j
    rw [heq]; exact hmul
  have hh_deriv : ∀ t ∈ Metric.ball (0 : ℂ) d₁.δ, Gγ t (d₂.σ 2) ≠ 0 →
      HasStrictDerivAt h (h' t) t := by
    intro t ht hne2
    have h0 := (hasStrictDerivAt_pi.mp (hGγ_deriv t ht)) (d₂.σ 0)
    have h2 := (hasStrictDerivAt_pi.mp (hGγ_deriv t ht)) (d₂.σ 2)
    exact ((h0.div h2 hne2).sub (hasStrictDerivAt_const t d₂.x₀)).congr_deriv (by simp [h'])
  have hh'0_ne : h' 0 ≠ 0 := by
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) d₁.δ := Metric.mem_ball_self d₁.hδ
    have hcross := G_tangent_cross (d₁.γ 0) (γ' 0) (d₁.γ_cub h0mem) (d₁.γ_tangent_eq h0mem) (d₂.σ 1) (d₁.σ 1)
    dsimp only at hcross
    have hγ0_simp : d₁.γ 0 = fun k => ![d₁.x₀, d₁.y₀, 1] (d₁.σ.symm k) := by
      ext k
      change ![d₁.x₀ + 0, d₁.y₀ * cbrt (1 - ((d₁.x₀ + 0) ^ 3 - d₁.x₀ ^ 3) / d₁.y₀ ^ 3), 1] (d₁.σ.symm k) = _
      have hvec : (![d₁.x₀ + 0, d₁.y₀ * cbrt (1 - ((d₁.x₀ + 0) ^ 3 - d₁.x₀ ^ 3) / d₁.y₀ ^ 3), 1] : Fin 3 → ℂ) =
          ![d₁.x₀, d₁.y₀, 1] := by
        ext j; fin_cases j <;> simp [cbrt_one]
      rw [hvec]
    have hcvw_ne : ![d₁.γ 0 1 * γ' 0 2 - d₁.γ 0 2 * γ' 0 1,
        d₁.γ 0 2 * γ' 0 0 - d₁.γ 0 0 * γ' 0 2,
        d₁.γ 0 0 * γ' 0 1 - d₁.γ 0 1 * γ' 0 0] (d₁.σ 1) ≠ 0 := by
      rw [hγ0_simp]; exact perm_cross_tangent_ne d₁.σ d₁.x₀ d₁.y₀ (β' 0)
    have hcaa_ne : ![Gγ 0 1 * Gγ' 0 2 - Gγ 0 2 * Gγ' 0 1,
        Gγ 0 2 * Gγ' 0 0 - Gγ 0 0 * Gγ' 0 2,
        Gγ 0 0 * Gγ' 0 1 - Gγ 0 1 * Gγ' 0 0] (d₂.σ 1) ≠ 0 := by
      intro h0
      change ![Gγ 0 1 * Gγ' 0 2 - Gγ 0 2 * Gγ' 0 1,
        Gγ 0 2 * Gγ' 0 0 - Gγ 0 0 * Gγ' 0 2,
        Gγ 0 0 * Gγ' 0 1 - Gγ 0 1 * Gγ' 0 0] (d₂.σ 1) * d₁.γ 0 (d₁.σ 1) ^ 2 =
        -2 * Gγ 0 (d₂.σ 1) ^ 2 *
        ![d₁.γ 0 1 * γ' 0 2 - d₁.γ 0 2 * γ' 0 1,
          d₁.γ 0 2 * γ' 0 0 - d₁.γ 0 0 * γ' 0 2,
          d₁.γ 0 0 * γ' 0 1 - d₁.γ 0 1 * γ' 0 0] (d₁.σ 1) at hcross
      rw [h0, zero_mul] at hcross
      have hrhs : -2 * Gγ 0 (d₂.σ 1) ^ 2 *
          ![d₁.γ 0 1 * γ' 0 2 - d₁.γ 0 2 * γ' 0 1,
            d₁.γ 0 2 * γ' 0 0 - d₁.γ 0 0 * γ' 0 2,
            d₁.γ 0 0 * γ' 0 1 - d₁.γ 0 1 * γ' 0 0] (d₁.σ 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hGγ0_1)) hcvw_ne
      exact hrhs hcross.symm
    exact div_ne_zero (perm_cross_minor_ne d₂.σ (Gγ 0) (Gγ' 0) hcaa_ne) (pow_ne_zero 2 hGγ0_2)
  have hcont_Gγ : ContinuousAt Gγ 0 := (hGγ_deriv 0 (Metric.mem_ball_self d₁.hδ)).hasDerivAt.continuousAt
  have hcont_h : ContinuousAt h 0 := (hh_deriv 0 (Metric.mem_ball_self d₁.hδ) hGγ0_2).hasDerivAt.continuousAt
  have hcont_h' : ContinuousAt h' 0 := by
    have hcu : ContinuousAt d₁.u 0 := by unfold FermatChartData.u; fun_prop
    have hc_cbrt : ContinuousAt (fun t => cbrt (d₁.u t)) 0 := by
      have hc : ContinuousAt cbrt (d₁.u 0) := by
        simpa [FermatChartData.u] using continuousOn_cbrt.continuousAt (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
      exact hc.comp hcu
    have hc_β' : ContinuousAt β' 0 := by
      unfold β'
      refine ContinuousAt.mul (continuousAt_const.mul ((continuousAt_const.mul (hcu.inv₀ (by simp [FermatChartData.u]))).mul hc_cbrt)) ?_
      fun_prop
    have hc_γ : ContinuousAt d₁.γ 0 := (d₁.hasStrictDerivAt_γ (Metric.mem_ball_self d₁.hδ)).hasDerivAt.continuousAt
    have hc_γ' : ContinuousAt γ' 0 := by
      rw [continuousAt_pi]; intro k
      change ContinuousAt (fun t => ![1, β' t, 0] (d₁.σ.symm k)) 0
      generalize d₁.σ.symm k = j
      fin_cases j
      · exact continuousAt_const
      · exact hc_β'
      · exact continuousAt_const
    have hc_Gγ' : ContinuousAt Gγ' 0 := by
      rw [continuousAt_pi]; intro j
      have h1 := (continuousAt_pi.mp hc_γ) j
      have h2 := (continuousAt_pi.mp hc_γ) (cyc j)
      have h3 := (continuousAt_pi.mp hc_γ') j
      have h4 := (continuousAt_pi.mp hc_γ') (cyc j)
      exact (((continuousAt_const.mul (h1.pow 3)).mul h3).add ((continuousAt_const.mul (h2.pow 3)).mul h3)).add
        (((continuousAt_const.mul h1).mul (h2.pow 2)).mul h4)
    have h1 := (continuousAt_pi.mp hc_Gγ') (d₂.σ 0)
    have h2 := (continuousAt_pi.mp hcont_Gγ) (d₂.σ 2)
    have h3 := (continuousAt_pi.mp hcont_Gγ) (d₂.σ 0)
    have h4 := (continuousAt_pi.mp hc_Gγ') (d₂.σ 2)
    exact ((h1.mul h2).sub (h3.mul h4)).div (h2.pow 2) (pow_ne_zero 2 hGγ0_2)
  have hev_all : ∀ᶠ t in nhds (0 : ℂ),
      t ∈ Metric.ball (0 : ℂ) d₁.δ ∧
      Gγ t (d₂.σ 2) ≠ 0 ∧
      h t ∈ Metric.ball (0 : ℂ) d₂.δ ∧
      ‖Gγ t (d₂.σ 1) / Gγ t (d₂.σ 2) - d₂.y₀‖ < ‖d₂.y₀‖ / 4 ∧
      h' t ≠ 0 := by
    have e1 : ∀ᶠ t in nhds (0 : ℂ), t ∈ Metric.ball (0 : ℂ) d₁.δ :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self d₁.hδ)
    have e2 : ∀ᶠ t in nhds (0 : ℂ), Gγ t (d₂.σ 2) ≠ 0 :=
      ((continuousAt_pi.mp hcont_Gγ) (d₂.σ 2)).eventually_ne hGγ0_2
    have e3 : ∀ᶠ t in nhds (0 : ℂ), h t ∈ Metric.ball (0 : ℂ) d₂.δ :=
      hcont_h.eventually (Metric.isOpen_ball.mem_nhds (by rw [hh0]; exact Metric.mem_ball_self d₂.hδ))
    have e4 : ∀ᶠ t in nhds (0 : ℂ), ‖Gγ t (d₂.σ 1) / Gγ t (d₂.σ 2) - d₂.y₀‖ < ‖d₂.y₀‖ / 4 := by
      have hc : ContinuousAt (fun t => ‖Gγ t (d₂.σ 1) / Gγ t (d₂.σ 2) - d₂.y₀‖) 0 :=
        ((((continuousAt_pi.mp hcont_Gγ) (d₂.σ 1)).div ((continuousAt_pi.mp hcont_Gγ) (d₂.σ 2)) hGγ0_2).sub
          continuousAt_const).norm
      exact hc.eventually (gt_mem_nhds (by simp [hGγ0_y, norm_pos_iff.mpr d₂.y₀_ne_zero]))
    have e5 : ∀ᶠ t in nhds (0 : ℂ), h' t ≠ 0 := hcont_h'.eventually_ne hh'0_ne
    exact e1.and (e2.and (e3.and (e4.and e5)))
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨ε, hε, hε_prop⟩ := hev_all
  have hh0_deriv : HasStrictDerivAt h (h' 0) 0 := hh_deriv 0 (Metric.mem_ball_self d₁.hδ) hGγ0_2
  let f'eq : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (h' 0) hh'0_ne)
  have hh0_fderiv : HasStrictFDerivAt h (f'eq : ℂ →L[ℂ] ℂ) 0 := by
    have heq_f : (f'eq : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.toSpanSingleton ℂ (h' 0) := by
      ext
      simp [f'eq, ContinuousLinearEquiv.unitsEquivAut]
    rw [heq_f]
    exact hh0_deriv.hasStrictFDerivAt
  let e := hh0_fderiv.toOpenPartialHomeomorph h
  have he_coe : (e : ℂ → ℂ) = h := hh0_fderiv.toOpenPartialHomeomorph_coe
  have h0_src : (0 : ℂ) ∈ e.source := hh0_fderiv.mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : ℂ) ∈ e.target := by
    rw [← hh0]; exact hh0_fderiv.image_mem_toOpenPartialHomeomorph_target
  let U₁ : Set ℂ := e.source ∩ Metric.ball (0 : ℂ) ε ∩ e ⁻¹' (e.target ∩ Metric.ball (0 : ℂ) d₂.δ)
  have hU₁_open : IsOpen U₁ := by
    have h1 : IsOpen (e.source ∩ e ⁻¹' (e.target ∩ Metric.ball (0 : ℂ) d₂.δ)) :=
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source (e.open_target.inter Metric.isOpen_ball)
    have heq : U₁ = (e.source ∩ e ⁻¹' (e.target ∩ Metric.ball (0 : ℂ) d₂.δ)) ∩ Metric.ball (0 : ℂ) ε := by
      ext t; simp [U₁]; tauto
    rw [heq]; exact h1.inter Metric.isOpen_ball
  have h0_U₁ : (0 : ℂ) ∈ U₁ := by
    refine ⟨⟨h0_src, Metric.mem_ball_self hε⟩, ?_⟩
    simp only [mem_preimage, he_coe, hh0]
    exact ⟨h0_tgt, Metric.mem_ball_self d₂.hδ⟩
  let V₁ : Set ℂ := e.target ∩ e.symm ⁻¹' U₁
  have hV₁_open : IsOpen V₁ :=
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target hU₁_open
  have h0_V₁ : (0 : ℂ) ∈ V₁ := by
    refine ⟨h0_tgt, ?_⟩
    have hsym0 : e.symm 0 = 0 := by
      have := e.left_inv h0_src; rw [he_coe, hh0] at this; exact this
    simpa [hsym0] using h0_U₁
  have hU₁_sub_ε : U₁ ⊆ Metric.ball (0 : ℂ) ε := fun t ht => ht.1.2
  have hU₁_sub_δ₁ : U₁ ⊆ Metric.ball (0 : ℂ) d₁.δ := fun t ht =>
    (hε_prop (by simpa [Metric.mem_ball] using ht.1.2)).1
  have hV₁_sub_δ₂ : V₁ ⊆ Metric.ball (0 : ℂ) d₂.δ := by
    intro s hs
    have hmem : e.symm s ∈ U₁ := hs.2
    have hmem2 : e (e.symm s) ∈ e.target ∩ Metric.ball (0 : ℂ) d₂.δ := hmem.2
    rw [e.right_inv hs.1] at hmem2
    exact hmem2.2
  have hmaps_h : MapsTo h U₁ V₁ := by
    intro t ht
    have hht : h t ∈ e.target := by rw [← he_coe]; exact e.map_source ht.1.1
    refine ⟨hht, ?_⟩
    have hinv : e.symm (h t) = t := by rw [← he_coe]; exact e.left_inv ht.1.1
    simpa [hinv] using ht
  have hmaps_hInv : MapsTo e.symm V₁ U₁ := fun _ hs => hs.2
  have hleft_h : LeftInvOn e.symm h U₁ := fun t ht => by
    rw [← he_coe]; exact e.left_inv ht.1.1
  have hright_h : RightInvOn e.symm h V₁ := fun s hs => by
    rw [← he_coe]; exact e.right_inv hs.1
  have hdiff_h : DifferentiableOn ℂ h U₁ := by
    intro t ht
    have hp := hε_prop (by simpa [Metric.mem_ball] using ht.1.2)
    exact (hh_deriv t hp.1 hp.2.1).hasDerivAt.differentiableAt.differentiableWithinAt
  have hdiff_hInv : DifferentiableOn ℂ e.symm V₁ := by
    intro s hs
    let t := e.symm s
    have htU₁ : t ∈ U₁ := hs.2
    have hp := hε_prop (by simpa [Metric.mem_ball] using htU₁.1.2)
    have hht : HasStrictDerivAt h (h' t) t := hh_deriv t hp.1 hp.2.1
    have hev_inv : ∀ᶠ z in nhds t, e.symm (h z) = z :=
      Filter.eventually_of_mem (hU₁_open.mem_nhds htU₁) fun z hz => hleft_h hz
    have hhs : h t = s := hright_h hs
    have hdin := hht.to_local_left_inverse hp.2.2.2.2 hev_inv
    rw [hhs] at hdin
    exact hdin.hasDerivAt.differentiableAt.differentiableWithinAt
  refine ⟨U₁, V₁, h, e.symm, hU₁_sub_δ₁, hU₁_open, h0_U₁, hV₁_open, h0_V₁, hV₁_sub_δ₂,
    hdiff_h, hdiff_hInv, hmaps_h, hmaps_hInv, hleft_h, hright_h, ?_⟩
  intro t ht
  have hp := hε_prop (by simpa [Metric.mem_ball] using hU₁_sub_ε ht)
  have hγt_ne : d₁.γ t ≠ 0 := by
    intro h0; have := congrFun h0 (d₁.σ 2); simp [FermatChartData.γ] at this
  have hq_eq : (gE_restr ⟨affineEmbed (d₁.σ 2) (Fin.removeNth (d₁.σ 2) (d₁.γ t)),
      d₁.toChart.mapsTo (fun _ => t) (hU₁_sub_δ₁ ht)⟩).1 =
      Projectivization.mk ℂ (Gγ t) (Gvec_ne_zero hγt_ne) := by
    change gE (affineEmbed (d₁.σ 2) (Fin.removeNth (d₁.σ 2) (d₁.γ t))) = _
    simp only [affineEmbed, d₁.insert_remove_γ]
    exact gE_mk (d₁.γ t) hγt_ne
  let q : fermatCurve := gE_restr ⟨affineEmbed (d₁.σ 2) (Fin.removeNth (d₁.σ 2) (d₁.γ t)),
      d₁.toChart.mapsTo (fun _ => t) (hU₁_sub_δ₁ ht)⟩
  have hq_tgt : q ∈ d₂.toChart.target := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [affineChartSet, mem_ofPred_eq, q, hq_eq]
      rw [rep_coord_ne_zero_iff]; exact hp.2.1
    · simp only [q, hq_eq, rep_div_eq]; exact hp.2.2.1
    · simp only [q, hq_eq, rep_div_eq]; exact hp.2.2.2.1
  have hsymm : d₂.toChart.toHomeomorph.symm ⟨q, hq_tgt⟩ = ⟨fun _ => h t, hV₁_sub_δ₂ (hmaps_h ht)⟩ := by
    apply Subtype.ext; ext i; fin_cases i
    change q.1.rep (d₂.σ 0) / q.1.rep (d₂.σ 2) - d₂.x₀ = h t
    simp only [q, hq_eq, rep_div_eq, h]
  have hback := congrArg (fun x : d₂.toChart.target => (x : fermatCurve).1)
    (d₂.toChart.toHomeomorph.apply_symm_apply ⟨q, hq_tgt⟩)
  rw [hsymm, d₂.toChart.toHomeomorph_apply] at hback
  exact hback.symm

lemma gE_localBiholo : IsLocalBiholomorphism fermatCurve 1 gE_restr := by
  intro p
  obtain ⟨U₁, V₁, h, hInv, hU₁_sub, hU₁_o, h0U₁, hV₁_o, h0V₁, hV₁_sub, hdiff_h, hdiff_hInv,
    hmaps_h, hmaps_hInv, hleft_h, hright_h, hEq⟩ := gE_localBiholo_data p
  let d₁ := mkFermatChartData p
  let d₂ := mkFermatChartData (gE_restr p)
  let U : Set (Fin 1 → ℂ) := {z | z 0 ∈ U₁}
  let V : Set (Fin 1 → ℂ) := {z | z 0 ∈ V₁}
  let H : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun z _ => h (z 0)
  let HInv : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun z _ => hInv (z 0)
  refine ⟨d₁.toChart, d₂.toChart, U, V, H, HInv, fun z hz => hU₁_sub hz,
    hU₁_o.preimage (continuous_apply 0), h0U₁,
    hV₁_o.preimage (continuous_apply 0), h0V₁, fun z hz => hV₁_sub hz,
    ?_, ?_, fun z hz => hmaps_h hz, fun z hz => hmaps_hInv hz,
    fun z hz => by ext i; fin_cases i; exact hleft_h hz,
    fun z hz => by ext i; fin_cases i; exact hright_h hz,
    fun z hz => hEq (z 0) hz⟩
  · intro z hz
    have hd : DifferentiableAt ℂ h (z 0) := (hdiff_h (z 0) hz).differentiableAt (hU₁_o.mem_nhds hz)
    exact (differentiableAt_pi.mpr fun _ => hd.comp z (differentiableAt_pi.mp differentiableAt_id 0)).differentiableWithinAt
  · intro z hz
    have hd : DifferentiableAt ℂ hInv (z 0) := (hdiff_hInv (z 0) hz).differentiableAt (hV₁_o.mem_nhds hz)
    exact (differentiableAt_pi.mpr fun _ => hd.comp z (differentiableAt_pi.mp differentiableAt_id 0)).differentiableWithinAt

lemma gE_surj : gE '' fermatCurve = fermatCurve := by
  have : CompactSpace (ProjectiveSpace 2) := compactSpace_projectiveSpace 2
  have : T2Space (ProjectiveSpace 2) := t2Space_projectiveSpace 2
  have : CompactSpace fermatCurve :=
    isCompact_iff_compactSpace.mp (isClosed_of_isProjectiveAlgebraic isProjectiveAlgebraic_fermatCurve).isCompact
  have : ConnectedSpace fermatCurve := connectedSpace_fermatCurve
  have hloc : IsLocalHomeomorph gE_restr := isLocalHomeomorph_of_isLocalBiholomorphism gE_localBiholo
  have hopen : IsOpen (Set.range gE_restr) := by
    simpa [Set.image_univ] using hloc.isOpenMap Set.univ isOpen_univ
  have hclosed : IsClosed (Set.range gE_restr) := (isCompact_range hloc.continuous).isClosed
  have hne : (Set.range gE_restr).Nonempty := by
    obtain ⟨p, hp⟩ := fermatCurve_infinite.nonempty
    exact ⟨gE_restr ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩⟩
  have huniv : Set.range gE_restr = Set.univ :=
    (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left hne.ne_empty
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (gE_restr ⟨x, hx⟩).2
  · intro hy
    have hmem : (⟨y, hy⟩ : fermatCurve) ∈ Set.range gE_restr := by rw [huniv]; trivial
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

/-! Part D: The 2-dimensional abelian surface `X = Segre(E × E) ⊂ ℂℙ⁸` and `Φ = G ⊗ G` -/

abbrev fin9Equiv : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv

def segIdx (i j : Fin 3) : Fin 9 := fin9Equiv (i, j)

lemma segIdx_symm (i j : Fin 3) : fin9Equiv.symm (segIdx i j) = (i, j) :=
  fin9Equiv.symm_apply_apply (i, j)

def segreVec (u v : Coordinates 2) : Coordinates 8 :=
  fun k => u (fin9Equiv.symm k).1 * v (fin9Equiv.symm k).2

lemma segreVec_apply (u v : Coordinates 2) (i j : Fin 3) :
    segreVec u v (segIdx i j) = u i * v j := by
  simp [segreVec, segIdx_symm]

lemma segreVec_ne_zero {u v : Coordinates 2} (hu : u ≠ 0) (hv : v ≠ 0) : segreVec u v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  intro h0
  have := congrFun h0 (segIdx i j)
  rw [segreVec_apply] at this
  exact mul_ne_zero hi hj this

noncomputable def segreMap (p q : ProjectiveSpace 2) : ProjectiveSpace 8 :=
  Projectivization.mk ℂ (segreVec p.rep q.rep) (segreVec_ne_zero p.rep_nonzero q.rep_nonzero)

lemma segreMap_mk (u v : Coordinates 2) (hu : u ≠ 0) (hv : v ≠ 0) :
    segreMap (Projectivization.mk ℂ u hu) (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (segreVec u v) (segreVec_ne_zero hu hv) := by
  unfold segreMap
  obtain ⟨cu, hcu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ u hu
  obtain ⟨cv, hcv⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨cu * cv, ?_⟩
  ext k
  simp only [Pi.smul_apply, Units.smul_def, Units.val_mul, smul_eq_mul, segreVec, ← hcu, ← hcv]
  ring

lemma segreMap_inj {p₁ q₁ p₂ q₂ : ProjectiveSpace 2} (heq : segreMap p₁ q₁ = segreMap p₂ q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp heq
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp p₁.rep_nonzero
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp q₁.rep_nonzero
  have hc0 : (c : ℂ) * p₂.rep i₀ * q₂.rep j₀ = p₁.rep i₀ * q₁.rep j₀ := by
    have := congrFun hc (segIdx i₀ j₀)
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, segreVec_apply] at this
    linear_combination this
  have hne_prod : (c : ℂ) * p₂.rep i₀ * q₂.rep j₀ ≠ 0 := hc0 ▸ mul_ne_zero hi₀ hj₀
  have hp20 : p₂.rep i₀ ≠ 0 := fun h => hne_prod (by simp [h])
  have hq20 : q₂.rep j₀ ≠ 0 := fun h => hne_prod (by simp [h])
  have hp_eq : p₁ = p₂ := by
    rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep p₂, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 ((c : ℂ) * q₂.rep j₀ / q₁.rep j₀) (div_ne_zero (mul_ne_zero c.ne_zero hq20) hj₀), ?_⟩
    ext i
    have hi := congrFun hc (segIdx i j₀)
    simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, segreVec_apply] at hi ⊢
    rw [div_mul_eq_mul_div, div_eq_iff hj₀]
    linear_combination hi
  have hq_eq : q₁ = q₂ := by
    rw [← Projectivization.mk_rep q₁, ← Projectivization.mk_rep q₂, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 ((c : ℂ) * p₂.rep i₀ / p₁.rep i₀) (div_ne_zero (mul_ne_zero c.ne_zero hp20) hi₀), ?_⟩
    ext j
    have hj := congrFun hc (segIdx i₀ j)
    simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, segreVec_apply] at hj ⊢
    rw [div_mul_eq_mul_div, div_eq_iff hi₀]
    linear_combination hj
  exact ⟨hp_eq, hq_eq⟩

lemma continuous_segreMap : Continuous (fun pq : ProjectiveSpace 2 × ProjectiveSpace 2 => segreMap pq.1 pq.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p, q⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp p.rep_nonzero
  obtain ⟨j, hj⟩ := Function.ne_iff.mp q.rep_nonzero
  let W : Set (ProjectiveSpace 2 × ProjectiveSpace 2) := affineChartSet 2 i ×ˢ affineChartSet 2 j
  have hWo : IsOpen W := (isOpen_affineChartSet 2 i).prod (isOpen_affineChartSet 2 j)
  have hpqW : (p, q) ∈ W := ⟨hi, hj⟩
  refine ContinuousOn.continuousAt ?_ (hWo.mem_nhds hpqW)
  rw [continuousOn_iff_continuous_domRestrict]
  let liftW : W → {v : Coordinates 8 // v ≠ 0} := fun pq =>
    ⟨segreVec (Fin.insertNth i 1 (affineChartCoord i pq.1.1)) (Fin.insertNth j 1 (affineChartCoord j pq.1.2)),
      segreVec_ne_zero (fun h => by have := congrFun h i; simp at this)
        (fun h => by have := congrFun h j; simp at this)⟩
  have hc1 : Continuous (fun pq : W => (Fin.insertNth i (1 : ℂ) (affineChartCoord i pq.1.1) : Coordinates 2)) :=
    (continuous_insertNth_one i).comp
      ((continuousOn_affineChartCoord i).comp_continuous (continuous_fst.comp continuous_subtype_val) (fun x => x.2.1))
  have hc2 : Continuous (fun pq : W => (Fin.insertNth j (1 : ℂ) (affineChartCoord j pq.1.2) : Coordinates 2)) :=
    (continuous_insertNth_one j).comp
      ((continuousOn_affineChartCoord j).comp_continuous (continuous_snd.comp continuous_subtype_val) (fun x => x.2.2))
  have hlift_cont : Continuous liftW := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    exact ((continuous_apply (fin9Equiv.symm k).1).comp hc1).mul
      ((continuous_apply (fin9Equiv.symm k).2).comp hc2)
  have heq : W.domRestrict (fun pq : ProjectiveSpace 2 × ProjectiveSpace 2 => segreMap pq.1 pq.2) =
      (Projectivization.mk' ℂ) ∘ liftW := by
    ext pq
    simp only [domRestrict_apply, Function.comp_apply, Projectivization.mk'_eq_mk, liftW]
    have h1 := affineEmbed_affineChartCoord i pq.2.1
    have h2 := affineEmbed_affineChartCoord j pq.2.2
    conv_lhs => rw [← h1, ← h2]
    exact segreMap_mk _ _ _ _
  rw [heq]
  exact (continuous_mk' 8).comp hlift_cont

def abelianSurface : Set (ProjectiveSpace 8) :=
  Set.range (fun pq : fermatCurve × fermatCurve => segreMap pq.1.1 pq.2.1)

lemma isProjectiveAlgebraic_abelianSurface : IsProjectiveAlgebraic abelianSurface := by
  let S_minor : Set (CoordinatePolynomial 8) :=
    {P | ∃ i₁ i₂ j₁ j₂ : Fin 3,
      P = X (segIdx i₁ j₁) * X (segIdx i₂ j₂) - X (segIdx i₁ j₂) * X (segIdx i₂ j₁)}
  let S_row : Set (CoordinatePolynomial 8) :=
    {P | ∃ j : Fin 3, P = X (segIdx 0 j) ^ 3 + X (segIdx 1 j) ^ 3 + X (segIdx 2 j) ^ 3}
  let S_col : Set (CoordinatePolynomial 8) :=
    {P | ∃ i : Fin 3, P = X (segIdx i 0) ^ 3 + X (segIdx i 1) ^ 3 + X (segIdx i 2) ^ 3}
  refine ⟨S_minor ∪ S_row ∪ S_col, ?_, ?_⟩
  · rintro P ((⟨i₁, i₂, j₁, j₂, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩)
    · refine ⟨2, IsHomogeneous.sub ?_ ?_⟩
      · simpa using (isHomogeneous_X ℂ (segIdx i₁ j₁)).mul (isHomogeneous_X ℂ (segIdx i₂ j₂))
      · simpa using (isHomogeneous_X ℂ (segIdx i₁ j₂)).mul (isHomogeneous_X ℂ (segIdx i₂ j₁))
    · refine ⟨3, IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_⟩
      · simpa using (isHomogeneous_X ℂ (segIdx 0 j)).pow 3
      · simpa using (isHomogeneous_X ℂ (segIdx 1 j)).pow 3
      · simpa using (isHomogeneous_X ℂ (segIdx 2 j)).pow 3
    · refine ⟨3, IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_⟩
      · simpa using (isHomogeneous_X ℂ (segIdx i 0)).pow 3
      · simpa using (isHomogeneous_X ℂ (segIdx i 1)).pow 3
      · simpa using (isHomogeneous_X ℂ (segIdx i 2)).pow 3
  · intro z hz
    constructor
    · rintro ⟨⟨p, q⟩, heq⟩
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp heq.symm
      have hzc : ∀ i j, z (segIdx i j) = (c : ℂ) * p.1.rep i * q.1.rep j := by
        intro i j
        have := congrFun hc (segIdx i j)
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, segreVec_apply] at this
        linear_combination -this
      rintro P ((⟨i₁, i₂, j₁, j₂, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩)
      · simp [hzc]; ring
      · simp only [map_add, map_pow, eval_X, hzc]
        have hp : p.1.rep 0 ^ 3 + p.1.rep 1 ^ 3 + p.1.rep 2 ^ 3 = 0 := p.2
        linear_combination ((c : ℂ) ^ 3 * q.1.rep j ^ 3) * hp
      · simp only [map_add, map_pow, eval_X, hzc]
        have hq : q.1.rep 0 ^ 3 + q.1.rep 1 ^ 3 + q.1.rep 2 ^ 3 = 0 := q.2
        linear_combination ((c : ℂ) ^ 3 * p.1.rep i ^ 3) * hq
    · intro hall
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hz
      let i₀ := (fin9Equiv.symm k₀).1
      let j₀ := (fin9Equiv.symm k₀).2
      have hne : z (segIdx i₀ j₀) ≠ 0 := by
        have hk : segIdx i₀ j₀ = k₀ := fin9Equiv.apply_symm_apply k₀
        rwa [hk]
      let u : Coordinates 2 := fun i => z (segIdx i j₀)
      let v : Coordinates 2 := fun j => z (segIdx i₀ j) / z (segIdx i₀ j₀)
      have hu : u ≠ 0 := fun h => hne (by simpa [u] using congrFun h i₀)
      have hv : v ≠ 0 := fun h => by
        have := congrFun h j₀; simp [v, div_self hne] at this
      have huE : u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 = 0 := by
        have := hall _ (Or.inl (Or.inr ⟨j₀, rfl⟩))
        simpa [u] using this
      have hvE : v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0 := by
        have hcol := hall _ (Or.inr ⟨i₀, rfl⟩)
        simp only [map_add, map_pow, eval_X] at hcol
        simp only [v]; field_simp [hne]; linear_combination hcol
      have hseg : segreVec u v = z := by
        ext k
        let i := (fin9Equiv.symm k).1
        let j := (fin9Equiv.symm k).2
        have hk : segIdx i j = k := fin9Equiv.apply_symm_apply k
        rw [← hk, segreVec_apply]
        have hmin := hall _ (Or.inl (Or.inl ⟨i, i₀, j₀, j, rfl⟩))
        simp only [map_sub, map_mul, eval_X] at hmin
        simp only [u, v]
        rw [← mul_div_assoc, div_eq_iff hne]
        linear_combination hmin
      refine ⟨(⟨Projectivization.mk ℂ u hu, (mem_fermatCurve_mk u hu).mpr huE⟩,
               ⟨Projectivization.mk ℂ v hv, (mem_fermatCurve_mk v hv).mpr hvE⟩), ?_⟩
      dsimp only
      rw [segreMap_mk]
      simp [hseg]

noncomputable def segreHomeo : (fermatCurve × fermatCurve) ≃ₜ abelianSurface := by
  have : CompactSpace (ProjectiveSpace 2) := compactSpace_projectiveSpace 2
  have : T2Space (ProjectiveSpace 2) := t2Space_projectiveSpace 2
  have : CompactSpace (ProjectiveSpace 8) := compactSpace_projectiveSpace 8
  have : T2Space (ProjectiveSpace 8) := t2Space_projectiveSpace 8
  have : CompactSpace fermatCurve :=
    isCompact_iff_compactSpace.mp (isClosed_of_isProjectiveAlgebraic isProjectiveAlgebraic_fermatCurve).isCompact
  let f : fermatCurve × fermatCurve → abelianSurface := fun pq =>
    ⟨segreMap pq.1.1 pq.2.1, ⟨pq, rfl⟩⟩
  have hf_cont : Continuous f :=
    (continuous_segreMap.comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, fun ⟨_, ⟨pq, rfl⟩⟩ => ⟨pq, rfl⟩⟩
    rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
    have h1 := segreMap_inj (show segreMap p₁.1 q₁.1 = segreMap p₂.1 q₂.1 from congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext h1.1) (Subtype.ext h1.2)
  let e := Equiv.ofBijective f hf_bij
  exact {
    toEquiv := e
    continuous_toFun := hf_cont
    continuous_invFun := hf_cont.continuous_symm_of_equiv_compact_to_t2 (f := e)
  }

/-- Endomorphism `Φ = G ⊗ G` on `ℂℙ⁸` of degree `4`. -/
noncomputable def PhiPoly (k : Fin 9) : CoordinatePolynomial 8 :=
  let i := (fin9Equiv.symm k).1
  let j := (fin9Equiv.symm k).2
  X (segIdx i j) *
    (X (segIdx i j) ^ 3 + C 2 * X (segIdx i (cyc j)) ^ 3 +
     C 2 * X (segIdx (cyc i) j) ^ 3 + C 4 * X (segIdx (cyc i) (cyc j)) ^ 3)

lemma PhiPoly_isHomogeneous (k : Fin 9) : (PhiPoly k).IsHomogeneous 4 := by
  unfold PhiPoly
  dsimp only
  set i := (fin9Equiv.symm k).1
  set j := (fin9Equiv.symm k).2
  have h1 : (X (segIdx i j) : CoordinatePolynomial 8).IsHomogeneous 1 := isHomogeneous_X ℂ _
  have h2 : (X (segIdx i j) ^ 3 + C 2 * X (segIdx i (cyc j)) ^ 3 +
      C 2 * X (segIdx (cyc i) j) ^ 3 + C 4 * X (segIdx (cyc i) (cyc j)) ^ 3 : CoordinatePolynomial 8).IsHomogeneous 3 := by
    refine IsHomogeneous.add (IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_) ?_
    · simpa using (isHomogeneous_X ℂ (segIdx i j)).pow 3
    · simpa using ((isHomogeneous_X ℂ (segIdx i (cyc j))).pow 3).C_mul 2
    · simpa using ((isHomogeneous_X ℂ (segIdx (cyc i) j)).pow 3).C_mul 2
    · simpa using ((isHomogeneous_X ℂ (segIdx (cyc i) (cyc j))).pow 3).C_mul 4
  simpa using h1.mul h2

noncomputable def PhiVec (z : Coordinates 8) : Coordinates 8 :=
  fun k => MvPolynomial.eval z (PhiPoly k)

lemma PhiVec_apply (z : Coordinates 8) (i j : Fin 3) :
    PhiVec z (segIdx i j) =
      z (segIdx i j) *
        (z (segIdx i j) ^ 3 + 2 * z (segIdx i (cyc j)) ^ 3 +
         2 * z (segIdx (cyc i) j) ^ 3 + 4 * z (segIdx (cyc i) (cyc j)) ^ 3) := by
  simp [PhiVec, PhiPoly, segIdx_symm]

lemma PhiVec_segre (u v : Coordinates 2) :
    PhiVec (segreVec u v) = segreVec (Gvec u) (Gvec v) := by
  ext k
  have hk : segIdx (fin9Equiv.symm k).1 (fin9Equiv.symm k).2 = k := fin9Equiv.apply_symm_apply k
  rw [← hk, PhiVec_apply, segreVec_apply, segreVec_apply, segreVec_apply, segreVec_apply,
    segreVec_apply, Gvec_apply, Gvec_apply]
  ring

def kronMat : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun k l =>
    let p := fin9Equiv.symm k
    let q := fin9Equiv.symm l
    (if q.1 = p.1 then 1 else if q.1 = cyc p.1 then 2 else 0) *
    (if q.2 = p.2 then 1 else if q.2 = cyc p.2 then 2 else 0)

lemma kronMat_mod_two : kronMat.map (Int.castRingHom (ZMod 2)) = 1 := by
  decide

lemma kronMat_mulVec (w : Fin 9 → ℂ) (k : Fin 9) :
    ((kronMat.map (Int.castRingHom ℂ)).mulVec w) k =
      let i := (fin9Equiv.symm k).1
      let j := (fin9Equiv.symm k).2
      w (segIdx i j) + 2 * w (segIdx i (cyc j)) +
        2 * w (segIdx (cyc i) j) + 4 * w (segIdx (cyc i) (cyc j)) := by
  dsimp only
  have h1 : ∀ a : Fin 3, ∑ b : Fin 3,
      ((if b = a then (1 : ℤ) else if b = cyc a then 2 else 0) : ℂ) *
      (∑ c : Fin 3, ((if c = (fin9Equiv.symm k).2 then (1 : ℤ) else if c = cyc (fin9Equiv.symm k).2 then 2 else 0) : ℂ) *
        w (segIdx b c)) =
      (w (segIdx a (fin9Equiv.symm k).2) + 2 * w (segIdx a (cyc (fin9Equiv.symm k).2))) +
      2 * (w (segIdx (cyc a) (fin9Equiv.symm k).2) + 2 * w (segIdx (cyc a) (cyc (fin9Equiv.symm k).2))) := by
    intro a
    have hinner : ∀ b : Fin 3,
        ∑ c : Fin 3, ((if c = (fin9Equiv.symm k).2 then (1 : ℤ) else if c = cyc (fin9Equiv.symm k).2 then 2 else 0) : ℂ) *
          w (segIdx b c) =
        w (segIdx b (fin9Equiv.symm k).2) + 2 * w (segIdx b (cyc (fin9Equiv.symm k).2)) := by
      intro b
      generalize (fin9Equiv.symm k).2 = j
      fin_cases j <;> (simp [Fin.sum_univ_three, cyc]; try ring)
    simp_rw [hinner]
    fin_cases a <;> (simp [Fin.sum_univ_three, cyc]; try ring)
  rw [Matrix.mulVec, dotProduct]
  have hsum : ∑ l : Fin 9, (kronMat.map (Int.castRingHom ℂ)) k l * w l =
      ∑ p : Fin 3 × Fin 3, (kronMat.map (Int.castRingHom ℂ)) k (fin9Equiv p) * w (fin9Equiv p) :=
    (Equiv.sum_comp fin9Equiv _).symm
  rw [hsum, Fintype.sum_prod_type]
  have hrew : ∀ b : Fin 3,
      ∑ c : Fin 3, (kronMat.map (Int.castRingHom ℂ)) k (fin9Equiv (b, c)) * w (fin9Equiv (b, c)) =
      ((if b = (fin9Equiv.symm k).1 then (1 : ℤ) else if b = cyc (fin9Equiv.symm k).1 then 2 else 0) : ℂ) *
      ∑ c : Fin 3, ((if c = (fin9Equiv.symm k).2 then (1 : ℤ) else if c = cyc (fin9Equiv.symm k).2 then 2 else 0) : ℂ) *
        w (segIdx b c) := by
    intro b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [kronMat, segIdx]
    split_ifs <;> ring
  simp_rw [hrew]
  rw [h1 (fin9Equiv.symm k).1]
  ring

lemma PhiVec_ne_zero {z : Coordinates 8} (hz : z ≠ 0) : PhiVec z ≠ 0 := by
  classical
  intro h0
  let S := {k : Fin 9 // z k ≠ 0}
  let MS : Matrix S S ℤ := kronMat.submatrix Subtype.val Subtype.val
  have hMS_mod2 : MS.map (Int.castRingHom (ZMod 2)) = 1 := by
    ext a b
    have h := congrFun (congrFun kronMat_mod_two a.1) b.1
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.one_apply, MS] at h ⊢
    by_cases hab : a = b
    · subst hab; simpa using h
    · have hne : a.1 ≠ b.1 := fun h1 => hab (Subtype.ext h1)
      simpa [hab, hne] using h
  have hdet_mod2 : (MS.det : ZMod 2) = 1 := by
    have h1 : (Int.castRingHom (ZMod 2)) MS.det = (MS.map (Int.castRingHom (ZMod 2))).det :=
      RingHom.map_det (Int.castRingHom (ZMod 2)) MS
    rw [hMS_mod2, Matrix.det_one] at h1
    simpa using h1
  have hdet_int : MS.det ≠ 0 := by
    intro hd
    rw [hd, Int.cast_zero] at hdet_mod2
    exact zero_ne_one hdet_mod2
  have hdet_C : (MS.map (Int.castRingHom ℂ)).det ≠ 0 := by
    have h1 : (Int.castRingHom ℂ) MS.det = (MS.map (Int.castRingHom ℂ)).det :=
      RingHom.map_det (Int.castRingHom ℂ) MS
    rw [← h1]
    exact Int.cast_ne_zero.mpr hdet_int
  let wS : S → ℂ := fun k => z k.1 ^ 3
  have hmul : (MS.map (Int.castRingHom ℂ)).mulVec wS = 0 := by
    ext a
    have hzero_a : PhiVec z a.1 = 0 := congrFun h0 a.1
    have hfac : z a.1 * ((kronMat.map (Int.castRingHom ℂ)).mulVec (fun k => z k ^ 3)) a.1 = 0 := by
      rw [kronMat_mulVec]
      dsimp only
      have ha : segIdx (fin9Equiv.symm a.1).1 (fin9Equiv.symm a.1).2 = a.1 := fin9Equiv.apply_symm_apply a.1
      have hpa := PhiVec_apply z (fin9Equiv.symm a.1).1 (fin9Equiv.symm a.1).2
      rw [ha] at hpa ⊢
      rw [← hpa]; exact hzero_a
    have hfull : ((kronMat.map (Int.castRingHom ℂ)).mulVec (fun k => z k ^ 3)) a.1 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left a.2
    refine Eq.trans ?_ hfull
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, MS, wS]
    let gfun : Fin 9 → ℂ := fun k => (Int.castRingHom ℂ) (kronMat a.1 k) * z k ^ 3
    have hsub : ∑ i : S, gfun i.1 = ∑ k ∈ Finset.univ.filter (fun k : Fin 9 => z k ≠ 0), gfun k :=
      (Finset.sum_subtype (Finset.univ.filter (fun k : Fin 9 => z k ≠ 0)) (fun _ => by simp) gfun).symm
    change ∑ i : S, gfun i.1 = ∑ k : Fin 9, gfun k
    rw [hsub]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro k _ hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
    simp [gfun, hk]
  have hw0 : wS = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_C hmul
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
  have := congrFun hw0 ⟨k, hk⟩
  exact hk (pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this)

noncomputable def fPhi : ProjectiveSpace 8 → ProjectiveSpace 8 :=
  fun p => Projectivization.mk ℂ (PhiVec p.rep) (PhiVec_ne_zero p.rep_nonzero)

lemma fPhi_mk (z : Coordinates 8) (hz : z ≠ 0) :
    fPhi (Projectivization.mk ℂ z hz) = Projectivization.mk ℂ (PhiVec z) (PhiVec_ne_zero hz) := by
  unfold fPhi
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ((c : ℂ) ^ 4) (pow_ne_zero 4 c.ne_zero), ?_⟩
  ext k
  simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, PhiVec]
  rw [← hc, Units.smul_def]
  exact (eval_smul_hom (PhiPoly_isHomogeneous k) (c : ℂ) z).symm

lemma isEndomorphismOfDegree_fPhi : IsEndomorphismOfDegree fPhi 4 :=
  ⟨PhiPoly, PhiPoly_isHomogeneous, fun v hv => ⟨PhiVec_ne_zero hv, fPhi_mk v hv⟩⟩

lemma fPhi_segre (p q : ProjectiveSpace 2) :
    fPhi (segreMap p q) = segreMap (gE p) (gE q) := by
  conv_lhs => unfold segreMap
  rw [fPhi_mk]
  conv_rhs => unfold gE
  rw [segreMap_mk, Projectivization.mk_eq_mk_iff]
  exact ⟨1, by simp [PhiVec_segre]⟩

lemma fPhi_inv_abelianSurface : fPhi '' abelianSurface = abelianSurface := by
  ext y
  constructor
  · rintro ⟨_, ⟨⟨p, q⟩, rfl⟩, rfl⟩
    rw [fPhi_segre]
    exact ⟨(gE_restr p, gE_restr q), rfl⟩
  · rintro ⟨⟨p, q⟩, rfl⟩
    have hp : p.1 ∈ gE '' fermatCurve := gE_surj.symm ▸ p.2
    have hq : q.1 ∈ gE '' fermatCurve := gE_surj.symm ▸ q.2
    obtain ⟨p', hp', hp'_eq⟩ := hp
    obtain ⟨q', hq', hq'_eq⟩ := hq
    refine ⟨segreMap p' q', ⟨(⟨p', hp'⟩, ⟨q', hq'⟩), rfl⟩, ?_⟩
    rw [fPhi_segre, hp'_eq, hq'_eq]

noncomputable def slicePolyLeft (P : CoordinatePolynomial 8) (v : Coordinates 2) :
    CoordinatePolynomial 2 :=
  MvPolynomial.aeval (fun k => C (v (fin9Equiv.symm k).2) * X (fin9Equiv.symm k).1) P

lemma slicePolyLeft_eval (P : CoordinatePolynomial 8) (u v : Coordinates 2) :
    MvPolynomial.eval u (slicePolyLeft P v) = MvPolynomial.eval (segreVec u v) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [slicePolyLeft]
  | add P₁ P₂ ih₁ ih₂ =>
    unfold slicePolyLeft at ih₁ ih₂ ⊢
    rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X P k ih =>
    unfold slicePolyLeft at ih ⊢
    rw [map_mul, map_mul, map_mul, ih, aeval_X, eval_mul, eval_C, eval_X, eval_X]
    simp [segreVec, mul_comm]

lemma slicePolyLeft_isHomogeneous {P : CoordinatePolynomial 8} {d : ℕ}
    (hP : P.IsHomogeneous d) (v : Coordinates 2) :
    (slicePolyLeft P v).IsHomogeneous d := by
  unfold slicePolyLeft
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
  simp only [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one,
    map_pow, MvPolynomial.aeval_X]
  have hprod : (∏ k ∈ e.support, (C (v (fin9Equiv.symm k).2) * X (fin9Equiv.symm k).1) ^ e k).IsHomogeneous
      (∑ k ∈ e.support, e k) := by
    refine IsHomogeneous.prod e.support _ (fun k => e k) fun k _ => ?_
    have hx : (C (v (fin9Equiv.symm k).2) * X (fin9Equiv.symm k).1 : CoordinatePolynomial 2).IsHomogeneous 1 :=
      (isHomogeneous_X ℂ (fin9Equiv.symm k).1).C_mul (v (fin9Equiv.symm k).2)
    simpa using hx.pow (e k)
  rw [(hP.degree_eq_sum_deg_support he).symm] at hprod
  exact hprod.C_mul _

noncomputable def slicePolyRight (P : CoordinatePolynomial 8) (u : Coordinates 2) :
    CoordinatePolynomial 2 :=
  MvPolynomial.aeval (fun k => C (u (fin9Equiv.symm k).1) * X (fin9Equiv.symm k).2) P

lemma slicePolyRight_eval (P : CoordinatePolynomial 8) (u v : Coordinates 2) :
    MvPolynomial.eval v (slicePolyRight P u) = MvPolynomial.eval (segreVec u v) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [slicePolyRight]
  | add P₁ P₂ ih₁ ih₂ =>
    unfold slicePolyRight at ih₁ ih₂ ⊢
    rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X P k ih =>
    unfold slicePolyRight at ih ⊢
    rw [map_mul, map_mul, map_mul, ih, aeval_X, eval_mul, eval_C, eval_X, eval_X]
    rfl

lemma slicePolyRight_isHomogeneous {P : CoordinatePolynomial 8} {d : ℕ}
    (hP : P.IsHomogeneous d) (u : Coordinates 2) :
    (slicePolyRight P u).IsHomogeneous d := by
  unfold slicePolyRight
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
  simp only [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one,
    map_pow, MvPolynomial.aeval_X]
  have hprod : (∏ k ∈ e.support, (C (u (fin9Equiv.symm k).1) * X (fin9Equiv.symm k).2) ^ e k).IsHomogeneous
      (∑ k ∈ e.support, e k) := by
    refine IsHomogeneous.prod e.support _ (fun k => e k) fun k _ => ?_
    have hx : (C (u (fin9Equiv.symm k).1) * X (fin9Equiv.symm k).2 : CoordinatePolynomial 2).IsHomogeneous 1 :=
      (isHomogeneous_X ℂ (fin9Equiv.symm k).2).C_mul (u (fin9Equiv.symm k).1)
    simpa using hx.pow (e k)
  rw [(hP.degree_eq_sum_deg_support he).symm] at hprod
  exact hprod.C_mul _

lemma isIrreducibleAlgebraic_abelianSurface : IsIrreducibleAlgebraic abelianSurface := by
  refine ⟨isProjectiveAlgebraic_abelianSurface, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := fermatCurve_infinite.nonempty
    exact ⟨segreMap p p, ⟨(⟨p, hp⟩, ⟨p, hp⟩), rfl⟩⟩
  · intro A B hA hB hsub
    by_contra hnot
    push Not at hnot
    obtain ⟨SA, hSA_hom, hSA⟩ := hA
    obtain ⟨SB, hSB_hom, hSB⟩ := hB
    obtain ⟨x₁, ⟨⟨u₁, v₁⟩, rfl⟩, hx₁A⟩ := Set.not_subset.mp hnot.1
    obtain ⟨x₂, ⟨⟨u₂, v₂⟩, rfl⟩, hx₂B⟩ := Set.not_subset.mp hnot.2
    have hP : ∃ P ∈ SA, MvPolynomial.eval (segreVec u₁.1.rep v₁.1.rep) P ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx₁A ((hSA (segreVec u₁.1.rep v₁.1.rep) _).mpr hall)
    have hQ : ∃ Q ∈ SB, MvPolynomial.eval (segreVec u₂.1.rep v₂.1.rep) Q ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx₂B ((hSB (segreVec u₂.1.rep v₂.1.rep) _).mpr hall)
    obtain ⟨P, hPSA, hPne⟩ := hP
    obtain ⟨Q, hQSB, hQne⟩ := hQ
    obtain ⟨dP, hdP⟩ := hSA_hom P hPSA
    obtain ⟨dQ, hdQ⟩ := hSB_hom Q hQSB
    have hP_fin : {u ∈ fermatCurve | MvPolynomial.eval u.rep (slicePolyLeft P v₁.1.rep) = 0}.Finite :=
      (fermatCurve_zero_or_finite (slicePolyLeft_isHomogeneous hdP v₁.1.rep)).resolve_left
        (fun h => hPne (by rw [← slicePolyLeft_eval]; exact h u₁.1 u₁.2))
    have hQ_fin : {u ∈ fermatCurve | MvPolynomial.eval u.rep (slicePolyLeft Q v₂.1.rep) = 0}.Finite :=
      (fermatCurve_zero_or_finite (slicePolyLeft_isHomogeneous hdQ v₂.1.rep)).resolve_left
        (fun h => hQne (by rw [← slicePolyLeft_eval]; exact h u₂.1 u₂.2))
    obtain ⟨u₀, hu₀E, hu₀not⟩ := (fermatCurve_infinite.sdiff (hP_fin.union hQ_fin)).nonempty
    simp only [mem_union, mem_ofPred_eq, not_or, not_and] at hu₀not
    have hP_u0 : MvPolynomial.eval (segreVec u₀.rep v₁.1.rep) P ≠ 0 := by
      rw [← slicePolyLeft_eval]; exact hu₀not.1 hu₀E
    have hQ_u0 : MvPolynomial.eval (segreVec u₀.rep v₂.1.rep) Q ≠ 0 := by
      rw [← slicePolyLeft_eval]; exact hu₀not.2 hu₀E
    have hP_fin2 : {v ∈ fermatCurve | MvPolynomial.eval v.rep (slicePolyRight P u₀.rep) = 0}.Finite :=
      (fermatCurve_zero_or_finite (slicePolyRight_isHomogeneous hdP u₀.rep)).resolve_left
        (fun h => hP_u0 (by rw [← slicePolyRight_eval]; exact h v₁.1 v₁.2))
    have hQ_fin2 : {v ∈ fermatCurve | MvPolynomial.eval v.rep (slicePolyRight Q u₀.rep) = 0}.Finite :=
      (fermatCurve_zero_or_finite (slicePolyRight_isHomogeneous hdQ u₀.rep)).resolve_left
        (fun h => hQ_u0 (by rw [← slicePolyRight_eval]; exact h v₂.1 v₂.2))
    obtain ⟨v₀, hv₀E, hv₀not⟩ := (fermatCurve_infinite.sdiff (hP_fin2.union hQ_fin2)).nonempty
    simp only [mem_union, mem_ofPred_eq, not_or, not_and] at hv₀not
    have hmem : segreMap u₀ v₀ ∈ abelianSurface := ⟨(⟨u₀, hu₀E⟩, ⟨v₀, hv₀E⟩), rfl⟩
    rcases hsub hmem with hA0 | hB0
    · have h0 := (hSA (segreVec u₀.rep v₀.rep) _).mp hA0 P hPSA
      rw [← slicePolyRight_eval] at h0
      exact hv₀not.1 hv₀E h0
    · have h0 := (hSB (segreVec u₀.rep v₀.rep) _).mp hB0 Q hQSB
      rw [← slicePolyRight_eval] at h0
      exact hv₀not.2 hv₀E h0

lemma abelianSurface_ne_univ : abelianSurface ≠ Set.univ := by
  intro huniv
  let z₀ : Coordinates 8 := Pi.single (segIdx 0 0) 1
  have hz₀ : z₀ ≠ 0 := fun h => by have := congrFun h (segIdx 0 0); simp [z₀] at this
  have hmem : Projectivization.mk ℂ z₀ hz₀ ∈ abelianSurface := by rw [huniv]; trivial
  obtain ⟨⟨p, q⟩, heq⟩ := hmem
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp heq.symm
  have h00 : (c : ℂ) * p.1.rep 0 * q.1.rep 0 = 1 := by
    have := congrFun hc (segIdx 0 0)
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, segreVec_apply, z₀, Pi.single_eq_same] at this
    linear_combination this
  have h10 : (c : ℂ) * p.1.rep 1 * q.1.rep 0 = 0 := by
    have := congrFun hc (segIdx 1 0)
    have hne : segIdx 1 0 ≠ segIdx 0 0 := by decide
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, segreVec_apply, z₀,
      Pi.single_eq_of_ne hne] at this
    linear_combination this
  have h20 : (c : ℂ) * p.1.rep 2 * q.1.rep 0 = 0 := by
    have := congrFun hc (segIdx 2 0)
    have hne : segIdx 2 0 ≠ segIdx 0 0 := by decide
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, segreVec_apply, z₀,
      Pi.single_eq_of_ne hne] at this
    linear_combination this
  have hq0 : q.1.rep 0 ≠ 0 := fun h => by simp [h] at h00
  have hp1 : p.1.rep 1 = 0 := by
    have := (mul_eq_zero.mp h10).resolve_right hq0
    exact (mul_eq_zero.mp this).resolve_left c.ne_zero
  have hp2 : p.1.rep 2 = 0 := by
    have := (mul_eq_zero.mp h20).resolve_right hq0
    exact (mul_eq_zero.mp this).resolve_left c.ne_zero
  have hp0 : p.1.rep 0 = 0 := by
    have hp : p.1.rep 0 ^ 3 + p.1.rep 1 ^ 3 + p.1.rep 2 ^ 3 = 0 := p.2
    rw [hp1, hp2] at hp
    have : p.1.rep 0 ^ 3 = 0 := by simpa using hp
    exact pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this
  simp [hp0] at h00

lemma two_le_algebraicDimension_abelianSurface :
    (2 : WithBot ℕ∞) ≤ algebraicDimension abelianSurface := by
  let p₀ : fermatCurve :=
    ⟨Projectivization.mk ℂ ![1, -1, 0] (fun h => by have := congrFun h 0; simp at this),
      (mem_fermatCurve_mk _ _).mpr (by simp; norm_num)⟩
  let p₁ : fermatCurve :=
    ⟨Projectivization.mk ℂ ![1, 0, -1] (fun h => by have := congrFun h 0; simp at this),
      (mem_fermatCurve_mk _ _).mpr (by simp; norm_num)⟩
  have hp01 : p₀ ≠ p₁ := by
    intro h
    have h1 := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := h1
    have h2 := congrFun hc 2
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val, mul_neg, mul_one, neg_eq_zero] at h2
    exact c.ne_zero h2
  let Y₀ : Set (ProjectiveSpace 8) := {segreMap p₀.1 p₀.1}
  let Y₁ : Set (ProjectiveSpace 8) := Set.range (fun u : fermatCurve => segreMap u.1 p₀.1)
  have hY₀_alg : IsProjectiveAlgebraic Y₀ := by
    let v0 : Coordinates 8 := segreVec p₀.1.rep p₀.1.rep
    refine ⟨{P | ∃ a b : Fin 9, P = C (v0 a) * X b - C (v0 b) * X a}, ?_, ?_⟩
    · rintro P ⟨a, b, rfl⟩
      exact ⟨1, ((isHomogeneous_X ℂ b).C_mul _).sub ((isHomogeneous_X ℂ a).C_mul _)⟩
    · intro z hz
      constructor
      · intro hmem
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmem
        rintro P ⟨a, b, rfl⟩
        have ha := congrFun hc a
        have hb := congrFun hc b
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at ha hb
        simp only [map_sub, map_mul, eval_C, eval_X, ← ha, ← hb, v0]
        ring
      · intro hall
        obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp (segreVec_ne_zero p₀.1.rep_nonzero p₀.1.rep_nonzero)
        have hza0 : z a₀ ≠ 0 := by
          intro h0
          apply hz; ext b
          have := hall _ ⟨a₀, b, rfl⟩
          simp only [map_sub, map_mul, eval_C, eval_X, h0, mul_zero, sub_zero] at this
          exact (mul_eq_zero.mp this).resolve_left ha₀
        change Projectivization.mk ℂ z hz = Projectivization.mk ℂ v0 _
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (z a₀ / v0 a₀) (div_ne_zero hza0 ha₀), ?_⟩
        ext b
        have := hall _ ⟨a₀, b, rfl⟩
        simp only [map_sub, map_mul, eval_C, eval_X] at this
        simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_eq_iff ha₀]
        linear_combination -this
  have hY₀_irr : IsIrreducibleAlgebraic Y₀ := by
    refine ⟨hY₀_alg, singleton_nonempty _, fun A B _ _ hsub => ?_⟩
    rcases hsub (mem_singleton _) with hA | hB
    · exact Or.inl (singleton_subset_iff.mpr hA)
    · exact Or.inr (singleton_subset_iff.mpr hB)
  have hY₁_alg : IsProjectiveAlgebraic Y₁ := by
    obtain ⟨S_X, hSX_hom, hSX⟩ := isProjectiveAlgebraic_abelianSurface
    let S_fix : Set (CoordinatePolynomial 8) :=
      {P | ∃ (i : Fin 3) (j₁ j₂ : Fin 3),
        P = C (p₀.1.rep j₁) * X (segIdx i j₂) - C (p₀.1.rep j₂) * X (segIdx i j₁)}
    refine ⟨S_X ∪ S_fix, ?_, ?_⟩
    · rintro P (hP | ⟨i, j₁, j₂, rfl⟩)
      · exact hSX_hom P hP
      · exact ⟨1, ((isHomogeneous_X ℂ _).C_mul _).sub ((isHomogeneous_X ℂ _).C_mul _)⟩
    · intro z hz
      constructor
      · rintro ⟨u, heq⟩
        rintro P (hP | ⟨i, j₁, j₂, rfl⟩)
        · exact (hSX z hz).mp ⟨(u, p₀), heq⟩ P hP
        · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp heq.symm
          have h1 := congrFun hc (segIdx i j₁)
          have h2 := congrFun hc (segIdx i j₂)
          simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, segreVec_apply] at h1 h2
          simp only [map_sub, map_mul, eval_C, eval_X, ← h1, ← h2]; ring
      · intro hall
        have hmemX : Projectivization.mk ℂ z hz ∈ abelianSurface :=
          (hSX z hz).mpr (fun P hP => hall P (Or.inl hP))
        obtain ⟨⟨u, q⟩, heq⟩ := hmemX
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp heq.symm
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp u.1.rep_nonzero
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp p₀.1.rep_nonzero
        have hq_eq : q = p₀ := by
          apply Subtype.ext
          rw [← Projectivization.mk_rep q.1, ← Projectivization.mk_rep p₀.1, Projectivization.mk_eq_mk_iff]
          have hqj0 : q.1.rep j₀ ≠ 0 := by
            intro h0
            apply q.1.rep_nonzero; ext j
            have hf := hall _ (Or.inr ⟨i₀, j₀, j, rfl⟩)
            have h1 := congrFun hc (segIdx i₀ j₀)
            have h2 := congrFun hc (segIdx i₀ j)
            simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, segreVec_apply] at h1 h2
            simp only [map_sub, map_mul, eval_C, eval_X, ← h1, ← h2, h0, mul_zero, sub_zero] at hf
            have : (p₀.1.rep j₀ * ((c : ℂ) * u.1.rep i₀)) * q.1.rep j = 0 := by linear_combination hf
            exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hj₀ (mul_ne_zero c.ne_zero hi₀))
          refine ⟨Units.mk0 (q.1.rep j₀ / p₀.1.rep j₀) (div_ne_zero hqj0 hj₀), ?_⟩
          ext j
          have hf := hall _ (Or.inr ⟨i₀, j₀, j, rfl⟩)
          have h1 := congrFun hc (segIdx i₀ j₀)
          have h2 := congrFun hc (segIdx i₀ j)
          simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, segreVec_apply] at h1 h2
          simp only [map_sub, map_mul, eval_C, eval_X, ← h1, ← h2] at hf
          have hcancel : ((c : ℂ) * u.1.rep i₀) * (p₀.1.rep j₀ * q.1.rep j - p₀.1.rep j * q.1.rep j₀) = 0 := by
            linear_combination hf
          have hlin := (mul_eq_zero.mp hcancel).resolve_left (mul_ne_zero c.ne_zero hi₀)
          simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
          rw [div_mul_eq_mul_div, div_eq_iff hj₀]
          linear_combination -hlin
        subst hq_eq
        exact ⟨u, heq⟩
  have hY₁_irr : IsIrreducibleAlgebraic Y₁ := by
    refine ⟨hY₁_alg, ⟨segreMap p₀.1 p₀.1, ⟨p₀, rfl⟩⟩, fun A B hA hB hsub => ?_⟩
    by_contra hnot; push Not at hnot
    obtain ⟨SA, hSA_hom, hSA⟩ := hA
    obtain ⟨SB, hSB_hom, hSB⟩ := hB
    obtain ⟨_, ⟨u₁, rfl⟩, hu₁A⟩ := Set.not_subset.mp hnot.1
    obtain ⟨_, ⟨u₂, rfl⟩, hu₂B⟩ := Set.not_subset.mp hnot.2
    have hP : ∃ P ∈ SA, MvPolynomial.eval (segreVec u₁.1.rep p₀.1.rep) P ≠ 0 := by
      by_contra hall; push Not at hall
      exact hu₁A ((hSA (segreVec u₁.1.rep p₀.1.rep) _).mpr hall)
    have hQ : ∃ Q ∈ SB, MvPolynomial.eval (segreVec u₂.1.rep p₀.1.rep) Q ≠ 0 := by
      by_contra hall; push Not at hall
      exact hu₂B ((hSB (segreVec u₂.1.rep p₀.1.rep) _).mpr hall)
    obtain ⟨P, hPSA, hPne⟩ := hP
    obtain ⟨Q, hQSB, hQne⟩ := hQ
    obtain ⟨dP, hdP⟩ := hSA_hom P hPSA
    obtain ⟨dQ, hdQ⟩ := hSB_hom Q hQSB
    have hP_fin : {u ∈ fermatCurve | MvPolynomial.eval u.rep (slicePolyLeft P p₀.1.rep) = 0}.Finite :=
      (fermatCurve_zero_or_finite (slicePolyLeft_isHomogeneous hdP p₀.1.rep)).resolve_left
        (fun h => hPne (by rw [← slicePolyLeft_eval]; exact h u₁.1 u₁.2))
    have hQ_fin : {u ∈ fermatCurve | MvPolynomial.eval u.rep (slicePolyLeft Q p₀.1.rep) = 0}.Finite :=
      (fermatCurve_zero_or_finite (slicePolyLeft_isHomogeneous hdQ p₀.1.rep)).resolve_left
        (fun h => hQne (by rw [← slicePolyLeft_eval]; exact h u₂.1 u₂.2))
    obtain ⟨u₀, hu₀E, hu₀not⟩ := (fermatCurve_infinite.sdiff (hP_fin.union hQ_fin)).nonempty
    simp only [mem_union, mem_ofPred_eq, not_or, not_and] at hu₀not
    rcases hsub ⟨⟨u₀, hu₀E⟩, rfl⟩ with hA0 | hB0
    · have h0 := (hSA (segreVec u₀.rep p₀.1.rep) _).mp hA0 P hPSA
      rw [← slicePolyLeft_eval] at h0; exact hu₀not.1 hu₀E h0
    · have h0 := (hSB (segreVec u₀.rep p₀.1.rep) _).mp hB0 Q hQSB
      rw [← slicePolyLeft_eval] at h0; exact hu₀not.2 hu₀E h0
  let α := {Y : Set (ProjectiveSpace 8) // Y ⊆ abelianSurface ∧ IsIrreducibleAlgebraic Y}
  let s0 : α := ⟨Y₀, singleton_subset_iff.mpr ⟨(p₀, p₀), rfl⟩, hY₀_irr⟩
  let s1 : α := ⟨Y₁, by rintro _ ⟨u, rfl⟩; exact ⟨(u, p₀), rfl⟩, hY₁_irr⟩
  let s2 : α := ⟨abelianSurface, Subset.rfl, isIrreducibleAlgebraic_abelianSurface⟩
  have h01 : s0 < s1 := by
    refine lt_of_le_of_ne (singleton_subset_iff.mpr ⟨p₀, rfl⟩) ?_
    intro heq
    have hmem : segreMap p₁.1 p₀.1 ∈ Y₀ := by
      have : Y₁ = Y₀ := (congrArg Subtype.val heq).symm
      rw [← this]; exact ⟨p₁, rfl⟩
    have hpair := segreMap_inj (mem_singleton_iff.mp hmem)
    exact hp01 (Subtype.ext hpair.1).symm
  have h12 : s1 < s2 := by
    refine lt_of_le_of_ne s1.2.1 ?_
    intro heq
    have hmem : segreMap p₀.1 p₁.1 ∈ Y₁ := by
      have : abelianSurface = Y₁ := (congrArg Subtype.val heq).symm
      rw [← this]; exact ⟨(p₀, p₁), rfl⟩
    obtain ⟨u, hu⟩ := hmem
    have hpair := segreMap_inj hu
    exact hp01 (Subtype.ext hpair.2)
  let L : LTSeries α := {
    length := 2
    toFun := ![s0, s1, s2]
    step := fun i => by fin_cases i; exact h01; exact h12
  }
  simpa [algebraicDimension, L] using Order.LTSeries.length_le_krullDim L

noncomputable def prodChart (pq : fermatCurve × fermatCurve) :
    SubmanifoldChart abelianSurface 2 (segreHomeo pq) := by
  let d₁ := mkFermatChartData pq.1
  let d₂ := mkFermatChartData pq.2
  let idx0 : Fin 9 := segIdx (d₁.σ 2) (d₂.σ 2)
  let dom : Set (Fin 2 → ℂ) := {z | z 0 ∈ Metric.ball (0 : ℂ) d₁.δ ∧ z 1 ∈ Metric.ball (0 : ℂ) d₂.δ}
  let Γ : (Fin 2 → ℂ) → Coordinates 8 := fun z => segreVec (d₁.γ (z 0)) (d₂.γ (z 1))
  let φ : (Fin 2 → ℂ) → (Fin 8 → ℂ) := fun z => Fin.removeNth idx0 (Γ z)
  have hdom_open : IsOpen dom := by
    have h1 : IsOpen {z : Fin 2 → ℂ | z 0 ∈ Metric.ball (0 : ℂ) d₁.δ} :=
      Metric.isOpen_ball.preimage (continuous_apply (0 : Fin 2))
    have h2 : IsOpen {z : Fin 2 → ℂ | z 1 ∈ Metric.ball (0 : ℂ) d₂.δ} :=
      Metric.isOpen_ball.preimage (continuous_apply (1 : Fin 2))
    exact h1.inter h2
  have h0_mem : (0 : Fin 2 → ℂ) ∈ dom := ⟨Metric.mem_ball_self d₁.hδ, Metric.mem_ball_self d₂.hδ⟩
  have hinsert : ∀ z : Fin 2 → ℂ, Fin.insertNth idx0 (1 : ℂ) (φ z) = Γ z := by
    intro z; ext k
    by_cases hk : k = idx0
    · subst hk; simp [idx0, Γ, segreVec_apply, FermatChartData.γ]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simp [φ, Fin.removeNth]
  have hφ_diff : DifferentiableOn ℂ φ dom := by
    intro z hz
    have hγ1 : DifferentiableAt ℂ d₁.γ (z 0) := (d₁.hasStrictDerivAt_γ hz.1).hasDerivAt.differentiableAt
    have hγ2 : DifferentiableAt ℂ d₂.γ (z 1) := (d₂.hasStrictDerivAt_γ hz.2).hasDerivAt.differentiableAt
    have h0 : DifferentiableAt ℂ (fun w : Fin 2 → ℂ => w 0) z :=
      differentiableAt_pi.mp differentiableAt_id 0
    have h1 : DifferentiableAt ℂ (fun w : Fin 2 → ℂ => w 1) z :=
      differentiableAt_pi.mp differentiableAt_id 1
    have hΓ : DifferentiableAt ℂ Γ z :=
      differentiableAt_pi.mpr fun k =>
        (DifferentiableAt.comp (g := fun t : ℂ => d₁.γ t (fin9Equiv.symm k).1)
          (f := fun w : Fin 2 → ℂ => w 0) z (differentiableAt_pi.mp hγ1 (fin9Equiv.symm k).1) h0).mul
        (DifferentiableAt.comp (g := fun t : ℂ => d₂.γ t (fin9Equiv.symm k).2)
          (f := fun w : Fin 2 → ℂ => w 1) z (differentiableAt_pi.mp hγ2 (fin9Equiv.symm k).2) h1)
    have hφ : DifferentiableAt ℂ φ z :=
      differentiableAt_pi.mpr fun j => differentiableAt_pi.mp hΓ (idx0.succAbove j)
    exact hφ.differentiableWithinAt
  have hne0 : segIdx (d₁.σ 0) (d₂.σ 2) ≠ idx0 := by
    intro h; have h1 := fin9Equiv.injective h
    have h2 := congrArg Prod.fst h1; have := d₁.σ.injective h2; omega
  have hne1 : segIdx (d₁.σ 2) (d₂.σ 0) ≠ idx0 := by
    intro h; have h1 := fin9Equiv.injective h
    have h2 := congrArg Prod.snd h1; have := d₂.σ.injective h2; omega
  let m₀ : Fin 8 := (Fin.exists_succAbove_eq hne0).choose
  have hm₀ : idx0.succAbove m₀ = segIdx (d₁.σ 0) (d₂.σ 2) := (Fin.exists_succAbove_eq hne0).choose_spec
  let m₁ : Fin 8 := (Fin.exists_succAbove_eq hne1).choose
  have hm₁ : idx0.succAbove m₁ = segIdx (d₁.σ 2) (d₂.σ 0) := (Fin.exists_succAbove_eq hne1).choose_spec
  have hφ_imm : ∀ z ∈ dom, Function.Injective (fderiv ℂ φ z) := by
    intro z hz
    let proj : (Fin 8 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      ContinuousLinearMap.pi fun i => if i = 0 then ContinuousLinearMap.proj m₀ else ContinuousLinearMap.proj m₁
    have hcomp : proj ∘ φ = fun w => ![d₁.x₀, d₂.x₀] + w := by
      ext w i
      fin_cases i
      · change Γ w (idx0.succAbove m₀) = d₁.x₀ + w 0
        rw [hm₀]; simp [Γ, segreVec_apply, FermatChartData.γ]
      · change Γ w (idx0.succAbove m₁) = d₂.x₀ + w 1
        rw [hm₁]; simp [Γ, segreVec_apply, FermatChartData.γ]
    have hdiff_z : DifferentiableAt ℂ φ z := (hφ_diff z hz).differentiableAt (hdom_open.mem_nhds hz)
    have hfd : proj.comp (fderiv ℂ φ z) = ContinuousLinearMap.id ℂ (Fin 2 → ℂ) := by
      have h1 := HasFDerivAt.comp z proj.hasFDerivAt hdiff_z.hasFDerivAt
      rw [hcomp] at h1
      have h2 : HasFDerivAt (fun w : Fin 2 → ℂ => ![d₁.x₀, d₂.x₀] + w)
          (ContinuousLinearMap.id ℂ (Fin 2 → ℂ)) z := by
        have h := (hasFDerivAt_const (𝕜 := ℂ) (![d₁.x₀, d₂.x₀] : Fin 2 → ℂ) z).add (hasFDerivAt_id (𝕜 := ℂ) z)
        rw [zero_add] at h
        exact h
      exact h1.unique h2
    intro v₁ v₂ hv
    have h3 : (proj.comp (fderiv ℂ φ z)) v₁ = (proj.comp (fderiv ℂ φ z)) v₂ := by
      simp [ContinuousLinearMap.comp_apply, hv]
    simpa [hfd] using h3
  have hmaps : ∀ z ∈ dom, affineEmbed idx0 (φ z) ∈ abelianSurface := by
    intro z hz
    simp only [affineEmbed, hinsert]
    have hne1' : d₁.γ (z 0) ≠ 0 := by intro h; have := congrFun h (d₁.σ 2); simp [FermatChartData.γ] at this
    have hne2' : d₂.γ (z 1) ≠ 0 := by intro h; have := congrFun h (d₂.σ 2); simp [FermatChartData.γ] at this
    refine ⟨(⟨Projectivization.mk ℂ (d₁.γ (z 0)) hne1', (mem_fermatCurve_mk _ _).mpr (d₁.γ_cub hz.1)⟩,
             ⟨Projectivization.mk ℂ (d₂.γ (z 1)) hne2', (mem_fermatCurve_mk _ _).mpr (d₂.γ_cub hz.2)⟩), ?_⟩
    exact segreMap_mk (d₁.γ (z 0)) (d₂.γ (z 1)) hne1' hne2'
  have hmap0 : affineEmbed idx0 (φ 0) = (segreHomeo pq).1 := by
    simp only [affineEmbed, hinsert, Γ, Pi.zero_apply]
    have hne1' : d₁.γ 0 ≠ 0 := by intro h; have := congrFun h (d₁.σ 2); simp [FermatChartData.γ] at this
    have hne2' : d₂.γ 0 ≠ 0 := by intro h; have := congrFun h (d₂.σ 2); simp [FermatChartData.γ] at this
    have hp1 : Projectivization.mk ℂ (d₁.γ 0) hne1' = pq.1.1 := by
      simpa [FermatChartData.toChart, affineEmbed, d₁.insert_remove_γ] using d₁.toChart.map_zero
    have hp2 : Projectivization.mk ℂ (d₂.γ 0) hne2' = pq.2.1 := by
      simpa [FermatChartData.toChart, affineEmbed, d₂.insert_remove_γ] using d₂.toChart.map_zero
    change Projectivization.mk ℂ (segreVec (d₁.γ 0) (d₂.γ 0)) _ = segreMap pq.1.1 pq.2.1
    rw [← hp1, ← hp2, segreMap_mk]
  let c₁ := d₁.toChart
  let c₂ := d₂.toChart
  let tgt : Set abelianSurface := segreHomeo '' (c₁.target ×ˢ c₂.target)
  have htgt_open : IsOpen tgt :=
    segreHomeo.isOpenMap _ (c₁.isOpen_target.prod c₂.isOpen_target)
  have hc0 : Continuous (fun z : dom => z.1 0) := (continuous_apply (0 : Fin 2)).comp continuous_subtype_val
  have hc1 : Continuous (fun z : dom => z.1 1) := (continuous_apply (1 : Fin 2)).comp continuous_subtype_val
  let eDom : dom ≃ₜ (c₁.domain × c₂.domain) := {
    toFun := fun z => (⟨fun _ => z.1 0, z.2.1⟩, ⟨fun _ => z.1 1, z.2.2⟩)
    invFun := fun xy => ⟨![xy.1.1 0, xy.2.1 0], ⟨xy.1.2, xy.2.2⟩⟩
    left_inv := fun z => by apply Subtype.ext; ext i; fin_cases i <;> rfl
    right_inv := fun xy => by
      apply Prod.ext <;> (apply Subtype.ext; ext i; fin_cases i; rfl)
    continuous_toFun :=
      ((continuous_pi fun _ => hc0).subtype_mk _).prodMk ((continuous_pi fun _ => hc1).subtype_mk _)
    continuous_invFun := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      fin_cases i
      · exact ((continuous_apply 0).comp continuous_subtype_val).comp continuous_fst
      · exact ((continuous_apply 0).comp continuous_subtype_val).comp continuous_snd
  }
  let eTgt : (c₁.target × c₂.target) ≃ₜ tgt := {
    toFun := fun xy => ⟨segreHomeo (xy.1.1, xy.2.1), ⟨(xy.1.1, xy.2.1), ⟨xy.1.2, xy.2.2⟩, rfl⟩⟩
    invFun := fun y =>
      let pq := segreHomeo.symm y.1
      have hpq : pq ∈ c₁.target ×ˢ c₂.target := by
        obtain ⟨ab, hab, heq⟩ := y.2
        have : pq = ab := by simp [pq, ← heq]
        rwa [this]
      (⟨pq.1, hpq.1⟩, ⟨pq.2, hpq.2⟩)
    left_inv := fun xy => by apply Prod.ext <;> apply Subtype.ext <;> simp
    right_inv := fun y => by apply Subtype.ext; simp
    continuous_toFun :=
      (segreHomeo.continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _
    continuous_invFun :=
      ((continuous_fst.comp (segreHomeo.symm.continuous.comp continuous_subtype_val)).subtype_mk _).prodMk
      ((continuous_snd.comp (segreHomeo.symm.continuous.comp continuous_subtype_val)).subtype_mk _)
  }
  let toHomeo : dom ≃ₜ tgt := (eDom.trans (c₁.toHomeomorph.prodCongr c₂.toHomeomorph)).trans eTgt
  have htoHomeo_apply : ∀ z : dom, (toHomeo z : abelianSurface).1 = affineEmbed idx0 (φ z.1) := by
    intro z
    change segreMap (c₁.toHomeomorph ⟨fun _ => z.1 0, z.2.1⟩).1.1
      (c₂.toHomeomorph ⟨fun _ => z.1 1, z.2.2⟩).1.1 = affineEmbed idx0 (φ z.1)
    rw [c₁.toHomeomorph_apply, c₂.toHomeomorph_apply]
    simp only [c₁, c₂, FermatChartData.toChart, affineEmbed, d₁.insert_remove_γ, d₂.insert_remove_γ,
      hinsert, Γ]
    exact segreMap_mk _ _ _ _
  exact {
    idx := idx0
    domain := dom
    isOpen_domain := hdom_open
    zero_mem := h0_mem
    φ := φ
    differentiableOn := hφ_diff
    immersion := hφ_imm
    mapsTo := hmaps
    map_zero := hmap0
    target := tgt
    isOpen_target := htgt_open
    toHomeomorph := toHomeo
    toHomeomorph_apply := htoHomeo_apply
  }

noncomputable def gPhi_restr : abelianSurface → abelianSurface :=
  fun x => ⟨fPhi x.1, by
    simpa only [fPhi_inv_abelianSurface] using mem_image_of_mem fPhi x.property⟩

lemma gPhi_localBiholo : IsLocalBiholomorphism abelianSurface 2 gPhi_restr := by
  intro x
  let pq := segreHomeo.symm x
  have hxpq : segreHomeo pq = x := segreHomeo.apply_symm_apply x
  have hgpq : segreHomeo (gE_restr pq.1, gE_restr pq.2) = gPhi_restr x := by
    apply Subtype.ext
    change segreMap (gE pq.1.1) (gE pq.2.1) = fPhi x.1
    rw [← fPhi_segre]
    congr 1
    exact congrArg Subtype.val hxpq
  obtain ⟨U₁, V₁, h₁, hInv₁, hU₁_sub, hU₁_o, h0U₁, hV₁_o, h0V₁, hV₁_sub, hdiff_h₁, hdiff_hInv₁,
    hmaps_h₁, hmaps_hInv₁, hleft_h₁, hright_h₁, hEq₁⟩ := gE_localBiholo_data pq.1
  obtain ⟨U₂, V₂, h₂, hInv₂, hU₂_sub, hU₂_o, h0U₂, hV₂_o, h0V₂, hV₂_sub, hdiff_h₂, hdiff_hInv₂,
    hmaps_h₂, hmaps_hInv₂, hleft_h₂, hright_h₂, hEq₂⟩ := gE_localBiholo_data pq.2
  rw [← hxpq]
  have hgpq' : gPhi_restr (segreHomeo pq) = segreHomeo (gE_restr pq.1, gE_restr pq.2) :=
    (hxpq.symm ▸ hgpq).symm
  let c₁ := prodChart pq
  let c₂_raw := prodChart (gE_restr pq.1, gE_restr pq.2)
  let c₂ : SubmanifoldChart abelianSurface 2 (gPhi_restr (segreHomeo pq)) := {
    idx := c₂_raw.idx
    domain := c₂_raw.domain
    isOpen_domain := c₂_raw.isOpen_domain
    zero_mem := c₂_raw.zero_mem
    φ := c₂_raw.φ
    differentiableOn := c₂_raw.differentiableOn
    immersion := c₂_raw.immersion
    mapsTo := c₂_raw.mapsTo
    map_zero := c₂_raw.map_zero.trans (congrArg Subtype.val hgpq'.symm)
    target := c₂_raw.target
    isOpen_target := c₂_raw.isOpen_target
    toHomeomorph := c₂_raw.toHomeomorph
    toHomeomorph_apply := c₂_raw.toHomeomorph_apply
  }
  let U : Set (Fin 2 → ℂ) := {z | z 0 ∈ U₁ ∧ z 1 ∈ U₂}
  let V : Set (Fin 2 → ℂ) := {z | z 0 ∈ V₁ ∧ z 1 ∈ V₂}
  let H : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z i => if i = 0 then h₁ (z 0) else h₂ (z 1)
  let HInv : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z i => if i = 0 then hInv₁ (z 0) else hInv₂ (z 1)
  have hc1_dom : c₁.domain = {z : Fin 2 → ℂ | z 0 ∈ Metric.ball (0 : ℂ) (mkFermatChartData pq.1).δ ∧
      z 1 ∈ Metric.ball (0 : ℂ) (mkFermatChartData pq.2).δ} := rfl
  have hc2_dom : c₂.domain = {z : Fin 2 → ℂ | z 0 ∈ Metric.ball (0 : ℂ) (mkFermatChartData (gE_restr pq.1)).δ ∧
      z 1 ∈ Metric.ball (0 : ℂ) (mkFermatChartData (gE_restr pq.2)).δ} := rfl
  have hU_sub : U ⊆ c₁.domain := fun z hz => by rw [hc1_dom]; exact ⟨hU₁_sub hz.1, hU₂_sub hz.2⟩
  have hV_sub : V ⊆ c₂.domain := fun z hz => by rw [hc2_dom]; exact ⟨hV₁_sub hz.1, hV₂_sub hz.2⟩
  refine ⟨c₁, c₂, U, V, H, HInv, hU_sub,
    (hU₁_o.preimage (continuous_apply (0 : Fin 2))).inter (hU₂_o.preimage (continuous_apply (1 : Fin 2))), ⟨h0U₁, h0U₂⟩,
    (hV₁_o.preimage (continuous_apply (0 : Fin 2))).inter (hV₂_o.preimage (continuous_apply (1 : Fin 2))), ⟨h0V₁, h0V₂⟩,
    hV_sub, ?_, ?_,
    fun z hz => by simp only [V, H, mem_ofPred_eq, ↓reduceIte, Fin.one_eq_zero_iff]; exact ⟨hmaps_h₁ hz.1, hmaps_h₂ hz.2⟩,
    fun z hz => by simp only [U, HInv, mem_ofPred_eq, ↓reduceIte, Fin.one_eq_zero_iff]; exact ⟨hmaps_hInv₁ hz.1, hmaps_hInv₂ hz.2⟩,
    fun z hz => by ext i; fin_cases i <;> simp [H, HInv, hleft_h₁ hz.1, hleft_h₂ hz.2],
    fun z hz => by ext i; fin_cases i <;> simp [H, HInv, hright_h₁ hz.1, hright_h₂ hz.2], ?_⟩
  · intro z hz
    have hd1 : DifferentiableAt ℂ h₁ (z 0) := (hdiff_h₁ (z 0) hz.1).differentiableAt (hU₁_o.mem_nhds hz.1)
    have hd2 : DifferentiableAt ℂ h₂ (z 1) := (hdiff_h₂ (z 1) hz.2).differentiableAt (hU₂_o.mem_nhds hz.2)
    have hd : DifferentiableAt ℂ H z := by
      refine differentiableAt_pi.mpr fun i => ?_
      fin_cases i
      · change DifferentiableAt ℂ (fun w : Fin 2 → ℂ => h₁ (w 0)) z
        exact hd1.comp z (differentiableAt_pi.mp differentiableAt_id 0)
      · change DifferentiableAt ℂ (fun w : Fin 2 → ℂ => h₂ (w 1)) z
        exact hd2.comp z (differentiableAt_pi.mp differentiableAt_id 1)
    exact hd.differentiableWithinAt
  · intro z hz
    have hd1 : DifferentiableAt ℂ hInv₁ (z 0) := (hdiff_hInv₁ (z 0) hz.1).differentiableAt (hV₁_o.mem_nhds hz.1)
    have hd2 : DifferentiableAt ℂ hInv₂ (z 1) := (hdiff_hInv₂ (z 1) hz.2).differentiableAt (hV₂_o.mem_nhds hz.2)
    have hd : DifferentiableAt ℂ HInv z := by
      refine differentiableAt_pi.mpr fun i => ?_
      fin_cases i
      · change DifferentiableAt ℂ (fun w : Fin 2 → ℂ => hInv₁ (w 0)) z
        exact hd1.comp z (differentiableAt_pi.mp differentiableAt_id 0)
      · change DifferentiableAt ℂ (fun w : Fin 2 → ℂ => hInv₂ (w 1)) z
        exact hd2.comp z (differentiableAt_pi.mp differentiableAt_id 1)
    exact hd.differentiableWithinAt
  · intro z hz
    let d₁ := mkFermatChartData pq.1
    let d₂ := mkFermatChartData pq.2
    let d₁' := mkFermatChartData (gE_restr pq.1)
    let d₂' := mkFermatChartData (gE_restr pq.2)
    have h1 := hEq₁ (z 0) hz.1
    have h2 := hEq₂ (z 1) hz.2
    have hleft_seg : affineEmbed c₁.idx (c₁.φ z) =
        segreMap (affineEmbed (d₁.σ 2) (Fin.removeNth (d₁.σ 2) (d₁.γ (z 0))))
                 (affineEmbed (d₂.σ 2) (Fin.removeNth (d₂.σ 2) (d₂.γ (z 1)))) := by
      have hins : Fin.insertNth (segIdx (d₁.σ 2) (d₂.σ 2)) (1 : ℂ)
          (Fin.removeNth (segIdx (d₁.σ 2) (d₂.σ 2)) (segreVec (d₁.γ (z 0)) (d₂.γ (z 1)))) =
          segreVec (d₁.γ (z 0)) (d₂.γ (z 1)) := by
        ext k
        by_cases hk : k = segIdx (d₁.σ 2) (d₂.σ 2)
        · subst hk; simp [segreVec_apply, FermatChartData.γ]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; simp [Fin.removeNth]
      show affineEmbed (segIdx (d₁.σ 2) (d₂.σ 2))
        (Fin.removeNth (segIdx (d₁.σ 2) (d₂.σ 2)) (segreVec (d₁.γ (z 0)) (d₂.γ (z 1)))) = _
      simp only [affineEmbed, hins, d₁.insert_remove_γ, d₂.insert_remove_γ]
      exact (segreMap_mk _ _ _ _).symm
    have hright_seg : affineEmbed c₂.idx (c₂.φ (H z)) =
        segreMap (affineEmbed (d₁'.σ 2) (Fin.removeNth (d₁'.σ 2) (d₁'.γ (h₁ (z 0)))))
                 (affineEmbed (d₂'.σ 2) (Fin.removeNth (d₂'.σ 2) (d₂'.γ (h₂ (z 1))))) := by
      have hins : Fin.insertNth (segIdx (d₁'.σ 2) (d₂'.σ 2)) (1 : ℂ)
          (Fin.removeNth (segIdx (d₁'.σ 2) (d₂'.σ 2)) (segreVec (d₁'.γ (h₁ (z 0))) (d₂'.γ (h₂ (z 1))))) =
          segreVec (d₁'.γ (h₁ (z 0))) (d₂'.γ (h₂ (z 1))) := by
        ext k
        by_cases hk : k = segIdx (d₁'.σ 2) (d₂'.σ 2)
        · subst hk; simp [segreVec_apply, FermatChartData.γ]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; simp [Fin.removeNth]
      have hH0 : H z 0 = h₁ (z 0) := by simp [H]
      have hH1 : H z 1 = h₂ (z 1) := by simp [H]
      show affineEmbed (segIdx (d₁'.σ 2) (d₂'.σ 2))
        (Fin.removeNth (segIdx (d₁'.σ 2) (d₂'.σ 2)) (segreVec (d₁'.γ (H z 0)) (d₂'.γ (H z 1)))) = _
      rw [hH0, hH1]
      simp only [affineEmbed, hins, d₁'.insert_remove_γ, d₂'.insert_remove_γ]
      exact (segreMap_mk _ _ _ _).symm
    change fPhi (affineEmbed c₁.idx (c₁.φ z)) = affineEmbed c₂.idx (c₂.φ (H z))
    rw [hleft_seg, hright_seg, fPhi_segre]
    change segreMap (gE_restr ⟨affineEmbed (d₁.σ 2) (Fin.removeNth (d₁.σ 2) (d₁.γ (z 0))),
        d₁.toChart.mapsTo (fun _ => z 0) (hU₁_sub hz.1)⟩).1
      (gE_restr ⟨affineEmbed (d₂.σ 2) (Fin.removeNth (d₂.σ 2) (d₂.γ (z 1))),
        d₂.toChart.mapsTo (fun _ => z 1) (hU₂_sub hz.2)⟩).1 = _
    rw [h1, h2]

lemma algebraicDimension_empty (n : ℕ) :
    algebraicDimension (∅ : Set (ProjectiveSpace n)) = ⊥ := by
  have : IsEmpty {Y : Set (ProjectiveSpace n) // Y ⊆ ∅ ∧ IsIrreducibleAlgebraic Y} := by
    refine ⟨fun ⟨Y, hsub, hirr⟩ => ?_⟩
    obtain ⟨x, hx⟩ := hirr.2.1
    exact hsub hx
  exact Order.krullDim_eq_bot


lemma isCoveringMap_gE_restr : IsCoveringMap gE_restr :=
  isCoveringMap_of_isLocalBiholomorphism isProjectiveAlgebraic_fermatCurve gE_localBiholo

lemma isCoveringMap_prod_gE : IsCoveringMap (Prod.map gE_restr gE_restr) := by
  have hcov_Phi : IsCoveringMap gPhi_restr :=
    isCoveringMap_of_isLocalBiholomorphism isProjectiveAlgebraic_abelianSurface gPhi_localBiholo
  have heq : Prod.map gE_restr gE_restr = segreHomeo.symm ∘ gPhi_restr ∘ segreHomeo := by
    ext pq
    · have h1 : gPhi_restr (segreHomeo pq) = segreHomeo (gE_restr pq.1, gE_restr pq.2) := by
        apply Subtype.ext
        change fPhi (segreMap pq.1.1 pq.2.1) = segreMap (gE pq.1.1) (gE pq.2.1)
        exact fPhi_segre pq.1.1 pq.2.1
      change (gE_restr pq.1).1 = (segreHomeo.symm (gPhi_restr (segreHomeo pq))).1.1
      rw [h1, segreHomeo.symm_apply_apply]
    · have h1 : gPhi_restr (segreHomeo pq) = segreHomeo (gE_restr pq.1, gE_restr pq.2) := by
        apply Subtype.ext
        change fPhi (segreMap pq.1.1 pq.2.1) = segreMap (gE pq.1.1) (gE pq.2.1)
        exact fPhi_segre pq.1.1 pq.2.1
      change (gE_restr pq.2).1 = (segreHomeo.symm (gPhi_restr (segreHomeo pq))).2.1
      rw [h1, segreHomeo.symm_apply_apply]
  rw [heq]
  exact (hcov_Phi.comp_homeomorph segreHomeo).homeomorph_comp segreHomeo.symm

-- PART D: Singular quotient surface X = (E x E) / mu_3 in CP^4 (Question 2)
-- =========================================================================

/-! Part D1: Primitive cube root of unity and mu_3 action on E and E x E -/

noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

lemma omega3_pow_three : omega3 ^ 3 = 1 := by
  unfold omega3
  rw [← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma omega3_ne_one : omega3 ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  have h1 : omega3.re = Real.cos (2 * Real.pi / 3) := by
    unfold omega3
    have heq : (2 * (Real.pi : ℂ) * Complex.I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.exp_ofReal_mul_I_re]
  rw [h1, Complex.one_re] at hre
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  linarith

lemma omega3_ne_neg_one : omega3 ≠ -1 := by
  intro h
  have := omega3_pow_three
  rw [h] at this
  norm_num at this

lemma omega3_sq_add_omega3_add_one : omega3 ^ 2 + omega3 + 1 = 0 := by
  have h : (omega3 - 1) * (omega3 ^ 2 + omega3 + 1) = 0 := by
    linear_combination omega3_pow_three
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr omega3_ne_one)

lemma omega3_ne_zero : omega3 ≠ 0 := by
  intro h; have := omega3_pow_three; rw [h] at this; norm_num at this

lemma omega3_sq_ne_one : omega3 ^ 2 ≠ 1 := by
  intro h
  have : omega3 = 1 := by
    have h1 := omega3_pow_three
    have h2 : omega3 ^ 3 = omega3 * omega3 ^ 2 := by ring
    rw [h2, h, mul_one] at h1
    exact h1
  exact omega3_ne_one this

lemma omega3_sq_ne_omega3 : omega3 ^ 2 ≠ omega3 := by
  intro h
  have : omega3 * (omega3 - 1) = 0 := by linear_combination h
  exact omega3_ne_one (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left omega3_ne_zero))

lemma cube_eq_one_iff (ζ : ℂ) : ζ ^ 3 = 1 ↔ ζ = 1 ∨ ζ = omega3 ∨ ζ = omega3 ^ 2 := by
  constructor
  · intro h
    have h3 : (ζ - omega3) * (ζ - omega3 ^ 2) = ζ ^ 2 + ζ + 1 := by
      linear_combination -ζ * omega3_sq_add_omega3_add_one + omega3_pow_three
    have hfac' : (ζ - 1) * ((ζ - omega3) * (ζ - omega3 ^ 2)) = 0 := by
      rw [h3]
      linear_combination h
    rcases mul_eq_zero.mp hfac' with h1 | h23
    · exact Or.inl (sub_eq_zero.mp h1)
    · rcases mul_eq_zero.mp h23 with h2 | h3'
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h3'))
  · rintro (rfl | rfl | rfl)
    · norm_num
    · exact omega3_pow_three
    · calc (omega3 ^ 2) ^ 3 = (omega3 ^ 3) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [omega3_pow_three]
        _ = 1 := by norm_num

lemma omega3_pow_mod3 (k : ℕ) : omega3 ^ (k % 3) = omega3 ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, omega3_pow_three, one_pow, one_mul]

lemma omega3_pow_three_mul (r : Fin 3) : (omega3 ^ r.val) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, omega3_pow_three, one_pow]

lemma omega3_pow_ne_zero (r : Fin 3) : omega3 ^ r.val ≠ 0 :=
  pow_ne_zero r.val omega3_ne_zero

lemma omega3_pow_eq_one_iff (r : Fin 3) : omega3 ^ r.val = 1 ↔ r = 0 := by
  fin_cases r
  · simp
  · simp [omega3_ne_one]
  · simp [omega3_ne_one, omega3_ne_neg_one]

lemma omega3_pow_inj {r s : Fin 3} (h : omega3 ^ r.val = omega3 ^ s.val) : r = s := by
  fin_cases r <;> fin_cases s <;>
    simp_all [omega3_ne_one, omega3_ne_neg_one, omega3_sq_ne_omega3,
      omega3_ne_one.symm, omega3_sq_ne_one.symm, omega3_sq_ne_omega3.symm]

noncomputable def rhoVec (r : Fin 3) (v : Coordinates 2) : Coordinates 2 :=
  ![v 0, omega3 ^ r.val * v 1, v 2]

lemma rhoVec_ne_zero (r : Fin 3) {v : Coordinates 2} (hv : v ≠ 0) : rhoVec r v ≠ 0 := by
  intro h0
  apply hv; ext i; fin_cases i
  · exact congrFun h0 0
  · have := congrFun h0 1
    simp only [rhoVec, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (omega3_pow_ne_zero r)
  · exact congrFun h0 2

lemma rhoVec_fermat (r : Fin 3) {v : Coordinates 2} (hv : v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0) :
    rhoVec r v 0 ^ 3 + rhoVec r v 1 ^ 3 + rhoVec r v 2 ^ 3 = 0 := by
  simp only [rhoVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_pow,
    omega3_pow_three_mul, one_mul]
  exact hv

lemma rhoVec_smul (r : Fin 3) (c : ℂ) (v : Coordinates 2) :
    rhoVec r (c • v) = c • rhoVec r v := by
  ext i; fin_cases i <;> (simp only [Pi.smul_apply, smul_eq_mul]; dsimp [rhoVec]; try ring)

lemma rhoVec_zero (v : Coordinates 2) : rhoVec 0 v = v := by
  ext i; fin_cases i <;> simp [rhoVec]

lemma rhoVec_add (r s : Fin 3) (v : Coordinates 2) :
    rhoVec r (rhoVec s v) = rhoVec (r + s) v := by
  ext i; fin_cases i
  · dsimp [rhoVec]
  · dsimp [rhoVec]
    rw [← mul_assoc, ← pow_add]
    congr 1
    have hval : (r + s).val = (r.val + s.val) % 3 := rfl
    rw [hval, omega3_pow_mod3]
  · dsimp [rhoVec]

lemma Gvec_rhoVec (r : Fin 3) (v : Coordinates 2) :
    Gvec (rhoVec r v) = rhoVec r (Gvec v) := by
  ext i
  fin_cases i
  · dsimp [rhoVec]; simp only [Gvec_apply]; dsimp [cyc, rhoVec]
    rw [mul_pow, omega3_pow_three_mul, one_mul]
  · dsimp [rhoVec]; simp only [Gvec_apply]; dsimp [cyc, rhoVec]
    rw [mul_pow, omega3_pow_three_mul, one_mul]
    ring
  · dsimp [rhoVec]; simp only [Gvec_apply]; dsimp [cyc, rhoVec]

noncomputable def rhoP2 (r : Fin 3) (p : ProjectiveSpace 2) : ProjectiveSpace 2 :=
  Projectivization.mk ℂ (rhoVec r p.rep) (rhoVec_ne_zero r p.rep_nonzero)

lemma rhoP2_mk (r : Fin 3) (v : Coordinates 2) (hv : v ≠ 0) :
    rhoP2 r (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ (rhoVec r v) (rhoVec_ne_zero r hv) := by
  unfold rhoP2
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨c, ?_⟩
  rw [← hc, Units.smul_def, Units.smul_def, rhoVec_smul]

lemma continuous_rhoP2 (r : Fin 3) : Continuous (rhoP2 r) := by
  let π : {v : Coordinates 2 // v ≠ 0} → ProjectiveSpace 2 := Projectivization.mk' ℂ
  have hsurj : Function.Surjective π := fun p => ⟨⟨p.rep, p.rep_nonzero⟩, Projectivization.mk_rep p⟩
  have hquot : Topology.IsQuotientMap π := Topology.IsQuotientMap.mk ⟨rfl⟩ hsurj
  rw [hquot.continuous_iff]
  have heq : rhoP2 r ∘ π = π ∘ fun v => ⟨rhoVec r v.1, rhoVec_ne_zero r v.2⟩ := by
    ext v; exact rhoP2_mk r v.1 v.2
  rw [heq]
  refine (continuous_mk' 2).comp (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
  fin_cases i
  · dsimp [rhoVec]; exact (continuous_apply 0).comp continuous_subtype_val
  · dsimp [rhoVec]; exact continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)
  · dsimp [rhoVec]; exact (continuous_apply 2).comp continuous_subtype_val

noncomputable def rhoE (r : Fin 3) (p : fermatCurve) : fermatCurve :=
  ⟨rhoP2 r p.1, by unfold rhoP2; rw [mem_fermatCurve_mk]; exact rhoVec_fermat r p.2⟩

lemma continuous_rhoE (r : Fin 3) : Continuous (rhoE r) :=
  ((continuous_rhoP2 r).comp continuous_subtype_val).subtype_mk _

lemma rhoE_zero (p : fermatCurve) : rhoE 0 p = p := by
  apply Subtype.ext
  show Projectivization.mk ℂ (rhoVec 0 p.1.rep) _ = p.1
  conv_rhs => rw [← Projectivization.mk_rep p.1]
  simp [rhoVec_zero]

lemma rhoE_add (r s : Fin 3) (p : fermatCurve) : rhoE r (rhoE s p) = rhoE (r + s) p := by
  apply Subtype.ext
  change rhoP2 r (Projectivization.mk ℂ (rhoVec s p.1.rep) (rhoVec_ne_zero s p.1.rep_nonzero)) =
    Projectivization.mk ℂ (rhoVec (r + s) p.1.rep) (rhoVec_ne_zero (r + s) p.1.rep_nonzero)
  rw [rhoP2_mk]
  simp [rhoVec_add]

lemma gE_restr_rhoE (r : Fin 3) (p : fermatCurve) :
    gE_restr (rhoE r p) = rhoE r (gE_restr p) := by
  apply Subtype.ext
  change gE (Projectivization.mk ℂ (rhoVec r p.1.rep) (rhoVec_ne_zero r p.1.rep_nonzero)) =
    rhoP2 r (Projectivization.mk ℂ (Gvec p.1.rep) (Gvec_ne_zero p.1.rep_nonzero))
  rw [gE_mk, rhoP2_mk]
  simp [Gvec_rhoVec]

lemma fermat_coords_02_ne_zero {v : Coordinates 2} (hv : v ≠ 0)
    (hE : v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0) : v 0 ≠ 0 ∨ v 2 ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, h2⟩
  rw [h0, h2] at hE
  have h1 : v 1 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by simpa using hE)
  exact hv (by ext i; fin_cases i <;> simp [h0, h1, h2])

lemma rhoE_eq_self_iff {r : Fin 3} (hr : r ≠ 0) (p : fermatCurve) :
    rhoE r p = p ↔ p.1.rep 1 = 0 := by
  constructor
  · intro h
    have hmk : Projectivization.mk ℂ (rhoVec r p.1.rep) (rhoVec_ne_zero r p.1.rep_nonzero) =
        Projectivization.mk ℂ p.1.rep p.1.rep_nonzero := by
      have h1 := congrArg Subtype.val h
      simpa [rhoE, rhoP2, Projectivization.mk_rep] using h1
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
    have hc1 : (c : ℂ) = 1 := by
      rcases fermat_coords_02_ne_zero p.1.rep_nonzero p.2 with h0 | h2
      · have := congrFun hc 0
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, rhoVec, Matrix.cons_val_zero] at this
        have hmul : ((c : ℂ) - 1) * p.1.rep 0 = 0 := by linear_combination this
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h0)
      · have := congrFun hc 2
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, rhoVec, Matrix.cons_val] at this
        have hmul : ((c : ℂ) - 1) * p.1.rep 2 = 0 := by linear_combination this
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h2)
    have h1 := congrFun hc 1
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, hc1, one_mul, rhoVec,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have hmul : (omega3 ^ r.val - 1) * p.1.rep 1 = 0 := by linear_combination -h1
    have hne : omega3 ^ r.val - 1 ≠ 0 := sub_ne_zero.mpr (mt (omega3_pow_eq_one_iff r).mp hr)
    exact (mul_eq_zero.mp hmul).resolve_left hne
  · intro hp1
    apply Subtype.ext
    show Projectivization.mk ℂ (rhoVec r p.1.rep) _ = p.1
    conv_rhs => rw [← Projectivization.mk_rep p.1]
    have heq : rhoVec r p.1.rep = p.1.rep := by
      ext i; fin_cases i <;> simp [rhoVec, hp1]
    simp [heq]

noncomputable def alpha3 (r : Fin 3) (pq : fermatCurve × fermatCurve) : fermatCurve × fermatCurve :=
  (rhoE r pq.1, rhoE (-r) pq.2)

lemma continuous_alpha3 (r : Fin 3) : Continuous (alpha3 r) :=
  ((continuous_rhoE r).comp continuous_fst).prodMk ((continuous_rhoE (-r)).comp continuous_snd)

lemma alpha3_zero (pq : fermatCurve × fermatCurve) : alpha3 0 pq = pq := by
  ext1
  · exact rhoE_zero pq.1
  · change rhoE 0 pq.2 = pq.2; exact rhoE_zero pq.2

lemma alpha3_add (r s : Fin 3) (pq : fermatCurve × fermatCurve) :
    alpha3 r (alpha3 s pq) = alpha3 (r + s) pq := by
  ext1
  · exact rhoE_add r s pq.1
  · change rhoE (-r) (rhoE (-s) pq.2) = rhoE (-(r + s)) pq.2
    rw [rhoE_add, neg_add]

lemma prodMap_gE_alpha3 (r : Fin 3) (pq : fermatCurve × fermatCurve) :
    Prod.map gE_restr gE_restr (alpha3 r pq) = alpha3 r (Prod.map gE_restr gE_restr pq) := by
  ext1
  · exact gE_restr_rhoE r pq.1
  · exact gE_restr_rhoE (-r) pq.2

def fixE : Set fermatCurve := {p | p.1.rep 1 = 0}

def fixSet : Set (fermatCurve × fermatCurve) := {pq | pq.1 ∈ fixE ∧ pq.2 ∈ fixE}

lemma alpha3_eq_self_iff {r : Fin 3} (hr : r ≠ 0) (pq : fermatCurve × fermatCurve) :
    alpha3 r pq = pq ↔ pq ∈ fixSet := by
  rcases pq with ⟨p, q⟩
  have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
  simp only [alpha3, Prod.mk.injEq, rhoE_eq_self_iff hr, rhoE_eq_self_iff hnr, fixSet, fixE,
    mem_ofPred_eq]

lemma alpha3_eq_iff_of_not_mem_fixSet {pq : fermatCurve × fermatCurve} (hpq : pq ∉ fixSet)
    {r s : Fin 3} : alpha3 r pq = alpha3 s pq ↔ r = s := by
  constructor
  · intro h
    have h1 : alpha3 (r - s) pq = pq := by
      have h2 := congrArg (alpha3 (-s)) h
      rw [alpha3_add, alpha3_add, neg_add_cancel, alpha3_zero] at h2
      have h3 : -s + r = r - s := by fin_cases r <;> fin_cases s <;> decide
      rwa [h3] at h2
    by_contra hne
    exact hpq ((alpha3_eq_self_iff (sub_ne_zero.mpr hne) pq).mp h1)
  · rintro rfl; rfl

/-! Part D2: Quotient surface X subset CP^4 and quotient map pi : E x E -> X -/

noncomputable def quotQuad : CoordinatePolynomial 4 := X 0 * X 3 - X 1 * X 2

noncomputable def quotCub : CoordinatePolynomial 4 :=
  X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 + X 3 ^ 3 - X 4 ^ 3

lemma quotQuad_isHomogeneous : quotQuad.IsHomogeneous 2 := by
  unfold quotQuad
  refine IsHomogeneous.sub ?_ ?_
  · simpa using (isHomogeneous_X ℂ (0 : Fin 5)).mul (isHomogeneous_X ℂ (3 : Fin 5))
  · simpa using (isHomogeneous_X ℂ (1 : Fin 5)).mul (isHomogeneous_X ℂ (2 : Fin 5))

lemma quotCub_isHomogeneous : quotCub.IsHomogeneous 3 := by
  unfold quotCub
  refine IsHomogeneous.sub (IsHomogeneous.add (IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_) ?_) ?_
  · simpa using (isHomogeneous_X ℂ (0 : Fin 5)).pow 3
  · simpa using (isHomogeneous_X ℂ (1 : Fin 5)).pow 3
  · simpa using (isHomogeneous_X ℂ (2 : Fin 5)).pow 3
  · simpa using (isHomogeneous_X ℂ (3 : Fin 5)).pow 3
  · simpa using (isHomogeneous_X ℂ (4 : Fin 5)).pow 3

def quotSurface : Set (ProjectiveSpace 4) :=
  {p | p.rep 0 * p.rep 3 = p.rep 1 * p.rep 2 ∧
       p.rep 0 ^ 3 + p.rep 1 ^ 3 + p.rep 2 ^ 3 + p.rep 3 ^ 3 = p.rep 4 ^ 3}

lemma mem_quotSurface_mk (u : Coordinates 4) (hu : u ≠ 0) :
    Projectivization.mk ℂ u hu ∈ quotSurface ↔
      u 0 * u 3 = u 1 * u 2 ∧ u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 + u 3 ^ 3 = u 4 ^ 3 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ u hu
  simp only [quotSurface, mem_ofPred_eq, ← hc, Pi.smul_apply, Units.smul_def, smul_eq_mul, mul_pow]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have h1' : (c : ℂ) ^ 2 * (u 0 * u 3 - u 1 * u 2) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left (pow_ne_zero 2 c.ne_zero))
    · have h2' : (c : ℂ) ^ 3 * (u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 + u 3 ^ 3 - u 4 ^ 3) = 0 := by
        linear_combination h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left (pow_ne_zero 3 c.ne_zero))
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination (c : ℂ) ^ 2 * h1
    · linear_combination (c : ℂ) ^ 3 * h2

lemma isProjectiveAlgebraic_quotSurface : IsProjectiveAlgebraic quotSurface := by
  refine ⟨{quotQuad, quotCub}, ?_, ?_⟩
  · rintro P (rfl | rfl)
    · exact ⟨2, quotQuad_isHomogeneous⟩
    · exact ⟨3, quotCub_isHomogeneous⟩
  · intro u hu
    rw [mem_quotSurface_mk]
    simp [quotQuad, quotCub, sub_eq_zero]

lemma quotSurface_ne_univ : quotSurface ≠ Set.univ := by
  intro h
  let p : ProjectiveSpace 4 :=
    Projectivization.mk ℂ ![1, 0, 0, 0, 0] (fun h0 => by have := congrFun h0 0; simp at this)
  have hp : p ∈ quotSurface := by rw [h]; trivial
  have h2 := ((mem_quotSurface_mk _ _).mp hp).2
  dsimp at h2
  norm_num at h2

def quotVec (u v : Coordinates 2) : Coordinates 4 :=
  ![u 0 * v 0, u 0 * v 2, u 2 * v 0, u 2 * v 2, u 1 * v 1]

lemma quotVec_ne_zero {u v : Coordinates 2} (hu : u ≠ 0) (hv : v ≠ 0)
    (huE : u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 = 0) (hvE : v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0) :
    quotVec u v ≠ 0 := by
  intro h0
  rcases fermat_coords_02_ne_zero hu huE with hu0 | hu2
  · rcases fermat_coords_02_ne_zero hv hvE with hv0 | hv2
    · exact mul_ne_zero hu0 hv0 (congrFun h0 0)
    · exact mul_ne_zero hu0 hv2 (congrFun h0 1)
  · rcases fermat_coords_02_ne_zero hv hvE with hv0 | hv2
    · exact mul_ne_zero hu2 hv0 (congrFun h0 2)
    · exact mul_ne_zero hu2 hv2 (congrFun h0 3)

lemma quotVec_mem_quotSurface {u v : Coordinates 2}
    (huE : u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 = 0) (hvE : v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0) :
    quotVec u v 0 * quotVec u v 3 = quotVec u v 1 * quotVec u v 2 ∧
    quotVec u v 0 ^ 3 + quotVec u v 1 ^ 3 + quotVec u v 2 ^ 3 + quotVec u v 3 ^ 3 =
      quotVec u v 4 ^ 3 := by
  have hu1 : u 1 ^ 3 = -(u 0 ^ 3 + u 2 ^ 3) := by linear_combination huE
  have hv1 : v 1 ^ 3 = -(v 0 ^ 3 + v 2 ^ 3) := by linear_combination hvE
  dsimp [quotVec]
  constructor
  · ring
  · rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hu1, hv1]; ring

noncomputable def quotMap (pq : fermatCurve × fermatCurve) : quotSurface :=
  ⟨Projectivization.mk ℂ (quotVec pq.1.1.rep pq.2.1.rep)
    (quotVec_ne_zero pq.1.1.rep_nonzero pq.2.1.rep_nonzero pq.1.2 pq.2.2),
   (mem_quotSurface_mk _ _).mpr (quotVec_mem_quotSurface pq.1.2 pq.2.2)⟩

lemma quotMap_mk {u v : Coordinates 2} (hu : u ≠ 0) (hv : v ≠ 0)
    (huE : u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 = 0) (hvE : v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0) :
    (quotMap (⟨Projectivization.mk ℂ u hu, (mem_fermatCurve_mk u hu).mpr huE⟩,
      ⟨Projectivization.mk ℂ v hv, (mem_fermatCurve_mk v hv).mpr hvE⟩)).1 =
      Projectivization.mk ℂ (quotVec u v) (quotVec_ne_zero hu hv huE hvE) := by
  obtain ⟨c₁, hc₁⟩ := Projectivization.exists_smul_eq_mk_rep ℂ u hu
  obtain ⟨c₂, hc₂⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  show Projectivization.mk ℂ (quotVec _ _) _ = Projectivization.mk ℂ (quotVec u v) _
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ((c₁ : ℂ) * (c₂ : ℂ)) (mul_ne_zero c₁.ne_zero c₂.ne_zero), ?_⟩
  ext i
  simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, ← hc₁, ← hc₂]
  fin_cases i <;> (dsimp [quotVec]; ring)

lemma continuous_quotMap : Continuous quotMap := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_iff_continuousAt]
  rintro ⟨p, q⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp p.1.rep_nonzero
  obtain ⟨j, hj⟩ := Function.ne_iff.mp q.1.rep_nonzero
  let W : Set (fermatCurve × fermatCurve) :=
    (Subtype.val ⁻¹' affineChartSet 2 i) ×ˢ (Subtype.val ⁻¹' affineChartSet 2 j)
  have hWo : IsOpen W :=
    ((isOpen_affineChartSet 2 i).preimage continuous_subtype_val).prod
      ((isOpen_affineChartSet 2 j).preimage continuous_subtype_val)
  have hpqW : (p, q) ∈ W := ⟨hi, hj⟩
  refine ContinuousOn.continuousAt ?_ (hWo.mem_nhds hpqW)
  rw [continuousOn_iff_continuous_domRestrict]
  have h1ne : ∀ x : W, (Fin.insertNth i (1 : ℂ) (affineChartCoord i x.1.1.1) : Coordinates 2) ≠ 0 :=
    fun x h => by have := congrFun h i; simp at this
  have h2ne : ∀ x : W, (Fin.insertNth j (1 : ℂ) (affineChartCoord j x.1.2.1) : Coordinates 2) ≠ 0 :=
    fun x h => by have := congrFun h j; simp at this
  have h1E : ∀ x : W,
      let u := (Fin.insertNth i (1 : ℂ) (affineChartCoord i x.1.1.1) : Coordinates 2)
      u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 = 0 := by
    intro x
    have hmem : affineEmbed i (affineChartCoord i x.1.1.1) ∈ fermatCurve := by
      rw [affineEmbed_affineChartCoord i x.2.1]; exact x.1.1.2
    exact (mem_fermatCurve_mk _ (h1ne x)).mp hmem
  have h2E : ∀ x : W,
      let v := (Fin.insertNth j (1 : ℂ) (affineChartCoord j x.1.2.1) : Coordinates 2)
      v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0 := by
    intro x
    have hmem : affineEmbed j (affineChartCoord j x.1.2.1) ∈ fermatCurve := by
      rw [affineEmbed_affineChartCoord j x.2.2]; exact x.1.2.2
    exact (mem_fermatCurve_mk _ (h2ne x)).mp hmem
  let liftW : W → {w : Coordinates 4 // w ≠ 0} := fun x =>
    ⟨quotVec (Fin.insertNth i 1 (affineChartCoord i x.1.1.1))
             (Fin.insertNth j 1 (affineChartCoord j x.1.2.1)),
     quotVec_ne_zero (h1ne x) (h2ne x) (h1E x) (h2E x)⟩
  have hc1 : Continuous (fun x : W => (Fin.insertNth i (1 : ℂ) (affineChartCoord i x.1.1.1) : Coordinates 2)) :=
    (continuous_insertNth_one i).comp
      ((continuousOn_affineChartCoord i).comp_continuous
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) (fun x => x.2.1))
  have hc2 : Continuous (fun x : W => (Fin.insertNth j (1 : ℂ) (affineChartCoord j x.1.2.1) : Coordinates 2)) :=
    (continuous_insertNth_one j).comp
      ((continuousOn_affineChartCoord j).comp_continuous
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) (fun x => x.2.2))
  have hlift_cont : Continuous liftW := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    fin_cases k
    · dsimp [quotVec]; exact ((continuous_apply 0).comp hc1).mul ((continuous_apply 0).comp hc2)
    · dsimp [quotVec]; exact ((continuous_apply 0).comp hc1).mul ((continuous_apply 2).comp hc2)
    · dsimp [quotVec]; exact ((continuous_apply 2).comp hc1).mul ((continuous_apply 0).comp hc2)
    · dsimp [quotVec]; exact ((continuous_apply 2).comp hc1).mul ((continuous_apply 2).comp hc2)
    · dsimp [quotVec]; exact ((continuous_apply 1).comp hc1).mul ((continuous_apply 1).comp hc2)
  have heq : W.domRestrict (fun pq : fermatCurve × fermatCurve => (quotMap pq).1) =
      (Projectivization.mk' ℂ) ∘ liftW := by
    ext x
    simp only [domRestrict_apply, Function.comp_apply, Projectivization.mk'_eq_mk, liftW]
    have hp1 : x.1.1 = ⟨Projectivization.mk ℂ _ (h1ne x), (mem_fermatCurve_mk _ (h1ne x)).mpr (h1E x)⟩ :=
      Subtype.ext (affineEmbed_affineChartCoord i x.2.1).symm
    have hq1 : x.1.2 = ⟨Projectivization.mk ℂ _ (h2ne x), (mem_fermatCurve_mk _ (h2ne x)).mpr (h2E x)⟩ :=
      Subtype.ext (affineEmbed_affineChartCoord j x.2.2).symm
    conv_lhs => rw [show x.1 = (x.1.1, x.1.2) from rfl, hp1, hq1]
    exact quotMap_mk (h1ne x) (h2ne x) (h1E x) (h2E x)
  change Continuous (W.domRestrict (fun pq : fermatCurve × fermatCurve => (quotMap pq).1))
  rw [heq]
  exact (continuous_mk' 4).comp hlift_cont

lemma quotMap_alpha3 (r : Fin 3) (pq : fermatCurve × fermatCurve) :
    quotMap (alpha3 r pq) = quotMap pq := by
  apply Subtype.ext
  have h1 : (alpha3 r pq).1 = ⟨Projectivization.mk ℂ (rhoVec r pq.1.1.rep) (rhoVec_ne_zero r pq.1.1.rep_nonzero),
      (mem_fermatCurve_mk _ _).mpr (rhoVec_fermat r pq.1.2)⟩ := rfl
  have h2 : (alpha3 r pq).2 = ⟨Projectivization.mk ℂ (rhoVec (-r) pq.2.1.rep) (rhoVec_ne_zero (-r) pq.2.1.rep_nonzero),
      (mem_fermatCurve_mk _ _).mpr (rhoVec_fermat (-r) pq.2.2)⟩ := rfl
  have hLHS := quotMap_mk (rhoVec_ne_zero r pq.1.1.rep_nonzero) (rhoVec_ne_zero (-r) pq.2.1.rep_nonzero)
    (rhoVec_fermat r pq.1.2) (rhoVec_fermat (-r) pq.2.2)
  change (quotMap ((alpha3 r pq).1, (alpha3 r pq).2)).1 = (quotMap pq).1
  rw [h1, h2, hLHS]
  show Projectivization.mk ℂ (quotVec (rhoVec r pq.1.1.rep) (rhoVec (-r) pq.2.1.rep)) _ =
       Projectivization.mk ℂ (quotVec pq.1.1.rep pq.2.1.rep) _
  have hvec : quotVec (rhoVec r pq.1.1.rep) (rhoVec (-r) pq.2.1.rep) =
      quotVec pq.1.1.rep pq.2.1.rep := by
    ext i
    fin_cases i
    · dsimp [quotVec, rhoVec]
    · dsimp [quotVec, rhoVec]
    · dsimp [quotVec, rhoVec]
    · dsimp [quotVec, rhoVec]
    · dsimp [quotVec, rhoVec]
      have hprod : omega3 ^ r.val * omega3 ^ (-r).val = 1 := by
        rw [← pow_add, ← omega3_pow_mod3]
        have hsum : (r.val + (-r).val) % 3 = 0 := by fin_cases r <;> decide
        rw [hsum, pow_zero]
      linear_combination (pq.1.1.rep 1 * pq.2.1.rep 1) * hprod
  simp [hvec]

lemma quotMap_eq_iff (pq₁ pq₂ : fermatCurve × fermatCurve) :
    quotMap pq₁ = quotMap pq₂ ↔ ∃ r : Fin 3, pq₂ = alpha3 r pq₁ := by
  constructor
  · intro heq
    have hmk : Projectivization.mk ℂ (quotVec pq₁.1.1.rep pq₁.2.1.rep) _ =
        Projectivization.mk ℂ (quotVec pq₂.1.1.rep pq₂.2.1.rep) _ := congrArg Subtype.val heq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
    set x := pq₁.1.1.rep
    set y := pq₁.2.1.rep
    set x' := pq₂.1.1.rep
    set y' := pq₂.2.1.rep
    have h0 : (c : ℂ) * (x' 0 * y' 0) = x 0 * y 0 := congrFun hc 0
    have h1 : (c : ℂ) * (x' 0 * y' 2) = x 0 * y 2 := congrFun hc 1
    have h2 : (c : ℂ) * (x' 2 * y' 0) = x 2 * y 0 := congrFun hc 2
    have h3 : (c : ℂ) * (x' 2 * y' 2) = x 2 * y 2 := congrFun hc 3
    have h4 : (c : ℂ) * (x' 1 * y' 1) = x 1 * y 1 := congrFun hc 4
    have hex_ab : ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ (c : ℂ) * a * b = 1 ∧
        x' 0 = a * x 0 ∧ x' 2 = a * x 2 ∧ y' 0 = b * y 0 ∧ y' 2 = b * y 2 := by
      rcases fermat_coords_02_ne_zero pq₁.1.1.rep_nonzero pq₁.1.2 with hx0 | hx2
      · rcases fermat_coords_02_ne_zero pq₁.2.1.rep_nonzero pq₁.2.2 with hy0 | hy2
        · have hprod : x' 0 * y' 0 ≠ 0 := by
            intro hz; rw [hz, mul_zero] at h0; exact mul_ne_zero hx0 hy0 h0.symm
          have hx'0 : x' 0 ≠ 0 := left_ne_zero_of_mul hprod
          have hy'0 : y' 0 ≠ 0 := right_ne_zero_of_mul hprod
          refine ⟨x' 0 / x 0, y' 0 / y 0, div_ne_zero hx'0 hx0, div_ne_zero hy'0 hy0, ?_,
            (div_mul_cancel₀ _ hx0).symm, ?_, (div_mul_cancel₀ _ hy0).symm, ?_⟩
          · rw [mul_assoc, div_mul_div_comm, mul_div_assoc', div_eq_one_iff_eq (mul_ne_zero hx0 hy0)]
            linear_combination h0
          · have : (c : ℂ) * y' 0 * (x' 2 * x 0 - x' 0 * x 2) = 0 := by
              linear_combination x 0 * h2 - x 2 * h0
            have hdet := (mul_eq_zero.mp this).resolve_left (mul_ne_zero c.ne_zero hy'0)
            rw [div_mul_eq_mul_div, eq_div_iff hx0]; linear_combination hdet
          · have : (c : ℂ) * x' 0 * (y' 2 * y 0 - y' 0 * y 2) = 0 := by
              linear_combination y 0 * h1 - y 2 * h0
            have hdet := (mul_eq_zero.mp this).resolve_left (mul_ne_zero c.ne_zero hx'0)
            rw [div_mul_eq_mul_div, eq_div_iff hy0]; linear_combination hdet
        · have hprod : x' 0 * y' 2 ≠ 0 := by
            intro hz; rw [hz, mul_zero] at h1; exact mul_ne_zero hx0 hy2 h1.symm
          have hx'0 : x' 0 ≠ 0 := left_ne_zero_of_mul hprod
          have hy'2 : y' 2 ≠ 0 := right_ne_zero_of_mul hprod
          refine ⟨x' 0 / x 0, y' 2 / y 2, div_ne_zero hx'0 hx0, div_ne_zero hy'2 hy2, ?_,
            (div_mul_cancel₀ _ hx0).symm, ?_, ?_, (div_mul_cancel₀ _ hy2).symm⟩
          · rw [mul_assoc, div_mul_div_comm, mul_div_assoc', div_eq_one_iff_eq (mul_ne_zero hx0 hy2)]
            linear_combination h1
          · have : (c : ℂ) * y' 2 * (x' 2 * x 0 - x' 0 * x 2) = 0 := by
              linear_combination x 0 * h3 - x 2 * h1
            have hdet := (mul_eq_zero.mp this).resolve_left (mul_ne_zero c.ne_zero hy'2)
            rw [div_mul_eq_mul_div, eq_div_iff hx0]; linear_combination hdet
          · have : (c : ℂ) * x' 0 * (y' 0 * y 2 - y' 2 * y 0) = 0 := by
              linear_combination y 2 * h0 - y 0 * h1
            have hdet := (mul_eq_zero.mp this).resolve_left (mul_ne_zero c.ne_zero hx'0)
            rw [div_mul_eq_mul_div, eq_div_iff hy2]; linear_combination hdet
      · rcases fermat_coords_02_ne_zero pq₁.2.1.rep_nonzero pq₁.2.2 with hy0 | hy2
        · have hprod : x' 2 * y' 0 ≠ 0 := by
            intro hz; rw [hz, mul_zero] at h2; exact mul_ne_zero hx2 hy0 h2.symm
          have hx'2 : x' 2 ≠ 0 := left_ne_zero_of_mul hprod
          have hy'0 : y' 0 ≠ 0 := right_ne_zero_of_mul hprod
          refine ⟨x' 2 / x 2, y' 0 / y 0, div_ne_zero hx'2 hx2, div_ne_zero hy'0 hy0, ?_,
            ?_, (div_mul_cancel₀ _ hx2).symm, (div_mul_cancel₀ _ hy0).symm, ?_⟩
          · rw [mul_assoc, div_mul_div_comm, mul_div_assoc', div_eq_one_iff_eq (mul_ne_zero hx2 hy0)]
            linear_combination h2
          · have : (c : ℂ) * y' 0 * (x' 0 * x 2 - x' 2 * x 0) = 0 := by
              linear_combination x 2 * h0 - x 0 * h2
            have hdet := (mul_eq_zero.mp this).resolve_left (mul_ne_zero c.ne_zero hy'0)
            rw [div_mul_eq_mul_div, eq_div_iff hx2]; linear_combination hdet
          · have : (c : ℂ) * x' 2 * (y' 2 * y 0 - y' 0 * y 2) = 0 := by
              linear_combination y 0 * h3 - y 2 * h2
            have hdet := (mul_eq_zero.mp this).resolve_left (mul_ne_zero c.ne_zero hx'2)
            rw [div_mul_eq_mul_div, eq_div_iff hy0]; linear_combination hdet
        · have hprod : x' 2 * y' 2 ≠ 0 := by
            intro hz; rw [hz, mul_zero] at h3; exact mul_ne_zero hx2 hy2 h3.symm
          have hx'2 : x' 2 ≠ 0 := left_ne_zero_of_mul hprod
          have hy'2 : y' 2 ≠ 0 := right_ne_zero_of_mul hprod
          refine ⟨x' 2 / x 2, y' 2 / y 2, div_ne_zero hx'2 hx2, div_ne_zero hy'2 hy2, ?_,
            ?_, (div_mul_cancel₀ _ hx2).symm, ?_, (div_mul_cancel₀ _ hy2).symm⟩
          · rw [mul_assoc, div_mul_div_comm, mul_div_assoc', div_eq_one_iff_eq (mul_ne_zero hx2 hy2)]
            linear_combination h3
          · have : (c : ℂ) * y' 2 * (x' 0 * x 2 - x' 2 * x 0) = 0 := by
              linear_combination x 2 * h1 - x 0 * h3
            have hdet := (mul_eq_zero.mp this).resolve_left (mul_ne_zero c.ne_zero hy'2)
            rw [div_mul_eq_mul_div, eq_div_iff hx2]; linear_combination hdet
          · have : (c : ℂ) * x' 2 * (y' 0 * y 2 - y' 2 * y 0) = 0 := by
              linear_combination y 2 * h2 - y 0 * h3
            have hdet := (mul_eq_zero.mp this).resolve_left (mul_ne_zero c.ne_zero hx'2)
            rw [div_mul_eq_mul_div, eq_div_iff hy2]; linear_combination hdet
    obtain ⟨a, b, ha, hb, hcab, hx0', hx2', hy0', hy2'⟩ := hex_ab
    have hx1_cub : x' 1 ^ 3 = (a * x 1) ^ 3 := by
      have hE1 : x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3 = 0 := pq₁.1.2
      have hE2 : x' 0 ^ 3 + x' 1 ^ 3 + x' 2 ^ 3 = 0 := pq₂.1.2
      rw [hx0', hx2'] at hE2
      linear_combination hE2 - a ^ 3 * hE1
    have hy1_cub : y' 1 ^ 3 = (b * y 1) ^ 3 := by
      have hE1 : y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = 0 := pq₁.2.2
      have hE2 : y' 0 ^ 3 + y' 1 ^ 3 + y' 2 ^ 3 = 0 := pq₂.2.2
      rw [hy0', hy2'] at hE2
      linear_combination hE2 - b ^ 3 * hE1
    have h4' : x' 1 * y' 1 = (a * x 1) * (b * y 1) := by
      have := congrArg (fun t => a * b * t) h4
      linear_combination this - (x' 1 * y' 1) * hcab
    have hmk_from : ∀ (r : Fin 3), x' 1 = omega3 ^ r.val * (a * x 1) →
        y' 1 = omega3 ^ (-r).val * (b * y 1) → pq₂ = alpha3 r pq₁ := by
      intro r hrx hry
      ext1
      · apply Subtype.ext
        conv_lhs => rw [← Projectivization.mk_rep pq₂.1.1]
        show Projectivization.mk ℂ x' _ = Projectivization.mk ℂ (rhoVec r x) _
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 a ha, ?_⟩
        ext i; fin_cases i
        · dsimp [rhoVec]; exact hx0'.symm
        · dsimp [rhoVec]; rw [hrx]; ring
        · dsimp [rhoVec]; exact hx2'.symm
      · apply Subtype.ext
        conv_lhs => rw [← Projectivization.mk_rep pq₂.2.1]
        show Projectivization.mk ℂ y' _ = Projectivization.mk ℂ (rhoVec (-r) y) _
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 b hb, ?_⟩
        ext i; fin_cases i
        · dsimp [rhoVec]; exact hy0'.symm
        · dsimp [rhoVec]; rw [hry]; ring
        · dsimp [rhoVec]; exact hy2'.symm
    by_cases hx1 : x 1 = 0
    · have hx'1 : x' 1 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by simpa [hx1] using hx1_cub)
      by_cases hy1 : y 1 = 0
      · have hy'1 : y' 1 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by simpa [hy1] using hy1_cub)
        exact ⟨0, hmk_from 0 (by simp [hx1, hx'1]) (by simp [hy1, hy'1])⟩
      · have hby1 : b * y 1 ≠ 0 := mul_ne_zero hb hy1
        have hrat : (y' 1 / (b * y 1)) ^ 3 = 1 := by
          rw [div_pow, hy1_cub, div_self (pow_ne_zero 3 hby1)]
        rcases (cube_eq_one_iff _).mp hrat with hζ | hζ | hζ
        · refine ⟨0, hmk_from 0 (by simp [hx1, hx'1]) ?_⟩
          rw [div_eq_iff hby1] at hζ; simpa using hζ
        · refine ⟨2, hmk_from 2 (by simp [hx1, hx'1]) ?_⟩
          have hv : (-2 : Fin 3).val = 1 := by decide
          rw [hv, pow_one]; rw [div_eq_iff hby1] at hζ; exact hζ
        · refine ⟨1, hmk_from 1 (by simp [hx1, hx'1]) ?_⟩
          have hv : (-1 : Fin 3).val = 2 := by decide
          rw [hv]; rw [div_eq_iff hby1] at hζ; exact hζ
    · have hax1 : a * x 1 ≠ 0 := mul_ne_zero ha hx1
      have hratx : (x' 1 / (a * x 1)) ^ 3 = 1 := by
        rw [div_pow, hx1_cub, div_self (pow_ne_zero 3 hax1)]
      have hex_r : ∃ r : Fin 3, x' 1 = omega3 ^ r.val * (a * x 1) := by
        rcases (cube_eq_one_iff _).mp hratx with hζ | hζ | hζ
        · rw [div_eq_iff hax1] at hζ; exact ⟨0, by simpa using hζ⟩
        · rw [div_eq_iff hax1] at hζ; exact ⟨1, by simpa using hζ⟩
        · rw [div_eq_iff hax1] at hζ; exact ⟨2, by simpa using hζ⟩
      obtain ⟨r, hrx⟩ := hex_r
      refine ⟨r, hmk_from r hrx ?_⟩
      by_cases hy1 : y 1 = 0
      · have hy'1 : y' 1 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by simpa [hy1] using hy1_cub)
        simp [hy1, hy'1]
      · have hprod : omega3 ^ r.val * omega3 ^ (-r).val = 1 := by
          rw [← pow_add, ← omega3_pow_mod3]
          have hsum : (r.val + (-r).val) % 3 = 0 := by fin_cases r <;> decide
          rw [hsum, pow_zero]
        have heq_y : (omega3 ^ r.val * (a * x 1)) * (y' 1 - omega3 ^ (-r).val * (b * y 1)) = 0 := by
          linear_combination h4' - y' 1 * hrx - (a * x 1 * b * y 1) * hprod
        exact sub_eq_zero.mp ((mul_eq_zero.mp heq_y).resolve_left (mul_ne_zero (omega3_pow_ne_zero r) hax1))
  · rintro ⟨r, rfl⟩
    exact (quotMap_alpha3 r pq₁).symm

lemma quotMap_surjective : Function.Surjective quotMap := by
  intro p
  set u := p.1.rep
  have hu : u ≠ 0 := p.1.rep_nonzero
  have hQ : u 0 * u 3 = u 1 * u 2 := p.2.1
  have hC : u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 + u 3 ^ 3 = u 4 ^ 3 := p.2.2
  have h0123 : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 ∨ u 3 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h0, h1, h2, h3⟩
    rw [h0, h1, h2, h3] at hC
    have h4 : u 4 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by simpa using hC.symm)
    exact hu (by ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4])
  have hex_xy : ∃ x0 x2 y0 y2 : ℂ,
      u 0 = x0 * y0 ∧ u 1 = x0 * y2 ∧ u 2 = x2 * y0 ∧ u 3 = x2 * y2 := by
    rcases h0123 with h0 | h1 | h2 | h3
    · refine ⟨u 0, u 2, 1, u 1 / u 0, by ring, (mul_div_cancel₀ _ h0).symm, by ring, ?_⟩
      rw [mul_div_assoc', eq_div_iff h0]; linear_combination hQ
    · refine ⟨u 1, u 3, u 0 / u 1, 1, (mul_div_cancel₀ _ h1).symm, by ring, ?_, by ring⟩
      rw [mul_div_assoc', eq_div_iff h1]; linear_combination -hQ
    · refine ⟨u 0 / u 2, 1, u 2, u 3, (div_mul_cancel₀ _ h2).symm, ?_, by ring, by ring⟩
      rw [div_mul_eq_mul_div, eq_div_iff h2]; linear_combination -hQ
    · refine ⟨u 1 / u 3, 1, u 2, u 3, ?_, (div_mul_cancel₀ _ h3).symm, by ring, by ring⟩
      rw [div_mul_eq_mul_div, eq_div_iff h3]; linear_combination hQ
  obtain ⟨x0, x2, y0, y2, hu0, hu1, hu2, hu3⟩ := hex_xy
  let a : ℂ := -(x0 ^ 3 + x2 ^ 3)
  let b : ℂ := -(y0 ^ 3 + y2 ^ 3)
  have hab_eq : a * b = u 4 ^ 3 := by
    dsimp only [a, b]; rw [← hC, hu0, hu1, hu2, hu3]; ring
  let x1_0 : ℂ := if a = 0 then 0 else cbrt a
  let y1 : ℂ := if b = 0 then 0 else cbrt b
  have hx1_0_cub : x1_0 ^ 3 = a := by
    by_cases ha : a = 0
    · simp [x1_0, ha]
    · simp [x1_0, ha, cbrt_pow_three ha]
  have hy1_cub : y1 ^ 3 = b := by
    by_cases hb : b = 0
    · simp [y1, hb]
    · simp [y1, hb, cbrt_pow_three hb]
  have hex_x1 : ∃ x1 : ℂ, x1 ^ 3 = a ∧ x1 * y1 = u 4 := by
    by_cases hu4 : u 4 = 0
    · have hab0 : a * b = 0 := by simpa [hu4] using hab_eq
      rcases mul_eq_zero.mp hab0 with ha | hb
      · refine ⟨0, by simp [ha], by simp [hu4]⟩
      · refine ⟨x1_0, hx1_0_cub, by simp [y1, hb, hu4]⟩
    · have hxy_ne : x1_0 * y1 ≠ 0 := by
        intro hz
        have : (x1_0 * y1) ^ 3 = 0 := by rw [hz]; norm_num
        rw [mul_pow, hx1_0_cub, hy1_cub, hab_eq] at this
        exact hu4 (pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this)
      let ζ : ℂ := u 4 / (x1_0 * y1)
      have hζ3 : ζ ^ 3 = 1 := by
        simp only [ζ, div_pow, mul_pow, hx1_0_cub, hy1_cub, hab_eq]
        exact div_self (pow_ne_zero 3 hu4)
      refine ⟨ζ * x1_0, ?_, ?_⟩
      · rw [mul_pow, hζ3, one_mul, hx1_0_cub]
      · simp only [ζ]; rw [mul_assoc, div_mul_cancel₀ _ hxy_ne]
  obtain ⟨x1, hx1_cub, hxy1⟩ := hex_x1
  let vx : Coordinates 2 := ![x0, x1, x2]
  let vy : Coordinates 2 := ![y0, y1, y2]
  have hvxE : vx 0 ^ 3 + vx 1 ^ 3 + vx 2 ^ 3 = 0 := by
    simp only [vx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hx1_cub, a]; ring
  have hvyE : vy 0 ^ 3 + vy 1 ^ 3 + vy 2 ^ 3 = 0 := by
    simp only [vy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hy1_cub, b]; ring
  have hvx : vx ≠ 0 := by
    intro h0
    have hx00 : x0 = 0 := congrFun h0 0
    have hx20 : x2 = 0 := congrFun h0 2
    rcases h0123 with h | h | h | h
    · exact h (by simp [hu0, hx00])
    · exact h (by simp [hu1, hx00])
    · exact h (by simp [hu2, hx20])
    · exact h (by simp [hu3, hx20])
  have hvy : vy ≠ 0 := by
    intro h0
    have hy00 : y0 = 0 := congrFun h0 0
    have hy20 : y2 = 0 := congrFun h0 2
    rcases h0123 with h | h | h | h
    · exact h (by simp [hu0, hy00])
    · exact h (by simp [hu1, hy20])
    · exact h (by simp [hu2, hy00])
    · exact h (by simp [hu3, hy20])
  let px : fermatCurve := ⟨Projectivization.mk ℂ vx hvx, (mem_fermatCurve_mk vx hvx).mpr hvxE⟩
  let py : fermatCurve := ⟨Projectivization.mk ℂ vy hvy, (mem_fermatCurve_mk vy hvy).mpr hvyE⟩
  refine ⟨(px, py), Subtype.ext ?_⟩
  rw [quotMap_mk hvx hvy hvxE hvyE]
  have hqeq : quotVec vx vy = u := by
    ext i; fin_cases i
    · dsimp [quotVec, vx, vy]; exact hu0.symm
    · dsimp [quotVec, vx, vy]; exact hu1.symm
    · dsimp [quotVec, vx, vy]; exact hu2.symm
    · dsimp [quotVec, vx, vy]; exact hu3.symm
    · dsimp [quotVec, vx, vy]; exact hxy1
  conv_rhs => rw [← Projectivization.mk_rep p.1]
  simp [hqeq, u]

def proj4Idx : Fin 5 → Fin 9 :=
  ![segIdx 0 0, segIdx 0 2, segIdx 2 0, segIdx 2 2, segIdx 1 1]

noncomputable def pullback4 (P : CoordinatePolynomial 4) : CoordinatePolynomial 8 :=
  MvPolynomial.rename proj4Idx P

lemma pullback4_eval (P : CoordinatePolynomial 4) (u v : Coordinates 2) :
    MvPolynomial.eval (segreVec u v) (pullback4 P) = MvPolynomial.eval (quotVec u v) P := by
  have hfun : segreVec u v ∘ proj4Idx = quotVec u v := by
    ext i; fin_cases i <;> simp [proj4Idx, quotVec, segreVec_apply]
  rw [pullback4, MvPolynomial.eval_rename, hfun]

lemma pullback4_isHomogeneous {P : CoordinatePolynomial 4} {d : ℕ} (hP : P.IsHomogeneous d) :
    (pullback4 P).IsHomogeneous d :=
  hP.rename_isHomogeneous

lemma isIrreducibleAlgebraic_quotSurface : IsIrreducibleAlgebraic quotSurface := by
  refine ⟨isProjectiveAlgebraic_quotSurface, ?_, ?_⟩
  · let p0 : fermatCurve :=
      ⟨Projectivization.mk ℂ ![1, 0, -1] (fun h => by have := congrFun h 0; simp at this),
       (mem_fermatCurve_mk _ _).mpr (by simp; norm_num)⟩
    exact ⟨(quotMap (p0, p0)).1, (quotMap (p0, p0)).2⟩
  · intro A B hA hB hsub
    obtain ⟨SA, hSA_hom, hSA⟩ := hA
    obtain ⟨SB, hSB_hom, hSB⟩ := hB
    let A' : Set (ProjectiveSpace 8) :=
      {z | ∀ P ∈ SA, MvPolynomial.eval z.rep (pullback4 P) = 0}
    let B' : Set (ProjectiveSpace 8) :=
      {z | ∀ P ∈ SB, MvPolynomial.eval z.rep (pullback4 P) = 0}
    have hA'_alg : IsProjectiveAlgebraic A' := by
      refine ⟨pullback4 '' SA, ?_, ?_⟩
      · rintro _ ⟨P, hP, rfl⟩
        obtain ⟨k, hk⟩ := hSA_hom P hP
        exact ⟨k, pullback4_isHomogeneous hk⟩
      · intro z hz
        simp only [A', mem_ofPred_eq, mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz
        constructor
        · intro hall P hP
          obtain ⟨k, hk⟩ := hSA_hom P hP
          have h0 := hall P hP
          rw [← hc, Units.smul_def, eval_smul_hom (pullback4_isHomogeneous hk)] at h0
          exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero k c.ne_zero)
        · intro hall P hP
          obtain ⟨k, hk⟩ := hSA_hom P hP
          rw [← hc, Units.smul_def, eval_smul_hom (pullback4_isHomogeneous hk), hall P hP, mul_zero]
    have hB'_alg : IsProjectiveAlgebraic B' := by
      refine ⟨pullback4 '' SB, ?_, ?_⟩
      · rintro _ ⟨P, hP, rfl⟩
        obtain ⟨k, hk⟩ := hSB_hom P hP
        exact ⟨k, pullback4_isHomogeneous hk⟩
      · intro z hz
        simp only [B', mem_ofPred_eq, mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz
        constructor
        · intro hall P hP
          obtain ⟨k, hk⟩ := hSB_hom P hP
          have h0 := hall P hP
          rw [← hc, Units.smul_def, eval_smul_hom (pullback4_isHomogeneous hk)] at h0
          exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero k c.ne_zero)
        · intro hall P hP
          obtain ⟨k, hk⟩ := hSB_hom P hP
          rw [← hc, Units.smul_def, eval_smul_hom (pullback4_isHomogeneous hk), hall P hP, mul_zero]
    have hsub' : abelianSurface ⊆ A' ∪ B' := by
      rintro _ ⟨⟨p, q⟩, rfl⟩
      rcases hsub (quotMap (p, q)).2 with hmemA | hmemB
      · left
        have hmemA' := (hSA (quotVec p.1.rep q.1.rep)
          (quotVec_ne_zero p.1.rep_nonzero q.1.rep_nonzero p.2 q.2)).mp hmemA
        have : segreMap p.1 q.1 ∈ A' := by
          obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
            (segreVec p.1.rep q.1.rep) (segreVec_ne_zero p.1.rep_nonzero q.1.rep_nonzero)
          intro P hP
          obtain ⟨k, hk⟩ := hSA_hom P hP
          change MvPolynomial.eval (Projectivization.mk ℂ (segreVec p.1.rep q.1.rep) _).rep
            (pullback4 P) = 0
          rw [← hc, Units.smul_def, eval_smul_hom (pullback4_isHomogeneous hk), pullback4_eval,
            hmemA' P hP, mul_zero]
        exact this
      · right
        have hmemB' := (hSB (quotVec p.1.rep q.1.rep)
          (quotVec_ne_zero p.1.rep_nonzero q.1.rep_nonzero p.2 q.2)).mp hmemB
        have : segreMap p.1 q.1 ∈ B' := by
          obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
            (segreVec p.1.rep q.1.rep) (segreVec_ne_zero p.1.rep_nonzero q.1.rep_nonzero)
          intro P hP
          obtain ⟨k, hk⟩ := hSB_hom P hP
          change MvPolynomial.eval (Projectivization.mk ℂ (segreVec p.1.rep q.1.rep) _).rep
            (pullback4 P) = 0
          rw [← hc, Units.smul_def, eval_smul_hom (pullback4_isHomogeneous hk), pullback4_eval,
            hmemB' P hP, mul_zero]
        exact this
    rcases isIrreducibleAlgebraic_abelianSurface.2.2 A' B' hA'_alg hB'_alg hsub' with hA'sub | hB'sub
    · left
      intro y hy
      obtain ⟨pq, hpq⟩ := quotMap_surjective ⟨y, hy⟩
      have hy_eq : y = (quotMap pq).1 := (congrArg Subtype.val hpq).symm
      rw [hy_eq]
      have hsegA : segreMap pq.1.1 pq.2.1 ∈ A' := hA'sub ⟨pq, rfl⟩
      refine (hSA (quotVec pq.1.1.rep pq.2.1.rep)
        (quotVec_ne_zero pq.1.1.rep_nonzero pq.2.1.rep_nonzero pq.1.2 pq.2.2)).mpr ?_
      intro P hP
      obtain ⟨k, hk⟩ := hSA_hom P hP
      have h0 := hsegA P hP
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
        (segreVec pq.1.1.rep pq.2.1.rep) (segreVec_ne_zero pq.1.1.rep_nonzero pq.2.1.rep_nonzero)
      change MvPolynomial.eval (Projectivization.mk ℂ (segreVec pq.1.1.rep pq.2.1.rep) _).rep
        (pullback4 P) = 0 at h0
      rw [← hc, Units.smul_def, eval_smul_hom (pullback4_isHomogeneous hk), pullback4_eval] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero k c.ne_zero)
    · right
      intro y hy
      obtain ⟨pq, hpq⟩ := quotMap_surjective ⟨y, hy⟩
      have hy_eq : y = (quotMap pq).1 := (congrArg Subtype.val hpq).symm
      rw [hy_eq]
      have hsegB : segreMap pq.1.1 pq.2.1 ∈ B' := hB'sub ⟨pq, rfl⟩
      refine (hSB (quotVec pq.1.1.rep pq.2.1.rep)
        (quotVec_ne_zero pq.1.1.rep_nonzero pq.2.1.rep_nonzero pq.1.2 pq.2.2)).mpr ?_
      intro P hP
      obtain ⟨k, hk⟩ := hSB_hom P hP
      have h0 := hsegB P hP
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
        (segreVec pq.1.1.rep pq.2.1.rep) (segreVec_ne_zero pq.1.1.rep_nonzero pq.2.1.rep_nonzero)
      change MvPolynomial.eval (Projectivization.mk ℂ (segreVec pq.1.1.rep pq.2.1.rep) _).rep
        (pullback4 P) = 0 at h0
      rw [← hc, Units.smul_def, eval_smul_hom (pullback4_isHomogeneous hk), pullback4_eval] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero k c.ne_zero)

/-! Part D3: Dimension bounds (dim quotSurface >= 2 and dim singV = 0) -/

lemma isProjectiveAlgebraic_singleton {n : ℕ} (p : ProjectiveSpace n) :
    IsProjectiveAlgebraic ({p} : Set (ProjectiveSpace n)) := by
  let v0 : Coordinates n := p.rep
  refine ⟨{P | ∃ a b : Fin (n + 1), P = C (v0 a) * X b - C (v0 b) * X a}, ?_, ?_⟩
  · rintro P ⟨a, b, rfl⟩
    exact ⟨1, ((isHomogeneous_X ℂ b).C_mul _).sub ((isHomogeneous_X ℂ a).C_mul _)⟩
  · intro z hz
    constructor
    · intro hmem
      have hmk : Projectivization.mk ℂ z hz = Projectivization.mk ℂ v0 p.rep_nonzero := by
        simpa [v0, Projectivization.mk_rep] using mem_singleton_iff.mp hmem
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
      rintro P ⟨a, b, rfl⟩
      have ha := congrFun hc a
      have hb := congrFun hc b
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at ha hb
      simp only [map_sub, map_mul, eval_C, eval_X, ← ha, ← hb]
      ring
    · intro hall
      obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp p.rep_nonzero
      have hza0 : z a₀ ≠ 0 := by
        intro h0
        apply hz; ext b
        have := hall _ ⟨a₀, b, rfl⟩
        simp only [map_sub, map_mul, eval_C, eval_X, h0, mul_zero, sub_zero] at this
        exact (mul_eq_zero.mp this).resolve_left ha₀
      rw [mem_singleton_iff, ← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (z a₀ / v0 a₀) (div_ne_zero hza0 ha₀), ?_⟩
      ext b
      have := hall _ ⟨a₀, b, rfl⟩
      simp only [map_sub, map_mul, eval_C, eval_X] at this
      simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_eq_iff ha₀]
      linear_combination -this

lemma isIrreducibleAlgebraic_singleton {n : ℕ} (p : ProjectiveSpace n) :
    IsIrreducibleAlgebraic ({p} : Set (ProjectiveSpace n)) := by
  refine ⟨isProjectiveAlgebraic_singleton p, singleton_nonempty p, fun A B _ _ hsub => ?_⟩
  rcases hsub (mem_singleton p) with hA | hB
  · exact Or.inl (singleton_subset_iff.mpr hA)
  · exact Or.inr (singleton_subset_iff.mpr hB)

lemma isProjectiveAlgebraic_union {n : ℕ} {A B : Set (ProjectiveSpace n)}
    (hA : IsProjectiveAlgebraic A) (hB : IsProjectiveAlgebraic B) :
    IsProjectiveAlgebraic (A ∪ B) := by
  obtain ⟨SA, hSA_hom, hSA⟩ := hA
  obtain ⟨SB, hSB_hom, hSB⟩ := hB
  refine ⟨{R | ∃ P ∈ SA, ∃ Q ∈ SB, R = P * Q}, ?_, ?_⟩
  · rintro _ ⟨P, hP, Q, hQ, rfl⟩
    obtain ⟨k₁, hk₁⟩ := hSA_hom P hP
    obtain ⟨k₂, hk₂⟩ := hSB_hom Q hQ
    exact ⟨k₁ + k₂, hk₁.mul hk₂⟩
  · intro v hv
    constructor
    · rintro (hmemA | hmemB) _ ⟨P, hP, Q, hQ, rfl⟩
      · rw [map_mul, (hSA v hv).mp hmemA P hP, zero_mul]
      · rw [map_mul, (hSB v hv).mp hmemB Q hQ, mul_zero]
    · intro hall
      by_cases hmemA : Projectivization.mk ℂ v hv ∈ A
      · exact Or.inl hmemA
      · right
        have hnotA : ∃ P ∈ SA, MvPolynomial.eval v P ≠ 0 := by
          by_contra h; push Not at h; exact hmemA ((hSA v hv).mpr h)
        obtain ⟨P, hP, hPne⟩ := hnotA
        refine (hSB v hv).mpr fun Q hQ => ?_
        have h0 := hall (P * Q) ⟨P, hP, Q, hQ, rfl⟩
        rw [map_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_left hPne

lemma isProjectiveAlgebraic_of_finite {n : ℕ} {S : Set (ProjectiveSpace n)} (hS : S.Finite) :
    IsProjectiveAlgebraic S := by
  classical
  rw [← hS.coe_toFinset]
  induction hS.toFinset using Finset.induction_on with
  | empty => simpa using isProjectiveAlgebraic_empty n
  | insert a s _ ih =>
    rw [Finset.coe_insert, ← singleton_union]
    exact isProjectiveAlgebraic_union (isProjectiveAlgebraic_singleton a) ih

lemma algebraicDimension_eq_zero_of_finite_nonempty {n : ℕ} {S : Set (ProjectiveSpace n)}
    (hfin : S.Finite) (hne : S.Nonempty) : algebraicDimension S = 0 := by
  let α := {Y : Set (ProjectiveSpace n) // Y ⊆ S ∧ IsIrreducibleAlgebraic Y}
  have hall_sing : ∀ Y : α, ∃ v, Y.1 = {v} := by
    intro Y
    obtain ⟨v, hv⟩ := Y.2.2.2.1
    have hYfin : Y.1.Finite := hfin.subset Y.2.1
    have hsub : Y.1 ⊆ {v} ∪ (Y.1 \ {v}) := by
      intro x hx
      by_cases hxv : x = v
      · exact Or.inl (mem_singleton_iff.mpr hxv)
      · exact Or.inr ⟨hx, hxv⟩
    rcases Y.2.2.2.2 {v} (Y.1 \ {v}) (isProjectiveAlgebraic_singleton v)
        (isProjectiveAlgebraic_of_finite (hYfin.subset sdiff_subset)) hsub with h1 | h2
    · exact ⟨v, Subset.antisymm h1 (singleton_subset_iff.mpr hv)⟩
    · exact absurd (h2 hv).2 (not_not.mpr rfl)
  apply le_antisymm
  · unfold algebraicDimension Order.krullDim
    refine iSup_le fun L => ?_
    by_contra hgt
    have hpos : 0 < L.length := by
      by_contra h0
      have : L.length = 0 := Nat.eq_zero_of_not_pos h0
      exact hgt (by simp [this])
    have hlt : L ⟨0, Nat.zero_lt_succ _⟩ < L ⟨1, Nat.succ_lt_succ hpos⟩ :=
      L.strictMono (by show (0 : ℕ) < 1; omega)
    obtain ⟨v₀, hv₀⟩ := hall_sing (L ⟨0, Nat.zero_lt_succ _⟩)
    obtain ⟨v₁, hv₁⟩ := hall_sing (L ⟨1, Nat.succ_lt_succ hpos⟩)
    have hss : ({v₀} : Set (ProjectiveSpace n)) ⊂ {v₁} := by
      change (L ⟨0, _⟩).1 ⊂ (L ⟨1, _⟩).1 at hlt
      rwa [hv₀, hv₁] at hlt
    have hv01 : v₀ = v₁ := mem_singleton_iff.mp (hss.1 (mem_singleton v₀))
    subst hv01
    exact ssubset_irrefl _ hss
  · obtain ⟨v₀, hv₀⟩ := hne
    let s0 : α := ⟨{v₀}, singleton_subset_iff.mpr hv₀, isIrreducibleAlgebraic_singleton v₀⟩
    let L : LTSeries α := {
      length := 0
      toFun := fun _ => s0
      step := fun i => Fin.elim0 i
    }
    simpa [algebraicDimension, L] using Order.LTSeries.length_le_krullDim L

def lineL : Set (ProjectiveSpace 4) :=
  {p | p.rep 0 + p.rep 1 = 0 ∧ p.rep 2 + p.rep 3 = 0 ∧ p.rep 4 = 0}

lemma mem_lineL_mk (u : Coordinates 4) (hu : u ≠ 0) :
    Projectivization.mk ℂ u hu ∈ lineL ↔ u 0 + u 1 = 0 ∧ u 2 + u 3 = 0 ∧ u 4 = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ u hu
  simp only [lineL, mem_ofPred_eq, ← hc, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, (mul_eq_zero.mp h3).resolve_left c.ne_zero⟩
    · exact (mul_eq_zero.mp (by linear_combination h1 : (c : ℂ) * (u 0 + u 1) = 0)).resolve_left c.ne_zero
    · exact (mul_eq_zero.mp (by linear_combination h2 : (c : ℂ) * (u 2 + u 3) = 0)).resolve_left c.ne_zero
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination (c : ℂ) * h1, by linear_combination (c : ℂ) * h2, by simp [h3]⟩

lemma isProjectiveAlgebraic_lineL : IsProjectiveAlgebraic lineL := by
  refine ⟨{X 0 + X 1, X 2 + X 3, X 4}, ?_, ?_⟩
  · rintro P (rfl | rfl | rfl)
    · exact ⟨1, (isHomogeneous_X ℂ (0 : Fin 5)).add (isHomogeneous_X ℂ 1)⟩
    · exact ⟨1, (isHomogeneous_X ℂ (2 : Fin 5)).add (isHomogeneous_X ℂ 3)⟩
    · exact ⟨1, isHomogeneous_X ℂ 4⟩
  · intro u hu
    rw [mem_lineL_mk]
    simp

lemma lineL_subset_quotSurface : lineL ⊆ quotSurface := by
  intro p hp
  rcases hp with ⟨h01, h23, h4⟩
  have hu1 : p.rep 1 = -p.rep 0 := eq_neg_of_add_eq_zero_right h01
  have hu3 : p.rep 3 = -p.rep 2 := eq_neg_of_add_eq_zero_right h23
  refine ⟨?_, ?_⟩
  · rw [hu1, hu3]; ring
  · rw [hu1, hu3, h4]; ring

lemma isIrreducibleAlgebraic_lineL : IsIrreducibleAlgebraic lineL := by
  let pt : ℂ → ProjectiveSpace 4 := fun t =>
    Projectivization.mk ℂ ![1, -1, t, -t, 0] (fun h => by have := congrFun h 0; simp at this)
  have hpt_mem : ∀ t : ℂ, pt t ∈ lineL := fun t =>
    (mem_lineL_mk _ _).mpr ⟨by dsimp; norm_num, by dsimp; ring, rfl⟩
  have hzero_or_fin : ∀ {P : CoordinatePolynomial 4} {d : ℕ}, P.IsHomogeneous d →
      (∀ p ∈ lineL, MvPolynomial.eval p.rep P = 0) ∨
      {t : ℂ | MvPolynomial.eval ![1, -1, t, -t, 0] P = 0}.Finite := by
    intro P d hP
    let q : Polynomial ℂ :=
      MvPolynomial.aeval (![1, -1, Polynomial.X, -Polynomial.X, 0] : Fin 5 → Polynomial ℂ) P
    have hq_eval : ∀ t : ℂ, q.eval t = MvPolynomial.eval ![1, -1, t, -t, 0] P := by
      intro t
      have h1 : (Polynomial.aeval t q : ℂ) =
          MvPolynomial.aeval
            (fun i => Polynomial.aeval t
              ((![1, -1, Polynomial.X, -Polynomial.X, 0] : Fin 5 → Polynomial ℂ) i)) P := by
        rw [← MvPolynomial.comp_aeval_apply]
      rw [Polynomial.coe_aeval_eq_eval] at h1
      rw [h1, MvPolynomial.aeval_eq_eval]
      have hfun : (fun i => Polynomial.eval t
          ((![1, -1, Polynomial.X, -Polynomial.X, 0] : Fin 5 → Polynomial ℂ) i)) =
          ![1, -1, t, -t, 0] := by
        ext i; fin_cases i <;> simp
      rw [hfun]
    by_cases hq0 : q = 0
    · left
      have haff : ∀ t : ℂ, MvPolynomial.eval ![1, -1, t, -t, 0] P = 0 := fun t => by
        rw [← hq_eval, hq0, Polynomial.eval_zero]
      intro p hp
      rcases hp with ⟨h01, h23, h4⟩
      have hu1 : p.rep 1 = -p.rep 0 := eq_neg_of_add_eq_zero_right h01
      have hu3 : p.rep 3 = -p.rep 2 := eq_neg_of_add_eq_zero_right h23
      by_cases hp0 : p.rep 0 ≠ 0
      · have hvec : p.rep = p.rep 0 • ![1, -1, p.rep 2 / p.rep 0, -(p.rep 2 / p.rep 0), 0] := by
          ext i; fin_cases i
          · dsimp; ring
          · dsimp; rw [hu1]; ring
          · dsimp; exact (mul_div_cancel₀ _ hp0).symm
          · dsimp; rw [hu3, mul_neg, mul_div_cancel₀ _ hp0]
          · dsimp; rw [h4, mul_zero]
        rw [hvec, eval_smul_hom hP, haff, mul_zero]
      · push Not at hp0
        let γ : ℝ → Coordinates 4 := fun s => ![(s : ℂ), -(s : ℂ), p.rep 2, -p.rep 2, 0]
        have hγ0 : γ 0 = p.rep := by
          ext i; fin_cases i
          · dsimp [γ]; simp [hp0]
          · dsimp [γ]; simp [hu1, hp0]
          · dsimp [γ]
          · dsimp [γ]; exact hu3.symm
          · dsimp [γ]; exact h4.symm
        have hcont : Continuous (fun s : ℝ => MvPolynomial.eval (γ s) P) := by
          refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
          fin_cases i
          · dsimp [γ]; exact Complex.continuous_ofReal
          · dsimp [γ]; exact Complex.continuous_ofReal.neg
          · dsimp [γ]; exact continuous_const
          · dsimp [γ]; exact continuous_const
          · dsimp [γ]; exact continuous_const
        have hlim : Filter.Tendsto (fun s : ℝ => MvPolynomial.eval (γ s) P)
            (nhdsWithin 0 (Ioi 0)) (nhds (MvPolynomial.eval p.rep P)) := by
          have h0 : Filter.Tendsto (fun s : ℝ => MvPolynomial.eval (γ s) P)
              (nhdsWithin 0 (Ioi 0)) (nhds (MvPolynomial.eval (γ 0) P)) :=
            (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          rwa [hγ0] at h0
        have hev : ∀ᶠ s : ℝ in nhdsWithin 0 (Ioi 0), MvPolynomial.eval (γ s) P = 0 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
          have hvec : γ s = (s : ℂ) • ![1, -1, p.rep 2 / (s : ℂ), -(p.rep 2 / (s : ℂ)), 0] := by
            ext i; fin_cases i
            · dsimp [γ]; ring
            · dsimp [γ]; ring
            · dsimp [γ]; exact (mul_div_cancel₀ _ hs0).symm
            · dsimp [γ]; rw [mul_neg, mul_div_cancel₀ _ hs0]
            · dsimp [γ]; ring
          rw [hvec, eval_smul_hom hP, haff, mul_zero]
        exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
    · right
      refine (q.roots.toFinset.finite_toSet).subset fun t ht => ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot]
      rw [hq_eval]; exact ht
  refine ⟨isProjectiveAlgebraic_lineL, ⟨pt 0, hpt_mem 0⟩, fun A B hA hB hsub => ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnotA, hnotB⟩
  obtain ⟨SA, hSA_hom, hSA⟩ := hA
  obtain ⟨SB, hSB_hom, hSB⟩ := hB
  obtain ⟨p₁, hp₁L, hp₁A⟩ := not_subset.mp hnotA
  obtain ⟨p₂, hp₂L, hp₂B⟩ := not_subset.mp hnotB
  have hPA : ∃ P ∈ SA, MvPolynomial.eval p₁.rep P ≠ 0 := by
    by_contra h; push Not at h
    exact hp₁A (by rw [← Projectivization.mk_rep p₁]; exact (hSA _ p₁.rep_nonzero).mpr h)
  have hQB : ∃ Q ∈ SB, MvPolynomial.eval p₂.rep Q ≠ 0 := by
    by_contra h; push Not at h
    exact hp₂B (by rw [← Projectivization.mk_rep p₂]; exact (hSB _ p₂.rep_nonzero).mpr h)
  obtain ⟨P, hP, hPne⟩ := hPA
  obtain ⟨Q, hQ, hQne⟩ := hQB
  obtain ⟨dP, hdP⟩ := hSA_hom P hP
  obtain ⟨dQ, hdQ⟩ := hSB_hom Q hQ
  have hPfin : {t : ℂ | MvPolynomial.eval ![1, -1, t, -t, 0] P = 0}.Finite :=
    (hzero_or_fin hdP).resolve_left (fun hall => hPne (hall p₁ hp₁L))
  have hQfin : {t : ℂ | MvPolynomial.eval ![1, -1, t, -t, 0] Q = 0}.Finite :=
    (hzero_or_fin hdQ).resolve_left (fun hall => hQne (hall p₂ hp₂L))
  obtain ⟨t₀, ht₀⟩ := (Set.infinite_univ.sdiff (hPfin.union hQfin)).nonempty
  rcases hsub (hpt_mem t₀) with hA0 | hB0
  · exact ht₀.2 (Or.inl ((hSA _ _).mp hA0 P hP))
  · exact ht₀.2 (Or.inr ((hSB _ _).mp hB0 Q hQ))

lemma two_le_algebraicDimension_quotSurface :
    (2 : WithBot ℕ∞) ≤ algebraicDimension quotSurface := by
  let pt0 : ProjectiveSpace 4 :=
    Projectivization.mk ℂ ![1, -1, 0, 0, 0] (fun h => by have := congrFun h 0; simp at this)
  let pt1 : ProjectiveSpace 4 :=
    Projectivization.mk ℂ ![0, 0, 1, -1, 0] (fun h => by have := congrFun h 2; simp at this)
  let pt2 : ProjectiveSpace 4 :=
    Projectivization.mk ℂ ![1, 1, 0, 0, cbrt 2] (fun h => by have := congrFun h 0; simp at this)
  have hpt0_L : pt0 ∈ lineL := (mem_lineL_mk _ _).mpr ⟨by dsimp; norm_num, by dsimp; norm_num, rfl⟩
  have hpt1_L : pt1 ∈ lineL := (mem_lineL_mk _ _).mpr ⟨by dsimp; norm_num, by dsimp; norm_num, rfl⟩
  have hpt2_X : pt2 ∈ quotSurface := (mem_quotSurface_mk _ _).mpr ⟨by simp, by
    dsimp; rw [cbrt_pow_three (by norm_num : (2 : ℂ) ≠ 0)]; norm_num⟩
  have hpt1_ne_pt0 : pt1 ≠ pt0 := by
    intro h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h
    have h0 := congrFun hc 0
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
    exact c.ne_zero h0
  have hpt2_not_L : pt2 ∉ lineL := by
    intro h
    have h01 := ((mem_lineL_mk _ _).mp h).1
    dsimp at h01; norm_num at h01
  let α := {Y : Set (ProjectiveSpace 4) // Y ⊆ quotSurface ∧ IsIrreducibleAlgebraic Y}
  let s0 : α := ⟨{pt0}, singleton_subset_iff.mpr (lineL_subset_quotSurface hpt0_L),
    isIrreducibleAlgebraic_singleton pt0⟩
  let s1 : α := ⟨lineL, lineL_subset_quotSurface, isIrreducibleAlgebraic_lineL⟩
  let s2 : α := ⟨quotSurface, Subset.rfl, isIrreducibleAlgebraic_quotSurface⟩
  have h01 : s0 < s1 := lt_of_le_of_ne (singleton_subset_iff.mpr hpt0_L) fun heq => by
    have hset : lineL = {pt0} := (congrArg Subtype.val heq).symm
    exact hpt1_ne_pt0 (mem_singleton_iff.mp (hset ▸ hpt1_L))
  have h12 : s1 < s2 := lt_of_le_of_ne lineL_subset_quotSurface fun heq => by
    have hset : quotSurface = lineL := (congrArg Subtype.val heq).symm
    exact hpt2_not_L (hset ▸ hpt2_X)
  let L : LTSeries α := {
    length := 2
    toFun := ![s0, s1, s2]
    step := fun i => by fin_cases i; exact h01; exact h12
  }
  simpa [algebraicDimension, L] using Order.LTSeries.length_le_krullDim L

/-! Part D4: Degree-4 endomorphism fQuot : CP^4 -> CP^4 preserving quotSurface -/

noncomputable def PsiPoly (i : Fin 5) : CoordinatePolynomial 4 :=
  match i with
  | 0 => X 0 * (X 0 ^ 3 + C 2 * X 1 ^ 3 + C 2 * X 2 ^ 3 + C 4 * X 3 ^ 3)
  | 1 => -(X 1 * (C 2 * X 0 ^ 3 + X 1 ^ 3 + C 4 * X 2 ^ 3 + C 2 * X 3 ^ 3))
  | 2 => -(X 2 * (C 2 * X 0 ^ 3 + C 4 * X 1 ^ 3 + X 2 ^ 3 + C 2 * X 3 ^ 3))
  | 3 => X 3 * (C 4 * X 0 ^ 3 + C 2 * X 1 ^ 3 + C 2 * X 2 ^ 3 + X 3 ^ 3)
  | 4 => X 4 * (X 4 ^ 3 - C 2 * X 1 ^ 3 - C 2 * X 2 ^ 3)

lemma PsiPoly_isHomogeneous (i : Fin 5) : (PsiPoly i).IsHomogeneous 4 := by
  have hX : ∀ j : Fin 5, (X j : CoordinatePolynomial 4).IsHomogeneous 1 := isHomogeneous_X ℂ
  have hX3 : ∀ j : Fin 5, (X j ^ 3 : CoordinatePolynomial 4).IsHomogeneous 3 := fun j => by
    simpa using (hX j).pow 3
  fin_cases i
  · exact (hX 0).mul (((hX3 0).add ((hX3 1).C_mul 2)).add ((hX3 2).C_mul 2) |>.add ((hX3 3).C_mul 4))
  · exact ((hX 1).mul ((((hX3 0).C_mul 2).add (hX3 1)).add ((hX3 2).C_mul 4) |>.add ((hX3 3).C_mul 2))).neg
  · exact ((hX 2).mul ((((hX3 0).C_mul 2).add ((hX3 1).C_mul 4)).add (hX3 2) |>.add ((hX3 3).C_mul 2))).neg
  · exact (hX 3).mul ((((hX3 0).C_mul 4).add ((hX3 1).C_mul 2)).add ((hX3 2).C_mul 2) |>.add (hX3 3))
  · exact (hX 4).mul (((hX3 4).sub ((hX3 1).C_mul 2)).sub ((hX3 2).C_mul 2))

noncomputable def PsiVec (u : Coordinates 4) : Coordinates 4 :=
  fun i => MvPolynomial.eval u (PsiPoly i)

def PsiMat : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![1, 2, 2, 4, 0],
    ![2, 1, 4, 2, 0],
    ![2, 4, 1, 2, 0],
    ![4, 2, 2, 1, 0],
    ![0, -2, -2, 0, 1]]

lemma PsiMat_mod_two : PsiMat.map (Int.castRingHom (ZMod 2)) = 1 := by
  decide

lemma PsiVec_eq_mul_PsiMat (u : Coordinates 4) (i : Fin 5) :
    PsiVec u i = (if i = 1 ∨ i = 2 then -u i else u i) *
      ((PsiMat.map (Int.castRingHom ℂ)).mulVec (fun j => u j ^ 3)) i := by
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.map_apply];
     simp [PsiVec, PsiPoly, PsiMat]; try ring; try tauto)

lemma PsiVec_ne_zero {u : Coordinates 4} (hu : u ≠ 0) : PsiVec u ≠ 0 := by
  classical
  intro h0
  let S := {k : Fin 5 // u k ≠ 0}
  let MS : Matrix S S ℤ := PsiMat.submatrix Subtype.val Subtype.val
  have hMS_mod2 : MS.map (Int.castRingHom (ZMod 2)) = 1 := by
    ext a b
    have h := congrFun (congrFun PsiMat_mod_two a.1) b.1
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.one_apply, MS] at h ⊢
    by_cases hab : a = b
    · subst hab; simpa using h
    · have hne : a.1 ≠ b.1 := fun h1 => hab (Subtype.ext h1)
      simpa [hab, hne] using h
  have hdet_mod2 : (MS.det : ZMod 2) = 1 := by
    have h1 : (Int.castRingHom (ZMod 2)) MS.det = (MS.map (Int.castRingHom (ZMod 2))).det :=
      RingHom.map_det (Int.castRingHom (ZMod 2)) MS
    rw [hMS_mod2, Matrix.det_one] at h1
    simpa using h1
  have hdet_int : MS.det ≠ 0 := by
    intro hd; rw [hd, Int.cast_zero] at hdet_mod2; exact zero_ne_one hdet_mod2
  have hdet_C : (MS.map (Int.castRingHom ℂ)).det ≠ 0 := by
    have h1 : (Int.castRingHom ℂ) MS.det = (MS.map (Int.castRingHom ℂ)).det :=
      RingHom.map_det (Int.castRingHom ℂ) MS
    rw [← h1]; exact Int.cast_ne_zero.mpr hdet_int
  let wS : S → ℂ := fun k => u k.1 ^ 3
  have hmul : (MS.map (Int.castRingHom ℂ)).mulVec wS = 0 := by
    ext a
    have hzero_a : PsiVec u a.1 = 0 := congrFun h0 a.1
    rw [PsiVec_eq_mul_PsiMat] at hzero_a
    have hcoeff_ne : (if a.1 = 1 ∨ a.1 = 2 then -u a.1 else u a.1) ≠ 0 := by
      split_ifs
      · exact neg_ne_zero.mpr a.2
      · exact a.2
    have hfull : ((PsiMat.map (Int.castRingHom ℂ)).mulVec (fun k => u k ^ 3)) a.1 = 0 :=
      (mul_eq_zero.mp hzero_a).resolve_left hcoeff_ne
    refine Eq.trans ?_ hfull
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, MS, wS]
    let gfun : Fin 5 → ℂ := fun k => (Int.castRingHom ℂ) (PsiMat a.1 k) * u k ^ 3
    have hsub : ∑ i : S, gfun i.1 = ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => u k ≠ 0), gfun k :=
      (Finset.sum_subtype (Finset.univ.filter (fun k : Fin 5 => u k ≠ 0)) (fun _ => by simp) gfun).symm
    change ∑ i : S, gfun i.1 = ∑ k : Fin 5, gfun k
    rw [hsub]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro k _ hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
    simp [gfun, hk]
  have hw0 : wS = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_C hmul
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hu
  have := congrFun hw0 ⟨k, hk⟩
  exact hk (pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp this)

noncomputable def fQuot : ProjectiveSpace 4 → ProjectiveSpace 4 :=
  fun p => Projectivization.mk ℂ (PsiVec p.rep) (PsiVec_ne_zero p.rep_nonzero)

lemma fQuot_mk (u : Coordinates 4) (hu : u ≠ 0) :
    fQuot (Projectivization.mk ℂ u hu) = Projectivization.mk ℂ (PsiVec u) (PsiVec_ne_zero hu) := by
  unfold fQuot
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ u hu
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ((c : ℂ) ^ 4) (pow_ne_zero 4 c.ne_zero), ?_⟩
  ext k
  simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, PsiVec]
  rw [← hc, Units.smul_def]
  exact (eval_smul_hom (PsiPoly_isHomogeneous k) (c : ℂ) u).symm

lemma isEndomorphismOfDegree_fQuot : IsEndomorphismOfDegree fQuot 4 :=
  ⟨PsiPoly, PsiPoly_isHomogeneous, fun u hu => ⟨PsiVec_ne_zero hu, fQuot_mk u hu⟩⟩

lemma PsiVec_quotVec {u v : Coordinates 2}
    (huE : u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 = 0) (hvE : v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0) :
    PsiVec (quotVec u v) = quotVec (Gvec u) (Gvec v) := by
  have hu1 : u 1 ^ 3 = -(u 0 ^ 3 + u 2 ^ 3) := by linear_combination huE
  have hv1 : v 1 ^ 3 = -(v 0 ^ 3 + v 2 ^ 3) := by linear_combination hvE
  ext i
  fin_cases i
  · simp only [PsiVec, PsiPoly, map_mul, map_add, map_pow, eval_X, eval_C]
    dsimp [quotVec]; simp only [Gvec_apply]; dsimp [cyc]
    rw [hu1, hv1]; ring
  · simp only [PsiVec, PsiPoly, map_neg, map_mul, map_add, map_pow, eval_X, eval_C]
    dsimp [quotVec]; simp only [Gvec_apply]; dsimp [cyc]
    rw [hu1]; ring
  · simp only [PsiVec, PsiPoly, map_neg, map_mul, map_add, map_pow, eval_X, eval_C]
    dsimp [quotVec]; simp only [Gvec_apply]; dsimp [cyc]
    rw [hv1]; ring
  · simp only [PsiVec, PsiPoly, map_mul, map_add, map_pow, eval_X, eval_C]
    dsimp [quotVec]; simp only [Gvec_apply]; dsimp [cyc]
    ring
  · simp only [PsiVec, PsiPoly, map_mul, map_sub, map_pow, eval_X, eval_C]
    dsimp [quotVec]; simp only [Gvec_apply]; dsimp [cyc]
    rw [mul_pow, hu1, hv1]; ring

lemma fQuot_quotMap (pq : fermatCurve × fermatCurve) :
    fQuot (quotMap pq).1 = (quotMap (gE_restr pq.1, gE_restr pq.2)).1 := by
  have h1 : (gE_restr pq.1) = ⟨Projectivization.mk ℂ (Gvec pq.1.1.rep) (Gvec_ne_zero pq.1.1.rep_nonzero),
      (mem_fermatCurve_mk _ _).mpr (Gvec_maps_fermat pq.1.2)⟩ := rfl
  have h2 : (gE_restr pq.2) = ⟨Projectivization.mk ℂ (Gvec pq.2.1.rep) (Gvec_ne_zero pq.2.1.rep_nonzero),
      (mem_fermatCurve_mk _ _).mpr (Gvec_maps_fermat pq.2.2)⟩ := rfl
  rw [h1, h2, quotMap_mk (Gvec_ne_zero pq.1.1.rep_nonzero) (Gvec_ne_zero pq.2.1.rep_nonzero)
    (Gvec_maps_fermat pq.1.2) (Gvec_maps_fermat pq.2.2)]
  change fQuot (Projectivization.mk ℂ (quotVec pq.1.1.rep pq.2.1.rep) _) = _
  rw [fQuot_mk]
  simp [PsiVec_quotVec pq.1.2 pq.2.2]

lemma fQuot_inv_quotSurface : fQuot '' quotSurface = quotSurface := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨pq, hpq⟩ := quotMap_surjective ⟨x, hx⟩
    have hx_eq : x = (quotMap pq).1 := (congrArg Subtype.val hpq).symm
    rw [hx_eq, fQuot_quotMap]
    exact (quotMap (gE_restr pq.1, gE_restr pq.2)).2
  · intro hy
    obtain ⟨⟨p, q⟩, hpq⟩ := quotMap_surjective ⟨y, hy⟩
    have hp_im : p.1 ∈ gE '' fermatCurve := by rw [gE_surj]; exact p.2
    have hq_im : q.1 ∈ gE '' fermatCurve := by rw [gE_surj]; exact q.2
    obtain ⟨p', hp'E, hp'eq⟩ := hp_im
    obtain ⟨q', hq'E, hq'eq⟩ := hq_im
    refine ⟨(quotMap (⟨p', hp'E⟩, ⟨q', hq'E⟩)).1, (quotMap (⟨p', hp'E⟩, ⟨q', hq'E⟩)).2, ?_⟩
    rw [fQuot_quotMap]
    have hpair : (gE_restr ⟨p', hp'E⟩, gE_restr ⟨q', hq'E⟩) = (p, q) :=
      Prod.ext (Subtype.ext hp'eq) (Subtype.ext hq'eq)
    rw [hpair]
    exact congrArg Subtype.val hpq

noncomputable def gQuot : quotSurface → quotSurface :=
  fun x => ⟨fQuot x.1, by
    simpa only [fQuot_inv_quotSurface] using mem_image_of_mem fQuot x.property⟩

lemma gQuot_quotMap (pq : fermatCurve × fermatCurve) :
    gQuot (quotMap pq) = quotMap (Prod.map gE_restr gE_restr pq) :=
  Subtype.ext (fQuot_quotMap pq)

/-! Part D5: The 9-point singular locus singV and its properties -/

def singV : Set (ProjectiveSpace 4) :=
  quotSurface ∩ {p | p.rep 4 = 0 ∧
    p.rep 0 ^ 3 + p.rep 1 ^ 3 = 0 ∧ p.rep 2 ^ 3 + p.rep 3 ^ 3 = 0 ∧
    p.rep 0 ^ 3 + p.rep 2 ^ 3 = 0 ∧ p.rep 1 ^ 3 + p.rep 3 ^ 3 = 0}

lemma singV_subset_quotSurface : singV ⊆ quotSurface := inter_subset_left

lemma mem_singV_mk (u : Coordinates 4) (hu : u ≠ 0) :
    Projectivization.mk ℂ u hu ∈ singV ↔
      (u 0 * u 3 = u 1 * u 2 ∧ u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 + u 3 ^ 3 = u 4 ^ 3) ∧
      u 4 = 0 ∧ u 0 ^ 3 + u 1 ^ 3 = 0 ∧ u 2 ^ 3 + u 3 ^ 3 = 0 ∧
      u 0 ^ 3 + u 2 ^ 3 = 0 ∧ u 1 ^ 3 + u 3 ^ 3 = 0 := by
  have hQ := mem_quotSurface_mk u hu
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ u hu
  simp only [singV, mem_inter_iff, hQ, mem_ofPred_eq, ← hc, Pi.smul_apply, Units.smul_def,
    smul_eq_mul, mul_pow]
  have hc3 : (c : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 c.ne_zero
  have hfac : ∀ a b : ℂ, (c : ℂ) ^ 3 * a + (c : ℂ) ^ 3 * b = 0 ↔ a + b = 0 := fun a b => by
    rw [← mul_add, mul_eq_zero]; simp [hc3]
  simp only [mul_eq_zero, c.ne_zero, false_or, hfac]

lemma isProjectiveAlgebraic_singV : IsProjectiveAlgebraic singV := by
  refine ⟨{quotQuad, quotCub, X 4, X 0 ^ 3 + X 1 ^ 3, X 2 ^ 3 + X 3 ^ 3,
      X 0 ^ 3 + X 2 ^ 3, X 1 ^ 3 + X 3 ^ 3}, ?_, ?_⟩
  · have hX3 : ∀ j : Fin 5, (X j ^ 3 : CoordinatePolynomial 4).IsHomogeneous 3 := fun j => by
      simpa using (isHomogeneous_X ℂ j).pow 3
    rintro P (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨2, quotQuad_isHomogeneous⟩
    · exact ⟨3, quotCub_isHomogeneous⟩
    · exact ⟨1, isHomogeneous_X ℂ 4⟩
    · exact ⟨3, (hX3 0).add (hX3 1)⟩
    · exact ⟨3, (hX3 2).add (hX3 3)⟩
    · exact ⟨3, (hX3 0).add (hX3 2)⟩
    · exact ⟨3, (hX3 1).add (hX3 3)⟩
  · intro u hu
    rw [mem_singV_mk]
    simp [quotQuad, quotCub, sub_eq_zero, and_assoc]

lemma quotMap_mem_singV_iff (pq : fermatCurve × fermatCurve) :
    (quotMap pq).1 ∈ singV ↔ pq ∈ fixSet := by
  set x := pq.1.1.rep
  set y := pq.2.1.rep
  have hxE : x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3 = 0 := pq.1.2
  have hyE : y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = 0 := pq.2.2
  change Projectivization.mk ℂ (quotVec x y) _ ∈ singV ↔ x 1 = 0 ∧ y 1 = 0
  rw [mem_singV_mk]
  simp only [quotVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨-, -, h01, h23, h02, h13⟩
    have hy02 : y 0 ^ 3 + y 2 ^ 3 = 0 := by
      rcases fermat_coords_02_ne_zero pq.1.1.rep_nonzero hxE with hx0 | hx2
      · have : x 0 ^ 3 * (y 0 ^ 3 + y 2 ^ 3) = 0 := by linear_combination h01
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hx0)
      · have : x 2 ^ 3 * (y 0 ^ 3 + y 2 ^ 3) = 0 := by linear_combination h23
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hx2)
    have hx02 : x 0 ^ 3 + x 2 ^ 3 = 0 := by
      rcases fermat_coords_02_ne_zero pq.2.1.rep_nonzero hyE with hy0 | hy2
      · have : y 0 ^ 3 * (x 0 ^ 3 + x 2 ^ 3) = 0 := by linear_combination h02
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hy0)
      · have : y 2 ^ 3 * (x 0 ^ 3 + x 2 ^ 3) = 0 := by linear_combination h13
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hy2)
    have hx1 : x 1 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by linear_combination hxE - hx02)
    have hy1 : y 1 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by linear_combination hyE - hy02)
    exact ⟨hx1, hy1⟩
  · rintro ⟨hx1, hy1⟩
    have hx02 : x 0 ^ 3 + x 2 ^ 3 = 0 := by rw [hx1] at hxE; linear_combination hxE
    have hy02 : y 0 ^ 3 + y 2 ^ 3 = 0 := by rw [hy1] at hyE; linear_combination hyE
    refine ⟨quotVec_mem_quotSurface hxE hyE, by simp [hx1], ?_, ?_, ?_, ?_⟩
    · linear_combination x 0 ^ 3 * hy02
    · linear_combination x 2 ^ 3 * hy02
    · linear_combination y 0 ^ 3 * hx02
    · linear_combination y 2 ^ 3 * hx02

lemma fixE_finite : fixE.Finite := by
  let f : Fin 3 → fermatCurve := fun r =>
    ⟨Projectivization.mk ℂ ![1, 0, -(omega3 ^ r.val)]
      (fun h => by have := congrFun h 0; simp at this),
     (mem_fermatCurve_mk _ _).mpr (by
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
         one_pow, zero_pow (by norm_num : 3 ≠ 0), add_zero]
       have h3 : (-(omega3 ^ r.val)) ^ 3 = -((omega3 ^ r.val) ^ 3) := by ring
       rw [h3, omega3_pow_three_mul]; ring)⟩
  refine (Set.finite_range f).subset fun p hp => ?_
  have hp1 : p.1.rep 1 = 0 := hp
  have hp02 : p.1.rep 0 ^ 3 + p.1.rep 2 ^ 3 = 0 := by
    have h : p.1.rep 0 ^ 3 + p.1.rep 1 ^ 3 + p.1.rep 2 ^ 3 = 0 := p.2
    rw [hp1] at h; simpa using h
  have hp0 : p.1.rep 0 ≠ 0 := by
    intro h0
    have hp2 : p.1.rep 2 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by simpa [h0] using hp02)
    exact p.1.rep_nonzero (by ext i; fin_cases i <;> simp [h0, hp1, hp2])
  have hrat : (-(p.1.rep 2 / p.1.rep 0)) ^ 3 = 1 := by
    have h1 : (p.1.rep 2 / p.1.rep 0) ^ 3 = -1 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 3 hp0)]; linear_combination hp02
    calc (-(p.1.rep 2 / p.1.rep 0)) ^ 3 = -((p.1.rep 2 / p.1.rep 0) ^ 3) := by ring
      _ = -(-1) := by rw [h1]
      _ = 1 := by ring
  have hex_r : ∃ r : Fin 3, -(p.1.rep 2 / p.1.rep 0) = omega3 ^ r.val := by
    rcases (cube_eq_one_iff _).mp hrat with h | h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by simpa using h⟩
  obtain ⟨r, hr⟩ := hex_r
  refine ⟨r, Subtype.ext ?_⟩
  conv_rhs => rw [← Projectivization.mk_rep p.1]
  show Projectivization.mk ℂ ![1, 0, -(omega3 ^ r.val)] _ = Projectivization.mk ℂ p.1.rep _
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (p.1.rep 0)⁻¹ (inv_ne_zero hp0), ?_⟩
  ext i; fin_cases i
  · dsimp; exact inv_mul_cancel₀ hp0
  · dsimp; simp [hp1]
  · dsimp; rw [← hr, neg_neg, div_eq_inv_mul]

lemma singV_finite : singV.Finite := by
  have hfix : fixSet.Finite := fixE_finite.prod fixE_finite
  refine ((hfix.image quotMap).image Subtype.val).subset ?_
  intro y hy
  obtain ⟨pq, hpq⟩ := quotMap_surjective ⟨y, singV_subset_quotSurface hy⟩
  have hy_eq : y = (quotMap pq).1 := (congrArg Subtype.val hpq).symm
  have hpq_fix : pq ∈ fixSet := (quotMap_mem_singV_iff pq).mp (hy_eq ▸ hy)
  exact ⟨quotMap pq, ⟨pq, hpq_fix, rfl⟩, hy_eq.symm⟩

lemma singV_nonempty : singV.Nonempty := by
  let p0 : fermatCurve :=
    ⟨Projectivization.mk ℂ ![1, 0, -1] (fun h => by have := congrFun h 0; simp at this),
     (mem_fermatCurve_mk _ _).mpr (by simp; norm_num)⟩
  have hp0 : p0 ∈ fixE := by
    show (Projectivization.mk ℂ ![1, 0, -1] _).rep 1 = 0
    by_contra h
    exact (rep_coord_ne_zero_iff 1 ![1, 0, -1] _).mp h rfl
  exact ⟨(quotMap (p0, p0)).1, (quotMap_mem_singV_iff (p0, p0)).mpr ⟨hp0, hp0⟩⟩

lemma algebraicDimension_singV : algebraicDimension singV = 0 :=
  algebraicDimension_eq_zero_of_finite_nonempty singV_finite singV_nonempty

/-! Part D6: Covering map on X \ singV (singV ∈ CoveringDeletions gQuot) -/

lemma isOpenMap_quotMap : IsOpenMap quotMap := by
  have : CompactSpace (ProjectiveSpace 2) := compactSpace_projectiveSpace 2
  have : T2Space (ProjectiveSpace 4) := t2Space_projectiveSpace 4
  have : CompactSpace fermatCurve :=
    isCompact_iff_compactSpace.mp (isClosed_of_isProjectiveAlgebraic isProjectiveAlgebraic_fermatCurve).isCompact
  have hclosed : IsClosedMap quotMap := continuous_quotMap.isClosedMap
  intro O hO
  let U' : Set (fermatCurve × fermatCurve) := ⋃ r : Fin 3, (alpha3 r) ⁻¹' O
  have hU'_open : IsOpen U' := isOpen_iUnion fun r => hO.preimage (continuous_alpha3 r)
  have hcompl : quotMap '' O = (quotMap '' U'ᶜ)ᶜ := by
    ext y
    simp only [mem_compl_iff, mem_image]
    constructor
    · rintro ⟨a, haO, rfl⟩ ⟨b, hbU', hab⟩
      obtain ⟨r, hr⟩ := (quotMap_eq_iff b a).mp hab
      apply hbU'
      exact mem_iUnion.mpr ⟨r, by simpa [← hr] using haO⟩
    · intro hnot
      obtain ⟨a, rfl⟩ := quotMap_surjective y
      have haU' : a ∈ U' := by
        by_contra haC
        exact hnot ⟨a, haC, rfl⟩
      obtain ⟨r, hr⟩ := mem_iUnion.mp haU'
      exact ⟨alpha3 r a, hr, quotMap_alpha3 r a⟩
  rw [hcompl]
  exact (hclosed U'ᶜ hU'_open.isClosed_compl).isOpen_compl

lemma continuous_gQuot : Continuous gQuot := by
  have : CompactSpace (ProjectiveSpace 2) := compactSpace_projectiveSpace 2
  have : T2Space (ProjectiveSpace 4) := t2Space_projectiveSpace 4
  have : CompactSpace fermatCurve :=
    isCompact_iff_compactSpace.mp (isClosed_of_isProjectiveAlgebraic isProjectiveAlgebraic_fermatCurve).isCompact
  have hclosed : IsClosedMap quotMap := continuous_quotMap.isClosedMap
  rw [continuous_iff_isClosed]
  intro C hC
  have hpre : gQuot ⁻¹' C = quotMap '' (Prod.map gE_restr gE_restr ⁻¹' (quotMap ⁻¹' C)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := quotMap_surjective x
      refine ⟨a, ?_, rfl⟩
      change quotMap (Prod.map gE_restr gE_restr a) ∈ C
      rw [← gQuot_quotMap]; exact hx
    · rintro ⟨a, ha, rfl⟩
      change gQuot (quotMap a) ∈ C
      rw [gQuot_quotMap]; exact ha
  rw [hpre]
  exact hclosed _ ((hC.preimage continuous_quotMap).preimage isCoveringMap_prod_gE.continuous)

lemma gE_restr_fixE_iff (p : fermatCurve) : p ∈ fixE → gE_restr p = p := by
  intro hp
  have hp1 : p.1.rep 1 = 0 := hp
  apply Subtype.ext
  show Projectivization.mk ℂ (Gvec p.1.rep) _ = p.1
  conv_rhs => rw [← Projectivization.mk_rep p.1]
  have hp02 : p.1.rep 0 ^ 3 + p.1.rep 2 ^ 3 = 0 := by
    have h : p.1.rep 0 ^ 3 + p.1.rep 1 ^ 3 + p.1.rep 2 ^ 3 = 0 := p.2
    rw [hp1] at h; simpa using h
  have hp0 : p.1.rep 0 ≠ 0 := by
    intro h0
    have hp2 : p.1.rep 2 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by simpa [h0] using hp02)
    exact p.1.rep_nonzero (by ext i; fin_cases i <;> simp [h0, hp1, hp2])
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 (p.1.rep 0 ^ 3) (pow_ne_zero 3 hp0), ?_⟩
  ext i; fin_cases i
  · simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, Gvec_apply]
    dsimp [cyc]; rw [hp1]; ring
  · simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, Gvec_apply]
    dsimp [cyc]; rw [hp1]; ring
  · simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, Gvec_apply]
    dsimp [cyc]; linear_combination -p.1.rep 2 * hp02

lemma singV_mem_coveringDeletions : singV ∈ CoveringDeletions gQuot := by
  refine ⟨singV_subset_quotSurface, isProjectiveAlgebraic_singV, ?_⟩
  have : T2Space (ProjectiveSpace 2) := t2Space_projectiveSpace 2
  have : T2Space (ProjectiveSpace 4) := t2Space_projectiveSpace 4
  let U : Set quotSurface := (Subtype.val ⁻¹' singV)ᶜ
  let gU : ↥(gQuot ⁻¹' U) → ↥U := U.restrictPreimage gQuot
  have hgU_cont : Continuous gU :=
    (continuous_gQuot.comp continuous_subtype_val).subtype_mk _
  let h : fermatCurve × fermatCurve → fermatCurve × fermatCurve := Prod.map gE_restr gE_restr
  have hh_cov : IsCoveringMap h := isCoveringMap_prod_gE
  have hfix_closed : IsClosed fixSet := by
    have hpre : fixSet = quotMap ⁻¹' (Subtype.val ⁻¹' singV) := by
      ext pq; exact (quotMap_mem_singV_iff pq).symm
    rw [hpre]
    exact ((isClosed_of_isProjectiveAlgebraic isProjectiveAlgebraic_singV).preimage
      continuous_subtype_val).preimage continuous_quotMap
  intro y
  obtain ⟨a₀, ha₀⟩ := quotMap_surjective y.1
  have ha₀_not_fix : a₀ ∉ fixSet := by
    intro hfix
    exact y.2 (by rw [← ha₀]; exact (quotMap_mem_singV_iff a₀).mpr hfix)
  have h01 : a₀ ≠ alpha3 1 a₀ := fun heq => by
    have h1 : alpha3 0 a₀ = alpha3 1 a₀ := by rw [alpha3_zero]; exact heq
    exact absurd ((alpha3_eq_iff_of_not_mem_fixSet ha₀_not_fix).mp h1) (by decide)
  have h02 : a₀ ≠ alpha3 2 a₀ := fun heq => by
    have h1 : alpha3 0 a₀ = alpha3 2 a₀ := by rw [alpha3_zero]; exact heq
    exact absurd ((alpha3_eq_iff_of_not_mem_fixSet ha₀_not_fix).mp h1) (by decide)
  have h12 : alpha3 1 a₀ ≠ alpha3 2 a₀ := fun heq =>
    absurd ((alpha3_eq_iff_of_not_mem_fixSet ha₀_not_fix).mp heq) (by decide)
  obtain ⟨U01, U10, hU01o, hU10o, ha0_01, ha1_10, hdisj01⟩ := t2_separation h01
  obtain ⟨U02, U20, hU02o, hU20o, ha0_02, ha2_20, hdisj02⟩ := t2_separation h02
  obtain ⟨U12, U21, hU12o, hU21o, ha1_12, ha2_21, hdisj12⟩ := t2_separation h12
  let W0 := U01 ∩ U02
  let W1 := U10 ∩ U12
  let W2 := U20 ∩ U21
  let O0 := fixSetᶜ ∩ W0 ∩ (alpha3 1 ⁻¹' W1) ∩ (alpha3 2 ⁻¹' W2)
  have hO0_open : IsOpen O0 :=
    ((hfix_closed.isOpen_compl.inter (hU01o.inter hU02o)).inter
      ((hU10o.inter hU12o).preimage (continuous_alpha3 1))).inter
      ((hU20o.inter hU21o).preimage (continuous_alpha3 2))
  have ha0_O0 : a₀ ∈ O0 := ⟨⟨⟨ha₀_not_fix, ha0_01, ha0_02⟩, ha1_10, ha1_12⟩, ha2_20, ha2_21⟩
  have hO0_disj : ∀ {a : fermatCurve × fermatCurve} {r : Fin 3},
      a ∈ O0 → alpha3 r a ∈ O0 → r = 0 := by
    intro a r ha hra
    fin_cases r
    · rfl
    · exfalso; exact Set.disjoint_left.mp hdisj01 hra.1.1.2.1 ha.1.2.1
    · exfalso; exact Set.disjoint_left.mp hdisj02 hra.1.1.2.2 ha.2.1
  -- Unpack IsEvenlyCovered for h at a0
  obtain ⟨hdisc, U_h, ha0_Uh, hUh_open, -, H_h, hH_fst⟩ := hh_cov a₀
  let I := ↥(h ⁻¹' {a₀})
  have : DiscreteTopology I := hdisc
  let N0 : Set (fermatCurve × fermatCurve) := O0 ∩ U_h
  have hN0_open : IsOpen N0 := hO0_open.inter hUh_open
  have ha0_N0 : a₀ ∈ N0 := ⟨ha0_O0, ha0_Uh⟩
  have hN0_sub_O0 : N0 ⊆ O0 := inter_subset_left
  have hN0_sub_Uh : N0 ⊆ U_h := inter_subset_right
  have hN0_sub_U : quotMap '' N0 ⊆ U := by
    rintro _ ⟨a, haN0, rfl⟩ hmemV
    exact (hN0_sub_O0 haN0).1.1.1 ((quotMap_mem_singV_iff a).mp hmemV)
  let N : Set ↥U := Subtype.val ⁻¹' (quotMap '' N0)
  have hN_open : IsOpen N := (isOpenMap_quotMap _ hN0_open).preimage continuous_subtype_val
  have hy_N : y ∈ N := ⟨a₀, ha0_N0, ha₀⟩
  let M : Set (fermatCurve × fermatCurve) := h ⁻¹' N0
  have hM_open : IsOpen M := hN0_open.preimage hh_cov.continuous
  have hM_maps : ∀ a : M, quotMap a.1 ∈ gQuot ⁻¹' U ∧ gQuot (quotMap a.1) ∈ quotMap '' N0 := by
    intro a
    have hg : gQuot (quotMap a.1) = quotMap (h a.1) := gQuot_quotMap a.1
    have hmem : quotMap (h a.1) ∈ quotMap '' N0 := ⟨h a.1, a.2, rfl⟩
    exact ⟨by show gQuot (quotMap a.1) ∈ U; rw [hg]; exact hN0_sub_U hmem, by rw [hg]; exact hmem⟩
  -- Build eBase : N0 ≃ₜ N
  let fBase : N0 → N := fun a => ⟨⟨quotMap a.1, hN0_sub_U ⟨a.1, a.2, rfl⟩⟩, ⟨a.1, a.2, rfl⟩⟩
  have hfBase_bij : Function.Bijective fBase := by
    constructor
    · intro a₁ a₂ heq
      have hq : quotMap a₁.1 = quotMap a₂.1 := congrArg (fun z => z.1.1) heq
      obtain ⟨r, hr⟩ := (quotMap_eq_iff a₁.1 a₂.1).mp hq
      have hr0 : r = 0 := hO0_disj (hN0_sub_O0 a₁.2) (hr ▸ hN0_sub_O0 a₂.2)
      exact Subtype.ext (by rw [hr, hr0, alpha3_zero])
    · rintro ⟨⟨z, hzU⟩, hzN⟩
      obtain ⟨a, haN0, haz⟩ := hzN
      refine ⟨⟨a, haN0⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      exact haz
  have hfBase_cont : Continuous fBase :=
    ((continuous_quotMap.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hfBase_open : IsOpenMap fBase := by
    intro W hW
    obtain ⟨W', hW'o, rfl⟩ := isOpen_induced_iff.mp hW
    have him : fBase '' (Subtype.val ⁻¹' W') =
        Subtype.val ⁻¹' (Subtype.val ⁻¹' (quotMap '' (W' ∩ N0))) := by
      ext ⟨⟨z, hzU⟩, hzN⟩
      simp only [mem_image, mem_preimage, fBase]
      constructor
      · rintro ⟨⟨a, haN0⟩, haW', heq⟩
        have haz : quotMap a = z := congrArg (fun w => w.1.1) heq
        exact ⟨a, ⟨haW', haN0⟩, haz⟩
      · rintro ⟨a, ⟨haW', haN0⟩, haz⟩
        refine ⟨⟨a, haN0⟩, haW', ?_⟩
        apply Subtype.ext; apply Subtype.ext; exact haz
    rw [him]
    exact ((isOpenMap_quotMap _ (hW'o.inter hN0_open)).preimage continuous_subtype_val).preimage
      continuous_subtype_val
  let eBase : N0 ≃ₜ N := {
    toEquiv := Equiv.ofBijective fBase hfBase_bij
    continuous_toFun := hfBase_cont
    continuous_invFun := by
      rw [continuous_def]
      intro W hW
      have hpre : (Equiv.ofBijective fBase hfBase_bij).symm ⁻¹' W = fBase '' W := by
        ext x; constructor
        · intro hx
          refine ⟨(Equiv.ofBijective fBase hfBase_bij).symm x, hx, ?_⟩
          exact (Equiv.ofBijective fBase hfBase_bij).apply_symm_apply x
        · rintro ⟨a, haW, rfl⟩
          change (Equiv.ofBijective fBase hfBase_bij).symm ((Equiv.ofBijective fBase hfBase_bij) a) ∈ W
          simpa using haW
      change IsOpen ((Equiv.ofBijective fBase hfBase_bij).symm ⁻¹' W)
      rw [hpre]; exact hfBase_open W hW
  }
  -- Build eDom : M ≃ₜ gU ⁻¹' N
  let fDom : M → ↥(gU ⁻¹' N) := fun a =>
    ⟨⟨quotMap a.1, (hM_maps a).1⟩, (hM_maps a).2⟩
  have hfDom_bij : Function.Bijective fDom := by
    constructor
    · intro a₁ a₂ heq
      have hq : quotMap a₁.1 = quotMap a₂.1 := congrArg (fun z => z.1.1) heq
      obtain ⟨r, hr⟩ := (quotMap_eq_iff a₁.1 a₂.1).mp hq
      have hh : h a₂.1 = alpha3 r (h a₁.1) := by rw [hr]; exact prodMap_gE_alpha3 r a₁.1
      have hr0 : r = 0 := hO0_disj (hN0_sub_O0 a₁.2) (hh ▸ hN0_sub_O0 a₂.2)
      exact Subtype.ext (by rw [hr, hr0, alpha3_zero])
    · rintro ⟨⟨x, hxU⟩, hxN⟩
      obtain ⟨b, hbN0, hbq⟩ := hxN
      obtain ⟨a, ha⟩ := quotMap_surjective x
      have hq : quotMap (h a) = quotMap b := by
        rw [← gQuot_quotMap, ha]; exact hbq.symm
      obtain ⟨r, hr⟩ := (quotMap_eq_iff (h a) b).mp hq
      have hmemM : alpha3 r a ∈ M := by
        change Prod.map gE_restr gE_restr (alpha3 r a) ∈ N0
        rw [prodMap_gE_alpha3, ← hr]; exact hbN0
      refine ⟨⟨alpha3 r a, hmemM⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      change quotMap (alpha3 r a) = x
      rw [quotMap_alpha3, ha]
  have hfDom_cont : Continuous fDom :=
    ((continuous_quotMap.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hfDom_open : IsOpenMap fDom := by
    intro W hW
    obtain ⟨W', hW'o, rfl⟩ := isOpen_induced_iff.mp hW
    have him : fDom '' (Subtype.val ⁻¹' W') =
        Subtype.val ⁻¹' (Subtype.val ⁻¹' (quotMap '' (W' ∩ M))) := by
      ext ⟨⟨x, hxU⟩, hxN⟩
      simp only [mem_image, mem_preimage, fDom]
      constructor
      · rintro ⟨⟨a, haM⟩, haW', heq⟩
        have hax : quotMap a = x := congrArg (fun w => w.1.1) heq
        exact ⟨a, ⟨haW', haM⟩, hax⟩
      · rintro ⟨a, ⟨haW', haM⟩, hax⟩
        refine ⟨⟨a, haM⟩, haW', ?_⟩
        apply Subtype.ext; apply Subtype.ext; exact hax
    rw [him]
    exact ((isOpenMap_quotMap _ (hW'o.inter hM_open)).preimage continuous_subtype_val).preimage
      continuous_subtype_val
  let eDom : M ≃ₜ ↥(gU ⁻¹' N) := {
    toEquiv := Equiv.ofBijective fDom hfDom_bij
    continuous_toFun := hfDom_cont
    continuous_invFun := by
      rw [continuous_def]
      intro W hW
      have hpre : (Equiv.ofBijective fDom hfDom_bij).symm ⁻¹' W = fDom '' W := by
        ext x; constructor
        · intro hx
          refine ⟨(Equiv.ofBijective fDom hfDom_bij).symm x, hx, ?_⟩
          exact (Equiv.ofBijective fDom hfDom_bij).apply_symm_apply x
        · rintro ⟨a, haW, rfl⟩
          change (Equiv.ofBijective fDom hfDom_bij).symm ((Equiv.ofBijective fDom hfDom_bij) a) ∈ W
          simpa using haW
      change IsOpen ((Equiv.ofBijective fDom hfDom_bij).symm ⁻¹' W)
      rw [hpre]; exact hfDom_open W hW
  }
  -- Restrict H_h to M = h ⁻¹' N0 ≃ₜ N0 × I
  let eTrivH : M ≃ₜ N0 × I := {
    toFun := fun a => (⟨h a.1, a.2⟩, (H_h ⟨a.1, hN0_sub_Uh a.2⟩).2)
    invFun := fun p => ⟨(H_h.symm (⟨p.1.1, hN0_sub_Uh p.1.2⟩, p.2)).1, by
      have h1 := hH_fst (H_h.symm (⟨p.1.1, hN0_sub_Uh p.1.2⟩, p.2))
      rw [H_h.apply_symm_apply] at h1
      change h (H_h.symm (⟨p.1.1, hN0_sub_Uh p.1.2⟩, p.2)).1 ∈ N0
      rw [← h1]; exact p.1.2⟩
    left_inv := fun a => Subtype.ext (by
      have h1 : (⟨h a.1, hN0_sub_Uh a.2⟩ : U_h) = (H_h ⟨a.1, hN0_sub_Uh a.2⟩).1 :=
        Subtype.ext (hH_fst ⟨a.1, hN0_sub_Uh a.2⟩).symm
      change (H_h.symm (⟨h a.1, hN0_sub_Uh a.2⟩, (H_h ⟨a.1, hN0_sub_Uh a.2⟩).2)).1 = a.1
      rw [h1, Prod.mk.eta, H_h.symm_apply_apply])
    right_inv := fun p => by
      have h1 := hH_fst (H_h.symm (⟨p.1.1, hN0_sub_Uh p.1.2⟩, p.2))
      rw [H_h.apply_symm_apply] at h1
      ext1
      · exact Subtype.ext h1.symm
      · change (H_h (H_h.symm (⟨p.1.1, hN0_sub_Uh p.1.2⟩, p.2))).2 = p.2
        rw [H_h.apply_symm_apply]
    continuous_toFun :=
      ((hh_cov.continuous.comp continuous_subtype_val).subtype_mk fun a : M => a.2).prodMk
        (continuous_snd.comp (H_h.continuous.comp
          (Continuous.subtype_mk (p := fun x => x ∈ h ⁻¹' U_h) continuous_subtype_val
            fun a : M => hN0_sub_Uh a.2)))
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_subtype_val.comp (H_h.symm.continuous.comp
        (Continuous.prodMk
          (Continuous.subtype_mk (p := fun x => x ∈ U_h)
            (continuous_subtype_val.comp continuous_fst) fun p : N0 × I => hN0_sub_Uh p.1.2)
          continuous_snd))
  }
  let eTotal : ↥(gU ⁻¹' N) ≃ₜ N × I :=
    eDom.symm.trans (eTrivH.trans (eBase.prodCongr (Homeomorph.refl I)))
  have heTotal_fst : ∀ x : ↥(gU ⁻¹' N), (eTotal x).1.1 = gU x.1 := by
    intro x
    let a : M := eDom.symm x
    have hxa : eDom a = x := eDom.apply_symm_apply x
    have h1 : (eTotal x).1 = eBase ⟨h a.1, a.2⟩ := rfl
    rw [h1, ← hxa]
    apply Subtype.ext
    change quotMap (h a.1) = gQuot (quotMap a.1)
    exact (gQuot_quotMap a.1).symm
  have hcov_I : IsEvenlyCovered gU y I :=
    ⟨hdisc, N, hy_N, hN_open, hN_open.preimage hgU_cont, eTotal, heTotal_fst⟩
  exact hcov_I.to_isEvenlyCovered_preimage

/-! Part D7: Exact fiber sizes (6 over singV vs 16 over X \ singV) and IsLeast -/

lemma Gvec_fermat_simplified {v : Coordinates 2} (hvE : v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0) :
    Gvec v = ![-(v 0 * (v 0 ^ 3 + 2 * v 2 ^ 3)), v 1 * (v 2 ^ 3 - v 0 ^ 3),
      v 2 * (2 * v 0 ^ 3 + v 2 ^ 3)] := by
  have hv1 : v 1 ^ 3 = -(v 0 ^ 3 + v 2 ^ 3) := by linear_combination hvE
  ext i; fin_cases i
  · simp only [Gvec_apply]; dsimp [cyc]; rw [hv1]; ring
  · simp only [Gvec_apply]; dsimp [cyc]; rw [hv1]; ring
  · simp only [Gvec_apply]; dsimp [cyc]; ring

noncomputable def gE_fiber_fixE (p : fermatCurve) (hp : p ∈ fixE) :
    Option (Fin 3) → fermatCurve :=
  let ζ : ℂ := p.1.rep 2 / p.1.rep 0
  fun o => match o with
  | none => p
  | some r =>
    ⟨Projectivization.mk ℂ ![1, omega3 ^ r.val * cbrt (-2), -ζ]
      (fun h => by have := congrFun h 0; simp at this),
     (mem_fermatCurve_mk _ _).mpr (by
       have hp1 : p.1.rep 1 = 0 := hp
       have hp02 : p.1.rep 0 ^ 3 + p.1.rep 2 ^ 3 = 0 := by
         have h : p.1.rep 0 ^ 3 + p.1.rep 1 ^ 3 + p.1.rep 2 ^ 3 = 0 := p.2
         rw [hp1] at h; simpa using h
       have hp0 : p.1.rep 0 ≠ 0 := by
         intro h0
         have hp2 : p.1.rep 2 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by simpa [h0] using hp02)
         exact p.1.rep_nonzero (by ext i; fin_cases i <;> simp [h0, hp1, hp2])
       have hζ3 : ζ ^ 3 = -1 := by
         simp only [ζ, div_pow]; rw [div_eq_iff (pow_ne_zero 3 hp0)]; linear_combination hp02
       dsimp
       rw [one_pow, mul_pow, omega3_pow_three_mul, one_mul, cbrt_pow_three (by norm_num : (-2 : ℂ) ≠ 0)]
       have hneg : (-ζ) ^ 3 = -(ζ ^ 3) := by ring
       rw [hneg, hζ3]; ring)⟩

lemma gE_fiber_fixE_apply (p : fermatCurve) (hp : p ∈ fixE) (o : Option (Fin 3)) :
    gE_restr (gE_fiber_fixE p hp o) = p := by
  have hp1 : p.1.rep 1 = 0 := hp
  have hp02 : p.1.rep 0 ^ 3 + p.1.rep 2 ^ 3 = 0 := by
    have h : p.1.rep 0 ^ 3 + p.1.rep 1 ^ 3 + p.1.rep 2 ^ 3 = 0 := p.2
    rw [hp1] at h; simpa using h
  have hp0 : p.1.rep 0 ≠ 0 := by
    intro h0
    have hp2 : p.1.rep 2 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by simpa [h0] using hp02)
    exact p.1.rep_nonzero (by ext i; fin_cases i <;> simp [h0, hp1, hp2])
  have hζ3 : (p.1.rep 2 / p.1.rep 0) ^ 3 = -1 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hp0)]; linear_combination hp02
  have hneg : (-(p.1.rep 2 / p.1.rep 0)) ^ 3 = 1 := by
    have h1 : (-(p.1.rep 2 / p.1.rep 0)) ^ 3 = -((p.1.rep 2 / p.1.rep 0) ^ 3) := by ring
    rw [h1, hζ3]; ring
  cases o with
  | none => exact gE_restr_fixE_iff p hp
  | some r =>
    apply Subtype.ext
    show gE (Projectivization.mk ℂ ![1, omega3 ^ r.val * cbrt (-2), -(p.1.rep 2 / p.1.rep 0)] _) = p.1
    rw [gE_mk]
    conv_rhs => rw [← Projectivization.mk_rep p.1]
    rw [Projectivization.mk_eq_mk_iff]
    have h3 : (-3 : ℂ) * (p.1.rep 0)⁻¹ ≠ 0 := mul_ne_zero (by norm_num) (inv_ne_zero hp0)
    refine ⟨Units.mk0 ((-3 : ℂ) * (p.1.rep 0)⁻¹) h3, ?_⟩
    set v : Coordinates 2 := ![1, omega3 ^ r.val * cbrt (-2), -(p.1.rep 2 / p.1.rep 0)]
    have hvE : v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0 := by
      dsimp [v]
      rw [one_pow, mul_pow, omega3_pow_three_mul, one_mul, cbrt_pow_three (by norm_num : (-2 : ℂ) ≠ 0), hneg]; ring
    rw [Gvec_fermat_simplified hvE]
    ext i; fin_cases i
    · dsimp [v]; rw [hneg]; rw [mul_assoc, inv_mul_cancel₀ hp0]; ring
    · dsimp [v]; rw [hneg, hp1]; ring
    · dsimp [v]; rw [hneg]; rw [div_eq_inv_mul]; ring

lemma gE_fiber_fixE_rhoE (p : fermatCurve) (hp : p ∈ fixE) (s : Fin 3) (o : Option (Fin 3)) :
    rhoE s (gE_fiber_fixE p hp o) =
      gE_fiber_fixE p hp (match o with | none => none | some r => some (s + r)) := by
  cases o with
  | none =>
    show rhoE s p = p
    by_cases hs : s = 0
    · subst hs; exact rhoE_zero p
    · exact (rhoE_eq_self_iff hs p).mpr hp
  | some r =>
    apply Subtype.ext
    show rhoP2 s (Projectivization.mk ℂ ![1, omega3 ^ r.val * cbrt (-2), -(p.1.rep 2 / p.1.rep 0)] _) =
      Projectivization.mk ℂ ![1, omega3 ^ (s + r).val * cbrt (-2), -(p.1.rep 2 / p.1.rep 0)] _
    rw [rhoP2_mk]
    have hvec : rhoVec s ![1, omega3 ^ r.val * cbrt (-2), -(p.1.rep 2 / p.1.rep 0)] =
        ![1, omega3 ^ (s + r).val * cbrt (-2), -(p.1.rep 2 / p.1.rep 0)] := by
      ext i; fin_cases i
      · dsimp [rhoVec]
      · dsimp [rhoVec]
        rw [← mul_assoc, ← pow_add]
        have hval : (s + r).val = (s.val + r.val) % 3 := rfl
        rw [hval, omega3_pow_mod3]
      · dsimp [rhoVec]
    simp [hvec]

lemma gE_fiber_fixE_bijective (p : fermatCurve) (hp : p ∈ fixE) :
    Function.Bijective (fun o : Option (Fin 3) =>
      (⟨gE_fiber_fixE p hp o, gE_fiber_fixE_apply p hp o⟩ : gE_restr ⁻¹' {p})) := by
  have hp1 : p.1.rep 1 = 0 := hp
  have hp02 : p.1.rep 0 ^ 3 + p.1.rep 2 ^ 3 = 0 := by
    have h : p.1.rep 0 ^ 3 + p.1.rep 1 ^ 3 + p.1.rep 2 ^ 3 = 0 := p.2
    rw [hp1] at h; simpa using h
  have hp0 : p.1.rep 0 ≠ 0 := by
    intro h0
    have hp2 : p.1.rep 2 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by simpa [h0] using hp02)
    exact p.1.rep_nonzero (by ext i; fin_cases i <;> simp [h0, hp1, hp2])
  have hcbrt_ne : cbrt (-2) ≠ 0 := by
    intro h0; have := cbrt_pow_three (by norm_num : (-2 : ℂ) ≠ 0); rw [h0] at this; norm_num at this
  constructor
  · intro o₁ o₂ heq
    have hval := congrArg (fun z => z.1.1) heq
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some r =>
        exfalso
        have hmk : Projectivization.mk ℂ p.1.rep p.1.rep_nonzero =
            Projectivization.mk ℂ ![1, omega3 ^ r.val * cbrt (-2), -(p.1.rep 2 / p.1.rep 0)]
              (fun h => by have := congrFun h 0; simp at this) := by
          simpa [gE_fiber_fixE, Projectivization.mk_rep] using hval
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
        have h1 := congrFun hc 1
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_zero, hp1] at h1
        exact mul_ne_zero c.ne_zero (mul_ne_zero (omega3_pow_ne_zero r) hcbrt_ne) h1
    | some r₁ =>
      cases o₂ with
      | none =>
        exfalso
        have hmk : Projectivization.mk ℂ ![1, omega3 ^ r₁.val * cbrt (-2), -(p.1.rep 2 / p.1.rep 0)]
            (fun h => by have := congrFun h 0; simp at this) =
            Projectivization.mk ℂ p.1.rep p.1.rep_nonzero := by
          simpa [gE_fiber_fixE, Projectivization.mk_rep] using hval
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
        have h1 := congrFun hc 1
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_zero, hp1, mul_zero] at h1
        exact mul_ne_zero (omega3_pow_ne_zero r₁) hcbrt_ne h1.symm
      | some r₂ =>
        congr 1
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hval
        have h0 := congrFun hc 0
        have h1 := congrFun hc 1
        simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one] at h0 h1
        rw [h0, one_mul] at h1
        exact omega3_pow_inj (mul_right_cancel₀ hcbrt_ne h1.symm)
  · rintro ⟨q, hq⟩
    have hq_eq : gE_restr q = p := hq
    set v := q.1.rep
    have hvE : v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 = 0 := q.2
    have hmk : Projectivization.mk ℂ (Gvec v) (Gvec_ne_zero q.1.rep_nonzero) =
        Projectivization.mk ℂ p.1.rep p.1.rep_nonzero := by
      have := congrArg Subtype.val hq_eq
      simpa [gE_restr, gE, Projectivization.mk_rep] using this
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
    have hG := Gvec_fermat_simplified hvE
    have hG0 : (c : ℂ) * p.1.rep 0 = -(v 0 * (v 0 ^ 3 + 2 * v 2 ^ 3)) := by
      have := congrFun hc 0; rw [hG] at this
      simpa only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_zero] using this
    have hG1 : 0 = v 1 * (v 2 ^ 3 - v 0 ^ 3) := by
      have := congrFun hc 1; rw [hG] at this; simpa [hp1] using this
    have hG2 : (c : ℂ) * p.1.rep 2 = v 2 * (2 * v 0 ^ 3 + v 2 ^ 3) := by
      have := congrFun hc 2; rw [hG] at this
      simpa only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val] using this
    rcases mul_eq_zero.mp hG1.symm with hv1 | hv20
    · refine ⟨none, Subtype.ext (Subtype.ext ?_)⟩
      have hv02 : v 0 ^ 3 + v 2 ^ 3 = 0 := by rw [hv1] at hvE; linear_combination hvE
      have hv0 : v 0 ≠ 0 := by
        intro h0
        have hv2 : v 2 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by simpa [h0] using hv02)
        exact q.1.rep_nonzero (by change v = 0; ext i; fin_cases i <;> simp [h0, hv1, hv2])
      have hc_eq : (c : ℂ) * p.1.rep 0 = v 0 ^ 4 := by linear_combination hG0 - 2 * v 0 * hv02
      have hG2' : (c : ℂ) * p.1.rep 2 = v 2 * v 0 ^ 3 := by linear_combination hG2 + v 2 * hv02
      change p.1 = q.1
      conv_lhs => rw [← Projectivization.mk_rep p.1]
      conv_rhs => rw [← Projectivization.mk_rep q.1]
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (v 0 ^ 3 / (c : ℂ)) (div_ne_zero (pow_ne_zero 3 hv0) c.ne_zero), ?_⟩
      ext i; fin_cases i
      · dsimp; rw [div_mul_eq_mul_div, div_eq_iff c.ne_zero]; linear_combination -hc_eq
      · dsimp; simp [hp1]; right; exact hv1
      · dsimp; rw [div_mul_eq_mul_div, div_eq_iff c.ne_zero]; linear_combination -hG2'
    · have hv23 : v 2 ^ 3 = v 0 ^ 3 := sub_eq_zero.mp hv20
      have hv0 : v 0 ≠ 0 := by
        intro h0
        have hv2 : v 2 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by simpa [h0] using hv23)
        have hv1 : v 1 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by simpa [h0, hv2] using hvE)
        exact q.1.rep_nonzero (by change v = 0; ext i; fin_cases i <;> simp [h0, hv1, hv2])
      have hG0' : (c : ℂ) * p.1.rep 0 = -3 * v 0 ^ 4 := by linear_combination hG0 - 2 * v 0 * hv23
      have hG2' : (c : ℂ) * p.1.rep 2 = 3 * v 2 * v 0 ^ 3 := by linear_combination hG2 + v 2 * hv23
      have hv2_eq : v 2 / v 0 = -(p.1.rep 2 / p.1.rep 0) := by
        have hcross : 3 * v 0 ^ 3 * (v 2 * p.1.rep 0 + v 0 * p.1.rep 2) = 0 := by
          linear_combination p.1.rep 2 * hG0' - p.1.rep 0 * hG2'
        have hsum : v 2 * p.1.rep 0 + v 0 * p.1.rep 2 = 0 :=
          (mul_eq_zero.mp hcross).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hv0))
        rw [div_eq_iff hv0, neg_mul, eq_neg_iff_add_eq_zero, div_mul_eq_mul_div,
          add_div' _ _ _ hp0, div_eq_zero_iff]
        left; linear_combination hsum
      have hv1_cub : (v 1 / (v 0 * cbrt (-2))) ^ 3 = 1 := by
        have h1 : v 1 ^ 3 = -2 * v 0 ^ 3 := by linear_combination hvE - hv23
        rw [div_pow, mul_pow, cbrt_pow_three (by norm_num : (-2 : ℂ) ≠ 0), h1]
        have hd : v 0 ^ 3 * (-2 : ℂ) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hv0) (by norm_num)
        rw [div_eq_one_iff_eq hd]; ring
      have hex_r : ∃ r : Fin 3, v 1 / v 0 = omega3 ^ r.val * cbrt (-2) := by
        rcases (cube_eq_one_iff _).mp hv1_cub with h | h | h
        · refine ⟨0, ?_⟩; rw [div_eq_iff (mul_ne_zero hv0 hcbrt_ne)] at h
          rw [div_eq_iff hv0]; simp [h]; ring
        · refine ⟨1, ?_⟩; rw [div_eq_iff (mul_ne_zero hv0 hcbrt_ne)] at h
          rw [div_eq_iff hv0]; simp [h]; ring
        · refine ⟨2, ?_⟩; rw [div_eq_iff (mul_ne_zero hv0 hcbrt_ne)] at h
          rw [div_eq_iff hv0]; simp [h]; ring
      obtain ⟨r, hr⟩ := hex_r
      refine ⟨some r, Subtype.ext (Subtype.ext ?_)⟩
      conv_rhs => rw [← Projectivization.mk_rep q.1]
      show Projectivization.mk ℂ ![1, omega3 ^ r.val * cbrt (-2), -(p.1.rep 2 / p.1.rep 0)] _ =
        Projectivization.mk ℂ v _
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (v 0)⁻¹ (inv_ne_zero hv0), ?_⟩
      ext i; fin_cases i
      · dsimp; exact inv_mul_cancel₀ hv0
      · dsimp; rw [← hr, div_eq_inv_mul]
      · dsimp; rw [← hv2_eq, div_eq_inv_mul]

lemma fiber_equiv_of_isEvenlyCovered {E X I : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace I] {f : E → X} {x : X} (hcov : IsEvenlyCovered f x I) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, Nonempty ((f ⁻¹' {y} : Set E) ≃ I) := by
  obtain ⟨_, U, hxU, hUo, _, H, hH⟩ := hcov
  refine ⟨U, hUo, hxU, fun y hyU => ⟨{
    toFun := fun e => (H ⟨e.1, by rw [mem_preimage, show f e.1 = y from e.2]; exact hyU⟩).2
    invFun := fun i => ⟨(H.symm (⟨y, hyU⟩, i)).1, by
      have h1 := hH (H.symm (⟨y, hyU⟩, i))
      rw [H.apply_symm_apply] at h1
      exact h1.symm⟩
    left_inv := fun e => Subtype.ext (by
      have h1 : (⟨y, hyU⟩ : U) = (H ⟨e.1, by rw [mem_preimage, show f e.1 = y from e.2]; exact hyU⟩).1 :=
        Subtype.ext (by rw [hH]; exact (show f e.1 = y from e.2).symm)
      change (H.symm (⟨y, hyU⟩, (H ⟨e.1, _⟩).2)).1 = e.1
      rw [h1, Prod.mk.eta, H.symm_apply_apply])
    right_inv := fun i => by
      change (H (H.symm (⟨y, hyU⟩, i))).2 = i
      rw [H.apply_symm_apply]
  }⟩⟩

lemma card_gE_fiber (p : fermatCurve) : Nat.card (gE_restr ⁻¹' {p} : Set fermatCurve) = 4 := by
  have : ConnectedSpace fermatCurve := connectedSpace_fermatCurve
  have hloc : IsLocallyConstant (fun q : fermatCurve => Nat.card (gE_restr ⁻¹' {q} : Set fermatCurve)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro q
    obtain ⟨U, hUo, hqU, hfib⟩ := fiber_equiv_of_isEvenlyCovered (isCoveringMap_gE_restr q)
    obtain ⟨eqq⟩ := hfib q hqU
    filter_upwards [hUo.mem_nhds hqU] with q' hq'
    obtain ⟨eqq'⟩ := hfib q' hq'
    exact Nat.card_congr (eqq'.trans eqq.symm)
  let p0 : fermatCurve :=
    ⟨Projectivization.mk ℂ ![1, 0, -1] (fun h => by have := congrFun h 0; simp at this),
     (mem_fermatCurve_mk _ _).mpr (by simp; norm_num)⟩
  have hp0 : p0 ∈ fixE := by
    show (Projectivization.mk ℂ ![1, 0, -1] _).rep 1 = 0
    by_contra h
    exact (rep_coord_ne_zero_iff 1 ![1, 0, -1] _).mp h rfl
  rw [hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ p) (mem_univ p0)]
  rw [← Nat.card_congr (Equiv.ofBijective _ (gE_fiber_fixE_bijective p0 hp0))]
  simp

lemma card_gQuot_fiber_not_mem_singV {y : quotSurface} (hy : y.1 ∉ singV) :
    Nat.card (gQuot ⁻¹' {y} : Set quotSurface) = 16 := by
  obtain ⟨⟨p, q⟩, hpq⟩ := quotMap_surjective y
  have hnotfix : (p, q) ∉ fixSet := fun hf => hy (hpq ▸ (quotMap_mem_singV_iff (p, q)).mpr hf)
  let h : fermatCurve × fermatCurve → fermatCurve × fermatCurve := Prod.map gE_restr gE_restr
  let φ : (h ⁻¹' {(p, q)} : Set (fermatCurve × fermatCurve)) → (gQuot ⁻¹' {y} : Set quotSurface) :=
    fun a => ⟨quotMap a.1, by
      show gQuot (quotMap a.1) = y
      rw [gQuot_quotMap]
      change quotMap (h a.1) = y
      rw [show h a.1 = (p, q) from a.2, hpq]⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro a₁ a₂ heq
      have hq : quotMap a₁.1 = quotMap a₂.1 := congrArg Subtype.val heq
      obtain ⟨r, hr⟩ := (quotMap_eq_iff a₁.1 a₂.1).mp hq
      have hh : alpha3 0 (p, q) = alpha3 r (p, q) := by
        have h1 : Prod.map gE_restr gE_restr a₁.1 = (p, q) := a₁.2
        have h2 : Prod.map gE_restr gE_restr a₂.1 = (p, q) := a₂.2
        calc alpha3 0 (p, q) = (p, q) := alpha3_zero _
          _ = Prod.map gE_restr gE_restr a₂.1 := h2.symm
          _ = Prod.map gE_restr gE_restr (alpha3 r a₁.1) := by rw [hr]
          _ = alpha3 r (Prod.map gE_restr gE_restr a₁.1) := prodMap_gE_alpha3 r a₁.1
          _ = alpha3 r (p, q) := by rw [h1]
      have hr0 : r = 0 := ((alpha3_eq_iff_of_not_mem_fixSet hnotfix).mp hh).symm
      exact Subtype.ext (by rw [hr, hr0, alpha3_zero])
    · rintro ⟨x, hx⟩
      obtain ⟨a, ha⟩ := quotMap_surjective x
      have hq : quotMap (h a) = quotMap (p, q) := by rw [← gQuot_quotMap, ha, hx, hpq]
      obtain ⟨r, hr⟩ := (quotMap_eq_iff (h a) (p, q)).mp hq
      have hmem : h (alpha3 r a) = (p, q) := by
        change Prod.map gE_restr gE_restr (alpha3 r a) = (p, q)
        rw [prodMap_gE_alpha3, ← hr]
      refine ⟨⟨alpha3 r a, hmem⟩, Subtype.ext ?_⟩
      change quotMap (alpha3 r a) = x
      rw [quotMap_alpha3, ha]
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij)]
  have hprod : (h ⁻¹' {(p, q)} : Set (fermatCurve × fermatCurve)) ≃
      (gE_restr ⁻¹' {p} : Set fermatCurve) × (gE_restr ⁻¹' {q} : Set fermatCurve) := {
    toFun := fun a => (⟨a.1.1, congrArg Prod.fst a.2⟩, ⟨a.1.2, congrArg Prod.snd a.2⟩)
    invFun := fun ab => ⟨(ab.1.1, ab.2.1), Prod.ext ab.1.2 ab.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [Nat.card_congr hprod, Nat.card_prod, card_gE_fiber p, card_gE_fiber q]

lemma card_gQuot_fiber_mem_singV {y : quotSurface} (hy : y.1 ∈ singV) :
    Nat.card (gQuot ⁻¹' {y} : Set quotSurface) = 6 := by
  obtain ⟨⟨p, q⟩, hpq⟩ := quotMap_surjective y
  have hfix : (p, q) ∈ fixSet := (quotMap_mem_singV_iff (p, q)).mp (hpq ▸ hy)
  let rep6 : Fin 6 → Option (Fin 3) × Option (Fin 3) :=
    ![(none, none), (none, some 0), (some 0, none), (some 0, some 0), (some 0, some 1), (some 0, some 2)]
  let ψ : Fin 6 → (gQuot ⁻¹' {y} : Set quotSurface) := fun k =>
    ⟨quotMap (gE_fiber_fixE p hfix.1 (rep6 k).1, gE_fiber_fixE q hfix.2 (rep6 k).2), by
      show gQuot (quotMap _) = y
      rw [gQuot_quotMap]
      have hpair : Prod.map gE_restr gE_restr
          (gE_fiber_fixE p hfix.1 (rep6 k).1, gE_fiber_fixE q hfix.2 (rep6 k).2) = (p, q) :=
        Prod.ext (gE_fiber_fixE_apply p hfix.1 _) (gE_fiber_fixE_apply q hfix.2 _)
      rw [hpair, hpq]⟩
  have hbij : Function.Bijective ψ := by
    have hact : ∀ (r : Fin 3) (o₁ o₂ : Option (Fin 3)),
        alpha3 r (gE_fiber_fixE p hfix.1 o₁, gE_fiber_fixE q hfix.2 o₂) =
        (gE_fiber_fixE p hfix.1 (match o₁ with | none => none | some a => some (r + a)),
         gE_fiber_fixE q hfix.2 (match o₂ with | none => none | some b => some (-r + b))) := fun r o₁ o₂ =>
      Prod.ext (gE_fiber_fixE_rhoE p hfix.1 r o₁) (gE_fiber_fixE_rhoE q hfix.2 (-r) o₂)
    have hinj1 : Function.Injective (gE_fiber_fixE p hfix.1) := fun o₁ o₂ h =>
      (gE_fiber_fixE_bijective p hfix.1).1 (Subtype.ext h)
    have hinj2 : Function.Injective (gE_fiber_fixE q hfix.2) := fun o₁ o₂ h =>
      (gE_fiber_fixE_bijective q hfix.2).1 (Subtype.ext h)
    constructor
    · intro k₁ k₂ heq
      have hq := congrArg Subtype.val heq
      obtain ⟨r, hr⟩ := (quotMap_eq_iff _ _).mp hq
      rw [hact] at hr
      have h1 : (rep6 k₂).1 = (match (rep6 k₁).1 with | none => none | some a => some (r + a)) :=
        hinj1 (congrArg Prod.fst hr)
      have h2 : (rep6 k₂).2 = (match (rep6 k₁).2 with | none => none | some b => some (-r + b)) :=
        hinj2 (congrArg Prod.snd hr)
      fin_cases k₁ <;> fin_cases k₂ <;> fin_cases r <;> simp [rep6] at h1 h2 ⊢
    · rintro ⟨x, hx⟩
      obtain ⟨⟨a, b⟩, hab⟩ := quotMap_surjective x
      have hq : quotMap (gE_restr a, gE_restr b) = quotMap (p, q) := by
        change quotMap (Prod.map gE_restr gE_restr (a, b)) = quotMap (p, q)
        rw [← gQuot_quotMap, hab, hx, hpq]
      obtain ⟨r, hr⟩ := (quotMap_eq_iff (gE_restr a, gE_restr b) (p, q)).mp hq
      have hfix_r : alpha3 (-r) (p, q) = (p, q) := by
        by_cases hr0 : -r = 0
        · rw [hr0, alpha3_zero]
        · exact (alpha3_eq_self_iff hr0 (p, q)).mpr hfix
      have hga : gE_restr a = p := by
        have h1 := congrArg (alpha3 (-r)) hr
        rw [alpha3_add, neg_add_cancel, alpha3_zero, hfix_r] at h1
        exact congrArg Prod.fst h1.symm
      have hgb : gE_restr b = q := by
        have h1 := congrArg (alpha3 (-r)) hr
        rw [alpha3_add, neg_add_cancel, alpha3_zero, hfix_r] at h1
        exact congrArg Prod.snd h1.symm
      obtain ⟨o₁, ho₁⟩ := (gE_fiber_fixE_bijective p hfix.1).2 ⟨a, hga⟩
      obtain ⟨o₂, ho₂⟩ := (gE_fiber_fixE_bijective q hfix.2).2 ⟨b, hgb⟩
      have ha_eq : a = gE_fiber_fixE p hfix.1 o₁ := (congrArg Subtype.val ho₁).symm
      have hb_eq : b = gE_fiber_fixE q hfix.2 o₂ := (congrArg Subtype.val ho₂).symm
      have hex_k : ∃ (k : Fin 6) (s : Fin 3),
          o₁ = (match (rep6 k).1 with | none => none | some u => some (s + u)) ∧
          o₂ = (match (rep6 k).2 with | none => none | some v => some (-s + v)) := by
        cases o₁ with
        | none =>
          cases o₂ with
          | none => exact ⟨0, 0, rfl, rfl⟩
          | some v => exact ⟨1, -v, rfl, by simp [rep6]⟩
        | some u =>
          cases o₂ with
          | none => exact ⟨2, u, by simp [rep6], rfl⟩
          | some v =>
            have hcases : ∃ k : Fin 6, rep6 k = (some 0, some (u + v)) := by
              fin_cases u <;> fin_cases v
              · exact ⟨3, rfl⟩
              · exact ⟨4, rfl⟩
              · exact ⟨5, rfl⟩
              · exact ⟨4, rfl⟩
              · exact ⟨5, rfl⟩
              · exact ⟨3, rfl⟩
              · exact ⟨5, rfl⟩
              · exact ⟨3, rfl⟩
              · exact ⟨4, rfl⟩
            obtain ⟨k, hk⟩ := hcases
            refine ⟨k, u, ?_, ?_⟩
            · simp [hk]
            · simp [hk]
      obtain ⟨k, s, hs1, hs2⟩ := hex_k
      refine ⟨k, Subtype.ext ?_⟩
      change quotMap (gE_fiber_fixE p hfix.1 (rep6 k).1, gE_fiber_fixE q hfix.2 (rep6 k).2) = x
      rw [← hab, ha_eq, hb_eq, hs1, hs2, ← hact s, quotMap_alpha3]
  rw [← Nat.card_congr (Equiv.ofBijective ψ hbij), Nat.card_fin]

lemma isLeast_singV_coveringDeletions : IsLeast (CoveringDeletions gQuot) singV := by
  refine ⟨singV_mem_coveringDeletions, ?_⟩
  intro W hW
  rcases hW with ⟨hW_sub, hW_alg, hW_cov⟩
  intro y₀ hy₀V
  by_contra hy₀W
  let y₀' : quotSurface := ⟨y₀, singV_subset_quotSurface hy₀V⟩
  let U_W : Set quotSurface := (Subtype.val ⁻¹' W)ᶜ
  have hU_W_open : IsOpen U_W :=
    (isClosed_of_isProjectiveAlgebraic hW_alg).isOpen_compl.preimage continuous_subtype_val
  have hy₀_UW : y₀' ∈ U_W := hy₀W
  obtain ⟨B_W, hBW_open, hy₀_BW, hfib_W⟩ := fiber_equiv_of_isEvenlyCovered (hW_cov ⟨y₀', hy₀_UW⟩)
  let B : Set quotSurface := Subtype.val '' B_W
  have hB_open : IsOpen B := hU_W_open.isOpenMap_subtype_val _ hBW_open
  have hy₀_B : y₀' ∈ B := ⟨⟨y₀', hy₀_UW⟩, hy₀_BW, rfl⟩
  have hcard_B : ∀ y' ∈ B, Nat.card (gQuot ⁻¹' {y'} : Set quotSurface) = 6 := by
    rintro y' ⟨⟨y', hy'UW⟩, hy'BW, rfl⟩
    let gW := U_W.restrictPreimage gQuot
    have hfib : ∀ (z : ↥U_W), (gW ⁻¹' {z} : Set ↥(gQuot ⁻¹' U_W)) ≃ (gQuot ⁻¹' {z.1} : Set quotSurface) :=
      fun z => {
        toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
        invFun := fun x => ⟨⟨x.1, by show gQuot x.1 ∈ U_W; rw [show gQuot x.1 = z.1 from x.2]; exact z.2⟩,
          Subtype.ext x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    obtain ⟨eq1⟩ := hfib_W ⟨y', hy'UW⟩ hy'BW
    obtain ⟨eq2⟩ := hfib_W ⟨y₀', hy₀_UW⟩ hy₀_BW
    have heq1 := (hfib ⟨y', hy'UW⟩).symm.trans eq1
    have heq2 := (hfib ⟨y₀', hy₀_UW⟩).symm.trans eq2
    rw [Nat.card_congr (heq1.trans heq2.symm)]
    exact card_gQuot_fiber_mem_singV hy₀V
  obtain ⟨⟨p, q⟩, hpq⟩ := quotMap_surjective y₀'
  have hfix : (p, q) ∈ fixSet := (quotMap_mem_singV_iff (p, q)).mp (hpq ▸ hy₀V)
  have hp1 : p.1.rep 1 = 0 := hfix.1
  have hp02 : p.1.rep 0 ^ 3 + p.1.rep 2 ^ 3 = 0 := by
    have h : p.1.rep 0 ^ 3 + p.1.rep 1 ^ 3 + p.1.rep 2 ^ 3 = 0 := p.2
    rw [hp1] at h; simpa using h
  have hp0 : p.1.rep 0 ≠ 0 := by
    intro h0
    have hp2 : p.1.rep 2 = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by simpa [h0] using hp02)
    exact p.1.rep_nonzero (by ext i; fin_cases i <;> simp [h0, hp1, hp2])
  let ζ : ℂ := p.1.rep 2 / p.1.rep 0
  have hζ3 : ζ ^ 3 = -1 := by
    simp only [ζ, div_pow]; rw [div_eq_iff (pow_ne_zero 3 hp0)]; linear_combination hp02
  let vpath : ℝ → Coordinates 2 := fun s => ![1, (s : ℂ), ζ * cbrt (1 + (s : ℂ) ^ 3)]
  have hvpath_ne : ∀ s : ℝ, vpath s ≠ 0 := fun s h => by have := congrFun h 0; simp [vpath] at this
  have h1_add_pos : ∀ s : ℝ, 0 ≤ s → (1 + (s : ℂ) ^ 3) ∈ Complex.slitPlane := by
    intro s hs
    left
    have : (1 + (s : ℂ) ^ 3).re = 1 + s ^ 3 := by
      have : (1 + (s : ℂ) ^ 3) = ((1 + s ^ 3 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [this]; positivity
  have hvpath_E : ∀ s : ℝ, 0 ≤ s → vpath s 0 ^ 3 + vpath s 1 ^ 3 + vpath s 2 ^ 3 = 0 := by
    intro s hs
    have hne : (1 + (s : ℂ) ^ 3) ≠ 0 := Complex.slitPlane_ne_zero (h1_add_pos s hs)
    dsimp [vpath]
    rw [one_pow, mul_pow, hζ3, cbrt_pow_three hne]; ring
  let ppath : {s : ℝ // 0 ≤ s} → fermatCurve := fun s =>
    ⟨Projectivization.mk ℂ (vpath s.1) (hvpath_ne s.1), (mem_fermatCurve_mk _ _).mpr (hvpath_E s.1 s.2)⟩
  have hppath_cont : Continuous ppath := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun s : {s : ℝ // 0 ≤ s} => (1 + (s.1 : ℂ) ^ 3)) := by fun_prop
    have hcbrt : Continuous (fun s : {s : ℝ // 0 ≤ s} => cbrt (1 + (s.1 : ℂ) ^ 3)) :=
      continuousOn_cbrt.comp_continuous h1 (fun s => h1_add_pos s.1 s.2)
    have hv_cont : Continuous (fun s : {s : ℝ // 0 ≤ s} => vpath s.1) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · dsimp [vpath]; exact continuous_const
      · dsimp [vpath]; exact Complex.continuous_ofReal.comp continuous_subtype_val
      · dsimp [vpath]; exact continuous_const.mul hcbrt
    exact (continuous_mk' 2).comp (hv_cont.subtype_mk fun s => hvpath_ne s.1)
  let γ : {s : ℝ // 0 ≤ s} → quotSurface := fun s => quotMap (ppath s, q)
  have hγ_cont : Continuous γ := continuous_quotMap.comp (hppath_cont.prodMk continuous_const)
  have hγ0 : γ ⟨0, le_rfl⟩ = y₀' := by
    rw [← hpq]
    have hp_eq : ppath ⟨0, le_rfl⟩ = p := by
      apply Subtype.ext
      conv_rhs => rw [← Projectivization.mk_rep p.1]
      show Projectivization.mk ℂ (vpath 0) _ = Projectivization.mk ℂ p.1.rep _
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (p.1.rep 0)⁻¹ (inv_ne_zero hp0), ?_⟩
      ext i; fin_cases i
      · dsimp [vpath]; exact inv_mul_cancel₀ hp0
      · dsimp [vpath]; simp [hp1]
      · dsimp [vpath]; simp [cbrt_one, ζ, div_eq_inv_mul]
    change quotMap (ppath ⟨0, le_rfl⟩, q) = quotMap (p, q)
    rw [hp_eq]
  have hpre_open : IsOpen (γ ⁻¹' B) := hB_open.preimage hγ_cont
  have h0_mem : (⟨0, le_rfl⟩ : {s : ℝ // 0 ≤ s}) ∈ γ ⁻¹' B := by
    change γ ⟨0, le_rfl⟩ ∈ B; rw [hγ0]; exact hy₀_B
  rw [Metric.isOpen_iff] at hpre_open
  obtain ⟨ε, hεpos, hball⟩ := hpre_open ⟨0, le_rfl⟩ h0_mem
  let s1 : {s : ℝ // 0 ≤ s} := ⟨ε / 2, by linarith⟩
  have hs1_ball : s1 ∈ Metric.ball (⟨0, le_rfl⟩ : {s : ℝ // 0 ≤ s}) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simp only [s1, sub_zero, abs_of_pos (half_pos hεpos)]
    linarith
  have hγs1_B : γ s1 ∈ B := hball hs1_ball
  have hγs1_not_V : (γ s1).1 ∉ singV := by
    rw [quotMap_mem_singV_iff]
    rintro ⟨h1, -⟩
    have hne : (ppath s1).1.rep 1 ≠ 0 := by
      show (Projectivization.mk ℂ (vpath s1.1) _).rep 1 ≠ 0
      rw [rep_coord_ne_zero_iff]
      dsimp [vpath, s1]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hεpos))
    exact hne h1
  have h6 : Nat.card (gQuot ⁻¹' {γ s1} : Set quotSurface) = 6 := hcard_B (γ s1) hγs1_B
  have h16 : Nat.card (gQuot ⁻¹' {γ s1} : Set quotSurface) = 16 :=
    card_gQuot_fiber_not_mem_singV hγs1_not_V
  omega

lemma clause2_proved :
    ∃ (n d : ℕ), 3 ≤ n ∧ 2 ≤ d ∧
      ∃ (f : ProjectiveSpace n → ProjectiveSpace n),
        IsEndomorphismOfDegree f d ∧
        ∃ (X : Set (ProjectiveSpace n)),
          IsIrreducibleAlgebraic X ∧
          X ≠ Set.univ ∧
          (2 : WithBot ℕ∞) ≤ algebraicDimension X ∧
          ∃ (hinv : f '' X = X),
            let g : X → X := fun x => ⟨f x, by simpa only [hinv] using mem_image_of_mem f x.property⟩
            ∃ (V : Set (ProjectiveSpace n)),
              V.Nonempty ∧
              algebraicDimension V = 0 ∧
              IsLeast (CoveringDeletions g) V ∧
              algebraicDimension V + 2 ≤ algebraicDimension X ∧
              algebraicDimension V + 1 ≠ algebraicDimension X := by
  refine ⟨4, 4, by norm_num, by norm_num, fQuot, isEndomorphismOfDegree_fQuot,
    quotSurface, isIrreducibleAlgebraic_quotSurface, quotSurface_ne_univ,
    two_le_algebraicDimension_quotSurface, fQuot_inv_quotSurface, singV,
    singV_nonempty, algebraicDimension_singV, isLeast_singV_coveringDeletions, ?_, ?_⟩
  · rw [algebraicDimension_singV]
    simpa using two_le_algebraicDimension_quotSurface
  · rw [algebraicDimension_singV]
    intro heq
    have h2 := two_le_algebraicDimension_quotSurface
    rw [← heq] at h2
    exact absurd h2 (by decide)

end OMA.P_mo_360355_c3

open OMA.S_mo_360355_c3 OMA.P_mo_360355_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_360355_c3.main := by
  refine ⟨?_, clause2_proved⟩
  refine ⟨8, 4, by norm_num, by norm_num, fPhi, isEndomorphismOfDegree_fPhi,
    abelianSurface, isIrreducibleAlgebraic_abelianSurface, abelianSurface_ne_univ,
    two_le_algebraicDimension_abelianSurface, fPhi_inv_abelianSurface, ?_⟩
  have hbiholo : IsLocalBiholomorphism abelianSurface 2 gPhi_restr := gPhi_localBiholo
  have hcov : IsCoveringMap gPhi_restr :=
    isCoveringMap_of_isLocalBiholomorphism isProjectiveAlgebraic_abelianSurface hbiholo
  have hleast : IsLeast (CoveringDeletions gPhi_restr) ∅ :=
    isLeast_empty_coveringDeletions hcov
  exact ⟨hbiholo, hcov, hleast⟩
