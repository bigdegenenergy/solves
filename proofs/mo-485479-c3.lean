import OMAStatements.S_mo_485479_c3

/-!
Proof of `OMA.S_mo_485479_c3.main`.
The complex unit-direction and sign-pattern branch decomposition helpers build on `mo-485479-c2`.
-/

open OMA.S_mo_485479_c3

namespace OMA.P_mo_485479_c3

variable {V : Type} {G : SimpleGraph V} {p q r : V → ℂ}

/-! Section 1: Basic complex direction and angle lemmas -/

lemma norm_dir {z : ℂ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  simp [unitDir, hz]

lemma nz {z : ℂ} (hz : z ≠ 0) : unitDir z ≠ 0 :=
  div_ne_zero hz (by simp [hz])

lemma recover (z : ℂ) : (‖z‖ : ℂ) * unitDir z = z := by
  by_cases h : z = 0
  · simp [h]
  exact mul_div_cancel₀ _ (by simp [h] : (‖z‖ : ℂ) ≠ 0)

lemma rev (z : ℂ) : unitDir (-z) = -unitDir z := by
  simp [unitDir, neg_div]

lemma ray {z k : ℂ} {t : ℝ} (hk : ‖k‖ = 1) (ht : 0 < t) :
    unitDir (k * (t • z)) = k * unitDir z := by
  rw [Complex.real_smul, unitDir, norm_mul, hk, one_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.ofReal_mul,
    mul_div_assoc, mul_div_mul_left _ _ (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0)]
  rfl

lemma mul_star_self_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma unitDir_div_unitDir_re {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (unitDir b / unitDir a).re = (b * star a).re / (‖a‖ * ‖b‖) := by
  have hna : (‖a‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnb : (‖b‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hb
  have hdiv : unitDir b / unitDir a = (b * star a) / (((‖a‖ * ‖b‖ : ℝ) : ℂ)) := by
    unfold unitDir
    have hmul : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := mul_star_self_eq a
    have ha_c : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast hna
    have hb_c : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hnb
    have hprod : ((‖a‖ * ‖b‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hna hnb
    rw [div_div_div_eq, div_eq_div_iff (mul_ne_zero hb_c ha) hprod]
    calc
      b * (‖a‖ : ℂ) * ((‖a‖ * ‖b‖ : ℝ) : ℂ)
          = b * ((‖a‖ ^ 2 : ℝ) : ℂ) * (‖b‖ : ℂ) := by push_cast; ring
      _ = b * (a * star a) * (‖b‖ : ℂ) := by rw [hmul]
      _ = b * star a * ((‖b‖ : ℂ) * a) := by ring
  rw [hdiv, Complex.div_ofReal_re]

lemma cos_angle_eq_turn_re {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.cos (InnerProductGeometry.angle a b) = (unitDir b / unitDir a).re := by
  rw [InnerProductGeometry.cos_angle, unitDir_div_unitDir_re ha hb]
  simp [Complex.inner, mul_comm]

lemma angle_eq_iff_turn_re_eq {a₁ b₁ a₂ b₂ : ℂ}
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) :
    InnerProductGeometry.angle a₁ b₁ = InnerProductGeometry.angle a₂ b₂ ↔
      (unitDir b₁ / unitDir a₁).re = (unitDir b₂ / unitDir a₂).re := by
  constructor
  · intro h
    rw [← cos_angle_eq_turn_re ha₁ hb₁, ← cos_angle_eq_turn_re ha₂ hb₂, h]
  · intro h
    apply Real.injOn_cos
    · exact ⟨InnerProductGeometry.angle_nonneg a₁ b₁, InnerProductGeometry.angle_le_pi a₁ b₁⟩
    · exact ⟨InnerProductGeometry.angle_nonneg a₂ b₂, InnerProductGeometry.angle_le_pi a₂ b₂⟩
    · rw [cos_angle_eq_turn_re ha₁ hb₁, cos_angle_eq_turn_re ha₂ hb₂, h]

lemma mem_fiber_iff (hp : ∀ v u, G.Adj v u → p u ≠ p v) :
    q ∈ fiber G p ↔ (∀ v u, G.Adj v u → q u ≠ q v) ∧
      ∀ v u w, G.Adj v u → G.Adj v w → (turn q v u w).re = (turn p v u w).re := by
  constructor
  · rintro ⟨hq, hang⟩
    refine ⟨hq, fun v u w hu hw => ?_⟩
    exact (angle_eq_iff_turn_re_eq
      (sub_ne_zero.mpr (hq v u hu)) (sub_ne_zero.mpr (hq v w hw))
      (sub_ne_zero.mpr (hp v u hu)) (sub_ne_zero.mpr (hp v w hw))).mp (hang v u w hu hw)
  · rintro ⟨hq, hre⟩
    refine ⟨hq, fun v u w hu hw => ?_⟩
    exact (angle_eq_iff_turn_re_eq
      (sub_ne_zero.mpr (hq v u hu)) (sub_ne_zero.mpr (hq v w hw))
      (sub_ne_zero.mpr (hp v u hu)) (sub_ne_zero.mpr (hp v w hw))).mpr (hre v u w hu hw)

/-! Section 2: Sign-pattern branch decomposition and clopenness -/

noncomputable def signs (G : SimpleGraph V) (q : V → ℂ) (v u w : V) : Bool := by
  classical
  exact decide (G.Adj v u ∧ G.Adj v w ∧ 0 ≤ (turn q v u w).im)

lemma same_turn (hp : ∀ v u, G.Adj v u → p u ≠ p v)
    (hq : q ∈ fiber G p) (hr : r ∈ fiber G p)
    (hs : signs G q = signs G r) (v u w : V) (hu : G.Adj v u) (hw : G.Adj v w) :
    turn q v u w = turn r v u w := by
  have hq' := (mem_fiber_iff hp).mp hq
  have hr' := (mem_fiber_iff hp).mp hr
  have hn : ∀ x ∈ fiber G p, Complex.normSq (turn x v u w) = 1 := by
    intro x hx
    rw [Complex.normSq_eq_norm_sq, turn, norm_div,
      norm_dir (sub_ne_zero.mpr (hx.1 v w hw)), norm_dir (sub_ne_zero.mpr (hx.1 v u hu))]
    norm_num
  have he := (hq'.2 v u w hu hw).trans (hr'.2 v u w hu hw).symm
  have h := congrFun (congrFun (congrFun hs v) u) w
  simp [signs, hu, hw] at h
  have e := (hn q hq).trans (hn r hr).symm
  rw [Complex.normSq_apply, Complex.normSq_apply, he] at e
  apply Complex.ext he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (turn q v u w).im ^ 2 =
      (turn r v u w).im ^ 2 by nlinarith) with h' | h'
  · exact h'
  by_cases h0 : 0 ≤ (turn q v u w).im
  · linarith [h.mp h0]
  · linarith [mt h.mpr h0]

lemma from_branch (hp : ∀ v u, G.Adj v u → p u ≠ p v)
    (hr : r ∈ fiber G p) (hq : q ∈ branch G r) :
    q ∈ fiber G p ∧ signs G q = signs G r := by
  have hr' := (mem_fiber_iff hp).mp hr
  obtain ⟨k, ⟨hk, hc, _⟩, hx⟩ := hq
  have kn (v : V) : k v ≠ 0 := norm_ne_zero_iff.mp (by rw [hk]; norm_num)
  have edge (v u : V) (h : G.Adj v u) :
      unitDir (q u - q v) = k v * unitDir (r u - r v) := by
    obtain ⟨t, ht, et⟩ := hx v u h
    change q u / k u - q v / k v = _ at et
    rw [← hc v u h, ← sub_div] at et
    rw [show q u - q v = k v * (t • (r u - r v)) by
          rw [← et, mul_div_cancel₀ _ (kn v)], ray (hk v) ht]
  have eq (v u w : V) (hu : G.Adj v u) (hw : G.Adj v w) :
      turn q v u w = turn r v u w := by
    rw [turn, edge v w hw, edge v u hu, mul_div_mul_left _ _ (kn v)]
    rfl
  refine ⟨(mem_fiber_iff hp).mpr ⟨?_, fun v u w hu hw => by rw [eq v u w hu hw, hr'.2 v u w hu hw]⟩, ?_⟩
  · intro v u h e
    have he := edge v u h
    have hn := mul_ne_zero (kn v) (nz (sub_ne_zero.mpr (hr.1 v u h)))
    exact hn (he.symm.trans (by simp [e, unitDir]))
  · funext v u w
    by_cases hu : G.Adj v u
    · by_cases hw : G.Adj v w
      · simp [signs, eq v u w hu hw]
      · simp [signs, hw]
    · simp [signs, hu]

lemma to_branch (hp : ∀ v u, G.Adj v u → p u ≠ p v)
    (hq : q ∈ fiber G p) (hr : r ∈ fiber G p)
    (hs : signs G q = signs G r) : q ∈ branch G r := by
  classical
  have local_rot (v : V) : ∃ k : ℂ, ‖k‖ = 1 ∧
      ((∀ u, ¬ G.Adj v u) → k = 1) ∧
      ∀ u, G.Adj v u → unitDir (q u - q v) = k * unitDir (r u - r v) := by
    by_cases hv : ∃ u, G.Adj v u
    · obtain ⟨u, hu⟩ := hv
      have hq' := sub_ne_zero.mpr (hq.1 v u hu)
      have hr' := sub_ne_zero.mpr (hr.1 v u hu)
      refine ⟨unitDir (q u - q v) / unitDir (r u - r v), ?_, fun hno => (hno u hu).elim, ?_⟩
      · rw [norm_div, norm_dir hq', norm_dir hr', div_one]
      · intro w hw
        have e := same_turn hp hq hr hs v u w hu hw
        unfold turn at e
        rw [(div_eq_iff (nz hq')).mp e]
        ring
    · exact ⟨1, norm_one, fun _ => rfl, fun u h => (hv ⟨u, h⟩).elim⟩
  choose k hk hiso edge using local_rot
  have hc (v u : V) (h : G.Adj v u) : k v = k u := by
    have e := edge u v h.symm
    rw [← neg_sub (q u), ← neg_sub (r u), rev, rev, mul_neg, neg_inj] at e
    exact mul_right_cancel₀ (nz (sub_ne_zero.mpr (hr.1 v u h))) ((edge v u h).symm.trans e)
  refine ⟨k, ⟨hk, hc, hiso⟩, ?_⟩
  intro v u h
  have hq' := norm_pos_iff.mpr (sub_ne_zero.mpr (hq.1 v u h))
  have hr' := norm_pos_iff.mpr (sub_ne_zero.mpr (hr.1 v u h))
  refine ⟨‖q u - q v‖ / ‖r u - r v‖, div_pos hq' hr', ?_⟩
  change q u / k u - q v / k v = _
  rw [← hc v u h, ← sub_div, div_eq_iff (norm_ne_zero_iff.mp (by rw [hk]; norm_num)),
      Complex.real_smul, Complex.ofReal_div]
  calc
    q u - q v = (‖q u - q v‖ : ℂ) * unitDir (q u - q v) := (recover _).symm
    _ = _ := by rw [edge v u h, unitDir]; ring

lemma mem_branch_iff (hp : ∀ v u, G.Adj v u → p u ≠ p v) (hr : r ∈ fiber G p) :
    q ∈ branch G r ↔ q ∈ fiber G p ∧ signs G q = signs G r :=
  ⟨from_branch hp hr, fun ⟨hq, hs⟩ => to_branch hp hq hr hs⟩

lemma continuousAt_unitDir {z : ℂ} (hz : z ≠ 0) : ContinuousAt unitDir z := by
  unfold unitDir
  exact continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
    (by exact_mod_cast norm_ne_zero_iff.mpr hz)

lemma continuousAt_turn {q₀ : V → ℂ} {v u w : V} (hu : q₀ u ≠ q₀ v) (hw : q₀ w ≠ q₀ v) :
    ContinuousAt (fun q : V → ℂ => turn q v u w) q₀ := by
  unfold turn
  have hsubw : Continuous (fun q : V → ℂ => q w - q v) :=
    (continuous_apply w).sub (continuous_apply v)
  have hsubu : Continuous (fun q : V → ℂ => q u - q v) :=
    (continuous_apply u).sub (continuous_apply v)
  have h1 : ContinuousAt (fun q : V → ℂ => unitDir (q w - q v)) q₀ :=
    ContinuousAt.comp (g := unitDir) (f := fun q : V → ℂ => q w - q v)
      (continuousAt_unitDir (sub_ne_zero.mpr hw)) hsubw.continuousAt
  have h2 : ContinuousAt (fun q : V → ℂ => unitDir (q u - q v)) q₀ :=
    ContinuousAt.comp (g := unitDir) (f := fun q : V → ℂ => q u - q v)
      (continuousAt_unitDir (sub_ne_zero.mpr hu)) hsubu.continuousAt
  exact h1.div h2 (nz (sub_ne_zero.mpr hu))

lemma branch_isOpen_in_fiber [Fintype V] (hp : ∀ v u, G.Adj v u → p u ≠ p v)
    (hr : r ∈ fiber G p) :
    IsOpen ((Subtype.val : fiber G p → V → ℂ) ⁻¹' branch G r) := by
  classical
  rw [isOpen_induced_iff]
  have hlocal : ∀ q₀ ∈ branch G r, ∃ U : Set (V → ℂ), IsOpen U ∧ q₀ ∈ U ∧
      ∀ q ∈ U, q ∈ fiber G p → q ∈ branch G r := by
    intro q₀ hq₀
    have ⟨hq₀f, hq₀s⟩ := from_branch hp hr hq₀
    have htriple : ∀ t : V × V × V, ∃ U : Set (V → ℂ), IsOpen U ∧ q₀ ∈ U ∧
        ∀ q ∈ U, q ∈ fiber G p → signs G q t.1 t.2.1 t.2.2 = signs G q₀ t.1 t.2.1 t.2.2 := by
      rintro ⟨v, u, w⟩
      by_cases hadj : G.Adj v u ∧ G.Adj v w
      · rcases hadj with ⟨hu, hw⟩
        have hcont : ContinuousAt (fun q : V → ℂ => (turn q v u w).im) q₀ :=
          Complex.continuous_im.continuousAt.comp
            (continuousAt_turn (hq₀f.1 v u hu) (hq₀f.1 v w hw))
        by_cases hpos : 0 < (turn q₀ v u w).im
        · obtain ⟨U, hUsub, hUopen, hq₀U⟩ := mem_nhds_iff.mp (hcont.preimage_mem_nhds (Ioi_mem_nhds hpos))
          refine ⟨U, hUopen, hq₀U, fun q hqU _ => ?_⟩
          have hqpos : 0 < (turn q v u w).im := hUsub hqU
          simp [signs, hu, hw, le_of_lt hqpos, le_of_lt hpos]
        · by_cases hneg : (turn q₀ v u w).im < 0
          · obtain ⟨U, hUsub, hUopen, hq₀U⟩ := mem_nhds_iff.mp (hcont.preimage_mem_nhds (Iio_mem_nhds hneg))
            refine ⟨U, hUopen, hq₀U, fun q hqU _ => ?_⟩
            have hqneg : (turn q v u w).im < 0 := hUsub hqU
            simp [signs, hu, hw, not_le.mpr hqneg, not_le.mpr hneg]
          · have hzero : (turn q₀ v u w).im = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
            refine ⟨Set.univ, isOpen_univ, trivial, fun q _ hqf => ?_⟩
            have hre : (turn q v u w).re = (turn q₀ v u w).re :=
              ((mem_fiber_iff hp).mp hqf).2 v u w hu hw |>.trans
                (((mem_fiber_iff hp).mp hq₀f).2 v u w hu hw).symm
            have hn1 : Complex.normSq (turn q v u w) = 1 := by
              rw [Complex.normSq_eq_norm_sq, turn, norm_div,
                norm_dir (sub_ne_zero.mpr (hqf.1 v w hw)), norm_dir (sub_ne_zero.mpr (hqf.1 v u hu))]
              norm_num
            have hn0 : Complex.normSq (turn q₀ v u w) = 1 := by
              rw [Complex.normSq_eq_norm_sq, turn, norm_div,
                norm_dir (sub_ne_zero.mpr (hq₀f.1 v w hw)), norm_dir (sub_ne_zero.mpr (hq₀f.1 v u hu))]
              norm_num
            rw [Complex.normSq_apply, hre] at hn1
            rw [Complex.normSq_apply, hzero] at hn0
            have him : (turn q v u w).im = 0 := by nlinarith
            simp [signs, hu, hw, him, hzero]
      · refine ⟨Set.univ, isOpen_univ, trivial, fun q _ _ => ?_⟩
        by_cases hu : G.Adj v u
        · have hw : ¬ G.Adj v w := fun h => hadj ⟨hu, h⟩
          simp [signs, hw]
        · simp [signs, hu]
    choose U hUopen hq₀U hUeq using htriple
    refine ⟨⋂ t : V × V × V, U t, isOpen_iInter_of_finite hUopen, Set.mem_iInter.mpr hq₀U, ?_⟩
    intro q hqU hqf
    rw [mem_branch_iff hp hr]
    refine ⟨hqf, ?_⟩
    rw [← hq₀s]
    funext v u w
    exact hUeq (v, u, w) q (Set.mem_iInter.mp hqU (v, u, w)) hqf
  choose U hUopen hmem hUsub using hlocal
  refine ⟨⋃ (q₀ : V → ℂ) (h : q₀ ∈ branch G r), U q₀ h,
    isOpen_iUnion fun q₀ => isOpen_iUnion fun h => hUopen q₀ h, ?_⟩
  ext ⟨q, hqf⟩
  simp only [Set.mem_preimage, Set.mem_iUnion]
  constructor
  · rintro ⟨q₀, hq₀, hqU⟩
    exact hUsub q₀ hq₀ q hqU hqf
  · intro hq
    exact ⟨q, hq, hmem q hq⟩

lemma branch_isClopen_in_fiber [Fintype V] (hp : ∀ v u, G.Adj v u → p u ≠ p v)
    (hr : r ∈ fiber G p) :
    IsClopen ((Subtype.val : fiber G p → V → ℂ) ⁻¹' branch G r) := by
  refine ⟨?_, branch_isOpen_in_fiber hp hr⟩
  rw [← isOpen_compl_iff]
  have hcompl : ((Subtype.val : fiber G p → V → ℂ) ⁻¹' branch G r)ᶜ =
      ⋃ (s : V → ℂ) (_ : s ∈ fiber G p ∧ signs G s ≠ signs G r),
        (Subtype.val : fiber G p → V → ℂ) ⁻¹' branch G s := by
    ext ⟨q, hqf⟩
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, mem_branch_iff hp hr]
    constructor
    · intro h
      have hne : signs G q ≠ signs G r := fun hs => h ⟨hqf, hs⟩
      exact ⟨q, ⟨hqf, hne⟩, (mem_branch_iff hp hqf).mpr ⟨hqf, rfl⟩⟩
    · rintro ⟨s, ⟨hsf, hsne⟩, hqs⟩ ⟨_, hqr⟩
      have hqs' := (from_branch hp hsf hqs).2
      exact hsne (hqs'.symm.trans hqr)
  rw [hcompl]
  exact isOpen_iUnion fun s => isOpen_iUnion fun hs => branch_isOpen_in_fiber hp hs.1

/-! Section 3: Parallel space, polyhedral cone cell, span, homeomorphism, path-connectedness -/

lemma parallel_complex_iff {z w : ℂ} (hw : w ≠ 0) :
    (z * star w).im = 0 ↔ z = ((z * star w).re / ‖w‖ ^ 2) • w := by
  have hnw : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hnw_c : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnw
  constructor
  · intro him
    have hmul : z * star w = (((z * star w).re : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]
      · rw [Complex.ofReal_im, him]
    have hstar : star w ≠ 0 := by simp [hw]
    apply mul_right_cancel₀ hstar
    rw [hmul, Complex.real_smul, mul_assoc, mul_star_self_eq w, Complex.ofReal_div]
    field_simp [hnw_c]
    rw [Complex.ofReal_re]
  · intro heq
    rw [heq, Complex.real_smul, mul_assoc, mul_star_self_eq w, ← Complex.ofReal_mul, Complex.ofReal_im]

lemma mem_parallelSpace_iff (hr : ∀ v u, G.Adj v u → r u ≠ r v) {x : V → ℂ} :
    x ∈ parallelSpace G r ↔
      ∀ v u, G.Adj v u → x u - x v = edgeScale r x s(v, u) • (r u - r v) := by
  constructor
  · intro hx v u h
    have hne : r u - r v ≠ 0 := sub_ne_zero.mpr (hr v u h)
    have him : ((x u - x v) * star (r u - r v)).im = 0 := hx v u h
    simpa [edgeScale] using (parallel_complex_iff hne).mp him
  · intro hx v u h
    have hne : r u - r v ≠ 0 := sub_ne_zero.mpr (hr v u h)
    exact (parallel_complex_iff hne).mpr (by simpa [edgeScale] using hx v u h)

lemma mem_cell_iff (hr : ∀ v u, G.Adj v u → r u ≠ r v) {x : V → ℂ} :
    x ∈ cell G r ↔ x ∈ parallelSpace G r ∧ ∀ e : G.edgeSet, 0 < scaleMap G r x e := by
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · intro v u h
      obtain ⟨t, _, ht⟩ := hx v u h
      rw [ht, Complex.real_smul, mul_assoc, mul_star_self_eq, ← Complex.ofReal_mul, Complex.ofReal_im]
    · rintro ⟨e, he⟩
      refine Sym2.inductionOn e (fun u v => ?_) he
      intro hadj
      obtain ⟨t, ht, heq⟩ := hx u v hadj
      change ((x v - x u) * star (r v - r u)).re / ‖r v - r u‖ ^ 2 > 0
      have hne : r v - r u ≠ 0 := sub_ne_zero.mpr (hr u v hadj)
      have hnw : ‖r v - r u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
      rw [heq, Complex.real_smul, mul_assoc, mul_star_self_eq, ← Complex.ofReal_mul,
        Complex.ofReal_re, mul_div_cancel_right₀ _ hnw]
      exact ht
  · rintro ⟨hx, hpos⟩ v u hadj
    refine ⟨scaleMap G r x ⟨s(v, u), hadj⟩, hpos ⟨s(v, u), hadj⟩, ?_⟩
    exact (mem_parallelSpace_iff hr).mp hx v u hadj

lemma r_mem_cell (hr : ∀ v u, G.Adj v u → r u ≠ r v) : r ∈ cell G r :=
  fun _ _ _ => ⟨1, one_pos, (one_smul ℝ _).symm⟩

lemma cell_convex (G : SimpleGraph V) (r : V → ℂ) : Convex ℝ (cell G r) := by
  intro x hx y hy a b ha hb hab v u h
  obtain ⟨t, ht, et⟩ := hx v u h
  obtain ⟨s, hs, es⟩ := hy v u h
  refine ⟨a * t + b * s, ?_, ?_⟩
  · rcases (show 0 < a ∨ 0 < b by by_contra! h'; linarith) with h' | h'
    · exact add_pos_of_pos_of_nonneg (mul_pos h' ht) (mul_nonneg hb hs.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha ht.le) (mul_pos h' hs)
  · simp only [Pi.add_apply, Pi.smul_apply, add_sub_add_comm, ← smul_sub, et, es,
      add_smul, mul_smul]

lemma cell_isOpenPolyhedralCone [Fintype V] (hr : ∀ v u, G.Adj v u → r u ≠ r v) :
    IsOpenPolyhedralCone (parallelSpace G r) (cell G r) := by
  classical
  let f : G.edgeSet → (V → ℂ) →ₗ[ℝ] ℝ := fun e => (LinearMap.proj e).comp (scaleMap G r)
  refine ⟨Finset.univ.image f, ?_⟩
  ext x
  simp only [Set.mem_setOf_eq, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, mem_cell_iff hr]
  rfl

lemma isOpen_of_isOpenPolyhedralCone [Fintype V] {L : Submodule ℝ (V → ℂ)} {S : Set (V → ℂ)}
    (hS : IsOpenPolyhedralCone L S) :
    IsOpen ((Subtype.val : L → V → ℂ) ⁻¹' S) := by
  obtain ⟨F, rfl⟩ := hS
  have heq : (Subtype.val : L → V → ℂ) ⁻¹' {x | x ∈ L ∧ ∀ f ∈ F, 0 < f x} =
      ⋂ f ∈ F, {x : L | 0 < f x.1} := by
    ext ⟨x, hx⟩
    simp [hx]
  rw [heq]
  refine isOpen_biInter_finset fun f _ => ?_
  have hcont : Continuous (fun x : L => f x.1) :=
    (LinearMap.continuous_of_finiteDimensional f).comp continuous_subtype_val
  exact isOpen_lt continuous_const hcont

lemma span_eq_of_isOpen_of_mem {L : Submodule ℝ (V → ℂ)} {U : Set (V → ℂ)}
    (hUL : U ⊆ (L : Set (V → ℂ)))
    (hopen : IsOpen ((Subtype.val : L → V → ℂ) ⁻¹' U))
    {x₀ : V → ℂ} (hx₀ : x₀ ∈ U) :
    Submodule.span ℝ U = L := by
  apply le_antisymm
  · exact Submodule.span_le.mpr hUL
  · intro v hv
    have hx₀L : x₀ ∈ L := hUL hx₀
    let x₀' : L := ⟨x₀, hx₀L⟩
    let v' : L := ⟨v, hv⟩
    have hcont : Continuous (fun t : ℝ => x₀' + t • v') :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem0 : (fun t : ℝ => x₀' + t • v') 0 ∈ (Subtype.val : L → V → ℂ) ⁻¹' U := by
      simpa [x₀'] using hx₀
    have hnhds : (fun t : ℝ => x₀' + t • v') ⁻¹' ((Subtype.val : L → V → ℂ) ⁻¹' U) ∈ nhds (0 : ℝ) :=
      hopen.preimage hcont |>.mem_nhds hmem0
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hhalf : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hmem1 : x₀ + (ε / 2) • v ∈ U := hball hhalf
    have hne : ε / 2 ≠ 0 := (half_pos hε).ne'
    have hv_eq : v = (ε / 2)⁻¹ • ((x₀ + (ε / 2) • v) - x₀) := by
      rw [add_sub_cancel_left, inv_smul_smul₀ hne]
    rw [hv_eq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span hmem1) (Submodule.subset_span hx₀))

noncomputable def branchHomeomorph (hr : ∀ v u, G.Adj v u → r u ≠ r v) :
    ActiveRot G × cell G r ≃ₜ branch G r := by
  classical
  let kOf : (V → ℂ) → V → ℂ := fun q v =>
    if h : ∃ u, G.Adj v u then unitDir (q (Classical.choose h) - q v) /
      unitDir (r (Classical.choose h) - r v) else 1
  have hkOf_eq : ∀ (k : V → ℂ) (hk : k ∈ ActiveRot G) (x : V → ℂ) (hx : x ∈ cell G r) (v : V),
      kOf (fun w => k w * x w) v = k v := by
    intro k ⟨hkn, hkc, hkiso⟩ x hx v
    dsimp only [kOf]
    split_ifs with hv
    · set u := Classical.choose hv
      have hu : G.Adj v u := Classical.choose_spec hv
      obtain ⟨t, ht, het⟩ := hx v u hu
      have hdiff : k u * x u - k v * x v = k v * (t • (r u - r v)) := by
        rw [← hkc v u hu, ← mul_sub, het]
      rw [hdiff, ray (hkn v) ht, mul_div_cancel_right₀ _ (nz (sub_ne_zero.mpr (hr v u hu)))]
    · push_neg at hv
      exact (hkiso v hv).symm
  have hq_edge_ne : ∀ q ∈ branch G r, ∀ v u, G.Adj v u → q u - q v ≠ 0 := by
    rintro q ⟨k, ⟨hkn, hkc, _⟩, hx⟩ v u h
    obtain ⟨t, ht, het⟩ := hx v u h
    have kn : k v ≠ 0 := norm_ne_zero_iff.mp (by rw [hkn v]; norm_num)
    change q u / k u - q v / k v = _ at het
    rw [← hkc v u h, ← sub_div, div_eq_iff kn] at het
    rw [het]
    exact mul_ne_zero (smul_ne_zero ht.ne' (sub_ne_zero.mpr (hr v u h))) kn
  have hkOf_mem : ∀ q ∈ branch G r, kOf q ∈ ActiveRot G ∧ (fun v => q v / kOf q v) ∈ cell G r := by
    rintro q ⟨k, hk, hx⟩
    have hqeq : q = fun v => k v * (q v / k v) := by
      funext v
      have kn : k v ≠ 0 := norm_ne_zero_iff.mp (by rw [hk.1 v]; norm_num)
      exact (mul_div_cancel₀ _ kn).symm
    have hkeq : kOf q = k := by
      funext v
      conv_lhs => rw [hqeq]
      exact hkOf_eq k hk (fun w => q w / k w) hx v
    rw [hkeq]
    exact ⟨hk, hx⟩
  refine
    { toFun := fun p => ⟨fun v => p.1.1 v * p.2.1 v, ⟨p.1.1, p.1.2, by
        have hkn : ∀ v, ‖p.1.1 v‖ = 1 := p.1.2.1
        have : (fun v => p.1.1 v * p.2.1 v / p.1.1 v) = p.2.1 := by
          funext v
          have kn : p.1.1 v ≠ 0 := norm_ne_zero_iff.mp (by rw [hkn v]; norm_num)
          exact mul_div_cancel_left₀ _ kn
        rw [this]; exact p.2.2⟩⟩
      invFun := fun q =>
        (⟨kOf q.1, (hkOf_mem q.1 q.2).1⟩, ⟨fun v => q.1 v / kOf q.1 v, (hkOf_mem q.1 q.2).2⟩)
      left_inv := by
        rintro ⟨⟨k, hk⟩, ⟨x, hx⟩⟩
        apply Prod.ext
        · apply Subtype.ext
          funext v
          exact hkOf_eq k hk x hx v
        · apply Subtype.ext
          funext v
          dsimp only
          rw [hkOf_eq k hk x hx v]
          have kn : k v ≠ 0 := norm_ne_zero_iff.mp (by rw [hk.1 v]; norm_num)
          exact mul_div_cancel_left₀ _ kn
      right_inv := by
        rintro ⟨q, hq⟩
        apply Subtype.ext
        funext v
        have kn : kOf q v ≠ 0 := norm_ne_zero_iff.mp (by rw [(hkOf_mem q hq).1.1 v]; norm_num)
        exact mul_div_cancel₀ _ kn
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun v => ?_
        exact ((continuous_apply v).comp (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply v).comp (continuous_subtype_val.comp continuous_snd))
      continuous_invFun := by
        have hk_cont : Continuous (fun q : branch G r => kOf q.1) := by
          refine continuous_pi fun v => ?_
          dsimp only [kOf]
          split_ifs with hv
          · set u := Classical.choose hv
            have hu : G.Adj v u := Classical.choose_spec hv
            refine Continuous.div ?_ continuous_const (fun _ => nz (sub_ne_zero.mpr (hr v u hu)))
            refine continuous_iff_continuousAt.mpr fun q => ?_
            have hsub : Continuous (fun q : branch G r => q.1 u - q.1 v) :=
              ((continuous_apply u).comp continuous_subtype_val).sub
                ((continuous_apply v).comp continuous_subtype_val)
            exact ContinuousAt.comp (g := unitDir) (f := fun q : branch G r => q.1 u - q.1 v)
              (continuousAt_unitDir (hq_edge_ne q.1 q.2 v u hu)) hsub.continuousAt
          · exact continuous_const
        refine Continuous.prodMk (hk_cont.subtype_mk _) (Continuous.subtype_mk ?_ _)
        refine continuous_pi fun v => ?_
        refine ((continuous_apply v).comp continuous_subtype_val).div
          ((continuous_apply v).comp hk_cont) ?_
        intro q
        exact norm_ne_zero_iff.mp (by rw [(hkOf_mem q.1 q.2).1.1 v]; norm_num) }

lemma activeRot_isPathConnected (G : SimpleGraph V) : IsPathConnected (ActiveRot G) := by
  classical
  refine ⟨fun _ => 1, ⟨fun _ => norm_one, fun _ _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  intro k hk
  let θ : V → ℝ := fun v => if ∃ u, G.Adj v u then Complex.arg (k v) else 0
  have hθc : ∀ v u, G.Adj v u → θ v = θ u := by
    intro v u h
    have hv : ∃ w, G.Adj v w := ⟨u, h⟩
    have hu : ∃ w, G.Adj u w := ⟨v, h.symm⟩
    simp [θ, hv, hu, hk.2.1 v u h]
  refine ⟨{
    toFun := fun t v => Complex.exp (((t : ℝ) * θ v : ℝ) * Complex.I)
    continuous_toFun := by
      refine continuous_pi fun v => Complex.continuous_exp.comp ?_
      exact (Complex.continuous_ofReal.comp
        (continuous_subtype_val.mul continuous_const)).mul continuous_const
    source' := by funext v; simp
    target' := by
      funext v
      simp only [Set.Icc.coe_one, one_mul]
      by_cases hv : ∃ u, G.Adj v u
      · simp only [θ, hv, ↓reduceIte]
        have h := Complex.norm_mul_exp_arg_mul_I (k v)
        rw [hk.1 v, Complex.ofReal_one, one_mul] at h
        exact h
      · simp only [θ, hv, ↓reduceIte, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
        push_neg at hv
        exact (hk.2.2 v hv).symm }, ?_⟩
  intro t
  refine ⟨fun v => ?_, fun v u h => by simp [hθc v u h], fun v hv => ?_⟩
  · simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I ((t : ℝ) * θ v)
  · have hno : ¬ ∃ u, G.Adj v u := by push_neg; exact hv
    simp [θ, hno]

lemma branch_isPathConnected (hr : ∀ v u, G.Adj v u → r u ≠ r v) :
    IsPathConnected (branch G r) := by
  have hcell : IsPathConnected (cell G r) :=
    (cell_convex G r).isPathConnected ⟨r, r_mem_cell hr⟩
  have hprod : IsPathConnected (ActiveRot G ×ˢ cell G r) :=
    (activeRot_isPathConnected G).prod hcell
  let φ : (V → ℂ) × (V → ℂ) → (V → ℂ) := fun p v => p.1 v * p.2 v
  have hcont : Continuous φ :=
    continuous_pi fun v => ((continuous_apply v).comp continuous_fst).mul
      ((continuous_apply v).comp continuous_snd)
  have himg : φ '' (ActiveRot G ×ˢ cell G r) = branch G r := by
    ext q
    constructor
    · rintro ⟨⟨k, x⟩, ⟨hk, hx⟩, rfl⟩
      refine ⟨k, hk, ?_⟩
      have : (fun v => k v * x v / k v) = x := by
        funext v
        have kn : k v ≠ 0 := norm_ne_zero_iff.mp (by rw [hk.1 v]; norm_num)
        exact mul_div_cancel_left₀ _ kn
      rw [this]; exact hx
    · rintro ⟨k, hk, hx⟩
      refine ⟨(k, fun v => q v / k v), ⟨hk, hx⟩, ?_⟩
      funext v
      have kn : k v ≠ 0 := norm_ne_zero_iff.mp (by rw [hk.1 v]; norm_num)
      exact mul_div_cancel₀ _ kn
  rw [← himg]
  exact hprod.image hcont

/-! Section 4: Cycle equations, short exact sequence, and dimension formula -/

lemma scaleMap_eq_zero_iff (hr : ∀ v u, G.Adj v u → r u ≠ r v)
    {x : V → ℂ} (hx : x ∈ parallelSpace G r) :
    scaleMap G r x = 0 ↔ x ∈ transSpace G := by
  constructor
  · intro h0 v u hadj
    have heq := (mem_parallelSpace_iff hr).mp hx v u hadj
    have hval : edgeScale r x s(v, u) = 0 := congrFun h0 ⟨s(v, u), hadj⟩
    rw [hval, zero_smul, sub_eq_zero] at heq
    exact heq
  · intro ht
    funext ⟨e, he⟩
    refine Sym2.inductionOn e (fun u v => ?_) he
    intro hadj
    change ((x v - x u) * star (r v - r u)).re / ‖r v - r u‖ ^ 2 = 0
    rw [ht u v hadj, sub_self, zero_mul, Complex.zero_re, zero_div]

lemma walkDisp_append (t : G.edgeSet → ℝ) :
    ∀ {u v w : V} (p₁ : G.Walk u v) (p₂ : G.Walk v w),
      walkDisp r t (p₁.append p₂) = walkDisp r t p₁ + walkDisp r t p₂
  | _, _, _, .nil, _ => by simp [walkDisp]
  | _, _, _, .cons h p₁, p₂ => by
      simp only [SimpleGraph.Walk.cons_append, walkDisp, walkDisp_append t p₁ p₂, add_assoc]

lemma walkDisp_reverse (t : G.edgeSet → ℝ) :
    ∀ {u v : V} (w : G.Walk u v), walkDisp r t w.reverse = -walkDisp r t w
  | _, _, .nil => by simp [walkDisp]
  | u, _, @SimpleGraph.Walk.cons _ _ _ v _ h w => by
      rw [SimpleGraph.Walk.reverse_cons, walkDisp_append, walkDisp_reverse t w]
      have hsingle : walkDisp r t (SimpleGraph.Walk.cons h.symm SimpleGraph.Walk.nil) =
          -(t ⟨s(u, v), h⟩ • (r v - r u)) := by
        simp only [walkDisp, add_zero]
        have he : (⟨s(v, u), h.symm⟩ : G.edgeSet) = ⟨s(u, v), h⟩ := Subtype.ext (Sym2.eq_swap)
        rw [he, ← neg_sub (r v) (r u), smul_neg]
      rw [hsingle, walkDisp]
      ring

lemma walkDisp_of_exact {x : V → ℂ} {t : G.edgeSet → ℝ}
    (hex : ∀ v u (h : G.Adj v u), x u - x v = t ⟨s(v, u), h⟩ • (r u - r v)) :
    ∀ {u v : V} (w : G.Walk u v), walkDisp r t w = x v - x u
  | _, _, .nil => by simp [walkDisp]
  | u, v, @SimpleGraph.Walk.cons _ _ _ v' _ h w => by
      rw [walkDisp, ← hex u v' h, walkDisp_of_exact hex w]
      ring

lemma walk_split_at : ∀ {u v : V} (w : G.Walk u v) (k : ℕ), k ≤ w.length →
    ∃ (x : V) (p : G.Walk u x) (q : G.Walk x v),
      x = w.getVert k ∧ p.length = k ∧ q.length = w.length - k ∧ w = p.append q
  | u, _, w, 0, _ => ⟨u, .nil, w, (w.getVert_zero).symm, rfl, by simp, rfl⟩
  | _, _, .nil, k + 1, hk => by simp at hk
  | u, _, @SimpleGraph.Walk.cons _ _ _ v' _ h w, k + 1, hk => by
      have hk' : k ≤ w.length := Nat.le_of_succ_le_succ hk
      obtain ⟨x, p, q, hx, hp, hq, hEq⟩ := walk_split_at w k hk'
      refine ⟨x, .cons h p, q, by simpa using hx, by simp [hp],
        by simpa [SimpleGraph.Walk.length_cons] using hq, ?_⟩
      simpa [SimpleGraph.Walk.cons_append] using congrArg (SimpleGraph.Walk.cons h) hEq

lemma isCycle_of_length_ge_three_of_tail_nodup {v : V} {w : G.Walk v v}
    (hlen : 3 ≤ w.length) (hnodup : w.support.tail.Nodup) : w.IsCycle := by
  have hne : w ≠ .nil := by
    intro h; subst h; simp at hlen
  have htrail : w.IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def]
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hlen_e : w.edges.length = w.length := w.length_edges
    have hi' : i < w.length := hlen_e ▸ hi
    have hj' : j < w.length := hlen_e ▸ hj
    have hlen_s : w.support.length = w.length + 1 := w.length_support
    have hlen_t : w.support.tail.length = w.length := by simp [hlen_s]
    have hget_e : ∀ (k : ℕ) (hk : k < w.edges.length),
        w.edges[k] = s(w.getVert k, w.getVert (k + 1)) := fun k hk =>
      SimpleGraph.Walk.getElem_edges hk
    have hget_t : ∀ (k : ℕ) (hk : k < w.support.tail.length),
        w.support.tail[k] = w.getVert (k + 1) := by
      intro k hk
      rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
    have ht_inj := List.nodup_iff_injective_getElem.mp hnodup
    have hgv_inj : ∀ a b, a < w.length → b < w.length →
        w.getVert (a + 1) = w.getVert (b + 1) → a = b := by
      intro a b ha hb he
      have h1 : (fun idx : Fin w.support.tail.length => w.support.tail[idx.1]) ⟨a, by omega⟩ =
          (fun idx : Fin w.support.tail.length => w.support.tail[idx.1]) ⟨b, by omega⟩ := by
        dsimp only
        rw [hget_t a (by omega), hget_t b (by omega), he]
      exact congrArg Fin.val (ht_inj h1)
    by_contra hij
    have hlt_or : i < j ∨ j < i := Nat.lt_or_gt.mp (fun h => hij (Fin.ext h))
    have hcore : ∀ a b (ha : a < w.edges.length) (hb : b < w.edges.length),
        a < b → w.edges[a] = w.edges[b] → False := by
      intro a b ha hb hlt he
      have ha' : a < w.length := hlen_e ▸ ha
      have hb' : b < w.length := hlen_e ▸ hb
      rw [hget_e a ha, hget_e b hb, Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hgv_inj a b ha' hb' h2
        omega
      · have hb_pos : 1 ≤ b := by omega
        have h1' : a + 1 = b := by
          have := hgv_inj a (b - 1) ha' (by omega) (by simpa [Nat.sub_add_cancel hb_pos] using h2)
          omega
        by_cases ha0 : a = 0
        · subst ha0
          have hb1 : b = 1 := by omega
          subst hb1
          have h0 : w.getVert 0 = v := w.getVert_zero
          have hlast : w.getVert w.length = v := w.getVert_length
          have h2' : w.getVert 2 = w.getVert w.length := by rw [← h1, h0, hlast]
          have hlen_eq := hgv_inj 1 (w.length - 1) (by omega) (by omega)
            (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ w.length)] using h2')
          omega
        · have ha_pos : 1 ≤ a := by omega
          have := hgv_inj (a - 1) b (by omega) hb'
            (by simpa [Nat.sub_add_cancel ha_pos] using h1)
          omega
    dsimp only at heq
    rcases hlt_or with hlt | hlt
    · exact hcore i j hi hj hlt heq
    · exact hcore j i hj hi hlt heq.symm
  exact ⟨⟨htrail, hne⟩, hnodup⟩

lemma walkDisp_eq_zero_of_mem_cycleSpace {t : G.edgeSet → ℝ} (ht : t ∈ cycleSpace G r) :
    ∀ {v : V} (w : G.Walk v v), walkDisp r t w = 0 := by
  have hstrong : ∀ n : ℕ, ∀ {v : V} (w : G.Walk v v), w.length = n → walkDisp r t w = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v w hlen
      match n, w, hlen with
      | 0, .nil, _ => rfl
      | 1, .cons h .nil, _ => exact (G.loopless.irrefl v h).elim
      | 2, @SimpleGraph.Walk.cons _ _ _ u _ h₁ (.cons h₂ .nil), _ =>
          simp only [walkDisp, add_zero]
          have he : (⟨s(u, v), h₂⟩ : G.edgeSet) = ⟨s(v, u), h₁⟩ := Subtype.ext Sym2.eq_swap
          rw [he, ← neg_sub (r u) (r v), smul_neg, add_neg_cancel]
      | k + 3, w, hlen =>
          by_cases hnodup : w.support.tail.Nodup
          · exact ht v w (isCycle_of_length_ge_three_of_tail_nodup (by omega) hnodup)
          · have hnotinj : ¬ Function.Injective (fun idx : Fin w.support.tail.length => w.support.tail[idx.1]) :=
              fun h => hnodup (List.nodup_iff_injective_getElem.mpr h)
            unfold Function.Injective at hnotinj
            push_neg at hnotinj
            obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab_eq, hab_ne⟩ := hnotinj
            have hlt_or : a < b ∨ b < a := Nat.lt_or_gt.mp (fun h => hab_ne (Fin.ext h))
            have hex : ∃ i j, i < j ∧ j < w.length ∧ w.getVert (i + 1) = w.getVert (j + 1) := by
              have hlen_t : w.support.tail.length = w.length := by simp [w.length_support]
              have hget_t : ∀ (m : ℕ) (hm : m < w.support.tail.length),
                  w.support.tail[m] = w.getVert (m + 1) := fun m hm => by
                rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
              rcases hlt_or with hlt | hlt
              · refine ⟨a, b, hlt, hlen_t ▸ hb, ?_⟩
                rw [← hget_t a ha, ← hget_t b hb, hab_eq]
              · refine ⟨b, a, hlt, hlen_t ▸ ha, ?_⟩
                rw [← hget_t b hb, ← hget_t a ha, hab_eq.symm]
            obtain ⟨i, j, hij, hjlen, hveq⟩ := hex
            obtain ⟨x₁, p, q, hx₁, hp, hq, hw1⟩ := walk_split_at w (i + 1) (by omega)
            obtain ⟨x₂, q₁, q₂, hx₂, hq₁, hq₂, hq_eq⟩ := walk_split_at q (j - i) (by omega)
            have hgv_q : q.getVert (j - i) = w.getVert (j + 1) := by
              rw [hw1, SimpleGraph.Walk.getVert_append]
              split_ifs with hlt
              · omega
              · congr 1; omega
            have hx_eq : x₂ = x₁ := hx₂.trans (hgv_q.trans (hveq.symm.trans hx₁.symm))
            subst hx_eq
            have hdisp_w : walkDisp r t w = walkDisp r t (p.append q₂) + walkDisp r t q₁ := by
              rw [hw1, hq_eq, walkDisp_append, walkDisp_append, walkDisp_append]
              ring
            have hrest_len : (p.append q₂).length = w.length - (j - i) := by
              rw [SimpleGraph.Walk.length_append, hp, hq₂, hq]
              omega
            rw [hdisp_w, ih (p.append q₂).length (by omega) (p.append q₂) rfl,
              ih q₁.length (by omega) q₁ rfl, add_zero]
  intro v w
  exact hstrong w.length w rfl

lemma walkDisp_cast {a a' b : V} (h : a = a') (w : G.Walk a b) (t : G.edgeSet → ℝ) :
    walkDisp r t (h ▸ w) = walkDisp r t w := by
  subst h; rfl

lemma map_parallelSpace_eq_cycleSpace (hr : ∀ v u, G.Adj v u → r u ≠ r v) :
    Submodule.map (scaleMap G r) (parallelSpace G r) = cycleSpace G r := by
  classical
  apply le_antisymm
  · rintro t ⟨x, hx, rfl⟩ v w _
    have hex : ∀ a b (h : G.Adj a b),
        x b - x a = scaleMap G r x ⟨s(a, b), h⟩ • (r b - r a) :=
      fun a b h => (mem_parallelSpace_iff hr).mp hx a b h
    rw [walkDisp_of_exact hex w, sub_self]
  · intro t ht
    have hcomp_rep : ∀ c : G.ConnectedComponent, ∃ v : V, G.connectedComponentMk v = c :=
      fun c => c.exists_rep
    choose rep hrep using hcomp_rep
    have hreach : ∀ u : V, G.Reachable (rep (G.connectedComponentMk u)) u := fun u =>
      SimpleGraph.ConnectedComponent.exact (hrep (G.connectedComponentMk u))
    let path : ∀ u : V, G.Walk (rep (G.connectedComponentMk u)) u := fun u => (hreach u).some
    let x : V → ℂ := fun u => walkDisp r t (path u)
    have hex : ∀ u v (h : G.Adj u v), x v - x u = t ⟨s(u, v), h⟩ • (r v - r u) := by
      intro u v h
      have hcomp_eq : G.connectedComponentMk u = G.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.sound h.reachable
      have hrep_eq : rep (G.connectedComponentMk u) = rep (G.connectedComponentMk v) :=
        congrArg rep hcomp_eq
      let pv : G.Walk (rep (G.connectedComponentMk u)) v := hrep_eq.symm ▸ path v
      have hpv_disp : walkDisp r t pv = x v := walkDisp_cast hrep_eq.symm (path v) t
      let closed : G.Walk (rep (G.connectedComponentMk u)) (rep (G.connectedComponentMk u)) :=
        ((path u).append (.cons h .nil)).append pv.reverse
      have h0 : walkDisp r t closed = 0 := walkDisp_eq_zero_of_mem_cycleSpace ht closed
      simp only [closed, walkDisp_append, walkDisp_reverse, walkDisp, add_zero, hpv_disp] at h0
      change x u + t ⟨s(u, v), h⟩ • (r v - r u) + -x v = 0 at h0
      exact eq_of_sub_eq_zero (by linear_combination -h0)
    have hx_mem : x ∈ parallelSpace G r :=
      (mem_parallelSpace_iff hr).mpr fun u v h => by
        have h1 := hex u v h
        have hne : r v - r u ≠ 0 := sub_ne_zero.mpr (hr u v h)
        have hnw : ‖r v - r u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
        have hsc : edgeScale r x s(u, v) = t ⟨s(u, v), h⟩ := by
          change ((x v - x u) * star (r v - r u)).re / ‖r v - r u‖ ^ 2 = _
          rw [h1, Complex.real_smul, mul_assoc, mul_star_self_eq, ← Complex.ofReal_mul,
            Complex.ofReal_re, mul_div_cancel_right₀ _ hnw]
        rw [hsc, h1]
    refine ⟨x, hx_mem, ?_⟩
    funext ⟨e, he⟩
    refine Sym2.inductionOn e (fun u v => ?_) he
    intro hadj
    change ((x v - x u) * star (r v - r u)).re / ‖r v - r u‖ ^ 2 = t ⟨s(u, v), hadj⟩
    have hne : r v - r u ≠ 0 := sub_ne_zero.mpr (hr u v hadj)
    have hnw : ‖r v - r u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    rw [hex u v hadj, Complex.real_smul, mul_assoc, mul_star_self_eq, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_div_cancel_right₀ _ hnw]

lemma image_cell_eq_pos_cycleSpace (hr : ∀ v u, G.Adj v u → r u ≠ r v) :
    scaleMap G r '' cell G r = {t | t ∈ cycleSpace G r ∧ ∀ e, 0 < t e} := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    have ⟨hxp, hpos⟩ := (mem_cell_iff hr).mp hx
    refine ⟨?_, hpos⟩
    rw [← map_parallelSpace_eq_cycleSpace hr]
    exact ⟨x, hxp, rfl⟩
  · rintro ⟨ht, hpos⟩
    rw [← map_parallelSpace_eq_cycleSpace hr] at ht
    obtain ⟨x, hxp, rfl⟩ := ht
    exact ⟨x, (mem_cell_iff hr).mpr ⟨hxp, hpos⟩, rfl⟩

lemma transSpace_const_of_reachable {x : V → ℂ} (hx : x ∈ transSpace G)
    {u v : V} (h : G.Reachable u v) : x v = x u := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj w ih => exact ih.trans (hx _ _ hadj)

noncomputable def transSpaceEquiv (G : SimpleGraph V) :
    transSpace G ≃ₗ[ℝ] (G.ConnectedComponent → ℂ) := by
  classical
  have hcomp_rep : ∀ c : G.ConnectedComponent, ∃ v : V, G.connectedComponentMk v = c :=
    fun c => c.exists_rep
  choose rep hrep using hcomp_rep
  refine
    { toFun := fun x c => x.1 (rep c)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun v => f (G.connectedComponentMk v),
        fun v u h => congrArg f (SimpleGraph.ConnectedComponent.sound h.symm.reachable)⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        funext v
        exact transSpace_const_of_reachable hx
          (SimpleGraph.ConnectedComponent.exact (hrep (G.connectedComponentMk v))).symm
      right_inv := fun f => by
        funext c
        exact congrArg f (hrep c) }

lemma finrank_parallelSpace [Fintype V] (hr : ∀ v u, G.Adj v u → r u ≠ r v) :
    Module.finrank ℝ (parallelSpace G r) =
      2 * Nat.card G.ConnectedComponent + Module.finrank ℝ (cycleSpace G r) := by
  classical
  let f : parallelSpace G r →ₗ[ℝ] (G.edgeSet → ℝ) :=
    (scaleMap G r).comp (parallelSpace G r).subtype
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = cycleSpace G r := by
    rw [← map_parallelSpace_eq_cycleSpace hr]
    ext t
    simp [f]
  have htrans_le : transSpace G ≤ parallelSpace G r := by
    intro x hx v u h
    rw [hx v u h, sub_self, zero_mul, Complex.zero_im]
  let eKer : LinearMap.ker f ≃ₗ[ℝ] transSpace G :=
    { toFun := fun ⟨⟨x, hxp⟩, hker⟩ => ⟨x, (scaleMap_eq_zero_iff hr hxp).mp hker⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ⟨x, hxt⟩ => ⟨⟨x, htrans_le hxt⟩, (scaleMap_eq_zero_iff hr (htrans_le hxt)).mpr hxt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hker_dim : Module.finrank ℝ (LinearMap.ker f) = 2 * Nat.card G.ConnectedComponent := by
    rw [eKer.finrank_eq, (transSpaceEquiv G).finrank_eq]
    haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Complex.finrank_real_complex, Nat.card_eq_fintype_card, mul_comm]
  rw [hrange, hker_dim, add_comm] at hrank
  exact hrank.symm

/-! Section 5: Openness of planar embeddings and connected planar branch product -/

lemma seg_eq_image (a b : ℂ) :
    segment ℝ a b = (fun t : ℝ => (1 - t) • a + t • b) '' Set.Icc (0 : ℝ) 1 := by
  ext z
  simp only [segment, Set.mem_setOf_eq, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨t, ⟨ht, by linarith⟩, ?_⟩
    have : s = 1 - t := by linarith
    rw [this]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩

lemma adj_segments_inter_iff {a b c : ℂ} (hb : b ≠ a) (hc : c ≠ a) :
    (∀ z ∈ segment ℝ a b ∩ segment ℝ a c, z = a) ↔ unitDir (b - a) ≠ unitDir (c - a) := by
  constructor
  · intro hinter hdir
    have hnb : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hb)
    have hnc : 0 < ‖c - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc)
    let m := min ‖b - a‖ ‖c - a‖
    have hm : 0 < m := lt_min hnb hnc
    let z := a + (m : ℂ) * unitDir (b - a)
    have hz_ne : z ≠ a := by
      intro heq
      have h0 : (m : ℂ) * unitDir (b - a) = 0 := by linear_combination heq
      exact mul_ne_zero (by exact_mod_cast hm.ne') (nz (sub_ne_zero.mpr hb)) h0
    have hz_b : z ∈ segment ℝ a b := by
      rw [seg_eq_image]
      refine ⟨m / ‖b - a‖, ⟨div_nonneg hm.le hnb.le, (div_le_one hnb).mpr (min_le_left _ _)⟩, ?_⟩
      dsimp only
      simp only [z, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, unitDir]
      have hnb_c : (‖b - a‖ : ℂ) ≠ 0 := by exact_mod_cast hnb.ne'
      field_simp [hnb_c]; ring
    have hz_c : z ∈ segment ℝ a c := by
      rw [seg_eq_image]
      refine ⟨m / ‖c - a‖, ⟨div_nonneg hm.le hnc.le, (div_le_one hnc).mpr (min_le_right _ _)⟩, ?_⟩
      dsimp only
      have hzc : z = a + (m : ℂ) * unitDir (c - a) := by simp [z, hdir]
      rw [hzc]
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, unitDir]
      have hnc_c : (‖c - a‖ : ℂ) ≠ 0 := by exact_mod_cast hnc.ne'
      field_simp [hnc_c]; ring
    exact hz_ne (hinter z ⟨hz_b, hz_c⟩)
  · intro hne z ⟨hzb, hzc⟩
    rw [seg_eq_image] at hzb hzc
    obtain ⟨s, ⟨hs0, _⟩, hs_eq⟩ := hzb
    obtain ⟨t, ⟨ht0, _⟩, ht_eq⟩ := hzc
    by_contra hza
    have hsb : z - a = s • (b - a) := by rw [← hs_eq]; simp only [Complex.real_smul]; push_cast; ring
    have htc : z - a = t • (c - a) := by rw [← ht_eq]; simp only [Complex.real_smul]; push_cast; ring
    have hs_pos : 0 < s := lt_of_le_of_ne hs0 (fun h => by subst h; simp at hsb; exact hza (sub_eq_zero.mp hsb))
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 (fun h => by subst h; simp at htc; exact hza (sub_eq_zero.mp htc))
    have hd1 : unitDir (z - a) = unitDir (b - a) := by
      have := ray (k := 1) norm_one hs_pos (z := b - a)
      simpa [← hsb] using this
    have hd2 : unitDir (z - a) = unitDir (c - a) := by
      have := ray (k := 1) norm_one ht_pos (z := c - a)
      simpa [← htc] using this
    exact hne (hd1.symm.trans hd2)

lemma isOpen_planarEmbedding [Fintype V] (G : SimpleGraph V) :
    IsOpen {q : V → ℂ | IsPlanarEmbedding G q} := by
  classical
  rw [Metric.isOpen_iff]
  intro q₀ ⟨hinj, hvseg, heseg⟩
  have h1 : ∀ u v : V, u ≠ v → ∃ ε > 0, ∀ q, dist q q₀ < ε → q u ≠ q v := by
    intro u v huv
    have hpos : 0 < ‖q₀ u - q₀ v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => huv (hinj h))
    refine ⟨‖q₀ u - q₀ v‖ / 2, half_pos hpos, fun q hq heq => ?_⟩
    have hu : ‖q u - q₀ u‖ < ‖q₀ u - q₀ v‖ / 2 := by
      simpa [dist_eq_norm] using (dist_pi_lt_iff (half_pos hpos)).mp hq u
    have hv : ‖q v - q₀ v‖ < ‖q₀ u - q₀ v‖ / 2 := by
      simpa [dist_eq_norm] using (dist_pi_lt_iff (half_pos hpos)).mp hq v
    have htri : ‖q₀ u - q₀ v‖ ≤ ‖q u - q₀ u‖ + ‖q v - q₀ v‖ := by
      have : q₀ u - q₀ v = (q v - q₀ v) - (q u - q₀ u) := by rw [heq]; ring
      rw [this]
      calc ‖(q v - q₀ v) - (q u - q₀ u)‖ ≤ ‖q v - q₀ v‖ + ‖q u - q₀ u‖ := norm_sub_le _ _
      _ = ‖q u - q₀ u‖ + ‖q v - q₀ v‖ := add_comm _ _
    linarith
  have h2 : ∀ u v w : V, G.Adj u v → w ≠ u → w ≠ v →
      ∃ ε > 0, ∀ q, dist q q₀ < ε → q w ∉ segment ℝ (q u) (q v) := by
    intro u v w hadj hwu hwv
    let f : ℝ → ℝ := fun t => ‖q₀ w - ((1 - t) • q₀ u + t • q₀ v)‖
    have hcont : Continuous f :=
      (continuous_const.sub ((continuous_const.sub continuous_id).smul continuous_const |>.add
        (continuous_id.smul continuous_const))).norm
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hcont.continuousOn
    have hmpos : 0 < f t₀ := by
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h => ?_)
      have hmem : q₀ w ∈ segment ℝ (q₀ u) (q₀ v) := by
        rw [seg_eq_image]; exact ⟨t₀, ht₀, h.symm⟩
      rcases hvseg u v w hadj hmem with rfl | rfl
      · exact hwu rfl
      · exact hwv rfl
    refine ⟨f t₀ / 3, by linarith, fun q hq hmem => ?_⟩
    rw [seg_eq_image] at hmem
    obtain ⟨t, ⟨ht0, ht1⟩, hteq⟩ := hmem
    have hft : f t₀ ≤ f t := hmin ⟨ht0, ht1⟩
    have hdw : ‖q w - q₀ w‖ < f t₀ / 3 := by
      simpa [dist_eq_norm] using (dist_pi_lt_iff (by linarith)).mp hq w
    have hdu : ‖q u - q₀ u‖ < f t₀ / 3 := by
      simpa [dist_eq_norm] using (dist_pi_lt_iff (by linarith)).mp hq u
    have hdv : ‖q v - q₀ v‖ < f t₀ / 3 := by
      simpa [dist_eq_norm] using (dist_pi_lt_iff (by linarith)).mp hq v
    have hdiff : q₀ w - ((1 - t) • q₀ u + t • q₀ v) =
        (q₀ w - q w) + (1 - t) • (q u - q₀ u) + t • (q v - q₀ v) := by
      rw [← hteq]; simp only [Complex.real_smul]; push_cast; ring
    have hbound : f t ≤ ‖q₀ w - q w‖ + (1 - t) * ‖q u - q₀ u‖ + t * ‖q v - q₀ v‖ := by
      dsimp only [f]
      rw [hdiff]
      calc ‖(q₀ w - q w) + (1 - t) • (q u - q₀ u) + t • (q v - q₀ v)‖
          ≤ ‖(q₀ w - q w) + (1 - t) • (q u - q₀ u)‖ + ‖t • (q v - q₀ v)‖ := norm_add_le _ _
        _ ≤ ‖q₀ w - q w‖ + ‖(1 - t) • (q u - q₀ u)‖ + ‖t • (q v - q₀ v)‖ := by
              gcongr; exact norm_add_le _ _
        _ = ‖q₀ w - q w‖ + (1 - t) * ‖q u - q₀ u‖ + t * ‖q v - q₀ v‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    rw [norm_sub_rev] at hbound
    have : (1 - t) * ‖q u - q₀ u‖ + t * ‖q v - q₀ v‖ ≤ (1 - t) * (f t₀ / 3) + t * (f t₀ / 3) := by
      gcongr <;> linarith
    linarith
  have h3 : ∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
      u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
      ∃ ε > 0, ∀ q, dist q q₀ < ε → Disjoint (segment ℝ (q u₁) (q v₁)) (segment ℝ (q u₂) (q v₂)) := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ h11 h12 h21 h22
    let f : ℝ × ℝ → ℝ := fun s =>
      ‖((1 - s.1) • q₀ u₁ + s.1 • q₀ v₁) - ((1 - s.2) • q₀ u₂ + s.2 • q₀ v₂)‖
    have hcont : Continuous f := by
      refine Continuous.norm ?_
      exact (((continuous_const.sub continuous_fst).smul continuous_const).add
        (continuous_fst.smul continuous_const)).sub
        (((continuous_const.sub continuous_snd).smul continuous_const).add
        (continuous_snd.smul continuous_const))
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hne : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
      (Set.nonempty_Icc.mpr zero_le_one).prod (Set.nonempty_Icc.mpr zero_le_one)
    obtain ⟨s₀, hs₀, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hmpos : 0 < f s₀ := by
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h => ?_)
      have hsym : s(u₁, v₁) ≠ s(u₂, v₂) := by
        rw [ne_eq, Sym2.eq_iff]; push_neg; exact ⟨fun h' => (h11 h').elim, fun h' => (h12 h').elim⟩
      have hmem1 : (1 - s₀.1) • q₀ u₁ + s₀.1 • q₀ v₁ ∈ segment ℝ (q₀ u₁) (q₀ v₁) := by
        rw [seg_eq_image]; exact ⟨s₀.1, hs₀.1, rfl⟩
      have hmem2 : (1 - s₀.1) • q₀ u₁ + s₀.1 • q₀ v₁ ∈ segment ℝ (q₀ u₂) (q₀ v₂) := by
        rw [h, seg_eq_image]; exact ⟨s₀.2, hs₀.2, rfl⟩
      obtain ⟨w, hw1, hw2, _⟩ := heseg u₁ v₁ u₂ v₂ h₁ h₂ hsym _ ⟨hmem1, hmem2⟩
      rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
      · exact h11 rfl
      · exact h12 rfl
      · exact h21 rfl
      · exact h22 rfl
    refine ⟨f s₀ / 3, by linarith, fun q hq => ?_⟩
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rw [seg_eq_image] at hz1 hz2
    obtain ⟨t₁, ht₁, h1eq⟩ := hz1
    obtain ⟨t₂, ht₂, h2eq⟩ := hz2
    have hft : f s₀ ≤ f (t₁, t₂) := hmin ⟨ht₁, ht₂⟩
    have hd : ∀ v, ‖q v - q₀ v‖ < f s₀ / 3 := fun v => by
      simpa [dist_eq_norm] using (dist_pi_lt_iff (by linarith)).mp hq v
    have hdiff : ((1 - t₁) • q₀ u₁ + t₁ • q₀ v₁) - ((1 - t₂) • q₀ u₂ + t₂ • q₀ v₂) =
        ((1 - t₁) • (q₀ u₁ - q u₁) + t₁ • (q₀ v₁ - q v₁)) +
        ((1 - t₂) • (q u₂ - q₀ u₂) + t₂ • (q v₂ - q₀ v₂)) := by
      have hzz : (1 - t₁) • q u₁ + t₁ • q v₁ = (1 - t₂) • q u₂ + t₂ • q v₂ := h1eq.trans h2eq.symm
      simp only [Complex.real_smul] at hzz ⊢
      linear_combination hzz
    have hbound1 : ‖(1 - t₁) • (q₀ u₁ - q u₁) + t₁ • (q₀ v₁ - q v₁)‖ < f s₀ / 3 := by
      calc ‖(1 - t₁) • (q₀ u₁ - q u₁) + t₁ • (q₀ v₁ - q v₁)‖
          ≤ ‖(1 - t₁) • (q₀ u₁ - q u₁)‖ + ‖t₁ • (q₀ v₁ - q v₁)‖ := norm_add_le _ _
        _ = (1 - t₁) * ‖q u₁ - q₀ u₁‖ + t₁ * ‖q v₁ - q₀ v₁‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith [ht₁.2]), abs_of_nonneg ht₁.1,
                norm_sub_rev (q₀ u₁), norm_sub_rev (q₀ v₁)]
        _ < (1 - t₁) * (f s₀ / 3) + t₁ * (f s₀ / 3) := by
              rcases eq_or_lt_of_le ht₁.1 with ht10 | ht1p
              · rw [← ht10]; simp [hd u₁]
              · have h1le : (1 - t₁) * ‖q u₁ - q₀ u₁‖ ≤ (1 - t₁) * (f s₀ / 3) :=
                  mul_le_mul_of_nonneg_left (hd u₁).le (by linarith [ht₁.2])
                have h2lt : t₁ * ‖q v₁ - q₀ v₁‖ < t₁ * (f s₀ / 3) :=
                  mul_lt_mul_of_pos_left (hd v₁) ht1p
                linarith
        _ = f s₀ / 3 := by ring
    have hbound2 : ‖(1 - t₂) • (q u₂ - q₀ u₂) + t₂ • (q v₂ - q₀ v₂)‖ < f s₀ / 3 := by
      calc ‖(1 - t₂) • (q u₂ - q₀ u₂) + t₂ • (q v₂ - q₀ v₂)‖
          ≤ ‖(1 - t₂) • (q u₂ - q₀ u₂)‖ + ‖t₂ • (q v₂ - q₀ v₂)‖ := norm_add_le _ _
        _ = (1 - t₂) * ‖q u₂ - q₀ u₂‖ + t₂ * ‖q v₂ - q₀ v₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith [ht₂.2]), abs_of_nonneg ht₂.1]
        _ < (1 - t₂) * (f s₀ / 3) + t₂ * (f s₀ / 3) := by
              rcases eq_or_lt_of_le ht₂.1 with ht20 | ht2p
              · rw [← ht20]; simp [hd u₂]
              · have h1le : (1 - t₂) * ‖q u₂ - q₀ u₂‖ ≤ (1 - t₂) * (f s₀ / 3) :=
                  mul_le_mul_of_nonneg_left (hd u₂).le (by linarith [ht₂.2])
                have h2lt : t₂ * ‖q v₂ - q₀ v₂‖ < t₂ * (f s₀ / 3) :=
                  mul_lt_mul_of_pos_left (hd v₂) ht2p
                linarith
        _ = f s₀ / 3 := by ring
    have htot : f (t₁, t₂) < 2 * (f s₀ / 3) := by
      dsimp only [f]; rw [hdiff]
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    linarith
  have h4 : ∀ v u w : V, G.Adj v u → G.Adj v w → u ≠ w →
      ∃ ε > 0, ∀ q, dist q q₀ < ε → unitDir (q u - q v) ≠ unitDir (q w - q v) := by
    intro v u w hu hw huw
    have hne_u : q₀ u ≠ q₀ v := fun h => hu.ne (hinj h).symm
    have hne_w : q₀ w ≠ q₀ v := fun h => hw.ne (hinj h).symm
    have hdir_ne : unitDir (q₀ u - q₀ v) ≠ unitDir (q₀ w - q₀ v) := by
      rw [← adj_segments_inter_iff hne_u hne_w]
      intro z hz
      have hsym : s(v, u) ≠ s(v, w) := by
        rw [ne_eq, Sym2.eq_iff]; push_neg; exact ⟨fun _ => huw, fun h => (hw.ne h).elim⟩
      obtain ⟨x, hx1, hx2, hzx⟩ := heseg v u v w hu hw hsym z hz
      rcases hx1 with rfl | rfl <;> rcases hx2 with h2 | h2
      · exact hzx
      · exact (hw.ne h2).elim
      · exact (hu.ne h2.symm).elim
      · exact (huw h2).elim
    have hsubu : Continuous (fun q : V → ℂ => q u - q v) :=
      (continuous_apply u).sub (continuous_apply v)
    have hsubw : Continuous (fun q : V → ℂ => q w - q v) :=
      (continuous_apply w).sub (continuous_apply v)
    have hcont : ContinuousAt (fun q : V → ℂ => (unitDir (q u - q v), unitDir (q w - q v))) q₀ :=
      (ContinuousAt.comp (g := unitDir) (f := fun q : V → ℂ => q u - q v)
        (continuousAt_unitDir (sub_ne_zero.mpr hne_u)) hsubu.continuousAt).prodMk
      (ContinuousAt.comp (g := unitDir) (f := fun q : V → ℂ => q w - q v)
        (continuousAt_unitDir (sub_ne_zero.mpr hne_w)) hsubw.continuousAt)
    have hnhds := hcont.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hdir_ne)
    exact Metric.mem_nhds_iff.mp hnhds
  -- Combine finitely many radii
  let r1 : V × V → ℝ := fun p => if h : p.1 ≠ p.2 then (h1 p.1 p.2 h).choose else 1
  let r2 : V × V × V → ℝ := fun p =>
    if h : G.Adj p.1 p.2.1 ∧ p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1 then
      (h2 p.1 p.2.1 p.2.2 h.1 h.2.1 h.2.2).choose else 1
  let r3 : (V × V) × (V × V) → ℝ := fun p =>
    if h : G.Adj p.1.1 p.1.2 ∧ G.Adj p.2.1 p.2.2 ∧
        p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 then
      (h3 p.1.1 p.1.2 p.2.1 p.2.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).choose else 1
  let r4 : V × V × V → ℝ := fun p =>
    if h : G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2 ∧ p.2.1 ≠ p.2.2 then
      (h4 p.1 p.2.1 p.2.2 h.1 h.2.1 h.2.2).choose else 1
  let S : Finset ℝ :=
    {1} ∪ Finset.univ.image r1 ∪ Finset.univ.image r2 ∪ Finset.univ.image r3 ∪ Finset.univ.image r4
  have hSne : S.Nonempty := ⟨1, by simp [S]⟩
  have hSpos : ∀ x ∈ S, 0 < x := by
    intro x hx
    simp only [S, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ((((rfl | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩)
    · exact one_pos
    · dsimp only [r1]; split_ifs with h; exact (h1 _ _ h).choose_spec.1; exact one_pos
    · dsimp only [r2]; split_ifs with h; exact (h2 _ _ _ h.1 h.2.1 h.2.2).choose_spec.1; exact one_pos
    · dsimp only [r3]; split_ifs with h; exact (h3 _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).choose_spec.1; exact one_pos
    · dsimp only [r4]; split_ifs with h; exact (h4 _ _ _ h.1 h.2.1 h.2.2).choose_spec.1; exact one_pos
  let ε := S.min' hSne
  have hεpos : 0 < ε := hSpos ε (Finset.min'_mem S hSne)
  refine ⟨ε, hεpos, fun q hq => ?_⟩
  rw [Metric.mem_ball] at hq
  have hq_inj : Function.Injective q := by
    intro u v heq
    by_contra huv
    have hle : ε ≤ r1 (u, v) := Finset.min'_le _ _ (by simp [S])
    have hr1 : r1 (u, v) = (h1 u v huv).choose := dif_pos huv
    exact (h1 u v huv).choose_spec.2 q (lt_of_lt_of_le hq (hr1 ▸ hle)) heq
  refine ⟨hq_inj, ?_, ?_⟩
  · intro u v w hadj hmem
    by_contra hnot
    push_neg at hnot
    have hle : ε ≤ r2 (u, v, w) := Finset.min'_le _ _ (by simp [S])
    have hcond : G.Adj u v ∧ w ≠ u ∧ w ≠ v := ⟨hadj, hnot.1, hnot.2⟩
    have hr2 : r2 (u, v, w) = (h2 u v w hadj hnot.1 hnot.2).choose := dif_pos hcond
    exact (h2 u v w hadj hnot.1 hnot.2).choose_spec.2 q (lt_of_lt_of_le hq (hr2 ▸ hle)) hmem
  · intro u₁ v₁ u₂ v₂ ha₁ ha₂ hsym z ⟨hz1, hz2⟩
    by_cases hshare : u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂
    · have hadj_case : ∀ a b c : V, G.Adj a b → G.Adj a c → b ≠ c →
          z ∈ segment ℝ (q a) (q b) → z ∈ segment ℝ (q a) (q c) → z = q a := by
        intro a b c hab hac hbc hzb hzc
        have hle : ε ≤ r4 (a, b, c) := Finset.min'_le _ _ (by simp [S])
        have hcond : G.Adj a b ∧ G.Adj a c ∧ b ≠ c := ⟨hab, hac, hbc⟩
        have hr4 : r4 (a, b, c) = (h4 a b c hab hac hbc).choose := dif_pos hcond
        have hdir := (h4 a b c hab hac hbc).choose_spec.2 q (lt_of_lt_of_le hq (hr4 ▸ hle))
        exact (adj_segments_inter_iff (fun h => hab.ne (hq_inj h).symm)
          (fun h => hac.ne (hq_inj h).symm)).mpr hdir z ⟨hzb, hzc⟩
      rcases hshare with rfl | rfl | rfl | rfl
      · have hne : v₁ ≠ v₂ := fun h => hsym (by rw [h])
        exact ⟨u₁, Or.inl rfl, Or.inl rfl, hadj_case u₁ v₁ v₂ ha₁ ha₂ hne hz1 hz2⟩
      · have hne : v₁ ≠ u₂ := fun h => hsym (by rw [h, Sym2.eq_swap])
        rw [segment_symm] at hz2
        exact ⟨u₁, Or.inl rfl, Or.inr rfl, hadj_case u₁ v₁ u₂ ha₁ ha₂.symm hne hz1 hz2⟩
      · have hne : u₁ ≠ v₂ := fun h => hsym (by rw [h, Sym2.eq_swap])
        rw [segment_symm] at hz1
        exact ⟨v₁, Or.inr rfl, Or.inl rfl, hadj_case v₁ u₁ v₂ ha₁.symm ha₂ hne hz1 hz2⟩
      · have hne : u₁ ≠ u₂ := fun h => hsym (by rw [h])
        rw [segment_symm] at hz1 hz2
        exact ⟨v₁, Or.inr rfl, Or.inr rfl, hadj_case v₁ u₁ u₂ ha₁.symm ha₂.symm hne hz1 hz2⟩
    · push_neg at hshare
      have hcond : G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ :=
        ⟨ha₁, ha₂, hshare.1, hshare.2.1, hshare.2.2.1, hshare.2.2.2⟩
      have hle : ε ≤ r3 ((u₁, v₁), (u₂, v₂)) := Finset.min'_le _ _ (by simp [S])
      have hr3 : r3 ((u₁, v₁), (u₂, v₂)) =
          (h3 u₁ v₁ u₂ v₂ ha₁ ha₂ hshare.1 hshare.2.1 hshare.2.2.1 hshare.2.2.2).choose :=
        dif_pos hcond
      have hdisj := (h3 u₁ v₁ u₂ v₂ ha₁ ha₂ hshare.1 hshare.2.1 hshare.2.2.1 hshare.2.2.2).choose_spec.2
        q (lt_of_lt_of_le hq (hr3 ▸ hle))
      exact (Set.disjoint_left.mp hdisj hz1 hz2).elim

lemma planarEmbedding_mul_const {c : ℂ} (hc : c ≠ 0) {x : V → ℂ} :
    IsPlanarEmbedding G (fun v => c * x v) ↔ IsPlanarEmbedding G x := by
  have hseg : ∀ a b z : ℂ, c * z ∈ segment ℝ (c * a) (c * b) ↔ z ∈ segment ℝ a b := by
    intro a b z
    simp only [seg_eq_image, Set.mem_image]
    constructor
    · rintro ⟨t, ht, heq⟩
      refine ⟨t, ht, mul_left_cancel₀ hc ?_⟩
      simpa [Complex.real_smul, mul_add, mul_left_comm] using heq
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_⟩
      simp only [Complex.real_smul]; ring
  constructor
  · rintro ⟨hinj, hv, he⟩
    refine ⟨fun u v h => hinj (by simp [h]), fun u v w hadj hmem => ?_, ?_⟩
    · exact hv u v w hadj ((hseg (x u) (x v) (x w)).mpr hmem)
    · intro u₁ v₁ u₂ v₂ ha₁ ha₂ hsym z ⟨hz1, hz2⟩
      obtain ⟨w, hw1, hw2, hcz⟩ := he u₁ v₁ u₂ v₂ ha₁ ha₂ hsym (c * z)
        ⟨(hseg _ _ _).mpr hz1, (hseg _ _ _).mpr hz2⟩
      exact ⟨w, hw1, hw2, mul_left_cancel₀ hc hcz⟩
  · rintro ⟨hinj, hv, he⟩
    refine ⟨fun u v h => hinj (mul_left_cancel₀ hc h), fun u v w hadj hmem => ?_, ?_⟩
    · exact hv u v w hadj ((hseg (x u) (x v) (x w)).mp hmem)
    · intro u₁ v₁ u₂ v₂ ha₁ ha₂ hsym z ⟨hz1, hz2⟩
      have hcz : c * (z / c) = z := mul_div_cancel₀ z hc
      obtain ⟨w, hw1, hw2, hzw⟩ := he u₁ v₁ u₂ v₂ ha₁ ha₂ hsym (z / c)
        ⟨(hseg _ _ _).mp (hcz.symm ▸ hz1), (hseg _ _ _).mp (hcz.symm ▸ hz2)⟩
      exact ⟨w, hw1, hw2, by rw [← hcz, hzw]⟩

lemma activeRot_const_of_connected (hconn : G.Connected) {k : V → ℂ} (hk : k ∈ ActiveRot G) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, k v = c := by
  obtain ⟨v₀⟩ := hconn.nonempty
  refine ⟨k v₀, hk.1 v₀, fun v => ?_⟩
  obtain ⟨w⟩ := hconn v₀ v
  induction w with
  | nil => rfl
  | cons hadj w ih => exact ih.trans (hk.2.1 _ _ hadj).symm

noncomputable def planarBranchHomeomorph (hconn : G.Connected)
    (hr : ∀ v u, G.Adj v u → r u ≠ r v) :
    ActiveRot G × planarCell G r ≃ₜ planarBranch G r := by
  let e := branchHomeomorph hr
  have hmem_iff : ∀ (k : ActiveRot G) (x : cell G r),
      IsPlanarEmbedding G (e (k, x)).1 ↔ IsPlanarEmbedding G x.1 := by
    intro k x
    obtain ⟨c, hc, hkc⟩ := activeRot_const_of_connected hconn k.2
    have hcnz : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
    have hfun : (e (k, x)).1 = fun v => c * x.1 v := by
      funext v; change k.1 v * x.1 v = c * x.1 v; rw [hkc v]
    rw [hfun]
    exact planarEmbedding_mul_const hcnz
  refine
    { toFun := fun p =>
        ⟨(e (p.1, ⟨p.2.1, p.2.2.1⟩)).1, (e (p.1, ⟨p.2.1, p.2.2.1⟩)).2,
          (hmem_iff p.1 ⟨p.2.1, p.2.2.1⟩).mpr p.2.2.2⟩
      invFun := fun q =>
        let p := e.symm ⟨q.1, q.2.1⟩
        (p.1, ⟨p.2.1, p.2.2, (hmem_iff p.1 p.2).mp (by
          have hval : (e (p.1, p.2)).1 = q.1 := congrArg Subtype.val (e.apply_symm_apply ⟨q.1, q.2.1⟩)
          rw [hval]
          exact q.2.2)⟩)
      left_inv := by
        rintro ⟨k, ⟨x, hxc, hxp⟩⟩
        have h := e.symm_apply_apply (k, ⟨x, hxc⟩)
        apply Prod.ext
        · dsimp only
          exact congrArg Prod.fst h
        · apply Subtype.ext
          dsimp only
          exact congrArg (fun z => z.2.1) h
      right_inv := by
        rintro ⟨q, hqb, hqp⟩
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val (e.apply_symm_apply ⟨q, hqb⟩)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp (e.continuous.comp
          (continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)))
      continuous_invFun := by
        have hcomp : Continuous (fun q : planarBranch G r => e.symm ⟨q.1, q.2.1⟩) :=
          e.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
        refine Continuous.prodMk (continuous_fst.comp hcomp) ?_
        exact Continuous.subtype_mk (continuous_subtype_val.comp (continuous_snd.comp hcomp)) _ }

/-! Section 6: Finite union of open convex polyhedral cones for `planarCell G r` -/

def IsFinUnionOpenPolyCone (L : Submodule ℝ (V → ℂ)) (S : Set (V → ℂ)) : Prop :=
  ∃ U : Set (Set (V → ℂ)), U.Finite ∧
    (∀ C ∈ U, IsOpenPolyhedralCone L C) ∧ S = ⋃ C ∈ U, C

lemma isFinUnion_of_isOpenPolyCone {L : Submodule ℝ (V → ℂ)} {S : Set (V → ℂ)}
    (hS : IsOpenPolyhedralCone L S) : IsFinUnionOpenPolyCone L S :=
  ⟨{S}, Set.finite_singleton S, fun _ h => by rwa [Set.mem_singleton_iff.mp h], by simp⟩

lemma isFinUnion_empty (L : Submodule ℝ (V → ℂ)) : IsFinUnionOpenPolyCone L ∅ :=
  ⟨∅, Set.finite_empty, fun _ h => h.elim, by simp⟩

lemma isFinUnion_inter {L : Submodule ℝ (V → ℂ)} {S T : Set (V → ℂ)}
    (hS : IsFinUnionOpenPolyCone L S) (hT : IsFinUnionOpenPolyCone L T) :
    IsFinUnionOpenPolyCone L (S ∩ T) := by
  classical
  obtain ⟨U₁, hU₁f, hU₁c, rfl⟩ := hS
  obtain ⟨U₂, hU₂f, hU₂c, rfl⟩ := hT
  refine ⟨(fun p : Set (V → ℂ) × Set (V → ℂ) => p.1 ∩ p.2) '' (U₁ ×ˢ U₂),
    (hU₁f.prod hU₂f).image _, ?_, ?_⟩
  · rintro _ ⟨⟨C₁, C₂⟩, ⟨h1, h2⟩, rfl⟩
    obtain ⟨F₁, rfl⟩ := hU₁c C₁ h1
    obtain ⟨F₂, rfl⟩ := hU₂c C₂ h2
    refine ⟨F₁ ∪ F₂, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_union]
    constructor
    · rintro ⟨⟨hxL, h1⟩, ⟨_, h2⟩⟩
      refine ⟨hxL, fun f hf => ?_⟩
      rcases hf with hf1 | hf2
      · exact h1 f hf1
      · exact h2 f hf2
    · rintro ⟨hxL, hall⟩
      exact ⟨⟨hxL, fun f hf => hall f (Or.inl hf)⟩, ⟨hxL, fun f hf => hall f (Or.inr hf)⟩⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image, Set.mem_prod, exists_prop]
    constructor
    · rintro ⟨⟨C₁, h1, hx1⟩, ⟨C₂, h2, hx2⟩⟩
      exact ⟨C₁ ∩ C₂, ⟨(C₁, C₂), ⟨h1, h2⟩, rfl⟩, hx1, hx2⟩
    · rintro ⟨_, ⟨⟨C₁, C₂⟩, ⟨h1, h2⟩, rfl⟩, hx1, hx2⟩
      exact ⟨⟨C₁, h1, hx1⟩, ⟨C₂, h2, hx2⟩⟩

lemma isFinUnion_compl_closedCone {L : Submodule ℝ (V → ℂ)}
    (H : Finset ((V → ℂ) →ₗ[ℝ] ℝ)) :
    IsFinUnionOpenPolyCone L {x | x ∈ L ∧ ¬ ∀ f ∈ H, 0 ≤ f x} := by
  classical
  refine ⟨(fun f : (V → ℂ) →ₗ[ℝ] ℝ => {x | x ∈ L ∧ 0 < (-f) x}) '' (H : Set _),
    H.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨f, _, rfl⟩
    refine ⟨{-f}, ?_⟩
    ext x
    simp
  · ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_image, Finset.mem_coe, exists_prop]
    constructor
    · rintro ⟨hxL, hnot⟩
      push_neg at hnot
      obtain ⟨f, hf, hlt⟩ := hnot
      exact ⟨{y | y ∈ L ∧ 0 < (-f) y}, ⟨f, hf, rfl⟩, hxL, by simpa using hlt⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, hxL, hpos⟩
      refine ⟨hxL, fun hall => ?_⟩
      have hge := hall f hf
      simp only [LinearMap.neg_apply, Left.neg_pos_iff] at hpos
      linarith

lemma isFinUnion_inter_finset {α : Type*} {L : Submodule ℝ (V → ℂ)} {S₀ : Set (V → ℂ)}
    (hS₀ : IsFinUnionOpenPolyCone L S₀) (I : Finset α) (P : α → Set (V → ℂ))
    (hP : ∀ i ∈ I, IsFinUnionOpenPolyCone L (P i)) :
    IsFinUnionOpenPolyCone L (S₀ ∩ ⋂ i ∈ I, P i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using hS₀
  | insert a s ha ih =>
      have heq : S₀ ∩ ⋂ i ∈ insert a s, P i = (S₀ ∩ ⋂ i ∈ s, P i) ∩ P a := by
        ext x; simp; tauto
      rw [heq]
      exact isFinUnion_inter
        (ih fun i hi => hP i (Finset.mem_insert_of_mem hi))
        (hP a (Finset.mem_insert_self a s))

/-- Linear functional `x ↦ ((x v - x u) * star d).re`. -/
def linDot (u v : V) (d : ℂ) : (V → ℂ) →ₗ[ℝ] ℝ where
  toFun x := ((x v - x u) * star d).re
  map_add' x y := by
    have : ((x + y) v - (x + y) u) * star d = (x v - x u) * star d + (y v - y u) * star d := by
      simp only [Pi.add_apply]; ring
    rw [this, Complex.add_re]
  map_smul' c x := by
    have : ((c • x) v - (c • x) u) * star d = (c : ℂ) * ((x v - x u) * star d) := by
      simp only [Pi.smul_apply, Complex.real_smul]; ring
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl

/-- Linear functional `x ↦ ((x v - x u) * star d).im`. -/
def linCross (u v : V) (d : ℂ) : (V → ℂ) →ₗ[ℝ] ℝ where
  toFun x := ((x v - x u) * star d).im
  map_add' x y := by
    have : ((x + y) v - (x + y) u) * star d = (x v - x u) * star d + (y v - y u) * star d := by
      simp only [Pi.add_apply]; ring
    rw [this, Complex.add_im]
  map_smul' c x := by
    have : ((c • x) v - (c • x) u) * star d = (c : ℂ) * ((x v - x u) * star d) := by
      simp only [Pi.smul_apply, Complex.real_smul]; ring
    rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rfl

lemma vertex_on_edge_iff_lin (hr : ∀ v u, G.Adj v u → r u ≠ r v)
    {u v w : V} (hadj : G.Adj u v) {x : V → ℂ} (hx : x ∈ cell G r) :
    x w ∈ segment ℝ (x u) (x v) ↔
      0 ≤ linCross u w (r v - r u) x ∧
      0 ≤ (-linCross u w (r v - r u)) x ∧
      0 ≤ linDot u w (r v - r u) x ∧
      0 ≤ linDot w v (r v - r u) x := by
  set d := r v - r u
  have hd : d ≠ 0 := sub_ne_zero.mpr (hr u v hadj)
  have hdn : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  obtain ⟨t, ht, hxv⟩ := hx u v hadj
  change x v - x u = t • d at hxv
  have hdot_uv : linDot u v d x = t * ‖d‖ ^ 2 := by
    simp only [linDot, LinearMap.coe_mk, AddHom.coe_mk, hxv, Complex.real_smul, mul_assoc,
      mul_star_self_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hdot_sub : linDot w v d x = linDot u v d x - linDot u w d x := by
    simp only [linDot, LinearMap.coe_mk, AddHom.coe_mk]
    have : (x v - x w) * star d = (x v - x u) * star d - (x w - x u) * star d := by ring
    rw [this, Complex.sub_re]
  constructor
  · intro hmem
    rw [seg_eq_image] at hmem
    obtain ⟨s, ⟨hs0, hs1⟩, hseq⟩ := hmem
    have hxw : x w - x u = (s * t) • d := by
      have : x w - x u = s • (x v - x u) := by rw [← hseq]; simp only [Complex.real_smul]; push_cast; ring
      rw [this, hxv, mul_smul]
    have hcr : linCross u w d x = 0 := by
      simp only [linCross, LinearMap.coe_mk, AddHom.coe_mk, hxw, Complex.real_smul, mul_assoc,
        mul_star_self_eq, ← Complex.ofReal_mul, Complex.ofReal_im]
    have hdt : linDot u w d x = (s * t) * ‖d‖ ^ 2 := by
      simp only [linDot, LinearMap.coe_mk, AddHom.coe_mk, hxw, Complex.real_smul, mul_assoc,
        mul_star_self_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
    refine ⟨by linarith, by simp [hcr], by rw [hdt]; positivity, ?_⟩
    rw [hdot_sub, hdot_uv, hdt]
    have hmul_le : s * t ≤ t := by nlinarith
    nlinarith
  · rintro ⟨hc1, hc2, hd1, hd2⟩
    have him : ((x w - x u) * star d).im = 0 := by
      simp only [LinearMap.neg_apply, linCross, LinearMap.coe_mk, AddHom.coe_mk] at hc1 hc2
      linarith
    have hpar := (parallel_complex_iff hd).mp him
    set α := ((x w - x u) * star d).re / ‖d‖ ^ 2
    have hα0 : 0 ≤ α := div_nonneg hd1 hdn.le
    have hαt : α ≤ t := by
      rw [div_le_iff₀ hdn]
      rw [hdot_sub, hdot_uv] at hd2
      simp only [linDot, LinearMap.coe_mk, AddHom.coe_mk] at hd2
      linarith
    rw [seg_eq_image]
    refine ⟨α / t, ⟨div_nonneg hα0 ht.le, (div_le_one ht).mpr hαt⟩, ?_⟩
    dsimp only
    have h1 : x w = x u + α • d := eq_add_of_sub_eq' hpar
    rw [h1]
    have : (1 - α / t) • x u + (α / t) • x v = x u + (α / t) • (x v - x u) := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [this, hxv, smul_smul, div_mul_cancel₀ _ ht.ne']

lemma disjoint_edges_inter_closedCone (hr : ∀ v u, G.Adj v u → r u ≠ r v)
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) :
    ∃ H : Finset ((V → ℂ) →ₗ[ℝ] ℝ),
      ∀ x ∈ cell G r,
        (∃ z, z ∈ segment ℝ (x u₁) (x v₁) ∩ segment ℝ (x u₂) (x v₂)) ↔
          ∀ f ∈ H, 0 ≤ f x := by
  classical
  set d₁ := r v₁ - r u₁
  set d₂ := r v₂ - r u₂
  have hd₁ : d₁ ≠ 0 := sub_ne_zero.mpr (hr u₁ v₁ h₁)
  have hd₂ : d₂ ≠ 0 := sub_ne_zero.mpr (hr u₂ v₂ h₂)
  have hdn₁ : 0 < ‖d₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd₁)
  -- Cross product Δ = (d₁ * star d₂).im = d₁.im * d₂.re - d₁.re * d₂.im
  set Δ := (d₁ * star d₂).im
  by_cases hΔ : Δ ≠ 0
  · -- Non-parallel case: unique Cramer intersection α₁ • d₁ - α₂ • d₂ = x u₂ - x u₁
    -- Taking (· * star d₂).im: α₁ * Δ = ((x u₂ - x u₁) * star d₂).im
    -- Taking (· * star d₁).im: -α₂ * (-Δ) = α₂ * Δ = ((x u₂ - x u₁) * star d₁).im
    let α₁ : (V → ℂ) →ₗ[ℝ] ℝ := Δ⁻¹ • linCross u₁ u₂ d₂
    let α₂ : (V → ℂ) →ₗ[ℝ] ℝ := Δ⁻¹ • linCross u₁ u₂ d₁
    let t₁ : (V → ℂ) →ₗ[ℝ] ℝ := (LinearMap.proj ⟨s(u₁, v₁), h₁⟩).comp (scaleMap G r)
    let t₂ : (V → ℂ) →ₗ[ℝ] ℝ := (LinearMap.proj ⟨s(u₂, v₂), h₂⟩).comp (scaleMap G r)
    refine ⟨{α₁, t₁ - α₁, α₂, t₂ - α₂}, fun x hx => ?_⟩
    obtain ⟨s₁, hs₁, hxv₁⟩ := hx u₁ v₁ h₁
    obtain ⟨s₂, hs₂, hxv₂⟩ := hx u₂ v₂ h₂
    have ht₁_eq : t₁ x = s₁ := by
      change ((x v₁ - x u₁) * star d₁).re / ‖d₁‖ ^ 2 = s₁
      rw [hxv₁, Complex.real_smul, mul_assoc, mul_star_self_eq, ← Complex.ofReal_mul,
        Complex.ofReal_re, mul_div_cancel_right₀ _ hdn₁.ne']
    have ht₂_eq : t₂ x = s₂ := by
      have hdn₂ : ‖d₂‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hd₂)).ne'
      change ((x v₂ - x u₂) * star d₂).re / ‖d₂‖ ^ 2 = s₂
      rw [hxv₂, Complex.real_smul, mul_assoc, mul_star_self_eq, ← Complex.ofReal_mul,
        Complex.ofReal_re, mul_div_cancel_right₀ _ hdn₂]
    -- Cramer identity: for any w : ℂ, ((w * star d₂).im / Δ) • d₁ - ((w * star d₁).im / Δ) • d₂ = w
    have hcramer : ∀ w : ℂ,
        (Δ⁻¹ * (w * star d₂).im) • d₁ - (Δ⁻¹ * (w * star d₁).im) • d₂ = w := by
      intro w
      have hsc : Δ • ((Δ⁻¹ * (w * star d₂).im) • d₁ - (Δ⁻¹ * (w * star d₁).im) • d₂) = Δ • w := by
        rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel_left₀ hΔ, mul_inv_cancel_left₀ hΔ]
        apply Complex.ext <;>
          simp [Δ, Complex.real_smul, Complex.star_def] <;> ring
      exact smul_right_injective ℂ hΔ hsc
    have hcramer_uniq : ∀ (a b : ℝ) (w : ℂ), a • d₁ - b • d₂ = w →
        a = Δ⁻¹ * (w * star d₂).im ∧ b = Δ⁻¹ * (w * star d₁).im := by
      intro a b w heq
      have h_im2 : (w * star d₂).im = a * Δ := by
        rw [← heq]
        have : (a • d₁ - b • d₂) * star d₂ = (a : ℂ) * (d₁ * star d₂) - (b : ℂ) * (d₂ * star d₂) := by
          simp only [Complex.real_smul]; ring
        rw [this, mul_star_self_eq, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, ← Complex.ofReal_mul, Complex.ofReal_im, sub_zero]
      have h_im1 : (w * star d₁).im = b * Δ := by
        rw [← heq]
        have : (a • d₁ - b • d₂) * star d₁ = (a : ℂ) * (d₁ * star d₁) - (b : ℂ) * (d₂ * star d₁) := by
          simp only [Complex.real_smul]; ring
        rw [this, mul_star_self_eq, Complex.sub_im, ← Complex.ofReal_mul, Complex.ofReal_im,
          zero_sub, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        have hswap : (d₂ * star d₁).im = -Δ := by
          dsimp only [Δ]
          simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        rw [hswap]; ring
      exact ⟨by rw [h_im2, mul_comm a Δ, inv_mul_cancel_left₀ hΔ],
        by rw [h_im1, mul_comm b Δ, inv_mul_cancel_left₀ hΔ]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      LinearMap.sub_apply, sub_nonneg, ht₁_eq, ht₂_eq]
    constructor
    · rintro ⟨z, hz1, hz2⟩
      rw [seg_eq_image] at hz1 hz2
      obtain ⟨l₁, ⟨hl10, hl11⟩, h1eq⟩ := hz1
      obtain ⟨l₂, ⟨hl20, hl21⟩, h2eq⟩ := hz2
      have hdiff : (l₁ * s₁) • d₁ - (l₂ * s₂) • d₂ = x u₂ - x u₁ := by
        have h1' : z - x u₁ = (l₁ * s₁) • d₁ := by
          have : z - x u₁ = l₁ • (x v₁ - x u₁) := by rw [← h1eq]; simp only [Complex.real_smul]; push_cast; ring
          rw [this, hxv₁, mul_smul]
        have h2' : z - x u₂ = (l₂ * s₂) • d₂ := by
          have : z - x u₂ = l₂ • (x v₂ - x u₂) := by rw [← h2eq]; simp only [Complex.real_smul]; push_cast; ring
          rw [this, hxv₂, mul_smul]
        linear_combination h1'.symm - h2'.symm
      have ⟨ha, hb⟩ := hcramer_uniq (l₁ * s₁) (l₂ * s₂) (x u₂ - x u₁) hdiff
      have hα₁ : α₁ x = l₁ * s₁ := ha.symm
      have hα₂ : α₂ x = l₂ * s₂ := hb.symm
      rw [hα₁, hα₂]
      exact ⟨mul_nonneg hl10 hs₁.le, by nlinarith, mul_nonneg hl20 hs₂.le, by nlinarith⟩
    · rintro ⟨hα10, hα1s, hα20, hα2s⟩
      refine ⟨x u₁ + (α₁ x) • d₁, ?_, ?_⟩
      · rw [seg_eq_image]
        refine ⟨α₁ x / s₁, ⟨div_nonneg hα10 hs₁.le, (div_le_one hs₁).mpr hα1s⟩, ?_⟩
        dsimp only
        have : (1 - α₁ x / s₁) • x u₁ + (α₁ x / s₁) • x v₁ = x u₁ + (α₁ x / s₁) • (x v₁ - x u₁) := by
          simp only [Complex.real_smul]; push_cast; ring
        rw [this, hxv₁, smul_smul, div_mul_cancel₀ _ hs₁.ne']
      · rw [seg_eq_image]
        refine ⟨α₂ x / s₂, ⟨div_nonneg hα20 hs₂.le, (div_le_one hs₂).mpr hα2s⟩, ?_⟩
        dsimp only
        have : (1 - α₂ x / s₂) • x u₂ + (α₂ x / s₂) • x v₂ = x u₂ + (α₂ x / s₂) • (x v₂ - x u₂) := by
          simp only [Complex.real_smul]; push_cast; ring
        rw [this, hxv₂, smul_smul, div_mul_cancel₀ _ hs₂.ne']
        have hcr := hcramer (x u₂ - x u₁)
        change (α₁ x) • d₁ - (α₂ x) • d₂ = x u₂ - x u₁ at hcr
        linear_combination hcr.symm
  · -- Parallel case: Δ = 0, so d₂ = c • d₁ for nonzero real c
    push_neg at hΔ
    have him21 : (d₂ * star d₁).im = 0 := by
      have : (d₂ * star d₁).im = -Δ := by
        dsimp only [Δ]; simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      linarith
    set c := (d₂ * star d₁).re / ‖d₁‖ ^ 2
    have hd₂_eq : d₂ = c • d₁ := (parallel_complex_iff hd₁).mp him21
    have hc_ne : c ≠ 0 := fun hc0 => hd₂ (by rw [hd₂_eq, hc0, zero_smul])
    -- Projection onto d₁: π(z) = (z * star d₁).re
    -- Segment 1 projects to [π(x u₁), π(x v₁)] (increasing since s₁ > 0)
    -- If c > 0, segment 2 projects to [π(x u₂), π(x v₂)], overlap iff π(x u₁) ≤ π(x v₂) ∧ π(x u₂) ≤ π(x v₁)
    -- If c < 0, segment 2 projects to [π(x v₂), π(x u₂)], overlap iff π(x u₁) ≤ π(x u₂) ∧ π(x v₂) ≤ π(x v₁)
    let f_line := linCross u₁ u₂ d₁
    let f_lo := if 0 < c then linDot u₁ v₂ d₁ else linDot u₁ u₂ d₁
    let f_hi := if 0 < c then linDot u₂ v₁ d₁ else linDot v₂ v₁ d₁
    refine ⟨{f_line, -f_line, f_lo, f_hi}, fun x hx => ?_⟩
    obtain ⟨s₁, hs₁, hxv₁⟩ := hx u₁ v₁ h₁
    obtain ⟨s₂, hs₂, hxv₂⟩ := hx u₂ v₂ h₂
    change x v₁ - x u₁ = s₁ • d₁ at hxv₁
    change x v₂ - x u₂ = s₂ • d₂ at hxv₂
    have hdot1 : ((x v₁ - x u₁) * star d₁).re = s₁ * ‖d₁‖ ^ 2 := by
      rw [hxv₁, Complex.real_smul, mul_assoc, mul_star_self_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hdot2 : ((x v₂ - x u₂) * star d₁).re = (s₂ * c) * ‖d₁‖ ^ 2 := by
      rw [hxv₂, hd₂_eq, smul_smul, Complex.real_smul, mul_assoc, mul_star_self_eq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hcr1 : ((x v₁ - x u₁) * star d₁).im = 0 := by
      rw [hxv₁, Complex.real_smul, mul_assoc, mul_star_self_eq, ← Complex.ofReal_mul, Complex.ofReal_im]
    have hcr2 : ((x v₂ - x u₂) * star d₁).im = 0 := by
      rw [hxv₂, hd₂_eq, smul_smul, Complex.real_smul, mul_assoc, mul_star_self_eq,
        ← Complex.ofReal_mul, Complex.ofReal_im]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      LinearMap.neg_apply, Left.nonneg_neg_iff]
    constructor
    · rintro ⟨z, hz1, hz2⟩
      rw [seg_eq_image] at hz1 hz2
      obtain ⟨l₁, ⟨hl10, hl11⟩, h1eq⟩ := hz1
      obtain ⟨l₂, ⟨hl20, hl21⟩, h2eq⟩ := hz2
      have hdiff : x u₂ - x u₁ = (l₁ * s₁ - l₂ * (s₂ * c)) • d₁ := by
        have h1' : z - x u₁ = (l₁ * s₁) • d₁ := by
          have : z - x u₁ = l₁ • (x v₁ - x u₁) := by rw [← h1eq]; simp only [Complex.real_smul]; push_cast; ring
          rw [this, hxv₁, mul_smul]
        have h2' : z - x u₂ = (l₂ * (s₂ * c)) • d₁ := by
          have : z - x u₂ = l₂ • (x v₂ - x u₂) := by rw [← h2eq]; simp only [Complex.real_smul]; push_cast; ring
          rw [this, hxv₂, hd₂_eq, smul_smul, smul_smul, mul_assoc]
        calc x u₂ - x u₁ = (z - x u₁) - (z - x u₂) := by ring
          _ = (l₁ * s₁) • d₁ - (l₂ * (s₂ * c)) • d₁ := by rw [h1', h2']
          _ = (l₁ * s₁ - l₂ * (s₂ * c)) • d₁ := (sub_smul _ _ _).symm
      have hfline : f_line x = 0 := by
        simp only [f_line, linCross, LinearMap.coe_mk, AddHom.coe_mk, hdiff, Complex.real_smul,
          mul_assoc, mul_star_self_eq, ← Complex.ofReal_mul, Complex.ofReal_im]
      have hdu12 : ((x u₂ - x u₁) * star d₁).re = (l₁ * s₁ - l₂ * (s₂ * c)) * ‖d₁‖ ^ 2 := by
        rw [hdiff, Complex.real_smul, mul_assoc, mul_star_self_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hdu1v2 : ((x v₂ - x u₁) * star d₁).re = (l₁ * s₁ + (1 - l₂) * (s₂ * c)) * ‖d₁‖ ^ 2 := by
        have : x v₂ - x u₁ = (x u₂ - x u₁) + (x v₂ - x u₂) := by ring
        rw [this, add_mul, Complex.add_re, hdu12, hdot2]; ring
      have hdu2v1 : ((x v₁ - x u₂) * star d₁).re = ((1 - l₁) * s₁ + l₂ * (s₂ * c)) * ‖d₁‖ ^ 2 := by
        have : x v₁ - x u₂ = (x v₁ - x u₁) - (x u₂ - x u₁) := by ring
        rw [this, sub_mul, Complex.sub_re, hdot1, hdu12]; ring
      have hdv2v1 : ((x v₁ - x v₂) * star d₁).re = ((1 - l₁) * s₁ - (1 - l₂) * (s₂ * c)) * ‖d₁‖ ^ 2 := by
        have : x v₁ - x v₂ = (x v₁ - x u₁) - (x v₂ - x u₁) := by ring
        rw [this, sub_mul, Complex.sub_re, hdot1, hdu1v2]; ring
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · dsimp only [f_lo]
        split_ifs with hcp
        · change 0 ≤ ((x v₂ - x u₁) * star d₁).re
          rw [hdu1v2]; nlinarith [mul_nonneg hl10 hs₁.le, mul_nonneg (show 0 ≤ 1 - l₂ by linarith) (mul_nonneg hs₂.le hcp.le)]
        · change 0 ≤ ((x u₂ - x u₁) * star d₁).re
          have hcn : c < 0 := lt_of_le_of_ne (not_lt.mp hcp) hc_ne
          rw [hdu12]; nlinarith [mul_nonneg hl10 hs₁.le, mul_nonneg hl20 (show 0 ≤ -(s₂ * c) by nlinarith)]
      · dsimp only [f_hi]
        split_ifs with hcp
        · change 0 ≤ ((x v₁ - x u₂) * star d₁).re
          rw [hdu2v1]; nlinarith [mul_nonneg (show 0 ≤ 1 - l₁ by linarith) hs₁.le, mul_nonneg hl20 (mul_nonneg hs₂.le hcp.le)]
        · change 0 ≤ ((x v₁ - x v₂) * star d₁).re
          have hcn : c < 0 := lt_of_le_of_ne (not_lt.mp hcp) hc_ne
          rw [hdv2v1]; nlinarith [mul_nonneg (show 0 ≤ 1 - l₁ by linarith) hs₁.le, mul_nonneg (show 0 ≤ 1 - l₂ by linarith) (show 0 ≤ -(s₂ * c) by nlinarith)]
    · rintro ⟨hfl1, hfl2, hlo, hhi⟩
      have him : ((x u₂ - x u₁) * star d₁).im = 0 := by
        simp only [f_line, linCross, LinearMap.coe_mk, AddHom.coe_mk] at hfl1 hfl2; linarith
      set a := ((x u₂ - x u₁) * star d₁).re / ‖d₁‖ ^ 2
      have hxu2 : x u₂ - x u₁ = a • d₁ := (parallel_complex_iff hd₁).mp him
      -- Segment 1 = {x u₁ + μ • d₁ | μ ∈ [0, s₁]}
      -- Segment 2 = {x u₁ + μ • d₁ | μ ∈ [min a (a + s₂*c), max a (a + s₂*c)]}
      have hlo' : min a (a + s₂ * c) ≤ s₁ := by
        dsimp only [f_hi] at hhi
        split_ifs at hhi with hcp
        · rw [min_eq_left (by nlinarith)]
          change 0 ≤ ((x v₁ - x u₂) * star d₁).re at hhi
          have : ((x v₁ - x u₂) * star d₁).re = (s₁ - a) * ‖d₁‖ ^ 2 := by
            have he : x v₁ - x u₂ = (x v₁ - x u₁) - (x u₂ - x u₁) := by ring
            rw [he, sub_mul, Complex.sub_re, hdot1, hxu2, Complex.real_smul, mul_assoc,
              mul_star_self_eq, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
          nlinarith
        · have hcn : c < 0 := lt_of_le_of_ne (not_lt.mp hcp) hc_ne
          rw [min_eq_right (by nlinarith)]
          change 0 ≤ ((x v₁ - x v₂) * star d₁).re at hhi
          have : ((x v₁ - x v₂) * star d₁).re = (s₁ - (a + s₂ * c)) * ‖d₁‖ ^ 2 := by
            have he : x v₁ - x v₂ = (x v₁ - x u₁) - (x u₂ - x u₁) - (x v₂ - x u₂) := by ring
            rw [he, sub_mul, sub_mul, Complex.sub_re, Complex.sub_re, hdot1, hdot2, hxu2,
              Complex.real_smul, mul_assoc, mul_star_self_eq, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
          nlinarith
      have hhi' : 0 ≤ max a (a + s₂ * c) := by
        dsimp only [f_lo] at hlo
        split_ifs at hlo with hcp
        · rw [max_eq_right (by nlinarith)]
          change 0 ≤ ((x v₂ - x u₁) * star d₁).re at hlo
          have : ((x v₂ - x u₁) * star d₁).re = (a + s₂ * c) * ‖d₁‖ ^ 2 := by
            have he : x v₂ - x u₁ = (x u₂ - x u₁) + (x v₂ - x u₂) := by ring
            rw [he, add_mul, Complex.add_re, hdot2, hxu2, Complex.real_smul, mul_assoc,
              mul_star_self_eq, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
          nlinarith
        · have hcn : c < 0 := lt_of_le_of_ne (not_lt.mp hcp) hc_ne
          rw [max_eq_left (by nlinarith)]
          change 0 ≤ ((x u₂ - x u₁) * star d₁).re at hlo
          have : ((x u₂ - x u₁) * star d₁).re = a * ‖d₁‖ ^ 2 := by
            rw [hxu2, Complex.real_smul, mul_assoc, mul_star_self_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
          nlinarith
      let μ := max 0 (min a (a + s₂ * c))
      have hμ0 : 0 ≤ μ := le_max_left _ _
      have hμs1 : μ ≤ s₁ := max_le hs₁.le hlo'
      have hμlo : min a (a + s₂ * c) ≤ μ := le_max_right _ _
      have hμhi : μ ≤ max a (a + s₂ * c) := max_le hhi' (min_le_max)
      refine ⟨x u₁ + μ • d₁, ?_, ?_⟩
      · rw [seg_eq_image]
        refine ⟨μ / s₁, ⟨div_nonneg hμ0 hs₁.le, (div_le_one hs₁).mpr hμs1⟩, ?_⟩
        dsimp only
        have : (1 - μ / s₁) • x u₁ + (μ / s₁) • x v₁ = x u₁ + (μ / s₁) • (x v₁ - x u₁) := by
          simp only [Complex.real_smul]; push_cast; ring
        rw [this, hxv₁, smul_smul, div_mul_cancel₀ _ hs₁.ne']
      · rw [seg_eq_image]
        have hsc_ne : s₂ * c ≠ 0 := mul_ne_zero hs₂.ne' hc_ne
        refine ⟨(μ - a) / (s₂ * c), ⟨?_, ?_⟩, ?_⟩
        · by_cases hcp : 0 < c
          · have hsc_pos : 0 < s₂ * c := mul_pos hs₂ hcp
            rw [min_eq_left (by linarith)] at hμlo
            exact div_nonneg (by linarith) hsc_pos.le
          · have hsc_neg : s₂ * c < 0 := mul_neg_of_pos_of_neg hs₂ (lt_of_le_of_ne (not_lt.mp hcp) hc_ne)
            rw [max_eq_left (by linarith)] at hμhi
            exact div_nonneg_of_nonpos (by linarith) hsc_neg.le
        · by_cases hcp : 0 < c
          · have hsc_pos : 0 < s₂ * c := mul_pos hs₂ hcp
            rw [max_eq_right (by linarith)] at hμhi
            exact (div_le_one hsc_pos).mpr (by linarith)
          · have hsc_neg : s₂ * c < 0 := mul_neg_of_pos_of_neg hs₂ (lt_of_le_of_ne (not_lt.mp hcp) hc_ne)
            rw [min_eq_right (by linarith)] at hμlo
            rw [div_le_iff_of_neg hsc_neg]; linarith
        · dsimp only
          have : (1 - (μ - a) / (s₂ * c)) • x u₂ + ((μ - a) / (s₂ * c)) • x v₂ =
              x u₂ + ((μ - a) / (s₂ * c)) • (x v₂ - x u₂) := by
            simp only [Complex.real_smul]; push_cast; ring
          rw [this, hxv₂, hd₂_eq, smul_smul, smul_smul, mul_assoc, div_mul_cancel₀ _ hsc_ne]
          rw [sub_smul]
          linear_combination hxu2

lemma planarCell_isFinUnionOpenPolyCone [Fintype V] (hr : ∀ v u, G.Adj v u → r u ≠ r v) :
    IsFinUnionOpenPolyCone (parallelSpace G r) (planarCell G r) := by
  classical
  -- First check if r has any overlapping adjacent edges
  by_cases hadj_ok : ∀ v u w : V, G.Adj v u → G.Adj v w → u ≠ w →
      unitDir (r u - r v) ≠ unitDir (r w - r v)
  · -- Condition 1: injectivity
    let P1 : V × V → Set (V → ℂ) := fun p =>
      if p.1 ≠ p.2 then {x | x ∈ parallelSpace G r ∧ x p.1 ≠ x p.2} else (parallelSpace G r : Set (V → ℂ))
    have hP1 : ∀ p ∈ (Finset.univ : Finset (V × V)), IsFinUnionOpenPolyCone (parallelSpace G r) (P1 p) := by
      intro ⟨u, v⟩ _
      dsimp only [P1]
      split_ifs with huv
      · let H : Finset ((V → ℂ) →ₗ[ℝ] ℝ) :=
          {linDot u v 1, -linDot u v 1, linCross u v 1, -linCross u v 1}
        have heq : {x | x ∈ parallelSpace G r ∧ x u ≠ x v} =
            {x | x ∈ parallelSpace G r ∧ ¬ ∀ f ∈ H, 0 ≤ f x} := by
          ext x
          simp only [Set.mem_setOf_eq, H, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
            forall_eq, LinearMap.neg_apply, Left.nonneg_neg_iff, linDot, linCross, LinearMap.coe_mk,
            AddHom.coe_mk, star_one, mul_one]
          constructor
          · rintro ⟨hxL, hne⟩
            refine ⟨hxL, ?_⟩
            rintro ⟨h1, h2, h3, h4⟩
            apply hne
            have hsub : x v - x u = 0 :=
              Complex.ext (by rw [Complex.zero_re]; linarith) (by rw [Complex.zero_im]; linarith)
            exact (sub_eq_zero.mp hsub).symm
          · rintro ⟨hxL, hnot⟩
            refine ⟨hxL, fun heq => hnot ?_⟩
            rw [heq, sub_self]; simp
        rw [heq]
        exact isFinUnion_compl_closedCone H
      · exact isFinUnion_of_isOpenPolyCone ⟨∅, by ext x; simp⟩
    -- Condition 2: no vertex on non-incident edge
    let P2 : V × V × V → Set (V → ℂ) := fun p =>
      if G.Adj p.1 p.2.1 ∧ p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1 then
        {x | x ∈ parallelSpace G r ∧ ¬ (0 ≤ linCross p.1 p.2.2 (r p.2.1 - r p.1) x ∧
          0 ≤ (-linCross p.1 p.2.2 (r p.2.1 - r p.1)) x ∧
          0 ≤ linDot p.1 p.2.2 (r p.2.1 - r p.1) x ∧
          0 ≤ linDot p.2.2 p.2.1 (r p.2.1 - r p.1) x)}
      else (parallelSpace G r : Set (V → ℂ))
    have hP2 : ∀ p ∈ (Finset.univ : Finset (V × V × V)), IsFinUnionOpenPolyCone (parallelSpace G r) (P2 p) := by
      intro ⟨u, v, w⟩ _
      dsimp only [P2]
      split_ifs with hcond
      · let H : Finset ((V → ℂ) →ₗ[ℝ] ℝ) :=
          {linCross u w (r v - r u), -linCross u w (r v - r u),
           linDot u w (r v - r u), linDot w v (r v - r u)}
        have heq : {x | x ∈ parallelSpace G r ∧ ¬ (0 ≤ linCross u w (r v - r u) x ∧
            0 ≤ (-linCross u w (r v - r u)) x ∧
            0 ≤ linDot u w (r v - r u) x ∧
            0 ≤ linDot w v (r v - r u) x)} =
            {x | x ∈ parallelSpace G r ∧ ¬ ∀ f ∈ H, 0 ≤ f x} := by
          ext x
          simp only [Set.mem_setOf_eq, H, Finset.mem_insert, Finset.mem_singleton,
            forall_eq_or_imp, forall_eq]
        rw [heq]
        exact isFinUnion_compl_closedCone H
      · exact isFinUnion_of_isOpenPolyCone ⟨∅, by ext x; simp⟩
    -- Condition 3: no crossing of vertex-disjoint edges
    let H3 : (V × V) × (V × V) → Finset ((V → ℂ) →ₗ[ℝ] ℝ) := fun p =>
      if h : G.Adj p.1.1 p.1.2 ∧ G.Adj p.2.1 p.2.2 ∧
          p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 then
        (disjoint_edges_inter_closedCone hr h.1 h.2.1).choose
      else ∅
    let P3 : (V × V) × (V × V) → Set (V → ℂ) := fun p =>
      if G.Adj p.1.1 p.1.2 ∧ G.Adj p.2.1 p.2.2 ∧
          p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 then
        {x | x ∈ parallelSpace G r ∧ ¬ ∀ f ∈ H3 p, 0 ≤ f x}
      else (parallelSpace G r : Set (V → ℂ))
    have hP3 : ∀ p ∈ (Finset.univ : Finset ((V × V) × (V × V))),
        IsFinUnionOpenPolyCone (parallelSpace G r) (P3 p) := by
      intro p _
      dsimp only [P3]
      split_ifs
      · exact isFinUnion_compl_closedCone (H3 p)
      · exact isFinUnion_of_isOpenPolyCone ⟨∅, by ext x; simp⟩
    -- Combine cell G r ∩ P1 ∩ P2 ∩ P3
    have hcomb := isFinUnion_inter_finset
      (isFinUnion_inter_finset
        (isFinUnion_inter_finset (isFinUnion_of_isOpenPolyCone (cell_isOpenPolyhedralCone hr))
          Finset.univ P1 hP1)
        Finset.univ P2 hP2)
      Finset.univ P3 hP3
    have heq_set : planarCell G r =
        (((cell G r ∩ ⋂ p ∈ (Finset.univ : Finset (V × V)), P1 p) ∩
          ⋂ p ∈ (Finset.univ : Finset (V × V × V)), P2 p) ∩
          ⋂ p ∈ (Finset.univ : Finset ((V × V) × (V × V))), P3 p) := by
      ext x
      simp only [planarCell, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ,
        true_implies]
      constructor
      · rintro ⟨hxc, hinj, hvseg, heseg⟩
        have hxL : x ∈ parallelSpace G r := ((mem_cell_iff hr).mp hxc).1
        refine ⟨⟨⟨hxc, ?_⟩, ?_⟩, ?_⟩
        · rintro ⟨u, v⟩
          dsimp only [P1]; split_ifs with huv
          · exact ⟨hxL, fun h => huv (hinj h)⟩
          · exact hxL
        · rintro ⟨u, v, w⟩
          dsimp only [P2]; split_ifs with hcond
          · refine ⟨hxL, fun hlin => ?_⟩
            have hmem := (vertex_on_edge_iff_lin hr hcond.1 hxc).mpr hlin
            rcases hvseg u v w hcond.1 hmem with rfl | rfl
            · exact hcond.2.1 rfl
            · exact hcond.2.2 rfl
          · exact hxL
        · rintro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩
          dsimp only [P3]; split_ifs with hcond
          · refine ⟨hxL, fun hall => ?_⟩
            have hspec := (disjoint_edges_inter_closedCone hr hcond.1 hcond.2.1).choose_spec x hxc
            have hH : H3 ((u₁, v₁), (u₂, v₂)) = (disjoint_edges_inter_closedCone hr hcond.1 hcond.2.1).choose :=
              dif_pos hcond
            obtain ⟨z, hz⟩ := hspec.mpr (hH ▸ hall)
            have hsym : s(u₁, v₁) ≠ s(u₂, v₂) := by
              rw [ne_eq, Sym2.eq_iff]; push_neg
              exact ⟨fun h => (hcond.2.2.1 h).elim, fun h => (hcond.2.2.2.1 h).elim⟩
            obtain ⟨w, hw1, hw2, _⟩ := heseg u₁ v₁ u₂ v₂ hcond.1 hcond.2.1 hsym z hz
            rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
            · exact hcond.2.2.1 rfl
            · exact hcond.2.2.2.1 rfl
            · exact hcond.2.2.2.2.1 rfl
            · exact hcond.2.2.2.2.2 rfl
          · exact hxL
      · rintro ⟨⟨⟨hxc, hp1⟩, hp2⟩, hp3⟩
        refine ⟨hxc, ?_, ?_, ?_⟩
        · intro u v heq
          by_contra huv
          have h := hp1 (u, v)
          dsimp only [P1] at h
          rw [if_pos huv] at h
          exact h.2 heq
        · intro u v w hadj hmem
          by_contra hnot
          push_neg at hnot
          have h := hp2 (u, v, w)
          have hcond : G.Adj u v ∧ w ≠ u ∧ w ≠ v := ⟨hadj, hnot.1, hnot.2⟩
          dsimp only [P2] at h
          rw [if_pos hcond] at h
          exact h.2 ((vertex_on_edge_iff_lin hr hadj hxc).mp hmem)
        · intro u₁ v₁ u₂ v₂ ha₁ ha₂ hsym z ⟨hz1, hz2⟩
          by_cases hshare : u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂
          · have hadj_case : ∀ a b c : V, G.Adj a b → G.Adj a c → b ≠ c →
                z ∈ segment ℝ (x a) (x b) → z ∈ segment ℝ (x a) (x c) → z = x a := by
              intro a b c hab hac hbc hzb hzc
              obtain ⟨t₁, ht₁, he₁⟩ := hxc a b hab
              obtain ⟨t₂, ht₂, he₂⟩ := hxc a c hac
              have hne_b : x b ≠ x a := sub_ne_zero.mp (by rw [he₁]; exact smul_ne_zero ht₁.ne' (sub_ne_zero.mpr (hr a b hab)))
              have hne_c : x c ≠ x a := sub_ne_zero.mp (by rw [he₂]; exact smul_ne_zero ht₂.ne' (sub_ne_zero.mpr (hr a c hac)))
              have hdir_b : unitDir (x b - x a) = unitDir (r b - r a) := by
                have := ray (k := 1) norm_one ht₁ (z := r b - r a); simpa [← he₁] using this
              have hdir_c : unitDir (x c - x a) = unitDir (r c - r a) := by
                have := ray (k := 1) norm_one ht₂ (z := r c - r a); simpa [← he₂] using this
              exact (adj_segments_inter_iff hne_b hne_c).mpr
                (by rw [hdir_b, hdir_c]; exact hadj_ok a b c hab hac hbc) z ⟨hzb, hzc⟩
            rcases hshare with rfl | rfl | rfl | rfl
            · exact ⟨u₁, Or.inl rfl, Or.inl rfl, hadj_case u₁ v₁ v₂ ha₁ ha₂ (fun h => hsym (by rw [h])) hz1 hz2⟩
            · rw [segment_symm] at hz2
              exact ⟨u₁, Or.inl rfl, Or.inr rfl, hadj_case u₁ v₁ u₂ ha₁ ha₂.symm (fun h => hsym (by rw [h, Sym2.eq_swap])) hz1 hz2⟩
            · rw [segment_symm] at hz1
              exact ⟨v₁, Or.inr rfl, Or.inl rfl, hadj_case v₁ u₁ v₂ ha₁.symm ha₂ (fun h => hsym (by rw [h, Sym2.eq_swap])) hz1 hz2⟩
            · rw [segment_symm] at hz1 hz2
              exact ⟨v₁, Or.inr rfl, Or.inr rfl, hadj_case v₁ u₁ u₂ ha₁.symm ha₂.symm (fun h => hsym (by rw [h])) hz1 hz2⟩
          · push_neg at hshare
            have hcond : G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ :=
              ⟨ha₁, ha₂, hshare.1, hshare.2.1, hshare.2.2.1, hshare.2.2.2⟩
            have h := hp3 ((u₁, v₁), (u₂, v₂))
            dsimp only [P3] at h
            rw [if_pos hcond] at h
            have hH : H3 ((u₁, v₁), (u₂, v₂)) = (disjoint_edges_inter_closedCone hr ha₁ ha₂).choose :=
              dif_pos hcond
            have hall := ((disjoint_edges_inter_closedCone hr ha₁ ha₂).choose_spec x hxc).mp ⟨z, hz1, hz2⟩
            exact (h.2 (hH ▸ hall)).elim
    rw [heq_set]
    exact hcomb
  · -- r has overlapping adjacent edges, so planarCell G r = ∅
    push_neg at hadj_ok
    obtain ⟨v, u, w, hu, hw, huw, hdir⟩ := hadj_ok
    have hempty : planarCell G r = ∅ := by
      ext x
      simp only [planarCell, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxc, hinj, _, heseg⟩
      obtain ⟨t₁, ht₁, he₁⟩ := hxc v u hu
      obtain ⟨t₂, ht₂, he₂⟩ := hxc v w hw
      have hne_u : x u ≠ x v := fun h => hu.ne (hinj h).symm
      have hne_w : x w ≠ x v := fun h => hw.ne (hinj h).symm
      have hdir_u : unitDir (x u - x v) = unitDir (r u - r v) := by
        have := ray (k := 1) norm_one ht₁ (z := r u - r v); simpa [← he₁] using this
      have hdir_w : unitDir (x w - x v) = unitDir (r w - r v) := by
        have := ray (k := 1) norm_one ht₂ (z := r w - r v); simpa [← he₂] using this
      have hsym : s(v, u) ≠ s(v, w) := by
        rw [ne_eq, Sym2.eq_iff]; push_neg; exact ⟨fun _ => huw, fun h => (hw.ne h).elim⟩
      have hinter : ∀ z ∈ segment ℝ (x v) (x u) ∩ segment ℝ (x v) (x w), z = x v := by
        intro z hz
        obtain ⟨a, ha1, ha2, hza⟩ := heseg v u v w hu hw hsym z hz
        rcases ha1 with rfl | rfl <;> rcases ha2 with h2 | h2
        · exact hza
        · exact (hw.ne h2).elim
        · exact (hu.ne h2.symm).elim
        · exact (huw h2).elim
      exact (adj_segments_inter_iff hne_u hne_w).mp hinter (by rw [hdir_u, hdir_w, hdir])
    rw [hempty]
    exact isFinUnion_empty (parallelSpace G r)

/-! Section 7: First-order tangent map and exact integrability -/

noncomputable def rotRate (z δz : ℂ) : ℝ := (δz * star z).im / ‖z‖ ^ 2

lemma rotRate_neg (z δz : ℂ) : rotRate (-z) (-δz) = rotRate z δz := by
  simp [rotRate]

lemma hasFDerivAt_div_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {f' g' : E →L[ℝ] ℂ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y)
      ((g x)⁻¹ • f' - (f x / (g x) ^ 2) • g') x := by
  have hinv_c := (hasDerivAt_inv hgx).hasFDerivAt
  have hinv_r := hinv_c.restrictScalars ℝ
  have hginv := hinv_r.comp x hg
  have hmul := hf.mul hginv
  have heq : (f * (fun z : ℂ => z⁻¹) ∘ g) = (fun y => f y / g y) := by
    funext y; simp [div_eq_mul_inv]
  rw [heq] at hmul
  have hL :
      f x • ((ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (-(g x ^ 2)⁻¹))).comp g') +
        ((fun z : ℂ => z⁻¹) ∘ g) x • f' =
      (g x)⁻¹ • f' - (f x / (g x) ^ 2) • g' := by
    ext v
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply, smul_eq_mul]
    change f x * (g' v * -(g x ^ 2)⁻¹) + (g x)⁻¹ * f' v = (g x)⁻¹ * f' v - f x / g x ^ 2 * g' v
    field_simp [hgx]
    ring
  rw [hL] at hmul
  exact hmul

noncomputable def unitDirDerivCLM (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mk
    ({ toFun := fun δz => Complex.I * ((rotRate z δz : ℝ) : ℂ) * unitDir z
       map_add' := fun a b => by
         simp only [rotRate, add_mul, Complex.add_im, add_div, Complex.ofReal_add]; ring
       map_smul' := fun c a => by
         simp only [rotRate, Complex.real_smul, RingHom.id_apply]
         have : (((c : ℂ) * a) * star z).im = c * (a * star z).im := by
           rw [mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
         rw [this, mul_div_assoc, Complex.ofReal_mul]; ring } : ℂ →ₗ[ℝ] ℂ)
    (by
      have h1 : Continuous (fun δz : ℂ => rotRate z δz) :=
        (Complex.continuous_im.comp (continuous_id.mul continuous_const)).div_const _
      exact (continuous_const.mul (Complex.continuous_ofReal.comp h1)).mul continuous_const)

lemma hasFDerivAt_unitDir {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt unitDir (unitDirDerivCLM z) z := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_ne : ‖z‖ ≠ 0 := hnorm_pos.ne'
  have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hnsq : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2) (2 • innerSL ℝ z) z := by
    simpa [pow_two] using (hasFDerivAt_id (𝕜 := ℝ) z).norm_sq
  have hsqrt : HasDerivAt Real.sqrt (2 * Real.sqrt (‖z‖ ^ 2))⁻¹ (‖z‖ ^ 2) := by
    simpa [one_div] using Real.hasDerivAt_sqrt hsq_pos.ne'
  have hnorm : HasFDerivAt (fun w : ℂ => ‖w‖)
      ((2 * ‖z‖)⁻¹ • (2 • innerSL ℝ z)) z := by
    have hcomp := hsqrt.comp_hasFDerivAt z hnsq
    have heq : (Real.sqrt ∘ fun w : ℂ => ‖w‖ ^ 2) = (fun w : ℂ => ‖w‖) := by
      funext w; exact Real.sqrt_sq (norm_nonneg w)
    rw [heq, Real.sqrt_sq (norm_nonneg z)] at hcomp
    exact hcomp
  have hnorm_c : HasFDerivAt (fun w : ℂ => (‖w‖ : ℂ))
      (Complex.ofRealCLM.comp ((2 * ‖z‖)⁻¹ • (2 • innerSL ℝ z))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hnorm
  have hdiv := hasFDerivAt_div_complex (hasFDerivAt_id (𝕜 := ℝ) z) hnorm_c (by exact_mod_cast hnorm_ne)
  change HasFDerivAt (fun w : ℂ => id w / (‖w‖ : ℂ)) _ z
  have hL :
      ((‖z‖ : ℂ))⁻¹ • ContinuousLinearMap.id ℝ ℂ -
        (id z / (‖z‖ : ℂ) ^ 2) • (Complex.ofRealCLM.comp ((2 * ‖z‖)⁻¹ • (2 • innerSL ℝ z))) =
      unitDirDerivCLM z := by
    ext δz
    simp only [unitDirDerivCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, Complex.inner, rotRate, unitDir,
      id_eq, smul_eq_mul]
    have hnorm_c_ne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm_ne
    have hmul_star : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := mul_star_self_eq z
    have hdecomp : δz * star z = (((δz * star z).re : ℝ) : ℂ) + Complex.I * (((δz * star z).im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    have hre : (δz * (starRingEnd ℂ) z).re = (δz * star z).re := rfl
    rw [hre]
    have hstar_ne : star z ≠ 0 := by simp [hz]
    have hzs : z * star z = (‖z‖ : ℂ) ^ 2 := by rw [hmul_star]; push_cast; ring
    set R : ℝ := (δz * star z).re
    set J : ℝ := (δz * star z).im
    have hδz : δz = z * ((R : ℂ) + Complex.I * (J : ℂ)) / (‖z‖ : ℂ) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hnorm_c_ne)]
      apply mul_right_cancel₀ hstar_ne
      calc δz * (‖z‖ : ℂ) ^ 2 * star z = (δz * star z) * (‖z‖ : ℂ) ^ 2 := by ring
        _ = ((R : ℂ) + Complex.I * (J : ℂ)) * (z * star z) := by rw [hdecomp, hzs]
        _ = z * ((R : ℂ) + Complex.I * (J : ℂ)) * star z := by ring
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    push_cast
    rw [hδz]
    field_simp [hnorm_c_ne]
    ring
  rw [hL] at hdiv
  exact hdiv

noncomputable def turnDerivCLM (r : V → ℂ) (v u w : V) : (V → ℂ) →L[ℝ] ℂ :=
  ContinuousLinearMap.mk
    ({ toFun := fun δp =>
         Complex.I * ((rotRate (r w - r v) (δp w - δp v) -
           rotRate (r u - r v) (δp u - δp v) : ℝ) : ℂ) * turn r v u w
       map_add' := fun a b => by
         simp only [Pi.add_apply, rotRate]
         have h1 : ((a w + b w - (a v + b v)) * star (r w - r v)).im =
             ((a w - a v) * star (r w - r v)).im + ((b w - b v) * star (r w - r v)).im := by
           have : (a w + b w - (a v + b v)) * star (r w - r v) =
               (a w - a v) * star (r w - r v) + (b w - b v) * star (r w - r v) := by ring
           rw [this, Complex.add_im]
         have h2 : ((a u + b u - (a v + b v)) * star (r u - r v)).im =
             ((a u - a v) * star (r u - r v)).im + ((b u - b v) * star (r u - r v)).im := by
           have : (a u + b u - (a v + b v)) * star (r u - r v) =
               (a u - a v) * star (r u - r v) + (b u - b v) * star (r u - r v) := by ring
           rw [this, Complex.add_im]
         rw [h1, h2]; push_cast; ring
       map_smul' := fun c a => by
         dsimp only [rotRate]
         simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
         have h1 : (((c : ℂ) * a w - (c : ℂ) * a v) * star (r w - r v)).im =
             c * ((a w - a v) * star (r w - r v)).im := by
           have : ((c : ℂ) * a w - (c : ℂ) * a v) * star (r w - r v) =
               (c : ℂ) * ((a w - a v) * star (r w - r v)) := by ring
           rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
         have h2 : (((c : ℂ) * a u - (c : ℂ) * a v) * star (r u - r v)).im =
             c * ((a u - a v) * star (r u - r v)).im := by
           have : ((c : ℂ) * a u - (c : ℂ) * a v) * star (r u - r v) =
               (c : ℂ) * ((a u - a v) * star (r u - r v)) := by ring
           rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
         rw [h1, h2]; push_cast; ring } : (V → ℂ) →ₗ[ℝ] ℂ)
    (by
      have h1 : Continuous (fun δp : V → ℂ => rotRate (r w - r v) (δp w - δp v)) :=
        (Complex.continuous_im.comp
          (((continuous_apply w).sub (continuous_apply v)).mul continuous_const)).div_const _
      have h2 : Continuous (fun δp : V → ℂ => rotRate (r u - r v) (δp u - δp v)) :=
        (Complex.continuous_im.comp
          (((continuous_apply u).sub (continuous_apply v)).mul continuous_const)).div_const _
      exact (continuous_const.mul (Complex.continuous_ofReal.comp (h1.sub h2))).mul continuous_const)

lemma hasFDerivAt_turn [Fintype V] (hr : ∀ v u, G.Adj v u → r u ≠ r v)
    {v u w : V} (hu : G.Adj v u) (hw : G.Adj v w) :
    HasFDerivAt (fun q : V → ℂ => turn q v u w) (turnDerivCLM r v u w) r := by
  have hru : r u - r v ≠ 0 := sub_ne_zero.mpr (hr v u hu)
  have hrw : r w - r v ≠ 0 := sub_ne_zero.mpr (hr v w hw)
  let diffW : (V → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℂ) w -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℂ) v
  let diffU : (V → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℂ) u -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℂ) v
  have hfw := (hasFDerivAt_unitDir hrw).comp r diffW.hasFDerivAt
  have hfu := (hasFDerivAt_unitDir hru).comp r diffU.hasFDerivAt
  have hdiv := hasFDerivAt_div_complex hfw hfu (nz hru)
  have hfun : (fun q : V → ℂ => (unitDir ∘ diffW) q / (unitDir ∘ diffU) q) =
      (fun q : V → ℂ => turn q v u w) := by
    funext q; simp [turn, diffW, diffU]
  rw [hfun] at hdiv
  have hL :
      ((unitDir ∘ diffU) r)⁻¹ • ((unitDirDerivCLM (r w - r v)).comp diffW) -
      ((unitDir ∘ diffW) r / (unitDir ∘ diffU) r ^ 2) • ((unitDirDerivCLM (r u - r v)).comp diffU) =
      turnDerivCLM r v u w := by
    ext δp
    simp only [unitDirDerivCLM, turnDerivCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, diffW, diffU,
      Function.comp_apply, smul_eq_mul]
    unfold turn
    have hnz : unitDir (r u - r v) ≠ 0 := nz hru
    push_cast
    field_simp [hnz]
  rw [hL] at hdiv
  exact hdiv

lemma fderiv_turn_eq_zero_iff [Fintype V] (hr : ∀ v u, G.Adj v u → r u ≠ r v)
    {v u w : V} (hu : G.Adj v u) (hw : G.Adj v w) (δp : V → ℂ) :
    fderiv ℝ (fun q => turn q v u w) r δp = 0 ↔
      rotRate (r w - r v) (δp w - δp v) = rotRate (r u - r v) (δp u - δp v) := by
  rw [(hasFDerivAt_turn hr hu hw).fderiv]
  simp only [turnDerivCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  have hturn_ne : turn r v u w ≠ 0 :=
    div_ne_zero (nz (sub_ne_zero.mpr (hr v w hw))) (nz (sub_ne_zero.mpr (hr v u hu)))
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with hI | hsub
      · exact (Complex.I_ne_zero hI).elim
      · exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsub)
    · exact (hturn_ne h2).elim
  · intro h
    rw [h, sub_self, Complex.ofReal_zero, mul_zero, zero_mul]

lemma angleTangentSpace_eq [Fintype V] (hr : ∀ v u, G.Adj v u → r u ≠ r v) :
    angleTangentSpace G r = (↑(infRot G r ⊔ parallelSpace G r) : Set (V → ℂ)) := by
  classical
  ext δp
  simp only [angleTangentSpace, Set.mem_setOf_eq, SetLike.mem_coe, Submodule.mem_sup]
  constructor
  · intro htan
    let ω : V → ℝ := fun v =>
      if h : ∃ u, G.Adj v u then rotRate (r (Classical.choose h) - r v) (δp (Classical.choose h) - δp v) else 0
    have hω_edge : ∀ v u, G.Adj v u → rotRate (r u - r v) (δp u - δp v) = ω v := by
      intro v u h
      have hv : ∃ w, G.Adj v w := ⟨u, h⟩
      simp only [ω, hv, ↓reduceDIte]
      exact (fderiv_turn_eq_zero_iff hr (Classical.choose_spec hv) h δp).mp
        (htan v (Classical.choose hv) u (Classical.choose_spec hv) h)
    have hω_const : ∀ v u, G.Adj v u → ω v = ω u := by
      intro v u h
      rw [← hω_edge v u h, ← hω_edge u v h.symm]
      have h1 : r v - r u = -(r u - r v) := by ring
      have h2 : δp v - δp u = -(δp u - δp v) := by ring
      rw [h1, h2, rotRate_neg]
    let δrot : V → ℂ := fun v => (Complex.I * (ω v : ℂ)) * r v
    let ξ : V → ℂ := δp - δrot
    refine ⟨δrot, ⟨ω, hω_const, fun _ => rfl⟩, ξ, ?_, add_sub_cancel _ _⟩
    intro v u h
    have hne : r u - r v ≠ 0 := sub_ne_zero.mpr (hr v u h)
    have hnw : ‖r u - r v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have hdiff : ξ u - ξ v = (δp u - δp v) - (Complex.I * (ω v : ℂ)) * (r u - r v) := by
      simp only [ξ, δrot, Pi.sub_apply, ← hω_const v u h]; ring
    rw [hdiff, sub_mul, Complex.sub_im]
    have hrot_im : ((Complex.I * (ω v : ℂ)) * (r u - r v) * star (r u - r v)).im =
        ω v * ‖r u - r v‖ ^ 2 := by
      rw [mul_assoc (Complex.I * _), mul_star_self_eq, mul_assoc, ← Complex.ofReal_mul]
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_add]
    rw [hrot_im]
    have hrate := hω_edge v u h
    unfold rotRate at hrate
    rw [div_eq_iff hnw] at hrate
    linarith
  · rintro ⟨δ₁, ⟨ω, hωc, hδ₁⟩, ξ, hξ, rfl⟩ v u w hu hw
    rw [fderiv_turn_eq_zero_iff hr hu hw]
    have hcalc : ∀ a, G.Adj v a → rotRate (r a - r v) ((δ₁ + ξ) a - (δ₁ + ξ) v) = ω v := by
      intro a ha
      have hne : r a - r v ≠ 0 := sub_ne_zero.mpr (hr v a ha)
      have hnw : ‖r a - r v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
      unfold rotRate
      have hdiff : ((δ₁ + ξ) a - (δ₁ + ξ) v) * star (r a - r v) =
          (Complex.I * (ω v : ℂ)) * ((r a - r v) * star (r a - r v)) +
          (ξ a - ξ v) * star (r a - r v) := by
        simp only [Pi.add_apply, hδ₁, ← hωc v a ha]; ring
      rw [hdiff, Complex.add_im, hξ v a ha, add_zero, mul_star_self_eq, mul_assoc, ← Complex.ofReal_mul]
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_add]
      exact mul_div_cancel_right₀ _ hnw
    rw [hcalc w hw, hcalc u hu]

lemma tangent_integrable_curve [Fintype V] (hp : ∀ v u, G.Adj v u → p u ≠ p v)
    (hr : r ∈ fiber G p) {δp : V → ℂ} (hδ : δp ∈ angleTangentSpace G r) :
    ∃ γ : ℝ → (V → ℂ), γ 0 = r ∧ HasDerivAt γ δp 0 ∧
      (∀ᶠ s in nhds 0, γ s ∈ branch G r) ∧
      (IsPlanarEmbedding G r → ∀ᶠ s in nhds 0, γ s ∈ planarFiber G p) := by
  classical
  have hre : ∀ v u, G.Adj v u → r u ≠ r v := hr.1
  rw [angleTangentSpace_eq hre] at hδ
  obtain ⟨δ₁, ⟨ω, hωc, hδ₁⟩, ξ, hξ, hsum⟩ := Submodule.mem_sup.mp hδ
  let γ : ℝ → (V → ℂ) := fun s v =>
    Complex.exp (Complex.I * ((s * ω v : ℝ) : ℂ)) * (r v + s • ξ v)
  have hγ0 : γ 0 = r := by funext v; simp [γ]
  have hderiv : HasDerivAt γ δp 0 := by
    rw [hasDerivAt_pi]
    intro v
    have h1 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((s * ω v : ℝ) : ℂ)))
        (Complex.I * (ω v : ℂ)) 0 := by
      have hlin : HasDerivAt (fun s : ℝ => Complex.I * ((s * ω v : ℝ) : ℂ)) (Complex.I * (ω v : ℂ)) 0 := by
        have h0 : HasDerivAt (fun s : ℝ => ((s * ω v : ℝ) : ℂ)) (ω v : ℂ) 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).mul_const (ω v)).ofReal_comp
          simpa using this
        simpa using h0.const_mul Complex.I
      simpa using hlin.cexp
    have h2 : HasDerivAt (fun s : ℝ => r v + s • ξ v) (ξ v) 0 := by
      have hsm : HasDerivAt (fun s : ℝ => s • ξ v) (ξ v) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ξ v)
      simpa using hsm.const_add (r v)
    have hprod := h1.mul h2
    have hval : (Complex.I * (ω v : ℂ)) * (r v + (0 : ℝ) • ξ v) +
        Complex.exp (Complex.I * (((0 : ℝ) * ω v : ℝ) : ℂ)) * ξ v = δp v := by
      rw [← hsum]
      simp [hδ₁]
    rwa [hval] at hprod
  have hev_cell : ∀ᶠ s in nhds (0 : ℝ), r + s • ξ ∈ cell G r := by
    have hopen := isOpen_of_isOpenPolyhedralCone (cell_isOpenPolyhedralCone hre)
    have hrmem : r ∈ parallelSpace G r := ((mem_cell_iff hre).mp (r_mem_cell hre)).1
    let g : ℝ → parallelSpace G r := fun s => ⟨r + s • ξ, Submodule.add_mem _ hrmem (Submodule.smul_mem _ s hξ)⟩
    have hcont : Continuous g :=
      Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
    have h0 : g 0 ∈ (Subtype.val : parallelSpace G r → V → ℂ) ⁻¹' cell G r := by
      simpa [g] using r_mem_cell hre
    exact (hopen.preimage hcont).mem_nhds h0
  have hev_branch : ∀ᶠ s in nhds (0 : ℝ), γ s ∈ branch G r := by
    filter_upwards [hev_cell] with s hs
    let k : V → ℂ := fun v => if ∃ u, G.Adj v u then Complex.exp (Complex.I * ((s * ω v : ℝ) : ℂ)) else 1
    refine ⟨k, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v
      dsimp only [k]
      split_ifs
      · rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
      · exact norm_one
    · intro v u h
      have hv : ∃ w, G.Adj v w := ⟨u, h⟩
      have hu : ∃ w, G.Adj u w := ⟨v, h.symm⟩
      simp [k, hv, hu, hωc v u h]
    · intro v hv
      have hno : ¬ ∃ u, G.Adj v u := by push_neg; exact hv
      simp [k, hno]
    · intro v u h
      obtain ⟨t, ht, het⟩ := hs v u h
      have hv : ∃ w, G.Adj v w := ⟨u, h⟩
      have hu : ∃ w, G.Adj u w := ⟨v, h.symm⟩
      have hk_v : k v = Complex.exp (Complex.I * ((s * ω v : ℝ) : ℂ)) := if_pos hv
      have hk_u : k u = Complex.exp (Complex.I * ((s * ω u : ℝ) : ℂ)) := if_pos hu
      refine ⟨t, ht, ?_⟩
      change γ s u / k u - γ s v / k v = t • (r u - r v)
      simp only [γ, hk_u, hk_v, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
      simpa [Pi.add_apply, Pi.smul_apply] using het
  refine ⟨γ, hγ0, hderiv, hev_branch, fun hpl => ?_⟩
  have hev_pl : ∀ᶠ s in nhds (0 : ℝ), IsPlanarEmbedding G (γ s) :=
    (isOpen_planarEmbedding G).eventually_mem (hγ0.symm ▸ hpl) |>
      fun h => hderiv.continuousAt.eventually h
  filter_upwards [hev_branch, hev_pl] with s hsb hsp
  exact ⟨(from_branch hp hr hsb).1, hsp⟩

lemma curve_vel_mem_angleTangentSpace [Fintype V] (hp : ∀ v u, G.Adj v u → p u ≠ p v)
    (hr : r ∈ fiber G p) {γ : ℝ → (V → ℂ)} {δp : V → ℂ}
    (hγ0 : γ 0 = r) (hderiv : HasDerivAt γ δp 0) (hev : ∀ᶠ s in nhds 0, γ s ∈ fiber G p) :
    δp ∈ angleTangentSpace G r := by
  have hopen := branch_isOpen_in_fiber hp hr
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hUopen, hUeq⟩ := hopen
  have hrU : r ∈ U := by
    have hr_br : r ∈ branch G r := (mem_branch_iff hp hr).mpr ⟨hr, rfl⟩
    have : (⟨r, hr⟩ : fiber G p) ∈ (Subtype.val : fiber G p → V → ℂ) ⁻¹' U := by
      rw [hUeq]; exact hr_br
    exact this
  have hevU : ∀ᶠ s in nhds (0 : ℝ), γ s ∈ U :=
    hderiv.continuousAt.eventually (hUopen.mem_nhds (hγ0.symm ▸ hrU))
  have hev_br : ∀ᶠ s in nhds (0 : ℝ), γ s ∈ branch G r := by
    filter_upwards [hev, hevU] with s hsf hsU
    have : (⟨γ s, hsf⟩ : fiber G p) ∈ (Subtype.val : fiber G p → V → ℂ) ⁻¹' U := hsU
    rw [hUeq] at this
    exact this
  intro v u w hu hw
  have hev_const : (fun s => turn (γ s) v u w) =ᶠ[nhds 0] (fun _ => turn r v u w) := by
    filter_upwards [hev_br] with s hs
    have ⟨hsf, hss⟩ := from_branch hp hr hs
    exact same_turn hp hsf hr hss v u w hu hw
  have hd0 : HasDerivAt (fun s => turn (γ s) v u w) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (turn r v u w)).congr_of_eventuallyEq hev_const
  have hfturn := hasFDerivAt_turn hr.1 hu hw
  have hfturn' : HasFDerivAt (fun q => turn q v u w)
      (fderiv ℝ (fun q => turn q v u w) r) (γ 0) := by
    rw [hγ0, hfturn.fderiv]
    exact hfturn
  have hd1 : HasDerivAt (fun s => turn (γ s) v u w)
      (fderiv ℝ (fun q => turn q v u w) r δp) 0 :=
    hfturn'.comp_hasDerivAt 0 hderiv
  exact hd1.unique hd0

end OMA.P_mo_485479_c3

open OMA.P_mo_485479_c3

theorem OMA.solution : type_of% @OMA.S_mo_485479_c3.main := by
  classical
  intro V _ G p hp
  have hp' : p ∈ fiber G p := ⟨hp, fun _ _ _ _ _ => rfl⟩
  let I := ↥(signs G '' fiber G p)
  have exists_rep (i : I) : ∃ r ∈ fiber G p, signs G r = i.val := i.property
  choose rep good code using exists_rep
  have mem (q : V → ℂ) (hq : q ∈ fiber G p) : ∃ i : I, q ∈ branch G (rep i) := by
    let i : I := ⟨signs G q, q, hq, rfl⟩
    exact ⟨i, to_branch hp hq (good i) (code i).symm⟩
  obtain ⟨i₀, _⟩ := mem p hp'
  have hfiber_eq : fiber G p = ⋃ r ∈ Set.range rep, branch G r := by
    ext q
    simp only [Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem q h
      exact ⟨rep i, ⟨i, rfl⟩, hi⟩
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact (from_branch hp (good i) hi).1
  refine ⟨Set.range rep, Set.finite_range rep, ⟨rep i₀, i₀, rfl⟩, ?_, ?_, hfiber_eq, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact good i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    apply Set.disjoint_left.mpr
    intro q hi hj
    have ei := (from_branch hp (good i) hi).2.trans (code i)
    have ej := (from_branch hp (good j) hj).2.trans (code j)
    exact h (congrArg rep (Subtype.ext (ei.symm.trans ej)))
  · have hpre : (Subtype.val : fiber G p → V → ℂ) ⁻¹' planarFiber G p =
        (Subtype.val : fiber G p → V → ℂ) ⁻¹' {q | IsPlanarEmbedding G q} := by
      ext ⟨q, hqf⟩; simp [planarFiber, hqf]
    rw [hpre]
    exact (isOpen_planarEmbedding G).preimage continuous_subtype_val
  · ext q
    simp only [planarFiber, planarBranch, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hqf, hqp⟩
      rw [hfiber_eq] at hqf
      obtain ⟨r, hr, hqb⟩ := Set.mem_iUnion₂.mp hqf
      exact ⟨r, hr, hqb, hqp⟩
    · rintro ⟨r, hr, hqb, hqp⟩
      refine ⟨?_, hqp⟩
      rw [hfiber_eq]
      exact Set.mem_iUnion₂.mpr ⟨r, hr, hqb⟩
  · intro r hr
    have hre : ∀ v u, G.Adj v u → r u ≠ r v := hr.1
    have hcell_open : IsOpen ((Subtype.val : parallelSpace G r → V → ℂ) ⁻¹' cell G r) :=
      isOpen_of_isOpenPolyhedralCone (cell_isOpenPolyhedralCone hre)
    have hcell_sub : cell G r ⊆ (parallelSpace G r : Set (V → ℂ)) :=
      fun x hx => ((mem_cell_iff hre).mp hx).1
    refine ⟨r_mem_cell hre, cell_convex G r, cell_isOpenPolyhedralCone hre, hcell_open,
      span_eq_of_isOpen_of_mem hcell_sub hcell_open (r_mem_cell hre),
      branch_isClopen_in_fiber hp hr, branch_isPathConnected hre,
      ⟨branchHomeomorph hre⟩,
      fun x hx => scaleMap_eq_zero_iff hre hx,
      map_parallelSpace_eq_cycleSpace hre,
      image_cell_eq_pos_cycleSpace hre,
      finrank_parallelSpace hre,
      planarCell_isFinUnionOpenPolyCone hre,
      ?_, ?_, angleTangentSpace_eq hre, ?_, ?_⟩
    · intro hpl
      have hpl_open : IsOpen ((Subtype.val : parallelSpace G r → V → ℂ) ⁻¹' planarCell G r) := by
        have hpre : (Subtype.val : parallelSpace G r → V → ℂ) ⁻¹' planarCell G r =
            ((Subtype.val : parallelSpace G r → V → ℂ) ⁻¹' cell G r) ∩
            ((Subtype.val : parallelSpace G r → V → ℂ) ⁻¹' {q | IsPlanarEmbedding G q}) := by
          ext x; simp [planarCell]
        rw [hpre]
        exact hcell_open.inter ((isOpen_planarEmbedding G).preimage continuous_subtype_val)
      have hpl_sub : planarCell G r ⊆ (parallelSpace G r : Set (V → ℂ)) :=
        fun x hx => hcell_sub hx.1
      exact span_eq_of_isOpen_of_mem hpl_sub hpl_open ⟨r_mem_cell hre, hpl⟩
    · intro hconn
      exact ⟨planarBranchHomeomorph hconn hre⟩
    · intro δp
      constructor
      · intro hδ
        obtain ⟨γ, h0, hd, hbr, _⟩ := tangent_integrable_curve hp hr hδ
        refine ⟨γ, h0, hd, ?_⟩
        filter_upwards [hbr] with s hs
        exact (from_branch hp hr hs).1
      · rintro ⟨γ, h0, hd, hev⟩
        exact curve_vel_mem_angleTangentSpace hp hr h0 hd hev
    · intro hpl δp
      constructor
      · intro hδ
        obtain ⟨γ, h0, hd, _, hpl_ev⟩ := tangent_integrable_curve hp hr hδ
        exact ⟨γ, h0, hd, hpl_ev hpl⟩
      · rintro ⟨γ, h0, hd, hev⟩
        have hevf : ∀ᶠ s in nhds 0, γ s ∈ fiber G p := by
          filter_upwards [hev] with s hs; exact hs.1
        exact curve_vel_mem_angleTangentSpace hp hr h0 hd hevf
