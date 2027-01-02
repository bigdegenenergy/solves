import OMAStatements.S_mo_316075_c3
import Mathlib

/-!
Proof of `OMA.S_mo_316075_c3.main`:
1. Closure of `Diff p` under subsets, finite unions, and rotations (extending the centered-rectangle
   argument from `mo-316075-c2` to uncentered rectangles containing `x` with `Metric.diam -> 0`).
2. Unconditional strong differentiation `Diff p {1}` for `1 < p < ∞` via the 1D Riesz rising sun
   lemma, the 1D `L^p` maximal inequality, iterated Fubini/Tonelli for the 2D strong maximal
   operator, and density of compactly supported continuous functions.
3. Unconditional failure `¬ Diff p Set.univ` via an explicit Perron-tree construction with
   monotonically decreasing shifts, disjoint sprouts of fixed positive area, and dyadic tiling of
   the unit square.
4. Combination giving unconditional nonexistence of an inclusion-maximal set of directions for
   every `1 < p < ∞`.
-/

namespace OMA.P_mo_316075_c3
open MeasureTheory ENNReal Set Filter Topology OMA.S_mo_316075_c3

lemma diff_mono {p : ℝ≥0∞} {Θ Θ' : Set Circle} (h : Θ ⊆ Θ') (hd : Diff p Θ') : Diff p Θ := by
  intro f hf
  filter_upwards [hd f hf] with x hx ε hε
  obtain ⟨δ, hδ, H⟩ := hx ε hε
  exact ⟨δ, hδ, fun u hu => H u (h hu)⟩

lemma diff_union {p : ℝ≥0∞} {Θ Θ' : Set Circle} (h : Diff p Θ) (h' : Diff p Θ') :
    Diff p (Θ ∪ Θ') := by
  intro f hf
  filter_upwards [h f hf, h' f hf] with x hx hx' ε hε
  obtain ⟨δ, hδ, H⟩ := hx ε hε
  obtain ⟨δ', hδ', H'⟩ := hx' ε hε
  refine ⟨min δ δ', lt_min hδ hδ', fun u hu c a b ha hb hxR hdiam => ?_⟩
  rcases hu with hu | hu
  · exact H u hu c a b ha hb hxR (hdiam.trans (min_le_left _ _))
  · exact H' u hu c a b ha hb hxR (hdiam.trans (min_le_right _ _))

lemma rect_preimage_rotation (v u : Circle) (c : ℂ) (a b : ℝ) :
    (rotation v) ⁻¹' rect (v * c) (v * u) a b = rect c u a b := by
  ext z
  have hv : (v : ℂ) * (starRingEnd ℂ) (v : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe]; simp
  have e : ((v : ℂ) * z - (v : ℂ) * c) * (starRingEnd ℂ) ((v * u : Circle) : ℂ) =
      (z - c) * (starRingEnd ℂ) (u : ℂ) := by
    rw [Circle.coe_mul, map_mul]
    linear_combination ((z - c) * (starRingEnd ℂ) (u : ℂ)) * hv
  simp only [rect, mem_preimage, mem_ofPred_eq, rotation_apply, e]

lemma diff_rot {p : ℝ≥0∞} {Θ : Set Circle} (v : Circle) (h : Diff p Θ) :
    Diff p ((fun u => v * u) '' Θ) := by
  intro f hf
  have hm : MeasurePreserving (rotation v) volume volume := (rotation v).measurePreserving
  have he : MeasurableEmbedding (rotation v) := (rotation v).toHomeomorph.measurableEmbedding
  have h1 := h (f ∘ rotation v) (hf.comp_measurePreserving hm)
  have hm' : MeasurePreserving (rotation v).symm volume volume := (rotation v).symm.measurePreserving
  have h2 := hm'.quasiMeasurePreserving.ae h1
  filter_upwards [h2] with x hx ε hε
  obtain ⟨δ, hδ, H⟩ := hx ε hε
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ c a b ha hb hxR hdiam
  have hc0 : (v : ℂ) * (rotation v).symm c = c := by
    rw [← rotation_apply]; exact (rotation v).apply_symm_apply c
  have hx0 : (v : ℂ) * (rotation v).symm x = x := by
    rw [← rotation_apply]; exact (rotation v).apply_symm_apply x
  have hr : (rotation v) ⁻¹' rect c (v * u) a b = rect ((rotation v).symm c) u a b := by
    rw [← rect_preimage_rotation v u, hc0]
  have hxR' : (rotation v).symm x ∈ rect ((rotation v).symm c) u a b := by
    rw [← hr, mem_preimage, rotation_apply, hx0]; exact hxR
  have hdiam' : Metric.diam (rect ((rotation v).symm c) u a b) ≤ δ := by
    have himg : (rotation v) '' rect ((rotation v).symm c) u a b = rect c (v * u) a b := by
      rw [← hr, image_preimage_eq _ (rotation v).surjective]
    rw [← (rotation v).isometry.diam_image, himg]
    exact hdiam
  have H1 := H u hu ((rotation v).symm c) a b ha hb hxR' hdiam'
  have e : (⨍ z in rect ((rotation v).symm c) u a b, (f ∘ rotation v) z) =
      ⨍ z in rect c (v * u) a b, f z := by
    rw [setAverage_eq, setAverage_eq, ← hr]
    congr 1
    · rw [measureReal_def, measureReal_def, hm.measure_preimage_emb he]
    · exact hm.setIntegral_preimage_emb he f _
  rw [e] at H1
  simpa using H1

lemma diff_finite_of_one {p : ℝ≥0∞} (h1 : Diff p {1}) {Θ : Set Circle} (hΘ : Θ.Finite) :
    Diff p Θ := by
  have hsing : ∀ v : Circle, Diff p {v} := fun v => by
    have := diff_rot v h1
    simpa using this
  induction Θ, hΘ using Set.Finite.induction_on with
  | empty => exact diff_mono (empty_subset {1}) h1
  | insert _ _ ih => rw [insert_eq]; exact diff_union (hsing _) ih

lemma not_exists_maximal {p : ℝ≥0∞} (h1 : Diff p {1}) (huniv : ¬ Diff p Set.univ) :
    ¬ ∃ Θ : Set Circle, Maximal (Diff p) Θ := by
  rintro ⟨Θ, hΘ⟩
  have hsing : ∀ v : Circle, Diff p {v} := fun v => by
    have := diff_rot v h1
    simpa using this
  have heq : Θ = Set.univ := by
    refine eq_univ_of_forall fun v => ?_
    exact hΘ.2 (diff_union hΘ.1 (hsing v)) subset_union_left (Or.inr rfl)
  exact huniv (heq ▸ hΘ.1)


-- One-sided maximal function on ℝ (for ℝ≥0∞-valued functions)
noncomputable def Mpos (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ q : {q : ℚ // 0 < q}, (ENNReal.ofReal (q.1 : ℝ))⁻¹ * ∫⁻ y in Ioo x (x + (q.1 : ℝ)), g y

noncomputable def Mneg (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  Mpos (fun y => g (-y)) (-x)

noncomputable def M1D (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  max (Mpos g x) (Mneg g x)

lemma measurable_Mpos {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable (Mpos g) := by
  refine Measurable.iSup fun q => ?_
  refine Measurable.const_mul ?_ _
  have h1 : ∀ x : ℝ, ∫⁻ y in Ioo x (x + (q.1 : ℝ)), g y =
      ∫⁻ y, (fun p : ℝ × ℝ => if p.1 < p.2 ∧ p.2 < p.1 + (q.1 : ℝ) then g p.2 else 0) (x, y) := by
    intro x
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext y; simp [indicator, mem_Ioo]
  simp_rw [h1]
  have hmeas : Measurable (fun p : ℝ × ℝ => if p.1 < p.2 ∧ p.2 < p.1 + (q.1 : ℝ) then g p.2 else 0) := by
    refine Measurable.ite ?_ (hg.comp measurable_snd) measurable_const
    exact (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.add measurable_const))
  exact hmeas.lintegral_prod_right'

lemma measurable_Mneg {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable (Mneg g) :=
  (measurable_Mpos (hg.comp measurable_neg)).comp measurable_neg

lemma measurable_M1D {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable (M1D g) :=
  (measurable_Mpos hg).max (measurable_Mneg hg)

lemma Mpos_mono {g₁ g₂ : ℝ → ℝ≥0∞} (h : ∀ x, g₁ x ≤ g₂ x) (x : ℝ) :
    Mpos g₁ x ≤ Mpos g₂ x :=
  iSup_mono fun _ => by gcongr with y; exact h y

lemma lintegral_Icc_le_Mpos (g : ℝ → ℝ≥0∞) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫⁻ y in Icc x (x + h), g y ≤ ENNReal.ofReal h * Mpos g x := by
  have hle : ∀ q : ℚ, h < (q : ℝ) →
      ∫⁻ y in Icc x (x + h), g y ≤ ENNReal.ofReal (q : ℝ) * Mpos g x := by
    intro q hq
    have hq0 : (0 : ℚ) < q := by exact_mod_cast hh.trans hq
    have hsub : Ioo x (x + h) ⊆ Ioo x (x + (q : ℝ)) := Ioo_subset_Ioo_right (by linarith)
    have hIcc : ∫⁻ y in Icc x (x + h), g y = ∫⁻ y in Ioo x (x + h), g y :=
      setLIntegral_congr Ioo_ae_eq_Icc.symm
    rw [hIcc]
    have h1 : ∫⁻ y in Ioo x (x + (q : ℝ)), g y ≤ ENNReal.ofReal (q : ℝ) * Mpos g x := by
      have hsup : (ENNReal.ofReal (q : ℝ))⁻¹ * ∫⁻ y in Ioo x (x + (q : ℝ)), g y ≤ Mpos g x :=
        le_iSup (fun q' : {q' : ℚ // 0 < q'} =>
          (ENNReal.ofReal (q'.1 : ℝ))⁻¹ * ∫⁻ y in Ioo x (x + (q'.1 : ℝ)), g y) ⟨q, hq0⟩
      have hqpos : ENNReal.ofReal (q : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (hh.trans hq)).ne'
      calc ∫⁻ y in Ioo x (x + (q : ℝ)), g y
          = ENNReal.ofReal (q : ℝ) * ((ENNReal.ofReal (q : ℝ))⁻¹ * ∫⁻ y in Ioo x (x + (q : ℝ)), g y) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hqpos ENNReal.ofReal_ne_top, one_mul]
        _ ≤ ENNReal.ofReal (q : ℝ) * Mpos g x := by gcongr
    exact (lintegral_mono_set hsub).trans h1
  by_cases hM : Mpos g x = ⊤
  · rw [hM, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hh).ne']; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * Mpos g x ≤ (ε : ℝ≥0∞) := by
      by_cases hM0 : Mpos g x = 0
      · exact ⟨1, zero_lt_one, by simp [hM0]⟩
      · have hεpos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
        have hMpos : 0 < (Mpos g x).toReal := ENNReal.toReal_pos hM0 hM
        refine ⟨(ε : ℝ) / (Mpos g x).toReal, div_pos hεpos hMpos, ?_⟩
        have hMeq : ENNReal.ofReal (Mpos g x).toReal = Mpos g x := ENNReal.ofReal_toReal hM
        refine le_of_eq ?_
        calc ENNReal.ofReal ((ε : ℝ) / (Mpos g x).toReal) * Mpos g x
            = ENNReal.ofReal ((ε : ℝ) / (Mpos g x).toReal) * ENNReal.ofReal (Mpos g x).toReal := by rw [hMeq]
          _ = ENNReal.ofReal ((ε : ℝ) / (Mpos g x).toReal * (Mpos g x).toReal) :=
              (ENNReal.ofReal_mul (by positivity)).symm
          _ = (ε : ℝ≥0∞) := by rw [div_mul_cancel₀ _ hMpos.ne', ENNReal.ofReal_coe_nnreal]
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right h hδ0)
    calc ∫⁻ y in Icc x (x + h), g y
        ≤ ENNReal.ofReal (q : ℝ) * Mpos g x := hle q hq1
      _ ≤ ENNReal.ofReal (h + δ) * Mpos g x := by gcongr
      _ = ENNReal.ofReal h * Mpos g x + ENNReal.ofReal δ * Mpos g x := by
          rw [ENNReal.ofReal_add hh.le hδ0.le, add_mul]
      _ ≤ ENNReal.ofReal h * Mpos g x + (ε : ℝ≥0∞) := by gcongr

lemma lintegral_Icc_le_Mneg (g : ℝ → ℝ≥0∞) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫⁻ y in Icc (x - h) x, g y ≤ ENNReal.ofReal h * Mneg g x := by
  have heq : ∫⁻ y in Icc (x - h) x, g y = ∫⁻ y in Icc (-x) (-x + h), g (-y) := by
    have hpre : (fun y : ℝ => -y) ⁻¹' Icc (x - h) x = Icc (-x) (-x + h) := by
      ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro hy <;> constructor <;> linarith
    rw [← hpre]
    exact (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding g _ |>.symm
  rw [heq]
  exact lintegral_Icc_le_Mpos (fun y => g (-y)) (-x) hh

lemma lintegral_Icc_le_M1D (g : ℝ → ℝ≥0∞) {u v x : ℝ} (huv : u < v) (hux : u ≤ x) (hxv : x ≤ v) :
    ∫⁻ y in Icc u v, g y ≤ ENNReal.ofReal (v - u) * M1D g x := by
  rcases hux.eq_or_lt with rfl | hux'
  · have h1 := lintegral_Icc_le_Mpos g u (sub_pos.mpr huv)
    rw [add_sub_cancel] at h1
    exact h1.trans (by dsimp [M1D]; gcongr; exact le_max_left _ _)
  · rcases hxv.eq_or_lt with rfl | hxv'
    · have h1 := lintegral_Icc_le_Mneg g x (sub_pos.mpr huv)
      rw [show x - (x - u) = u by ring] at h1
      exact h1.trans (by dsimp [M1D]; gcongr; exact le_max_right _ _)
    · have hunion : Icc u v = Icc u x ∪ Icc x v := (Icc_union_Icc_eq_Icc hux'.le hxv'.le).symm
      rw [hunion]
      have h1 := lintegral_Icc_le_Mneg g x (sub_pos.mpr hux')
      rw [show x - (x - u) = u by ring] at h1
      have h2 := lintegral_Icc_le_Mpos g x (sub_pos.mpr hxv')
      rw [add_sub_cancel] at h2
      calc ∫⁻ y in Icc u x ∪ Icc x v, g y
          ≤ (∫⁻ y in Icc u x, g y) + (∫⁻ y in Icc x v, g y) := lintegral_union_le _ _ _
        _ ≤ ENNReal.ofReal (x - u) * Mneg g x + ENNReal.ofReal (v - x) * Mpos g x :=
            add_le_add h1 h2
        _ ≤ ENNReal.ofReal (x - u) * M1D g x + ENNReal.ofReal (v - x) * M1D g x := by
            dsimp [M1D]; gcongr
            · exact le_max_right _ _
            · exact le_max_left _ _
        _ = ENNReal.ofReal (v - u) * M1D g x := by
            rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 2; ring

-- Riesz Rising Sun Lemma on (-R, R)
lemma rising_sun_Ioo {G : ℝ → ℝ} (hG : Continuous G) {R : ℝ} (_hR : 0 < R) :
    let U := {x ∈ Ioo (-R) R | ∃ y ∈ Ioc x R, G x < G y}
    IsOpen U ∧ ∀ x ∈ U, ∃ a b : ℝ,
      connectedComponentIn U x = Ioo a b ∧ -R ≤ a ∧ a < b ∧ b ≤ R ∧ G a ≤ G b := by
  intro U
  have hU : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    intro x ⟨hxI, y, hy, hxy⟩
    have hopen1 : IsOpen (Ioo (-R) (min R y)) := isOpen_Ioo
    have hopen2 : IsOpen (G ⁻¹' Iio (G y)) := isOpen_Iio.preimage hG
    refine ⟨Ioo (-R) (min R y) ∩ G ⁻¹' Iio (G y), ?_, hopen1.inter hopen2,
      ⟨⟨hxI.1, lt_min hxI.2 hy.1⟩, hxy⟩⟩
    rintro z ⟨⟨hz1, hz2⟩, hzG⟩
    exact ⟨⟨hz1, lt_of_lt_of_le hz2 (min_le_left _ _)⟩,
      y, ⟨lt_of_lt_of_le hz2 (min_le_right _ _), hy.2⟩, hzG⟩
  refine ⟨hU, fun x hx => ?_⟩
  set C := connectedComponentIn U x
  have hC_open : IsOpen C := hU.connectedComponentIn
  have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  have hC_sub : C ⊆ Ioo (-R) R := (connectedComponentIn_subset U x).trans (fun _ h => h.1)
  have hC_bddBelow : BddBelow C := ⟨-R, fun _ hz => (hC_sub hz).1.le⟩
  have hC_bddAbove : BddAbove C := ⟨R, fun _ hz => (hC_sub hz).2.le⟩
  set a := sInf C
  set b := sSup C
  have hC_eq : C = Ioo a b := by
    ext z
    constructor
    · intro hz
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC_open z hz
      have hz1 : z - ε / 2 ∈ C := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show z - ε / 2 - z = -(ε / 2) by ring, abs_neg,
          abs_of_pos (half_pos hε)]; linarith)
      have hz2 : z + ε / 2 ∈ C := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show z + ε / 2 - z = ε / 2 by ring,
          abs_of_pos (half_pos hε)]; linarith)
      exact ⟨lt_of_le_of_lt (csInf_le hC_bddBelow hz1) (by linarith),
        lt_of_lt_of_le (by linarith) (le_csSup hC_bddAbove hz2)⟩
    · rintro ⟨haz, hzb⟩
      obtain ⟨z₁, hz₁C, hz₁⟩ := exists_lt_of_csInf_lt hC_conn.nonempty haz
      obtain ⟨z₂, hz₂C, hz₂⟩ := exists_lt_of_lt_csSup hC_conn.nonempty hzb
      exact (isPreconnected_iff_ordConnected.mp hC_conn.isPreconnected).out hz₁C hz₂C ⟨hz₁.le, hz₂.le⟩
  have ha_ge : -R ≤ a := le_csInf hC_conn.nonempty fun _ hz => (hC_sub hz).1.le
  have hb_le : b ≤ R := csSup_le hC_conn.nonempty fun _ hz => (hC_sub hz).2.le
  have hab : a < b := by
    have hxI : x ∈ Ioo a b := hC_eq ▸ mem_connectedComponentIn hx
    exact hxI.1.trans hxI.2
  have hb_notMem : b ∉ U := by
    intro hbU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU b hbU
    have hsub : Ioo a (b + ε) ⊆ U := by
      intro z ⟨hza, hzb⟩
      by_cases h : z < b
      · have hzC : z ∈ C := hC_eq.symm ▸ (⟨hza, h⟩ : z ∈ Ioo a b)
        exact connectedComponentIn_subset U x hzC
      · exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hinc : Ioo a (b + ε) ⊆ C :=
      isPreconnected_Ioo.subset_connectedComponentIn
        (by have hxI : x ∈ Ioo a b := hC_eq ▸ mem_connectedComponentIn hx; exact ⟨hxI.1, by linarith [hxI.2]⟩)
        hsub
    have : b ∈ C := hinc ⟨hab, by linarith⟩
    rw [hC_eq] at this
    exact lt_irrefl b this.2
  have hle_b : ∀ z ∈ Ioo a b, G z ≤ G b := by
    intro z hz
    obtain ⟨m, hmI, hmMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hz.2.le) hG.continuousOn
    by_cases hmb : m = b
    · rw [← hmb]; exact hmMax ⟨le_rfl, hz.2.le⟩
    · exfalso
      have hmlt : m < b := lt_of_le_of_ne hmI.2 hmb
      have hmC : m ∈ C := hC_eq.symm ▸ (⟨lt_of_lt_of_le hz.1 hmI.1, hmlt⟩ : m ∈ Ioo a b)
      have hmU : m ∈ U := connectedComponentIn_subset U x hmC
      obtain ⟨y, ⟨hmy, hyR⟩, hGmy⟩ := hmU.2
      by_cases hyb : y ≤ b
      · have : G y ≤ G m := hmMax ⟨hmI.1.trans hmy.le, hyb⟩
        linarith
      · push Not at hyb
        have hbI : b ∈ Ioo (-R) R := ⟨lt_of_le_of_lt ha_ge hab, lt_of_lt_of_le hyb hyR⟩
        have hGyb : G y ≤ G b := by
          by_contra hlt
          push Not at hlt
          exact hb_notMem ⟨hbI, y, ⟨hyb, hyR⟩, hlt⟩
        have hGbm : G b ≤ G m := hmMax ⟨hz.2.le, le_rfl⟩
        linarith
  have hGab : G a ≤ G b := by
    have htend : Tendsto (fun n : ℕ => a + (b - a) / ((n : ℝ) + 2)) atTop (𝓝 a) := by
      have h0 : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    have hGt : Tendsto (fun n : ℕ => G (a + (b - a) / ((n : ℝ) + 2))) atTop (𝓝 (G a)) :=
      (hG.tendsto a).comp htend
    refine le_of_tendsto hGt (Eventually.of_forall fun n => hle_b _ ⟨?_, ?_⟩)
    · have : 0 < (b - a) / ((n : ℝ) + 2) := by positivity
      linarith
    · have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have : (b - a) / ((n : ℝ) + 2) < b - a := div_lt_self (sub_pos.mpr hab) h2
      linarith
  exact ⟨a, b, hC_eq, ha_ge, hab, hb_le, hGab⟩

-- Weak-type (1,1) with integral over the level set itself, for integrable nonnegative g : ℝ → ℝ
lemma rising_sun_weak {g : ℝ → ℝ} (hg_int : Integrable g) (hg_nn : ∀ x, 0 ≤ g x)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t * volume {x : ℝ | ENNReal.ofReal t < Mpos (fun y => ENNReal.ofReal (g y)) x} ≤
      ∫⁻ x in {x : ℝ | ENNReal.ofReal t < Mpos (fun y => ENNReal.ofReal (g y)) x},
        ENNReal.ofReal (g x) := by
  set E := {x : ℝ | ENNReal.ofReal t < Mpos (fun y => ENNReal.ofReal (g y)) x}
  set U : ℕ → Set ℝ := fun n =>
    {x ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) |
      ∃ y ∈ Ioc x ((n : ℝ) + 1), t * (y - x) < ∫ s in x..y, g s}
  have hUn : ∀ n : ℕ, ENNReal.ofReal t * volume (U n) ≤ ∫⁻ x in U n, ENNReal.ofReal (g x) := by
    intro n
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    set G : ℝ → ℝ := fun x => (∫ s in (-R)..x, g s) - t * x
    have hG_cont : Continuous G := by
      have h1 : Continuous (fun x => ∫ s in (-R)..x, g s) :=
        intervalIntegral.continuous_primitive (fun a b => hg_int.intervalIntegrable) (-R)
      exact h1.sub (continuous_const.mul continuous_id)
    have hUeq : U n = {x ∈ Ioo (-R) R | ∃ y ∈ Ioc x R, G x < G y} := by
      ext x
      simp only [U, mem_ofPred_eq, R]
      refine and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ => ?_
      dsimp [G]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hg_int.intervalIntegrable (a := -R) (b := x))
        (hg_int.intervalIntegrable (a := x) (b := y))
      constructor <;> intro h <;> linarith
    obtain ⟨hUopen, hcomp⟩ := rising_sun_Ioo hG_cont hR
    rw [← hUeq] at hUopen hcomp
    -- Family of connected components of U n
    set S : Set (Set ℝ) := (fun q : ℚ => connectedComponentIn (U n) (q : ℝ)) '' {q : ℚ | (q : ℝ) ∈ U n}
    have hS_count : S.Countable := (Set.to_countable _).image _
    have hS_disj : S.PairwiseDisjoint id := by
      rintro s₁ ⟨q₁, hq₁, rfl⟩ s₂ ⟨q₂, hq₂, rfl⟩ hne
      rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]
      intro z hz1 hz2
      apply hne
      exact (connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm
    have hS_meas : ∀ s ∈ S, MeasurableSet s := by
      rintro s ⟨q, hq, rfl⟩
      exact hUopen.connectedComponentIn.measurableSet
    have hS_union : ⋃ s ∈ S, s = U n := by
      ext z
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨s, ⟨q, hq, rfl⟩, hzs⟩
        exact connectedComponentIn_subset (U n) (q : ℝ) hzs
      · intro hz
        obtain ⟨a, b, hCab, _, hab, _, _⟩ := hcomp z hz
        obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
        have hqC : (q : ℝ) ∈ connectedComponentIn (U n) z := hCab.symm ▸ (⟨hqa, hqb⟩ : (q : ℝ) ∈ Ioo a b)
        have hqU : (q : ℝ) ∈ U n := connectedComponentIn_subset (U n) z hqC
        have heq : connectedComponentIn (U n) (q : ℝ) = connectedComponentIn (U n) z :=
          (connectedComponentIn_eq hqC).symm
        exact ⟨connectedComponentIn (U n) (q : ℝ), ⟨q, hqU, rfl⟩, heq.symm ▸ mem_connectedComponentIn hz⟩
    have hS_le : ∀ s ∈ S, ENNReal.ofReal t * volume s ≤ ∫⁻ x in s, ENNReal.ofReal (g x) := by
      rintro s ⟨q, hq, rfl⟩
      dsimp only
      obtain ⟨a, b, hCab, _, hab, _, hGab⟩ := hcomp (q : ℝ) hq
      rw [hCab, Real.volume_Ioo, ← ENNReal.ofReal_mul ht.le]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hg_int.intervalIntegrable (a := -R) (b := a))
        (hg_int.intervalIntegrable (a := a) (b := b))
      have hint : t * (b - a) ≤ ∫ y in a..b, g y := by dsimp [G] at hGab; linarith
      have hint_eq : ∫ y in a..b, g y = ∫ y in Ioo a b, g y := by
        rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      rw [hint_eq] at hint
      calc ENNReal.ofReal (t * (b - a))
          ≤ ENNReal.ofReal (∫ y in Ioo a b, g y) := ENNReal.ofReal_le_ofReal hint
        _ = ∫⁻ y in Ioo a b, ENNReal.ofReal (g y) := by
            rw [ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
              (Eventually.of_forall fun y => hg_nn y)]
    rw [← hS_union]
    have hmeas_bi : volume (⋃ s ∈ S, s) = ∑' s : S, volume s.1 := by
      rw [← sUnion_eq_biUnion, measure_sUnion hS_count hS_disj hS_meas]
    have hlint_bi : ∫⁻ x in ⋃ s ∈ S, s, ENNReal.ofReal (g x) =
        ∑' s : S, ∫⁻ x in s.1, ENNReal.ofReal (g x) := by
      rw [lintegral_biUnion hS_count hS_meas hS_disj]
    rw [hmeas_bi, hlint_bi, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun s => hS_le s.1 s.2
  have hU_mono : Monotone U := by
    intro m n hmn x ⟨⟨hx1, hx2⟩, y, ⟨hxy, hyR⟩, hlt⟩
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact ⟨⟨by linarith, by linarith⟩, y, ⟨hxy, by linarith⟩, hlt⟩
  have hU_iUnion : ⋃ n : ℕ, U n = E := by
    ext x
    simp only [mem_iUnion, U, E, mem_ofPred_eq, Mpos, lt_iSup_iff]
    constructor
    · rintro ⟨n, ⟨_, _⟩, y, ⟨hxy, _⟩, hlt⟩
      have hcont : ContinuousOn (fun z => (∫ s in x..z, g s) - t * (z - x)) (Ici x) := by
        have h1 : Continuous (fun z => ∫ s in x..z, g s) :=
          intervalIntegral.continuous_primitive (fun a b => hg_int.intervalIntegrable) x
        exact (h1.sub (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      have hpos : 0 < (∫ s in x..y, g s) - t * (y - x) := sub_pos.mpr hlt
      have h1 : Continuous (fun z => (∫ s in x..z, g s) - t * (z - x)) := by
        have hc := intervalIntegral.continuous_primitive (fun a b => hg_int.intervalIntegrable) x
        exact hc.sub (continuous_const.mul (continuous_id.sub continuous_const))
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp h1 y ((∫ s in x..y, g s) - t * (y - x)) hpos
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hxy (sub_lt_self y hδ) : max x (y - δ) < y)
      have hq_gt_x : x < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1
      have hq_dist : dist (q : ℝ) y < δ := by
        rw [Real.dist_eq, abs_lt]
        have : y - δ < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
        constructor <;> linarith
      have hq_lt := hball (q : ℝ) hq_dist
      rw [Real.dist_eq, abs_lt] at hq_lt
      have hq_int : t * ((q : ℝ) - x) < ∫ s in x..(q : ℝ), g s := by linarith
      -- Wait: we need q' : ℚ with x + q' close to y!
      obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn
        (show max 0 (y - x - δ) < y - x from max_lt (sub_pos.mpr hxy) (sub_lt_self _ hδ))
      have hq'0 : (0 : ℚ) < q' := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hq'1
      have hq'dist : dist (x + (q' : ℝ)) y < δ := by
        rw [Real.dist_eq, abs_lt]
        have : y - x - δ < (q' : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq'1
        constructor <;> linarith
      have hq'lt := hball (x + (q' : ℝ)) hq'dist
      rw [Real.dist_eq, abs_lt] at hq'lt
      have hq'int : t * (q' : ℝ) < ∫ s in x..(x + (q' : ℝ)), g s := by
        have : x + (q' : ℝ) - x = (q' : ℝ) := by ring
        linarith
      refine ⟨⟨q', hq'0⟩, ?_⟩
      have hq'pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'0
      have hint_eq : ∫⁻ s in Ioo x (x + (q' : ℝ)), ENNReal.ofReal (g s) =
          ENNReal.ofReal (∫ s in x..(x + (q' : ℝ)), g s) := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
            (Eventually.of_forall fun s => hg_nn s)]
      rw [hint_eq, ← ENNReal.ofReal_inv_of_pos hq'pos, ← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (inv_pos.mpr hq'pos) (by linarith [mul_pos ht hq'pos]))).mpr
        (by rw [inv_mul_eq_div, lt_div_iff₀ hq'pos]; linarith)
    · rintro ⟨⟨q, hq0⟩, hlt⟩
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
      have hint_eq : ∫⁻ s in Ioo x (x + (q : ℝ)), ENNReal.ofReal (g s) =
          ENNReal.ofReal (∫ s in x..(x + (q : ℝ)), g s) := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
            (Eventually.of_forall fun s => hg_nn s)]
      rw [hint_eq, ← ENNReal.ofReal_inv_of_pos hqpos, ← ENNReal.ofReal_mul (by positivity)] at hlt
      have hlt_real : t < (q : ℝ)⁻¹ * ∫ s in x..(x + (q : ℝ)), g s :=
        (ENNReal.ofReal_lt_ofReal_iff (by
          have : 0 ≤ ∫ s in x..(x + (q : ℝ)), g s :=
            intervalIntegral.integral_nonneg (by linarith) fun s _ => hg_nn s
          by_contra hc; push Not at hc
          have h0 : (q : ℝ)⁻¹ * ∫ s in x..(x + (q : ℝ)), g s = 0 :=
            le_antisymm hc (mul_nonneg (by positivity) this)
          rw [h0, ENNReal.ofReal_zero] at hlt
          exact _root_.not_lt_zero hlt)).mp hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (max |x| (x + (q : ℝ)))
      refine ⟨n, ⟨?_, ?_⟩, x + (q : ℝ), ⟨by linarith, ?_⟩, ?_⟩
      · have := (lt_of_le_of_lt (le_max_left _ _) hn); rw [abs_lt] at this; linarith
      · have := (lt_of_le_of_lt (le_max_left _ _) hn); rw [abs_lt] at this; linarith
      · have := (lt_of_le_of_lt (le_max_right _ _) hn); linarith
      · rw [add_sub_cancel_left]; rw [inv_mul_eq_div, lt_div_iff₀ hqpos] at hlt_real; linarith
  rw [← hU_iUnion, hU_mono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun n => (hUn n).trans (lintegral_mono_set (subset_iUnion U n))

-- Tonelli layer-cake lemma for finite-valued h : ℝ → ℝ≥0∞
lemma tonelli_layercake {w h : ℝ → ℝ≥0∞} (hw : Measurable w) (hh : Measurable h)
    (hh_fin : ∀ x, h x ≠ ⊤) {α : ℝ} (hα : -1 < α) :
    ∫⁻ t in Ioi (0 : ℝ), (∫⁻ x in {x | ENNReal.ofReal t < h x}, w x) * ENNReal.ofReal (t ^ α) =
      ∫⁻ x, w x * ((h x) ^ (α + 1) / ENNReal.ofReal (α + 1)) := by
  have h1 : ∀ t : ℝ, (∫⁻ x in {x | ENNReal.ofReal t < h x}, w x) * ENNReal.ofReal (t ^ α) =
      ∫⁻ x, (if ENNReal.ofReal t < h x then w x * ENNReal.ofReal (t ^ α) else 0) := by
    intro t
    rw [← lintegral_mul_const _ hw, ← lintegral_indicator (measurableSet_lt measurable_const hh)]
    congr 1; ext x; simp [indicator]
  simp_rw [h1]
  have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
      if ENNReal.ofReal p.1 < h p.2 then w p.2 * ENNReal.ofReal (p.1 ^ α) else 0) := by
    refine Measurable.ite ?_ ((hw.comp measurable_snd).mul
      (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const α))) measurable_const
    exact measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) (hh.comp measurable_snd)
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  congr 1; ext x
  have h2 : ∀ t : ℝ, (if ENNReal.ofReal t < h x then w x * ENNReal.ofReal (t ^ α) else 0) =
      w x * (if ENNReal.ofReal t < h x then ENNReal.ofReal (t ^ α) else 0) := by
    intro t; split_ifs <;> simp
  simp_rw [h2]
  have hmeas_t : Measurable (fun t : ℝ => if ENNReal.ofReal t < h x then ENNReal.ofReal (t ^ α) else 0) := by
    refine Measurable.ite ?_ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const α)) measurable_const
    exact measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [lintegral_const_mul _ hmeas_t]
  congr 1
  set y : ℝ := (h x).toReal
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hy_eq : ENNReal.ofReal y = h x := ENNReal.ofReal_toReal (hh_fin x)
  have hset : ∫⁻ t in Ioi (0 : ℝ), (if ENNReal.ofReal t < h x then ENNReal.ofReal (t ^ α) else 0) =
      ∫⁻ t in Ioo (0 : ℝ) y, ENNReal.ofReal (t ^ α) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht0 : 0 < t
    · simp only [indicator, mem_Ioi, ht0, ↓reduceIte, mem_Ioo, true_and]
      have hiff : ENNReal.ofReal t < h x ↔ t < y := by
        rw [← hy_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le]
      simp [hiff]
    · simp [indicator, mem_Ioi, mem_Ioo, ht0]
  rw [hset]
  have hint : IntervalIntegrable (fun t : ℝ => t ^ α) volume 0 y :=
    intervalIntegral.intervalIntegrable_rpow' hα
  have hnn : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) y), 0 ≤ t ^ α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le α
  have hint_on : IntegrableOn (fun t : ℝ => t ^ α) (Ioo 0 y) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hy0).mp hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hy0, integral_rpow (Or.inl hα),
    Real.zero_rpow (by linarith), sub_zero]
  have hα1 : 0 < α + 1 := by linarith
  rw [ENNReal.ofReal_div_of_pos hα1, ← ENNReal.ofReal_rpow_of_nonneg hy0 hα1.le, hy_eq]

-- L^p bound for Mpos on bounded compactly supported g
lemma Mpos_Lp_bounded_compact {g : ℝ → ℝ} (hg_meas : Measurable g) {C K : ℝ}
    (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ C) (hg_supp : ∀ x, K < |x| → g x = 0)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, (Mpos (fun y => ENNReal.ofReal (g y)) x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x, (ENNReal.ofReal (g x)) ^ p := by
  set G : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (g y)
  set M : ℝ → ℝ≥0∞ := Mpos G
  have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp hg_meas
  have hM_meas : Measurable M := measurable_Mpos hG_meas
  have hg_int : Integrable g := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg_nn)]
    have hle : ∀ x, ENNReal.ofReal (g x) ≤ (Icc (-K) K).indicator (fun _ => ENNReal.ofReal C) x := by
      intro x
      by_cases hx : x ∈ Icc (-K) K
      · rw [indicator_of_mem hx]; exact ENNReal.ofReal_le_ofReal (hg_le x)
      · rw [indicator_of_notMem hx]
        have hgt : K < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hg_supp x hgt, ENNReal.ofReal_zero]
    calc ∫⁻ x, ENNReal.ofReal (g x)
        ≤ ∫⁻ x, (Icc (-K) K).indicator (fun _ => ENNReal.ofReal C) x := lintegral_mono hle
      _ = ENNReal.ofReal C * volume (Icc (-K) K) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hM_le_C : ∀ x, M x ≤ ENNReal.ofReal C := by
    intro x
    refine iSup_le fun q => ?_
    have hqpos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast q.2
    have h1 : ∫⁻ y in Ioo x (x + (q.1 : ℝ)), G y ≤ ENNReal.ofReal C * volume (Ioo x (x + (q.1 : ℝ))) := by
      calc ∫⁻ y in Ioo x (x + (q.1 : ℝ)), G y
          ≤ ∫⁻ _y in Ioo x (x + (q.1 : ℝ)), ENNReal.ofReal C :=
            setLIntegral_mono' measurableSet_Ioo fun y _ => ENNReal.ofReal_le_ofReal (hg_le y)
        _ = ENNReal.ofReal C * volume (Ioo x (x + (q.1 : ℝ))) := by simp
    rw [Real.volume_Ioo, add_sub_cancel_left] at h1
    calc (ENNReal.ofReal (q.1 : ℝ))⁻¹ * ∫⁻ y in Ioo x (x + (q.1 : ℝ)), G y
        ≤ (ENNReal.ofReal (q.1 : ℝ))⁻¹ * (ENNReal.ofReal C * ENNReal.ofReal (q.1 : ℝ)) := by gcongr
      _ = ENNReal.ofReal C := by
          rw [mul_comm (ENNReal.ofReal C), ← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hqpos).ne' ENNReal.ofReal_ne_top, one_mul]
  have hM_fin : ∀ x, M x ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM_le_C x)
  have hM_zero_right : ∀ x, K ≤ x → M x = 0 := by
    intro x hx
    refine le_antisymm ?_ bot_le
    refine iSup_le fun q => ?_
    have h0 : ∫⁻ y in Ioo x (x + (q.1 : ℝ)), G y = 0 := by
      refine (lintegral_eq_zero_iff hG_meas).mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hgt : K < |y| := by rw [abs_of_pos (by linarith [hy.1])]; linarith [hy.1]
      simp [G, hg_supp y hgt]
    simp [h0]
  have hM_decay_left : ∀ x, x < -K - 1 → M x ≤ ENNReal.ofReal ((2 * K * C) / (-K - x)) := by
    intro x hx
    have hdx : 1 < -K - x := by linarith
    refine iSup_le fun q => ?_
    have hqpos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast q.2
    by_cases hxq : x + (q.1 : ℝ) ≤ -K
    · have h0 : ∫⁻ y in Ioo x (x + (q.1 : ℝ)), G y = 0 := by
        refine (lintegral_eq_zero_iff hG_meas).mpr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hgt : K < |y| := by rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]
        simp [G, hg_supp y hgt]
      simp [h0]
    · push Not at hxq
      have hqgt : -K - x < (q.1 : ℝ) := by linarith
      have hint_le : ∫⁻ y in Ioo x (x + (q.1 : ℝ)), G y ≤ ENNReal.ofReal (2 * K * C) := by
        have hle : ∀ y, G y ≤ (Icc (-K) K).indicator (fun _ => ENNReal.ofReal C) y := by
          intro y
          by_cases hy : y ∈ Icc (-K) K
          · rw [indicator_of_mem hy]; exact ENNReal.ofReal_le_ofReal (hg_le y)
          · rw [indicator_of_notMem hy]
            have hgt : K < |y| := by
              rw [mem_Icc, not_and_or, not_le, not_le] at hy
              rcases hy with h | h
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            simp [G, hg_supp y hgt]
        calc ∫⁻ y in Ioo x (x + (q.1 : ℝ)), G y
            ≤ ∫⁻ y in univ, G y := lintegral_mono_set (subset_univ _)
          _ = ∫⁻ y, G y := setLIntegral_univ G
          _ ≤ ∫⁻ y, (Icc (-K) K).indicator (fun _ => ENNReal.ofReal C) y := lintegral_mono hle
          _ = ENNReal.ofReal C * volume (Icc (-K) K) := by
              rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
          _ = ENNReal.ofReal (2 * K * C) := by
              rw [Real.volume_Icc, ← ENNReal.ofReal_mul hC]; congr 1; ring
      calc (ENNReal.ofReal (q.1 : ℝ))⁻¹ * ∫⁻ y in Ioo x (x + (q.1 : ℝ)), G y
          ≤ (ENNReal.ofReal (-K - x))⁻¹ * ENNReal.ofReal (2 * K * C) := by
            refine mul_le_mul' ?_ hint_le
            exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hqgt.le)
        _ = ENNReal.ofReal ((2 * K * C) / (-K - x)) := by
            rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by positivity),
              inv_mul_eq_div]
  have hMp_fin : ∫⁻ x, (M x) ^ p ≠ ⊤ := by
    have hsplit : (univ : Set ℝ) = Iio (-K - 1) ∪ Icc (-K - 1) K ∪ Ioi K := by
      ext x; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
      by_cases h1 : x < -K - 1
      · left; left; exact h1
      · by_cases h2 : x ≤ K
        · left; right; exact ⟨not_lt.mp h1, h2⟩
        · right; exact not_le.mp h2
    have h1 : ∫⁻ x in Iio (-K - 1), (M x) ^ p < ⊤ := by
      have hsub : ∀ x ∈ Iio (-K - 1), (M x) ^ p ≤ ENNReal.ofReal ((2 * K * C) ^ p) * ENNReal.ofReal ((-K - x) ^ (-p)) := by
        intro x hx
        have hdx : 0 < -K - x := by linarith [mem_Iio.mp hx]
        have hfrac : 0 ≤ (2 * K * C) / (-K - x) := div_nonneg (by positivity) hdx.le
        calc (M x) ^ p ≤ (ENNReal.ofReal ((2 * K * C) / (-K - x))) ^ p :=
              ENNReal.rpow_le_rpow (hM_decay_left x hx) (by linarith)
          _ = ENNReal.ofReal (((2 * K * C) / (-K - x)) ^ p) :=
              ENNReal.ofReal_rpow_of_nonneg hfrac (by linarith)
          _ = ENNReal.ofReal ((2 * K * C) ^ p * (-K - x) ^ (-p)) := by
              congr 1; rw [Real.div_rpow (by positivity) hdx.le, Real.rpow_neg hdx.le, div_eq_mul_inv]
          _ = ENNReal.ofReal ((2 * K * C) ^ p) * ENNReal.ofReal ((-K - x) ^ (-p)) :=
              ENNReal.ofReal_mul (by positivity)
      have hint_pow : IntegrableOn (fun t : ℝ => t ^ (-p)) (Ioi 1) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      have hchange : ∫⁻ x in Iio (-K - 1), ENNReal.ofReal ((-K - x) ^ (-p)) =
          ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-p)) := by
        have hmp : MeasurePreserving (fun x : ℝ => -K - x) volume volume := by
          have : (fun x : ℝ => -K - x) = (fun y => y + (-K)) ∘ (fun x => -x) := by
            ext x; simp [sub_eq_neg_add]
          rw [this]
          exact (measurePreserving_add_right volume (-K)).comp (Measure.measurePreserving_neg volume)
        have hpre : (fun x : ℝ => -K - x) ⁻¹' Ioi (1 : ℝ) = Iio (-K - 1) := by
          ext x; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
        have hemb : MeasurableEmbedding (fun x : ℝ => -K - x) := by
          let hhomeo : Homeomorph ℝ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addRight (-K))
          have hfeq : (hhomeo : ℝ → ℝ) = fun x => -K - x := by
            ext x; change -x + (-K) = -K - x; ring
          rw [← hfeq]; exact hhomeo.measurableEmbedding
        rw [← hpre]
        exact hmp.setLIntegral_comp_preimage_emb hemb (fun t => ENNReal.ofReal (t ^ (-p))) (Ioi 1)
      calc ∫⁻ x in Iio (-K - 1), (M x) ^ p
          ≤ ∫⁻ x in Iio (-K - 1), ENNReal.ofReal ((2 * K * C) ^ p) * ENNReal.ofReal ((-K - x) ^ (-p)) :=
            setLIntegral_mono' measurableSet_Iio hsub
        _ = ENNReal.ofReal ((2 * K * C) ^ p) * ∫⁻ x in Iio (-K - 1), ENNReal.ofReal ((-K - x) ^ (-p)) :=
            lintegral_const_mul _ (by fun_prop)
        _ = ENNReal.ofReal ((2 * K * C) ^ p) * ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-p)) := by
            rw [hchange]
        _ < ⊤ := by
            refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
            rw [← hasFiniteIntegral_iff_ofReal (by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              exact Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)]
            exact hint_pow.2
    have h2 : ∫⁻ x in Icc (-K - 1) K, (M x) ^ p < ⊤ := by
      calc ∫⁻ x in Icc (-K - 1) K, (M x) ^ p
          ≤ ∫⁻ _x in Icc (-K - 1) K, (ENNReal.ofReal C) ^ p :=
            setLIntegral_mono' measurableSet_Icc fun x _ => ENNReal.rpow_le_rpow (hM_le_C x) (by linarith)
        _ = (ENNReal.ofReal C) ^ p * volume (Icc (-K - 1) K) := by simp
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    have h3 : ∫⁻ x in Ioi K, (M x) ^ p = 0 := by
      refine (lintegral_eq_zero_iff (hM_meas.pow_const p)).mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp [hM_zero_right x (le_of_lt hx), ENNReal.zero_rpow_of_pos (by linarith)]
    have htot : ∫⁻ x, (M x) ^ p < ⊤ := by
      rw [← setLIntegral_univ, hsplit]
      calc ∫⁻ x in (Iio (-K - 1) ∪ Icc (-K - 1) K) ∪ Ioi K, (M x) ^ p
          ≤ (∫⁻ x in Iio (-K - 1) ∪ Icc (-K - 1) K, (M x) ^ p) + ∫⁻ x in Ioi K, (M x) ^ p :=
            lintegral_union_le _ _ _
        _ ≤ (∫⁻ x in Iio (-K - 1), (M x) ^ p) + (∫⁻ x in Icc (-K - 1) K, (M x) ^ p) +
              ∫⁻ x in Ioi K, (M x) ^ p := by gcongr; exact lintegral_union_le _ _ _
        _ < ⊤ := by rw [h3, add_zero]; exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩
    exact htot.ne
  -- Apply Tonelli layer-cake + rising_sun_weak + Hölder
  have hLHS := tonelli_layercake (w := fun _ => 1) measurable_const hM_meas hM_fin (α := p - 1) (by linarith)
  have hRHS := tonelli_layercake (w := G) hG_meas hM_meas hM_fin (α := p - 2) (by linarith)
  have hstep : ∫⁻ t in Ioi (0 : ℝ), (∫⁻ _x in {x | ENNReal.ofReal t < M x}, (1 : ℝ≥0∞)) * ENNReal.ofReal (t ^ (p - 1)) ≤
      ∫⁻ t in Ioi (0 : ℝ), (∫⁻ x in {x | ENNReal.ofReal t < M x}, G x) * ENNReal.ofReal (t ^ (p - 2)) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    rw [setLIntegral_one]
    have hpow : ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal t * ENNReal.ofReal (t ^ (p - 2)) := by
      rw [← ENNReal.ofReal_mul (le_of_lt ht)]
      congr 1
      calc t ^ (p - 1) = t ^ (1 + (p - 2)) := by congr 1; ring
        _ = t ^ (1 : ℝ) * t ^ (p - 2) := Real.rpow_add ht 1 (p - 2)
        _ = t * t ^ (p - 2) := by rw [Real.rpow_one]
    rw [hpow, ← mul_assoc, mul_comm (volume _)]
    have hwk := rising_sun_weak hg_int hg_nn ht
    gcongr
  rw [hLHS, hRHS] at hstep
  have hp21 : p - 2 + 1 = p - 1 := by ring
  simp only [one_mul, sub_add_cancel, hp21] at hstep
  have hstep2 : (∫⁻ x, (M x) ^ p) / ENNReal.ofReal p ≤
      (∫⁻ x, G x * (M x) ^ (p - 1)) / ENNReal.ofReal (p - 1) := by
    have hL : ∫⁻ x, (M x) ^ p / ENNReal.ofReal p = (∫⁻ x, (M x) ^ p) / ENNReal.ofReal p := by
      simp_rw [div_eq_mul_inv]
      exact lintegral_mul_const _ (hM_meas.pow_const p)
    have hR : ∫⁻ x, G x * ((M x) ^ (p - 1) / ENNReal.ofReal (p - 1)) =
        (∫⁻ x, G x * (M x) ^ (p - 1)) / ENNReal.ofReal (p - 1) := by
      simp_rw [div_eq_mul_inv, ← mul_assoc]
      exact lintegral_mul_const _ (hG_meas.mul (hM_meas.pow_const (p - 1)))
    rw [hL, hR] at hstep
    exact hstep
  have hstep3 : ∫⁻ x, (M x) ^ p ≤
      ENNReal.ofReal (p / (p - 1)) * ∫⁻ x, G x * (M x) ^ (p - 1) := by
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hmul : ENNReal.ofReal p * ((∫⁻ x, (M x) ^ p) / ENNReal.ofReal p) ≤
        ENNReal.ofReal p * ((∫⁻ x, G x * (M x) ^ (p - 1)) / ENNReal.ofReal (p - 1)) := by gcongr
    rw [ENNReal.mul_div_cancel hp0 ENNReal.ofReal_ne_top] at hmul
    rw [ENNReal.ofReal_div_of_pos (by linarith)]
    calc ∫⁻ x, (M x) ^ p
        ≤ ENNReal.ofReal p * ((∫⁻ x, G x * (M x) ^ (p - 1)) / ENNReal.ofReal (p - 1)) := hmul
      _ = ENNReal.ofReal p / ENNReal.ofReal (p - 1) * ∫⁻ x, G x * (M x) ^ (p - 1) := by
          simp only [div_eq_mul_inv]; ring
  -- Hölder's inequality with p and q = p / (p - 1)
  set q : ℝ := p / (p - 1)
  have hqpos : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp [q]; field_simp; ring
  have hholder : ∫⁻ x, G x * (M x) ^ (p - 1) ≤
      (∫⁻ x, (G x) ^ p) ^ (1 / p) * (∫⁻ x, (M x) ^ p) ^ (1 / q) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hG_meas.aemeasurable
      (hM_meas.pow_const (p - 1)).aemeasurable
    have hpow : ∀ x, ((M x) ^ (p - 1)) ^ q = (M x) ^ p := fun x => by
      have hp1ne : p - 1 ≠ 0 := by linarith
      rw [← ENNReal.rpow_mul]; congr 1; dsimp [q]; field_simp
    simp_rw [hpow] at h
    exact h
  have hcomb : ∫⁻ x, (M x) ^ p ≤
      ENNReal.ofReal q * (∫⁻ x, (G x) ^ p) ^ (1 / p) * (∫⁻ x, (M x) ^ p) ^ (1 / q) := by
    calc ∫⁻ x, (M x) ^ p
        ≤ ENNReal.ofReal q * ∫⁻ x, G x * (M x) ^ (p - 1) := hstep3
      _ ≤ ENNReal.ofReal q * ((∫⁻ x, (G x) ^ p) ^ (1 / p) * (∫⁻ x, (M x) ^ p) ^ (1 / q)) := by gcongr
      _ = ENNReal.ofReal q * (∫⁻ x, (G x) ^ p) ^ (1 / p) * (∫⁻ x, (M x) ^ p) ^ (1 / q) := by
          rw [mul_assoc]
  set I := ∫⁻ x, (M x) ^ p
  by_cases hI0 : I = 0
  · change I ≤ _; rw [hI0]; exact bot_le
  · have hIp_eq : I = I ^ (1 / p) * I ^ (1 / q) := by
      rw [← ENNReal.rpow_add _ _ hI0 hMp_fin]
      simp only [one_div]
      rw [hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
    have hIq_ne0 : I ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hMp_fin).ne'
    have hIq_ne_top : I ^ (1 / q) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hMp_fin).ne
    have hcancel : I ^ (1 / p) ≤ ENNReal.ofReal q * (∫⁻ x, (G x) ^ p) ^ (1 / p) := by
      calc I ^ (1 / p)
          = (I ^ (1 / p) * I ^ (1 / q)) / I ^ (1 / q) := (ENNReal.mul_div_cancel_right hIq_ne0 hIq_ne_top).symm
        _ = I / I ^ (1 / q) := by rw [← hIp_eq]
        _ ≤ (ENNReal.ofReal q * (∫⁻ x, (G x) ^ p) ^ (1 / p) * I ^ (1 / q)) / I ^ (1 / q) :=
            ENNReal.div_le_div_right hcomb _
        _ = ENNReal.ofReal q * (∫⁻ x, (G x) ^ p) ^ (1 / p) :=
            ENNReal.mul_div_cancel_right hIq_ne0 hIq_ne_top
    have hraise := ENNReal.rpow_le_rpow hcancel (by linarith : 0 ≤ p)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul,
      one_div_mul_cancel (by linarith), ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hqpos.le (by linarith)] at hraise
    exact hraise

-- Full 1D L^p bound for Mpos on ANY measurable g : ℝ → ℝ≥0∞
lemma Mpos_Lp {g : ℝ → ℝ≥0∞} (hg : Measurable g) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, (Mpos g x) ^ p ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x, (g x) ^ p := by
  set gn : ℕ → ℝ → ℝ := fun n x =>
    if |x| ≤ (n : ℝ) + 1 then min (g x) (ENNReal.ofReal ((n : ℝ) + 1)) |>.toReal else 0
  have hgn_meas : ∀ n, Measurable (gn n) := fun n => by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact isClosed_le continuous_abs continuous_const |>.measurableSet
    · exact (hg.min measurable_const).ennreal_toReal
  have hgn_eq : ∀ n x, ENNReal.ofReal (gn n x) =
      if |x| ≤ (n : ℝ) + 1 then min (g x) (ENNReal.ofReal ((n : ℝ) + 1)) else 0 := by
    intro n x
    dsimp [gn]
    split_ifs
    · exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
    · exact ENNReal.ofReal_zero
  have hgn_mono : Monotone (fun n x => ENNReal.ofReal (gn n x)) := by
    intro m n hmn x
    change ENNReal.ofReal (gn m x) ≤ ENNReal.ofReal (gn n x)
    rw [hgn_eq, hgn_eq]
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    split_ifs with h1 h2 h2
    · exact min_le_min_left _ (ENNReal.ofReal_le_ofReal hmn')
    · exfalso; exact h2 (h1.trans hmn')
    · exact bot_le
    · exact le_rfl
  have hgn_iSup : ∀ x, ⨆ n, ENNReal.ofReal (gn n x) = g x := by
    intro x
    refine le_antisymm (iSup_le fun n => ?_) ?_
    · rw [hgn_eq]; split_ifs
      · exact min_le_left _ _
      · exact bot_le
    · by_cases htop : g x = ⊤
      · rw [htop]
        refine le_of_forall_lt fun c hc => ?_
        obtain ⟨n, hn⟩ := exists_nat_gt (max |x| c.toReal)
        refine lt_of_lt_of_le ?_ (le_iSup (fun n => ENNReal.ofReal (gn n x)) n)
        rw [hgn_eq]
        have hxle : |x| ≤ (n : ℝ) + 1 := by linarith [lt_of_le_of_lt (le_max_left _ _) hn]
        rw [if_pos hxle, htop, min_eq_right le_top]
        have hcle : c < ENNReal.ofReal ((n : ℝ) + 1) := by
          rw [← ENNReal.ofReal_toReal hc.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
            (by linarith [lt_of_le_of_lt (le_max_right _ _) hn])
        exact hcle
      · obtain ⟨n, hn⟩ := exists_nat_gt (max |x| (g x).toReal)
        refine le_trans ?_ (le_iSup (fun n => ENNReal.ofReal (gn n x)) n)
        rw [hgn_eq]
        have hxle : |x| ≤ (n : ℝ) + 1 := by linarith [lt_of_le_of_lt (le_max_left _ _) hn]
        rw [if_pos hxle, min_eq_left]
        rw [← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal (by linarith [lt_of_le_of_lt (le_max_right _ _) hn])
  have hM_iSup : ∀ x, Mpos g x = ⨆ n, Mpos (fun y => ENNReal.ofReal (gn n y)) x := by
    intro x
    dsimp [Mpos]
    have hswap : ∀ q : {q : ℚ // 0 < q},
        (ENNReal.ofReal (q.1 : ℝ))⁻¹ * ∫⁻ y in Ioo x (x + (q.1 : ℝ)), g y =
          ⨆ n, (ENNReal.ofReal (q.1 : ℝ))⁻¹ * ∫⁻ y in Ioo x (x + (q.1 : ℝ)), ENNReal.ofReal (gn n y) := by
      intro q
      have hmeas_gn : ∀ n, Measurable (fun y => ENNReal.ofReal (gn n y)) := fun n =>
        ENNReal.measurable_ofReal.comp (hgn_meas n)
      have hli : ∫⁻ y in Ioo x (x + (q.1 : ℝ)), g y =
          ⨆ n, ∫⁻ y in Ioo x (x + (q.1 : ℝ)), ENNReal.ofReal (gn n y) := by
        have hcongr : ∫⁻ y in Ioo x (x + (q.1 : ℝ)), g y =
            ∫⁻ y in Ioo x (x + (q.1 : ℝ)), ⨆ n, ENNReal.ofReal (gn n y) := by
          congr 1; ext y; exact (hgn_iSup y).symm
        rw [hcongr, lintegral_iSup hmeas_gn hgn_mono]
      rw [hli, ENNReal.mul_iSup]
    simp_rw [hswap]
    exact iSup_comm
  have hM_mono : Monotone (fun n x => (Mpos (fun y => ENNReal.ofReal (gn n y)) x) ^ p) := by
    intro m n hmn x
    exact ENNReal.rpow_le_rpow (Mpos_mono (fun y => hgn_mono hmn y) x) (by linarith)
  have hMp_iSup : ∀ x, (Mpos g x) ^ p = ⨆ n, (Mpos (fun y => ENNReal.ofReal (gn n y)) x) ^ p := by
    intro x
    rw [hM_iSup x]
    exact (ENNReal.orderIsoRpow p (by linarith)).map_iSup _
  have hmeas_Mn : ∀ n, Measurable (fun x => (Mpos (fun y => ENNReal.ofReal (gn n y)) x) ^ p) :=
    fun n => (measurable_Mpos (ENNReal.measurable_ofReal.comp (hgn_meas n))).pow_const p
  have hli_M : ∫⁻ x, (Mpos g x) ^ p =
      ⨆ n, ∫⁻ x, (Mpos (fun y => ENNReal.ofReal (gn n y)) x) ^ p := by
    have hcongr : ∫⁻ x, (Mpos g x) ^ p =
        ∫⁻ x, ⨆ n, (Mpos (fun y => ENNReal.ofReal (gn n y)) x) ^ p := by
      congr 1; ext x; exact hMp_iSup x
    rw [hcongr, lintegral_iSup hmeas_Mn hM_mono]
  rw [hli_M]
  refine iSup_le fun n => ?_
  have hbd := Mpos_Lp_bounded_compact (hgn_meas n) (C := (n : ℝ) + 1) (K := (n : ℝ) + 1)
    (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun x => by dsimp [gn]; split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl)
    (fun x => by
      dsimp [gn]; split_ifs
      · calc (min (g x) (ENNReal.ofReal ((n : ℝ) + 1))).toReal
            ≤ (ENNReal.ofReal ((n : ℝ) + 1)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
          _ = (n : ℝ) + 1 := ENNReal.toReal_ofReal (by positivity)
      · positivity)
    (fun x hx => by dsimp [gn]; rw [if_neg (not_le.mpr hx)]) hp
  refine hbd.trans ?_
  gcongr with x
  exact hgn_iSup x ▸ le_iSup (fun m => ENNReal.ofReal (gn m x)) n

lemma Mneg_Lp {g : ℝ → ℝ≥0∞} (hg : Measurable g) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, (Mneg g x) ^ p ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x, (g x) ^ p := by
  have h1 : ∫⁻ x, (Mneg g x) ^ p = ∫⁻ x, (Mpos (fun y => g (-y)) x) ^ p := by
    exact (Measure.measurePreserving_neg volume).lintegral_comp_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun x => (Mpos (fun y => g (-y)) x) ^ p)
  have h2 : ∫⁻ x, (g (-x)) ^ p = ∫⁻ x, (g x) ^ p := by
    exact (Measure.measurePreserving_neg volume).lintegral_comp_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun x => (g x) ^ p)
  rw [h1, ← h2]
  exact Mpos_Lp (hg.comp measurable_neg) hp

lemma M1D_Lp {g : ℝ → ℝ≥0∞} (hg : Measurable g) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, (M1D g x) ^ p ≤ ENNReal.ofReal (2 * (p / (p - 1)) ^ p) * ∫⁻ x, (g x) ^ p := by
  have hle : ∀ x, (M1D g x) ^ p ≤ (Mpos g x) ^ p + (Mneg g x) ^ p := by
    intro x
    dsimp [M1D]
    rcases le_total (Mpos g x) (Mneg g x) with h | h
    · rw [max_eq_right h]; exact le_add_left le_rfl
    · rw [max_eq_left h]; exact le_add_right le_rfl
  calc ∫⁻ x, (M1D g x) ^ p
      ≤ ∫⁻ x, ((Mpos g x) ^ p + (Mneg g x) ^ p) := lintegral_mono hle
    _ = (∫⁻ x, (Mpos g x) ^ p) + (∫⁻ x, (Mneg g x) ^ p) :=
        lintegral_add_left ((measurable_Mpos hg).pow_const p) _
    _ ≤ ENNReal.ofReal ((p / (p - 1)) ^ p) * (∫⁻ x, (g x) ^ p) +
          ENNReal.ofReal ((p / (p - 1)) ^ p) * (∫⁻ x, (g x) ^ p) :=
        add_le_add (Mpos_Lp hg hp) (Mneg_Lp hg hp)
    _ = ENNReal.ofReal (2 * (p / (p - 1)) ^ p) * ∫⁻ x, (g x) ^ p := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring

-- 2D Strong Maximal Operator via iterated 1D maximal operators
noncomputable def M2 (f : ℝ × ℝ → ℝ≥0∞) (z : ℝ × ℝ) : ℝ≥0∞ :=
  M1D (fun y => f (z.1, y)) z.2

noncomputable def MS (f : ℝ × ℝ → ℝ≥0∞) (z : ℝ × ℝ) : ℝ≥0∞ :=
  M1D (fun x => M2 f (x, z.2)) z.1

lemma measurable_M2 {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable (M2 f) := by
  have hpos : Measurable (fun z : ℝ × ℝ => Mpos (fun y => f (z.1, y)) z.2) := by
    refine Measurable.iSup fun q => Measurable.const_mul ?_ _
    have h1 : ∀ z : ℝ × ℝ, ∫⁻ y in Ioo z.2 (z.2 + (q.1 : ℝ)), f (z.1, y) =
        ∫⁻ y, (fun p : (ℝ × ℝ) × ℝ => if p.1.2 < p.2 ∧ p.2 < p.1.2 + (q.1 : ℝ) then f (p.1.1, p.2) else 0) (z, y) := by
      intro z; rw [← lintegral_indicator measurableSet_Ioo]; congr 1; ext y; simp [indicator, mem_Ioo]
    simp_rw [h1]
    have hmeas : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        if p.1.2 < p.2 ∧ p.2 < p.1.2 + (q.1 : ℝ) then f (p.1.1, p.2) else 0) := by
      refine Measurable.ite ?_ (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_const
      exact (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd ((measurable_snd.comp measurable_fst).add measurable_const))
    exact hmeas.lintegral_prod_right'
  have hneg : Measurable (fun z : ℝ × ℝ => Mneg (fun y => f (z.1, y)) z.2) := by
    refine Measurable.iSup fun q => Measurable.const_mul ?_ _
    have h1 : ∀ z : ℝ × ℝ, ∫⁻ y in Ioo (-z.2) (-z.2 + (q.1 : ℝ)), f (z.1, -y) =
        ∫⁻ y, (fun p : (ℝ × ℝ) × ℝ => if -p.1.2 < p.2 ∧ p.2 < -p.1.2 + (q.1 : ℝ) then f (p.1.1, -p.2) else 0) (z, y) := by
      intro z; rw [← lintegral_indicator measurableSet_Ioo]; congr 1; ext y; simp [indicator, mem_Ioo]
    simp_rw [h1]
    have hmeas : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        if -p.1.2 < p.2 ∧ p.2 < -p.1.2 + (q.1 : ℝ) then f (p.1.1, -p.2) else 0) := by
      refine Measurable.ite ?_ (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd.neg)) measurable_const
      exact (measurableSet_lt (measurable_snd.comp measurable_fst).neg measurable_snd).inter
        (measurableSet_lt measurable_snd ((measurable_snd.comp measurable_fst).neg.add measurable_const))
    exact hmeas.lintegral_prod_right'
  exact hpos.max hneg

lemma measurable_MS {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable (MS f) := by
  have hM2 := measurable_M2 hf
  have hswap : MS f = fun z : ℝ × ℝ => M2 (fun p => M2 f p.swap) z.swap := by
    ext ⟨x, y⟩; rfl
  rw [hswap]
  exact (measurable_M2 (hM2.comp measurable_swap)).comp measurable_swap

lemma MS_Lp {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 1 < p) :
    ∫⁻ z, (MS f z) ^ p ≤ ENNReal.ofReal ((2 * (p / (p - 1)) ^ p) ^ 2) * ∫⁻ z, (f z) ^ p := by
  set C := 2 * (p / (p - 1)) ^ p
  have hC : 0 ≤ C := by positivity
  have hM2_meas : Measurable (M2 f) := measurable_M2 hf
  have hMS_meas : Measurable (MS f) := measurable_MS hf
  have h1 : ∫⁻ z, (M2 f z) ^ p ≤ ENNReal.ofReal C * ∫⁻ z, (f z) ^ p := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (hM2_meas.pow_const p).aemeasurable,
      lintegral_prod _ (hf.pow_const p).aemeasurable, ← lintegral_const_mul _ (by
        exact (hf.pow_const p).lintegral_prod_right')]
    refine lintegral_mono fun x => ?_
    exact M1D_Lp (hf.comp (measurable_const.prodMk measurable_id)) hp
  have h2 : ∫⁻ z, (MS f z) ^ p ≤ ENNReal.ofReal C * ∫⁻ z, (M2 f z) ^ p := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ (hMS_meas.pow_const p).aemeasurable,
      lintegral_prod_symm _ (hM2_meas.pow_const p).aemeasurable, ← lintegral_const_mul _ (by
        exact ((hM2_meas.pow_const p).comp measurable_swap).lintegral_prod_right')]
    refine lintegral_mono fun y => ?_
    exact M1D_Lp (hM2_meas.comp (measurable_id.prodMk measurable_const)) hp
  calc ∫⁻ z, (MS f z) ^ p
      ≤ ENNReal.ofReal C * ∫⁻ z, (M2 f z) ^ p := h2
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C * ∫⁻ z, (f z) ^ p) := by gcongr
    _ = ENNReal.ofReal (C ^ 2) * ∫⁻ z, (f z) ^ p := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC, sq]

lemma lintegral_rect_le_MS {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f)
    {u₁ v₁ u₂ v₂ x y : ℝ} (h1 : u₁ < v₁) (h2 : u₂ < v₂)
    (hx1 : u₁ ≤ x) (hx2 : x ≤ v₁) (hy1 : u₂ ≤ y) (hy2 : y ≤ v₂) :
    ∫⁻ z in Icc u₁ v₁ ×ˢ Icc u₂ v₂, f z ≤
      ENNReal.ofReal ((v₁ - u₁) * (v₂ - u₂)) * MS f (x, y) := by
  have hset : MeasurableSet (Icc u₁ v₁ ×ˢ Icc u₂ v₂) := measurableSet_Icc.prod measurableSet_Icc
  rw [← lintegral_indicator hset, Measure.volume_eq_prod, lintegral_prod _ (hf.indicator hset).aemeasurable]
  have hinner : ∀ s : ℝ, ∫⁻ t, (Icc u₁ v₁ ×ˢ Icc u₂ v₂).indicator f (s, t) =
      (Icc u₁ v₁).indicator (fun s => ∫⁻ t in Icc u₂ v₂, f (s, t)) s := by
    intro s
    by_cases hs : s ∈ Icc u₁ v₁
    · rw [indicator_of_mem hs, ← lintegral_indicator measurableSet_Icc]
      congr 1; ext t
      by_cases ht : t ∈ Icc u₂ v₂
      · rw [indicator_of_mem (mem_prod.mpr ⟨hs, ht⟩), indicator_of_mem ht]
      · rw [indicator_of_notMem (fun h => ht h.2), indicator_of_notMem ht]
    · rw [indicator_of_notMem hs]
      have h0 : ∀ t, (Icc u₁ v₁ ×ˢ Icc u₂ v₂).indicator f (s, t) = 0 := fun t =>
        indicator_of_notMem (fun h => hs h.1) f
      simp_rw [h0]; simp
  simp_rw [hinner, lintegral_indicator measurableSet_Icc]
  calc ∫⁻ s in Icc u₁ v₁, ∫⁻ t in Icc u₂ v₂, f (s, t)
      ≤ ∫⁻ s in Icc u₁ v₁, ENNReal.ofReal (v₂ - u₂) * M2 f (s, y) :=
        setLIntegral_mono' measurableSet_Icc fun s _ =>
          lintegral_Icc_le_M1D (fun t => f (s, t)) h2 hy1 hy2
    _ = ENNReal.ofReal (v₂ - u₂) * ∫⁻ s in Icc u₁ v₁, M2 f (s, y) :=
        lintegral_const_mul _ ((measurable_M2 hf).comp (measurable_id.prodMk measurable_const))
    _ ≤ ENNReal.ofReal (v₂ - u₂) * (ENNReal.ofReal (v₁ - u₁) * MS f (x, y)) := by
        gcongr; exact lintegral_Icc_le_M1D (fun s => M2 f (s, y)) h1 hx1 hx2
    _ = ENNReal.ofReal ((v₁ - u₁) * (v₂ - u₂)) * MS f (x, y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith), mul_comm (v₂ - u₂)]

lemma isBounded_rect (c : ℂ) (u : Circle) {a b : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    Bornology.IsBounded (rect c u a b) := by
  rw [Metric.isBounded_iff]
  refine ⟨2 * (a + b), fun z₁ hz₁ z₂ hz₂ => ?_⟩
  have hu : ‖(starRingEnd ℂ) (u : ℂ)‖ = 1 := by rw [RCLike.norm_conj, Circle.norm_coe]
  have hdist : dist z₁ z₂ = ‖(z₁ - z₂) * (starRingEnd ℂ) (u : ℂ)‖ := by
    rw [dist_eq_norm, norm_mul, hu, mul_one]
  rw [hdist]
  have hsub : (z₁ - z₂) * (starRingEnd ℂ) (u : ℂ) =
      (z₁ - c) * (starRingEnd ℂ) (u : ℂ) - (z₂ - c) * (starRingEnd ℂ) (u : ℂ) := by ring
  rw [hsub]
  calc ‖(z₁ - c) * (starRingEnd ℂ) (u : ℂ) - (z₂ - c) * (starRingEnd ℂ) (u : ℂ)‖
      ≤ |((z₁ - c) * (starRingEnd ℂ) (u : ℂ) - (z₂ - c) * (starRingEnd ℂ) (u : ℂ)).re| +
        |((z₁ - c) * (starRingEnd ℂ) (u : ℂ) - (z₂ - c) * (starRingEnd ℂ) (u : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (a + a) + (b + b) := by
        rw [Complex.sub_re, Complex.sub_im]
        exact add_le_add ((abs_sub _ _).trans (add_le_add hz₁.1 hz₂.1))
          ((abs_sub _ _).trans (add_le_add hz₁.2 hz₂.2))
    _ = 2 * (a + b) := by ring

lemma rect_volume_one (c : ℂ) {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    volume (rect c 1 a b) = ENNReal.ofReal (4 * a * b) := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Icc (c.re - a) (c.re + a) ×ˢ Icc (c.im - b) (c.im + b)) =
      rect c 1 a b := by
    ext z
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, mem_Icc, rect,
      mem_ofPred_eq, Circle.coe_one, map_one, mul_one, Complex.sub_re, Complex.sub_im, abs_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

-- Jessen-Marcinkiewicz-Zygmund Strong Differentiation Theorem in ℝ² for 1 < p < ∞
theorem diff_one {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) : Diff p {1} := by
  set pr : ℝ := p.toReal
  have hpr : 1 < pr := by
    have h1 : (1 : ℝ≥0∞).toReal < p.toReal := ENNReal.toReal_strict_mono hptop hp1
    simpa [pr] using h1
  have hp_eq : p = ENNReal.ofReal pr := (ENNReal.ofReal_toReal hptop).symm
  intro f hf
  -- Show for every n : ℕ, the bad set where limsup ≥ 1/(n+1) has measure 0
  have hbad : ∀ ε : ℝ, 0 < ε →
      volume {x : ℂ | ¬ ∃ δ > 0, ∀ c : ℂ, ∀ a b : ℝ,
        0 < a → 0 < b → x ∈ rect c 1 a b → Metric.diam (rect c 1 a b) ≤ δ →
        |(⨍ z in rect c 1 a b, f z) - f x| < ε} = 0 := by
    intro ε hε
    set B := {x : ℂ | ¬ ∃ δ > 0, ∀ c : ℂ, ∀ a b : ℝ,
        0 < a → 0 < b → x ∈ rect c 1 a b → Metric.diam (rect c 1 a b) ≤ δ →
        |(⨍ z in rect c 1 a b, f z) - f x| < ε}
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_) bot_le
    rw [zero_add]
    set C0 : ℝ := (2 * (pr / (pr - 1)) ^ pr) ^ 2
    have hC0 : 0 < C0 := by positivity
    have hηpos : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
    set A : ℝ := (C0 + 1) * (3 / ε) ^ pr
    have hA : 0 < A := by positivity
    set δr : ℝ := ((η : ℝ) / A) ^ (1 / pr)
    have hδr0 : 0 < δr := by positivity
    have hδr_le : ENNReal.ofReal ((C0 + 1) * (3 / ε) ^ pr * δr ^ pr) ≤ (η : ℝ≥0∞) := by
      dsimp [δr, A]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one,
        mul_div_cancel₀ _ hA.ne', ENNReal.ofReal_coe_nnreal]
    obtain ⟨g, _, hgeLp, hgc_cont, hg_lp⟩ :=
      hf.exists_hasCompactSupport_eLpNorm_sub_le hptop (ENNReal.ofReal_pos.mpr hδr0).ne'
    -- Let h := f - g; replace by a measurable version h' =ᵐ f - g
    have hh_lp : MemLp (f - g) p volume := hf.sub hg_lp
    set h' : ℂ → ℝ := hh_lp.1.mk (f - g)
    have hh'_meas : Measurable h' := hh_lp.1.measurable_mk
    have hh'_ae : f - g =ᵐ[volume] h' := hh_lp.1.ae_eq_mk
    set H : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal |h' (Complex.measurableEquivRealProd.symm z)|
    have hH_meas : Measurable H :=
      ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hh'_meas).comp
        Complex.measurableEquivRealProd.symm.measurable)
    -- L^p norm of H equals eLpNorm (f - g) p volume ^ pr
    have hH_lp : ∫⁻ z, (H z) ^ pr ≤ ENNReal.ofReal (δr ^ pr) := by
      have h1 : ∫⁻ z, (H z) ^ pr = ∫⁻ x : ℂ, (ENNReal.ofReal |h' x|) ^ pr := by
        exact Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
          Complex.measurableEquivRealProd.symm.measurableEmbedding (fun x => (ENNReal.ofReal |h' x|) ^ pr)
      rw [h1]
      have h2 : ∫⁻ x : ℂ, (ENNReal.ofReal |h' x|) ^ pr = ∫⁻ x : ℂ, (‖(f - g) x‖ₑ) ^ pr := by
        refine lintegral_congr_ae ?_
        filter_upwards [hh'_ae] with x hx
        rw [← hx, Real.enorm_eq_ofReal_abs]
      rw [h2]
      have heLp_eq : eLpNorm (f - g) p volume = (∫⁻ x : ℂ, (‖(f - g) x‖ₑ) ^ pr) ^ (1 / pr) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans hp1).ne' hptop]
      have hle' := ENNReal.rpow_le_rpow hgeLp (by linarith : 0 ≤ pr)
      rw [heLp_eq, ← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one] at hle'
      rw [← ENNReal.ofReal_rpow_of_nonneg hδr0.le (by linarith)]
      exact hle'
    -- Any x ∈ B with (f - g) x = h' x must have MS H x ≥ ε/3 or |h' x| ≥ ε/3
    set S1 : Set ℂ := {x : ℂ | ENNReal.ofReal (ε / 3) ≤ MS H (Complex.measurableEquivRealProd x)}
    set S2 : Set ℂ := {x : ℂ | ENNReal.ofReal (ε / 3) ≤ ENNReal.ofReal |h' x|}
    set N0 : Set ℂ := {x : ℂ | (f - g) x ≠ h' x}
    have hN0 : volume N0 = 0 := hh'_ae
    have hBsub : B ⊆ S1 ∪ S2 ∪ N0 := by
      intro x hxB
      by_cases hxN : x ∈ N0
      · exact Or.inr hxN
      · left
        by_contra hnot
        simp only [mem_union, not_or, S1, S2, mem_ofPred_eq, not_le] at hnot
        obtain ⟨hMS_lt, hh_lt⟩ := hnot
        -- Continuity of g at x gives δ > 0
        obtain ⟨δ, hδ, hgδ⟩ := Metric.continuous_iff.mp hgc_cont x (ε / 3) (by linarith)
        apply hxB
        refine ⟨δ / 2, half_pos hδ, fun c a b ha hb hxR hdiam => ?_⟩
        -- Bound |⨍_R f - f x| ≤ |⨍_R (f - g)| + |⨍_R g - g x| + |(f - g) x|
        have hRvol : volume (rect c 1 a b) = ENNReal.ofReal (4 * a * b) := rect_volume_one c ha.le hb.le
        have : IsFiniteMeasure (volume.restrict (rect c 1 a b)) :=
          ⟨by rw [Measure.restrict_apply_univ, hRvol]; exact ENNReal.ofReal_lt_top⟩
        have hf_int : IntegrableOn f (rect c 1 a b) volume := (hf.restrict (rect c 1 a b)).integrable hp1.le
        have hg_int : IntegrableOn g (rect c 1 a b) volume := (hg_lp.restrict (rect c 1 a b)).integrable hp1.le
        have hfg_avg : (⨍ z in rect c 1 a b, f z) - f x =
            (⨍ z in rect c 1 a b, (f - g) z) + ((⨍ z in rect c 1 a b, g z) - g x) - (f - g) x := by
          have hlin : (⨍ z in rect c 1 a b, f z) - (⨍ z in rect c 1 a b, g z) =
              ⨍ z in rect c 1 a b, (f - g) z := by
            simp only [setAverage_eq, Pi.sub_apply]
            rw [← smul_sub, integral_sub hf_int hg_int]
          simp only [Pi.sub_apply] at hlin ⊢
          linarith
        rw [hfg_avg]
        -- 1. |(f - g) x| < ε / 3
        have hterm3 : |(f - g) x| < ε / 3 := by
          have hxeq : (f - g) x = h' x := not_not.mp hxN
          rw [hxeq]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hh_lt
        -- 2. |(⨍_R g) - g x| ≤ ε / 3
        have hRpos : 0 < (volume (rect c 1 a b)).toReal := by
          rw [hRvol, ENNReal.toReal_ofReal (by positivity)]; positivity
        have hterm2 : |(⨍ z in rect c 1 a b, g z) - g x| ≤ ε / 3 := by
          have hconst : ⨍ _z in rect c 1 a b, g x = g x := by
            rw [setAverage_eq, setIntegral_const, smul_smul, measureReal_def,
              inv_mul_cancel₀ hRpos.ne', one_smul]
          rw [← hconst, setAverage_eq, setAverage_eq, ← smul_sub,
            ← integral_sub hg_int (integrableOn_const (by rw [hRvol]; exact ENNReal.ofReal_ne_top)),
            smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr (by rw [measureReal_def]; exact hRpos))]
          have hbdd_R : Bornology.IsBounded (rect c 1 a b) := isBounded_rect c 1 ha.le hb.le
          have hle_int : |∫ z in rect c 1 a b, (g z - g x)| ≤ (ε / 3) * (volume (rect c 1 a b)).toReal := by
            calc |∫ z in rect c 1 a b, (g z - g x)|
                ≤ ∫ z in rect c 1 a b, |g z - g x| := abs_integral_le_integral_abs
              _ ≤ ∫ _z in rect c 1 a b, (ε / 3) := by
                  refine setIntegral_mono_on (hg_int.sub (integrableOn_const (by rw [hRvol]; exact ENNReal.ofReal_ne_top))).abs
                    (integrableOn_const (by rw [hRvol]; exact ENNReal.ofReal_ne_top))
                    (by
                      have h1 : Continuous (fun z : ℂ => |((z - c) * (starRingEnd ℂ) (1 : ℂ)).re|) := by fun_prop
                      have h2 : Continuous (fun z : ℂ => |((z - c) * (starRingEnd ℂ) (1 : ℂ)).im|) := by fun_prop
                      exact ((isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)).measurableSet)
                    fun z hz => ?_
                  have hdz : dist z x < δ := lt_of_le_of_lt ((Metric.dist_le_diam_of_mem hbdd_R hz hxR).trans hdiam) (half_lt_self hδ)
                  exact (hgδ z hdz).le
              _ = (ε / 3) * (volume (rect c 1 a b)).toReal := by
                  rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
          rw [measureReal_def, inv_mul_eq_div, div_le_iff₀ hRpos]
          exact hle_int
        -- 3. |⨍_R (f - g)| < ε / 3
        have hterm1 : |⨍ z in rect c 1 a b, (f - g) z| < ε / 3 := by
          have hfg_eq_h' : ∫ z in rect c 1 a b, (f - g) z = ∫ z in rect c 1 a b, h' z :=
            setIntegral_congr_ae (by
              have h1 : Continuous (fun z : ℂ => |((z - c) * (starRingEnd ℂ) (1 : ℂ)).re|) := by fun_prop
              have h2 : Continuous (fun z : ℂ => |((z - c) * (starRingEnd ℂ) (1 : ℂ)).im|) := by fun_prop
              exact ((isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)).measurableSet)
              (hh'_ae.mono fun _ h _ => h)
          rw [setAverage_eq, hfg_eq_h', smul_eq_mul, abs_mul,
            abs_of_pos (inv_pos.mpr (by rw [measureReal_def]; exact hRpos)),
            measureReal_def, inv_mul_eq_div, div_lt_iff₀ hRpos]
          have hlint : ENNReal.ofReal |∫ z in rect c 1 a b, h' z| ≤
              ENNReal.ofReal (4 * a * b) * MS H (Complex.measurableEquivRealProd x) := by
            have h1 : ENNReal.ofReal |∫ z in rect c 1 a b, h' z| ≤
                ∫⁻ z in rect c 1 a b, ENNReal.ofReal |h' z| := by
              have habs : |∫ z in rect c 1 a b, h' z| ≤ ∫ z in rect c 1 a b, |h' z| :=
                abs_integral_le_integral_abs
              have hh'_int : IntegrableOn h' (rect c 1 a b) volume :=
                (hf_int.sub hg_int).congr_fun_ae (ae_restrict_of_ae hh'_ae)
              calc ENNReal.ofReal |∫ z in rect c 1 a b, h' z|
                  ≤ ENNReal.ofReal (∫ z in rect c 1 a b, |h' z|) := ENNReal.ofReal_le_ofReal habs
                _ = ∫⁻ z in rect c 1 a b, ENNReal.ofReal |h' z| :=
                    ofReal_integral_eq_lintegral_ofReal hh'_int.abs (Eventually.of_forall fun _ => abs_nonneg _)
            have hpre : Complex.measurableEquivRealProd ⁻¹'
                (Icc (c.re - a) (c.re + a) ×ˢ Icc (c.im - b) (c.im + b)) = rect c 1 a b := by
              ext z
              simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, mem_Icc,
                rect, mem_ofPred_eq, Circle.coe_one, map_one, mul_one, Complex.sub_re,
                Complex.sub_im, abs_le]
              constructor
              · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
              · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
            have hchange : ∫⁻ z in rect c 1 a b, ENNReal.ofReal |h' z| =
                ∫⁻ p in Icc (c.re - a) (c.re + a) ×ˢ Icc (c.im - b) (c.im + b), H p := by
              rw [← hpre]
              exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
                Complex.measurableEquivRealProd.measurableEmbedding H _
            rw [hchange] at h1
            have hx_box : x.re ∈ Icc (c.re - a) (c.re + a) ∧ x.im ∈ Icc (c.im - b) (c.im + b) := by
              simp only [rect, mem_ofPred_eq, Circle.coe_one, map_one, mul_one, Complex.sub_re,
                Complex.sub_im, abs_le] at hxR
              exact ⟨⟨by linarith [hxR.1.1], by linarith [hxR.1.2]⟩,
                ⟨by linarith [hxR.2.1], by linarith [hxR.2.2]⟩⟩
            have hms := lintegral_rect_le_MS hH_meas (by linarith : c.re - a < c.re + a)
              (by linarith : c.im - b < c.im + b) hx_box.1.1 hx_box.1.2 hx_box.2.1 hx_box.2.2
            have harea : (c.re + a - (c.re - a)) * (c.im + b - (c.im - b)) = 4 * a * b := by ring
            rw [harea] at hms
            exact h1.trans hms
          have hlt_enn : ENNReal.ofReal |∫ z in rect c 1 a b, h' z| <
              ENNReal.ofReal (4 * a * b) * ENNReal.ofReal (ε / 3) := by
            have hmul_lt : ENNReal.ofReal (4 * a * b) * MS H (Complex.measurableEquivRealProd x) <
                ENNReal.ofReal (4 * a * b) * ENNReal.ofReal (ε / 3) := by
              rw [mul_comm (ENNReal.ofReal (4 * a * b)), mul_comm (ENNReal.ofReal (4 * a * b))]
              exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top hMS_lt
            exact lt_of_le_of_lt hlint hmul_lt
          rw [← ENNReal.ofReal_mul (by positivity)] at hlt_enn
          have hlt_r := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt_enn
          rw [hRvol, ENNReal.toReal_ofReal (by positivity)]
          linarith
        have htri : |(⨍ z in rect c 1 a b, (f - g) z) + ((⨍ z in rect c 1 a b, g z) - g x) - (f - g) x| ≤
            |⨍ z in rect c 1 a b, (f - g) z| + |(⨍ z in rect c 1 a b, g z) - g x| + |(f - g) x| := by
          calc _ ≤ |(⨍ z in rect c 1 a b, (f - g) z) + ((⨍ z in rect c 1 a b, g z) - g x)| + |(f - g) x| :=
                abs_sub _ _
            _ ≤ |⨍ z in rect c 1 a b, (f - g) z| + |(⨍ z in rect c 1 a b, g z) - g x| + |(f - g) x| := by
                gcongr; exact abs_add_le _ _
        linarith
    -- Markov inequality on S1 and S2
    have hS1 : volume S1 ≤ ENNReal.ofReal (C0 * (3 / ε) ^ pr * δr ^ pr) := by
      have hpre : S1 = Complex.measurableEquivRealProd ⁻¹' {z | ENNReal.ofReal (ε / 3) ≤ MS H z} := rfl
      rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_le measurable_const (measurable_MS hH_meas)).nullMeasurableSet]
      have hmk := mul_meas_ge_le_lintegral₀ (μ := volume)
        ((measurable_MS hH_meas).pow_const pr).aemeasurable
        ((ENNReal.ofReal (ε / 3)) ^ pr)
      have hset_eq : {z | ENNReal.ofReal (ε / 3) ≤ MS H z} =
          {z | (ENNReal.ofReal (ε / 3)) ^ pr ≤ (MS H z) ^ pr} := by
        ext z; simp only [mem_ofPred_eq]
        exact (ENNReal.rpow_le_rpow_iff (by linarith : 0 < pr)).symm
      rw [hset_eq]
      have hεp_pos : (ENNReal.ofReal (ε / 3)) ^ pr ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
      have hεp_top : (ENNReal.ofReal (ε / 3)) ^ pr ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top).ne
      calc volume {z | (ENNReal.ofReal (ε / 3)) ^ pr ≤ (MS H z) ^ pr}
          ≤ (∫⁻ z, (MS H z) ^ pr) / (ENNReal.ofReal (ε / 3)) ^ pr := by
            rw [ENNReal.le_div_iff_mul_le (Or.inl hεp_pos) (Or.inl hεp_top), mul_comm]; exact hmk
        _ ≤ (ENNReal.ofReal C0 * ENNReal.ofReal (δr ^ pr)) / (ENNReal.ofReal (ε / 3)) ^ pr := by
            refine ENNReal.div_le_div_right ((MS_Lp hH_meas hpr).trans ?_) _
            gcongr
        _ = ENNReal.ofReal (C0 * (3 / ε) ^ pr * δr ^ pr) := by
            have hεr : (ENNReal.ofReal (ε / 3)) ^ pr = ENNReal.ofReal ((ε / 3) ^ pr) :=
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)
            rw [hεr, ← ENNReal.ofReal_mul hC0.le, ← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1; rw [Real.div_rpow (by positivity) (by norm_num), Real.div_rpow (by norm_num) (by positivity)]
            field_simp
    have hS2 : volume S2 ≤ ENNReal.ofReal ((3 / ε) ^ pr * δr ^ pr) := by
      have hmk := mul_meas_ge_le_lintegral₀ (μ := volume)
        ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hh'_meas)).pow_const pr).aemeasurable
        ((ENNReal.ofReal (ε / 3)) ^ pr)
      have hset_eq : S2 = {x | (ENNReal.ofReal (ε / 3)) ^ pr ≤ (ENNReal.ofReal |h' x|) ^ pr} := by
        ext x; simp only [S2, mem_ofPred_eq]
        exact (ENNReal.rpow_le_rpow_iff (by linarith : 0 < pr)).symm
      rw [hset_eq]
      have hεp_pos : (ENNReal.ofReal (ε / 3)) ^ pr ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
      have hεp_top : (ENNReal.ofReal (ε / 3)) ^ pr ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top).ne
      have hlp_C : ∫⁻ x : ℂ, (ENNReal.ofReal |h' x|) ^ pr ≤ ENNReal.ofReal (δr ^ pr) := by
        have h1 : ∫⁻ z, (H z) ^ pr = ∫⁻ x : ℂ, (ENNReal.ofReal |h' x|) ^ pr :=
          Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
            Complex.measurableEquivRealProd.symm.measurableEmbedding (fun x => (ENNReal.ofReal |h' x|) ^ pr)
        rw [← h1]; exact hH_lp
      calc volume {x | (ENNReal.ofReal (ε / 3)) ^ pr ≤ (ENNReal.ofReal |h' x|) ^ pr}
          ≤ (∫⁻ x, (ENNReal.ofReal |h' x|) ^ pr) / (ENNReal.ofReal (ε / 3)) ^ pr := by
            rw [ENNReal.le_div_iff_mul_le (Or.inl hεp_pos) (Or.inl hεp_top), mul_comm]; exact hmk
        _ ≤ ENNReal.ofReal (δr ^ pr) / (ENNReal.ofReal (ε / 3)) ^ pr :=
            ENNReal.div_le_div_right hlp_C _
        _ = ENNReal.ofReal ((3 / ε) ^ pr * δr ^ pr) := by
            have hεr : (ENNReal.ofReal (ε / 3)) ^ pr = ENNReal.ofReal ((ε / 3) ^ pr) :=
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)
            rw [hεr, ← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1; rw [Real.div_rpow (by positivity) (by norm_num), Real.div_rpow (by norm_num) (by positivity)]
            field_simp
    calc volume B ≤ volume (S1 ∪ S2 ∪ N0) := measure_mono hBsub
      _ ≤ volume (S1 ∪ S2) + volume N0 := measure_union_le _ _
      _ ≤ volume S1 + volume S2 + volume N0 := by gcongr; exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (C0 * (3 / ε) ^ pr * δr ^ pr) + ENNReal.ofReal ((3 / ε) ^ pr * δr ^ pr) + 0 := by
          rw [hN0]; gcongr
      _ = ENNReal.ofReal ((C0 + 1) * (3 / ε) ^ pr * δr ^ pr) := by
          rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ ≤ (η : ℝ≥0∞) := hδr_le
  -- Take countable intersection over ε = 1 / (n + 1)
  have hall : ∀ᵐ x : ℂ, ∀ n : ℕ, ∃ δ > 0, ∀ c : ℂ, ∀ a b : ℝ,
      0 < a → 0 < b → x ∈ rect c 1 a b → Metric.diam (rect c 1 a b) ≤ δ →
      |(⨍ z in rect c 1 a b, f z) - f x| < 1 / ((n : ℝ) + 1) :=
    ae_all_iff.mpr fun n => by
      rw [ae_iff]; exact hbad (1 / ((n : ℝ) + 1)) (by positivity)
  filter_upwards [hall] with x hx ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨δ, hδ, hprop⟩ := hx n
  refine ⟨δ, hδ, ?_⟩
  rintro u hu c a b ha hb hxR hdiam
  rw [mem_singleton_iff] at hu
  subst hu
  exact (hprop c a b ha hb hxR hdiam).trans hn


-- Basic geometry of rect
lemma rect_diam_le (c : ℂ) (u : Circle) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Metric.diam (rect c u a b) ≤ 2 * (a + b) := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun z₁ hz₁ z₂ hz₂ => ?_
  have hu : ‖(starRingEnd ℂ) (u : ℂ)‖ = 1 := by rw [RCLike.norm_conj, Circle.norm_coe]
  have hdist : dist z₁ z₂ = ‖(z₁ - z₂) * (starRingEnd ℂ) (u : ℂ)‖ := by
    rw [dist_eq_norm, norm_mul, hu, mul_one]
  rw [hdist]
  have hsub : (z₁ - z₂) * (starRingEnd ℂ) (u : ℂ) =
      (z₁ - c) * (starRingEnd ℂ) (u : ℂ) - (z₂ - c) * (starRingEnd ℂ) (u : ℂ) := by ring
  rw [hsub]
  set w₁ := (z₁ - c) * (starRingEnd ℂ) (u : ℂ)
  set w₂ := (z₂ - c) * (starRingEnd ℂ) (u : ℂ)
  have hre : |(w₁ - w₂).re| ≤ 2 * a := by
    rw [Complex.sub_re]
    calc |w₁.re - w₂.re| ≤ |w₁.re| + |w₂.re| := abs_sub _ _
      _ ≤ a + a := add_le_add hz₁.1 hz₂.1
      _ = 2 * a := by ring
  have him : |(w₁ - w₂).im| ≤ 2 * b := by
    rw [Complex.sub_im]
    calc |w₁.im - w₂.im| ≤ |w₁.im| + |w₂.im| := abs_sub _ _
      _ ≤ b + b := add_le_add hz₁.2 hz₂.2
      _ = 2 * b := by ring
  calc ‖w₁ - w₂‖ ≤ |(w₁ - w₂).re| + |(w₁ - w₂).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * a + 2 * b := add_le_add hre him
    _ = 2 * (a + b) := by ring

lemma rect_volume (c : ℂ) (u : Circle) {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    volume (rect c u a b) = ENNReal.ofReal (4 * a * b) := by
  have htrans : rect c u a b = (fun z => z + (-c)) ⁻¹' rect 0 u a b := by
    ext z
    simp [rect, sub_eq_add_neg]
  rw [htrans, measure_preimage_add_right]
  have hrot : (rotation u) ⁻¹' rect 0 u a b = rect 0 1 a b := by
    ext z
    have hu : (u : ℂ) * (starRingEnd ℂ) (u : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe]; simp
    have e : ((u : ℂ) * z) * (starRingEnd ℂ) (u : ℂ) = z := by
      linear_combination z * hu
    simp only [rect, mem_preimage, mem_ofPred_eq, rotation_apply, sub_zero, e,
      Circle.coe_one, map_one, mul_one]
  have hm : MeasurePreserving (rotation u) volume volume := (rotation u).measurePreserving
  have he : MeasurableEmbedding (rotation u) := (rotation u).toHomeomorph.measurableEmbedding
  rw [← hm.measure_preimage_emb he, hrot]
  have hbox : Complex.measurableEquivRealProd ⁻¹' (Icc (-a) a ×ˢ Icc (-b) b) = rect 0 1 a b := by
    ext z
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, mem_Icc, rect,
      mem_ofPred_eq, sub_zero, Circle.coe_one, map_one, mul_one, abs_le]
  rw [← hbox, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

lemma measurableSet_rect (c : ℂ) (u : Circle) (a b : ℝ) :
    MeasurableSet (rect c u a b) := by
  have h1 : Continuous (fun z : ℂ => |((z - c) * (starRingEnd ℂ) (u : ℂ)).re|) := by
    fun_prop
  have h2 : Continuous (fun z : ℂ => |((z - c) * (starRingEnd ℂ) (u : ℂ)).im|) := by
    fun_prop
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const) |>.measurableSet

-- Perron tree construction in ℝ × ℝ
def halfFin {k : ℕ} (j : Fin (2 ^ (k + 1))) : Fin (2 ^ k) :=
  ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.2)⟩

noncomputable def perronShifts (α : ℝ) : (k : ℕ) → ℝ → Fin (2 ^ k) → ℝ
  | 0, _, _ => 0
  | k + 1, H, j =>
      let N : ℝ := (2 ^ (k + 1) : ℕ)
      let c : ℝ :=
        if j.1 % 2 = 0 then -(α / 2) * ((j.1 : ℝ) / N) * H
        else -(α / 2) * (((j.1 + 1 : ℕ) : ℝ) / N) * H
      c + perronShifts α k ((1 - α / 2) * H) (halfFin j)

lemma perronShifts_nonpos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ (k : ℕ) (H : ℝ), 0 ≤ H → ∀ j : Fin (2 ^ k), perronShifts α k H j ≤ 0
  | 0, _, _, _ => le_rfl
  | k + 1, H, hH, j => by
      simp only [perronShifts]
      have hsub := perronShifts_nonpos hα0 hα1 k ((1 - α / 2) * H) (by nlinarith) (halfFin j)
      split_ifs
      · have : 0 ≤ (α / 2) * ((j.1 : ℝ) / (2 ^ (k + 1) : ℕ)) * H := by positivity
        linarith
      · have : 0 ≤ (α / 2) * (((j.1 + 1 : ℕ) : ℝ) / (2 ^ (k + 1) : ℕ)) * H := by positivity
        linarith

lemma perronShifts_ge_neg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ (k : ℕ) (H : ℝ), 0 ≤ H → ∀ j : Fin (2 ^ k), -H ≤ perronShifts α k H j
  | 0, H, hH, _ => by simp [perronShifts]; linarith
  | k + 1, H, hH, j => by
      simp only [perronShifts]
      have hsub := perronShifts_ge_neg hα0 hα1 k ((1 - α / 2) * H) (by nlinarith) (halfFin j)
      have hN : (0 : ℝ) < (2 ^ (k + 1) : ℕ) := by positivity
      have hαH : 0 ≤ (α / 2) * H := by positivity
      split_ifs
      · have hj : (j.1 : ℝ) / (2 ^ (k + 1) : ℕ) ≤ 1 := by
          rw [div_le_one hN]; exact_mod_cast j.2.le
        have h1 : (α / 2) * ((j.1 : ℝ) / (2 ^ (k + 1) : ℕ)) * H ≤ (α / 2) * H := by nlinarith
        linarith
      · have hj : ((j.1 + 1 : ℕ) : ℝ) / (2 ^ (k + 1) : ℕ) ≤ 1 := by
          rw [div_le_one hN]; exact_mod_cast j.2
        have h1 : (α / 2) * (((j.1 + 1 : ℕ) : ℝ) / (2 ^ (k + 1) : ℕ)) * H ≤ (α / 2) * H := by nlinarith
        linarith

lemma perronShifts_antitone {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ (k : ℕ) (H : ℝ), 0 ≤ H → ∀ j₁ j₂ : Fin (2 ^ k), j₁ ≤ j₂ →
      perronShifts α k H j₂ ≤ perronShifts α k H j₁
  | 0, _, _, _, _, _ => le_rfl
  | k + 1, H, hH, j₁, j₂, hle => by
      simp only [perronShifts]
      have hN : (0 : ℝ) < (2 ^ (k + 1) : ℕ) := by positivity
      have hαH : 0 ≤ (α / 2) * H := by positivity
      have hm : halfFin j₁ ≤ halfFin j₂ := Nat.div_le_div_right hle
      have hsub := perronShifts_antitone hα0 hα1 k ((1 - α / 2) * H) (by nlinarith) (halfFin j₁) (halfFin j₂) hm
      have hmul_anti : ∀ a b : ℝ, a ≤ b → -(α / 2) * b * H ≤ -(α / 2) * a * H := fun a b hab => by
        have : (α / 2) * H * a ≤ (α / 2) * H * b := mul_le_mul_of_nonneg_left hab hαH
        linarith
      have hc : (if j₂.1 % 2 = 0 then -(α / 2) * ((j₂.1 : ℝ) / (2 ^ (k + 1) : ℕ)) * H
                 else -(α / 2) * (((j₂.1 + 1 : ℕ) : ℝ) / (2 ^ (k + 1) : ℕ)) * H) ≤
                (if j₁.1 % 2 = 0 then -(α / 2) * ((j₁.1 : ℝ) / (2 ^ (k + 1) : ℕ)) * H
                 else -(α / 2) * (((j₁.1 + 1 : ℕ) : ℝ) / (2 ^ (k + 1) : ℕ)) * H) := by
        split_ifs with h2 h1 h1
        · exact hmul_anti _ _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hN.le)
        · exact hmul_anti _ _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hN.le)
        · exact hmul_anti _ _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hN.le)
        · exact hmul_anti _ _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hN.le)
      linarith

def tri (H : ℝ) (k : ℕ) (j : Fin (2 ^ k)) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ H ∧
    (j.1 : ℝ) / (2 ^ k : ℕ) * (H - p.2) ≤ p.1 ∧
    p.1 ≤ ((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℕ) * (H - p.2)}

def shiftX (d : ℝ) (s : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.1 - d, p.2)) ⁻¹' s

lemma measurableSet_tri (H : ℝ) (k : ℕ) (j : Fin (2 ^ k)) : MeasurableSet (tri H k j) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd |>.measurableSet
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ H} := isClosed_le continuous_snd continuous_const |>.measurableSet
  have h3 : MeasurableSet {p : ℝ × ℝ | (j.1 : ℝ) / (2 ^ k : ℕ) * (H - p.2) ≤ p.1} :=
    isClosed_le (by fun_prop) continuous_fst |>.measurableSet
  have h4 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ ((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℕ) * (H - p.2)} :=
    isClosed_le continuous_fst (by fun_prop) |>.measurableSet
  exact h1.inter (h2.inter (h3.inter h4))

lemma volume_shiftX (d : ℝ) (s : Set (ℝ × ℝ)) : volume (shiftX d s) = volume s := by
  have h : shiftX d s = (fun p : ℝ × ℝ => p + (-d, 0)) ⁻¹' s := by
    ext ⟨x, y⟩; simp [shiftX, sub_eq_add_neg]
  rw [h, measure_preimage_add_right]

lemma volume_tri_tip {α H : ℝ} (hα0 : 0 ≤ α) (_hα1 : α ≤ 1) (hH : 0 ≤ H)
    (k : ℕ) (j : Fin (2 ^ k)) :
    volume (tri H k j ∩ {p : ℝ × ℝ | (1 - α) * H < p.2}) ≤
      ENNReal.ofReal (α ^ 2 * H ^ 2 / (2 ^ k : ℕ)) := by
  set S := tri H k j ∩ {p : ℝ × ℝ | (1 - α) * H < p.2}
  have hS : MeasurableSet S :=
    (measurableSet_tri H k j).inter (isOpen_lt continuous_const continuous_snd).measurableSet
  rw [← lintegral_indicator_one hS, Measure.volume_eq_prod, lintegral_prod_symm']
  swap
  · exact measurable_const.indicator hS
  have hslice : ∀ y : ℝ,
      ∫⁻ x, S.indicator 1 (x, y) ≤
        (Ioc ((1 - α) * H) H).indicator (fun _ => ENNReal.ofReal (α * H / (2 ^ k : ℕ))) y := by
    intro y
    by_cases hy : y ∈ Ioc ((1 - α) * H) H
    · rw [indicator_of_mem hy]
      have hsub : {x : ℝ | (x, y) ∈ S} ⊆
          Icc ((j.1 : ℝ) / (2 ^ k : ℕ) * (H - y)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℕ) * (H - y)) := by
        intro x hx; exact ⟨hx.1.2.2.1, hx.1.2.2.2⟩
      have heq : (fun x => S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) =
          {x : ℝ | (x, y) ∈ S}.indicator 1 := by
        ext x; simp [indicator]
      have hSm : MeasurableSet {x : ℝ | (x, y) ∈ S} :=
        hS.preimage (measurable_id.prodMk measurable_const)
      rw [heq, lintegral_indicator_one hSm]
      calc volume {x : ℝ | (x, y) ∈ S}
          ≤ volume (Icc ((j.1 : ℝ) / (2 ^ k : ℕ) * (H - y))
              (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℕ) * (H - y))) := measure_mono hsub
        _ = ENNReal.ofReal ((((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℕ) - (j.1 : ℝ) / (2 ^ k : ℕ)) * (H - y)) := by
            rw [Real.volume_Icc]; congr 1; ring
        _ = ENNReal.ofReal ((H - y) / (2 ^ k : ℕ)) := by
            congr 1; push_cast; ring
        _ ≤ ENNReal.ofReal (α * H / (2 ^ k : ℕ)) := by
            apply ENNReal.ofReal_le_ofReal
            have hN : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
            exact div_le_div_of_nonneg_right (by linarith [hy.1]) hN.le
    · rw [indicator_of_notMem hy]
      have hempty : ∀ x : ℝ, (x, y) ∉ S := by
        intro x hx; exact hy ⟨hx.2, hx.1.2.1⟩
      simp [indicator, hempty]
  calc ∫⁻ y, ∫⁻ x, S.indicator 1 (x, y)
      ≤ ∫⁻ y, (Ioc ((1 - α) * H) H).indicator (fun _ => ENNReal.ofReal (α * H / (2 ^ k : ℕ))) y :=
        lintegral_mono hslice
    _ = ENNReal.ofReal (α * H / (2 ^ k : ℕ)) * volume (Ioc ((1 - α) * H) H) := by
        rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
    _ = ENNReal.ofReal (α ^ 2 * H ^ 2 / (2 ^ k : ℕ)) := by
        rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

def perron (α : ℝ) (k : ℕ) (H : ℝ) : Set (ℝ × ℝ) :=
  ⋃ j : Fin (2 ^ k), shiftX (perronShifts α k H j) (tri H k j)

lemma measurableSet_perron (α : ℝ) (k : ℕ) (H : ℝ) : MeasurableSet (perron α k H) :=
  MeasurableSet.iUnion fun j =>
    (measurableSet_tri H k j).preimage (by fun_prop)

lemma perron_volume_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ (k : ℕ) (H : ℝ), 0 ≤ H →
      volume (perron α k H) ≤ ENNReal.ofReal (((1 - α / 2) ^ (2 * k) + 2 * α) * H ^ 2)
  | 0, H, hH => by
      have hsub : perron α 0 H ⊆ Icc 0 H ×ˢ Icc 0 H := by
        rintro ⟨x, y⟩ hp
        simp only [perron, mem_iUnion, shiftX, mem_preimage, perronShifts, sub_zero, tri,
          mem_ofPred_eq] at hp
        rcases hp with ⟨j, hy0, hyH, hx1, hx2⟩
        have hj0 : j.1 = 0 := by omega
        simp only [hj0, Nat.cast_zero, zero_mul, Nat.zero_add, Nat.cast_one, pow_zero,
          div_one, one_mul] at hx1 hx2
        exact ⟨⟨hx1, by linarith⟩, ⟨hy0, hyH⟩⟩
      calc volume (perron α 0 H)
          ≤ volume (Icc 0 H ×ˢ Icc 0 H) := measure_mono hsub
        _ = ENNReal.ofReal (H ^ 2) := by
            rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
              ← ENNReal.ofReal_mul hH, sq]
        _ ≤ ENNReal.ofReal (((1 - α / 2) ^ (2 * 0) + 2 * α) * H ^ 2) := by
            apply ENNReal.ofReal_le_ofReal; nlinarith
  | k + 1, H, hH => by
      set H' := (1 - α / 2) * H
      have h1a : 0 ≤ 1 - α / 2 := by linarith
      have hH' : 0 ≤ H' := mul_nonneg h1a hH
      have hcover : perron α (k + 1) H ⊆
          perron α k H' ∪
            ⋃ j : Fin (2 ^ (k + 1)),
              shiftX (perronShifts α (k + 1) H j) (tri H (k + 1) j ∩ {p | (1 - α) * H < p.2}) := by
        rintro ⟨x, y⟩ hp
        simp only [perron, mem_iUnion] at hp
        rcases hp with ⟨j, hj⟩
        by_cases hy : y ≤ (1 - α) * H
        · left
          simp only [perron, mem_iUnion]
          set m : Fin (2 ^ k) := halfFin j
          refine ⟨m, ?_⟩
          simp only [shiftX, mem_preimage, tri, mem_ofPred_eq] at hj ⊢
          rcases hj with ⟨hy0, hyH, hx1, hx2⟩
          have hN1pos : (0 : ℝ) < (2 ^ (k + 1) : ℕ) := by positivity
          refine ⟨hy0, by dsimp [H']; nlinarith, ?_, ?_⟩
          · -- lower bound
            simp only [perronShifts] at hx1
            split_ifs at hx1 with hev
            · have hj2 : (j.1 : ℝ) = 2 * (m.1 : ℝ) := by
                have : j.1 = 2 * m.1 := by dsimp [m, halfFin]; omega
                exact_mod_cast this
              have hval : (j.1 : ℝ) / (2 ^ (k + 1) : ℕ) = (m.1 : ℝ) / (2 ^ k : ℕ) := by
                rw [hj2]; push_cast [pow_succ']; field_simp
              rw [hval] at hx1
              dsimp [H', m] at hx1 ⊢
              linarith
            · have hj2 : ((j.1 + 1 : ℕ) : ℝ) = 2 * (m.1 : ℝ) + 2 := by
                have : j.1 + 1 = 2 * m.1 + 2 := by dsimp [m, halfFin]; omega
                exact_mod_cast this
              have hj1 : (j.1 : ℝ) = 2 * (m.1 : ℝ) + 1 := by
                have : j.1 = 2 * m.1 + 1 := by dsimp [m, halfFin]; omega
                exact_mod_cast this
              have h1 : (j.1 : ℝ) / (2 ^ (k + 1) : ℕ) =
                  (m.1 : ℝ) / (2 ^ k : ℕ) + 1 / (2 ^ (k + 1) : ℕ) := by
                rw [hj1]; push_cast [pow_succ']; field_simp
              have h2 : ((j.1 + 1 : ℕ) : ℝ) / (2 ^ (k + 1) : ℕ) =
                  (m.1 : ℝ) / (2 ^ k : ℕ) + 2 / (2 ^ (k + 1) : ℕ) := by
                rw [hj2]; push_cast [pow_succ']; field_simp
              rw [h1, h2] at hx1
              have hdiff : (0 : ℝ) ≤ ((1 - α) * H - y) / (2 ^ (k + 1) : ℕ) :=
                div_nonneg (by linarith) hN1pos.le
              dsimp [H', m] at hx1 ⊢
              have hrel : ((m.1 : ℝ) / (2 ^ k : ℕ) + 1 / (2 ^ (k + 1) : ℕ)) * (H - y) -
                  ((α / 2) * ((m.1 : ℝ) / (2 ^ k : ℕ) + 2 / (2 ^ (k + 1) : ℕ)) * H) =
                  (m.1 : ℝ) / (2 ^ k : ℕ) * ((1 - α / 2) * H - y) + ((1 - α) * H - y) / (2 ^ (k + 1) : ℕ) := by
                ring
              linarith
          · -- upper bound
            simp only [perronShifts] at hx2
            split_ifs at hx2 with hev
            · have hj2 : (j.1 : ℝ) = 2 * (m.1 : ℝ) := by
                have : j.1 = 2 * m.1 := by dsimp [m, halfFin]; omega
                exact_mod_cast this
              have hj1 : ((j.1 + 1 : ℕ) : ℝ) = 2 * (m.1 : ℝ) + 1 := by
                have : j.1 + 1 = 2 * m.1 + 1 := by dsimp [m, halfFin]; omega
                exact_mod_cast this
              have h1 : (j.1 : ℝ) / (2 ^ (k + 1) : ℕ) = (m.1 : ℝ) / (2 ^ k : ℕ) := by
                rw [hj2]; push_cast [pow_succ']; field_simp
              have h2 : ((j.1 + 1 : ℕ) : ℝ) / (2 ^ (k + 1) : ℕ) =
                  (m.1 : ℝ) / (2 ^ k : ℕ) + 1 / (2 ^ (k + 1) : ℕ) := by
                rw [hj1]; push_cast [pow_succ']; field_simp
              have h3 : ((m.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℕ) =
                  (m.1 : ℝ) / (2 ^ k : ℕ) + 2 / (2 ^ (k + 1) : ℕ) := by
                push_cast [pow_succ']; field_simp
              rw [h1, h2] at hx2
              rw [h3]
              have hdiff : (0 : ℝ) ≤ ((1 - α) * H - y) / (2 ^ (k + 1) : ℕ) :=
                div_nonneg (by linarith) hN1pos.le
              dsimp [H', m] at hx2 ⊢
              have hrel : ((m.1 : ℝ) / (2 ^ k : ℕ) + 2 / (2 ^ (k + 1) : ℕ)) * ((1 - α / 2) * H - y) -
                  (((m.1 : ℝ) / (2 ^ k : ℕ) + 1 / (2 ^ (k + 1) : ℕ)) * (H - y) -
                    (α / 2) * ((m.1 : ℝ) / (2 ^ k : ℕ)) * H) =
                  ((1 - α) * H - y) / (2 ^ (k + 1) : ℕ) := by
                ring
              linarith
            · have hj2 : ((j.1 + 1 : ℕ) : ℝ) = 2 * ((m.1 + 1 : ℕ) : ℝ) := by
                have : j.1 + 1 = 2 * (m.1 + 1) := by dsimp [m, halfFin]; omega
                exact_mod_cast this
              have h1 : ((j.1 + 1 : ℕ) : ℝ) / (2 ^ (k + 1) : ℕ) = ((m.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℕ) := by
                rw [hj2]; push_cast [pow_succ']; field_simp
              rw [h1] at hx2
              dsimp [H', m] at hx2 ⊢
              linarith
        · right
          simp only [mem_iUnion, shiftX, mem_preimage, mem_inter_iff, mem_ofPred_eq]
          exact ⟨j, hj, not_le.mp hy⟩
      have htips : volume (⋃ j : Fin (2 ^ (k + 1)),
          shiftX (perronShifts α (k + 1) H j) (tri H (k + 1) j ∩ {p | (1 - α) * H < p.2})) ≤
          ENNReal.ofReal (α ^ 2 * H ^ 2) := by
        calc volume (⋃ j : Fin (2 ^ (k + 1)),
              shiftX (perronShifts α (k + 1) H j) (tri H (k + 1) j ∩ {p | (1 - α) * H < p.2}))
            ≤ ∑ j : Fin (2 ^ (k + 1)),
                volume (shiftX (perronShifts α (k + 1) H j) (tri H (k + 1) j ∩ {p | (1 - α) * H < p.2})) :=
              measure_iUnion_fintype_le _ _
          _ = ∑ j : Fin (2 ^ (k + 1)), volume (tri H (k + 1) j ∩ {p | (1 - α) * H < p.2}) := by
              congr 1; ext j; exact volume_shiftX _ _
          _ ≤ ∑ _j : Fin (2 ^ (k + 1)), ENNReal.ofReal (α ^ 2 * H ^ 2 / (2 ^ (k + 1) : ℕ)) :=
              Finset.sum_le_sum fun j _ => volume_tri_tip hα0 hα1 hH (k + 1) j
          _ = ENNReal.ofReal (α ^ 2 * H ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hN : ((2 ^ (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp
      calc volume (perron α (k + 1) H)
          ≤ volume (perron α k H') + volume (⋃ j : Fin (2 ^ (k + 1)),
              shiftX (perronShifts α (k + 1) H j) (tri H (k + 1) j ∩ {p | (1 - α) * H < p.2})) :=
            (measure_mono hcover).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (((1 - α / 2) ^ (2 * k) + 2 * α) * H' ^ 2) +
              ENNReal.ofReal (α ^ 2 * H ^ 2) :=
            add_le_add (perron_volume_le hα0 hα1 k H' hH') htips
        _ = ENNReal.ofReal (((1 - α / 2) ^ (2 * k) + 2 * α) * H' ^ 2 + α ^ 2 * H ^ 2) := by
            have hnn1 : 0 ≤ ((1 - α / 2) ^ (2 * k) + 2 * α) * H' ^ 2 :=
              mul_nonneg (add_nonneg (pow_nonneg h1a _) (by linarith)) (sq_nonneg _)
            rw [ENNReal.ofReal_add hnn1 (by positivity)]
        _ ≤ ENNReal.ofReal (((1 - α / 2) ^ (2 * (k + 1)) + 2 * α) * H ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            have hpow : (1 - α / 2) ^ (2 * (k + 1)) = (1 - α / 2) ^ (2 * k) * (1 - α / 2) ^ 2 := by
              rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
            rw [hpow]
            dsimp [H']
            have hpoly : 2 * α * (1 - α / 2) ^ 2 + α ^ 2 ≤ 2 * α := by nlinarith
            nlinarith [sq_nonneg H]

lemma measurableSet_slanted_strip (y₁ y₂ d s w : ℝ) :
    MeasurableSet {p : ℝ × ℝ | y₁ ≤ p.2 ∧ p.2 ≤ y₂ ∧ |p.1 - (d - s * (p.2 - 1))| ≤ w} := by
  have h1 : MeasurableSet {p : ℝ × ℝ | y₁ ≤ p.2} :=
    (isClosed_le continuous_const continuous_snd).measurableSet
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ y₂} :=
    (isClosed_le continuous_snd continuous_const).measurableSet
  have h3 : MeasurableSet {p : ℝ × ℝ | |p.1 - (d - s * (p.2 - 1))| ≤ w} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  exact h1.inter (h2.inter h3)

lemma volume_slanted_strip {y₁ y₂ d s w : ℝ} (_hy : y₁ ≤ y₂) (hw : 0 ≤ w) :
    volume {p : ℝ × ℝ | y₁ ≤ p.2 ∧ p.2 ≤ y₂ ∧ |p.1 - (d - s * (p.2 - 1))| ≤ w} =
      ENNReal.ofReal ((y₂ - y₁) * (2 * w)) := by
  set A : Set (ℝ × ℝ) := {p | y₁ ≤ p.2 ∧ p.2 ≤ y₂ ∧ |p.1 - (d - s * (p.2 - 1))| ≤ w}
  have hA : MeasurableSet A := measurableSet_slanted_strip y₁ y₂ d s w
  rw [← lintegral_indicator_one hA, Measure.volume_eq_prod, lintegral_prod_symm']
  swap
  · exact measurable_const.indicator hA
  have hslice : ∀ y : ℝ,
      ∫⁻ x, A.indicator 1 (x, y) = (Icc y₁ y₂).indicator (fun _ => ENNReal.ofReal (2 * w)) y := by
    intro y
    by_cases hyI : y ∈ Icc y₁ y₂
    · rw [indicator_of_mem hyI]
      have hset : {x : ℝ | (x, y) ∈ A} = Icc ((d - s * (y - 1)) - w) ((d - s * (y - 1)) + w) := by
        ext x; simp only [A, mem_ofPred_eq, mem_Icc, abs_le]
        constructor
        · intro hx; constructor <;> linarith [hx.2.2.1, hx.2.2.2]
        · intro hx; exact ⟨hyI.1, hyI.2, by linarith [hx.1], by linarith [hx.2]⟩
      have heq : (fun x => A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) = {x : ℝ | (x, y) ∈ A}.indicator 1 := by
        ext x; simp [indicator]
      rw [heq, hset, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
      congr 1; ring
    · rw [indicator_of_notMem hyI]
      have hempty : ∀ x : ℝ, (x, y) ∉ A := fun x hx => hyI ⟨hx.1, hx.2.1⟩
      simp [indicator, hempty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

-- Perron-Sprout Lemma in ℝ × ℝ (inside [-3, 1] × [0, 2])
lemma perron_sprout {ε : ℝ} (hε : 0 < ε) :
    ∃ P F : Set (ℝ × ℝ),
      MeasurableSet P ∧ MeasurableSet F ∧
      P ⊆ Icc (-3) 1 ×ˢ Icc 0 2 ∧
      F ⊆ Icc (-3) 1 ×ˢ Icc 0 2 ∧
      volume P ≤ ENNReal.ofReal ε ∧
      volume F = ENNReal.ofReal (1 / 16) ∧
      ∀ p ∈ F, ∃ (u : Circle) (c : ℂ) (a b : ℝ),
        0 < a ∧ a ≤ 2 ∧ 0 < b ∧ b ≤ 1 ∧
        Complex.measurableEquivRealProd.symm p ∈ rect c u a b ∧
        ENNReal.ofReal (1 / 16) * volume (rect c u a b) ≤
          volume (rect c u a b ∩ (Complex.measurableEquivRealProd.symm '' P)) := by
  set α := min (1 / 2) (ε / 4)
  have hα0 : 0 < α := lt_min (by norm_num) (by linarith)
  have hα1 : α ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hαε : 2 * α ≤ ε / 2 := by have := min_le_right (1 / 2) (ε / 4); linarith
  have hr0 : 0 ≤ 1 - α / 2 := by linarith
  have hr1 : 1 - α / 2 < 1 := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < ε / 2) hr1
  have hk2 : (1 - α / 2) ^ (2 * k) ≤ ε / 2 := by
    calc (1 - α / 2) ^ (2 * k) = ((1 - α / 2) ^ k) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ (1 - α / 2) ^ k := by
          have h0 : 0 ≤ (1 - α / 2) ^ k := pow_nonneg hr0 k
          have h1 : (1 - α / 2) ^ k ≤ 1 := pow_le_one₀ hr0 hr1.le
          nlinarith
      _ ≤ ε / 2 := hk.le
  set N : ℕ := 2 ^ k
  set h : ℝ := 1 / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hhpos : 0 < h := by positivity
  have hhle : h ≤ 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    exact div_le_one_of_le₀ this hNpos.le
  set d : Fin N → ℝ := perronShifts α k 1
  set s : Fin N → ℝ := fun j => ((j.1 : ℝ) + 1 / 2) * h
  set xc : Fin N → ℝ → ℝ := fun j y => d j - s j * (y - 1)
  set S : Fin N → Set (ℝ × ℝ) := fun j =>
    {p | (3 / 2 : ℝ) ≤ p.2 ∧ p.2 ≤ 7 / 4 ∧ |p.1 - xc j p.2| ≤ h / 8}
  set C : Fin N → Set (ℝ × ℝ) := fun j =>
    {p | (1 / 4 : ℝ) ≤ p.2 ∧ p.2 ≤ 1 / 2 ∧ |p.1 - xc j p.2| ≤ h / 8}
  refine ⟨perron α k 1, ⋃ j : Fin N, S j, measurableSet_perron α k 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- MeasurableSet F
    exact MeasurableSet.iUnion fun j => measurableSet_slanted_strip (3 / 2) (7 / 4) (d j) (s j) (h / 8)
  · -- P ⊆ [-3, 1] × [0, 2]
    rintro ⟨x, y⟩ hp
    simp only [perron, mem_iUnion, shiftX, mem_preimage, tri, mem_ofPred_eq] at hp
    rcases hp with ⟨j, hy0, hy1, hx1, hx2⟩
    have hd0 := perronShifts_nonpos hα0.le hα1 k 1 zero_le_one j
    have hd1 := perronShifts_ge_neg hα0.le hα1 k 1 zero_le_one j
    have hjle : ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]; exact_mod_cast j.2
    have hj0 : 0 ≤ (j.1 : ℝ) / (N : ℝ) := by positivity
    refine ⟨⟨?_, ?_⟩, ⟨hy0, by linarith⟩⟩
    · nlinarith
    · nlinarith
  · -- F ⊆ [-3, 1] × [0, 2]
    rintro ⟨x, y⟩ hF
    simp only [mem_iUnion, S, mem_ofPred_eq] at hF
    rcases hF with ⟨j, hy1, hy2, hx⟩
    have hd0 := perronShifts_nonpos hα0.le hα1 k 1 zero_le_one j
    have hd1 := perronShifts_ge_neg hα0.le hα1 k 1 zero_le_one j
    have hs0 : 0 ≤ s j := by dsimp [s]; positivity
    have hs1 : s j ≤ 1 := by
      dsimp [s, h]
      rw [mul_one_div, div_le_one hNpos]
      have : (j.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.2
      linarith
    rw [abs_le] at hx
    refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
    · dsimp [xc] at hx; nlinarith
    · dsimp [xc] at hx; nlinarith
  · -- volume P ≤ ofReal ε
    calc volume (perron α k 1)
        ≤ ENNReal.ofReal (((1 - α / 2) ^ (2 * k) + 2 * α) * 1 ^ 2) :=
          perron_volume_le hα0.le hα1 k 1 zero_le_one
      _ ≤ ENNReal.ofReal ε := by apply ENNReal.ofReal_le_ofReal; nlinarith
  · -- volume F = ofReal (1 / 16)
    have hdisj : Pairwise fun j₁ j₂ : Fin N => Disjoint (S j₁) (S j₂) := by
      intro j₁ j₂ hne
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hd : d j₂ ≤ d j₁ := perronShifts_antitone hα0.le hα1 k 1 zero_le_one j₁ j₂ hlt.le
        have hjdiff : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
        have hgap : h / 2 ≤ xc j₁ y - xc j₂ y := by
          dsimp [xc, s]
          have hy12 : (1 / 2 : ℝ) ≤ y - 1 := by linarith [h1.1]
          have h1j : (1 : ℝ) ≤ (j₂.1 : ℝ) - (j₁.1 : ℝ) := by linarith
          have hmul1 : h ≤ ((j₂.1 : ℝ) - (j₁.1 : ℝ)) * h := by nlinarith
          have hmul : h / 2 ≤ ((j₂.1 : ℝ) - (j₁.1 : ℝ)) * h * (y - 1) := by nlinarith
          linarith
        have hx1 := (abs_le.mp h1.2.2)
        have hx2 := (abs_le.mp h2.2.2)
        linarith
      · have hd : d j₁ ≤ d j₂ := perronShifts_antitone hα0.le hα1 k 1 zero_le_one j₂ j₁ hlt.le
        have hjdiff : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hlt
        have hgap : h / 2 ≤ xc j₂ y - xc j₁ y := by
          dsimp [xc, s]
          have hy12 : (1 / 2 : ℝ) ≤ y - 1 := by linarith [h1.1]
          have h1j : (1 : ℝ) ≤ (j₁.1 : ℝ) - (j₂.1 : ℝ) := by linarith
          have hmul1 : h ≤ ((j₁.1 : ℝ) - (j₂.1 : ℝ)) * h := by nlinarith
          have hmul : h / 2 ≤ ((j₁.1 : ℝ) - (j₂.1 : ℝ)) * h * (y - 1) := by nlinarith
          linarith
        have hx1 := (abs_le.mp h1.2.2)
        have hx2 := (abs_le.mp h2.2.2)
        linarith
    have hmeasS : ∀ j : Fin N, MeasurableSet (S j) := fun j =>
      measurableSet_slanted_strip (3 / 2) (7 / 4) (d j) (s j) (h / 8)
    have hvolS : ∀ j : Fin N, volume (S j) = ENNReal.ofReal (h / 16) := fun j => by
      have hv := volume_slanted_strip (y₁ := 3 / 2) (y₂ := 7 / 4) (d := d j) (s := s j) (w := h / 8)
        (by norm_num) (by positivity)
      convert hv using 2; ring
    rw [measure_iUnion hdisj hmeasS, tsum_fintype]
    simp_rw [hvolS]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp [h]; field_simp
  · -- For every p ∈ F, construct the rectangle R_j
    rintro p hp
    simp only [mem_iUnion] at hp
    rcases hp with ⟨j, hj⟩
    set sj := s j
    have hs0 : 0 ≤ sj := by dsimp [sj, s]; positivity
    have hs1 : sj ≤ 1 := by
      dsimp [sj, s, h]
      rw [mul_one_div, div_le_one hNpos]
      have : (j.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.2
      linarith
    set v : ℂ := ⟨-sj, 1⟩
    have hvnorm : ‖v‖ = Real.sqrt (1 + sj ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; dsimp [v]; congr 1; ring
    have hvpos : 0 < ‖v‖ := by
      rw [hvnorm]; exact Real.sqrt_pos.mpr (by positivity)
    have hvge1 : 1 ≤ ‖v‖ := by
      rw [hvnorm]; exact Real.one_le_sqrt.mpr (by nlinarith)
    have hvle2 : ‖v‖ ≤ 2 := by
      rw [hvnorm]
      calc Real.sqrt (1 + sj ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 := by norm_num
    set u : Circle := ⟨v / (‖v‖ : ℂ), by
      simp [Submonoid.unitSphere, hvpos.ne']⟩
    set c : ℂ := ⟨d j, 1⟩
    set a : ℝ := ‖v‖
    set b : ℝ := h / 8
    have ha0 : 0 < a := hvpos
    have hb0 : 0 < b := by positivity
    -- Key rotated coordinate identity
    have hrot_coord : ∀ q : ℝ × ℝ,
        ((Complex.measurableEquivRealProd.symm q - c) * (starRingEnd ℂ) (u : ℂ)).re =
          (-sj * (q.1 - xc j q.2) + (1 + sj ^ 2) * (q.2 - 1)) / ‖v‖ ∧
        ((Complex.measurableEquivRealProd.symm q - c) * (starRingEnd ℂ) (u : ℂ)).im =
          -(q.1 - xc j q.2) / ‖v‖ := by
      intro ⟨x, y⟩
      have hu_eq : (starRingEnd ℂ) (u : ℂ) = (⟨-sj, -1⟩ : ℂ) / (‖v‖ : ℂ) := by
        dsimp [u, v]
        rw [map_div₀, Complex.conj_ofReal]
        congr 1
      rw [hu_eq, ← mul_div_assoc, Complex.div_ofReal_re, Complex.div_ofReal_im]
      constructor
      · simp [c, xc, sj]; ring
      · simp [c, xc, sj]; ring
    have hinR : ∀ q : ℝ × ℝ, |q.2 - 1| ≤ 3 / 4 → |q.1 - xc j q.2| ≤ h / 8 →
        Complex.measurableEquivRealProd.symm q ∈ rect c u a b := by
      intro q hq2 hq1
      obtain ⟨hre, him⟩ := hrot_coord q
      refine ⟨?_, ?_⟩
      · rw [hre, abs_div, abs_of_pos hvpos, div_le_iff₀ hvpos]
        have ha2 : a * ‖v‖ = 1 + sj ^ 2 := by
          change a * a = 1 + sj ^ 2
          rw [hvnorm, Real.mul_self_sqrt (by positivity)]
        rw [ha2]
        calc |-sj * (q.1 - xc j q.2) + (1 + sj ^ 2) * (q.2 - 1)|
            ≤ |-sj * (q.1 - xc j q.2)| + |(1 + sj ^ 2) * (q.2 - 1)| := abs_add_le _ _
          _ = sj * |q.1 - xc j q.2| + (1 + sj ^ 2) * |q.2 - 1| := by
              rw [abs_mul, abs_neg, abs_of_nonneg hs0, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + sj ^ 2)]
          _ ≤ 1 * (1 / 8) + (1 + sj ^ 2) * (3 / 4) := by nlinarith
          _ ≤ 1 + sj ^ 2 := by nlinarith
      · rw [him, abs_div, abs_neg, abs_of_pos hvpos]
        calc |q.1 - xc j q.2| / ‖v‖ ≤ (h / 8) / 1 :=
              div_le_div₀ (by positivity) hq1 zero_lt_one hvge1
          _ = b := by simp [b]
    refine ⟨u, c, a, b, ha0, hvle2, hb0, by dsimp [b]; linarith, ?_, ?_⟩
    · exact hinR p (by rw [abs_le]; constructor <;> linarith [hj.1, hj.2.1]) hj.2.2
    · -- C j ⊆ rect c u a b ∩ P
      have hCsub : Complex.measurableEquivRealProd.symm '' C j ⊆
          rect c u a b ∩ (Complex.measurableEquivRealProd.symm '' perron α k 1) := by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨hinR q (by rw [abs_le]; constructor <;> linarith [hq.1, hq.2.1]) hq.2.2,
          ⟨q, ?_, rfl⟩⟩
        simp only [perron, mem_iUnion]
        refine ⟨j, ?_⟩
        simp only [shiftX, mem_preimage, tri, mem_ofPred_eq]
        have hqabs := abs_le.mp hq.2.2
        refine ⟨by linarith [hq.1], by linarith [hq.2.1], ?_, ?_⟩
        · dsimp [xc, s, h] at hqabs
          have : (j.1 : ℝ) / (N : ℝ) * (1 - q.2) = (j.1 : ℝ) * h * (1 - q.2) := by
            dsimp [h]; ring
          rw [this]; nlinarith [hq.2.1, hhpos]
        · dsimp [xc, s, h] at hqabs
          have : ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) * (1 - q.2) = ((j.1 : ℝ) + 1) * h * (1 - q.2) := by
            push_cast; dsimp [h]; ring
          rw [this]; nlinarith [hq.2.1, hhpos]
      have hvolC : volume (C j) = ENNReal.ofReal (h / 16) := by
        have hv := volume_slanted_strip (y₁ := 1 / 4) (y₂ := 1 / 2) (d := d j) (s := s j) (w := h / 8)
          (by norm_num) (by positivity)
        convert hv using 2; ring
      have hvolC_im : volume (Complex.measurableEquivRealProd.symm '' C j) = volume (C j) := by
        have hm := Complex.volume_preserving_equiv_real_prod.symm
        rw [← hm.measure_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding,
          preimage_image_eq _ Complex.measurableEquivRealProd.symm.injective]
      calc ENNReal.ofReal (1 / 16) * volume (rect c u a b)
          = ENNReal.ofReal (1 / 16) * ENNReal.ofReal (4 * a * b) := by
            rw [rect_volume c u ha0.le hb0.le]
        _ = ENNReal.ofReal (a * h / 32) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; dsimp [b]; ring
        _ ≤ ENNReal.ofReal (h / 16) := by
            apply ENNReal.ofReal_le_ofReal
            have hle : a * h ≤ 2 * h := mul_le_mul_of_nonneg_right hvle2 hhpos.le
            linarith
        _ = volume (Complex.measurableEquivRealProd.symm '' C j) := by rw [hvolC_im, hvolC]
        _ ≤ volume (rect c u a b ∩ (Complex.measurableEquivRealProd.symm '' perron α k 1)) :=
            measure_mono hCsub

-- Affine scaling & translation on ℂ
lemma affine_map_volume (r : ℝ) (hr : 0 < r) (w : ℂ) (s : Set ℂ) :
    volume ((fun z : ℂ => (r : ℂ) * z + w) '' s) = ENNReal.ofReal (r ^ 2) * volume s := by
  open scoped Pointwise in
  have h1 : (fun z : ℂ => (r : ℂ) * z + w) '' s = (fun z : ℂ => z + (-w)) ⁻¹' (r • s) := by
    ext z
    simp only [mem_image, mem_preimage, Set.mem_smul_set, Complex.real_smul]
    constructor
    · rintro ⟨z', hz', rfl⟩; exact ⟨z', hz', by ring⟩
    · rintro ⟨z', hz', heq⟩; exact ⟨z', hz', by linear_combination heq⟩
  open scoped Pointwise in
  rw [h1, measure_preimage_add_right, Measure.addHaar_smul_of_nonneg volume hr.le s,
    Complex.finrank_real_complex]

lemma affine_map_rect (r : ℝ) (hr : 0 < r) (w c : ℂ) (u : Circle) (a b : ℝ) :
    (fun z : ℂ => (r : ℂ) * z + w) '' rect c u a b =
      rect ((r : ℂ) * c + w) u (r * a) (r * b) := by
  ext z
  simp only [mem_image, rect, mem_ofPred_eq]
  constructor
  · rintro ⟨z', ⟨hre, him⟩, rfl⟩
    have hsub : ((r : ℂ) * z' + w - ((r : ℂ) * c + w)) * (starRingEnd ℂ) (u : ℂ) =
        (r : ℂ) * ((z' - c) * (starRingEnd ℂ) (u : ℂ)) := by ring
    rw [hsub, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_mul, abs_of_pos hr]
    exact ⟨mul_le_mul_of_nonneg_left hre hr.le, mul_le_mul_of_nonneg_left him hr.le⟩
  · rintro ⟨hre, him⟩
    refine ⟨((r : ℂ))⁻¹ * (z - w), ?_, ?_⟩
    · have hsub : (((r : ℂ))⁻¹ * (z - w) - c) * (starRingEnd ℂ) (u : ℂ) =
          (((r⁻¹ : ℝ) : ℂ)) * ((z - ((r : ℂ) * c + w)) * (starRingEnd ℂ) (u : ℂ)) := by
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        rw [Complex.ofReal_inv]
        field_simp
        ring
      rw [hsub, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hr)]
      constructor
      · calc r⁻¹ * |((z - ((r : ℂ) * c + w)) * (starRingEnd ℂ) (u : ℂ)).re|
            ≤ r⁻¹ * (r * a) := mul_le_mul_of_nonneg_left hre (inv_nonneg.mpr hr.le)
          _ = a := by field_simp
      · calc r⁻¹ * |((z - ((r : ℂ) * c + w)) * (starRingEnd ℂ) (u : ℂ)).im|
            ≤ r⁻¹ * (r * b) := mul_le_mul_of_nonneg_left him (inv_nonneg.mpr hr.le)
          _ = b := by field_simp
    · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      field_simp; ring

def unitSq : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im ∧ z.im ≤ 1}
def openUnitSq : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < 1}

lemma measurableSet_unitSq : MeasurableSet unitSq := by
  have h1 : MeasurableSet {z : ℂ | 0 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re |>.measurableSet
  have h2 : MeasurableSet {z : ℂ | z.re ≤ 1} := isClosed_le Complex.continuous_re continuous_const |>.measurableSet
  have h3 : MeasurableSet {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im |>.measurableSet
  have h4 : MeasurableSet {z : ℂ | z.im ≤ 1} := isClosed_le Complex.continuous_im continuous_const |>.measurableSet
  exact h1.inter (h2.inter (h3.inter h4))

lemma measurableSet_openUnitSq : MeasurableSet openUnitSq := by
  have h1 : MeasurableSet {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re |>.measurableSet
  have h2 : MeasurableSet {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const |>.measurableSet
  have h3 : MeasurableSet {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im |>.measurableSet
  have h4 : MeasurableSet {z : ℂ | z.im < 1} := isOpen_lt Complex.continuous_im continuous_const |>.measurableSet
  exact h1.inter (h2.inter (h3.inter h4))

lemma volume_unitSq : volume unitSq = 1 := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Icc 0 1 ×ˢ Icc 0 1) = unitSq := by
    ext z
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, mem_Icc, unitSq, mem_ofPred_eq]
    tauto
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp

lemma volume_unitSq_diff_open : volume (unitSq \ openUnitSq) = 0 := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' ((Icc 0 1 ×ˢ Icc 0 1) \ (Ioo 0 1 ×ˢ Ioo 0 1)) =
      unitSq \ openUnitSq := by
    ext z
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, Set.mem_sdiff, mem_prod, mem_Icc,
      mem_Ioo, unitSq, openUnitSq, mem_ofPred_eq]
    tauto
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Icc.prod measurableSet_Icc).diff (measurableSet_Ioo.prod measurableSet_Ioo)).nullMeasurableSet]
  have hsub : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \ (Ioo 0 1 ×ˢ Ioo 0 1) ⊆
      ({0, 1} ×ˢ Icc (0 : ℝ) 1) ∪ (Icc (0 : ℝ) 1 ×ˢ {0, 1}) := by
    rintro ⟨x, y⟩ ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hnot⟩
    by_cases hxo : 0 < x ∧ x < 1
    · right
      refine ⟨⟨hx0, hx1⟩, ?_⟩
      by_contra hne
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      exact hnot ⟨hxo, lt_of_le_of_ne hy0 (Ne.symm hne.1), lt_of_le_of_ne hy1 hne.2⟩
    · left
      refine ⟨?_, ⟨hy0, hy1⟩⟩
      by_contra hne
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      exact hxo ⟨lt_of_le_of_ne hx0 (Ne.symm hne.1), lt_of_le_of_ne hx1 hne.2⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    have h0 : volume ({(0 : ℝ), 1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
    rw [h0, zero_mul]
  · rw [Measure.volume_eq_prod, Measure.prod_prod]
    have h0 : volume ({(0 : ℝ), 1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
    rw [h0, mul_zero]

-- Scaled Perron-Sprout inside unitSq (open interior for F)
lemma perron_sprout_unit {ε : ℝ} (hε : 0 < ε) :
    ∃ P F : Set ℂ,
      MeasurableSet P ∧ MeasurableSet F ∧
      P ⊆ unitSq ∧ F ⊆ openUnitSq ∧
      volume P ≤ ENNReal.ofReal ε ∧
      volume F = ENNReal.ofReal (1 / 256) ∧
      ∀ z ∈ F, ∃ (u : Circle) (c : ℂ) (a b : ℝ),
        0 < a ∧ a ≤ 1 / 2 ∧ 0 < b ∧ b ≤ 1 / 4 ∧
        z ∈ rect c u a b ∧
        ENNReal.ofReal (1 / 16) * volume (rect c u a b) ≤ volume (rect c u a b ∩ P) := by
  obtain ⟨P₀, F₀, hPm, hFm, hPsub, hFsub, hPvol, hFvol, hrect⟩ := perron_sprout (by linarith : 0 < 16 * ε)
  set φ : ℂ → ℂ := fun z => ((1 / 4 : ℝ) : ℂ) * z + ⟨3 / 4, 0⟩
  have hφ_inj : Function.Injective φ := by
    intro z₁ z₂ h
    have h4 : ((1 / 4 : ℝ) : ℂ) ≠ 0 := by norm_num
    exact mul_left_cancel₀ h4 (add_right_cancel h)
  have hφ_emb : MeasurableEmbedding φ := by
    let hhomeo : Homeomorph ℂ ℂ :=
      (Homeomorph.mulLeft₀ (((1 / 4 : ℝ) : ℂ)) (by norm_num)).trans (Homeomorph.addRight ⟨3 / 4, 0⟩)
    exact hhomeo.measurableEmbedding
  set P1 := Complex.measurableEquivRealProd.symm '' P₀
  set F1 := Complex.measurableEquivRealProd.symm '' F₀
  set P := φ '' P1
  set F := (φ '' F1) ∩ openUnitSq
  have hP1m : MeasurableSet P1 := Complex.measurableEquivRealProd.symm.measurableEmbedding.measurableSet_image.mpr hPm
  have hF1m : MeasurableSet F1 := Complex.measurableEquivRealProd.symm.measurableEmbedding.measurableSet_image.mpr hFm
  have hP1vol : volume P1 = volume P₀ := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.measure_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding,
      preimage_image_eq _ Complex.measurableEquivRealProd.symm.injective]
  have hF1vol : volume F1 = volume F₀ := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.measure_preimage_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding,
      preimage_image_eq _ Complex.measurableEquivRealProd.symm.injective]
  have hPsub' : P ⊆ unitSq := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hp' := hPsub hp
    simp only [unitSq, mem_ofPred_eq, φ, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.measurableEquivRealProd_symm_apply]
    exact ⟨by linarith [hp'.1.1], by linarith [hp'.1.2], by linarith [hp'.2.1], by linarith [hp'.2.2]⟩
  have hFsub' : φ '' F1 ⊆ unitSq := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hp' := hFsub hp
    simp only [unitSq, mem_ofPred_eq, φ, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.measurableEquivRealProd_symm_apply]
    exact ⟨by linarith [hp'.1.1], by linarith [hp'.1.2], by linarith [hp'.2.1], by linarith [hp'.2.2]⟩
  refine ⟨P, F, hφ_emb.measurableSet_image.mpr hP1m,
    (hφ_emb.measurableSet_image.mpr hF1m).inter measurableSet_openUnitSq,
    hPsub', inter_subset_right, ?_, ?_, ?_⟩
  · -- volume P ≤ ofReal ε
    calc volume P = ENNReal.ofReal ((1 / 4 : ℝ) ^ 2) * volume P1 := affine_map_volume (1 / 4) (by norm_num) _ P1
      _ = ENNReal.ofReal (1 / 16) * volume P₀ := by rw [hP1vol]; norm_num
      _ ≤ ENNReal.ofReal (1 / 16) * ENNReal.ofReal (16 * ε) := by gcongr
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  · -- volume F = ofReal (1 / 256)
    have hdiff0 : volume ((φ '' F1) \ openUnitSq) = 0 :=
      measure_mono_null (sdiff_subset_sdiff_left hFsub') volume_unitSq_diff_open
    have heq : volume F = volume (φ '' F1) := by
      have h1 := measure_inter_add_sdiff (μ := volume) (φ '' F1) measurableSet_openUnitSq
      rw [hdiff0, add_zero] at h1
      exact h1
    rw [heq, affine_map_volume (1 / 4) (by norm_num) _ F1, hF1vol, hFvol,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  · -- rect property
    rintro z ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, _⟩
    obtain ⟨u, c, a, b, ha0, ha2, hb0, hb1, hmem, hdens⟩ := hrect p hp
    refine ⟨u, φ c, (1 / 4) * a, (1 / 4) * b, by positivity, by linarith, by positivity, by linarith, ?_, ?_⟩
    · rw [← affine_map_rect (1 / 4) (by norm_num) ⟨3 / 4, 0⟩ c u a b]
      exact mem_image_of_mem φ hmem
    · have himg : rect (φ c) u ((1 / 4) * a) ((1 / 4) * b) ∩ P =
          φ '' (rect c u a b ∩ P1) := by
        rw [← affine_map_rect (1 / 4) (by norm_num) ⟨3 / 4, 0⟩ c u a b,
          image_inter hφ_inj]
      rw [himg, affine_map_volume (1 / 4) (by norm_num) _ (rect c u a b ∩ P1),
        ← affine_map_rect (1 / 4) (by norm_num) ⟨3 / 4, 0⟩ c u a b,
        affine_map_volume (1 / 4) (by norm_num) _ (rect c u a b)]
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (1 / 16)), mul_assoc]
      gcongr

-- Unconditional failure of Diff p Set.univ for ALL p : ℝ≥0∞
theorem not_diff_univ (p : ℝ≥0∞) : ¬ Diff p Set.univ := by
  have htile : ∀ n : ℕ, ∃ E G : Set ℂ,
      MeasurableSet E ∧ MeasurableSet G ∧
      E ⊆ unitSq ∧ G ⊆ unitSq ∧
      volume E ≤ ENNReal.ofReal (1 / (1024 * (2 : ℝ) ^ (n + 1))) ∧
      volume G = ENNReal.ofReal (1 / 256) ∧
      ∀ z ∈ G, ∃ (u : Circle) (c : ℂ) (a b : ℝ),
        0 < a ∧ 0 < b ∧ z ∈ rect c u a b ∧
        Metric.diam (rect c u a b) ≤ 2 / ((n : ℝ) + 1) ∧
        ENNReal.ofReal (1 / 16) * volume (rect c u a b) ≤ volume (rect c u a b ∩ E) := by
    intro n
    set m : ℕ := n + 1
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    set r : ℝ := (m : ℝ)⁻¹
    have hrpos : 0 < r := inv_pos.mpr hmpos
    have hε : (0 : ℝ) < 1 / (1024 * (2 : ℝ) ^ (n + 1)) := by positivity
    obtain ⟨P, F, hPm, hFm, hPsub, hFsub, hPvol, hFvol, hrect⟩ := perron_sprout_unit hε
    set ψ : Fin m × Fin m → ℂ → ℂ := fun ij z =>
      (r : ℂ) * z + ⟨(ij.1.1 : ℝ) / m, (ij.2.1 : ℝ) / m⟩
    have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    have hψ_inj : ∀ ij, Function.Injective (ψ ij) := fun ij z₁ z₂ h =>
      mul_left_cancel₀ hrc0 (add_right_cancel h)
    have hψ_emb : ∀ ij, MeasurableEmbedding (ψ ij) := fun ij => by
      let hhomeo : Homeomorph ℂ ℂ :=
        (Homeomorph.mulLeft₀ (r : ℂ) hrc0).trans (Homeomorph.addRight ⟨(ij.1.1 : ℝ) / m, (ij.2.1 : ℝ) / m⟩)
      exact hhomeo.measurableEmbedding
    set E := ⋃ ij : Fin m × Fin m, ψ ij '' P
    set G := ⋃ ij : Fin m × Fin m, ψ ij '' F
    refine ⟨E, G,
      MeasurableSet.iUnion fun ij => (hψ_emb ij).measurableSet_image.mpr hPm,
      MeasurableSet.iUnion fun ij => (hψ_emb ij).measurableSet_image.mpr hFm,
      ?_, ?_, ?_, ?_, ?_⟩
    · -- E ⊆ unitSq
      refine iUnion_subset fun ij => ?_
      rintro _ ⟨z, hz, rfl⟩
      have hz' := hPsub hz
      simp only [unitSq, mem_ofPred_eq, ψ, Complex.add_re, Complex.add_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      have hi1 : (ij.1.1 : ℝ) + 1 ≤ m := by exact_mod_cast ij.1.2
      have hj1 : (ij.2.1 : ℝ) + 1 ≤ m := by exact_mod_cast ij.2.2
      have hi0 : (0 : ℝ) ≤ ij.1.1 := Nat.cast_nonneg _
      have hj0 : (0 : ℝ) ≤ ij.2.1 := Nat.cast_nonneg _
      refine ⟨by nlinarith [hz'.1, div_nonneg hi0 hmpos.le], ?_,
        by nlinarith [hz'.2.2.1, div_nonneg hj0 hmpos.le], ?_⟩
      · dsimp [r]; rw [← div_eq_inv_mul, ← add_div, div_le_one hmpos]; linarith [hz'.2.1]
      · dsimp [r]; rw [← div_eq_inv_mul, ← add_div, div_le_one hmpos]; linarith [hz'.2.2.2]
    · -- G ⊆ unitSq
      refine iUnion_subset fun ij => ?_
      rintro _ ⟨z, hz, rfl⟩
      have hz' := hFsub hz
      simp only [unitSq, mem_ofPred_eq, ψ, Complex.add_re, Complex.add_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      have hi1 : (ij.1.1 : ℝ) + 1 ≤ m := by exact_mod_cast ij.1.2
      have hj1 : (ij.2.1 : ℝ) + 1 ≤ m := by exact_mod_cast ij.2.2
      have hi0 : (0 : ℝ) ≤ ij.1.1 := Nat.cast_nonneg _
      have hj0 : (0 : ℝ) ≤ ij.2.1 := Nat.cast_nonneg _
      refine ⟨by nlinarith [hz'.1, div_nonneg hi0 hmpos.le], ?_,
        by nlinarith [hz'.2.2.1, div_nonneg hj0 hmpos.le], ?_⟩
      · dsimp [r]; rw [← div_eq_inv_mul, ← add_div, div_le_one hmpos]; linarith [hz'.2.1]
      · dsimp [r]; rw [← div_eq_inv_mul, ← add_div, div_le_one hmpos]; linarith [hz'.2.2.2]
    · -- volume E ≤ ofReal ε
      calc volume E ≤ ∑ ij : Fin m × Fin m, volume (ψ ij '' P) := measure_iUnion_fintype_le _ _
        _ = ∑ _ij : Fin m × Fin m, ENNReal.ofReal (r ^ 2) * volume P := by
            congr 1; ext ij; exact affine_map_volume r hrpos _ P
        _ ≤ ∑ _ij : Fin m × Fin m,
              ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (1 / (1024 * (2 : ℝ) ^ (n + 1))) :=
            Finset.sum_le_sum fun _ _ => by gcongr
        _ = ENNReal.ofReal (1 / (1024 * (2 : ℝ) ^ (n + 1))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp [r]; push_cast; field_simp
    · -- volume G = ofReal (1 / 256)
      have hdisj : Pairwise fun ij₁ ij₂ : Fin m × Fin m => Disjoint (ψ ij₁ '' F) (ψ ij₂ '' F) := by
        intro ij₁ ij₂ hne
        rw [Set.disjoint_left]
        rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
        have hz₁' := hFsub hz₁
        have hz₂' := hFsub hz₂
        have hre : r * z₁.re + (ij₁.1.1 : ℝ) / m = r * z₂.re + (ij₂.1.1 : ℝ) / m := by
          have := congrArg Complex.re heq
          simpa [ψ] using this.symm
        have him : r * z₁.im + (ij₁.2.1 : ℝ) / m = r * z₂.im + (ij₂.2.1 : ℝ) / m := by
          have := congrArg Complex.im heq
          simpa [ψ] using this.symm
        have hre' : z₁.re + (ij₁.1.1 : ℝ) = z₂.re + (ij₂.1.1 : ℝ) := by
          have := congrArg (· * (m : ℝ)) hre
          dsimp [r] at this
          field_simp [hmpos.ne'] at this
          linarith
        have him' : z₁.im + (ij₁.2.1 : ℝ) = z₂.im + (ij₂.2.1 : ℝ) := by
          have := congrArg (· * (m : ℝ)) him
          dsimp [r] at this
          field_simp [hmpos.ne'] at this
          linarith
        have h1eq : ij₁.1 = ij₂.1 := by
          apply Fin.ext
          by_contra hne1
          rcases lt_or_gt_of_ne hne1 with hlt | hlt
          · have : (ij₁.1.1 : ℝ) + 1 ≤ ij₂.1.1 := by exact_mod_cast hlt
            linarith [hz₁'.2.1, hz₂'.1]
          · have : (ij₂.1.1 : ℝ) + 1 ≤ ij₁.1.1 := by exact_mod_cast hlt
            linarith [hz₂'.2.1, hz₁'.1]
        have h2eq : ij₁.2 = ij₂.2 := by
          apply Fin.ext
          by_contra hne2
          rcases lt_or_gt_of_ne hne2 with hlt | hlt
          · have : (ij₁.2.1 : ℝ) + 1 ≤ ij₂.2.1 := by exact_mod_cast hlt
            linarith [hz₁'.2.2.2, hz₂'.2.2.1]
          · have : (ij₂.2.1 : ℝ) + 1 ≤ ij₁.2.1 := by exact_mod_cast hlt
            linarith [hz₂'.2.2.2, hz₁'.2.2.1]
        exact hne (Prod.ext h1eq h2eq)
      rw [measure_iUnion hdisj (fun ij => (hψ_emb ij).measurableSet_image.mpr hFm), tsum_fintype]
      have hterm : ∀ ij : Fin m × Fin m, volume (ψ ij '' F) = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (1 / 256) :=
        fun ij => by rw [affine_map_volume r hrpos _ F, hFvol]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [r]; push_cast; field_simp
    · -- rect property for z ∈ G
      rintro z hz
      simp only [G, mem_iUnion] at hz
      rcases hz with ⟨ij, z₀, hz₀, rfl⟩
      obtain ⟨u, c, a, b, ha0, ha12, hb0, hb14, hmem, hdens⟩ := hrect z₀ hz₀
      refine ⟨u, ψ ij c, r * a, r * b, by positivity, by positivity, ?_, ?_, ?_⟩
      · rw [← affine_map_rect r hrpos _ c u a b]
        exact mem_image_of_mem (ψ ij) hmem
      · calc Metric.diam (rect (ψ ij c) u (r * a) (r * b))
            ≤ 2 * (r * a + r * b) := rect_diam_le _ _ (by positivity) (by positivity)
          _ ≤ 2 / ((n : ℝ) + 1) := by
              have hle : a + b ≤ 1 := by linarith
              have hm_eq : (m : ℝ) = (n : ℝ) + 1 := by push_cast [m]; ring
              rw [← hm_eq, div_eq_mul_inv]
              dsimp [r]; nlinarith
      · have hsub : ψ ij '' (rect c u a b ∩ P) ⊆
            rect (ψ ij c) u (r * a) (r * b) ∩ E := by
          rw [image_inter (hψ_inj ij), affine_map_rect r hrpos _ c u a b]
          exact inter_subset_inter_right _ (subset_iUnion (fun ij' => ψ ij' '' P) ij)
        calc ENNReal.ofReal (1 / 16) * volume (rect (ψ ij c) u (r * a) (r * b))
            = ENNReal.ofReal (1 / 16) * (ENNReal.ofReal (r ^ 2) * volume (rect c u a b)) := by
              rw [← affine_map_rect r hrpos _ c u a b, affine_map_volume r hrpos]
          _ = ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (1 / 16) * volume (rect c u a b)) := by ring
          _ ≤ ENNReal.ofReal (r ^ 2) * volume (rect c u a b ∩ P) := by gcongr
          _ = volume (ψ ij '' (rect c u a b ∩ P)) := (affine_map_volume r hrpos _ _).symm
          _ ≤ volume (rect (ψ ij c) u (r * a) (r * b) ∩ E) := measure_mono hsub
  choose E G hEm hGm hEsub hGsub hEvol hGvol hGrect using htile
  set U : Set ℂ := ⋃ n : ℕ, E n
  set tailG : ℕ → Set ℂ := fun N => ⋃ n ≥ N, G n
  set Ginf : Set ℂ := ⋂ N : ℕ, tailG N
  have hUm : MeasurableSet U := MeasurableSet.iUnion hEm
  have hUsub : U ⊆ unitSq := iUnion_subset hEsub
  have hUvol : volume U ≤ ENNReal.ofReal (1 / 1024) := by
    have heq : (fun n : ℕ => 1 / (1024 * (2 : ℝ) ^ (n + 1))) =
        fun n => (1 / 2048 : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n; rw [pow_succ, one_div_pow]; ring
    calc volume U ≤ ∑' n : ℕ, volume (E n) := measure_iUnion_le E
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (1 / (1024 * (2 : ℝ) ^ (n + 1))) := ENNReal.tsum_le_tsum hEvol
      _ = ENNReal.ofReal (∑' n : ℕ, 1 / (1024 * (2 : ℝ) ^ (n + 1))) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
          rw [heq]
          exact summable_geometric_two.mul_left _
      _ = ENNReal.ofReal (1 / 1024) := by
          congr 1; rw [heq, tsum_mul_left, tsum_geometric_two]; norm_num
  have hGvol_ge : ENNReal.ofReal (1 / 256) ≤ volume Ginf := by
    have hanti : Antitone tailG := by
      intro M N hMN
      exact biUnion_subset_biUnion_left fun n hn => le_trans hMN hn
    have hmeas : ∀ N, NullMeasurableSet (tailG N) volume := fun N =>
      (MeasurableSet.biUnion (Set.to_countable _) fun n _ => hGm n).nullMeasurableSet
    have hfin : volume (tailG 0) ≠ ⊤ := by
      have hsub : tailG 0 ⊆ unitSq := iUnion₂_subset fun n _ => hGsub n
      exact ne_top_of_le_ne_top (by rw [volume_unitSq]; exact ENNReal.one_ne_top) (measure_mono hsub)
    rw [hanti.measure_iInter hmeas ⟨0, hfin⟩]
    refine le_iInf fun N => ?_
    calc ENNReal.ofReal (1 / 256) = volume (G N) := (hGvol N).symm
      _ ≤ volume (tailG N) := measure_mono (subset_biUnion_of_mem (le_refl N))
  have hpos : 0 < volume (Ginf \ U) := by
    have h1 : volume Ginf ≤ volume (Ginf \ U) + volume U := by
      calc volume Ginf ≤ volume ((Ginf \ U) ∪ U) := measure_mono (subset_sdiff_union Ginf U)
        _ ≤ volume (Ginf \ U) + volume U := measure_union_le _ _
    by_contra h0
    have hzero : volume (Ginf \ U) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hzero, zero_add] at h1
    have hbad : ENNReal.ofReal (1 / 256) ≤ ENNReal.ofReal (1 / 1024) := hGvol_ge.trans (h1.trans hUvol)
    have : (1 / 256 : ℝ) ≤ 1 / 1024 :=
      (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hbad
    norm_num at this
  -- Apply Diff p Set.univ to f = U.indicator 1
  intro hdiff
  set f : ℂ → ℝ := U.indicator (fun _ => (1 : ℝ))
  have hUfin : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUvol
  have hf_lp : MemLp f p volume := memLp_indicator_const p hUm (1 : ℝ) (Or.inr hUfin)
  have hae := hdiff f hf_lp
  have hex : ∃ x ∈ Ginf \ U, ∀ ε > 0, ∃ δ > 0,
      ∀ u ∈ (Set.univ : Set Circle), ∀ c : ℂ, ∀ a b : ℝ,
        0 < a → 0 < b → x ∈ rect c u a b → Metric.diam (rect c u a b) ≤ δ →
        |(⨍ z in rect c u a b, f z) - f x| < ε := by
    by_contra hall
    have hsub : Ginf \ U ⊆ {x : ℂ | ¬ ∀ ε > 0, ∃ δ > 0,
        ∀ u ∈ (Set.univ : Set Circle), ∀ c : ℂ, ∀ a b : ℝ,
          0 < a → 0 < b → x ∈ rect c u a b → Metric.diam (rect c u a b) ≤ δ →
          |(⨍ z in rect c u a b, f z) - f x| < ε} := fun x hx h => hall ⟨x, hx, h⟩
    exact hpos.ne' (measure_mono_null hsub hae)
  obtain ⟨x, ⟨hxG, hxU⟩, hxdiff⟩ := hex
  obtain ⟨δ, hδ, hδprop⟩ := hxdiff (1 / 16) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hxN : x ∈ tailG N := mem_iInter.mp hxG N
  simp only [tailG, mem_iUnion] at hxN
  obtain ⟨n, hnN, hxn⟩ := hxN
  obtain ⟨u, c, a, b, ha0, hb0, hxR, hdiam, hdens⟩ := hGrect n x hxn
  have hdiamδ : Metric.diam (rect c u a b) ≤ δ := by
    calc Metric.diam (rect c u a b) ≤ 2 / ((n : ℝ) + 1) := hdiam
      _ ≤ 2 / (N : ℝ) := by
          have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN
          have hle : (N : ℝ) ≤ (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
            linarith
          exact div_le_div_of_nonneg_left (by norm_num) hNpos hle
      _ ≤ δ := by
          have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN
          rw [div_le_iff₀ hNpos]
          rw [div_lt_iff₀ hδ] at hN
          linarith
  have hlt := hδprop u (mem_univ u) c a b ha0 hb0 hxR hdiamδ
  have hfx : f x = 0 := indicator_of_notMem hxU _
  rw [hfx, sub_zero] at hlt
  have havg : 1 / 16 ≤ ⨍ z in rect c u a b, f z := by
    rw [setAverage_eq, smul_eq_mul, measureReal_def]
    have hint : ∫ z in rect c u a b, f z = (volume (rect c u a b ∩ U)).toReal := by
      dsimp [f]
      rw [integral_indicator hUm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        Measure.restrict_apply hUm, inter_comm]
    rw [hint]
    have hRvol : volume (rect c u a b) = ENNReal.ofReal (4 * a * b) := rect_volume c u ha0.le hb0.le
    have hRpos : 0 < (volume (rect c u a b)).toReal := by
      rw [hRvol, ENNReal.toReal_ofReal (by positivity)]; positivity
    have hRne : volume (rect c u a b) ≠ ⊤ := by rw [hRvol]; exact ENNReal.ofReal_ne_top
    have hIU_ne : volume (rect c u a b ∩ U) ≠ ⊤ :=
      ne_top_of_le_ne_top hRne (measure_mono inter_subset_left)
    have hdensU : ENNReal.ofReal (1 / 16) * volume (rect c u a b) ≤ volume (rect c u a b ∩ U) :=
      hdens.trans (measure_mono (inter_subset_inter_right _ (subset_iUnion E n)))
    have htoReal := ENNReal.toReal_mono hIU_ne hdensU
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at htoReal
    rw [inv_mul_eq_div, le_div_iff₀ hRpos]
    linarith
  have habs : 1 / 16 ≤ |⨍ z in rect c u a b, f z| := havg.trans (le_abs_self _)
  linarith


end OMA.P_mo_316075_c3

theorem OMA.solution : type_of% @OMA.S_mo_316075_c3.main := by
  open OMA.S_mo_316075_c3 OMA.P_mo_316075_c3 in
  intro p hp1 hptop
  have h1 : Diff p {1} := diff_one hp1 hptop
  have huniv : ¬ Diff p Set.univ := not_diff_univ p
  exact ⟨h1, fun _ hΘ => diff_finite_of_one h1 hΘ, huniv, not_exists_maximal h1 huniv⟩
