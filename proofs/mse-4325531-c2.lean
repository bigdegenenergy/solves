import OMAStatements.S_mse_4325531_c2

open OMA.S_mse_4325531_c2
open MeasureTheory Set
open scoped ENNReal NNReal

private theorem null_of_smz {A : Set ℝ} (h : StrongMeasureZero A) : volume A = 0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let δ : ℕ → ℝ := fun n => ε * (1 / 2 : ℝ) ^ (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by
    dsimp [δ]
    positivity
  obtain ⟨a, b, hab, hcover⟩ := h δ hδ
  have hs : HasSum δ (ε : ℝ) := by
    have hg := hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℝ)) (by norm_num)
    have heq : δ = fun n : ℕ => ((ε : ℝ) * (1 / 2)) * (1 / 2) ^ n := by
      funext n
      simp only [δ, pow_succ]
      ring
    rw [heq]
    have hh := hg.mul_left ((ε : ℝ) * (1 / 2))
    have hv : ((ε : ℝ) * (1 / 2)) * (1 - 1 / 2)⁻¹ = (ε : ℝ) := by
      norm_num <;> ring
    rw [hv] at hh
    exact hh
  calc
    volume A ≤ volume (⋃ n, Icc (a n) (b n)) := measure_mono hcover
    _ ≤ ∑' n, volume (Icc (a n) (b n)) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal (δ n) := by
      exact ENNReal.tsum_le_tsum fun n => by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_le_ofReal (hab n).2.le
    _ = 0 + ε := by
      rw [zero_add, ← ENNReal.ofReal_tsum_of_nonneg (fun n => (hδ n).le) hs.summable,
        hs.tsum_eq, ENNReal.ofReal_coe_nnreal]

private theorem smz_countable {A : Set ℝ} (h : A.Countable) : StrongMeasureZero A := by
  intro δ hδ
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, fun _ => 0, fun n => by simpa using hδ n, empty_subset _⟩
  obtain ⟨f, hf⟩ := h.exists_eq_range hne
  refine ⟨f, f, fun n => ⟨le_rfl, by simpa using hδ n⟩, ?_⟩
  rw [hf]
  rintro _ ⟨n, rfl⟩
  exact mem_iUnion.mpr ⟨n, le_rfl, le_rfl⟩

private theorem smz_image {A : Set ℝ} {f : ℝ → ℝ}
    (h : StrongMeasureZero A) (hf : UniformContinuousOn f A) :
    StrongMeasureZero (f '' A) := by
  classical
  intro δ hδ
  have hchoose (n : ℕ) := (Metric.uniformContinuousOn_iff.mp hf) (δ n / 3)
    (div_pos (hδ n) (by norm_num))
  choose η hη hlocal using hchoose
  obtain ⟨a, b, hab, hcover⟩ := h η hη
  let x : ℕ → ℝ := fun n =>
    if he : (A ∩ Icc (a n) (b n)).Nonempty then he.choose else 0
  refine ⟨fun n => f (x n) - δ n / 3, fun n => f (x n) + δ n / 3,
    fun n => ⟨by linarith [hδ n], by linarith [hδ n]⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨n, hyn⟩ := mem_iUnion.mp (hcover hy)
  have he : (A ∩ Icc (a n) (b n)).Nonempty := ⟨y, hy, hyn⟩
  have hx : x n ∈ A ∩ Icc (a n) (b n) := by simpa [x, he] using he.choose_spec
  have hd : dist y (x n) < η n := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hyn.1, hx.2.2, (hab n).2],
      by linarith [hyn.2, hx.2.1, (hab n).2]⟩
  have hdist := hlocal n y hy (x n) hx.1 hd
  rw [Real.dist_eq, abs_lt] at hdist
  exact mem_iUnion.mpr ⟨n, by constructor <;> linarith [hdist.1, hdist.2]⟩

private theorem cantor_in_borel {A : Set ℝ} (hA : MeasurableSet A) (hn : ¬ A.Countable) :
    ∃ e : (ℕ → Bool) → ℝ, range e ⊆ A ∧ Continuous e ∧ Function.Injective e := by
  let t₀ : TopologicalSpace ℝ := inferInstance
  obtain ⟨t, hle, ht, hc, _⟩ := hA.isClopenable
  letI : TopologicalSpace ℝ := t
  letI : PolishSpace ℝ := ht
  obtain ⟨e, heA, hec, hei⟩ := hc.exists_nat_bool_injection_of_not_countable hn
  have hi : @Continuous ℝ ℝ t t₀ id := continuous_id_iff_le.mpr hle
  exact ⟨e, heA, @Continuous.comp (ℕ → Bool) ℝ ℝ _ t t₀ e id hi hec, hei⟩

theorem OMA.solution : type_of% @OMA.S_mse_4325531_c2.main := by
  classical
  refine ⟨fun _ => null_of_smz, fun A hA => ⟨?_, smz_countable⟩⟩
  intro h
  by_contra hn
  obtain ⟨e, heA, hec, hei⟩ := cantor_in_borel hA hn
  let B : Set ℝ := range e
  have he := (hec.isClosedEmbedding hei).isEmbedding
  let φ := he.toHomeomorph
  let g : (ℕ → Bool) → ℝ := fun z => Real.fromBinary z
  have hg : Continuous g := continuous_subtype_val.comp Real.fromBinary_continuous
  have hB : IsCompact B := isCompact_range hec
  let f : ℝ → ℝ := fun x => if hx : x ∈ B then g (φ.symm ⟨x, hx⟩) else 0
  have hf : ContinuousOn f B := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hg.comp φ.symm.continuous using 1
    ext x
    simp [Set.domRestrict, f, x.property]
  have him : f '' B = Icc (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [f, hx, g] using (Real.fromBinary (φ.symm ⟨x, hx⟩)).property
    · intro hy
      obtain ⟨z, hz⟩ := Real.fromBinary_surjective ⟨y, hy⟩
      refine ⟨e z, mem_range_self z, ?_⟩
      have hx : e z ∈ B := mem_range_self z
      simpa [f, hx, φ, g] using congrArg Subtype.val hz
  have hsm : StrongMeasureZero B := fun δ hδ => by
    obtain ⟨a, b, hab, ha⟩ := h δ hδ
    exact ⟨a, b, hab, heA.trans ha⟩
  have hz := null_of_smz (smz_image hsm (hB.uniformContinuousOn_of_continuous hf))
  rw [him, Real.volume_Icc] at hz
  norm_num at hz
