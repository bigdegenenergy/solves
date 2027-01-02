import OMAStatements.S_arxiv_2308_02649_c2

open MeasureTheory Matrix OMA.S_arxiv_2308_02649_c2

namespace OMA.P_arxiv_2308_02649_c2
open Topology Filter

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem diagPair_mul (a b c d : GL (Fin n) ℚ_[p]) :
    diagPair a b * diagPair c d = diagPair (a * c) (b * d) := by
  apply Units.ext
  simp [diagPair, fromBlocks_multiply]

theorem diagPair_unip (y : GL (Fin n) ℚ_[p]) (X : Matrix (Fin n) (Fin n) ℚ_[p]) :
    diagPair y 1 * unip X = diagPair 1 1 * unip (y.val * X) * diagPair y 1 := by
  apply Units.ext
  simp [diagPair, unip, fromBlocks_multiply]

theorem unip_zero : (unip 0 : G p n) = 1 := by
  apply Units.ext
  simp [unip]

theorem key_mul (x A B : GL (Fin n) ℚ_[p]) (X : Matrix (Fin n) (Fin n) ℚ_[p]) :
    diagPair x 1 * (unip X * diagPair A B) =
      diagPair 1 1 * unip (x.val * X) *
        (diagPair B B * unip 0 * diagPair (B⁻¹ * x * A) 1) := by
  rw [unip_zero, mul_one, diagPair_mul, ← mul_assoc, diagPair_unip, mul_assoc, diagPair_mul]
  congr 2 <;> group

/-- diagonal elements -/
noncomputable def dg (f : Fin n → ℚ_[p]ˣ) : GL (Fin n) ℚ_[p] where
  val := diagonal fun i => (f i).val
  inv := diagonal fun i => ((f i)⁻¹).val
  val_inv := by simp [diagonal_mul_diagonal]
  inv_val := by simp [diagonal_mul_diagonal]

theorem dg_comm (f g : Fin n → ℚ_[p]ˣ) : dg f * dg g = dg g * dg f := by
  apply Units.ext
  simp [dg, diagonal_mul_diagonal, mul_comm]

theorem dg_det (f : Fin n → ℚ_[p]ˣ) : GeneralLinearGroup.det (dg f) = ∏ i, f i := by
  apply Units.ext
  simp [dg, GeneralLinearGroup.val_det_apply]

noncomputable def pu (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

noncomputable def ee (p : ℕ) [Fact p.Prime] (c : Composition (n + n)) (β : ℕ) (a : Fin n ⊕ Fin n) :
    ℚ_[p]ˣ := (pu p ^ (c.length - 1 - blockOf c a)) ^ β

theorem tP_pow (c : Composition (n + n)) (β : ℕ) :
    tP p c ^ β = diagPair (dg fun i => ee p c β (Sum.inl i)) (dg fun i => ee p c β (Sum.inr i)) := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  simp only [tP, diagPair, dg, diagonal_pow, fromBlocks_diagonal]
  congr 1
  funext a
  rcases a with i | i <;> simp [ee, pu]

/-- conditions for the small group of `GL_n` -/
def small (k : GL (Fin n) ℚ_[p]) : Prop :=
  (∀ i j, ‖k.val i j‖ ≤ 1) ∧ (∀ i j, ‖k.inv i j‖ ≤ 1) ∧ ∀ i j : Fin n, j < i → ‖k.val i j‖ < 1

theorem one_entry (i j : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem one_entry_lt (i j : Fin n) (h : j < i) :
    ‖(1 : Matrix (Fin n) (Fin n) ℚ_[p]) i j‖ < 1 := by
  rw [Matrix.one_apply, if_neg h.ne']; simp

theorem small_mem (k : GL (Fin n) ℚ_[p]) (hk : small k) : diagPair k 1 ∈ iwahori p n := by
  obtain ⟨h1, h2, h3⟩ := hk
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · exact h1 i j
    · simp [diagPair]
    · simp [diagPair]
    · exact one_entry i j
  · rintro (i | i) (j | j)
    · exact h2 i j
    · simp [diagPair]
    · simp [diagPair]
    · exact one_entry i j
  · rintro (i | i) (j | j) h
    · exact h3 i j (show j.val < i.val from h)
    · simp [diagPair]
    · simp [diagPair]
    · exact one_entry_lt i j (by simpa using h)

theorem unip_mem (X : Matrix (Fin n) (Fin n) ℚ_[p]) (hX : ∀ i j, ‖X i j‖ ≤ 1) :
    unip X ∈ iwahori p n := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · exact one_entry i j
    · exact hX i j
    · simp [unip]
    · exact one_entry i j
  · rintro (i | i) (j | j)
    · exact one_entry i j
    · simpa [unip] using hX i j
    · simp [unip]
    · exact one_entry i j
  · rintro (i | i) (j | j) h
    · exact one_entry_lt i j (show j.val < i.val from h)
    · exfalso
      rw [Fin.lt_def] at h
      simp at h
      omega
    · simp [unip]
    · exact one_entry_lt i j (by simpa using h)

theorem small_nhds : ∀ᶠ k : GL (Fin n) ℚ_[p] in 𝓝 1, small k := by
  have o1 : IsOpen {z : ℚ_[p] | ‖z‖ ≤ 1} := by
    have := IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero
    convert this using 1
    ext z; simp
  have o2 : IsOpen {z : ℚ_[p] | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
  have c1 : ∀ i j, Continuous fun k : GL (Fin n) ℚ_[p] => k.val i j := fun i j =>
    Units.continuous_val.matrix_elem i j
  have c2 : ∀ i j, Continuous fun k : GL (Fin n) ℚ_[p] => k.inv i j := fun i j =>
    (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) ℚ_[p])).matrix_elem i j
  refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
  · refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    exact (c1 i j).continuousAt (o1.mem_nhds (by exact one_entry i j))
  · refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    exact (c2 i j).continuousAt (o1.mem_nhds (by exact one_entry i j))
  · refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h => ?_
    exact (c1 i j).continuousAt (o2.mem_nhds (by exact one_entry_lt i j h))

theorem cont_of_inv {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (f : H → ℂ)
    (P : H → Prop) (hP : ∀ᶠ k in 𝓝 1, P k) (h : ∀ x k, P k → f (x * k) = f x) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h1 : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    have := (continuous_const_mul x⁻¹).tendsto x
    simpa using this
  have h2 : ∀ᶠ y in 𝓝 x, f y = f x := by
    filter_upwards [h1.eventually hP] with y hy
    have := h x _ hy
    simpa using this
  exact (continuousAt_const (y := f x)).congr (h2.mono fun y hy => hy.symm)

theorem psi_int (ψ : AddChar ℚ_[p] ℂ) (hψ : HasConductorZp ψ) (y : ℚ_[p]) (hy : ‖y‖ ≤ 1) :
    ψ y = 1 := by
  have := (hψ 1).2 (by simp) y hy
  simpa using this

theorem psi_cont (ψ : AddChar ℚ_[p] ℂ) (hψ : HasConductorZp ψ) : Continuous ψ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h2 : ∀ᶠ y in 𝓝 x, ψ y = ψ x := by
    filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
    have h3 : ψ (y - x) = 1 := psi_int ψ hψ _ (by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hy).le)
    calc ψ y = ψ (x + (y - x)) := by congr 1; ring
      _ = ψ x := by rw [AddChar.map_add_eq_mul, h3, mul_one]
  exact (continuousAt_const (y := ψ x)).congr (h2.mono fun y hy => hy.symm)

theorem chi_cont (χ : ℚ_[p]ˣ →* ℂˣ) (β : ℕ) (hχ : HasConductor χ β) :
    Continuous fun x => (χ x : ℂ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine cont_of_inv _ (fun x => ‖x.val‖ = 1 ∧ ‖x.val - 1‖ ≤ (p : ℝ) ^ (-(β : ℤ))) ?_ ?_
  · have h : Tendsto (fun x : ℚ_[p]ˣ => x.val) (𝓝 1) (𝓝 1) := by
      have := (Units.continuous_val (M := ℚ_[p])).tendsto 1
      simpa using this
    filter_upwards [h (Metric.ball_mem_nhds 1 one_pos),
      h (Metric.ball_mem_nhds 1 (zpow_pos hp (-(β : ℤ))))] with x h1 h2
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at h1 h2
    refine ⟨?_, h2.le⟩
    have := Padic.norm_eq_of_norm_sub_lt_right (p := p) (z1 := x.val) (z2 := 1) (by simpa using h1)
    simpa using this
  · intro x k hk
    have := hχ.1 k hk.1 hk.2
    simp [this]

theorem compact_aux (r : ℝ) (hr : r ≠ 0) :
    IsCompact {x : GL (Fin n) ℚ_[p] | (∀ i j, ‖x.val i j‖ ≤ 1) ∧ ‖x.val.det‖ = r} := by
  let S : Set (Matrix (Fin n) (Fin n) ℚ_[p]) := {M | (∀ i j, ‖M i j‖ ≤ 1) ∧ ‖M.det‖ = r}
  have hS : IsCompact S := by
    have h1 : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n =>
        Metric.closedBall (0 : ℚ_[p]) 1) :=
      isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_closedBall (0 : ℚ_[p]) 1
    have h2 : IsClosed {M : Matrix (Fin n) (Fin n) ℚ_[p] | ‖M.det‖ = r} :=
      isClosed_eq (continuous_id.matrix_det.norm) continuous_const
    have e : S = {M : Matrix (Fin n) (Fin n) ℚ_[p] | (M : Fin n → Fin n → ℚ_[p]) ∈
        (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n =>
          Metric.closedBall (0 : ℚ_[p]) 1)} ∩ {M | ‖M.det‖ = r} := by
      ext M
      constructor
      · rintro ⟨h, d⟩
        exact ⟨fun i _ j _ => by simpa using h i j, d⟩
      · rintro ⟨h, d⟩
        exact ⟨fun i j => by simpa using h i (Set.mem_univ i) j (Set.mem_univ j), d⟩
    rw [e]
    exact IsCompact.inter_right (X := Matrix (Fin n) (Fin n) ℚ_[p]) h1 h2
  have hdet : ∀ M : S, M.1.det ≠ 0 := fun M h => hr (by rw [← M.2.2, h, norm_zero])
  let g : S → GL (Fin n) ℚ_[p] := fun M =>
    ⟨M.1, M.1⁻¹, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet M)),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet M))⟩
  have hg : Continuous g := by
    refine Units.continuous_iff.2 ⟨continuous_subtype_val, ?_⟩
    change Continuous fun M : S => (M.1)⁻¹
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (Continuous.inv₀ continuous_subtype_val.matrix_det hdet).smul
      continuous_subtype_val.matrix_adjugate
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  convert isCompact_range hg using 1
  ext x
  constructor
  · intro hx
    exact ⟨⟨x.val, hx⟩, Units.ext rfl⟩
  · rintro ⟨M, rfl⟩
    exact M.2

theorem compact_aux2 (A B : GL (Fin n) ℚ_[p]) (r : ℝ) (hr : r ≠ 0) :
    IsCompact {x : GL (Fin n) ℚ_[p] | (∀ i j, ‖(B⁻¹ * x * A).val i j‖ ≤ 1) ∧
      ‖(GeneralLinearGroup.det x).val‖ = r} := by
  have hA : ‖A.val.det‖ ≠ 0 := norm_ne_zero_iff.2 (GeneralLinearGroup.det A).ne_zero
  have hB : ‖(B⁻¹).val.det‖ ≠ 0 := norm_ne_zero_iff.2 (GeneralLinearGroup.det B⁻¹).ne_zero
  have h := compact_aux (p := p) (n := n) (‖(B⁻¹).val.det‖ * r * ‖A.val.det‖)
    (mul_ne_zero (mul_ne_zero hB hr) hA)
  have h2 := ((Homeomorph.mulLeft B⁻¹).trans (Homeomorph.mulRight A)).isCompact_preimage.2 h
  convert h2 using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Homeomorph.trans_apply, Homeomorph.coe_mulLeft,
    Homeomorph.coe_mulRight]
  refine and_congr_right fun _ => ?_
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul]
  constructor
  · intro h; rw [← h]; rfl
  · intro h
    exact mul_left_cancel₀ hB (mul_right_cancel₀ hA h)

theorem int_zero [MeasurableSpace (GL (Fin n) ℚ_[p])] [BorelSpace (GL (Fin n) ℚ_[p])]
    (μ : Measure (GL (Fin n) ℚ_[p])) [μ.IsHaarMeasure] (J : GL (Fin n) ℚ_[p] → ℂ)
    (k : GL (Fin n) ℚ_[p]) (z : ℂ) (hz : z ≠ 1) (N : ℕ) (hN : 0 < N) (hzN : z ^ N = 1)
    (hJ : ∀ x, J (x * k) = z * J x) : ∫ x, J x ∂μ = 0 := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℚ_[p]) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℚ_[p]))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℚ_[p]) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℚ_[p]))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℚ_[p])ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (GL (Fin n) ℚ_[p]) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  let e := (Homeomorph.mulRight k).toMeasurableEquiv
  have h1 : ∫ y, J y ∂(μ.map e) = ∫ x, J (e x) ∂μ := integral_map_equiv e J
  have h2 : μ.map e = μ.map (· * k) := rfl
  have : IsFiniteMeasureOnCompacts (μ.map (· * k)) :=
    Measure.IsFiniteMeasureOnCompacts.map μ (Homeomorph.mulRight k)
  have h3 := Measure.isMulLeftInvariant_eq_smul (μ.map (· * k)) μ
  rw [h2, h3, integral_smul_nnreal_measure] at h1
  have h4 : ∫ x, J (e x) ∂μ = z * ∫ x, J x ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hJ)
  rw [h4] at h1
  by_contra hne
  set d := Measure.haarScalarFactor (μ.map (· * k)) μ
  have h5 : ((d : ℝ) : ℂ) = z := by
    apply mul_right_cancel₀ hne
    rw [← h1, NNReal.smul_def, Complex.real_smul]
  have h6 : (d : ℝ) ^ N = 1 := by
    rw [← h5] at hzN
    exact_mod_cast hzN
  have h7 : (d : ℝ) = 1 := (pow_eq_one_iff_of_nonneg d.2 hN.ne').1 h6
  exact hz (by rw [← h5, h7]; simp)

theorem blockOf_mono (c : Composition (n + n)) (a b : Fin n ⊕ Fin n)
    (h : finSumFinEquiv a ≤ finSumFinEquiv b) : blockOf c a ≤ blockOf c b := by
  unfold blockOf
  by_contra hlt
  push Not at hlt
  have h1 := c.lt_sizeUpTo_index_succ (finSumFinEquiv b)
  have h2 := c.sizeUpTo_index_le (finSumFinEquiv a)
  have h3 : c.sizeUpTo ((c.index (finSumFinEquiv b)).succ : ℕ) ≤
      c.sizeUpTo (c.index (finSumFinEquiv a)) := c.monotone_sizeUpTo (by simpa using hlt)
  have h4 : (finSumFinEquiv a : ℕ) ≤ finSumFinEquiv b := h
  omega

theorem block_eq {m : ℕ} (c : Composition ((m + 1) + (m + 1)))
    (h : ¬ parabolic p c ⊆ parabolicQ p (m + 1)) :
    blockOf c (Sum.inl (Fin.last m)) = blockOf c (Sum.inr 0) := by
  rw [Set.not_subset] at h
  obtain ⟨g, hg, hq⟩ := h
  simp only [parabolicQ, Set.mem_ofPred_eq, not_forall] at hq
  obtain ⟨i, j, hij⟩ := hq
  have h1 : blockOf c (Sum.inr i) ≤ blockOf c (Sum.inl j) := by
    by_contra hlt
    exact hij (hg _ _ (not_le.1 hlt))
  have h2 : blockOf c (Sum.inl j) ≤ blockOf c (Sum.inl (Fin.last m)) :=
    blockOf_mono c _ _ (by rw [Fin.le_def]; simp; omega)
  have h3 : blockOf c (Sum.inl (Fin.last m)) ≤ blockOf c (Sum.inr 0) :=
    blockOf_mono c _ _ (by rw [Fin.le_def]; simp)
  have h4 : blockOf c (Sum.inr 0) ≤ blockOf c (Sum.inr i) :=
    blockOf_mono c _ _ (by rw [Fin.le_def]; simp)
  omega

/-- The properties of `S φ` that are used. -/
structure Good (η : ℚ_[p]ˣ →* ℂˣ) (ψ : AddChar ℚ_[p] ℂ) (W : G p n → ℂ) : Prop where
  inv : ∀ k ∈ iwahori p n, ∀ g, W (g * k) = W g
  sh : ∀ (h : GL (Fin n) ℚ_[p]) (X : Matrix (Fin n) (Fin n) ℚ_[p]) (g : G p n),
    W (diagPair h h * unip X * g) = (η (GeneralLinearGroup.det h) : ℂ) * ψ (trace X) * W g

section good
variable {η : ℚ_[p]ˣ →* ℂˣ} {ψ : AddChar ℚ_[p] ℂ} {W : G p n → ℂ}

theorem F_supp (hψ : HasConductorZp ψ) (hW : Good η ψ W) (y : GL (Fin n) ℚ_[p])
    (hy : W (diagPair y 1) ≠ 0) (i j : Fin n) : ‖y.val i j‖ ≤ 1 := by
  refine (hψ _).1 fun t ht => ?_
  have h1 := hW.inv (unip (single j i t)) (unip_mem _ (fun a b => by
    rw [Matrix.single_apply]; split_ifs
    · exact ht
    · simp)) (diagPair y 1)
  rw [diagPair_unip, hW.sh, trace_mul_single] at h1
  simp only [map_one, Units.val_one, one_mul, op_smul_eq_mul] at h1
  exact mul_right_cancel₀ hy (by rw [h1, one_mul])

theorem F_inv (hW : Good η ψ W) (y k : GL (Fin n) ℚ_[p]) (hk : small k) :
    W (diagPair (y * k) 1) = W (diagPair y 1) := by
  have := hW.inv _ (small_mem k hk) (diagPair y 1)
  rwa [diagPair_mul, one_mul] at this

theorem F_cont (hW : Good η ψ W) : Continuous fun y : GL (Fin n) ℚ_[p] => W (diagPair y 1) :=
  cont_of_inv _ small small_nhds fun x k hk => F_inv hW x k hk

theorem formula (hW : Good η ψ W) (c : Composition (n + n)) (β : ℕ) (x : GL (Fin n) ℚ_[p]) :
    W (diagPair x 1 * (u p n * tP p c ^ β)) =
      ψ (trace (x.val * (-wLong p n))) *
        ((η (GeneralLinearGroup.det (dg fun i => ee p c β (Sum.inr i))) : ℂ) *
        W (diagPair ((dg fun i => ee p c β (Sum.inr i))⁻¹ * x * dg fun i => ee p c β (Sum.inl i)) 1)) := by
  rw [tP_pow, u, key_mul, hW.sh, hW.sh]
  simp

theorem integrand_cont (hψ : HasConductorZp ψ) (hW : Good η ψ W) (c : Composition (n + n)) (β : ℕ)
    (χ : ℚ_[p]ˣ →* ℂˣ) (γ : ℕ) (hχ : HasConductor χ γ) (s : ℂ) :
    Continuous (integrand χ (fun g => W (g * (u p n * tP p c ^ β))) s) := by
  have hd : Continuous fun x : GL (Fin n) ℚ_[p] => GeneralLinearGroup.det x :=
    GeneralLinearGroup.continuous_det
  unfold integrand
  refine (Continuous.mul ?_ ((chi_cont χ γ hχ).comp hd)).mul ?_
  · simp only [formula hW]
    refine ((psi_cont ψ hψ).comp ?_).mul (continuous_const.mul ((F_cont hW).comp ?_))
    · exact (Units.continuous_val.matrix_mul continuous_const).matrix_trace
    · exact (continuous_const.mul continuous_id).mul continuous_const
  · refine Continuous.cpow (Complex.continuous_ofReal.comp (Units.continuous_val.comp hd).norm)
      continuous_const fun x => ?_
    exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 (GeneralLinearGroup.det x).ne_zero)

theorem shell_int [MeasurableSpace (GL (Fin n) ℚ_[p])] [BorelSpace (GL (Fin n) ℚ_[p])]
    (μ : Measure (GL (Fin n) ℚ_[p])) [μ.IsHaarMeasure]
    (hψ : HasConductorZp ψ) (hW : Good η ψ W) (c : Composition (n + n)) (β : ℕ)
    (χ : ℚ_[p]ˣ →* ℂˣ) (γ : ℕ) (hχ : HasConductor χ γ) (s : ℂ) (m : ℤ) :
    IntegrableOn (integrand χ (fun g => W (g * (u p n * tP p c ^ β))) s) (shell p n m) μ := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hK := compact_aux2 (dg fun i => ee p c β (Sum.inl i)) (dg fun i => ee p c β (Sum.inr i))
    ((p : ℝ) ^ m) (zpow_ne_zero m hp)
  have hm : MeasurableSet (shell p n m) := by
    refine IsClosed.measurableSet (isClosed_eq ?_ continuous_const)
    exact (Units.continuous_val.comp GeneralLinearGroup.continuous_det).norm
  refine ((integrand_cont hψ hW c β χ γ hχ s).continuousOn.integrableOn_compact
    hK).of_forall_sdiff_eq_zero hm ?_
  rintro x ⟨hx1, hx2⟩
  have h0 : W (diagPair ((dg fun i => ee p c β (Sum.inr i))⁻¹ * x *
      dg fun i => ee p c β (Sum.inl i)) 1) = 0 := by
    by_contra hne
    exact hx2 ⟨F_supp hψ hW _ hne, hx1⟩
  simp [integrand, formula hW, h0]

end good

noncomputable def kk {m : ℕ} (ε : ℚ_[p]ˣ) : GL (Fin (m + 1)) ℚ_[p] :=
  dg (Function.update 1 (Fin.last m) ε)

theorem kk_small {m : ℕ} (ε : ℚ_[p]ˣ) (hε : ‖ε.val‖ = 1) : small (kk (m := m) ε) := by
  have hn : ∀ i, ‖((Function.update (1 : Fin (m + 1) → ℚ_[p]ˣ) (Fin.last m) ε) i).val‖ = 1 := by
    intro i
    rw [Function.update_apply]; split_ifs <;> simp [hε]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change ‖diagonal _ i j‖ ≤ 1
    rw [diagonal_apply]; split_ifs
    · exact (hn i).le
    · simp
  · intro i j
    change ‖diagonal _ i j‖ ≤ 1
    rw [diagonal_apply]; split_ifs
    · rw [Units.val_inv_eq_inv_val, norm_inv, hn i]; simp
    · simp
  · intro i j h
    change ‖diagonal _ i j‖ < 1
    rw [diagonal_apply, if_neg h.ne']; simp

theorem kk_val {m : ℕ} (ε : ℚ_[p]ˣ) :
    (kk (m := m) ε).val = 1 + single (Fin.last m) (Fin.last m) (ε.val - 1) := by
  ext i j
  change diagonal _ i j = _
  rw [diagonal_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = Fin.last m
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  · have : ¬ (Fin.last m = i ∧ Fin.last m = j) := fun h => hij (h.1.symm.trans h.2)
    simp [hij, this]

theorem trace_kk {m : ℕ} (x : GL (Fin (m + 1)) ℚ_[p]) (ε : ℚ_[p]ˣ) :
    trace ((x * kk ε).val * (-wLong p (m + 1))) =
      trace (x.val * (-wLong p (m + 1))) + (1 - ε.val) * x.val 0 (Fin.last m) := by
  rw [Units.val_mul, kk_val, mul_add, mul_one, add_mul, trace_add]
  congr 1
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, trace_single_mul]
  simp [Matrix.mul_apply, wLong]
  ring

theorem equiv {m : ℕ} {η : ℚ_[p]ˣ →* ℂˣ} {ψ : AddChar ℚ_[p] ℂ} {W : G p (m + 1) → ℂ}
    (hψ : HasConductorZp ψ) (hW : Good η ψ W) (c : Composition ((m + 1) + (m + 1))) (β : ℕ)
    (hc : blockOf c (Sum.inl (Fin.last m)) = blockOf c (Sum.inr 0))
    (χ : ℚ_[p]ˣ →* ℂˣ) (s : ℂ) (ε : ℚ_[p]ˣ) (hε : ‖ε.val‖ = 1) (x : GL (Fin (m + 1)) ℚ_[p]) :
    integrand χ (fun g => W (g * (u p (m + 1) * tP p c ^ β))) s (x * kk ε) =
      (χ ε : ℂ) * integrand χ (fun g => W (g * (u p (m + 1) * tP p c ^ β))) s x := by
  have hdet : GeneralLinearGroup.det (kk (m := m) ε) = ε := by
    rw [kk, dg_det, Finset.prod_update_of_mem (Finset.mem_univ _)]; simp
  have hF : W (diagPair (x * kk ε) 1 * (u p (m + 1) * tP p c ^ β)) =
      W (diagPair x 1 * (u p (m + 1) * tP p c ^ β)) := by
    rw [formula hW, formula hW]
    have e1 : (dg fun i => ee p c β (Sum.inr i))⁻¹ * (x * kk ε) * (dg fun i => ee p c β (Sum.inl i))
        = (dg fun i => ee p c β (Sum.inr i))⁻¹ * x * (dg fun i => ee p c β (Sum.inl i)) * kk ε := by
      simp only [mul_assoc]
      rw [kk, dg_comm]
    rw [e1, F_inv hW _ _ (kk_small ε hε)]
    by_cases h0 : W (diagPair ((dg fun i => ee p c β (Sum.inr i))⁻¹ * x *
      dg fun i => ee p c β (Sum.inl i)) 1) = 0
    · rw [h0]; simp
    · have h1 := F_supp hψ hW _ h0 0 (Fin.last m)
      have h2 : ((dg fun i => ee p c β (Sum.inr i))⁻¹ * x *
          dg fun i => ee p c β (Sum.inl i)).val 0 (Fin.last m) = x.val 0 (Fin.last m) := by
        rw [Units.val_mul, Units.val_mul]
        change (diagonal _ * x.val * diagonal _ : Matrix _ _ _) _ _ = _
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
        have h3 : ee p c β (Sum.inl (Fin.last m)) = ee p c β (Sum.inr 0) := by
          unfold ee; rw [hc]
        beta_reduce
        rw [h3, mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
      rw [h2] at h1
      rw [trace_kk, AddChar.map_add_eq_mul, psi_int ψ hψ ((1 - ε.val) * x.val 0 (Fin.last m)) ?_,
        mul_one]
      rw [norm_mul]
      have h4 : ‖1 - ε.val‖ ≤ 1 := by
        have := Padic.nonarchimedean (1 : ℚ_[p]) (-ε.val)
        simpa [hε, ← sub_eq_add_neg] using this
      exact mul_le_one₀ h4 (norm_nonneg _) h1
  unfold integrand
  simp only [hF, map_mul, hdet, Units.val_mul, norm_mul, hε, mul_one]
  ring

end OMA.P_arxiv_2308_02649_c2

open OMA.P_arxiv_2308_02649_c2
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649_c2.main := by
  intro p _ n _ _ μ _ c V _ _ π η ψ hψ S hS χ hχo β hβ hχ
  have good : ∀ φ : V, (∀ k ∈ iwahori p n, π k φ = φ) → Good η ψ (S φ) := fun φ hφ =>
    ⟨fun k hk g => by rw [← hS.1, hφ k hk], fun h X g => hS.2 h X φ g⟩
  have hfun : ∀ φ : V, S (π (u p n * tP p c ^ β) φ) = fun g => S φ (g * (u p n * tP p c ^ β)) :=
    fun φ => funext fun g => hS.1 _ _ _
  have van : ¬ parabolic p c ⊆ parabolicQ p n → ∀ φ : V, (∀ k ∈ iwahori p n, π k φ = φ) →
      ∀ s : ℂ, ∀ T : Set (GL (Fin n) ℚ_[p]), (∀ x k : GL (Fin n) ℚ_[p],
        ‖(GeneralLinearGroup.det k).val‖ = 1 → (x * k ∈ T ↔ x ∈ T)) →
      ∫ x, T.indicator (integrand χ (S (π (u p n * tP p c ^ β) φ)) s) x ∂μ = 0 := by
    intro hP φ hφ s T hT
    obtain _ | m := n
    · exact absurd (fun g _ i => i.elim0) hP
    obtain ⟨ε, h1, -, h3⟩ := hχ.2 0 (by omega)
    obtain ⟨N, hN, hN1⟩ := isOfFinOrder_iff_pow_eq_one.1 hχo
    refine int_zero μ _ (kk ε) (χ ε : ℂ) (fun h => h3 (Units.ext h)) N hN ?_ ?_
    · have : (χ ^ N) ε = 1 := by rw [hN1]; rfl
      rw [MonoidHom.pow_apply] at this
      simpa using congrArg Units.val this
    · intro x
      have hdet : GeneralLinearGroup.det (kk (m := m) ε) = ε := by
        rw [kk, dg_det, Finset.prod_update_of_mem (Finset.mem_univ _)]; simp
      have ht := hT x (kk ε) (by rw [hdet]; exact h1)
      have he := OMA.P_arxiv_2308_02649_c2.equiv hψ (good φ hφ) c β (block_eq c hP) χ s ε h1 x
      rw [hfun]
      by_cases hx : x ∈ T
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (ht.2 hx), he]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (ht.1 h)), mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨φ, hφ, Z, ⟨hZd, σ, hZ⟩, s, hs⟩
    by_contra hP
    have hz : ∀ s : ℂ, σ < s.re → Z s = 0 := by
      intro s hs
      rw [(hZ s hs).2]
      simpa using van hP φ hφ s Set.univ (by simp)
    have ha : AnalyticOnNhd ℂ Z Set.univ := fun z _ => hZd.analyticAt z
    have hev : Z =ᶠ[nhds ((σ + 1 : ℝ) : ℂ)] 0 := by
      have ho : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [ho.mem_nhds (by simp : ((σ + 1 : ℝ) : ℂ) ∈ {s : ℂ | σ < s.re})] with s hs
      exact hz s hs
    exact hs (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) hev (Set.mem_univ _))
  · intro φ hφ s m
    rw [hfun]
    exact shell_int μ hψ (good φ hφ) c β χ β hχ s m
  · rintro ⟨φ, hφ, s, m, hne⟩
    by_contra hP
    apply hne
    have hm : MeasurableSet (shell p n m) := by
      refine IsClosed.measurableSet (isClosed_eq ?_ continuous_const)
      exact (Units.continuous_val.comp GeneralLinearGroup.continuous_det).norm
    rw [← integral_indicator hm]
    refine van hP φ hφ s _ fun x k hk => ?_
    have e : ‖(GeneralLinearGroup.det (x * k)).val‖ = ‖(GeneralLinearGroup.det x).val‖ := by
      rw [map_mul, Units.val_mul, norm_mul, hk, mul_one]
    change ‖(GeneralLinearGroup.det (x * k)).val‖ = _ ↔ ‖(GeneralLinearGroup.det x).val‖ = _
    rw [e]
