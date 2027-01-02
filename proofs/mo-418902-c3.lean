import OMAStatements.S_mo_418902_c3

/-!
Proof of `OMA.S_mo_418902_c3.main`.

Parts proved in `OMA.P_mo_418902_c3`:
1. `part1`: Equivalence of algebraic and topological irreducibility for *-representations
   of arbitrary (possibly non-unital) complex C*-algebras on complex Hilbert spaces,
   via Schur's lemma (continuous functional calculus), finite-tuple bicommutant density,
   self-adjoint strong approximation, Kaplansky's rational truncation `2t / (1 + t^2)`,
   and an iterative norm-convergent series in the unitization.
2. `part2`: Identification of closed invariant subspaces of a unitary group representation
   `ρ` with those of its generated concrete C*-algebra `C*(ρ)`, yielding equivalence
   between topological irreducibility of `ρ` and algebraic irreducibility of `C*(ρ)`.
3. `part3`: Precise Dixmier characterization for σ-compact topological groups, adapting
   the Baire-category orbit-span argument from `mo-418902-c2`.
4. `part4`: Separating example given by an irrational-phase unitary representation of the
   discrete Heisenberg group on `l^2(ℤ)` (with `ω = (3 + 4i) / 5`), which is topologically
   irreducible, not algebraically irreducible, and has uncompleted group-algebra image
   strictly contained in `C*(ρ)`.
5. `part5`: Sharpness without σ-compactness via Householder reflections in the discrete
   unitary group of any complex Hilbert space.
-/

open scoped InnerProductSpace
open OMA.S_mo_418902_c3

namespace OMA.P_mo_418902_c3

section UnitalKadison

variable {A H : Type} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma starProjection_commute_of_invariant
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : Submodule ℂ E) (hK : IsClosed (K : Set E)) (T : E →L[ℂ] E)
    (hT : ∀ x ∈ K, T x ∈ K) (hTs : ∀ x ∈ K, star T x ∈ K) :
    have : CompleteSpace K := hK.completeSpace_coe
    have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
    Commute K.starProjection T := by
  have : CompleteSpace K := hK.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  ext x
  change K.starProjection (T x) = T (K.starProjection x)
  have h1 : T (K.starProjection x) ∈ K := hT _ (K.starProjection_apply_mem x)
  have h2 : T x - T (K.starProjection x) ∈ Kᗮ := by
    rw [← map_sub, Submodule.mem_orthogonal]
    intro y hy
    have hsy : ContinuousLinearMap.adjoint T y ∈ K := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact hTs y hy
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal K _).mp (K.sub_starProjection_mem_orthogonal x) _ hsy
  exact Submodule.eq_starProjection_of_mem_orthogonal h1 h2

private lemma schur_selfAdjoint (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hirr : ∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ a x, x ∈ W → π a x ∈ W) → W = ⊥ ∨ W = ⊤)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hcomm : ∀ a, Commute T (π a)) :
    ∃ r : ℝ, T = algebraMap ℝ (H →L[ℂ] H) r := by
  by_cases hH : Subsingleton H
  · refine ⟨0, ?_⟩
    ext x
    exact Subsingleton.elim _ _
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    have : Nontrivial (H →L[ℂ] H) := by
      obtain ⟨x, hx⟩ := exists_ne (0 : H)
      exact ⟨⟨1, 0, fun h => hx (by simpa using congrArg (fun f : H →L[ℂ] H => f x) h)⟩⟩
    obtain ⟨r, hr⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) T hT
    refine ⟨r, ?_⟩
    have hspec : ∀ s ∈ spectrum ℝ T, s = r := by
      intro s hs
      by_contra hne
      set d : ℝ := |s - r| / 2
      have hd : 0 < d := by positivity
      let f : ℝ → ℝ := fun t => max 0 (d - |t - r|)
      let g : ℝ → ℝ := fun t => max 0 (d - |t - s|)
      have hf : Continuous f := by fun_prop
      have hg : Continuous g := by fun_prop
      have hfg : (fun t => f t * g t) = fun _ => 0 := by
        funext t
        dsimp [f, g]
        by_cases h1 : |t - r| < d
        · have h2 : d ≤ |t - s| := by
            have htri : |s - r| ≤ |s - t| + |t - r| := by
              simpa [sub_add_sub_cancel] using abs_add_le (s - t) (t - r)
            rw [abs_sub_comm s t] at htri
            dsimp [d] at h1 ⊢
            linarith
          have : d - |t - s| ≤ 0 := by linarith
          simp [max_eq_left this]
        · have : d - |t - r| ≤ 0 := by linarith
          simp [max_eq_left this]
      have hFG : cfc f T * cfc g T = 0 := by
        rw [← cfc_mul (hf := hf.continuousOn) (hg := hg.continuousOn), hfg, cfc_const_zero]
      have hF0 : cfc f T ≠ 0 := by
        intro h0
        have hle := norm_apply_le_norm_cfc f T hr (hf := hf.continuousOn) (ha := hT)
        rw [h0, norm_zero] at hle
        have hfr : f r = d := by simp [f, hd.le]
        rw [hfr, Real.norm_of_nonneg hd.le] at hle
        linarith
      have hG0 : cfc g T ≠ 0 := by
        intro h0
        have hle := norm_apply_le_norm_cfc g T hs (hf := hg.continuousOn) (ha := hT)
        rw [h0, norm_zero] at hle
        have hgs : g s = d := by simp [g, hd.le]
        rw [hgs, Real.norm_of_nonneg hd.le] at hle
        linarith
      let K : Submodule ℂ H := LinearMap.ker (cfc f T).toLinearMap
      have hKclosed : IsClosed (K : Set H) := by
        change IsClosed {x : H | cfc f T x = 0}
        exact isClosed_singleton.preimage (cfc f T).continuous
      have hKinv : ∀ a x, x ∈ K → π a x ∈ K := by
        intro a x hx
        change cfc f T (π a x) = 0
        have hc := (hcomm a).cfc_real f
        have hcx : cfc f T (π a x) = π a (cfc f T x) :=
          congrArg (fun L : H →L[ℂ] H => L x) hc.eq
        rw [hcx, show cfc f T x = 0 from hx, map_zero]
      rcases hirr K hKclosed hKinv with hbot | htop
      · have : ∃ v, cfc g T v ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hG0
          ext v
          exact hall v
        obtain ⟨v, hv⟩ := this
        have hmem : cfc g T v ∈ K := by
          change cfc f T (cfc g T v) = 0
          have := congrArg (fun L : H →L[ℂ] H => L v) hFG
          simpa using this
        rw [hbot] at hmem
        exact hv hmem
      · apply hF0
        ext v
        have hmem : v ∈ K := htop.symm ▸ Submodule.mem_top
        exact hmem
    have hsub : T - algebraMap ℝ (H →L[ℂ] H) r = 0 := by
      have heq : T - algebraMap ℝ (H →L[ℂ] H) r = cfc (fun t : ℝ => t - r) T := by
        rw [cfc_sub (f := fun t : ℝ => t) (g := fun _ : ℝ => r)
            (hf := continuousOn_id) (hg := continuousOn_const),
          cfc_id' (R := ℝ) T (ha := hT), cfc_const r T]
      have hsa : IsSelfAdjoint (T - algebraMap ℝ (H →L[ℂ] H) r) :=
        hT.sub (by simp [IsSelfAdjoint, Algebra.algebraMap_eq_smul_one])
      apply CFC.eq_zero_of_spectrum_subset_zero (R := ℝ) (ha := hsa)
      rw [heq, cfc_map_spectrum (f := fun t : ℝ => t - r) (ha := hT)
        (hf := (continuous_id.sub continuous_const).continuousOn)]
      rintro _ ⟨s, hs, rfl⟩
      simp [hspec s hs]
    exact sub_eq_zero.mp hsub

private lemma schur_lemma (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hirr : ∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ a x, x ∈ W → π a x ∈ W) → W = ⊥ ∨ W = ⊤)
    (T : H →L[ℂ] H) (hcomm : ∀ a, Commute T (π a)) :
    ∃ c : ℂ, T = c • (1 : H →L[ℂ] H) := by
  have hcomm_star : ∀ a, Commute (star T) (π a) := by
    intro a
    have := congrArg star (hcomm (star a)).eq
    simp only [star_mul, map_star, star_star] at this
    exact this.symm
  let T1 : H →L[ℂ] H := ((2 : ℂ)⁻¹) • (T + star T)
  let T2 : H →L[ℂ] H := (-(Complex.I / 2)) • (T - star T)
  have hT1sa : IsSelfAdjoint T1 := by
    rw [IsSelfAdjoint]
    simp only [T1, star_smul, star_add, star_star]
    congr 1
    · simp
    · exact add_comm _ _
  have hT2sa : IsSelfAdjoint T2 := by
    rw [IsSelfAdjoint]
    simp only [T2, star_smul, star_sub, star_star, star_neg, star_div₀, Complex.star_def,
      Complex.conj_I, map_ofNat]
    have hcoeff : -(-Complex.I / 2) = Complex.I / 2 := by ring
    rw [hcoeff, neg_smul, ← smul_neg, neg_sub]
  have hT1c : ∀ a, Commute T1 (π a) := fun a =>
    ((hcomm a).add_left (hcomm_star a)).smul_left _
  have hT2c : ∀ a, Commute T2 (π a) := fun a =>
    ((hcomm a).sub_left (hcomm_star a)).smul_left _
  obtain ⟨r1, hr1⟩ := schur_selfAdjoint π hirr T1 hT1sa hT1c
  obtain ⟨r2, hr2⟩ := schur_selfAdjoint π hirr T2 hT2sa hT2c
  refine ⟨(r1 : ℂ) + Complex.I * (r2 : ℂ), ?_⟩
  have hdec : T = T1 + Complex.I • T2 := by
    dsimp [T1, T2]
    rw [smul_smul, smul_add, smul_sub]
    have hc1 : Complex.I * -(Complex.I / 2) = (2 : ℂ)⁻¹ := by
      have := Complex.I_sq
      linear_combination -(1 / 2 : ℂ) * this
    rw [hc1]
    module
  rw [hdec, hr1, hr2]
  ext x
  simp [Algebra.algebraMap_eq_smul_one, add_smul, mul_smul]

private lemma dense_orbit_fin (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hirr : ∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ a x, x ∈ W → π a x ∈ W) → W = ⊥ ∨ W = ⊤)
    {k : ℕ} (u : Fin k → H) (hu : Orthonormal ℂ u) :
    Dense {v : PiLp 2 (fun _ : Fin k => H) | ∃ a : A, ∀ i, v i = π a (u i)} := by
  let E := PiLp 2 (fun _ : Fin k => H)
  let D : Submodule ℂ E :=
    { carrier := {v : E | ∃ a : A, ∀ i, v i = π a (u i)}
      add_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, fun i => by rw [WithLp.ofLp_add, Pi.add_apply, ha i, hb i, map_add]; rfl⟩
      zero_mem' := ⟨0, fun i => by simp⟩
      smul_mem' := by
        rintro c x ⟨a, ha⟩
        exact ⟨c • a, fun i => by rw [WithLp.ofLp_smul, Pi.smul_apply, ha i, map_smul]; rfl⟩ }
  let K : Submodule ℂ E := D.topologicalClosure
  have hKclosed : IsClosed (K : Set E) := D.isClosed_topologicalClosure
  have : CompleteSpace K := hKclosed.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let diag (a : A) : E →L[ℂ] E :=
    LinearMap.mkContinuous
      { toFun := fun v => WithLp.toLp 2 (fun i => π a (v i))
        map_add' := fun x y => by
          ext i
          change π a (x.ofLp i + y.ofLp i) = π a (x.ofLp i) + π a (y.ofLp i)
          exact map_add (π a) _ _
        map_smul' := fun c x => by
          ext i
          change π a (c • x.ofLp i) = c • π a (x.ofLp i)
          exact map_smul (π a) c _ }
      ‖π a‖
      (fun v => by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        calc Real.sqrt (∑ i, ‖π a (v i)‖ ^ 2)
            ≤ Real.sqrt (∑ i, (‖π a‖ * ‖v i‖) ^ 2) := by
              apply Real.sqrt_le_sqrt
              apply Finset.sum_le_sum
              intro i _
              exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm (π a) (v i)) 2
          _ = ‖π a‖ * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
              simp_rw [mul_pow, ← Finset.mul_sum]
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])
  have hdiag_star : ∀ a, star (diag a) = diag (star a) := by
    intro a
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    rw [PiLp.inner_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    change ⟪x i, π a (y i)⟫_ℂ = ⟪π (star a) (x i), y i⟫_ℂ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have hdiag_inv : ∀ a, ∀ x ∈ K, diag a x ∈ K := by
    intro a x hx
    have hD : ∀ y ∈ D, diag a y ∈ D := by
      rintro y ⟨b, hb⟩
      refine ⟨a * b, fun i => ?_⟩
      change π a (y i) = π (a * b) (u i)
      rw [hb i, map_mul]
      rfl
    exact closure_minimal (s := (D : Set E)) (t := (diag a) ⁻¹' (K : Set E))
      (fun y hy => subset_closure (hD y hy)) (hKclosed.preimage (diag a).continuous) hx
  have hPcomm : ∀ a, Commute K.starProjection (diag a) := fun a =>
    starProjection_commute_of_invariant K hKclosed (diag a) (hdiag_inv a)
      (by rw [hdiag_star]; exact hdiag_inv (star a))
  let ι (j : Fin k) : H →L[ℂ] E :=
    LinearMap.mkContinuous
      { toFun := fun x => PiLp.single (β := fun _ : Fin k => H) 2 j x
        map_add' := fun x y => by
          ext i
          rw [WithLp.ofLp_add, Pi.add_apply]
          simp only [PiLp.single_apply]
          by_cases h : i = j <;> simp [h]
        map_smul' := fun c x => by
          ext i
          rw [WithLp.ofLp_smul, Pi.smul_apply]
          simp only [PiLp.single_apply, RingHom.id_apply]
          by_cases h : i = j <;> simp [h] }
      1
      (fun x => by
        rw [one_mul]
        change ‖PiLp.single (β := fun _ : Fin k => H) 2 j x‖ ≤ ‖x‖
        rw [PiLp.norm_single])
  let pr (i : Fin k) : E →L[ℂ] H := PiLp.proj 2 (fun _ : Fin k => H) i
  have hTcomm : ∀ i j a, Commute ((pr i).comp (K.starProjection.comp (ι j))) (π a) := by
    intro i j a
    ext x
    change (K.starProjection (ι j (π a x))) i = π a ((K.starProjection (ι j x)) i)
    have h1 : ι j (π a x) = diag a (ι j x) := by
      ext m
      change (PiLp.single (β := fun _ : Fin k => H) 2 j (π a x)) m =
        π a ((PiLp.single (β := fun _ : Fin k => H) 2 j x) m)
      simp only [PiLp.single_apply]
      by_cases hm : m = j
      · subst hm; simp
      · simp [hm]
    rw [h1]
    have h2 := congrArg (fun L : E →L[ℂ] E => (L (ι j x)) i) (hPcomm a).eq
    simpa [diag] using h2
  have hscal : ∀ i j, ∃ c : ℂ, (pr i).comp (K.starProjection.comp (ι j)) = c • 1 :=
    fun i j => schur_lemma π hirr _ (hTcomm i j)
  choose c hc using hscal
  have hPv : ∀ (v : E) (i : Fin k), (K.starProjection v) i = ∑ j, c i j • v j := by
    intro v i
    have hv : v = ∑ j, ι j (v j) := by
      ext m
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single m]
      · simp [ι]
      · intro b _ hbm; simp [ι, Ne.symm hbm]
      · intro h; exact (h (Finset.mem_univ m)).elim
    conv_lhs => rw [hv]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    have := congrArg (fun L : H →L[ℂ] H => L (v j)) (hc i j)
    change (K.starProjection (ι j (v j))) i = c i j • v j at this
    exact this
  let uE : E := WithLp.toLp 2 u
  have huE : uE ∈ K := subset_closure ⟨1, fun i => by simp [uE]⟩
  have hPu : K.starProjection uE = uE := (K.starProjection_eq_self_iff).mpr huE
  have hcij : ∀ i m, c i m = if i = m then 1 else 0 := by
    intro i m
    have hi : ∑ j, c i j • u j = u i := by
      have := congrArg (fun v : E => v i) hPu
      simpa [hPv uE i, uE] using this
    have hinner := congrArg (fun z => ⟪u m, z⟫_ℂ) hi
    rw [inner_sum] at hinner
    simp_rw [inner_smul_right] at hinner
    rw [Finset.sum_eq_single m] at hinner
    · rw [inner_self_eq_norm_sq_to_K, hu.1 m] at hinner
      simp at hinner
      rw [hinner]
      by_cases him : i = m
      · subst him; rw [inner_self_eq_norm_sq_to_K, hu.1]; simp
      · simp [him, hu.2 (Ne.symm him)]
    · intro j _ hjm
      rw [hu.2 (Ne.symm hjm), mul_zero]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  have hKtop : K = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [← K.starProjection_eq_self_iff]
    ext i
    rw [hPv v i]
    rw [Finset.sum_eq_single i]
    · rw [hcij, if_pos rfl, one_smul]
    · intro j _ hji; rw [hcij, if_neg (Ne.symm hji), zero_smul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  intro v
  have hv : v ∈ (K : Set E) := hKtop.symm ▸ Submodule.mem_top
  exact hv

private lemma sa_approx_pair (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hirr : ∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ a x, x ∈ W → π a x ∈ W) → W = ⊥ ∨ W = ⊤)
    (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (e₁ e₂ : H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : A, IsSelfAdjoint b ∧ ‖π b e₁ - S e₁‖ < δ ∧ ‖π b e₂ - S e₂‖ < δ := by
  let E := WithLp 2 (H × H)
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let M : Submodule ℝ E :=
    { carrier := {v : E | ∃ b : A, IsSelfAdjoint b ∧ v = WithLp.toLp 2 (π b e₁, π b e₂)}
      add_mem' := by
        rintro _ _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
        refine ⟨b₁ + b₂, hb₁.add hb₂, ?_⟩
        apply WithLp.ofLp_injective 2
        rw [WithLp.ofLp_add]
        simp
      zero_mem' := ⟨0, by simp [IsSelfAdjoint], by apply WithLp.ofLp_injective 2; simp; rfl⟩
      smul_mem' := by
        rintro r _ ⟨b, hb, rfl⟩
        refine ⟨(r : ℂ) • b, ?_, ?_⟩
        · rw [IsSelfAdjoint, star_smul, hb.star_eq, Complex.star_def, Complex.conj_ofReal]
        · apply WithLp.ofLp_injective 2
          rw [WithLp.ofLp_smul]
          have hπr : π ((r : ℂ) • b) = (r : ℂ) • π b := map_smul π (r : ℂ) b
          rw [hπr]
          ext <;> simp }
  let K : Submodule ℝ E := M.topologicalClosure
  have hKclosed : IsClosed (K : Set E) := M.isClosed_topologicalClosure
  have : CompleteSpace K := hKclosed.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let z : E := WithLp.toLp 2 (S e₁, S e₂)
  let w : E := z - K.starProjection z
  have hw_orth : w ∈ Kᗮ := K.sub_starProjection_mem_orthogonal z
  let w₁ : H := (WithLp.ofLp w).1
  let w₂ : H := (WithLp.ofLp w).2
  let φ (T : H →L[ℂ] H) : ℂ :=
    ⟪w₁, T e₁⟫_ℂ + ⟪w₂, T e₂⟫_ℂ + ⟪e₁, T w₁⟫_ℂ + ⟪e₂, T w₂⟫_ℂ
  have hφ_sa : ∀ T : H →L[ℂ] H, IsSelfAdjoint T →
      φ T = (2 : ℂ) * ((⟪w₁, T e₁⟫_ℂ + ⟪w₂, T e₂⟫_ℂ).re : ℂ) := by
    intro T hT
    have h1 : ⟪e₁, T w₁⟫_ℂ = starRingEnd ℂ ⟪w₁, T e₁⟫_ℂ := by
      rw [← inner_conj_symm]
      congr 1
      have := hT.star_eq
      rw [ContinuousLinearMap.star_eq_adjoint] at this
      rw [← ContinuousLinearMap.adjoint_inner_right, this]
    have h2 : ⟪e₂, T w₂⟫_ℂ = starRingEnd ℂ ⟪w₂, T e₂⟫_ℂ := by
      rw [← inner_conj_symm]
      congr 1
      have := hT.star_eq
      rw [ContinuousLinearMap.star_eq_adjoint] at this
      rw [← ContinuousLinearMap.adjoint_inner_right, this]
    dsimp [φ]
    rw [h1, h2]
    have hadd : (⟪w₁, T e₁⟫_ℂ + ⟪w₂, T e₂⟫_ℂ) + starRingEnd ℂ (⟪w₁, T e₁⟫_ℂ + ⟪w₂, T e₂⟫_ℂ) =
        (2 : ℂ) * ((⟪w₁, T e₁⟫_ℂ + ⟪w₂, T e₂⟫_ℂ).re : ℂ) := by
      rw [Complex.add_conj]
      push_cast
      ring
    rw [map_add] at hadd
    linear_combination hadd
  have hφ_b : ∀ b : A, IsSelfAdjoint b → φ (π b) = 0 := by
    intro b hb
    rw [hφ_sa (π b) (hb.map π)]
    have hmem : WithLp.toLp 2 (π b e₁, π b e₂) ∈ K := subset_closure ⟨b, hb, rfl⟩
    have horth := (Submodule.mem_orthogonal K w).mp hw_orth _ hmem
    have hre : (⟪w₁, π b e₁⟫_ℂ + ⟪w₂, π b e₂⟫_ℂ).re = 0 := by
      have hreal : @inner ℝ E _ (WithLp.toLp 2 (π b e₁, π b e₂)) w = 0 := horth
      have hsym : @inner ℝ E _ w (WithLp.toLp 2 (π b e₁, π b e₂)) = 0 := by
        rw [real_inner_comm]; exact hreal
      change (⟪w, WithLp.toLp 2 (π b e₁, π b e₂)⟫_ℂ).re = 0 at hsym
      rw [WithLp.prod_inner_apply] at hsym
      exact hsym
    rw [hre]
    simp
  have hφ_all : ∀ a : A, φ (π a) = 0 := by
    intro a
    let b₁ : A := ((2 : ℂ)⁻¹) • (a + star a)
    let b₂ : A := (-(Complex.I / 2)) • (a - star a)
    have hb₁ : IsSelfAdjoint b₁ := by
      rw [IsSelfAdjoint]
      simp only [b₁, star_smul, star_add, star_star]
      congr 1; · simp
      · exact add_comm _ _
    have hb₂ : IsSelfAdjoint b₂ := by
      rw [IsSelfAdjoint]
      simp only [b₂, star_smul, star_sub, star_star, star_neg, star_div₀, Complex.star_def,
        Complex.conj_I, map_ofNat]
      have hcoeff : -(-Complex.I / 2) = Complex.I / 2 := by ring
      rw [hcoeff, neg_smul, ← smul_neg, neg_sub]
    have ha : a = b₁ + Complex.I • b₂ := by
      dsimp [b₁, b₂]
      rw [smul_smul, smul_add, smul_sub]
      have hc1 : Complex.I * -(Complex.I / 2) = (2 : ℂ)⁻¹ := by
        have := Complex.I_sq
        linear_combination -(1 / 2 : ℂ) * this
      rw [hc1]
      module
    have hπa : π a = π b₁ + Complex.I • π b₂ := by
      conv_lhs => rw [ha]
      simp only [map_add, map_smul]
    have hlin : φ (π a) = φ (π b₁) + Complex.I * φ (π b₂) := by
      rw [hπa]
      dsimp only [φ]
      simp only [add_apply, smul_apply, inner_add_right, inner_smul_right]
      ring
    rw [hlin, hφ_b b₁ hb₁, hφ_b b₂ hb₂]
    simp
  have hφS : φ S = 0 := by
    let U : Submodule ℂ H := Submodule.span ℂ ({e₁, e₂, w₁, w₂} : Set H)
    have : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (by simp)
    let ob := stdOrthonormalBasis ℂ U
    let k := Module.finrank ℂ U
    let u : Fin k → H := fun i => (ob i : H)
    have hu : Orthonormal ℂ u := by
      refine ⟨fun i => ob.orthonormal.1 i, fun i j hij => ob.orthonormal.2 hij⟩
    have hdense := dense_orbit_fin π hirr u hu
    have happrox : ∀ ε > 0, ∃ a : A, ∀ v ∈ U, ‖π a v - S v‖ ≤ ε * ‖v‖ := by
      intro ε hε
      let target : PiLp 2 (fun _ : Fin k => H) := WithLp.toLp 2 (fun i => S (u i))
      have hC : 0 < Real.sqrt (k : ℝ) + 1 := by positivity
      obtain ⟨y, hy, ⟨a, ha⟩⟩ :=
        Metric.dense_iff.mp hdense target (ε / (Real.sqrt (k : ℝ) + 1)) (div_pos hε hC)
      refine ⟨a, fun v hv => ?_⟩
      let vU : U := ⟨v, hv⟩
      have hv_repr : v = ∑ i, ob.repr vU i • u i := by
        have := (ob.sum_repr vU).symm
        simpa [u] using congrArg Subtype.val this
      have hdiff : π a v - S v = ∑ i, ob.repr vU i • (π a (u i) - S (u i)) := by
        conv_lhs => rw [hv_repr]
        simp [map_sum, map_smul, Finset.sum_sub_distrib, smul_sub]
      rw [hdiff]
      have hstep : ‖∑ i, ob.repr vU i • (π a (u i) - S (u i))‖ ≤
          ∑ i, ‖ob.repr vU i‖ * ‖π a (u i) - S (u i)‖ := by
        calc ‖∑ i, ob.repr vU i • (π a (u i) - S (u i))‖
            ≤ ∑ i, ‖ob.repr vU i • (π a (u i) - S (u i))‖ := norm_sum_le _ _
          _ = ∑ i, ‖ob.repr vU i‖ * ‖π a (u i) - S (u i)‖ := by simp [norm_smul]
      have hcs : ∑ i, ‖ob.repr vU i‖ * ‖π a (u i) - S (u i)‖ ≤
          Real.sqrt (∑ i, ‖ob.repr vU i‖ ^ 2) * Real.sqrt (∑ i, ‖π a (u i) - S (u i)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      have h1 : Real.sqrt (∑ i, ‖ob.repr vU i‖ ^ 2) = ‖v‖ := by
        have hnorm := ob.repr.norm_map vU
        rw [PiLp.norm_eq_of_L2] at hnorm
        exact hnorm
      have h2 : Real.sqrt (∑ i, ‖π a (u i) - S (u i)‖ ^ 2) < ε / (Real.sqrt (k : ℝ) + 1) := by
        rw [Metric.mem_ball, dist_eq_norm, PiLp.norm_eq_of_L2] at hy
        simpa [ha, target] using hy
      calc ‖∑ i, ob.repr vU i • (π a (u i) - S (u i))‖
          ≤ ‖v‖ * (ε / (Real.sqrt (k : ℝ) + 1)) := by
            calc _ ≤ _ := hstep
              _ ≤ _ := hcs
              _ = ‖v‖ * Real.sqrt (∑ i, ‖π a (u i) - S (u i)‖ ^ 2) := by rw [h1]
              _ ≤ ‖v‖ * (ε / (Real.sqrt (k : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
        _ ≤ ε * ‖v‖ := by
            rw [mul_comm ‖v‖]
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            exact div_le_self hε.le (by linarith [Real.sqrt_nonneg (k : ℝ)])
    have he₁ : e₁ ∈ U := Submodule.subset_span (by simp)
    have he₂ : e₂ ∈ U := Submodule.subset_span (by simp)
    have hw₁ : w₁ ∈ U := Submodule.subset_span (by simp)
    have hw₂ : w₂ ∈ U := Submodule.subset_span (by simp)
    apply norm_le_zero_iff.mp
    apply le_of_forall_pos_le_add
    intro η hη
    rw [zero_add]
    set M0 : ℝ := ‖w₁‖ * ‖e₁‖ + ‖w₂‖ * ‖e₂‖ + ‖e₁‖ * ‖w₁‖ + ‖e₂‖ * ‖w₂‖ + 1
    have hM0 : 0 < M0 := by positivity
    obtain ⟨a, ha⟩ := happrox (η / M0) (div_pos hη hM0)
    have hsub : φ S = φ S - φ (π a) := by rw [hφ_all a, sub_zero]
    rw [hsub]
    have hφsub : φ S - φ (π a) =
        ⟪w₁, S e₁ - π a e₁⟫_ℂ + ⟪w₂, S e₂ - π a e₂⟫_ℂ +
        ⟪e₁, S w₁ - π a w₁⟫_ℂ + ⟪e₂, S w₂ - π a w₂⟫_ℂ := by
      dsimp [φ]
      simp only [inner_sub_right]
      ring
    rw [hφsub]
    have hle1 : ‖⟪w₁, S e₁ - π a e₁⟫_ℂ‖ ≤ ‖w₁‖ * ((η / M0) * ‖e₁‖) := by
      calc ‖⟪w₁, S e₁ - π a e₁⟫_ℂ‖ ≤ ‖w₁‖ * ‖S e₁ - π a e₁‖ := norm_inner_le_norm _ _
        _ = ‖w₁‖ * ‖π a e₁ - S e₁‖ := by rw [norm_sub_rev]
        _ ≤ ‖w₁‖ * ((η / M0) * ‖e₁‖) := mul_le_mul_of_nonneg_left (ha e₁ he₁) (norm_nonneg _)
    have hle2 : ‖⟪w₂, S e₂ - π a e₂⟫_ℂ‖ ≤ ‖w₂‖ * ((η / M0) * ‖e₂‖) := by
      calc ‖⟪w₂, S e₂ - π a e₂⟫_ℂ‖ ≤ ‖w₂‖ * ‖S e₂ - π a e₂‖ := norm_inner_le_norm _ _
        _ = ‖w₂‖ * ‖π a e₂ - S e₂‖ := by rw [norm_sub_rev]
        _ ≤ ‖w₂‖ * ((η / M0) * ‖e₂‖) := mul_le_mul_of_nonneg_left (ha e₂ he₂) (norm_nonneg _)
    have hle3 : ‖⟪e₁, S w₁ - π a w₁⟫_ℂ‖ ≤ ‖e₁‖ * ((η / M0) * ‖w₁‖) := by
      calc ‖⟪e₁, S w₁ - π a w₁⟫_ℂ‖ ≤ ‖e₁‖ * ‖S w₁ - π a w₁‖ := norm_inner_le_norm _ _
        _ = ‖e₁‖ * ‖π a w₁ - S w₁‖ := by rw [norm_sub_rev]
        _ ≤ ‖e₁‖ * ((η / M0) * ‖w₁‖) := mul_le_mul_of_nonneg_left (ha w₁ hw₁) (norm_nonneg _)
    have hle4 : ‖⟪e₂, S w₂ - π a w₂⟫_ℂ‖ ≤ ‖e₂‖ * ((η / M0) * ‖w₂‖) := by
      calc ‖⟪e₂, S w₂ - π a w₂⟫_ℂ‖ ≤ ‖e₂‖ * ‖S w₂ - π a w₂‖ := norm_inner_le_norm _ _
        _ = ‖e₂‖ * ‖π a w₂ - S w₂‖ := by rw [norm_sub_rev]
        _ ≤ ‖e₂‖ * ((η / M0) * ‖w₂‖) := mul_le_mul_of_nonneg_left (ha w₂ hw₂) (norm_nonneg _)
    calc ‖⟪w₁, S e₁ - π a e₁⟫_ℂ + ⟪w₂, S e₂ - π a e₂⟫_ℂ +
            ⟪e₁, S w₁ - π a w₁⟫_ℂ + ⟪e₂, S w₂ - π a w₂⟫_ℂ‖
        ≤ ‖⟪w₁, S e₁ - π a e₁⟫_ℂ‖ + ‖⟪w₂, S e₂ - π a e₂⟫_ℂ‖ +
          ‖⟪e₁, S w₁ - π a w₁⟫_ℂ‖ + ‖⟪e₂, S w₂ - π a w₂⟫_ℂ‖ := by
          linarith [norm_add_le (⟪w₁, S e₁ - π a e₁⟫_ℂ + ⟪w₂, S e₂ - π a e₂⟫_ℂ + ⟪e₁, S w₁ - π a w₁⟫_ℂ)
            ⟪e₂, S w₂ - π a w₂⟫_ℂ,
            norm_add_le (⟪w₁, S e₁ - π a e₁⟫_ℂ + ⟪w₂, S e₂ - π a e₂⟫_ℂ) ⟪e₁, S w₁ - π a w₁⟫_ℂ,
            norm_add_le ⟪w₁, S e₁ - π a e₁⟫_ℂ ⟪w₂, S e₂ - π a e₂⟫_ℂ]
      _ ≤ (η / M0) * (‖w₁‖ * ‖e₁‖ + ‖w₂‖ * ‖e₂‖ + ‖e₁‖ * ‖w₁‖ + ‖e₂‖ * ‖w₂‖) := by linarith
      _ ≤ (η / M0) * M0 := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg hη.le hM0.le)
          dsimp [M0]; linarith
      _ = η := div_mul_cancel₀ η hM0.ne'
  have hreS : (⟪w₁, S e₁⟫_ℂ + ⟪w₂, S e₂⟫_ℂ).re = 0 := by
    rw [hφ_sa S hS] at hφS
    have := congrArg Complex.re hφS
    simp at this
    exact this
  have hw0 : w = 0 := by
    have hww : @inner ℝ E _ w w = 0 := by
      have h1 : @inner ℝ E _ w (K.starProjection z) = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal K w).mp hw_orth _ (K.starProjection_apply_mem z)
      have h2 : @inner ℝ E _ w z = 0 := by
        change (⟪w, z⟫_ℂ).re = 0
        rw [WithLp.prod_inner_apply]
        exact hreS
      calc @inner ℝ E _ w w = @inner ℝ E _ w (z - K.starProjection z) := rfl
        _ = @inner ℝ E _ w z - @inner ℝ E _ w (K.starProjection z) := inner_sub_right _ _ _
        _ = 0 := by rw [h2, h1, sub_zero]
    exact inner_self_eq_zero.mp hww
  have hzK : z ∈ K := by
    have : z = K.starProjection z := sub_eq_zero.mp hw0
    rw [this]
    exact K.starProjection_apply_mem z
  obtain ⟨y, ⟨b, hb, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hzK δ hδ
  refine ⟨b, hb, ?_, ?_⟩
  · have hle : ‖π b e₁ - S e₁‖ ≤ dist z (WithLp.toLp 2 (π b e₁, π b e₂)) := by
      rw [dist_comm, dist_eq_norm, WithLp.prod_norm_eq_of_L2]
      calc ‖π b e₁ - S e₁‖ = Real.sqrt (‖π b e₁ - S e₁‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖π b e₁ - S e₁‖ ^ 2 + ‖π b e₂ - S e₂‖ ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    exact hle.trans_lt hy
  · have hle : ‖π b e₂ - S e₂‖ ≤ dist z (WithLp.toLp 2 (π b e₁, π b e₂)) := by
      rw [dist_comm, dist_eq_norm, WithLp.prod_norm_eq_of_L2]
      calc ‖π b e₂ - S e₂‖ = Real.sqrt (‖π b e₂ - S e₂‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖π b e₁ - S e₁‖ ^ 2 + ‖π b e₂ - S e₂‖ ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    exact hle.trans_lt hy

private lemma kaplansky_pair (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hirr : ∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ a x, x ∈ W → π a x ∈ W) → W = ⊥ ∨ W = ⊤)
    (e₁ e₂ : H) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, ‖a‖ ≤ 1 ∧ ‖π a e₁ - e₂‖ < ε := by
  let V : H →L[ℂ] H :=
    (ContinuousLinearMap.toSpanSingleton ℂ e₁).comp (innerSL ℂ e₂) +
    (ContinuousLinearMap.toSpanSingleton ℂ e₂).comp (innerSL ℂ e₁)
  have hV_apply : ∀ x, V x = ⟪e₂, x⟫_ℂ • e₁ + ⟪e₁, x⟫_ℂ • e₂ := fun x => by
    simp [V]
  have hVsa : IsSelfAdjoint V := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪V x, y⟫_ℂ = ⟪x, V y⟫_ℂ
    rw [hV_apply x, hV_apply y, inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_conj_symm, inner_conj_symm]
    ring
  have hVe₁ : V e₁ = e₂ := by
    rw [hV_apply, inner_eq_zero_symm.mp horth, inner_self_eq_norm_sq_to_K, he₁]
    simp
  have hVe₂ : V e₂ = e₁ := by
    rw [hV_apply, horth, inner_self_eq_norm_sq_to_K, he₂]
    simp
  obtain ⟨b, hb, h1, h2⟩ := sa_approx_pair π hirr V hVsa e₁ e₂ (δ := ε / 2) (by positivity)
  rw [hVe₁] at h1
  rw [hVe₂] at h2
  let rFun : ℝ → ℝ := fun t => (1 + t ^ 2)⁻¹
  let hFun : ℝ → ℝ := fun t => 2 * t / (1 + t ^ 2)
  have hrCont : Continuous rFun := by
    apply Continuous.inv₀ (by fun_prop)
    intro t; positivity
  have hhCont : Continuous hFun := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro t; positivity
  refine ⟨cfc hFun b, ?_, ?_⟩
  · apply norm_cfc_le zero_le_one
    intro t _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 1 + t ^ 2 by positivity)]
    rw [div_le_one (by positivity)]
    have : (|t| - 1) ^ 2 ≥ 0 := sq_nonneg _
    rw [abs_mul, abs_of_pos two_pos]
    nlinarith [sq_abs t]
  · have hπcont : Continuous π :=
      AddMonoidHomClass.continuous_of_bound π 1 (fun a => by
        rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le π a)
    rw [π.map_cfc hFun b (hf := hhCont.continuousOn) (hφ := hπcont) (ha := hb) (hφa := hb.map π)]
    set B : H →L[ℂ] H := π b
    have hBsa : IsSelfAdjoint B := hb.map π
    set rB := cfc rFun B
    set hB := cfc hFun B
    set rV := cfc rFun V
    set hV := cfc hFun V
    have hrB_norm : ‖rB‖ ≤ 1 := by
      apply norm_cfc_le zero_le_one
      intro t _
      rw [Real.norm_eq_abs, abs_of_pos (show 0 < (1 + t ^ 2)⁻¹ by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
    have hhB_norm : ‖hB‖ ≤ 1 := by
      apply norm_cfc_le zero_le_one
      intro t _
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 1 + t ^ 2 by positivity)]
      rw [div_le_one (by positivity), abs_mul, abs_of_pos two_pos]
      nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have hpoly : ∀ (S : H →L[ℂ] H) (hSa : IsSelfAdjoint S),
        cfc rFun S * (1 + S * S) = 1 ∧ (1 + S * S) * cfc rFun S = 1 ∧
        cfc hFun S = (2 : ℂ) • (cfc rFun S * S) ∧ cfc hFun S = (2 : ℂ) • (S * cfc rFun S) := by
      intro S hSa
      have h1S : 1 + S * S = cfc (fun t : ℝ => 1 + t ^ 2) S := by
        rw [cfc_add (hf := continuousOn_const) (hg := (continuous_pow 2).continuousOn),
          cfc_const 1 S, cfc_pow_id (R := ℝ) S 2 (ha := hSa), map_one, sq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h1S, ← cfc_mul (hf := hrCont.continuousOn) (hg := (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2).continuousOn)]
        have : (fun t : ℝ => rFun t * (1 + t ^ 2)) = fun _ => 1 := by
          funext t; exact inv_mul_cancel₀ (by positivity)
        rw [this, cfc_const 1 S, map_one]
      · rw [h1S, ← cfc_mul (hf := (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2).continuousOn) (hg := hrCont.continuousOn)]
        have : (fun t : ℝ => (1 + t ^ 2) * rFun t) = fun _ => 1 := by
          funext t; exact mul_inv_cancel₀ (by positivity)
        rw [this, cfc_const 1 S, map_one]
      · have hmul : cfc (fun t : ℝ => rFun t * t) S = cfc rFun S * S := by
          rw [cfc_mul (f := rFun) (g := fun t : ℝ => t) (hf := hrCont.continuousOn) (hg := continuousOn_id),
            cfc_id' (R := ℝ) S (ha := hSa)]
        have hreal : cfc hFun S = (2 : ℝ) • (cfc rFun S * S) := by
          rw [← hmul, ← cfc_const_mul 2 (fun t : ℝ => rFun t * t) S (hf := (hrCont.mul continuous_id).continuousOn)]
          congr 1; funext t; dsimp [hFun, rFun]; ring
        rw [hreal, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.coe_smul]
      · have hmul : cfc (fun t : ℝ => t * rFun t) S = S * cfc rFun S := by
          rw [cfc_mul (f := fun t : ℝ => t) (g := rFun) (hf := continuousOn_id) (hg := hrCont.continuousOn),
            cfc_id' (R := ℝ) S (ha := hSa)]
        have hreal : cfc hFun S = (2 : ℝ) • (S * cfc rFun S) := by
          rw [← hmul, ← cfc_const_mul 2 (fun t : ℝ => t * rFun t) S (hf := (continuous_id.mul hrCont).continuousOn)]
          congr 1; funext t; dsimp [hFun, rFun]; ring
        rw [hreal, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.coe_smul]
    obtain ⟨hrB1, _, hhB1, _⟩ := hpoly B hBsa
    obtain ⟨_, hrV2, _, hhV2⟩ := hpoly V hVsa
    have hrB1' : rB * (1 + B * B) = 1 := hrB1
    have hhB1' : hB = (2 : ℂ) • (rB * B) := hhB1
    have hrV2' : (1 + V * V) * rV = 1 := hrV2
    have hhV2' : hV = (2 : ℂ) • (V * rV) := hhV2
    have hres : hB - hV = (2 : ℂ) • (rB * (B - V) * rV) - hB * (B - V) * V * rV := by
      have hB_eq : hB = (2 : ℂ) • (rB * B * rV) + hB * V * V * rV := by
        calc hB = hB * 1 := (mul_one _).symm
          _ = hB * ((1 + V * V) * rV) := by rw [hrV2']
          _ = hB * rV + hB * V * V * rV := by noncomm_ring
          _ = (2 : ℂ) • (rB * B * rV) + hB * V * V * rV := by
              congr 1
              rw [hhB1', smul_mul_assoc, mul_assoc]
      have hV_eq : hV = (2 : ℂ) • (rB * V * rV) + hB * B * V * rV := by
        calc hV = 1 * hV := (one_mul _).symm
          _ = (rB * (1 + B * B)) * hV := by rw [hrB1']
          _ = (rB * (1 + B * B)) * ((2 : ℂ) • (V * rV)) := by rw [hhV2']
          _ = (2 : ℂ) • (rB * V * rV) + ((2 : ℂ) • (rB * B)) * B * V * rV := by
              simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, mul_assoc, smul_add]
          _ = (2 : ℂ) • (rB * V * rV) + hB * B * V * rV := by rw [← hhB1']
      conv_lhs => rw [hB_eq, hV_eq]
      simp only [mul_sub, sub_mul, smul_sub]
      abel
    have hrVe₁ : rV e₁ = ((2 : ℂ)⁻¹) • e₁ := by
      have h1V : (1 + V * V) e₁ = (2 : ℂ) • e₁ := by
        simp [hVe₁, hVe₂, two_smul]
      have happly := congrArg (fun L : H →L[ℂ] H => L e₁) (hpoly V hVsa).1
      change rV ((1 + V * V) e₁) = e₁ at happly
      rw [h1V, map_smul] at happly
      calc rV e₁ = ((2 : ℂ)⁻¹ * (2 : ℂ)) • rV e₁ := by simp
        _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • rV e₁) := by rw [mul_smul]
        _ = (2 : ℂ)⁻¹ • e₁ := by rw [happly]
    have hVrVe₁ : V (rV e₁) = ((2 : ℂ)⁻¹) • e₂ := by
      rw [hrVe₁, map_smul, hVe₁]
    have hhVe₁ : hV e₁ = e₂ := by
      rw [hhV2']
      change (2 : ℂ) • V (rV e₁) = e₂
      rw [hVrVe₁, smul_smul]
      norm_num
    rw [← hhVe₁]
    have hdiff : hB e₁ - hV e₁ = (hB - hV) e₁ := rfl
    rw [hdiff, hres]
    have hgoal_eq : ((2 : ℂ) • (rB * (B - V) * rV) - hB * (B - V) * V * rV) e₁ =
        (2 : ℂ) • rB ((B - V) ((2 : ℂ)⁻¹ • e₁)) - hB ((B - V) ((2 : ℂ)⁻¹ • e₂)) := by
      change (2 : ℂ) • rB ((B - V) (rV e₁)) - hB ((B - V) (V (rV e₁))) = _
      rw [hVrVe₁, hrVe₁]
    rw [hgoal_eq]
    have hterm1 : ‖(2 : ℂ) • rB ((B - V) ((2 : ℂ)⁻¹ • e₁))‖ ≤ ‖B e₁ - e₂‖ := by
      rw [map_smul, map_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
      calc ‖rB ((B - V) e₁)‖ ≤ ‖rB‖ * ‖(B - V) e₁‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖(B - V) e₁‖ := mul_le_mul_of_nonneg_right hrB_norm (norm_nonneg _)
        _ = ‖B e₁ - e₂‖ := by simp [hVe₁]
    have hterm2 : ‖hB ((B - V) ((2 : ℂ)⁻¹ • e₂))‖ ≤ (1 / 2 : ℝ) * ‖B e₂ - e₁‖ := by
      rw [map_smul, map_smul, norm_smul, norm_inv, Complex.norm_ofNat]
      calc (2 : ℝ)⁻¹ * ‖hB ((B - V) e₂)‖
          ≤ (2 : ℝ)⁻¹ * (‖hB‖ * ‖(B - V) e₂‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
        _ ≤ (2 : ℝ)⁻¹ * (1 * ‖(B - V) e₂‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhB_norm (norm_nonneg _)) (by positivity)
        _ = (1 / 2 : ℝ) * ‖B e₂ - e₁‖ := by simp [hVe₂, one_div]
    calc ‖(2 : ℂ) • rB ((B - V) ((2 : ℂ)⁻¹ • e₁)) - hB ((B - V) ((2 : ℂ)⁻¹ • e₂))‖
        ≤ ‖(2 : ℂ) • rB ((B - V) ((2 : ℂ)⁻¹ • e₁))‖ + ‖hB ((B - V) ((2 : ℂ)⁻¹ • e₂))‖ :=
          norm_sub_le _ _
      _ ≤ ‖B e₁ - e₂‖ + (1 / 2 : ℝ) * ‖B e₂ - e₁‖ := add_le_add hterm1 hterm2
      _ < ε / 2 + (1 / 2 : ℝ) * (ε / 2) := by linarith
      _ < ε := by linarith

private lemma bounded_approx (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hirr : ∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ a x, x ∈ W → π a x ∈ W) → W = ⊥ ∨ W = ⊤)
    (x : H) (hx : ‖x‖ = 1) (y : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, ‖a‖ ≤ 2 * ‖y‖ ∧ ‖π a x - y‖ < ε := by
  have h1le : ‖(1 : A)‖ ≤ 1 := by
    by_cases hA : Subsingleton A
    · have : (1 : A) = 0 := Subsingleton.elim _ _
      rw [this, norm_zero]; exact zero_le_one
    · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
      rw [norm_one]
  set α : ℂ := ⟪x, y⟫_ℂ
  set z : H := y - α • x
  have hα : ‖α‖ ≤ ‖y‖ := by
    calc ‖⟪x, y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
      _ = ‖y‖ := by rw [hx, one_mul]
  have horth : ⟪x, z⟫_ℂ = 0 := by
    simp [z, α, inner_self_eq_norm_sq_to_K, hx]
  have hz_norm : ‖z‖ ≤ ‖y‖ := by
    have hpyth : ‖y‖ ^ 2 = ‖α • x‖ ^ 2 + ‖z‖ ^ 2 := by
      have hy : y = α • x + z := by simp [z]
      conv_lhs => rw [hy]
      rw [@norm_add_sq ℂ H _ _ _]
      have : ⟪α • x, z⟫_ℂ = 0 := by rw [inner_smul_left, horth, mul_zero]
      simp [this]
    have : ‖z‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖α • x‖]
    nlinarith [norm_nonneg z, norm_nonneg y]
  by_cases hz0 : z = 0
  · refine ⟨α • 1, ?_, ?_⟩
    · calc ‖α • (1 : A)‖ = ‖α‖ * ‖(1 : A)‖ := norm_smul α 1
        _ ≤ ‖y‖ * 1 := mul_le_mul hα h1le (norm_nonneg _) (norm_nonneg _)
        _ ≤ 2 * ‖y‖ := by linarith [norm_nonneg y]
    · have hy : y = α • x := (sub_eq_zero.mp hz0)
      rw [map_smul, map_one, smul_apply, one_apply_eq_self, hy, sub_self, norm_zero]
      exact hε
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let e₂ : H := ((‖z‖ : ℂ)⁻¹) • z
    have he₂ : ‖e₂‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hzpos.le,
        inv_mul_cancel₀ hzpos.ne']
    have horth2 : ⟪x, e₂⟫_ℂ = 0 := by
      simp [e₂, horth]
    obtain ⟨a₀, ha₀_norm, ha₀_approx⟩ := kaplansky_pair π hirr x e₂ hx he₂ horth2 (div_pos hε hzpos)
    refine ⟨α • 1 + ((‖z‖ : ℝ) : ℂ) • a₀, ?_, ?_⟩
    · calc ‖α • (1 : A) + ((‖z‖ : ℝ) : ℂ) • a₀‖
          ≤ ‖α • (1 : A)‖ + ‖((‖z‖ : ℝ) : ℂ) • a₀‖ := norm_add_le _ _
        _ = ‖α‖ * ‖(1 : A)‖ + ‖z‖ * ‖a₀‖ := by
            rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hzpos.le]
        _ ≤ ‖y‖ * 1 + ‖y‖ * 1 := by
            apply add_le_add
            · exact mul_le_mul hα h1le (norm_nonneg _) (norm_nonneg _)
            · exact mul_le_mul hz_norm ha₀_norm (norm_nonneg _) (norm_nonneg _)
        _ = 2 * ‖y‖ := by ring
    · have hy_eq : y = α • x + ((‖z‖ : ℝ) : ℂ) • e₂ := by
        change y = α • x + ((‖z‖ : ℝ) : ℂ) • (((‖z‖ : ℝ) : ℂ)⁻¹ • z)
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hzpos.ne'), one_smul]
        simp [z]
      have hsub : π (α • 1 + ((‖z‖ : ℝ) : ℂ) • a₀) x - y = ((‖z‖ : ℝ) : ℂ) • (π a₀ x - e₂) := by
        conv_lhs => rw [hy_eq]
        rw [map_add, map_smul, map_smul, map_one]
        simp only [add_apply, smul_apply, one_apply_eq_self, smul_sub]
        abel
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hzpos.le]
      exact (lt_div_iff₀' hzpos).mp ha₀_approx

private lemma unital_topIrreducible_imp_algIrreducible (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hirr : ∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ a x, x ∈ W → π a x ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ W : Submodule ℂ H, (∀ a x, x ∈ W → π a x ∈ W) → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    intro y _
    obtain ⟨x₀, hx₀W, hx₀ne⟩ : ∃ x₀ ∈ W, x₀ ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      rw [eq_bot_iff]
      exact h
    let x : H := ((‖x₀‖ : ℂ)⁻¹) • x₀
    have hxW : x ∈ W := W.smul_mem _ hx₀W
    have hx : ‖x‖ = 1 := by
      have hpos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀ne
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        inv_mul_cancel₀ hpos.ne']
    by_cases hy0 : y = 0
    · rw [hy0]; exact W.zero_mem
    · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hstep : ∀ v : H, ∃ a : A, ‖a‖ ≤ 2 * ‖v‖ ∧ ‖π a x - v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
        intro v
        by_cases hv : v = 0
        · refine ⟨0, ?_, ?_⟩ <;> simp [hv]
        · obtain ⟨a, ha1, ha2⟩ := bounded_approx π hirr x hx v
            (ε := (1 / 2 : ℝ) * ‖v‖) (by positivity)
          exact ⟨a, ha1, ha2.le⟩
      choose F hF_norm hF_err using hstep
      let res : ℕ → H := Nat.rec y (fun _ r => r - π (F r) x)
      let seq : ℕ → A := fun n => F (res n)
      have hres_bound : ∀ n, ‖res n‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := by
        intro n
        induction n with
        | zero => simp [res]
        | succ n ih =>
          change ‖res n - π (F (res n)) x‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖y‖
          rw [norm_sub_rev]
          calc ‖π (F (res n)) x - res n‖ ≤ (1 / 2 : ℝ) * ‖res n‖ := hF_err (res n)
            _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖y‖) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
            _ = (1 / 2 : ℝ) ^ (n + 1) * ‖y‖ := by ring
      have hseq_bound : ∀ n, ‖seq n‖ ≤ (2 * ‖y‖) * (1 / 2 : ℝ) ^ n := by
        intro n
        calc ‖seq n‖ ≤ 2 * ‖res n‖ := hF_norm (res n)
          _ ≤ 2 * ((1 / 2 : ℝ) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (hres_bound n) zero_le_two
          _ = (2 * ‖y‖) * (1 / 2 : ℝ) ^ n := by ring
      have hsummable : Summable seq := by
        apply Summable.of_norm_bounded (g := fun n => (2 * ‖y‖) * (1 / 2 : ℝ) ^ n)
        · exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
        · exact hseq_bound
      let a : A := ∑' n, seq n
      have hsum_res : ∀ N, y - ∑ n ∈ Finset.range N, π (seq n) x = res N := by
        intro N
        induction N with
        | zero => simp [res]
        | succ N ih =>
          rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
      have hπcont : Continuous π :=
        AddMonoidHomClass.continuous_of_bound π 1 (fun b => by
          rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le π b)
      have hcont : Continuous (fun b : A => π b x) :=
        (ContinuousLinearMap.apply ℂ H x).continuous.comp hπcont
      have htend1 : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, π (seq n) x) Filter.atTop (nhds (π a x)) := by
        have h1 := hsummable.hasSum.tendsto_sum_nat
        have h2 := (hcont.tendsto a).comp h1
        have hfun : (fun N => π (∑ n ∈ Finset.range N, seq n) x) =
            (fun N => ∑ n ∈ Finset.range N, π (seq n) x) := by
          funext N
          rw [map_sum, sum_apply]
        rwa [Function.comp_def, hfun] at h2
      have htend2 : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, π (seq n) x) Filter.atTop (nhds y) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        apply squeeze_zero (g := fun N => (1 / 2 : ℝ) ^ N * ‖y‖)
        · intro _; exact norm_nonneg _
        · intro N
          rw [norm_sub_rev, hsum_res N]
          exact hres_bound N
        · have h0 : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N * ‖y‖) Filter.atTop (nhds (0 * ‖y‖)) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
              (by positivity) (by norm_num)).mul_const ‖y‖
          simpa using h0
      have hπax : π a x = y := tendsto_nhds_unique htend1 htend2
      rw [← hπax]
      exact hW a x hxW

end UnitalKadison

private lemma part1 (A H : Type) [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    algAlgIrreducible π ↔ algTopIrreducible π := by
  constructor
  · intro h W _ hW
    exact h W hW
  · intro hirr
    let π' : Unitization ℂ A →⋆ₐ[ℂ] (H →L[ℂ] H) := Unitization.starLift π
    have hinv_iff : ∀ W : Submodule ℂ H,
        algInvariant π W ↔ (∀ b : Unitization ℂ A, ∀ x ∈ W, π' b x ∈ W) := by
      intro W
      constructor
      · intro hW b x hx
        induction b using Unitization.ind with
        | inl_add_inr c a =>
          simp only [π', map_add, add_apply]
          have h1 : (Unitization.starLift π) (Unitization.inl c) x = c • x := by
            change (Unitization.starLift π) (algebraMap ℂ (Unitization ℂ A) c) x = c • x
            simp [Algebra.algebraMap_eq_smul_one]
          have h2 : (Unitization.starLift π) (a : Unitization ℂ A) x = π a x := by
            have hsym := Unitization.starLift.symm_apply_apply π
            have hval := congrArg (fun f : A →⋆ₙₐ[ℂ] (H →L[ℂ] H) => f a x) hsym
            simpa [Unitization.starLift_symm_apply_apply] using hval
          rw [h1, h2]
          exact W.add_mem (W.smul_mem c hx) (hW a x hx)
      · intro hW a x hx
        have h := hW (a : Unitization ℂ A) x hx
        have h2 : π' (a : Unitization ℂ A) x = π a x := by
          have hsym := Unitization.starLift.symm_apply_apply π
          have hval := congrArg (fun f : A →⋆ₙₐ[ℂ] (H →L[ℂ] H) => f a x) hsym
          simpa [π', Unitization.starLift_symm_apply_apply] using hval
        rwa [h2] at h
    intro W hW
    exact unital_topIrreducible_imp_algIrreducible π'
      (fun U hU hUinv => hirr U hU ((hinv_iff U).mpr hUinv))
      W ((hinv_iff W).mp hW)

private lemma star_unitary_clm {G H : Type} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : G →* H ≃ₗᵢ[ℂ] H) (g : G) :
    star ((ρ g).toLinearIsometry.toContinuousLinearMap) =
      (ρ g⁻¹).toLinearIsometry.toContinuousLinearMap := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪x, ρ g y⟫_ℂ = ⟪ρ g⁻¹ x, y⟫_ℂ
  have := (ρ g).inner_map_map (ρ g⁻¹ x) y
  rw [← this]
  have hmul : ρ g (ρ g⁻¹ x) = x := by
    calc ρ g (ρ g⁻¹ x) = (ρ g * ρ g⁻¹) x := rfl
      _ = ρ (g * g⁻¹) x := by rw [← map_mul]
      _ = x := by simp
  rw [hmul]

private def invariantStarSubalgebra {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : Submodule ℂ H) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T | (∀ x ∈ W, T x ∈ W) ∧ (∀ x ∈ W, star T x ∈ W)}
  mul_mem' := fun ha hb => ⟨fun x hx => ha.1 _ (hb.1 x hx),
    fun x hx => by rw [star_mul]; exact hb.2 _ (ha.2 x hx)⟩
  one_mem' := ⟨fun x hx => hx, fun x hx => by simpa using hx⟩
  add_mem' := fun ha hb => ⟨fun x hx => W.add_mem (ha.1 x hx) (hb.1 x hx),
    fun x hx => by rw [star_add]; exact W.add_mem (ha.2 x hx) (hb.2 x hx)⟩
  zero_mem' := ⟨fun _ _ => W.zero_mem, fun _ _ => by simp⟩
  algebraMap_mem' := fun c =>
    ⟨fun x hx => by simpa [Algebra.algebraMap_eq_smul_one] using W.smul_mem c hx,
     fun x hx => by
       rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
       simpa using W.smul_mem (star c) hx⟩
  star_mem' := fun ha => ⟨ha.2, by simpa using ha.1⟩

private lemma part2 (G H : Type) [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : G →* H ≃ₗᵢ[ℂ] H) :
    let A := generatedCStarAlgebra ρ
    (∀ W : Submodule ℂ H, IsClosed (W : Set H) →
      (groupInvariant ρ W ↔ ∀ T ∈ A, ∀ x ∈ W, T x ∈ W)) ∧
    (groupTopIrreducible ρ ↔
      ∀ W : Submodule ℂ H, (∀ T ∈ A, ∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = ⊤) := by
  intro A
  have hclosed_iff : ∀ W : Submodule ℂ H, IsClosed (W : Set H) →
      (groupInvariant ρ W ↔ ∀ T ∈ A, ∀ x ∈ W, T x ∈ W) := by
    intro W hW
    constructor
    · intro hinv
      let S := invariantStarSubalgebra W
      have hSclosed : IsClosed (S : Set (H →L[ℂ] H)) := by
        have h1 : IsClosed {T : H →L[ℂ] H | ∀ x ∈ W, T x ∈ W} := by
          have : {T : H →L[ℂ] H | ∀ x ∈ W, T x ∈ W} = ⋂ x ∈ (W : Set H), {T | T x ∈ W} := by
            ext T; simp
          rw [this]
          exact isClosed_biInter fun x _ => hW.preimage (ContinuousLinearMap.apply ℂ H x).continuous
        have h2 : IsClosed {T : H →L[ℂ] H | ∀ x ∈ W, star T x ∈ W} :=
          h1.preimage continuous_star
        exact h1.inter h2
      have hgen : StarAlgebra.adjoin ℂ
          (Set.range fun g => (ρ g).toLinearIsometry.toContinuousLinearMap) ≤ S := by
        apply StarAlgebra.adjoin_le
        rintro _ ⟨g, rfl⟩
        exact ⟨fun x hx => hinv g x hx,
          fun x hx => by rw [star_unitary_clm ρ g]; exact hinv g⁻¹ x hx⟩
      have hAle : A ≤ S := StarSubalgebra.topologicalClosure_minimal hgen hSclosed
      intro T hT x hx
      exact (hAle hT).1 x hx
    · intro hinv g x hx
      have hmem : (ρ g).toLinearIsometry.toContinuousLinearMap ∈ A :=
        subset_closure (StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩)
      exact hinv _ hmem x hx
  refine ⟨hclosed_iff, ?_⟩
  have : IsClosed (A : Set (H →L[ℂ] H)) := by
    dsimp only [A, generatedCStarAlgebra]
    rw [StarSubalgebra.topologicalClosure_coe]
    exact isClosed_closure
  let : CStarAlgebra ↥A := StarSubalgebra.cstarAlgebra A
  let π : ↥A →⋆ₙₐ[ℂ] (H →L[ℂ] H) := A.subtype.toNonUnitalStarAlgHom
  have htop_iff : groupTopIrreducible ρ ↔ algTopIrreducible π := by
    constructor
    · intro h W hW hinv
      exact h W hW ((hclosed_iff W hW).mpr fun T hT x hx => hinv ⟨T, hT⟩ x hx)
    · intro h W hW hinv
      exact h W hW fun a x hx => (hclosed_iff W hW).mp hinv a.1 a.2 x hx
  rw [htop_iff, ← part1 ↥A H π]
  constructor
  · intro h W hW
    exact h W fun a x hx => hW a.1 a.2 x hx
  · intro h W hW
    exact h W fun T hT x hx => hW ⟨T, hT⟩ x hx

private lemma part3 (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SigmaCompactSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : G →* H ≃ₗᵢ[ℂ] H) (hc : ∀ x, Continuous fun g => ρ g x) :
    (groupAlgIrreducible ρ ↔ FiniteDimensional ℂ H ∧ groupTopIrreducible ρ) ∧
    (¬ FiniteDimensional ℂ H → ∀ x : H, x ≠ 0 →
      let W := Submodule.span ℂ (Set.range fun g => ρ g x)
      groupInvariant ρ W ∧ W ≠ ⊥ ∧ W ≠ ⊤ ∧
        (groupTopIrreducible ρ → Dense (W : Set H))) := by
  have horbit : ¬ FiniteDimensional ℂ H → ∀ x : H, x ≠ 0 →
      let W := Submodule.span ℂ (Set.range fun g => ρ g x)
      groupInvariant ρ W ∧ W ≠ ⊥ ∧ W ≠ ⊤ ∧
        (groupTopIrreducible ρ → Dense (W : Set H)) := by
    intro hinf x hx W
    have mem (g : G) : ρ g x ∈ W := Submodule.subset_span ⟨g, rfl⟩
    have xm : x ∈ W := by have h := mem 1; rw [map_one] at h; exact h
    have inv : groupInvariant ρ W := by
      intro g y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨k, rfl⟩ := hz
        have h := mem (g * k); rw [map_mul] at h; exact h
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact W.add_mem ha hb
      | smul a b _ hb => rw [map_smul]; exact W.smul_mem a hb
    refine ⟨inv, ?_, ?_, ?_⟩
    · intro h
      exact hx (by simpa [h] using xm)
    · intro h
      let F (n : ℕ) (p : Fin n → ℂ × G) := ∑ i, (p i).1 • ρ (p i).2 x
      have cont (n : ℕ) : Continuous (F n) := by
        unfold F
        exact continuous_finsetSum _ fun i _ =>
          (continuous_apply i).fst.smul ((hc x).comp (continuous_apply i).snd)
      have cover : (⋃ n, Set.range (F n)) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro y
        have hy : y ∈ W := h.symm ▸ Submodule.mem_top
        obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
        let e := Fintype.equivFin c.support
        refine Set.mem_iUnion.mpr ⟨Fintype.card c.support, fun i => (c (e.symm i), (e.symm i).val), ?_⟩
        unfold F Finsupp.sum
        rw [← Finset.sum_attach c.support]
        exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      obtain ⟨K, hK, hu⟩ := isSigmaCompact_iUnion (fun n => Set.range (F n))
        (fun n => isSigmaCompact_range (cont n))
      obtain ⟨n, z, hz⟩ := nonempty_interior_of_iUnion_of_closed
        (fun n => (hK n).isClosed) (hu.trans cover)
      obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)
      exact hinf (FiniteDimensional.of_isCompact_closedBall ℂ hr
        ((hK n).of_isClosed_subset Metric.isClosed_closedBall hs))
    · intro hirr
      have hi : groupInvariant ρ W.topologicalClosure := by
        intro g y hy
        exact closure_minimal (s := (W : Set H))
          (t := (ρ g) ⁻¹' closure (W : Set H))
          (fun a ha => subset_closure (inv g a ha))
          (isClosed_closure.preimage (ρ g).continuous) hy
      rcases hirr _ W.isClosed_topologicalClosure hi with hb | ht
      · have hxm := W.le_topologicalClosure xm
        exact (hx (by simpa [hb] using hxm)).elim
      · intro y
        change y ∈ W.topologicalClosure
        rw [ht]
        exact Submodule.mem_top
  refine ⟨?_, horbit⟩
  constructor
  · intro halg
    refine ⟨?_, fun W _ hW => halg W hW⟩
    by_contra hinf
    have hnt : Nontrivial H := by
      by_contra hsub
      have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hsub
      exact hinf inferInstance
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    obtain ⟨hinv, hbot, htop, _⟩ := horbit hinf x hx
    rcases halg _ hinv with h | h
    · exact hbot h
    · exact htop h
  · rintro ⟨hfd, htop⟩ W hW
    have := hfd
    exact htop W W.closed_of_finiteDimensional hW

private structure Heis where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

private lemma heis_ext {x y : Heis} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; cases ha; cases hb; cases hc; rfl

private instance : Mul Heis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.b * y.a⟩⟩
private instance : One Heis := ⟨⟨0, 0, 0⟩⟩
private instance : Inv Heis := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.b * x.a⟩⟩

private instance : Group Heis where
  mul_assoc x y z := by
    apply heis_ext
    · change (x.a + y.a) + z.a = x.a + (y.a + z.a); ring
    · change (x.b + y.b) + z.b = x.b + (y.b + z.b); ring
    · change (x.c + y.c + x.b * y.a) + z.c + (x.b + y.b) * z.a =
        x.c + (y.c + z.c + y.b * z.a) + x.b * (y.a + z.a); ring
  one_mul x := by
    apply heis_ext
    · change 0 + x.a = x.a; ring
    · change 0 + x.b = x.b; ring
    · change 0 + x.c + 0 * x.a = x.c; ring
  mul_one x := by
    apply heis_ext
    · change x.a + 0 = x.a; ring
    · change x.b + 0 = x.b; ring
    · change x.c + 0 + x.b * 0 = x.c; ring
  inv_mul_cancel x := by
    apply heis_ext
    · change -x.a + x.a = 0; ring
    · change -x.b + x.b = 0; ring
    · change (-x.c + x.b * x.a) + x.c + (-x.b) * x.a = 0; ring

private def heisEquiv : Heis ≃ ℤ × ℤ × ℤ where
  toFun x := (x.a, x.b, x.c)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

private noncomputable def ω : ℂ := ((3 : ℂ) + 4 * Complex.I) / 5

private lemma ω_norm : ‖ω‖ = 1 := by
  have hsq : ‖ω‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [ω, Complex.normSq_apply]
    norm_num
  nlinarith [norm_nonneg ω]

private lemma ω_ne_zero : ω ≠ 0 := by
  intro h
  have := ω_norm
  rw [h, norm_zero] at this
  norm_num at this

private lemma three_add_four_I_pow_mod (n : ℕ) :
    ∃ a b : ℤ, ((3 : ℂ) + 4 * Complex.I) ^ (n + 1) = (a : ℂ) + (b : ℂ) * Complex.I ∧
      a % 5 = 3 ∧ b % 5 = 4 := by
  induction n with
  | zero =>
    exact ⟨3, 4, by simp, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨a, b, hab, ha, hb⟩ := ih
    refine ⟨3 * a - 4 * b, 4 * a + 3 * b, ?_, ?_, ?_⟩
    · rw [pow_succ, hab]
      push_cast
      ring_nf
      simp [Complex.I_sq]
      ring
    · omega
    · omega

private lemma ω_zpow_ne_one {k : ℤ} (hk : k ≠ 0) : ω ^ k ≠ 1 := by
  have hnat : ∀ n : ℕ, ω ^ (n + 1) ≠ 1 := by
    intro n h
    obtain ⟨a, b, hab, _, hb⟩ := three_add_four_I_pow_mod n
    have h1 : ((3 : ℂ) + 4 * Complex.I) ^ (n + 1) = (5 : ℂ) ^ (n + 1) := by
      have : (((3 : ℂ) + 4 * Complex.I) / 5) ^ (n + 1) = 1 := h
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (by norm_num))] at this
      exact this
    rw [hab] at h1
    have him := congrArg Complex.im h1
    have h5im : ((5 : ℂ) ^ (n + 1)).im = 0 := by
      norm_cast
    rw [h5im] at him
    simp at him
    have hb0 : b = 0 := Int.cast_eq_zero.mp him
    omega
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact (hk rfl).elim
    | succ n =>
      change ω ^ ((n + 1 : ℕ) : ℤ) ≠ 1
      rw [zpow_natCast]
      exact hnat n
  | negSucc n =>
    intro h
    have h1 : ω ^ (n + 1) = 1 := by
      have := zpow_negSucc ω n
      rw [h] at this
      exact inv_eq_one.mp this.symm
    exact hnat n h1

private lemma ω_zpow_inj {m n : ℤ} (h : ω ^ m = ω ^ n) : m = n := by
  by_contra hne
  have hsub : m - n ≠ 0 := sub_ne_zero.mpr hne
  apply ω_zpow_ne_one hsub
  rw [zpow_sub₀ ω_ne_zero, h, div_self (zpow_ne_zero n ω_ne_zero)]

private noncomputable abbrev L2Z := lp (fun _ : ℤ => ℂ) 2

private noncomputable def heisToFun (g : Heis) (f : L2Z) : L2Z :=
  ⟨fun n => ω ^ (g.c + g.b * (n - g.a)) * f (n - g.a), by
    have hf : Summable (fun n : ℤ => ‖f n‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp f)
    have hmem : Summable (fun n : ℤ => ‖f (n - g.a)‖ ^ (2 : ENNReal).toReal) :=
      (Equiv.subRight g.a).summable_iff.mpr hf
    change Memℓp (fun n => ω ^ (g.c + g.b * (n - g.a)) * f (n - g.a)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hnorm : ∀ n, ‖ω ^ (g.c + g.b * (n - g.a)) * f (n - g.a)‖ ^ (2 : ENNReal).toReal =
        ‖f (n - g.a)‖ ^ (2 : ENNReal).toReal := by
      intro n
      rw [norm_mul, norm_zpow, ω_norm, one_zpow, one_mul]
    simp_rw [hnorm]
    exact hmem⟩

private lemma heisToFun_apply (g : Heis) (f : L2Z) (n : ℤ) :
    heisToFun g f n = ω ^ (g.c + g.b * (n - g.a)) * f (n - g.a) := rfl

private noncomputable def heisOp (g : Heis) : L2Z ≃ₗᵢ[ℂ] L2Z where
  toFun := heisToFun g
  invFun := heisToFun g⁻¹
  map_add' f₁ f₂ := by
    ext n
    simp only [heisToFun_apply, lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' r f := by
    ext n
    simp only [heisToFun_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv f := by
    ext n
    simp only [heisToFun_apply]
    change ω ^ (-g.c + g.b * g.a + (-g.b) * (n - (-g.a))) *
      (ω ^ (g.c + g.b * (n - (-g.a) - g.a)) * f (n - (-g.a) - g.a)) = f n
    rw [sub_neg_eq_add, add_sub_cancel_right, ← mul_assoc, ← zpow_add₀ ω_ne_zero]
    have h0 : -g.c + g.b * g.a + -g.b * (n + g.a) + (g.c + g.b * n) = 0 := by ring
    rw [h0, zpow_zero, one_mul]
  right_inv f := by
    ext n
    simp only [heisToFun_apply]
    change ω ^ (g.c + g.b * (n - g.a)) *
      (ω ^ (-g.c + g.b * g.a + (-g.b) * (n - g.a - (-g.a))) * f (n - g.a - (-g.a))) = f n
    rw [sub_neg_eq_add, sub_add_cancel, ← mul_assoc, ← zpow_add₀ ω_ne_zero]
    have h0 : g.c + g.b * (n - g.a) + (-g.c + g.b * g.a + -g.b * n) = 0 := by ring
    rw [h0, zpow_zero, one_mul]
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    congr 1
    have h1 : (fun n => ‖heisToFun g f n‖ ^ (2 : ENNReal).toReal) =
        (fun n => ‖f (n - g.a)‖ ^ (2 : ENNReal).toReal) := by
      funext n
      rw [heisToFun_apply, norm_mul, norm_zpow, ω_norm, one_zpow, one_mul]
    change ∑' n, ‖heisToFun g f n‖ ^ (2 : ENNReal).toReal = ∑' m, ‖f m‖ ^ (2 : ENNReal).toReal
    rw [h1]
    exact (Equiv.subRight g.a).tsum_eq (fun m => ‖f m‖ ^ (2 : ENNReal).toReal)

private noncomputable def heisRep : Heis →* L2Z ≃ₗᵢ[ℂ] L2Z where
  toFun := heisOp
  map_one' := by
    ext f n
    change heisToFun 1 f n = f n
    rw [heisToFun_apply]
    change ω ^ (0 + 0 * (n - 0)) * f (n - 0) = f n
    simp
  map_mul' g₁ g₂ := by
    ext f n
    change heisToFun (g₁ * g₂) f n = heisToFun g₁ (heisToFun g₂ f) n
    simp only [heisToFun_apply]
    change ω ^ (g₁.c + g₂.c + g₁.b * g₂.a + (g₁.b + g₂.b) * (n - (g₁.a + g₂.a))) *
        f (n - (g₁.a + g₂.a)) =
      ω ^ (g₁.c + g₁.b * (n - g₁.a)) *
        (ω ^ (g₂.c + g₂.b * (n - g₁.a - g₂.a)) * f (n - g₁.a - g₂.a))
    rw [← mul_assoc, ← zpow_add₀ ω_ne_zero]
    have h1 : g₁.c + g₂.c + g₁.b * g₂.a + (g₁.b + g₂.b) * (n - (g₁.a + g₂.a)) =
        (g₁.c + g₁.b * (n - g₁.a)) + (g₂.c + g₂.b * (n - g₁.a - g₂.a)) := by ring
    have h2 : n - (g₁.a + g₂.a) = n - g₁.a - g₂.a := by ring
    rw [h1, h2]

private lemma heisRep_apply (g : Heis) (f : L2Z) (n : ℤ) :
    heisRep g f n = ω ^ (g.c + g.b * (n - g.a)) * f (n - g.a) := rfl

private lemma l2z_not_finiteDimensional : ¬ FiniteDimensional ℂ L2Z := by
  intro hfd
  have hli : LinearIndependent ℂ (fun n : ℤ => lp.single 2 n (1 : ℂ)) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h0 := congrArg (fun f : L2Z => f i) hc
    simp only [lp.coeFn_zero, Pi.zero_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
      Pi.smul_apply, lp.single_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_single i] at h0
    · simpa using h0
    · intro b _ hbi; simp [Pi.single_eq_of_ne (Ne.symm hbi)]
    · intro hni; exact (hni hi).elim
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

private lemma heisRep_topIrreducible : groupTopIrreducible heisRep := by
  intro W hW hinv
  have : CompleteSpace W := hW.completeSpace_coe
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let P : L2Z →L[ℂ] L2Z := W.starProjection
  have hPcomm : ∀ g : Heis, ∀ f : L2Z, P (heisRep g f) = heisRep g (P f) := by
    intro g f
    have h1 : heisRep g (P f) ∈ W := hinv g _ (W.starProjection_apply_mem f)
    have h2 : heisRep g f - heisRep g (P f) ∈ Wᗮ := by
      rw [← map_sub, Submodule.mem_orthogonal]
      intro y hy
      have hgy : heisRep g⁻¹ y ∈ W := hinv g⁻¹ y hy
      have hinner : ⟪y, heisRep g (f - P f)⟫_ℂ = ⟪heisRep g⁻¹ y, f - P f⟫_ℂ := by
        have := (heisRep g).inner_map_map (heisRep g⁻¹ y) (f - P f)
        have hmul : heisRep g (heisRep g⁻¹ y) = y := by
          calc heisRep g (heisRep g⁻¹ y) = (heisRep g * heisRep g⁻¹) y := rfl
            _ = heisRep (g * g⁻¹) y := by rw [← map_mul]
            _ = y := by simp
        rw [hmul] at this
        exact this
      rw [hinner]
      exact (Submodule.mem_orthogonal W _).mp (W.sub_starProjection_mem_orthogonal f) _ hgy
    exact Submodule.eq_starProjection_of_mem_orthogonal h1 h2
  let e (n : ℤ) : L2Z := lp.single 2 n (1 : ℂ)
  have hinner_e : ∀ (n : ℤ) (f : L2Z), ⟪e n, f⟫_ℂ = f n := by
    intro n f
    have hsum : HasSum (fun i : ℤ => ⟪(e n) i, f i⟫_ℂ) ⟪e n, f⟫_ℂ := lp.hasSum_inner (e n) f
    have hsingle : HasSum (fun i : ℤ => ⟪(e n) i, f i⟫_ℂ) (f n) := by
      have hs : HasSum (fun i : ℤ => ⟪(e n) i, f i⟫_ℂ) ⟪(e n) n, f n⟫_ℂ :=
        hasSum_single n (fun b hb => by simp [e, lp.single_apply, Pi.single_eq_of_ne hb])
      simpa [e, lp.single_apply] using hs
    exact hsum.unique hsingle
  have hM : ∀ n, heisRep ⟨0, 1, 0⟩ (e n) = ω ^ n • e n := by
    intro n
    ext m
    rw [heisRep_apply]
    by_cases h : m = n
    · subst h; simp [e, lp.single_apply]
    · simp [e, lp.single_apply, Pi.single_eq_of_ne h]
  have hS : ∀ n, heisRep ⟨1, 0, 0⟩ (e n) = e (n + 1) := by
    intro n
    ext m
    rw [heisRep_apply]
    by_cases h : m = n + 1
    · subst h; simp [e, lp.single_apply]
    · have h' : m - 1 ≠ n := by omega
      simp [e, lp.single_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
  have hdiag : ∀ m n, m ≠ n → P (e n) m = 0 := by
    intro m n hmn
    have h1 := congrArg (fun f : L2Z => f m) (hPcomm ⟨0, 1, 0⟩ (e n))
    rw [hM n, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, heisRep_apply] at h1
    simp only [zero_add, one_mul, sub_zero] at h1
    have h2 : (ω ^ n - ω ^ m) * P (e n) m = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with hω | h0
    · exact (hmn (ω_zpow_inj (sub_eq_zero.mp hω).symm)).elim
    · exact h0
  have hPe : ∀ n, P (e n) = (P (e n) n) • e n := by
    intro n
    ext m
    by_cases h : m = n
    · subst h; simp [e, lp.single_apply]
    · simp [e, lp.single_apply, Pi.single_eq_of_ne h, hdiag m n h]
  have hconst : ∀ n, P (e n) n = P (e 0) 0 := by
    have hstep : ∀ n, P (e (n + 1)) (n + 1) = P (e n) n := by
      intro n
      have h1 := congrArg (fun f : L2Z => f (n + 1)) (hPcomm ⟨1, 0, 0⟩ (e n))
      rw [hS n, heisRep_apply] at h1
      simpa using h1
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [hstep k, ih]
    | pred k ih =>
      have h1 := hstep (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h1
      rw [← h1, ih]
  set c : ℂ := P (e 0) 0
  have hPscalar : ∀ f : L2Z, P f = c • f := by
    intro f
    ext n
    rw [← hinner_e n (P f)]
    change ⟪e n, W.starProjection f⟫_ℂ = (c • f) n
    rw [← Submodule.inner_starProjection_left_eq_right]
    change ⟪P (e n), f⟫_ℂ = (c • f) n
    rw [hPe n, hconst n, inner_smul_left, hinner_e n f]
    have hc_real : starRingEnd ℂ c = c := by
      have hsym := Submodule.inner_starProjection_left_eq_right (K := W) (e 0) (e 0)
      change ⟪P (e 0), e 0⟫_ℂ = ⟪e 0, P (e 0)⟫_ℂ at hsym
      rw [hinner_e 0 (P (e 0)), ← inner_conj_symm, hinner_e 0 (P (e 0))] at hsym
      exact hsym
    rw [hc_real]
    rfl
  have hidem : c * c = c := by
    have h1 : P (P (e 0)) = P (e 0) :=
      W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem (e 0))
    rw [hPscalar (P (e 0)), hPscalar (e 0), smul_smul] at h1
    have h2 := congrArg (fun f : L2Z => f 0) h1
    simpa [e, lp.single_apply] using h2
  have hc01 : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by linear_combination hidem
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hc01 with hc0 | hc1
  · left
    rw [eq_bot_iff]
    intro f hf
    have := W.starProjection_eq_self_iff.mpr hf
    rw [hPscalar f, hc0, zero_smul] at this
    exact this.symm
  · right
    rw [eq_top_iff]
    intro f _
    rw [← W.starProjection_eq_self_iff, hPscalar f, hc1, one_smul]

private lemma part4 :
    ∃ (G H : Type) (_ : Group G) (_ : TopologicalSpace G)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      IsTopologicalGroup G ∧ LocallyCompactSpace G ∧ SigmaCompactSpace G ∧ Countable G ∧
      ¬ FiniteDimensional ℂ H ∧
      ∃ ρ : G →* H ≃ₗᵢ[ℂ] H,
        (∀ x, Continuous fun g => ρ g x) ∧
        groupTopIrreducible ρ ∧ ¬ groupAlgIrreducible ρ ∧
        StarAlgebra.adjoin ℂ (Set.range fun g => (ρ g).toLinearIsometry.toContinuousLinearMap) <
          generatedCStarAlgebra ρ := by
  let : TopologicalSpace Heis := ⊥
  have : DiscreteTopology Heis := ⟨rfl⟩
  have hcount : Countable Heis := (Equiv.countable_iff heisEquiv).mpr inferInstance
  have hsigma : SigmaCompactSpace Heis :=
    SigmaCompactSpace.of_countable (Set.range fun g : Heis => ({g} : Set Heis))
      (Set.countable_range _) (by rintro _ ⟨g, rfl⟩; exact isCompact_singleton)
      (by ext g; simp)
  have hcont : ∀ x : L2Z, Continuous fun g : Heis => heisRep g x :=
    fun _ => continuous_of_discreteTopology
  have hnot_alg : ¬ groupAlgIrreducible heisRep := by
    intro halg
    have hfd := ((part3 Heis L2Z heisRep hcont).1.mp halg).1
    exact l2z_not_finiteDimensional hfd
  have hstrict :
      StarAlgebra.adjoin ℂ (Set.range fun g => (heisRep g).toLinearIsometry.toContinuousLinearMap) <
        generatedCStarAlgebra heisRep := by
    refine lt_of_le_of_ne (fun T hT => subset_closure hT) ?_
    intro heq
    apply hnot_alg
    intro W hW
    let S := invariantStarSubalgebra W
    have hgen : StarAlgebra.adjoin ℂ
        (Set.range fun g => (heisRep g).toLinearIsometry.toContinuousLinearMap) ≤ S := by
      apply StarAlgebra.adjoin_le
      rintro _ ⟨g, rfl⟩
      exact ⟨fun x hx => hW g x hx,
        fun x hx => by rw [star_unitary_clm heisRep g]; exact hW g⁻¹ x hx⟩
    rw [heq] at hgen
    exact ((part2 Heis L2Z heisRep).2.mp heisRep_topIrreducible) W
      (fun T hT x hx => (hgen hT).1 x hx)
  exact ⟨Heis, L2Z, inferInstance, ⊥, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hsigma, hcount, l2z_not_finiteDimensional,
    heisRep, hcont, heisRep_topIrreducible, hnot_alg, hstrict⟩

private lemma part5 (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ LocallyCompactSpace G ∧ T2Space G ∧
      ∃ ρ : G →* H ≃ₗᵢ[ℂ] H,
        (∀ x, Continuous fun g => ρ g x) ∧ groupAlgIrreducible ρ := by
  let : TopologicalSpace (H ≃ₗᵢ[ℂ] H) := ⊥
  have : DiscreteTopology (H ≃ₗᵢ[ℂ] H) := ⟨rfl⟩
  refine ⟨H ≃ₗᵢ[ℂ] H, inferInstance, ⊥, inferInstance, inferInstance, inferInstance,
    MonoidHom.id _, fun _ => continuous_of_discreteTopology, ?_⟩
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    intro y _
    by_cases hy0 : y = 0
    · rw [hy0]; exact W.zero_mem
    · obtain ⟨x₀, hx₀W, hx₀ne⟩ : ∃ x₀ ∈ W, x₀ ≠ 0 := by
        by_contra h
        push Not at h
        apply hbot
        rw [eq_bot_iff]
        exact h
      let u : H := ((‖x₀‖ : ℂ)⁻¹) • x₀
      let v : H := ((‖y‖ : ℂ)⁻¹) • y
      have huW : u ∈ W := W.smul_mem _ hx₀W
      have hu : ‖u‖ = 1 := by
        have hpos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀ne
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          inv_mul_cancel₀ hpos.ne']
      have hv : ‖v‖ = 1 := by
        have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          inv_mul_cancel₀ hpos.ne']
      let lam : ℂ := if ⟪u, v⟫_ℂ = 0 then 1 else starRingEnd ℂ ⟪u, v⟫_ℂ / ‖⟪u, v⟫_ℂ‖
      have hlam_norm : ‖lam‖ = 1 := by
        dsimp [lam]
        split_ifs with h0
        · simp
        · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr h0)]
      let v' : H := lam • v
      have hv' : ‖v'‖ = 1 := by rw [norm_smul, hlam_norm, hv, mul_one]
      have huv'_real : ⟪u, v'⟫_ℂ = (‖⟪u, v⟫_ℂ‖ : ℂ) := by
        dsimp [v', lam]
        rw [inner_smul_right]
        split_ifs with h0
        · simp [h0]
        · rw [div_mul_eq_mul_div, Complex.conj_mul']
          have hne : (‖⟪u, v⟫_ℂ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
          field_simp [hne]
      have hv'_in_W : v' ∈ W := by
        by_cases heq : u = v'
        · rwa [← heq]
        · set w : H := u - v'
          have hw0 : w ≠ 0 := sub_ne_zero.mpr heq
          have hw_norm : 0 < ‖w‖ ^ 2 := by positivity
          let R : H →ₗ[ℂ] H :=
            { toFun := fun z => z - ((2 : ℂ) * ⟪w, z⟫_ℂ / ((‖w‖ : ℂ) ^ 2)) • w
              map_add' := fun z₁ z₂ => by
                simp only [inner_add_right, mul_add, add_div, add_smul]
                abel
              map_smul' := fun c z => by
                simp only [inner_smul_right, RingHom.id_apply]
                rw [show (2 : ℂ) * (c * ⟪w, z⟫_ℂ) / ((‖w‖ : ℂ) ^ 2) =
                  c * ((2 : ℂ) * ⟪w, z⟫_ℂ / ((‖w‖ : ℂ) ^ 2)) by ring, mul_smul, ← smul_sub] }
          have hR_inv : ∀ z, R (R z) = z := by
            intro z
            simp only [R, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, inner_smul_right]
            have hww : ⟪w, w⟫_ℂ = (‖w‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K w
            rw [hww]
            have hne : (‖w‖ : ℂ) ^ 2 ≠ 0 := by
              exact_mod_cast hw_norm.ne'
            rw [div_mul_cancel₀ _ hne]
            have hcoeff : (2 : ℂ) * (⟪w, z⟫_ℂ - 2 * ⟪w, z⟫_ℂ) / (‖w‖ : ℂ) ^ 2 =
                -((2 : ℂ) * ⟪w, z⟫_ℂ / (‖w‖ : ℂ) ^ 2) := by ring
            rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
          have hR_norm : ∀ z, ‖R z‖ = ‖z‖ := by
            intro z
            have hsq : ‖R z‖ ^ 2 = ‖z‖ ^ 2 := by
              simp only [R, LinearMap.coe_mk, AddHom.coe_mk]
              rw [@norm_sub_sq ℂ H _ _ _]
              set a : ℂ := (2 : ℂ) * ⟪w, z⟫_ℂ / (‖w‖ : ℂ) ^ 2
              have hre : RCLike.re ⟪z, a • w⟫_ℂ = 2 * ‖⟪w, z⟫_ℂ‖ ^ 2 / ‖w‖ ^ 2 := by
                rw [inner_smul_right]
                have hzw : ⟪z, w⟫_ℂ = starRingEnd ℂ ⟪w, z⟫_ℂ := (inner_conj_symm z w).symm
                rw [hzw]
                have hcalc : a * starRingEnd ℂ ⟪w, z⟫_ℂ =
                    ((2 * ‖⟪w, z⟫_ℂ‖ ^ 2 / ‖w‖ ^ 2 : ℝ) : ℂ) := by
                  dsimp [a]
                  rw [div_mul_eq_mul_div, mul_assoc, Complex.mul_conj']
                  push_cast
                  ring
                rw [hcalc]
                exact Complex.ofReal_re _
              have hna : ‖a • w‖ ^ 2 = 4 * ‖⟪w, z⟫_ℂ‖ ^ 2 / ‖w‖ ^ 2 := by
                rw [norm_smul, mul_pow]
                dsimp [a]
                rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
                  Real.norm_of_nonneg (norm_nonneg w)]
                field_simp [hw_norm.ne']
                ring
              rw [hre, hna]
              ring
            nlinarith [norm_nonneg (R z), norm_nonneg z]
          let U : H ≃ₗᵢ[ℂ] H :=
            { toLinearEquiv := LinearEquiv.ofInvolutive R hR_inv
              norm_map' := hR_norm }
          have hUu : U u = v' := by
            change u - ((2 : ℂ) * ⟪w, u⟫_ℂ / (‖w‖ : ℂ) ^ 2) • w = v'
            have hws : (‖w‖ : ℂ) ^ 2 = 2 - 2 * (‖⟪u, v⟫_ℂ‖ : ℂ) := by
              have hreal : ‖w‖ ^ 2 = 2 - 2 * ‖⟪u, v⟫_ℂ‖ := by
                have := @norm_sub_sq ℂ H _ _ _ u v'
                rw [hu, hv', huv'_real] at this
                change ‖w‖ ^ 2 = _ at this
                simp at this
                linarith
              exact_mod_cast hreal
            have hwu : ⟪w, u⟫_ℂ = 1 - (‖⟪u, v⟫_ℂ‖ : ℂ) := by
              dsimp [w]
              rw [inner_sub_left, inner_self_eq_norm_sq_to_K, hu, ← inner_conj_symm, huv'_real]
              simp
            have hne : (‖w‖ : ℂ) ^ 2 ≠ 0 := by
              exact_mod_cast hw_norm.ne'
            have hratio : (2 : ℂ) * ⟪w, u⟫_ℂ / (‖w‖ : ℂ) ^ 2 = 1 := by
              rw [div_eq_one_iff_eq hne, hws, hwu]
              ring
            rw [hratio, one_smul]
            simp [w]
          rw [← hUu]
          exact hW U u huW
      have hvW : v ∈ W := by
        have hlam0 : lam ≠ 0 := by
          intro h; rw [h, norm_zero] at hlam_norm; norm_num at hlam_norm
        have : v = lam⁻¹ • v' := by simp [v', smul_smul, hlam0]
        rw [this]
        exact W.smul_mem _ hv'_in_W
      have hyW : y = (‖y‖ : ℂ) • v := by
        change y = ((‖y‖ : ℝ) : ℂ) • (((‖y‖ : ℝ) : ℂ)⁻¹ • y)
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy0)),
          one_smul]
      rw [hyW]
      exact W.smul_mem _ hvW

end OMA.P_mo_418902_c3

theorem OMA.solution : type_of% @OMA.S_mo_418902_c3.main :=
  ⟨OMA.P_mo_418902_c3.part1,
   OMA.P_mo_418902_c3.part2,
   OMA.P_mo_418902_c3.part3,
   OMA.P_mo_418902_c3.part4,
   OMA.P_mo_418902_c3.part5⟩
