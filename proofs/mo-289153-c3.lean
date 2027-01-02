import OMAStatements.S_mo_289153_c3

/-!
The cyclic bilinear forms use the construction from mo-289153. Orthogonal
coordinates give a second operator with simple spectrum for the same form.
A line toward that operator avoids repeated roots except at finitely many
parameters. The conjugator is constant along the chosen sequence.
-/

namespace OMA.P_mo_289153_c3
open Polynomial Matrix Filter Topology
variable {F : Type} [Field F]

/-- Step B (monic case). -/
lemma cyclic_functional_monic (g : F[X]) (hg : g.Monic) :
    ∃ ℓ : AdjoinRoot g →ₗ[F] F,
      ∀ u : AdjoinRoot g, (∀ v, ℓ (u * v) = 0) → u = 0 := by
  refine ⟨(lcoeff F (g.natDegree - 1)).comp (AdjoinRoot.modByMonicHom hg), ?_⟩
  intro u hu
  by_contra hne
  set r : F[X] := AdjoinRoot.modByMonicHom hg u with hr
  have hur : AdjoinRoot.mk g r = u := AdjoinRoot.mk_leftInverse hg u
  have hr0 : r ≠ 0 := by
    intro h
    apply hne
    rw [← hur, h, map_zero]
  have hdeg : r.degree < g.degree := by
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective u
    rw [hr, ← hp, AdjoinRoot.modByMonicHom_mk]
    exact degree_modByMonic_lt p hg
  have hnat : r.natDegree < g.natDegree := natDegree_lt_natDegree hr0 hdeg
  have key := hu (AdjoinRoot.mk g (X ^ (g.natDegree - 1 - r.natDegree)))
  rw [← hur, ← map_mul] at key
  simp only [LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk, lcoeff_apply] at key
  have hdeg2 : (r * X ^ (g.natDegree - 1 - r.natDegree)).degree < g.degree := by
    rw [degree_mul, degree_X_pow, degree_eq_natDegree hr0, degree_eq_natDegree hg.ne_zero]
    norm_cast
    omega
  rw [(modByMonic_eq_self_iff hg).2 hdeg2, coeff_mul_X_pow'] at key
  have h1 : g.natDegree - 1 - r.natDegree ≤ g.natDegree - 1 := by omega
  rw [if_pos h1] at key
  have h2 : g.natDegree - 1 - (g.natDegree - 1 - r.natDegree) = r.natDegree := by omega
  rw [h2] at key
  exact hr0 (leadingCoeff_eq_zero.1 key)

/-- Step C1: form on one cyclic summand. -/
lemma quot_form (g : F[X]) (hg : g ≠ 0) :
    ∃ L : (F[X] ⧸ Submodule.span F[X] {g}) →ₗ[F] (F[X] ⧸ Submodule.span F[X] {g}) →ₗ[F] F,
      (∀ u, (∀ v, L u v = 0) → u = 0) ∧ (∀ u v, L u v = L v u) ∧ ∀ u v, L ((X : F[X]) • u) v = L u ((X : F[X]) • v) := by
  have hmon : (g * C g.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hg
  have hs : Submodule.span F[X] {g} = Submodule.span F[X] {g * C g.leadingCoeff⁻¹} := by
    have hu : IsUnit (C g.leadingCoeff⁻¹ : F[X]) :=
      isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hg)))
    exact (Ideal.span_singleton_mul_right_unit hu g).symm
  rw [hs]
  generalize g * C g.leadingCoeff⁻¹ = h at hmon
  obtain ⟨ℓ, hℓ⟩ := cyclic_functional_monic h hmon
  let T := F[X] ⧸ Submodule.span F[X] {h}
  let toA : T → AdjoinRoot h := fun u => u
  have toA_add : ∀ u v : T, toA (u + v) = toA u + toA v := fun _ _ => rfl
  have toA_smul : ∀ (c : F) (u : T), toA (c • u) = c • toA u := by
    intro c u
    induction u using Submodule.Quotient.induction_on with
    | _ a => rfl
  have toA_X : ∀ u : T, toA ((X : F[X]) • u) = AdjoinRoot.mk h X * toA u := by
    intro u
    induction u using Submodule.Quotient.induction_on with
    | _ a => rfl
  refine ⟨LinearMap.mk₂ F (fun u v : T => ℓ (toA u * toA v)) ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
  · intro u u' v; simp only [toA_add, add_mul, map_add]
  · intro c u v; simp only [toA_smul, smul_mul_assoc, map_smul]
  · intro u v v'; simp only [toA_add, mul_add, map_add]
  · intro c u v; simp only [toA_smul, mul_smul_comm, map_smul]
  · intro u hu
    have : toA u = 0 := hℓ (toA u) (fun v => hu v)
    exact this
  · intro u v
    simp only [LinearMap.mk₂_apply, mul_comm]
  · intro u v
    simp only [LinearMap.mk₂_apply, toA_X]
    congr 1
    ring

lemma exists_form {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (φ : V →ₗ[F] V) :
    ∃ B : V →ₗ[F] V →ₗ[F] F,
      (∀ u, (∀ v, B u v = 0) → u = 0) ∧ B.IsSymm ∧ ∀ u v, B (φ u) v = B u (φ v) := by
  have htors : Module.IsTorsion F[X] (Module.AEval' φ) :=
    Module.AEval.isTorsion_of_finiteDimensional F V φ
  obtain ⟨ι, _, p, hp, e, ⟨E⟩⟩ := Module.equiv_directSum_of_isTorsion htors
  have hL := fun i => quot_form (p i ^ e i) (pow_ne_zero _ (hp i).ne_zero)
  choose L hLnd hLsym hLX using hL
  classical
  let c : ∀ i, V →ₗ[F] (F[X] ⧸ Submodule.span F[X] {p i ^ e i}) := fun i =>
    ((DirectSum.component F[X] ι (fun i => F[X] ⧸ Submodule.span F[X] {p i ^ e i}) i).restrictScalars F).comp
      ((E.toLinearMap.restrictScalars F).comp (Module.AEval'.of φ).toLinearMap)
  have hc : ∀ i u, c i u = (E (Module.AEval'.of φ u)) i := fun i u => rfl
  have hcφ : ∀ i u, c i (φ u) = (X : F[X]) • c i u := by
    intro i u
    rw [hc, hc, ← Module.AEval'.X_smul_of, map_smul]
    rfl
  refine ⟨∑ i, (L i).compl₁₂ (c i) (c i), ?_, ?_, ?_⟩
  · intro u hu
    have hEu : E (Module.AEval'.of φ u) = 0 := by
      refine DFinsupp.ext fun i => ?_
      apply hLnd i
      intro w
      have h1 := hu ((Module.AEval'.of φ).symm (E.symm (DirectSum.lof F[X] ι _ i w)))
      simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, hc,
        LinearEquiv.apply_symm_apply] at h1
      rw [Finset.sum_eq_single i] at h1
      · rw [DirectSum.lof_apply] at h1
        exact h1
      · intro j _ hji
        have : (DirectSum.lof F[X] ι (fun i => F[X] ⧸ Submodule.span F[X] {p i ^ e i}) i w) j = 0 :=
          DirectSum.of_eq_of_ne _ _ _ hji
        rw [this, map_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : Module.AEval'.of φ u = 0 := E.map_eq_zero_iff.1 hEu
    exact (Module.AEval'.of φ).map_eq_zero_iff.1 h2
  · constructor
    intro u v
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply]
    exact Finset.sum_congr rfl (fun i _ => hLsym i _ _)
  · intro u v
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, hcφ, hLX]


lemma matrix_selfAdjoint {n : ℕ}
    (B : LinearMap.BilinForm ℂ (Fin n → ℂ)) (A : Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ u v, B (A *ᵥ u) v = B u (A *ᵥ v)) :
    Aᵀ * LinearMap.toMatrix₂' ℂ B = LinearMap.toMatrix₂' ℂ B * A := by
  let G := LinearMap.toMatrix₂' ℂ B
  have hG (u v) : B u v = u ⬝ᵥ G *ᵥ v := by
    have h : B = Matrix.toLinearMap₂' ℂ G := by simp [G]
    rw [h, Matrix.toLinearMap₂'_apply']
  apply (Matrix.toLinearMap₂' ℂ (S₁ := ℂ) (S₂ := ℂ) (N₂ := ℂ)
    (n := Fin n) (m := Fin n)).injective
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply']
  have h := hB u v
  rw [hG, hG] at h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u Aᵀ,
    Matrix.vecMul_transpose]
  exact h

lemma gram_isUnit {n : ℕ} (B : LinearMap.BilinForm ℂ (Fin n → ℂ))
    (hB : ∀ u, (∀ v, B u v = 0) → u = 0) : IsUnit (LinearMap.toMatrix₂' ℂ B) := by
  let G := LinearMap.toMatrix₂' ℂ B
  have hG (u v) : B u v = u ⬝ᵥ G *ᵥ v := by
    have h : B = Matrix.toLinearMap₂' ℂ G := by simp [G]
    rw [h, Matrix.toLinearMap₂'_apply']
  change IsUnit G
  rw [← Matrix.vecMul_injective_iff_isUnit]
  intro u w huw
  change u ᵥ* G = w ᵥ* G at huw
  apply sub_eq_zero.mp
  apply hB
  intro v
  rw [hG, Matrix.dotProduct_mulVec, Matrix.sub_vecMul, huw, sub_self, zero_dotProduct]

lemma simple_selfAdjoint {n : ℕ} (B : LinearMap.BilinForm ℂ (Fin n → ℂ))
    (hB : LinearMap.IsSymm B) :
    ∃ D : Matrix (Fin n) (Fin n) ℂ, D.charpoly.Separable ∧
      ∀ u v, B (D *ᵥ u) v = B u (D *ᵥ v) := by
  classical
  let : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  let d : Fin (Module.finrank ℂ (Fin n → ℂ)) → ℂ := fun i => (i.val : ℂ)
  let f := Matrix.toLin b b (diagonal d)
  let D := LinearMap.toMatrix' f
  refine ⟨D, ?_, ?_⟩
  · rw [← Matrix.charpoly_toLin', Matrix.toLin'_toMatrix', Matrix.charpoly_toLin,
      Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
    intro i j hij
    change (i.val : ℂ) = (j.val : ℂ) at hij
    exact Fin.ext (by exact_mod_cast hij)
  · have hf (i) : f (b i) = d i • b i :=
      (hasEigenvector_toLin_diagonal d i b).apply_eq_smul
    have he : B.compl₁₂ f LinearMap.id = B.compl₁₂ LinearMap.id f := by
      apply LinearMap.ext_basis b b
      intro i j
      simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply, hf, map_smul,
        LinearMap.smul_apply]
      rcases eq_or_ne i j with rfl | hij
      · rfl
      · rw [hb hij, smul_zero, smul_zero]
    intro u v
    have := congrArg (fun L : LinearMap.BilinForm ℂ (Fin n → ℂ) => L u v) he
    simpa [D, ← Matrix.toLin'_apply] using this

lemma diagonalize {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (ha : A.charpoly.Separable) :
    ∃ (S : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ),
      IsUnit S ∧ A * S = S * diagonal d := by
  classical
  let roots := A.charpoly.roots.toFinset
  have hc : Fintype.card roots = n := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots ha),
      IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let e : Fin n ≃ roots := (Fintype.equivFinOfCardEq hc).symm
  let d : Fin n → ℂ := fun i => (e i).val
  have hd : Function.Injective d := Subtype.val_injective.comp e.injective
  let f := Matrix.toLin' A
  have he (i : Fin n) : Module.End.HasEigenvalue f (d i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
      ← Polynomial.mem_roots A.charpoly_monic.ne_zero]
    exact Multiset.mem_toFinset.mp (e i).property
  choose v hv using fun i => (he i).exists_hasEigenvector
  let b := basisOfLinearIndependentOfCardEqFinrank' v
    (Module.End.eigenvectors_linearIndependent' f d hd v hv) (by simp)
  have hb (j : Fin n) : b j = v j := by
    rw [show (⇑b : Fin n → Fin n → ℂ) = v from
      coe_basisOfLinearIndependentOfCardEqFinrank' v _ _]
  let S := (Pi.basisFun ℂ (Fin n)).toMatrix b
  let : Invertible S := (Pi.basisFun ℂ (Fin n)).invertibleToMatrix b
  refine ⟨S, d, isUnit_of_invertible S, ?_⟩
  have hS (i j) : S i j = v j i := by simp [S, Module.Basis.toMatrix_apply, hb]
  ext i j
  have h := congrFun (hv j).apply_eq_smul i
  rw [Matrix.mul_diagonal]
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, f, hS, mul_comm (d j)] using h

lemma separable_along_line {n : ℕ} (A D : Matrix (Fin n) (Fin n) ℂ)
    (hd : D.charpoly.Separable) :
    ∃ t : ℕ → ℂ, Tendsto t atTop (𝓝 0) ∧
      ∀ k, (A + t k • (D - A)).charpoly.Separable := by
  classical
  let L : Matrix (Fin n) (Fin n) ℂ[X] :=
    Matrix.of fun i j => C (A i j) + X * C ((D - A) i j)
  let p := L.charpoly
  let r := p.resultant p.derivative n (n - 1)
  have hL (z : ℂ) : L.map (evalRingHom z) = A + z • (D - A) := by
    ext i j
    simp [L, smul_eq_mul]
  have hr (z : ℂ) :
      r.eval z = (A + z • (D - A)).charpoly.resultant
        (A + z • (D - A)).charpoly.derivative := by
    have hp : p.map (evalRingHom z) = (A + z • (D - A)).charpoly := by
      rw [← hL, Matrix.charpoly_map]
    have hdeg : (A + z • (D - A)).charpoly.natDegree = n := by simp
    have hddeg : (A + z • (D - A)).charpoly.derivative.natDegree = n - 1 := by
      rw [Polynomial.natDegree_derivative, hdeg]
    change r.eval z = resultant _ _ _ _
    rw [hddeg, hdeg, ← hp, derivative_map, resultant_map_map]
    rfl
  have hu (z : ℂ) : IsUnit (r.eval z) ↔ (A + z • (D - A)).charpoly.Separable := by
    rw [hr, Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _),
      Polynomial.separable_def]
  have hr0 : r ≠ 0 := by
    intro h
    have hD : ((A + (1 : ℂ) • (D - A)).charpoly).Separable := by simpa using hd
    have hu1 := (hu 1).mpr hD
    simp [h] at hu1
  have hfin : ({z : ℂ | r.eval z = 0} : Set ℂ).Finite := by
    convert (r.roots.toFinset.finite_toSet) using 1
    ext z
    simp [Polynomial.mem_roots hr0, Polynomial.IsRoot]
  have hcl : (0 : ℂ) ∈ closure ({z : ℂ | r.eval z = 0}ᶜ : Set ℂ) :=
    hfin.countable.dense_compl ℂ 0
  obtain ⟨t, ht, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  exact ⟨t, hlim, fun k => (hu _).mp (isUnit_iff_ne_zero.mpr (ht k))⟩

end OMA.P_mo_289153_c3

open Filter Topology Matrix OMA.P_mo_289153_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_289153_c3.main := by
  intro n M
  obtain ⟨B, hB, hsym, hM⟩ := exists_form (Matrix.toLin' M)
  obtain ⟨D, hD, hDform⟩ := simple_selfAdjoint B hsym
  obtain ⟨t, hlim, ht⟩ := separable_along_line M D hD
  let A := fun k => M + t k • (D - M)
  let G := LinearMap.toMatrix₂' ℂ B
  have hG := gram_isUnit B hB
  have hgdet := (Matrix.isUnit_iff_isUnit_det G).mp hG
  let Q := G⁻¹
  have hQ : IsUnit Q := Matrix.isUnit_nonsing_inv_iff.mpr hG
  have hlimA : Tendsto A atTop (𝓝 M) := by
    simpa [A] using tendsto_const_nhds.add (hlim.smul tendsto_const_nhds :
      Tendsto (fun k => t k • (D - M)) atTop (𝓝 ((0 : ℂ) • (D - M))))
  have hconj (k) : Q⁻¹ * A k * Q = (A k)ᵀ := by
    have hMk (u v) := hM u v
    simp only [Matrix.toLin'_apply] at hMk
    have h := matrix_selfAdjoint B (A k) (by
      intro u v
      simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
        map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, hMk, hDform])
    change (A k)ᵀ * G = G * A k at h
    change G⁻¹⁻¹ * A k * G⁻¹ = (A k)ᵀ
    rw [Matrix.nonsing_inv_nonsing_inv G hgdet, ← h, mul_assoc,
      Matrix.mul_nonsing_inv G hgdet, mul_one]
  refine ⟨A, fun _ => Q, id, Q, hlimA, fun k => diagonalize (A k) (ht k),
    fun k => ⟨hQ, hconj k⟩, strictMono_id, tendsto_const_nhds, hQ, ?_⟩
  have hleft : Tendsto (fun k => Q⁻¹ * A k * Q) atTop (𝓝 (Q⁻¹ * M * Q)) :=
    (tendsto_const_nhds.mul hlimA).mul tendsto_const_nhds
  have hright : Tendsto (fun k => (A k)ᵀ) atTop (𝓝 Mᵀ) :=
    (show Continuous (fun Z : Matrix (Fin n) (Fin n) ℂ => Zᵀ) by fun_prop).continuousAt.tendsto.comp hlimA
  exact tendsto_nhds_unique hleft ((funext hconj).symm ▸ hright)
