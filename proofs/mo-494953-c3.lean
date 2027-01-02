import OMAStatements.S_mo_494953_c3

/-!
Proof of `OMA.S_mo_494953_c3.main`.

The basic orthogonality and Grassmannian tangent-space lemmas (`orth_frame`,
`tangent_prop`, `evolves`, `initial`) are adapted from `mo-494953-c2`.
The remainder establishes:
1. Real rectangular singular value decomposition via the spectral theorem for
   `Aᵀ * A` and orthonormal basis extension.
2. Explicit closed-form parallel frame `frameClosed` via matrix ODE uniqueness.
3. Diagonalization of the Grassmannian curvature operator `curvature A` in SVD
   coordinates (`spectralApply`), yielding closed-form trigonometric formulas
   for `flow A`, `endpoint A`, `invEndpoint`, `bvpInitDeriv`, and `bvpClosed`.
4. Exact equivalence between non-conjugacy, invertibility of `endpoint A`, and
   `NonConjugateSpectrum k q σ`.
-/

namespace OMA.P_mo_494953_c3

open OMA.S_mo_494953_c3 Matrix NormedSpace
open scoped Matrix.Norms.Elementwise

variable {k q : ℕ}

private def IsEvenFn (f : ℝ → ℝ) : Prop :=
  ∀ ω, f (-ω) = f ω

private def ActiveFreq (k q : ℕ) (σ : Fin (min k q) → ℝ) (ω : ℝ) : Prop :=
  ω = 0 ∨
  (∃ i j : Fin (min k q), i < j ∧ (ω = σ i - σ j ∨ ω = σ i + σ j)) ∨
  (k ≠ q ∧ ∃ i : Fin (min k q), ω = σ i)

private lemma mul_transpose_of_orth {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : Mᵀ * M = 1) : M * Mᵀ = 1 := by
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hM
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  calc M * Mᵀ = M * (Mᵀ * (M * M⁻¹)) := by rw [hinv, Matrix.mul_one]
    _ = M * ((Mᵀ * M) * M⁻¹) := by rw [Matrix.mul_assoc]
    _ = M * M⁻¹ := by rw [hM, Matrix.one_mul]
    _ = 1 := hinv

private lemma differentiate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (z : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => opExp (s • T) z) (T (opExp (t • T) z)) t := by
  have h := (hasDerivAt_exp_smul_const' T t).clm_apply (hasDerivAt_const t z)
  rw [map_zero, add_zero] at h
  exact h

private lemma atZero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (z : E) : opExp ((0 : ℝ) • T) z = z := by
  simp [opExp]

private lemma evolves (A : Rect k q) (z : Phase k q) :
    Jacobi A (fun t => flow A t z) := fun t => differentiate (generator A) z t

private lemma initial (A : Rect k q) (z : Phase k q) : flow A 0 z = z :=
  atZero (generator A) z

private lemma orth_frame (Q : Ambient k q) (hQ : Qᵀ * Q = 1) (A : Rect k q) (t : ℝ) :
    (frame Q A t)ᵀ * frame Q A t = 1 := by
  let B : Ambient k q := t • fromBlocks 0 (-Aᵀ) A 0
  have skew : Bᵀ = -B := by
    simp [B, fromBlocks_transpose, ← smul_neg, fromBlocks_neg]
  change (Q * exp B)ᵀ * (Q * exp B) = 1
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul,
    ← Matrix.exp_transpose, skew, ← Matrix.exp_add_of_commute _ _ (Commute.refl B).neg_left,
    neg_add_cancel, exp_zero]

private lemma tangent_prop (F : Ambient k q) (hF : Fᵀ * F = 1) (X : Rect k q) :
    let P := F * fromBlocks 1 0 0 0 * Fᵀ
    let J := F * fromBlocks 0 Xᵀ X 0 * Fᵀ
    Pᵀ = P ∧ P * P = P ∧ Matrix.trace P = (k : ℝ) ∧ Jᵀ = J ∧ P * J + J * P = J := by
  have mul (U V : Ambient k q) :
      F * U * Fᵀ * (F * V * Fᵀ) = F * (U * V) * Fᵀ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Fᵀ F, hF, Matrix.one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [transpose_mul, fromBlocks_transpose, Matrix.mul_assoc]
  · rw [mul]
    simp [fromBlocks_multiply]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hF, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag]
  · simp [transpose_mul, fromBlocks_transpose, Matrix.mul_assoc]
  · rw [mul, mul, ← Matrix.add_mul, ← Matrix.mul_add]
    simp [fromBlocks_multiply, fromBlocks_add]

/-! ODE uniqueness helpers -/

private lemma clm_ode_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (Z : ℝ → E)
    (hZ : ∀ t, HasDerivAt Z (T (Z t)) t) (t : ℝ) :
    Z t = opExp (t • T) (Z 0) := by
  let g : ℝ → E := fun s => opExp ((-s) • T) (Z s)
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have h1' : HasDerivAt (fun r : ℝ => opExp (r • T)) (T * opExp ((-s) • T)) (-s) :=
      hasDerivAt_exp_smul_const' T (-s)
    have hneg : HasDerivAt (fun r : ℝ => opExp ((-r) • T))
        ((-1 : ℝ) • (T * opExp ((-s) • T))) s :=
      h1'.scomp s (hasDerivAt_neg s)
    have hcomm : T * opExp ((-s) • T) = opExp ((-s) • T) * T := by
      unfold opExp
      have hc : Commute T ((-s) • T) := (Commute.refl T).smul_right (-s)
      exact hc.exp_right
    have hneg' : HasDerivAt (fun r : ℝ => opExp ((-r) • T)) (-(opExp ((-s) • T) * T)) s := by
      refine hneg.congr_deriv ?_
      rw [hcomm, neg_one_smul]
    have hprod := hneg'.clm_apply (hZ s)
    refine hprod.congr_deriv ?_
    change -(opExp ((-s) • T) (T (Z s))) + opExp ((-s) • T) (T (Z s)) = 0
    abel
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have hg0 : g 0 = Z 0 := by simp [g, opExp]
  rw [hg0] at hconst
  have hinv : ∀ z : E, opExp (t • T) (opExp ((-t) • T) z) = z := by
    intro z
    let h : ℝ → E := fun s => opExp (s • T) (opExp ((-s) • T) z)
    have hh : ∀ s, HasDerivAt h 0 s := by
      intro s
      have hp : HasDerivAt (fun r : ℝ => opExp (r • T)) (T * opExp (s • T)) s :=
        hasDerivAt_exp_smul_const' T s
      have hcomm : T * opExp (s • T) = opExp (s • T) * T := by
        unfold opExp
        exact ((Commute.refl T).smul_right s).exp_right
      have hp' : HasDerivAt (fun r : ℝ => opExp (r • T)) (opExp (s • T) * T) s :=
        hp.congr_deriv hcomm
      have hm1 : HasDerivAt (fun r : ℝ => opExp (r • T)) (T * opExp ((-s) • T)) (-s) :=
        hasDerivAt_exp_smul_const' T (-s)
      have hm : HasDerivAt (fun r : ℝ => opExp ((-r) • T) z) (-(T (opExp ((-s) • T) z))) s := by
        have hms := (hm1.scomp s (hasDerivAt_neg s)).clm_apply (hasDerivAt_const s z)
        refine hms.congr_deriv ?_
        simp
      have hprod := hp'.clm_apply hm
      refine hprod.congr_deriv ?_
      change opExp (s • T) (T (opExp ((-s) • T) z)) + opExp (s • T) (-(T (opExp ((-s) • T) z))) = 0
      rw [map_neg, add_neg_cancel]
    have hch : h t = h 0 :=
      is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt) (fun s => (hh s).deriv) t 0
    have hh0 : h 0 = z := by simp [h, opExp]
    rwa [hh0] at hch
  rw [← hinv (Z t)]
  exact congrArg (opExp (t • T)) hconst

private lemma hasDerivAt_matrix_iff {m n : Type} [Fintype m] [Fintype n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun s => f s i j) (f' i j) t := by
  constructor
  · intro hf i j
    have h1 : HasDerivAt (fun s => (f s : m → n → ℝ)) (f' : m → n → ℝ) t := hf
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h1 i) j
  · intro h
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => h i j

private lemma hasDerivAt_matrix_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {f g : ℝ → Matrix ι ι ℝ} {f' g' : Matrix ι ι ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s * g s) (f' * g t + f t * g') t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ x : ι,
      HasDerivAt (fun s => f s i x * g s x j)
        (f' i x * g t x j + f t i x * g' x j) t := fun x =>
    (hasDerivAt_matrix_iff.mp hf i x).mul (hasDerivAt_matrix_iff.mp hg x j)
  simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => hterm x)

private lemma hasDerivAt_matrix_exp_smul (M : Ambient k q) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • M)) (M * exp (t • M)) t := by
  let E := Fin k ⊕ Fin q → ℝ
  let toCLM : Ambient k q →ₗ[ℝ] (E →L[ℝ] E) :=
    { toFun := fun X => (Matrix.toLin' X).toContinuousLinearMap
      map_add' := fun X Y => by ext v; simp [Matrix.toLin'_apply]
      map_smul' := fun c X => by ext v; simp [Matrix.toLin'_apply] }
  let toCLMC : Ambient k q →L[ℝ] (E →L[ℝ] E) := toCLM.toContinuousLinearMap
  let ofCLM : (E →L[ℝ] E) →ₗ[ℝ] Ambient k q :=
    { toFun := fun L => LinearMap.toMatrix' L.toLinearMap
      map_add' := fun L₁ L₂ => by simp [map_add]
      map_smul' := fun c L => by simp [map_smul] }
  let ofCLMC : (E →L[ℝ] E) →L[ℝ] Ambient k q := ofCLM.toContinuousLinearMap
  have hof_to : ∀ X : Ambient k q, ofCLMC (toCLMC X) = X := fun X => by
    change LinearMap.toMatrix' (Matrix.toLin' X) = X
    exact LinearMap.toMatrix'_toLin' X
  have hto_mul : ∀ X Y : Ambient k q, toCLMC (X * Y) = toCLMC X * toCLMC Y := fun X Y => by
    ext v x
    change ((X * Y) *ᵥ v) x = (X *ᵥ (Y *ᵥ v)) x
    rw [Matrix.mulVec_mulVec]
  have hto_one : toCLMC 1 = 1 := by
    ext v
    simp [toCLMC, toCLM]
  have hto_pow : ∀ (X : Ambient k q) (n : ℕ), toCLMC (X ^ n) = (toCLMC X) ^ n := by
    intro X n
    induction n with
    | zero => simpa using hto_one
    | succ n ih => rw [pow_succ, pow_succ, hto_mul, ih]
  have hof_exp : ∀ X : Ambient k q, ofCLMC (exp (toCLMC X)) = exp X := by
    intro X
    have hsumL : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (toCLMC X) ^ n) :=
      NormedSpace.expSeries_summable' (toCLMC X)
    have hhasL : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (toCLMC X) ^ n)
        (exp (toCLMC X)) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      exact hsumL.hasSum
    have hhasM : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n)
        (ofCLMC (exp (toCLMC X))) := by
      have h1 := hhasL.map ofCLMC.toLinearMap.toAddMonoidHom ofCLMC.continuous
      have hfun : (fun n : ℕ => ofCLMC (((n.factorial : ℝ)⁻¹) • (toCLMC X) ^ n)) =
          fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n := by
        funext n
        rw [map_smul, ← hto_pow, hof_to]
      rwa [← hfun]
    conv_rhs => rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact hhasM.tsum_eq.symm
  have hderiv : HasDerivAt (fun s : ℝ => exp (s • toCLMC M))
      (toCLMC M * exp (t • toCLMC M)) t :=
    hasDerivAt_exp_smul_const' (toCLMC M) t
  have hderiv' : HasDerivAt (fun s : ℝ => ofCLMC (exp (s • toCLMC M)))
      (ofCLMC (toCLMC M * exp (t • toCLMC M))) t :=
    ofCLMC.hasFDerivAt.comp_hasDerivAt t hderiv
  have hfun : (fun s : ℝ => ofCLMC (exp (s • toCLMC M))) = fun s : ℝ => exp (s • M) := by
    funext s
    rw [← map_smul, hof_exp]
  have hval : ofCLMC (toCLMC M * exp (t • toCLMC M)) = M * exp (t • M) := by
    have h1 : exp (t • toCLMC M) = toCLMC (exp (t • M)) := by
      have h2 := congrArg toCLMC (hof_exp (t • M))
      have hto_of : ∀ L : E →L[ℝ] E, toCLMC (ofCLMC L) = L := fun L => by
        ext v x
        change ((Matrix.toLin' (LinearMap.toMatrix' L.toLinearMap)) v) x = (L v) x
        rw [Matrix.toLin'_toMatrix']
        rfl
      rw [hto_of, map_smul] at h2
      exact h2
    rw [h1, ← hto_mul, hof_to]
  rwa [hfun, hval] at hderiv'

private lemma matrix_right_ode_unique (Q M : Ambient k q) (Y : ℝ → Ambient k q)
    (hY0 : Y 0 = Q) (hY : ∀ t, HasDerivAt Y (Y t * M) t) (t : ℝ) :
    Y t = Q * exp (t • M) := by
  let g : ℝ → Ambient k q := fun s => Y s * exp ((-s) • M)
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => exp (r • M)) (M * exp ((-s) • M)) (-s) :=
      hasDerivAt_matrix_exp_smul M (-s)
    have hneg : HasDerivAt (fun r : ℝ => exp ((-r) • M)) (-(M * exp ((-s) • M))) s := by
      have hcomp := h1.scomp s (hasDerivAt_neg s)
      refine hcomp.congr_deriv ?_
      simp
    have hprod := hasDerivAt_matrix_mul (hY s) hneg
    refine hprod.congr_deriv ?_
    simp [Matrix.mul_assoc]
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have hg0 : g 0 = Q := by simp [g, hY0]
  rw [hg0] at hconst
  have hmul := congrArg (fun X => X * exp (t • M)) hconst
  dsimp [g] at hmul
  rw [Matrix.mul_assoc] at hmul
  have hc : Commute ((-t) • M) (t • M) :=
    ((Commute.refl M).smul_left (-t)).smul_right t
  rw [← Matrix.exp_add_of_commute _ _ hc] at hmul
  have hzero : (-t) • M + t • M = 0 := by
    rw [← add_smul, neg_add_cancel, zero_smul]
  rw [hzero, NormedSpace.exp_zero, Matrix.mul_one] at hmul
  exact hmul

/-! Closed-form parallel frame -/

private lemma fromBlocks_orth_conj (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) :
    let B : Ambient k q := fromBlocks V 0 0 U
    let D : Rect k q := diagRect σ
    let A : Rect k q := U * D * Vᵀ
    B * fromBlocks 0 (-Dᵀ) D 0 * Bᵀ = fromBlocks 0 (-Aᵀ) A 0 := by
  intro B D A
  simp only [B, A, fromBlocks_transpose, fromBlocks_multiply, transpose_zero,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
    transpose_mul, transpose_transpose, Matrix.mul_assoc, neg_zero]

private lemma frame_eq_frameClosed (Q : Ambient k q)
    (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {A : Rect k q} (hA : A = U * diagRect σ * Vᵀ) (t : ℝ) :
    frame Q A t = frameClosed Q U V σ t := by
  have hU' : U * Uᵀ = 1 := mul_transpose_of_orth hU
  have hV' : V * Vᵀ = 1 := mul_transpose_of_orth hV
  let B : Ambient k q := fromBlocks V 0 0 U
  have hBB : B * Bᵀ = 1 := by
    simp [B, fromBlocks_transpose, fromBlocks_multiply, hU', hV', fromBlocks_one]
  have hB'B : Bᵀ * B = 1 := by
    simp [B, fromBlocks_transpose, fromBlocks_multiply, hU, hV, fromBlocks_one]
  let D : Rect k q := diagRect σ
  let M0 : Ambient k q := fromBlocks 0 (-Dᵀ) D 0
  let E : ℝ → Ambient k q := fun s =>
    fromBlocks (cosBlock k σ s) (-(diagRect (fun i => Real.sin (σ i * s)))ᵀ)
      (diagRect (fun i => Real.sin (σ i * s))) (cosBlock q σ s)
  have hE0 : E 0 = 1 := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [E, cosBlock, fromBlocks_apply₁₁, Matrix.diagonal_apply, Matrix.one_apply,
          Sum.inl.injEq]
        by_cases hij : i = j
        · subst hij; split_ifs <;> simp
        · simp [hij]
      | inr j =>
        simp only [E, diagRect, fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
        split_ifs <;> simp
    | inr i =>
      cases b with
      | inl j =>
        simp only [E, diagRect, fromBlocks_apply₂₁, Matrix.of_apply, Matrix.one_apply,
          reduceCtorEq, ↓reduceIte]
        split_ifs <;> simp
      | inr j =>
        simp only [E, cosBlock, fromBlocks_apply₂₂, Matrix.diagonal_apply, Matrix.one_apply,
          Sum.inr.injEq]
        by_cases hij : i = j
        · subst hij; split_ifs <;> simp
        · simp [hij]
  have hE_deriv : ∀ s, HasDerivAt E (E s * M0) s := by
    intro s
    rw [hasDerivAt_matrix_iff]
    intro a b
    have hmul : E s * M0 =
        fromBlocks
          (-(diagRect (fun i => Real.sin (σ i * s)))ᵀ * D)
          (-(cosBlock k σ s * Dᵀ))
          (cosBlock q σ s * D)
          (-(diagRect (fun i => Real.sin (σ i * s)) * Dᵀ)) := by
      simp only [E, M0, fromBlocks_multiply, Matrix.mul_zero,
        add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul]
    rw [hmul]
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [E, fromBlocks_apply₁₁, cosBlock, Matrix.diagonal_apply]
        have hrhs :
            (-(diagRect (fun r => Real.sin (σ r * s)))ᵀ * D) i j =
              if i = j then
                if h : i.1 < min k q then -(Real.sin (σ ⟨i.1, h⟩ * s) * σ ⟨i.1, h⟩) else 0
              else 0 := by
          rw [Matrix.neg_mul, Matrix.neg_apply]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, diagRect, D, Matrix.of_apply]
          by_cases hij : i = j
          · subst hij
            rw [if_pos rfl]
            by_cases hi : i.1 < min k q
            · rw [dif_pos hi]
              have hltq : i.1 < q := lt_of_lt_of_le hi (Nat.min_le_right k q)
              rw [Finset.sum_eq_single ⟨i.1, hltq⟩]
              · simp
              · intro x _ hx
                have hne : x.1 ≠ i.1 := fun h => hx (Fin.ext h)
                simp [hne]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            · rw [dif_neg hi]
              have hzero :
                  ∑ x : Fin q,
                    (if h : x.1 = i.1 then Real.sin (σ ⟨x.1, Nat.lt_min.mpr ⟨h ▸ i.isLt, x.isLt⟩⟩ * s) else 0) *
                    (if h : x.1 = i.1 then σ ⟨x.1, Nat.lt_min.mpr ⟨h ▸ i.isLt, x.isLt⟩⟩ else 0) = 0 := by
                refine Finset.sum_eq_zero fun x _ => ?_
                have hne : x.1 ≠ i.1 := fun h => hi (Nat.lt_min.mpr ⟨i.isLt, h ▸ x.isLt⟩)
                simp [hne]
              rw [hzero, neg_zero]
          · rw [if_neg hij]
            have hzero :
                ∑ x : Fin q,
                  (if h : x.1 = i.1 then Real.sin (σ ⟨x.1, Nat.lt_min.mpr ⟨h ▸ i.isLt, x.isLt⟩⟩ * s) else 0) *
                  (if h : x.1 = j.1 then σ ⟨x.1, Nat.lt_min.mpr ⟨h ▸ j.isLt, x.isLt⟩⟩ else 0) = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              by_cases hxi : x.1 = i.1
              · have hxj : x.1 ≠ j.1 := fun h => hij (Fin.ext (hxi.symm.trans h))
                simp [hxj]
              · simp [hxi]
            rw [hzero, neg_zero]
        rw [hrhs]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          by_cases hi : i.1 < min k q
          · simp only [dif_pos hi]
            have h1 := ((hasDerivAt_id' s).const_mul (σ ⟨i.1, hi⟩)).cos
            simpa [mul_comm] using h1
          · simp only [dif_neg hi]
            exact hasDerivAt_const s (1 : ℝ)
        · simp only [if_neg hij]
          exact hasDerivAt_const s (0 : ℝ)
      | inr j =>
        simp only [E, fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.transpose_apply,
          diagRect, Matrix.of_apply]
        have hrhs :
            (cosBlock k σ s * Dᵀ) i j =
              if h : j.1 = i.1 then
                Real.cos (σ ⟨j.1, Nat.lt_min.mpr ⟨h ▸ i.isLt, j.isLt⟩⟩ * s) *
                  σ ⟨j.1, Nat.lt_min.mpr ⟨h ▸ i.isLt, j.isLt⟩⟩
              else 0 := by
          simp only [Matrix.mul_apply, cosBlock, Matrix.diagonal_apply,
            Matrix.transpose_apply, D, diagRect, Matrix.of_apply]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            by_cases hji : j.1 = i.1
            · have hi : i.1 < min k q := Nat.lt_min.mpr ⟨i.isLt, hji ▸ j.isLt⟩
              simp only [dif_pos hji, dif_pos hi]
              have heq : (⟨i.1, hi⟩ : Fin (min k q)) =
                  ⟨j.1, Nat.lt_min.mpr ⟨hji ▸ i.isLt, j.isLt⟩⟩ := Fin.ext hji.symm
              rw [heq]
            · simp only [dif_neg hji, mul_zero]
          · intro x _ hxi
            simp [Ne.symm hxi]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        rw [hrhs]
        by_cases hji : j.1 = i.1
        · simp only [dif_pos hji]
          have h1 := ((hasDerivAt_id' s).const_mul
            (σ ⟨j.1, Nat.lt_min.mpr ⟨hji ▸ i.isLt, j.isLt⟩⟩)).sin.neg
          refine h1.congr_deriv ?_
          ring
        · simp only [dif_neg hji, neg_zero]
          exact hasDerivAt_const s (0 : ℝ)
    | inr i =>
      cases b with
      | inl j =>
        simp only [E, fromBlocks_apply₂₁, diagRect, Matrix.of_apply]
        have hrhs :
            (cosBlock q σ s * D) i j =
              if h : i.1 = j.1 then
                Real.cos (σ ⟨i.1, Nat.lt_min.mpr ⟨h ▸ j.isLt, i.isLt⟩⟩ * s) *
                  σ ⟨i.1, Nat.lt_min.mpr ⟨h ▸ j.isLt, i.isLt⟩⟩
              else 0 := by
          simp only [Matrix.mul_apply, cosBlock, Matrix.diagonal_apply, D, diagRect, Matrix.of_apply]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            by_cases hij : i.1 = j.1
            · have hi : i.1 < min k q := Nat.lt_min.mpr ⟨hij ▸ j.isLt, i.isLt⟩
              simp only [dif_pos hij, dif_pos hi]
            · simp only [dif_neg hij, mul_zero]
          · intro x _ hxi
            simp [Ne.symm hxi]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        rw [hrhs]
        by_cases hij : i.1 = j.1
        · simp only [dif_pos hij]
          have h1 := ((hasDerivAt_id' s).const_mul
            (σ ⟨i.1, Nat.lt_min.mpr ⟨hij ▸ j.isLt, i.isLt⟩⟩)).sin
          simpa [mul_comm] using h1
        · simp only [dif_neg hij]
          exact hasDerivAt_const s (0 : ℝ)
      | inr j =>
        simp only [E, fromBlocks_apply₂₂, cosBlock, Matrix.diagonal_apply]
        have hrhs :
            (-(diagRect (fun r => Real.sin (σ r * s)) * Dᵀ)) i j =
              if i = j then
                if h : i.1 < min k q then -(Real.sin (σ ⟨i.1, h⟩ * s) * σ ⟨i.1, h⟩) else 0
              else 0 := by
          simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
            diagRect, D, Matrix.of_apply]
          by_cases hij : i = j
          · subst hij
            rw [if_pos rfl]
            by_cases hi : i.1 < min k q
            · rw [dif_pos hi]
              have hltk : i.1 < k := lt_of_lt_of_le hi (Nat.min_le_left k q)
              rw [Finset.sum_eq_single ⟨i.1, hltk⟩]
              · simp
              · intro x _ hx
                have hne : i.1 ≠ x.1 := fun h => hx (Fin.ext h.symm)
                simp [hne]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            · rw [dif_neg hi]
              have hsum : ∀ x : Fin k,
                  (if h : i.1 = x.1 then Real.sin (σ ⟨i.1, Nat.lt_min.mpr ⟨h ▸ x.isLt, i.isLt⟩⟩ * s) else 0) *
                  (if h : i.1 = x.1 then σ ⟨i.1, Nat.lt_min.mpr ⟨h ▸ x.isLt, i.isLt⟩⟩ else 0) = 0 := by
                intro x
                have hne : i.1 ≠ x.1 := fun h => hi (Nat.lt_min.mpr ⟨h ▸ x.isLt, i.isLt⟩)
                simp [hne]
              simp [hsum]
          · rw [if_neg hij]
            have hsum : ∀ x : Fin k,
                (if h : i.1 = x.1 then Real.sin (σ ⟨i.1, Nat.lt_min.mpr ⟨h ▸ x.isLt, i.isLt⟩⟩ * s) else 0) *
                (if h : j.1 = x.1 then σ ⟨j.1, Nat.lt_min.mpr ⟨h ▸ x.isLt, j.isLt⟩⟩ else 0) = 0 := by
              intro x
              by_cases hix : i.1 = x.1
              · have hjx : j.1 ≠ x.1 := fun h => hij (Fin.ext (hix.trans h.symm))
                simp [hjx]
              · simp [hix]
            simp [hsum]
        rw [hrhs]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          by_cases hi : i.1 < min k q
          · simp only [dif_pos hi]
            have h1 := ((hasDerivAt_id s).const_mul (σ ⟨i.1, hi⟩)).cos
            simpa [mul_comm] using h1
          · simp only [dif_neg hi]
            exact hasDerivAt_const s (1 : ℝ)
        · simp only [if_neg hij]
          exact hasDerivAt_const s (0 : ℝ)
  have hY0 : frameClosed Q U V σ 0 = Q := by
    dsimp only [frameClosed]
    have hE0' : E 0 = 1 := hE0
    have hfc : Q * B * E 0 * Bᵀ = Q := by
      rw [hE0', Matrix.mul_one, Matrix.mul_assoc, hBB, Matrix.mul_one]
    simpa [B, E, fromBlocks_transpose] using hfc
  have hY : ∀ s, HasDerivAt (frameClosed Q U V σ)
      (frameClosed Q U V σ s * fromBlocks 0 (-Aᵀ) A 0) s := by
    intro s
    have hfc_eq : frameClosed Q U V σ = fun r => (Q * B) * E r * Bᵀ := by
      funext r
      simp only [frameClosed, B, E, fromBlocks_transpose, transpose_zero]
    rw [hfc_eq]
    have h1 : HasDerivAt (fun r => (Q * B) * E r * Bᵀ)
        ((Q * B) * (E s * M0) * Bᵀ) s := by
      have hm1 := hasDerivAt_matrix_mul (hasDerivAt_const s (Q * B)) (hE_deriv s)
      have hm2 := hasDerivAt_matrix_mul hm1 (hasDerivAt_const s Bᵀ)
      refine hm2.congr_deriv ?_
      simp
    refine h1.congr_deriv ?_
    have hconj : B * M0 * Bᵀ = fromBlocks 0 (-Aᵀ) A 0 := by
      rw [hA]
      exact fromBlocks_orth_conj U V σ
    rw [← hconj]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ B, hB'B, Matrix.one_mul]
  exact (matrix_right_ode_unique Q (fromBlocks 0 (-Aᵀ) A 0) (frameClosed Q U V σ) hY0 hY t).symm

/-! Spectral functional calculus -/

private lemma spectralDiag_add (σ : Fin (min k q) → ℝ) (f : ℝ → ℝ) (X Y : Rect k q) :
    spectralDiag σ f (X + Y) = spectralDiag σ f X + spectralDiag σ f Y := by
  ext i j
  simp only [spectralDiag, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> ring

private lemma spectralDiag_sub (σ : Fin (min k q) → ℝ) (f : ℝ → ℝ) (X Y : Rect k q) :
    spectralDiag σ f (X - Y) = spectralDiag σ f X - spectralDiag σ f Y := by
  ext i j
  simp only [spectralDiag, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> ring

private lemma spectralDiag_neg (σ : Fin (min k q) → ℝ) (f : ℝ → ℝ) (X : Rect k q) :
    spectralDiag σ f (-X) = -spectralDiag σ f X := by
  ext i j
  simp only [spectralDiag, Matrix.of_apply, Matrix.neg_apply]
  split_ifs <;> ring

private lemma spectralDiag_zero (σ : Fin (min k q) → ℝ) (f : ℝ → ℝ) :
    spectralDiag σ f (0 : Rect k q) = 0 := by
  ext i j
  simp only [spectralDiag, Matrix.of_apply, Matrix.zero_apply]
  split_ifs <;> ring

private lemma spectralDiag_fn_add (σ : Fin (min k q) → ℝ) (f g : ℝ → ℝ) (X : Rect k q) :
    spectralDiag σ (fun ω => f ω + g ω) X = spectralDiag σ f X + spectralDiag σ g X := by
  ext i j
  simp only [spectralDiag, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> ring

private lemma spectralDiag_fn_neg (σ : Fin (min k q) → ℝ) (f : ℝ → ℝ) (X : Rect k q) :
    spectralDiag σ (fun ω => -f ω) X = -spectralDiag σ f X := by
  ext i j
  simp only [spectralDiag, Matrix.of_apply, Matrix.neg_apply]
  split_ifs <;> ring

private lemma spectralDiag_fn_zero (σ : Fin (min k q) → ℝ) (X : Rect k q) :
    spectralDiag σ (fun _ => 0) X = 0 := by
  ext i j
  simp only [spectralDiag, Matrix.of_apply, Matrix.zero_apply]
  split_ifs <;> ring

private lemma spectralDiag_fn_one (σ : Fin (min k q) → ℝ) (X : Rect k q) :
    spectralDiag σ (fun _ => 1) X = X := by
  ext i j
  simp only [spectralDiag, Matrix.of_apply]
  by_cases hi : i.1 < min k q
  · rw [dif_pos hi]
    by_cases hj : j.1 < min k q
    · rw [dif_pos hj]; ring
    · rw [dif_neg hj]; ring
  · rw [dif_neg hi]
    have hj : j.1 < min k q := by
      have hiq := i.isLt
      have hjk := j.isLt
      omega
    rw [dif_pos hj]; ring

private lemma spectralDiag_congr (σ : Fin (min k q) → ℝ) {f g : ℝ → ℝ}
    (hf : IsEvenFn f) (hg : IsEvenFn g)
    (hfg : ∀ ω, ActiveFreq k q σ ω → f ω = g ω) (X : Rect k q) :
    spectralDiag σ f X = spectralDiag σ g X := by
  ext i j
  simp only [spectralDiag, Matrix.of_apply]
  by_cases hi : i.1 < min k q
  · rw [dif_pos hi, dif_pos hi]
    by_cases hj : j.1 < min k q
    · rw [dif_pos hj, dif_pos hj]
      set i' : Fin (min k q) := ⟨i.1, hi⟩
      set j' : Fin (min k q) := ⟨j.1, hj⟩
      have h1 : f (σ i' - σ j') = g (σ i' - σ j') := by
        rcases lt_trichotomy i' j' with hlt | heq | hgt
        · exact hfg _ (Or.inr (Or.inl ⟨i', j', hlt, Or.inl rfl⟩))
        · rw [heq, sub_self]; exact hfg 0 (Or.inl rfl)
        · rw [show σ i' - σ j' = -(σ j' - σ i') by ring, hf, hg]
          exact hfg _ (Or.inr (Or.inl ⟨j', i', hgt, Or.inl rfl⟩))
      by_cases hij : i' = j'
      · have hval : i.1 = j.1 := congrArg Fin.val hij
        have he1 : (⟨j.1, lt_of_lt_of_le hj (Nat.min_le_right k q)⟩ : Fin q) = i :=
          Fin.ext hval.symm
        have he2 : (⟨i.1, lt_of_lt_of_le hi (Nat.min_le_left k q)⟩ : Fin k) = j :=
          Fin.ext hval
        rw [he1, he2, h1]; ring
      · have h2 : f (σ i' + σ j') = g (σ i' + σ j') := by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hfg _ (Or.inr (Or.inl ⟨i', j', hlt, Or.inr rfl⟩))
          · rw [add_comm]
            exact hfg _ (Or.inr (Or.inl ⟨j', i', hgt, Or.inr rfl⟩))
        rw [h1, h2]
    · rw [dif_neg hj, dif_neg hj]
      have hne : k ≠ q := by
        have hjk := j.isLt
        omega
      rw [hfg _ (Or.inr (Or.inr ⟨hne, ⟨i.1, hi⟩, rfl⟩))]
  · rw [dif_neg hi, dif_neg hi]
    have hj : j.1 < min k q := by
      have hiq := i.isLt
      have hjk := j.isLt
      omega
    rw [dif_pos hj, dif_pos hj]
    have hne : k ≠ q := by
      have hiq := i.isLt
      omega
    rw [hfg _ (Or.inr (Or.inr ⟨hne, ⟨j.1, hj⟩, rfl⟩))]

private lemma spectralDiag_comp (σ : Fin (min k q) → ℝ) (f g : ℝ → ℝ)
    (hg : IsEvenFn g) (X : Rect k q) :
    spectralDiag σ f (spectralDiag σ g X) = spectralDiag σ (fun ω => f ω * g ω) X := by
  ext i j
  simp only [spectralDiag, Matrix.of_apply]
  by_cases hi : i.1 < min k q
  · by_cases hj : j.1 < min k q
    · simp only [dif_pos hi, dif_pos hj]
      have hgsym : g (σ ⟨j.1, hj⟩ - σ ⟨i.1, hi⟩) = g (σ ⟨i.1, hi⟩ - σ ⟨j.1, hj⟩) := by
        rw [show σ ⟨j.1, hj⟩ - σ ⟨i.1, hi⟩ = -(σ ⟨i.1, hi⟩ - σ ⟨j.1, hj⟩) by ring, hg]
      have hadd : σ ⟨j.1, hj⟩ + σ ⟨i.1, hi⟩ = σ ⟨i.1, hi⟩ + σ ⟨j.1, hj⟩ := add_comm _ _
      rw [hgsym, hadd]
      ring
    · simp only [dif_pos hi, dif_neg hj]
      ring
  · have hj : j.1 < min k q := by
      have hiq := i.isLt
      have hjk := j.isLt
      omega
    simp only [dif_neg hi, dif_pos hj]
    ring

private lemma spectralDiag_sq_eq_curvature (σ : Fin (min k q) → ℝ) (X : Rect k q) :
    spectralDiag σ (fun ω => ω ^ 2) X = curvature (diagRect σ) X := by
  let D := diagRect σ
  have h1 : ∀ (i : Fin q) (j : Fin k),
      (X * Dᵀ * D) i j =
        if hj : j.1 < min k q then X i j * (σ ⟨j.1, hj⟩) ^ 2 else 0 := by
    intro i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hdiag : ∀ (a b : Fin k), (Dᵀ * D) a b =
        if a = b then if hb : b.1 < min k q then (σ ⟨b.1, hb⟩) ^ 2 else 0 else 0 := by
      intro a b
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, D, diagRect, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl]
        by_cases ha : a.1 < min k q
        · rw [dif_pos ha]
          have hltq : a.1 < q := lt_of_lt_of_le ha (Nat.min_le_right k q)
          rw [Finset.sum_eq_single ⟨a.1, hltq⟩]
          · simp [sq]
          · intro x _ hx
            have hne : x.1 ≠ a.1 := fun h => hx (Fin.ext h)
            simp [hne]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · rw [dif_neg ha]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : x.1 ≠ a.1 := fun h => ha (Nat.lt_min.mpr ⟨a.isLt, h ▸ x.isLt⟩)
          simp [hne]
      · rw [if_neg hab]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxa : x.1 = a.1
        · have hxb : x.1 ≠ b.1 := fun h => hab (Fin.ext (hxa.symm.trans h))
          simp [hxb]
        · simp [hxa]
    rw [Finset.sum_eq_single j]
    · rw [hdiag j j, if_pos rfl]
      split_ifs <;> ring
    · intro x _ hxj
      rw [hdiag x j, if_neg hxj, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h2 : ∀ (i : Fin q) (j : Fin k),
      (D * Dᵀ * X) i j =
        if hi : i.1 < min k q then (σ ⟨i.1, hi⟩) ^ 2 * X i j else 0 := by
    intro i j
    rw [Matrix.mul_apply]
    have hdiag : ∀ (a b : Fin q), (D * Dᵀ) a b =
        if a = b then if ha : a.1 < min k q then (σ ⟨a.1, ha⟩) ^ 2 else 0 else 0 := by
      intro a b
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, D, diagRect, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl]
        by_cases ha : a.1 < min k q
        · rw [dif_pos ha]
          have hltk : a.1 < k := lt_of_lt_of_le ha (Nat.min_le_left k q)
          rw [Finset.sum_eq_single ⟨a.1, hltk⟩]
          · simp [sq]
          · intro x _ hx
            have hne : a.1 ≠ x.1 := fun h => hx (Fin.ext h.symm)
            simp [hne]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · rw [dif_neg ha]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hne : a.1 ≠ x.1 := fun h => ha (Nat.lt_min.mpr ⟨h ▸ x.isLt, a.isLt⟩)
          simp [hne]
      · rw [if_neg hab]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hax : a.1 = x.1
        · have hbx : b.1 ≠ x.1 := fun h => hab (Fin.ext (hax.trans h.symm))
          simp [hbx]
        · simp [hax]
    rw [Finset.sum_eq_single i]
    · rw [hdiag i i, if_pos rfl]
      split_ifs <;> ring
    · intro x _ hxi
      rw [hdiag i x, if_neg (Ne.symm hxi), zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h3 : ∀ (i : Fin q) (j : Fin k),
      (D * Xᵀ * D) i j =
        if hi : i.1 < min k q then
          if hj : j.1 < min k q then
            σ ⟨i.1, hi⟩ * σ ⟨j.1, hj⟩ *
              X ⟨j.1, lt_of_lt_of_le hj (Nat.min_le_right k q)⟩
                ⟨i.1, lt_of_lt_of_le hi (Nat.min_le_left k q)⟩
          else 0
        else 0 := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, D, diagRect, Matrix.of_apply]
    by_cases hi : i.1 < min k q
    · rw [dif_pos hi]
      have hltk : i.1 < k := lt_of_lt_of_le hi (Nat.min_le_left k q)
      by_cases hj : j.1 < min k q
      · rw [dif_pos hj]
        have hltq : j.1 < q := lt_of_lt_of_le hj (Nat.min_le_right k q)
        rw [Finset.sum_eq_single ⟨j.1, hltq⟩]
        · rw [Finset.sum_eq_single ⟨i.1, hltk⟩]
          · simp only [↓reduceDIte]
            ring
          · intro x _ hx
            have hne : i.1 ≠ x.1 := fun h => hx (Fin.ext h.symm)
            simp [hne]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · intro y _ hy
          have hne : y.1 ≠ j.1 := fun h => hy (Fin.ext h)
          simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · rw [dif_neg hj]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : y.1 ≠ j.1 := fun h => hj (Nat.lt_min.mpr ⟨j.isLt, h ▸ y.isLt⟩)
        simp [hne]
    · rw [dif_neg hi]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hsum0 :
          ∑ x : Fin k,
            (if h : i.1 = x.1 then σ ⟨i.1, Nat.lt_min.mpr ⟨h ▸ x.isLt, i.isLt⟩⟩ else 0) * X y x = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : i.1 ≠ x.1 := fun h => hi (Nat.lt_min.mpr ⟨h ▸ x.isLt, i.isLt⟩)
        simp [hne]
      rw [hsum0, zero_mul]
  ext i j
  simp only [spectralDiag, Matrix.of_apply, curvature, Matrix.add_apply, Matrix.sub_apply]
  rw [h1 i j, h2 i j, h3 i j]
  by_cases hi : i.1 < min k q
  · by_cases hj : j.1 < min k q
    · simp only [dif_pos hi, dif_pos hj]
      ring
    · simp only [dif_pos hi, dif_neg hj]
      ring
  · have hj : j.1 < min k q := by
      have hiq := i.isLt
      have hjk := j.isLt
      omega
    simp only [dif_neg hi, dif_pos hj]
    ring

private lemma spectralDiag_hasDerivAt (σ : Fin (min k q) → ℝ)
    (F F' : ℝ → ℝ → ℝ) (t : ℝ)
    (hF : ∀ ω, HasDerivAt (fun s => F s ω) (F' t ω) t) (X : Rect k q) :
    HasDerivAt (fun s => spectralDiag σ (F s) X) (spectralDiag σ (F' t) X) t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  simp only [spectralDiag, Matrix.of_apply]
  by_cases hi : i.1 < min k q
  · rw [dif_pos hi]
    by_cases hj : j.1 < min k q
    · simp only [dif_pos hi, dif_pos hj]
      exact ((hF _).mul_const _).add ((hF _).mul_const _)
    · simp only [dif_pos hi, dif_neg hj]
      exact (hF _).mul_const _
  · by_cases hj : j.1 < min k q
    · simp only [dif_neg hi, dif_pos hj]
      exact (hF _).mul_const _
    · simp only [dif_neg hi, dif_neg hj]
      exact hasDerivAt_const t (0 : ℝ)

private lemma spectralApply_add (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (f : ℝ → ℝ) (X Y : Rect k q) :
    spectralApply U V σ f (X + Y) = spectralApply U V σ f X + spectralApply U V σ f Y := by
  simp only [spectralApply, Matrix.mul_add, Matrix.add_mul, spectralDiag_add]

private lemma spectralApply_sub (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (f : ℝ → ℝ) (X Y : Rect k q) :
    spectralApply U V σ f (X - Y) = spectralApply U V σ f X - spectralApply U V σ f Y := by
  simp only [spectralApply, Matrix.mul_sub, Matrix.sub_mul, spectralDiag_sub]

private lemma spectralApply_zero (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (f : ℝ → ℝ) :
    spectralApply U V σ f 0 = 0 := by
  simp [spectralApply, spectralDiag_zero]

private lemma spectralApply_fn_neg (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (f : ℝ → ℝ) (X : Rect k q) :
    spectralApply U V σ (fun ω => -f ω) X = -spectralApply U V σ f X := by
  simp only [spectralApply, spectralDiag_fn_neg, Matrix.mul_neg, Matrix.neg_mul]

private lemma spectralApply_fn_zero (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (X : Rect k q) :
    spectralApply U V σ (fun _ => 0) X = 0 := by
  simp [spectralApply, spectralDiag_fn_zero]

private lemma spectralApply_fn_one (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (X : Rect k q) :
    spectralApply U V σ (fun _ => 1) X = X := by
  have hU' := mul_transpose_of_orth hU
  have hV' := mul_transpose_of_orth hV
  simp only [spectralApply, spectralDiag_fn_one, Matrix.mul_assoc, hV', Matrix.mul_one]
  rw [← Matrix.mul_assoc U Uᵀ X, hU', Matrix.one_mul]

private lemma spectralApply_congr (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) {f g : ℝ → ℝ} (hf : IsEvenFn f) (hg : IsEvenFn g)
    (hfg : ∀ ω, ActiveFreq k q σ ω → f ω = g ω) (X : Rect k q) :
    spectralApply U V σ f X = spectralApply U V σ g X := by
  simp only [spectralApply, spectralDiag_congr σ hf hg hfg]

private lemma spectralApply_comp (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (f g : ℝ → ℝ) (hg : IsEvenFn g) (X : Rect k q) :
    spectralApply U V σ f (spectralApply U V σ g X) =
      spectralApply U V σ (fun ω => f ω * g ω) X := by
  unfold spectralApply
  have hcancel : Uᵀ * (U * spectralDiag σ g (Uᵀ * X * V) * Vᵀ) * V =
      spectralDiag σ g (Uᵀ * X * V) := by
    have hV' := mul_transpose_of_orth hV
    calc Uᵀ * (U * spectralDiag σ g (Uᵀ * X * V) * Vᵀ) * V
        = (Uᵀ * U) * spectralDiag σ g (Uᵀ * X * V) * (Vᵀ * V) := by
            simp only [Matrix.mul_assoc]
      _ = spectralDiag σ g (Uᵀ * X * V) := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
  rw [hcancel, spectralDiag_comp σ f g hg]

private lemma spectralApply_sq_eq_curvature
    (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {A : Rect k q} (hA : A = U * diagRect σ * Vᵀ) (X : Rect k q) :
    spectralApply U V σ (fun ω => ω ^ 2) X = curvature A X := by
  have hU' := mul_transpose_of_orth hU
  have hV' := mul_transpose_of_orth hV
  unfold spectralApply
  rw [spectralDiag_sq_eq_curvature]
  let D := diagRect σ
  let Y := Uᵀ * X * V
  have hX : X = U * Y * Vᵀ := by
    simp only [Y, Matrix.mul_assoc, hV', Matrix.mul_one]
    rw [← Matrix.mul_assoc U Uᵀ X, hU', Matrix.one_mul]
  have hA' : A = U * D * Vᵀ := hA
  have h1 : U * (Y * Dᵀ * D) * Vᵀ = X * Aᵀ * A := by
    rw [hX, hA']
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul,
      ← Matrix.mul_assoc Uᵀ U, hU]
  have h2 : U * (D * Dᵀ * Y) * Vᵀ = A * Aᵀ * X := by
    rw [hX, hA']
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul,
      ← Matrix.mul_assoc Uᵀ U, hU]
  have h3 : U * (D * Yᵀ * D) * Vᵀ = A * Xᵀ * A := by
    rw [hX, hA']
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul,
      ← Matrix.mul_assoc Uᵀ U, hU]
  simp only [curvature, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  rw [h1, h2, h3]

private lemma hasDerivAt_mul_left_rect {m n p : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {f : ℝ → Matrix (Fin n) (Fin p) ℝ} {f' : Matrix (Fin n) (Fin p) ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => M * f s) (M * f') t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  simp only [Matrix.mul_apply]
  have hterm : ∀ x : Fin n, HasDerivAt (fun s => M i x * f s x j) (M i x * f' x j) t := fun x =>
    ((hasDerivAt_matrix_iff.mp hf x j).const_mul (M i x))
  simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => hterm x)

private lemma hasDerivAt_mul_right_rect {m n p : ℕ}
    {f : ℝ → Matrix (Fin m) (Fin n) ℝ} {f' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (N : Matrix (Fin n) (Fin p) ℝ) :
    HasDerivAt (fun s => f s * N) (f' * N) t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  simp only [Matrix.mul_apply]
  have hterm : ∀ x : Fin n, HasDerivAt (fun s => f s i x * N x j) (f' i x * N x j) t := fun x =>
    ((hasDerivAt_matrix_iff.mp hf i x).mul_const (N x j))
  simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => hterm x)

private lemma spectralApply_hasDerivAt
    (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (F F' : ℝ → ℝ → ℝ) (t : ℝ)
    (hF : ∀ ω, HasDerivAt (fun s => F s ω) (F' t ω) t) (X : Rect k q) :
    HasDerivAt (fun s => spectralApply U V σ (F s) X) (spectralApply U V σ (F' t) X) t :=
  hasDerivAt_mul_right_rect
    (hasDerivAt_mul_left_rect U (spectralDiag_hasDerivAt σ F F' t hF (Uᵀ * X * V))) Vᵀ

/-! Scalar kernel identities -/

private lemma cMode_even (t : ℝ) : IsEvenFn (cMode t) := fun ω => by
  simp [cMode, neg_mul, Real.cos_neg]

private lemma dcMode_even (t : ℝ) : IsEvenFn (dcMode t) := fun ω => by
  simp [dcMode, neg_mul, Real.sin_neg]

private lemma sMode_even (t : ℝ) : IsEvenFn (sMode t) := fun ω => by
  unfold sMode
  by_cases h : ω = 0
  · subst h; simp
  · have hneg : -ω ≠ 0 := neg_ne_zero.mpr h
    rw [if_neg hneg, if_neg h, neg_mul, Real.sin_neg, neg_div_neg_eq]

private lemma invSinc_even : IsEvenFn invSinc := fun ω => by
  unfold invSinc
  by_cases h : ω = 0
  · subst h; simp
  · have hneg : -ω ≠ 0 := neg_ne_zero.mpr h
    rw [if_neg hneg, if_neg h, Real.sin_neg, neg_div_neg_eq]

private lemma bvpKernel_even (t : ℝ) : IsEvenFn (bvpKernel t) := fun ω => by
  unfold bvpKernel
  by_cases h : ω = 0
  · subst h; simp
  · have hneg : -ω ≠ 0 := neg_ne_zero.mpr h
    rw [if_neg hneg, if_neg h, neg_mul, Real.sin_neg, Real.sin_neg, neg_div_neg_eq]

private lemma bvpKernelDeriv_even (t : ℝ) : IsEvenFn (bvpKernelDeriv t) := fun ω => by
  unfold bvpKernelDeriv
  by_cases h : ω = 0
  · subst h; simp
  · have hneg : -ω ≠ 0 := neg_ne_zero.mpr h
    rw [if_neg hneg, if_neg h, neg_mul ω t, Real.cos_neg, Real.sin_neg, neg_mul, neg_div_neg_eq]

private lemma hasDerivAt_cMode (t ω : ℝ) :
    HasDerivAt (fun s => cMode s ω) (dcMode t ω) t := by
  have h := ((hasDerivAt_id t).const_mul ω).cos
  refine h.congr_deriv ?_
  dsimp [dcMode]
  ring

private lemma hasDerivAt_dcMode (t ω : ℝ) :
    HasDerivAt (fun s => dcMode s ω) (-(ω ^ 2 * cMode t ω)) t := by
  have h := (((hasDerivAt_id t).const_mul ω).sin).const_mul (-ω)
  refine h.congr_deriv ?_
  dsimp [cMode]
  ring

private lemma hasDerivAt_sMode (t ω : ℝ) :
    HasDerivAt (fun s => sMode s ω) (cMode t ω) t := by
  unfold sMode cMode
  by_cases h : ω = 0
  · subst h
    simp only [↓reduceIte, zero_mul, Real.cos_zero]
    exact hasDerivAt_id' t
  · simp only [if_neg h]
    have h1 := (((hasDerivAt_id' t).const_mul ω).sin).div_const ω
    refine h1.congr_deriv ?_
    field_simp [h]

private lemma dcMode_eq_neg_sq_sMode (t ω : ℝ) :
    dcMode t ω = -(ω ^ 2 * sMode t ω) := by
  unfold dcMode sMode
  by_cases h : ω = 0
  · subst h; simp
  · simp only [if_neg h]
    field_simp [h]

private lemma hasDerivAt_bvpKernel (t ω : ℝ) :
    HasDerivAt (fun s => bvpKernel s ω) (bvpKernelDeriv t ω) t := by
  unfold bvpKernel bvpKernelDeriv
  by_cases h : ω = 0
  · subst h
    simp only [↓reduceIte]
    exact hasDerivAt_id' t
  · simp only [if_neg h]
    have h1 := (((hasDerivAt_id' t).const_mul ω).sin).div_const (Real.sin ω)
    refine h1.congr_deriv ?_
    ring

private lemma hasDerivAt_bvpKernel_one_sub (t ω : ℝ) :
    HasDerivAt (fun s => bvpKernel (1 - s) ω) (-bvpKernelDeriv (1 - t) ω) t := by
  have h1 := (hasDerivAt_bvpKernel (1 - t) ω).comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))
  refine h1.congr_deriv ?_
  ring

private lemma hasDerivAt_bvpKernelDeriv (t ω : ℝ) :
    HasDerivAt (fun s => bvpKernelDeriv s ω) (-(ω ^ 2 * bvpKernel t ω)) t := by
  unfold bvpKernelDeriv bvpKernel
  by_cases h : ω = 0
  · subst h
    simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      neg_zero]
    exact hasDerivAt_const t (1 : ℝ)
  · simp only [if_neg h]
    have h1 := ((((hasDerivAt_id' t).const_mul ω).cos).const_mul ω).div_const (Real.sin ω)
    refine h1.congr_deriv ?_
    ring

private lemma hasDerivAt_neg_bvpKernelDeriv_one_sub (t ω : ℝ) :
    HasDerivAt (fun s => -bvpKernelDeriv (1 - s) ω) (-(ω ^ 2 * bvpKernel (1 - t) ω)) t := by
  have h1 := ((hasDerivAt_bvpKernelDeriv (1 - t) ω).comp t
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))).neg
  refine h1.congr_deriv ?_
  ring

/-! Explicit IVP flow and endpoint operator -/

private lemma ivpClosed_jacobi
    (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {A : Rect k q} (hA : A = U * diagRect σ * Vᵀ) (u w : Rect k q) :
    Jacobi A (ivpClosed U V σ u w) := by
  intro t
  have hfst : HasDerivAt (fun s => (ivpClosed U V σ u w s).1) (ivpClosed U V σ u w t).2 t := by
    dsimp [ivpClosed]
    exact (spectralApply_hasDerivAt U V σ cMode dcMode t (hasDerivAt_cMode t) u).add
      (spectralApply_hasDerivAt U V σ sMode cMode t (hasDerivAt_sMode t) w)
  have hsnd : HasDerivAt (fun s => (ivpClosed U V σ u w s).2)
      (-curvature A (ivpClosed U V σ u w t).1) t := by
    dsimp [ivpClosed]
    have h1 := spectralApply_hasDerivAt U V σ dcMode (fun s ω => -(ω ^ 2 * cMode s ω)) t
      (hasDerivAt_dcMode t) u
    have h2 := spectralApply_hasDerivAt U V σ cMode (fun s ω => -(ω ^ 2 * sMode s ω)) t
      (fun ω => by
        rw [← dcMode_eq_neg_sq_sMode]
        exact hasDerivAt_cMode t ω) w
    refine (h1.add h2).congr_deriv ?_
    rw [← spectralApply_sq_eq_curvature U V σ hU hV hA]
    rw [spectralApply_add, spectralApply_comp U V σ hU hV _ _ (cMode_even t),
      spectralApply_comp U V σ hU hV _ _ (sMode_even t),
      spectralApply_fn_neg, spectralApply_fn_neg]
    abel
  exact hfst.prodMk hsnd

private lemma ivpClosed_zero
    (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (u w : Rect k q) :
    ivpClosed U V σ u w 0 = (u, w) := by
  have hc0 : cMode 0 = fun _ => (1 : ℝ) := by funext ω; simp [cMode]
  have hs0 : sMode 0 = fun _ => (0 : ℝ) := by
    funext ω; unfold sMode; split_ifs <;> simp
  have hdc0 : dcMode 0 = fun _ => (0 : ℝ) := by funext ω; simp [dcMode]
  simp only [ivpClosed, hc0, hs0, hdc0, spectralApply_fn_one U V σ hU hV,
    spectralApply_fn_zero, add_zero, zero_add]

private lemma flow_eq_ivpClosed
    (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {A : Rect k q} (hA : A = U * diagRect σ * Vᵀ) (t : ℝ) (u w : Rect k q) :
    flow A t (u, w) = ivpClosed U V σ u w t := by
  have hj := ivpClosed_jacobi U V σ hU hV hA u w
  have huniq := clm_ode_unique (generator A) (ivpClosed U V σ u w) hj t
  rw [ivpClosed_zero U V σ hU hV u w] at huniq
  exact huniq.symm

private lemma endpoint_eq_spectralApply
    (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {A : Rect k q} (hA : A = U * diagRect σ * Vᵀ) (w : Rect k q) :
    endpoint A w = spectralApply U V σ (sMode 1) w := by
  change (flow A 1 (0, w)).1 = spectralApply U V σ (sMode 1) w
  rw [flow_eq_ivpClosed U V σ hU hV hA]
  simp [ivpClosed, spectralApply_zero]

/-! Exact spectral non-conjugacy equivalence -/

private lemma activeFreq_nonconj {σ : Fin (min k q) → ℝ}
    (hnc : NonConjugateSpectrum k q σ) {ω : ℝ} (hω : ActiveFreq k q σ ω) :
    ω ≠ 0 → Real.sin ω ≠ 0 := by
  rcases hω with rfl | ⟨i, j, hij, rfl | rfl⟩ | ⟨hkq, i, rfl⟩
  · intro h; exact (h rfl).elim
  · exact (hnc.1 i j hij).1
  · exact (hnc.1 i j hij).2
  · exact hnc.2 hkq i

private lemma invEndpoint_left_right
    (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {A : Rect k q} (hA : A = U * diagRect σ * Vᵀ)
    (hnc : NonConjugateSpectrum k q σ) :
    (∀ y, endpoint A (invEndpoint U V σ y) = y) ∧
    (∀ x, invEndpoint U V σ (endpoint A x) = x) := by
  have hmul : ∀ ω, ActiveFreq k q σ ω → sMode 1 ω * invSinc ω = 1 := by
    intro ω hω
    unfold sMode invSinc
    by_cases h0 : ω = 0
    · simp [h0]
    · have hsin := activeFreq_nonconj hnc hω h0
      simp only [if_neg h0, mul_one]
      field_simp [h0, hsin]
  have hmul' : ∀ ω, ActiveFreq k q σ ω → invSinc ω * sMode 1 ω = 1 := fun ω hω => by
    rw [mul_comm]; exact hmul ω hω
  have heven1 : IsEvenFn (fun ω => sMode 1 ω * invSinc ω) := fun ω => by
    dsimp only; rw [sMode_even, invSinc_even]
  have heven2 : IsEvenFn (fun ω => invSinc ω * sMode 1 ω) := fun ω => by
    dsimp only; rw [invSinc_even, sMode_even]
  have hevenOne : IsEvenFn (fun _ : ℝ => (1 : ℝ)) := fun _ => rfl
  constructor
  · intro y
    rw [endpoint_eq_spectralApply U V σ hU hV hA]
    unfold invEndpoint
    rw [spectralApply_comp U V σ hU hV _ _ invSinc_even,
      spectralApply_congr U V σ heven1 hevenOne hmul,
      spectralApply_fn_one U V σ hU hV]
  · intro x
    rw [endpoint_eq_spectralApply U V σ hU hV hA]
    unfold invEndpoint
    rw [spectralApply_comp U V σ hU hV _ _ (sMode_even 1),
      spectralApply_congr U V σ heven2 hevenOne hmul',
      spectralApply_fn_one U V σ hU hV]

private lemma exists_nonzero_kernel_of_not_nonconj {σ : Fin (min k q) → ℝ}
    (hnot : ¬ NonConjugateSpectrum k q σ) :
    ∃ W : Rect k q, W ≠ 0 ∧ spectralDiag σ (sMode 1) W = 0 := by
  unfold NonConjugateSpectrum at hnot
  rw [not_and_or] at hnot
  rcases hnot with h1 | h2
  · push Not at h1
    rcases h1 with ⟨i, j, hij, hcase⟩
    have hlt_ik : i.1 < k := lt_of_lt_of_le i.isLt (Nat.min_le_left k q)
    have hlt_iq : i.1 < q := lt_of_lt_of_le i.isLt (Nat.min_le_right k q)
    have hlt_jk : j.1 < k := lt_of_lt_of_le j.isLt (Nat.min_le_left k q)
    have hlt_jq : j.1 < q := lt_of_lt_of_le j.isLt (Nat.min_le_right k q)
    have hij_val : i.1 ≠ j.1 := ne_of_lt hij
    by_cases hsub : σ i - σ j ≠ 0 ∧ Real.sin (σ i - σ j) = 0
    · let W : Rect k q := Matrix.of fun a b =>
        if (a.1 = i.1 ∧ b.1 = j.1) ∨ (a.1 = j.1 ∧ b.1 = i.1) then 1 else 0
      refine ⟨W, ?_, ?_⟩
      · intro hW
        have hval := congrFun (congrFun hW ⟨i.1, hlt_iq⟩) ⟨j.1, hlt_jk⟩
        simp [W] at hval
      · ext a b
        simp only [spectralDiag, Matrix.of_apply, Matrix.zero_apply]
        by_cases ha : a.1 < min k q
        · rw [dif_pos ha]
          by_cases hb : b.1 < min k q
          · rw [dif_pos hb]
            have hsym : W a b = W ⟨b.1, lt_of_lt_of_le hb (Nat.min_le_right k q)⟩
                ⟨a.1, lt_of_lt_of_le ha (Nat.min_le_left k q)⟩ := by
              simp only [W, Matrix.of_apply]
              by_cases h : (a.1 = i.1 ∧ b.1 = j.1) ∨ (a.1 = j.1 ∧ b.1 = i.1)
              · rcases h with ⟨hai, hbj⟩ | ⟨haj, hbi⟩
                · simp [hai, hbj]
                · simp [haj, hbi]
              · have h' : ¬ ((b.1 = i.1 ∧ a.1 = j.1) ∨ (b.1 = j.1 ∧ a.1 = i.1)) := by
                  tauto
                simp [h, h']
            rw [← hsym, sub_self, zero_div, mul_zero, add_zero]
            by_cases h : (a.1 = i.1 ∧ b.1 = j.1) ∨ (a.1 = j.1 ∧ b.1 = i.1)
            · rcases h with ⟨hai, hbj⟩ | ⟨haj, hbi⟩
              · have ha' : (⟨a.1, ha⟩ : Fin (min k q)) = i := Fin.ext hai
                have hb' : (⟨b.1, hb⟩ : Fin (min k q)) = j := Fin.ext hbj
                rw [ha', hb']
                have hs0 : sMode 1 (σ i - σ j) = 0 := by
                  simp [sMode, hsub.1, hsub.2]
                rw [hs0, zero_mul]
              · have ha' : (⟨a.1, ha⟩ : Fin (min k q)) = j := Fin.ext haj
                have hb' : (⟨b.1, hb⟩ : Fin (min k q)) = i := Fin.ext hbi
                rw [ha', hb', show σ j - σ i = -(σ i - σ j) by ring, sMode_even]
                have hs0 : sMode 1 (σ i - σ j) = 0 := by
                  simp [sMode, hsub.1, hsub.2]
                rw [hs0, zero_mul]
            · simp [W, h]
          · rw [dif_neg hb]
            have h0 : W a b = 0 := by
              have hbj : b.1 ≠ j.1 := fun h => hb (h ▸ j.isLt)
              have hbi : b.1 ≠ i.1 := fun h => hb (h ▸ i.isLt)
              simp [W, hbj, hbi]
            rw [h0, mul_zero]
        · rw [dif_neg ha]
          by_cases hb : b.1 < min k q
          · rw [dif_pos hb]
            have h0 : W a b = 0 := by
              have hai : a.1 ≠ i.1 := fun h => ha (h ▸ i.isLt)
              have haj : a.1 ≠ j.1 := fun h => ha (h ▸ j.isLt)
              simp [W, hai, haj]
            rw [h0, mul_zero]
          · rw [dif_neg hb]
    · have hadd : σ i + σ j ≠ 0 ∧ Real.sin (σ i + σ j) = 0 := by
        have h' := hcase (fun hne => by
          by_contra hsin
          exact hsub ⟨hne, hsin⟩)
        exact h'
      let W : Rect k q := Matrix.of fun a b =>
        if a.1 = i.1 ∧ b.1 = j.1 then 1
        else if a.1 = j.1 ∧ b.1 = i.1 then -1
        else 0
      refine ⟨W, ?_, ?_⟩
      · intro hW
        have hval := congrFun (congrFun hW ⟨i.1, hlt_iq⟩) ⟨j.1, hlt_jk⟩
        simp [W] at hval
      · ext a b
        simp only [spectralDiag, Matrix.of_apply, Matrix.zero_apply]
        by_cases ha : a.1 < min k q
        · rw [dif_pos ha]
          by_cases hb : b.1 < min k q
          · rw [dif_pos hb]
            have hskew : W ⟨b.1, lt_of_lt_of_le hb (Nat.min_le_right k q)⟩
                ⟨a.1, lt_of_lt_of_le ha (Nat.min_le_left k q)⟩ = -W a b := by
              simp only [W, Matrix.of_apply]
              by_cases h1 : a.1 = i.1 ∧ b.1 = j.1
              · rcases h1 with ⟨hai, hbj⟩
                simp [hai, hbj, hij_val, hij_val.symm]
              · by_cases h2 : a.1 = j.1 ∧ b.1 = i.1
                · rcases h2 with ⟨haj, hbi⟩
                  simp [haj, hbi, hij_val, hij_val.symm]
                · have h1' : ¬ (b.1 = i.1 ∧ a.1 = j.1) := fun h => h2 ⟨h.2, h.1⟩
                  have h2' : ¬ (b.1 = j.1 ∧ a.1 = i.1) := fun h => h1 ⟨h.2, h.1⟩
                  simp [h1, h2, h1', h2']
            rw [hskew, add_neg_cancel, zero_div, mul_zero, zero_add]
            by_cases h1 : a.1 = i.1 ∧ b.1 = j.1
            · have ha' : (⟨a.1, ha⟩ : Fin (min k q)) = i := Fin.ext h1.1
              have hb' : (⟨b.1, hb⟩ : Fin (min k q)) = j := Fin.ext h1.2
              rw [ha', hb']
              have hs0 : sMode 1 (σ i + σ j) = 0 := by
                simp [sMode, hadd.1, hadd.2]
              rw [hs0, zero_mul]
            · by_cases h2 : a.1 = j.1 ∧ b.1 = i.1
              · have ha' : (⟨a.1, ha⟩ : Fin (min k q)) = j := Fin.ext h2.1
                have hb' : (⟨b.1, hb⟩ : Fin (min k q)) = i := Fin.ext h2.2
                rw [ha', hb', add_comm]
                have hs0 : sMode 1 (σ i + σ j) = 0 := by
                  simp [sMode, hadd.1, hadd.2]
                rw [hs0, zero_mul]
              · simp [W, h1, h2]
          · rw [dif_neg hb]
            have h0 : W a b = 0 := by
              have hbj : b.1 ≠ j.1 := fun h => hb (h ▸ j.isLt)
              have hbi : b.1 ≠ i.1 := fun h => hb (h ▸ i.isLt)
              simp [W, hbj, hbi]
            rw [h0, mul_zero]
        · rw [dif_neg ha]
          by_cases hb : b.1 < min k q
          · rw [dif_pos hb]
            have h0 : W a b = 0 := by
              have hai : a.1 ≠ i.1 := fun h => ha (h ▸ i.isLt)
              have haj : a.1 ≠ j.1 := fun h => ha (h ▸ j.isLt)
              simp [W, hai, haj]
            rw [h0, mul_zero]
          · rw [dif_neg hb]
  · push Not at h2
    rcases h2 with ⟨hkq, i, hne0, hsin0⟩
    have hs0 : sMode 1 (σ i) = 0 := by simp [sMode, hne0, hsin0]
    rcases lt_or_gt_of_ne hkq with hlt | hgt
    · have hmin : min k q = k := Nat.min_eq_left hlt.le
      have hlt_ik : i.1 < k := lt_of_lt_of_le i.isLt (Nat.min_le_left k q)
      let W : Rect k q := Matrix.of fun a b =>
        if a.1 = k ∧ b.1 = i.1 then 1 else 0
      refine ⟨W, ?_, ?_⟩
      · intro hW
        have hval := congrFun (congrFun hW ⟨k, hlt⟩) ⟨i.1, hlt_ik⟩
        simp [W] at hval
      · ext a b
        simp only [spectralDiag, Matrix.of_apply, Matrix.zero_apply]
        by_cases ha : a.1 < min k q
        · rw [dif_pos ha]
          have hak : a.1 ≠ k := by omega
          by_cases hb : b.1 < min k q
          · rw [dif_pos hb]
            have hbk : b.1 ≠ k := by omega
            simp [W, hak, hbk]
          · rw [dif_neg hb]
            simp [W, hak]
        · rw [dif_neg ha]
          have hb : b.1 < min k q := by omega
          rw [dif_pos hb]
          by_cases h : a.1 = k ∧ b.1 = i.1
          · have hb' : (⟨b.1, hb⟩ : Fin (min k q)) = i := Fin.ext h.2
            rw [hb', hs0, zero_mul]
          · simp [W, h]
    · have hmin : min k q = q := Nat.min_eq_right hgt.le
      have hlt_iq : i.1 < q := lt_of_lt_of_le i.isLt (Nat.min_le_right k q)
      let W : Rect k q := Matrix.of fun a b =>
        if a.1 = i.1 ∧ b.1 = q then 1 else 0
      refine ⟨W, ?_, ?_⟩
      · intro hW
        have hval := congrFun (congrFun hW ⟨i.1, hlt_iq⟩) ⟨q, hgt⟩
        simp [W] at hval
      · ext a b
        simp only [spectralDiag, Matrix.of_apply, Matrix.zero_apply]
        by_cases ha : a.1 < min k q
        · rw [dif_pos ha]
          by_cases hb : b.1 < min k q
          · rw [dif_pos hb]
            have haq : a.1 ≠ q := by omega
            have hbq : b.1 ≠ q := by omega
            simp [W, haq, hbq]
          · rw [dif_neg hb]
            by_cases h : a.1 = i.1 ∧ b.1 = q
            · have ha' : (⟨a.1, ha⟩ : Fin (min k q)) = i := Fin.ext h.1
              rw [ha', hs0, zero_mul]
            · simp [W, h]
        · rw [dif_neg ha]
          have haq : a.1 < q := a.isLt
          omega

private lemma nonconj_iff_and_invertible
    (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {A : Rect k q} (hA : A = U * diagRect σ * Vᵀ) :
    ((∀ Z, Jacobi A Z → (Z 0).1 = 0 → (Z 1).1 = 0 → Z = 0) ↔
      NonConjugateSpectrum k q σ) ∧
    ((endpoint A).IsInvertible ↔ NonConjugateSpectrum k q σ) := by
  have h1 : NonConjugateSpectrum k q σ → (endpoint A).IsInvertible := by
    intro hnc
    obtain ⟨hr, hl⟩ := invEndpoint_left_right U V σ hU hV hA hnc
    have hinj : Function.Injective (endpoint A) := fun x y hxy => by
      have := congrArg (invEndpoint U V σ) hxy
      rwa [hl x, hl y] at this
    have hbij : Function.Bijective (endpoint A).toLinearMap :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, rfl⟩
  have h2 : (endpoint A).IsInvertible →
      (∀ Z, Jacobi A Z → (Z 0).1 = 0 → (Z 1).1 = 0 → Z = 0) := by
    intro hinv Z hZ hZ0 hZ1
    have hflow : ∀ t, Z t = flow A t (Z 0) := fun t => clm_ode_unique (generator A) Z hZ t
    have he : endpoint A (Z 0).2 = 0 := by
      have h1' := hflow 1
      have hpair : Z 0 = (0, (Z 0).2) := Prod.ext hZ0 rfl
      rw [hpair] at h1'
      change (flow A 1 (0, (Z 0).2)).1 = 0
      rw [← h1', hZ1]
    have hw0 : (Z 0).2 = 0 := by
      have := congrArg (endpoint A).inverse he
      rw [hinv.inverse_apply_self, map_zero] at this
      exact this
    funext t
    rw [hflow t]
    have h0 : Z 0 = 0 := Prod.ext hZ0 hw0
    rw [h0, map_zero]
    rfl
  have h3 : (∀ Z, Jacobi A Z → (Z 0).1 = 0 → (Z 1).1 = 0 → Z = 0) →
      NonConjugateSpectrum k q σ := by
    intro hno
    by_contra hnot
    obtain ⟨W, hWne, hWker⟩ := exists_nonzero_kernel_of_not_nonconj hnot
    let w : Rect k q := U * W * Vᵀ
    have hwne : w ≠ 0 := by
      intro hw0
      apply hWne
      have h1' : Uᵀ * w * V = W := by
        simp only [w, Matrix.mul_assoc, hV, Matrix.mul_one]
        rw [← Matrix.mul_assoc Uᵀ U W, hU, Matrix.one_mul]
      rw [hw0, Matrix.mul_zero, Matrix.zero_mul] at h1'
      exact h1'.symm
    have hwend : endpoint A w = 0 := by
      rw [endpoint_eq_spectralApply U V σ hU hV hA]
      unfold spectralApply
      have h1' : Uᵀ * w * V = W := by
        simp only [w, Matrix.mul_assoc, hV, Matrix.mul_one]
        rw [← Matrix.mul_assoc Uᵀ U W, hU, Matrix.one_mul]
      rw [h1', hWker, Matrix.mul_zero, Matrix.zero_mul]
    have hZ0 := hno (fun t => flow A t (0, w)) (evolves A (0, w))
      (by rw [initial]) hwend
    have h0 := congrFun hZ0 0
    change flow A 0 (0, w) = 0 at h0
    rw [initial] at h0
    exact hwne (congrArg Prod.snd h0)
  exact ⟨⟨h3, fun hnc => h2 (h1 hnc)⟩, ⟨fun hinv => h3 (h2 hinv), h1⟩⟩

/-! Explicit BVP solution properties -/

private lemma bvpClosed_props
    (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
    (σ : Fin (min k q) → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {A : Rect k q} (hA : A = U * diagRect σ * Vᵀ)
    (hnc : NonConjugateSpectrum k q σ) (u v : Rect k q) :
    let w := bvpInitDeriv U V σ u v
    let Z := bvpClosed U V σ u v
    w = (endpoint A).inverse (v - (flow A 1 (u, 0)).1) ∧
    Jacobi A Z ∧
    Z 0 = (u, w) ∧
    (Z 1).1 = v ∧
    (∀ t, Z t = flow A t (u, w)) := by
  dsimp only
  obtain ⟨hnc_iff, hinv_iff⟩ := nonconj_iff_and_invertible U V σ hU hV hA
  have hinv : (endpoint A).IsInvertible := hinv_iff.mpr hnc
  obtain ⟨hr, hl⟩ := invEndpoint_left_right U V σ hU hV hA hnc
  have hw_eq : bvpInitDeriv U V σ u v = (endpoint A).inverse (v - (flow A 1 (u, 0)).1) := by
    have hflow1 : (flow A 1 (u, 0)).1 = spectralApply U V σ (cMode 1) u := by
      rw [flow_eq_ivpClosed U V σ hU hV hA]
      simp [ivpClosed, spectralApply_zero]
    rw [hflow1]
    unfold bvpInitDeriv
    have := congrArg (endpoint A).inverse (hr (v - spectralApply U V σ (cMode 1) u))
    rw [hinv.inverse_apply_self] at this
    exact this
  have hZ_jacobi : Jacobi A (bvpClosed U V σ u v) := by
    intro t
    have hfst : HasDerivAt (fun s => (bvpClosed U V σ u v s).1) (bvpClosed U V σ u v t).2 t := by
      dsimp [bvpClosed]
      have h1 := spectralApply_hasDerivAt U V σ (fun s => bvpKernel (1 - s))
        (fun s ω => -bvpKernelDeriv (1 - s) ω) t (hasDerivAt_bvpKernel_one_sub t) u
      have h2 := spectralApply_hasDerivAt U V σ bvpKernel bvpKernelDeriv t
        (hasDerivAt_bvpKernel t) v
      rw [spectralApply_fn_neg] at h1
      exact h1.add h2
    have hsnd : HasDerivAt (fun s => (bvpClosed U V σ u v s).2)
        (-curvature A (bvpClosed U V σ u v t).1) t := by
      dsimp [bvpClosed]
      have h1 := spectralApply_hasDerivAt U V σ (fun s ω => -bvpKernelDeriv (1 - s) ω)
        (fun s ω => -(ω ^ 2 * bvpKernel (1 - s) ω)) t
        (hasDerivAt_neg_bvpKernelDeriv_one_sub t) u
      have h2 := spectralApply_hasDerivAt U V σ bvpKernelDeriv
        (fun s ω => -(ω ^ 2 * bvpKernel s ω)) t
        (hasDerivAt_bvpKernelDeriv t) v
      have h1' : HasDerivAt (fun s => -spectralApply U V σ (bvpKernelDeriv (1 - s)) u)
          (spectralApply U V σ (fun ω => -(ω ^ 2 * bvpKernel (1 - t) ω)) u) t := by
        simpa [spectralApply_fn_neg] using h1
      refine (h1'.add h2).congr_deriv ?_
      rw [← spectralApply_sq_eq_curvature U V σ hU hV hA]
      rw [spectralApply_add,
        spectralApply_comp U V σ hU hV _ _ (bvpKernel_even (1 - t)),
        spectralApply_comp U V σ hU hV _ _ (bvpKernel_even t),
        spectralApply_fn_neg, spectralApply_fn_neg]
      abel
    exact hfst.prodMk hsnd
  have hb0 : bvpKernel 0 = fun _ => (0 : ℝ) := by
    funext ω; unfold bvpKernel; split_ifs <;> simp
  have hb1 : ∀ ω, ActiveFreq k q σ ω → bvpKernel 1 ω = 1 := by
    intro ω hω
    unfold bvpKernel
    by_cases h0 : ω = 0
    · simp [h0]
    · have hsin := activeFreq_nonconj hnc hω h0
      simp [h0, hsin]
  have hbd0 : bvpKernelDeriv 0 = invSinc := by
    funext ω; unfold bvpKernelDeriv invSinc; split_ifs <;> simp
  have hbd1 : bvpKernelDeriv 1 = fun ω => invSinc ω * cMode 1 ω := by
    funext ω; unfold bvpKernelDeriv invSinc cMode
    by_cases h0 : ω = 0
    · simp [h0]
    · simp only [if_neg h0, mul_one]; ring
  have hZ0 : bvpClosed U V σ u v 0 = (u, bvpInitDeriv U V σ u v) := by
    apply Prod.ext
    · dsimp [bvpClosed]
      rw [sub_zero, hb0, spectralApply_fn_zero, add_zero,
        spectralApply_congr U V σ (bvpKernel_even 1) (fun _ => rfl) hb1,
        spectralApply_fn_one U V σ hU hV]
    · dsimp [bvpClosed]
      rw [sub_zero, hbd0, hbd1]
      unfold bvpInitDeriv invEndpoint
      rw [spectralApply_sub, spectralApply_comp U V σ hU hV _ _ (cMode_even 1)]
      abel
  have hZ1 : (bvpClosed U V σ u v 1).1 = v := by
    dsimp [bvpClosed]
    rw [sub_self, hb0, spectralApply_fn_zero, zero_add,
      spectralApply_congr U V σ (bvpKernel_even 1) (fun _ => rfl) hb1,
      spectralApply_fn_one U V σ hU hV]
  have hZflow : ∀ t, bvpClosed U V σ u v t = flow A t (u, bvpInitDeriv U V σ u v) := by
    intro t
    have huniq := clm_ode_unique (generator A) (bvpClosed U V σ u v) hZ_jacobi t
    rw [hZ0] at huniq
    exact huniq
  exact ⟨hw_eq, hZ_jacobi, hZ0, hZ1, hZflow⟩

/-! Existence of real rectangular singular value decomposition -/

private lemma exists_svd (A : Rect k q) :
    ∃ (U : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
      (σ : Fin (min k q) → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 ≤ σ i) ∧ A = U * diagRect σ * Vᵀ := by
  let hH := Matrix.isHermitian_conjTranspose_mul_self A
  let eigs : Fin k → ℝ := hH.eigenvalues
  have hnonneg : ∀ j : Fin k, 0 ≤ eigs j := Matrix.eigenvalues_conjTranspose_mul_self_nonneg A
  let S : Finset (Fin k) := Finset.univ.filter fun j => 0 < eigs j
  let V0 : Matrix (Fin k) (Fin k) ℝ := (hH.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  have hV0_orth : V0ᵀ * V0 = 1 := by
    have hmem := hH.eigenvectorUnitary.2.1
    simpa [V0, Matrix.star_eq_conjTranspose] using hmem
  let B : Rect k q := A * V0
  have hBB : Bᵀ * B = Matrix.diagonal eigs := by
    have hspec := hH.conjStarAlgAut_star_eigenvectorUnitary
    simpa [B, V0, eigs, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using hspec
  let w : Fin k → EuclideanSpace ℝ (Fin q) := fun j => WithLp.toLp 2 (fun i => B i j)
  have hinner_w : ∀ j l : Fin k,
      inner ℝ (w j) (w l) = if j = l then eigs j else 0 := by
    intro j l
    rw [EuclideanSpace.inner_toLp_toLp]
    have h1 : dotProduct (fun i => B i l) (star fun i => B i j) = (Bᵀ * B) j l := by
      simp only [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, star_trivial]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, hBB, Matrix.diagonal_apply]
  have hw_zero : ∀ j : Fin k, j ∉ S → w j = 0 := by
    intro j hj
    have hle : eigs j ≤ 0 := by
      by_contra hlt
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hlt⟩)
    have heq0 : eigs j = 0 := le_antisymm hle (hnonneg j)
    have hnorm : inner ℝ (w j) (w j) = 0 := by
      rw [hinner_w j j, if_pos rfl, heq0]
    exact inner_self_eq_zero.mp hnorm
  let u : S → EuclideanSpace ℝ (Fin q) :=
    fun j => (Real.sqrt (eigs j.1))⁻¹ • w j.1
  have hu_ortho : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro j l
    have hj_pos : 0 < eigs j.1 := (Finset.mem_filter.mp j.2).2
    have hsq_pos : 0 < Real.sqrt (eigs j.1) := Real.sqrt_pos.mpr hj_pos
    simp only [u, inner_smul_left, inner_smul_right, hinner_w, starRingEnd_apply, star_trivial]
    by_cases hjl : j = l
    · subst hjl
      rw [if_pos rfl, if_pos rfl]
      have hne : Real.sqrt (eigs j.1) ≠ 0 := hsq_pos.ne'
      have hsq : Real.sqrt (eigs j.1) * Real.sqrt (eigs j.1) = eigs j.1 :=
        Real.mul_self_sqrt hj_pos.le
      calc (Real.sqrt (eigs j.1))⁻¹ * ((Real.sqrt (eigs j.1))⁻¹ * eigs j.1)
          = (Real.sqrt (eigs j.1))⁻¹ *
              ((Real.sqrt (eigs j.1))⁻¹ * (Real.sqrt (eigs j.1) * Real.sqrt (eigs j.1))) := by
            rw [hsq]
        _ = 1 := by field_simp [hne]
    · have hval : j.1 ≠ l.1 := fun h => hjl (Subtype.ext h)
      rw [if_neg hval, if_neg hjl, mul_zero, mul_zero]
  let r : ℕ := S.card
  have hr_le_q : r ≤ q := by
    have hli := hu_ortho.linearIndependent
    have hle := hli.fintype_card_le_finrank
    simpa [r, finrank_euclideanSpace_fin, Fintype.card_coe] using hle
  have hr_le_k : r ≤ k := by
    simpa [r] using Finset.card_le_univ S
  have hr_le_min : r ≤ min k q := Nat.le_min.mpr ⟨hr_le_k, hr_le_q⟩
  let eS : Fin r ≃ S := (Fintype.equivOfCardEq (by simp [r])).symm
  let Sc : Finset (Fin k) := Sᶜ
  have hcard_Sc : Sc.card = k - r := by
    have h1 := Finset.card_compl S
    simpa [Sc, r] using h1
  let eSc : Fin (k - r) ≃ Sc := (Fintype.equivOfCardEq (by simp [hcard_Sc])).symm
  let pFun : Fin k → Fin k := fun j =>
    if h : j.1 < r then (eS ⟨j.1, h⟩).1
    else (eSc ⟨j.1 - r, by omega⟩).1
  have hp_inj : Function.Injective pFun := by
    intro a b hab
    dsimp only [pFun] at hab
    by_cases ha : a.1 < r
    · by_cases hb : b.1 < r
      · rw [dif_pos ha, dif_pos hb] at hab
        have heq := eS.injective (Subtype.ext hab)
        exact Fin.ext (congrArg (Fin.val (n := r)) heq)
      · rw [dif_pos ha, dif_neg hb] at hab
        have hmem1 : (eS ⟨a.1, ha⟩).1 ∈ S := (eS ⟨a.1, ha⟩).2
        have hmem2 : (eSc ⟨b.1 - r, by omega⟩).1 ∉ S :=
          Finset.mem_compl.mp (eSc ⟨b.1 - r, by omega⟩).2
        exact (hmem2 (hab ▸ hmem1)).elim
    · by_cases hb : b.1 < r
      · rw [dif_neg ha, dif_pos hb] at hab
        have hmem1 : (eS ⟨b.1, hb⟩).1 ∈ S := (eS ⟨b.1, hb⟩).2
        have hmem2 : (eSc ⟨a.1 - r, by omega⟩).1 ∉ S :=
          Finset.mem_compl.mp (eSc ⟨a.1 - r, by omega⟩).2
        exact (hmem2 (hab.symm ▸ hmem1)).elim
      · rw [dif_neg ha, dif_neg hb] at hab
        have heq := eSc.injective (Subtype.ext hab)
        have hval : a.1 - r = b.1 - r := congrArg (Fin.val (n := k - r)) heq
        exact Fin.ext (by omega)
  let p : Equiv.Perm (Fin k) := Equiv.ofBijective pFun
    ⟨hp_inj, Finite.injective_iff_surjective.mp hp_inj⟩
  let V : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a j => V0 a (p j)
  have hV_orth : Vᵀ * V = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply, Matrix.one_apply]
    have h1 : ∑ x : Fin k, V0 x (p i) * V0 x (p j) = (V0ᵀ * V0) (p i) (p j) := by
      simp [Matrix.mul_apply]
    rw [h1, hV0_orth, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, p.injective.ne hij]
  let sSet : Set (Fin q) := {i : Fin q | i.1 < r}
  let vExt : Fin q → EuclideanSpace ℝ (Fin q) := fun i =>
    if h : i.1 < r then u (eS ⟨i.1, h⟩) else 0
  have hvExt_ortho : Orthonormal ℝ (sSet.domRestrict vExt) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.1.1 < r := a.2
    have hb : b.1.1 < r := b.2
    simp only [Set.domRestrict_apply, vExt, dif_pos ha, dif_pos hb]
    rw [orthonormal_iff_ite.mp hu_ortho (eS ⟨a.1.1, ha⟩) (eS ⟨b.1.1, hb⟩)]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : eS ⟨a.1.1, ha⟩ ≠ eS ⟨b.1.1, hb⟩ := fun hEq =>
        hab (Subtype.ext (Fin.ext (congrArg (Fin.val (n := r)) (eS.injective hEq))))
      rw [if_neg hne, if_neg hab]
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin q)) = Fintype.card (Fin q) := by
    simp
  obtain ⟨b, hb⟩ := hvExt_ortho.exists_orthonormalBasis_extension_of_card_eq hfinrank
  let U : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i l => (b l).ofLp i
  have hU_orth : Uᵀ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have h1 : ∑ x : Fin q, (b i).ofLp x * (b j).ofLp x = inner ℝ (b i) (b j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [h1, orthonormal_iff_ite.mp b.orthonormal i j]
  let σ : Fin (min k q) → ℝ := fun i =>
    if h : i.1 < r then Real.sqrt (eigs (eS ⟨i.1, h⟩).1) else 0
  have hσ_nonneg : ∀ i, 0 ≤ σ i := by
    intro i
    dsimp only [σ]
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  have hAV : A * V = U * diagRect σ := by
    ext i j
    have hcol : (A * V) i j = (w (p j)).ofLp i := by
      simp only [w, B, V, Matrix.mul_apply, Matrix.of_apply]
    rw [hcol]
    by_cases hj : j.1 < r
    · have hjq : j.1 < q := lt_of_lt_of_le hj hr_le_q
      have hjm : j.1 < min k q := lt_of_lt_of_le hj hr_le_min
      have hpj : p j = (eS ⟨j.1, hj⟩).1 := by
        change pFun j = _
        simp [pFun, hj]
      have hpos : 0 < eigs (eS ⟨j.1, hj⟩).1 := (Finset.mem_filter.mp (eS ⟨j.1, hj⟩).2).2
      have hsq_ne : Real.sqrt (eigs (eS ⟨j.1, hj⟩).1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hw_eq : w (p j) = Real.sqrt (eigs (eS ⟨j.1, hj⟩).1) • b ⟨j.1, hjq⟩ := by
        rw [hpj]
        have hbj : b ⟨j.1, hjq⟩ = u (eS ⟨j.1, hj⟩) := by
          have := hb ⟨j.1, hjq⟩ hj
          simpa [vExt, hj] using this
        rw [hbj]
        simp only [u, smul_smul, mul_inv_cancel₀ hsq_ne, one_smul]
      rw [hw_eq]
      have hrhs : (U * diagRect σ) i j =
          Real.sqrt (eigs (eS ⟨j.1, hj⟩).1) * (b ⟨j.1, hjq⟩).ofLp i := by
        rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.1, hjq⟩]
        · simp only [U, diagRect, Matrix.of_apply, ↓reduceDIte, σ, dif_pos hj]
          exact mul_comm _ _
        · intro x _ hx
          have hne : x.1 ≠ j.1 := fun h => hx (Fin.ext h)
          simp [diagRect, hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hrhs]
      simp
    · have hpj_not : p j ∉ S := by
        change pFun j ∉ S
        simp only [pFun, dif_neg hj]
        exact Finset.mem_compl.mp (eSc ⟨j.1 - r, by omega⟩).2
      rw [hw_zero (p j) hpj_not]
      symm
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      simp only [diagRect, Matrix.of_apply]
      by_cases hxj : x.1 = j.1
      · rw [dif_pos hxj]
        have hxnot : ¬ x.1 < r := by omega
        simp [σ, hxnot]
      · simp [hxj]
  have hV' := mul_transpose_of_orth hV_orth
  refine ⟨U, V, σ, hU_orth, hV_orth, hσ_nonneg, ?_⟩
  calc A = A * (V * Vᵀ) := by rw [hV', Matrix.mul_one]
    _ = (A * V) * Vᵀ := by rw [Matrix.mul_assoc]
    _ = U * diagRect σ * Vᵀ := by rw [hAV]

end OMA.P_mo_494953_c3

section
open scoped Matrix.Norms.Elementwise

theorem OMA.solution : type_of% @OMA.S_mo_494953_c3.main := by
  intro k q Q A hQ
  refine ⟨OMA.P_mo_494953_c3.exists_svd A, ?_⟩
  intro U V σ hU hV hA
  obtain ⟨hnc_iff, hinv_iff⟩ := OMA.P_mo_494953_c3.nonconj_iff_and_invertible U V σ hU hV hA
  refine ⟨fun t => OMA.P_mo_494953_c3.frame_eq_frameClosed Q U V σ hU hV hA t,
    fun t u w => OMA.P_mo_494953_c3.flow_eq_ivpClosed U V σ hU hV hA t u w,
    fun w => OMA.P_mo_494953_c3.endpoint_eq_spectralApply U V σ hU hV hA w,
    hnc_iff, hinv_iff, ?_⟩
  intro hnc
  obtain ⟨hr, hl⟩ := OMA.P_mo_494953_c3.invEndpoint_left_right U V σ hU hV hA hnc
  refine ⟨hr, hl, ?_⟩
  intro u v w Z
  obtain ⟨hw_eq, hZ_jacobi, hZ0, hZ1, hZflow⟩ :=
    OMA.P_mo_494953_c3.bvpClosed_props U V σ hU hV hA hnc u v
  refine ⟨hw_eq, hZ_jacobi, hZ0, hZ1, hZflow,
    fun t => OMA.P_mo_494953_c3.tangent_prop _ (OMA.P_mo_494953_c3.orth_frame Q hQ A t) _, ?_⟩
  intro Y hY hY0 hY1
  apply sub_eq_zero.mp
  apply hnc_iff.mpr hnc
  · intro t
    change HasDerivAt (Y - Z) (OMA.S_mo_494953_c3.generator A ((Y - Z) t)) t
    rw [Pi.sub_apply, map_sub]
    exact (hY t).sub (hZ_jacobi t)
  · simp [Z, hY0, hZ0]
  · simp [Z, hY1, hZ1]

end
