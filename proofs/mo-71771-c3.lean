import OMAStatements.S_mo_71771_c3

/-! Proof of `OMA.S_mo_71771_c3.main`.
The general `GL(n, ℂ)/H` finite affine quotient argument is adapted from `mo-71771-c2`
and extended to `SL(n, ℂ)/H`. For `GL(2, ℂ)/S₃` and `SL(2, ℂ)/A₃`, we prove uniqueness of
faithful embeddings up to conjugation and construct explicit `ℂ`-algebra isomorphisms with
the binary cubic discriminant open variety and unit-discriminant hypersurface. -/

namespace OMA.P_mo_71771_c3

open OMA.S_mo_71771_c3
open scoped BigOperators
noncomputable section

/-! Part 0: General affine quotient lemmas for GL(n, ℂ) and SL(n, ℂ) -/

private lemma coordGL {n : ℕ} (i j : Fin n) : entryGL i j ∈ regularGL n :=
  Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)

private lemma invCoordGL {n : ℕ} (i j : Fin n) :
    (fun x : GLC n => entryGL i j x⁻¹) ∈ regularGL n :=
  Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)

private lemma coordSL {n : ℕ} (i j : Fin n) : entrySL i j ∈ regularSL n :=
  Algebra.subset_adjoin ⟨(i, j), rfl⟩

private lemma rightTranslateGL {n : ℕ} (a : GLC n) (f : GLC n → ℂ) (hf : f ∈ regularGL n) :
    (fun x => f (x * a)) ∈ regularGL n := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · have e : (fun x : GLC n => entryGL i j (x * a)) =
          ∑ k, entryGL i k * algebraMap ℂ (GLC n → ℂ) (entryGL k j a) := by
        funext x
        rw [Finset.sum_apply]
        rfl
      rw [e]
      exact Subalgebra.sum_mem _ fun k _ => mul_mem (coordGL i k) ((regularGL n).algebraMap_mem _)
    · have e : (fun x : GLC n => entryGL i j (x * a)⁻¹) =
          ∑ k, algebraMap ℂ (GLC n → ℂ) (entryGL i k a⁻¹) * (fun x => entryGL k j x⁻¹) := by
        funext x
        rw [mul_inv_rev, Finset.sum_apply]
        rfl
      rw [e]
      exact Subalgebra.sum_mem _ fun k _ =>
        mul_mem ((regularGL n).algebraMap_mem _) (invCoordGL k j)
  | algebraMap r => exact (regularGL n).algebraMap_mem r
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | mul _ _ _ _ hx hy => exact mul_mem hx hy

private lemma rightTranslateSL {n : ℕ} (a : SLC n) (f : SLC n → ℂ) (hf : f ∈ regularSL n) :
    (fun x => f (x * a)) ∈ regularSL n := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨⟨i, j⟩, rfl⟩
    have e : (fun x : SLC n => entrySL i j (x * a)) =
        ∑ k, entrySL i k * algebraMap ℂ (SLC n → ℂ) (entrySL k j a) := by
      funext x
      rw [Finset.sum_apply]
      rfl
    rw [e]
    exact Subalgebra.sum_mem _ fun k _ => mul_mem (coordSL i k) ((regularSL n).algebraMap_mem _)
  | algebraMap r => exact (regularSL n).algebraMap_mem r
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | mul _ _ _ _ hx hy => exact mul_mem hx hy

private def actionGL {n : ℕ} (H : Subgroup (GLC n)) : MulSemiringAction H (regularGL n) where
  smul h f := ⟨_, rightTranslateGL h.val f.val f.property⟩
  one_smul f := Subtype.ext (funext fun x => congrArg f.val (mul_one x))
  mul_smul g h f := Subtype.ext (funext fun x => congrArg f.val (mul_assoc x g.val h.val).symm)
  smul_zero _ := rfl
  smul_one _ := rfl
  smul_add _ _ _ := rfl
  smul_mul _ _ _ := rfl

private def actionSL {n : ℕ} (H : Subgroup (SLC n)) : MulSemiringAction H (regularSL n) where
  smul h f := ⟨_, rightTranslateSL h.val f.val f.property⟩
  one_smul f := Subtype.ext (funext fun x => congrArg f.val (mul_one x))
  mul_smul g h f := Subtype.ext (funext fun x => congrArg f.val (mul_assoc x g.val h.val).symm)
  smul_zero _ := rfl
  smul_one _ := rfl
  smul_add _ _ _ := rfl
  smul_mul _ _ _ := rfl

private lemma separateGL {n : ℕ} (H : Subgroup (GLC n)) [Finite H] (x y : GLC n)
    (he : ∀ f : invariantsGL H, f.val.val x = f.val.val y) :
    ∃ h : H, y = x * h.val := by
  classical
  let := Fintype.ofFinite H
  by_contra hn
  have diff (h : H) : ∃ i j, entryGL i j (x * h.val) ≠ entryGL i j y := by
    by_contra! hall
    exact hn ⟨h, Units.ext (Matrix.ext fun i j => (hall i j).symm)⟩
  choose i j hij using diff
  let f : GLC n → ℂ := ∏ h : H, (entryGL (i h) (j h) -
    algebraMap ℂ (GLC n → ℂ) (entryGL (i h) (j h) (x * h.val)))
  have hf : f ∈ regularGL n :=
    Subalgebra.prod_mem _ fun h _ => sub_mem (coordGL _ _) ((regularGL n).algebraMap_mem _)
  have fx (k : H) : f (x * k.val) = 0 := by
    unfold f
    rw [Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    exact sub_self _
  have fy : f y ≠ 0 := by
    unfold f
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun h _ => sub_ne_zero.mpr (hij h).symm
  let F : GLC n → ℂ := ∏ k : H, (fun z => 1 - f (z * k.val) / f y)
  have hF : F ∈ regularGL n := by
    apply Subalgebra.prod_mem
    intro k _
    simp only [div_eq_mul_inv]
    exact sub_mem (one_mem _) (mul_mem (rightTranslateGL k.val f hf)
      ((regularGL n).algebraMap_mem (f y)⁻¹))
  have fixed : (⟨F, hF⟩ : regularGL n) ∈ invariantsGL H := by
    intro z h
    change F (z * h.val) = F z
    unfold F
    rw [Finset.prod_apply, Finset.prod_apply]
    simp only [mul_assoc]
    exact Equiv.prod_comp (Equiv.mulLeft h) (fun k : H => 1 - f (z * k.val) / f y)
  have eq : F x = F y := he ⟨⟨F, hF⟩, fixed⟩
  have hx : F x = 1 := by simp [F, Finset.prod_apply, fx]
  have hy : F y = 0 := by
    unfold F
    rw [Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : H))
    simp [fy]
  exact one_ne_zero (hx.symm.trans (eq.trans hy))

private lemma separateSL {n : ℕ} (H : Subgroup (SLC n)) [Finite H] (x y : SLC n)
    (he : ∀ f : invariantsSL H, f.val.val x = f.val.val y) :
    ∃ h : H, y = x * h.val := by
  classical
  let := Fintype.ofFinite H
  by_contra hn
  have diff (h : H) : ∃ i j, entrySL i j (x * h.val) ≠ entrySL i j y := by
    by_contra! hall
    exact hn ⟨h, Subtype.ext (Matrix.ext fun i j => (hall i j).symm)⟩
  choose i j hij using diff
  let f : SLC n → ℂ := ∏ h : H, (entrySL (i h) (j h) -
    algebraMap ℂ (SLC n → ℂ) (entrySL (i h) (j h) (x * h.val)))
  have hf : f ∈ regularSL n :=
    Subalgebra.prod_mem _ fun h _ => sub_mem (coordSL _ _) ((regularSL n).algebraMap_mem _)
  have fx (k : H) : f (x * k.val) = 0 := by
    unfold f
    rw [Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    exact sub_self _
  have fy : f y ≠ 0 := by
    unfold f
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun h _ => sub_ne_zero.mpr (hij h).symm
  let F : SLC n → ℂ := ∏ k : H, (fun z => 1 - f (z * k.val) / f y)
  have hF : F ∈ regularSL n := by
    apply Subalgebra.prod_mem
    intro k _
    simp only [div_eq_mul_inv]
    exact sub_mem (one_mem _) (mul_mem (rightTranslateSL k.val f hf)
      ((regularSL n).algebraMap_mem (f y)⁻¹))
  have fixed : (⟨F, hF⟩ : regularSL n) ∈ invariantsSL H := by
    intro z h
    change F (z * h.val) = F z
    unfold F
    rw [Finset.prod_apply, Finset.prod_apply]
    simp only [mul_assoc]
    exact Equiv.prod_comp (Equiv.mulLeft h) (fun k : H => 1 - f (z * k.val) / f y)
  have eq : F x = F y := he ⟨⟨F, hF⟩, fixed⟩
  have hx : F x = 1 := by simp [F, Finset.prod_apply, fx]
  have hy : F y = 0 := by
    unfold F
    rw [Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : H))
    simp [fy]
  exact one_ne_zero (hx.symm.trans (eq.trans hy))

private lemma finiteQuotient {B : Type} [CommRing B] [Algebra ℂ B]
    (A : Subalgebra ℂ B) [Algebra.FiniteType ℂ B] [Algebra.IsIntegral A B] :
    Algebra.FiniteType ℂ A ∧ Module.Finite A B ∧
    Function.Surjective (PrimeSpectrum.comap (algebraMap A B)) := by
  have : Algebra.FiniteType A B :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ A B
  have fin := Algebra.IsIntegral.finite (R := A) (A := B)
  have inj : Function.Injective (algebraMap A B) := Subtype.val_injective
  have faithful : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr inj
  refine ⟨?_, fin, Algebra.IsIntegral.comap_surjective A B⟩
  have ft : Algebra.FiniteType ℂ B := inferInstance
  exact ⟨fg_of_fg_of_fg ℂ A B ft.out fin.1 inj⟩

private lemma generalGL (n : ℕ) (H : Subgroup (GLC n)) [Finite H] :
    Algebra.FiniteType ℂ (invariantsGL H) ∧
    Module.Finite (invariantsGL H) (regularGL n) ∧
    Function.Surjective (PrimeSpectrum.comap (algebraMap (invariantsGL H) (regularGL n))) ∧
    ∀ x y : GLC n, (∀ f : invariantsGL H, f.val.val x = f.val.val y) ↔
      ∃ h : H, y = x * h.val := by
  let := actionGL H
  let : Algebra.IsInvariant (invariantsGL H) (regularGL n) H :=
    ⟨fun f hf => ⟨⟨f, fun x h => congrArg (fun u : regularGL n => u.val x) (hf h)⟩, rfl⟩⟩
  have := Algebra.IsInvariant.isIntegral (invariantsGL H) (regularGL n) H
  have : Algebra.FiniteType ℂ (regularGL n) :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).union (Set.finite_range _))
  obtain ⟨ft, fin, surj⟩ := finiteQuotient (invariantsGL H)
  refine ⟨ft, fin, surj, fun x y => ⟨separateGL H x y, ?_⟩⟩
  rintro ⟨h, rfl⟩ f
  exact (f.property x h).symm

private lemma generalSL (n : ℕ) (H : Subgroup (SLC n)) [Finite H] :
    Algebra.FiniteType ℂ (invariantsSL H) ∧
    Module.Finite (invariantsSL H) (regularSL n) ∧
    Function.Surjective (PrimeSpectrum.comap (algebraMap (invariantsSL H) (regularSL n))) ∧
    ∀ x y : SLC n, (∀ f : invariantsSL H, f.val.val x = f.val.val y) ↔
      ∃ h : H, y = x * h.val := by
  let := actionSL H
  let : Algebra.IsInvariant (invariantsSL H) (regularSL n) H :=
    ⟨fun f hf => ⟨⟨f, fun x h => congrArg (fun u : regularSL n => u.val x) (hf h)⟩, rfl⟩⟩
  have := Algebra.IsInvariant.isIntegral (invariantsSL H) (regularSL n) H
  have : Algebra.FiniteType ℂ (regularSL n) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  obtain ⟨ft, fin, surj⟩ := finiteQuotient (invariantsSL H)
  refine ⟨ft, fin, surj, fun x y => ⟨separateSL H x y, ?_⟩⟩
  rintro ⟨h, rfl⟩ f
  exact (f.property x h).symm

/-! Part 1: Primitive cube root of unity and 2×2 matrix helpers -/

private def ω : ℂ := (-1 / 2 : ℂ) + ((Real.sqrt 3 : ℝ) / 2 : ℂ) * Complex.I

private lemma hω_sq : ω ^ 2 + ω + 1 = 0 := by
  unfold ω
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hs, hi]
  ring

private lemma hω_cube : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω_sq

private lemma hω_im : ω.im = Real.sqrt 3 / 2 := by
  unfold ω
  simp

private lemma hω_ne_one : ω ≠ 1 := by
  intro h
  have h1 : ω.im = (1 : ℂ).im := congrArg Complex.im h
  rw [hω_im] at h1
  simp at h1

private lemma hω_sq_ne_one : ω ^ 2 ≠ 1 := by
  intro h
  have h1 : ω = -2 := by linear_combination hω_sq - h
  have him : ω.im = (-2 : ℂ).im := congrArg Complex.im h1
  rw [hω_im] at him
  simp at him

private lemma hω_ne_sq : ω ≠ ω ^ 2 := by
  intro h
  apply hω_ne_one
  have : ω * (ω - 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp this with h0 | h1
  · exfalso
    have : (0 : ℂ) ^ 3 = 1 := by rw [← h0, hω_cube]
    norm_num at this
  · exact sub_eq_zero.mp h1

private lemma hω_ne_zero : ω ≠ 0 := by
  intro h
  have : (0 : ℂ) ^ 3 = 1 := by rw [← h, hω_cube]
  norm_num at this

private def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

private lemma mat2_00 (a b c d : ℂ) : mat2 a b c d 0 0 = a := rfl
private lemma mat2_01 (a b c d : ℂ) : mat2 a b c d 0 1 = b := rfl
private lemma mat2_10 (a b c d : ℂ) : mat2 a b c d 1 0 = c := rfl
private lemma mat2_11 (a b c d : ℂ) : mat2 a b c d 1 1 = d := rfl

private lemma mat2_eq_self (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = mat2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_mul (a b c d e f g h : ℂ) :
    mat2 a b c d * mat2 e f g h =
      mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_one : (1 : Matrix (Fin 2) (Fin 2) ℂ) = mat2 1 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_det (a b c d : ℂ) : (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]
  rfl

private lemma mat2_cayley (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M * M - (M 0 0 + M 1 1) • M + M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

private def mkGL2 (a b c d : ℂ) (h : a * d - b * c ≠ 0) : GLC 2 where
  val := mat2 a b c d
  inv := mat2 (d / (a * d - b * c)) (-b / (a * d - b * c))
              (-c / (a * d - b * c)) (a / (a * d - b * c))
  val_inv := by
    rw [mat2_mul, mat2_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [mat2, Matrix.of_apply]
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
        show a * d + b * -c = a * d - b * c by ring, div_self h]
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
        show a * -b + b * a = 0 by ring, zero_div]
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
        show c * d + d * -c = 0 by ring, zero_div]
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
        show c * -b + d * a = a * d - b * c by ring, div_self h]
  inv_val := by
    rw [mat2_mul, mat2_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [mat2, Matrix.of_apply]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        show d * a + -b * c = a * d - b * c by ring, div_self h]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        show d * b + -b * d = 0 by ring, zero_div]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        show -c * a + a * c = 0 by ring, zero_div]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        show -c * b + a * d = a * d - b * c by ring, div_self h]

private def mkSL2 (a b c d : ℂ) (h : a * d - b * c = 1) : SLC 2 :=
  ⟨mat2 a b c d, by rw [mat2_det, h]⟩

private lemma gl2_inv_entries (g : GLC 2) :
    let a := entryGL 0 0 g
    let b := entryGL 0 1 g
    let c := entryGL 1 0 g
    let d := entryGL 1 1 g
    let Δ := a * d - b * c
    entryGL 0 0 g⁻¹ = d * Δ⁻¹ ∧
    entryGL 0 1 g⁻¹ = -b * Δ⁻¹ ∧
    entryGL 1 0 g⁻¹ = -c * Δ⁻¹ ∧
    entryGL 1 1 g⁻¹ = a * Δ⁻¹ ∧
    Δ ≠ 0 := by
  have hdet : g.val.det ≠ 0 := by
    intro h0
    have h1 : g.val.det * g.inv.det = 1 := by
      rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hΔ : entryGL 0 0 g * entryGL 1 1 g - entryGL 0 1 g * entryGL 1 0 g ≠ 0 := by
    simpa [Matrix.det_fin_two, entryGL] using hdet
  have hinv_val : (g⁻¹).val =
      mat2 (entryGL 1 1 g / (entryGL 0 0 g * entryGL 1 1 g - entryGL 0 1 g * entryGL 1 0 g))
           (-entryGL 0 1 g / (entryGL 0 0 g * entryGL 1 1 g - entryGL 0 1 g * entryGL 1 0 g))
           (-entryGL 1 0 g / (entryGL 0 0 g * entryGL 1 1 g - entryGL 0 1 g * entryGL 1 0 g))
           (entryGL 0 0 g / (entryGL 0 0 g * entryGL 1 1 g - entryGL 0 1 g * entryGL 1 0 g)) := by
    have : g = mkGL2 (entryGL 0 0 g) (entryGL 0 1 g) (entryGL 1 0 g) (entryGL 1 1 g) hΔ := by
      apply Units.ext
      exact mat2_eq_self g.val
    conv_lhs => rw [this]
    rfl
  refine ⟨?_, ?_, ?_, ?_, hΔ⟩ <;>
    simp only [entryGL, hinv_val, mat2_00, mat2_01, mat2_10, mat2_11, div_eq_mul_inv]

/-! Part 2: Standard embeddings of S₃ in GL(2, ℂ) and A₃ in SL(2, ℂ), and non-embedding of S₃ in SL(2, ℂ) -/

private def permR : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

private def permT : Equiv.Perm (Fin 3) :=
  Equiv.swap 1 2

private lemma perm_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = permR ∨ σ = permR ^ 2 ∨ σ = permT ∨ σ = permR * permT ∨ σ = permR ^ 2 * permT := by
  revert σ; decide

private lemma permR_cube : permR ^ 3 = 1 := by decide
private lemma permR_ne_one : permR ≠ 1 := by decide
private lemma permT_sq : permT ^ 2 = 1 := by decide
private lemma permT_conj_R : permT * permR * permT = permR ^ 2 := by decide

private def σ0 : GLC 2 :=
  mkGL2 ω 0 0 (ω ^ 2) (by
    have : ω * ω ^ 2 - 0 * 0 = 1 := by linear_combination hω_cube
    rw [this]; exact one_ne_zero)

private def τ0 : GLC 2 :=
  mkGL2 0 1 1 0 (by norm_num)

private def σ0SL : SLC 2 :=
  mkSL2 ω 0 0 (ω ^ 2) (by linear_combination hω_cube)

private def ρStdFun (σ : Equiv.Perm (Fin 3)) : GLC 2 :=
  match σ 0, σ 1 with
  | 0, 1 => 1
  | 1, 2 => σ0
  | 2, 0 => σ0 ^ 2
  | 0, 2 => τ0
  | 1, 0 => σ0 * τ0
  | _, _ => σ0 ^ 2 * τ0

private lemma σ0_val : σ0.val = mat2 ω 0 0 (ω ^ 2) := rfl
private lemma τ0_val : τ0.val = mat2 0 1 1 0 := rfl

private lemma σ0_cube : σ0 ^ 3 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, σ0_val, pow_succ, pow_succ, pow_one]
  rw [mat2_mul, mat2_mul, mat2_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [mat2, Matrix.of_apply]
  · linear_combination hω_cube
  · ring
  · ring
  · linear_combination (ω ^ 3 + 1) * hω_cube

private lemma τ0_sq : τ0 ^ 2 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, τ0_val, sq]
  rw [mat2_mul, mat2_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma τ0_mul_σ0 : τ0 * σ0 = σ0 ^ 2 * τ0 := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, σ0_val, τ0_val,
    sq (mat2 ω 0 0 (ω ^ 2))]
  rw [mat2_mul, mat2_mul, mat2_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [mat2, Matrix.of_apply]
  · ring
  · ring
  · linear_combination -ω * hω_cube
  · ring

private lemma ρStdFun_1 : ρStdFun 1 = 1 := rfl
private lemma ρStdFun_R : ρStdFun permR = σ0 := rfl
private lemma ρStdFun_R2 : ρStdFun (permR ^ 2) = σ0 ^ 2 := rfl
private lemma ρStdFun_T : ρStdFun permT = τ0 := rfl
private lemma ρStdFun_RT : ρStdFun (permR * permT) = σ0 * τ0 := rfl
private lemma ρStdFun_R2T : ρStdFun (permR ^ 2 * permT) = σ0 ^ 2 * τ0 := rfl

private lemma σ0_pow_four : σ0 ^ 4 = σ0 := by
  calc σ0 ^ 4 = σ0 ^ 3 * σ0 := by rw [pow_succ]
    _ = 1 * σ0 := by rw [σ0_cube]
    _ = σ0 := one_mul _

private lemma τ0_mul_σ0_sq : τ0 * σ0 ^ 2 = σ0 * τ0 := by
  calc τ0 * σ0 ^ 2 = (τ0 * σ0) * σ0 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = (σ0 ^ 2 * τ0) * σ0 := by rw [τ0_mul_σ0]
    _ = σ0 ^ 2 * (τ0 * σ0) := by rw [mul_assoc]
    _ = σ0 ^ 2 * (σ0 ^ 2 * τ0) := by rw [τ0_mul_σ0]
    _ = σ0 ^ 4 * τ0 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = σ0 * τ0 := by rw [σ0_pow_four]

private lemma τ0_mul_τ0 : τ0 * τ0 = 1 := by
  simpa [sq] using τ0_sq

private def ρStd : Equiv.Perm (Fin 3) →* GLC 2 where
  toFun := ρStdFun
  map_one' := rfl
  map_mul' x y := by
    rcases perm_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases perm_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;>
    change ρStdFun _ = ρStdFun _ * ρStdFun _
    all_goals
      try (rw [one_mul, ρStdFun_1, one_mul])
      try (rw [mul_one, ρStdFun_1, mul_one])
      try rfl
    all_goals
      first
      | (have h : permR * permR = permR ^ 2 := by decide
         rw [h, ρStdFun_R2, ρStdFun_R, sq])
      | (have h : permR * permR ^ 2 = 1 := by decide
         rw [h, ρStdFun_1, ρStdFun_R, ρStdFun_R2]
         calc (1 : GLC 2) = σ0 ^ 3 := σ0_cube.symm
           _ = σ0 * σ0 ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc])
      | (have h : permR * (permR * permT) = permR ^ 2 * permT := by decide
         rw [h, ρStdFun_R2T, ρStdFun_R, ρStdFun_RT]; simp only [pow_succ, pow_zero, one_mul, mul_assoc])
      | (have h : permR * (permR ^ 2 * permT) = permT := by decide
         rw [h, ρStdFun_T, ρStdFun_R, ρStdFun_R2T]
         calc τ0 = 1 * τ0 := (one_mul _).symm
           _ = σ0 ^ 3 * τ0 := by rw [σ0_cube]
           _ = σ0 * (σ0 ^ 2 * τ0) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc])
      | (have h : permR ^ 2 * permR = 1 := by decide
         rw [h, ρStdFun_1, ρStdFun_R2, ρStdFun_R]
         calc (1 : GLC 2) = σ0 ^ 3 := σ0_cube.symm
           _ = σ0 ^ 2 * σ0 := by rw [pow_succ])
      | (have h : permR ^ 2 * permR ^ 2 = permR := by decide
         rw [h, ρStdFun_R, ρStdFun_R2]
         calc σ0 = σ0 ^ 4 := σ0_pow_four.symm
           _ = σ0 ^ 2 * σ0 ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc])
      | (have h : permR ^ 2 * (permR * permT) = permT := by decide
         rw [h, ρStdFun_T, ρStdFun_R2, ρStdFun_RT]
         calc τ0 = σ0 ^ 3 * τ0 := by rw [σ0_cube, one_mul]
           _ = σ0 ^ 2 * (σ0 * τ0) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc])
      | (have h : permR ^ 2 * (permR ^ 2 * permT) = permR * permT := by decide
         rw [h, ρStdFun_RT, ρStdFun_R2, ρStdFun_R2T]
         calc σ0 * τ0 = σ0 ^ 4 * τ0 := by rw [σ0_pow_four]
           _ = σ0 ^ 2 * (σ0 ^ 2 * τ0) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc])
      | (have h : permT * permR = permR ^ 2 * permT := by decide
         rw [h, ρStdFun_R2T, ρStdFun_T, ρStdFun_R]; exact τ0_mul_σ0.symm)
      | (have h : permT * permR ^ 2 = permR * permT := by decide
         rw [h, ρStdFun_RT, ρStdFun_T, ρStdFun_R2]; exact τ0_mul_σ0_sq.symm)
      | (have h : permT * permT = 1 := by decide
         rw [h, ρStdFun_1, ρStdFun_T]; exact τ0_mul_τ0.symm)
      | (have h : permT * (permR * permT) = permR ^ 2 := by decide
         rw [h, ρStdFun_R2, ρStdFun_T, ρStdFun_RT]
         calc σ0 ^ 2 = σ0 ^ 2 * 1 := (mul_one _).symm
           _ = σ0 ^ 2 * (τ0 * τ0) := by rw [τ0_mul_τ0]
           _ = (σ0 ^ 2 * τ0) * τ0 := by rw [mul_assoc]
           _ = (τ0 * σ0) * τ0 := by rw [τ0_mul_σ0]
           _ = τ0 * (σ0 * τ0) := by rw [mul_assoc])
      | (have h : permT * (permR ^ 2 * permT) = permR := by decide
         rw [h, ρStdFun_R, ρStdFun_T, ρStdFun_R2T]
         calc σ0 = σ0 * (τ0 * τ0) := by rw [τ0_mul_τ0, mul_one]
           _ = (σ0 * τ0) * τ0 := by rw [mul_assoc]
           _ = (τ0 * σ0 ^ 2) * τ0 := by rw [τ0_mul_σ0_sq]
           _ = τ0 * (σ0 ^ 2 * τ0) := by rw [mul_assoc])
      | (have h : permR * permT * permR = permT := by decide
         rw [h, ρStdFun_T, ρStdFun_RT, ρStdFun_R]
         calc τ0 = σ0 ^ 3 * τ0 := by rw [σ0_cube, one_mul]
           _ = σ0 * (σ0 ^ 2 * τ0) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
           _ = σ0 * (τ0 * σ0) := by rw [τ0_mul_σ0]
           _ = σ0 * τ0 * σ0 := by rw [mul_assoc])
      | (have h : permR * permT * permR ^ 2 = permR ^ 2 * permT := by decide
         rw [h, ρStdFun_R2T, ρStdFun_RT, ρStdFun_R2]
         calc σ0 ^ 2 * τ0 = σ0 * (σ0 * τ0) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
           _ = σ0 * (τ0 * σ0 ^ 2) := by rw [τ0_mul_σ0_sq]
           _ = σ0 * τ0 * σ0 ^ 2 := by rw [mul_assoc])
      | (have h : permR * permT * permT = permR := by decide
         rw [h, ρStdFun_R, ρStdFun_RT, ρStdFun_T]
         rw [mul_assoc, τ0_mul_τ0, mul_one])
      | (have h : permR * permT * (permR * permT) = 1 := by decide
         rw [h, ρStdFun_1, ρStdFun_RT]
         calc (1 : GLC 2) = σ0 ^ 3 * (τ0 * τ0) := by rw [σ0_cube, τ0_mul_τ0, mul_one]
           _ = σ0 * (σ0 ^ 2 * τ0) * τ0 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
           _ = σ0 * (τ0 * σ0) * τ0 := by rw [τ0_mul_σ0]
           _ = σ0 * τ0 * (σ0 * τ0) := by simp only [mul_assoc])
      | (have h : permR * permT * (permR ^ 2 * permT) = permR ^ 2 := by decide
         rw [h, ρStdFun_R2, ρStdFun_RT, ρStdFun_R2T]
         calc σ0 ^ 2 = σ0 ^ 2 * (τ0 * τ0) := by rw [τ0_mul_τ0, mul_one]
           _ = σ0 * (σ0 * τ0) * τ0 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
           _ = σ0 * (τ0 * σ0 ^ 2) * τ0 := by rw [τ0_mul_σ0_sq]
           _ = σ0 * τ0 * (σ0 ^ 2 * τ0) := by simp only [mul_assoc])
      | (have h : permR ^ 2 * permT * permR = permR * permT := by decide
         rw [h, ρStdFun_RT, ρStdFun_R2T, ρStdFun_R]
         calc σ0 * τ0 = σ0 ^ 4 * τ0 := by rw [σ0_pow_four]
           _ = σ0 ^ 2 * (σ0 ^ 2 * τ0) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
           _ = σ0 ^ 2 * (τ0 * σ0) := by rw [τ0_mul_σ0]
           _ = σ0 ^ 2 * τ0 * σ0 := by rw [mul_assoc])
      | (have h : permR ^ 2 * permT * permR ^ 2 = permT := by decide
         rw [h, ρStdFun_T, ρStdFun_R2T, ρStdFun_R2]
         calc τ0 = σ0 ^ 3 * τ0 := by rw [σ0_cube, one_mul]
           _ = σ0 ^ 2 * (σ0 * τ0) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
           _ = σ0 ^ 2 * (τ0 * σ0 ^ 2) := by rw [τ0_mul_σ0_sq]
           _ = σ0 ^ 2 * τ0 * σ0 ^ 2 := by rw [mul_assoc])
      | (have h : permR ^ 2 * permT * permT = permR ^ 2 := by decide
         rw [h, ρStdFun_R2, ρStdFun_R2T, ρStdFun_T]
         rw [mul_assoc, τ0_mul_τ0, mul_one])
      | (have h : permR ^ 2 * permT * (permR * permT) = permR := by decide
         rw [h, ρStdFun_R, ρStdFun_R2T, ρStdFun_RT]
         calc σ0 = σ0 ^ 4 * (τ0 * τ0) := by rw [σ0_pow_four, τ0_mul_τ0, mul_one]
           _ = σ0 ^ 2 * (σ0 ^ 2 * τ0) * τ0 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
           _ = σ0 ^ 2 * (τ0 * σ0) * τ0 := by rw [τ0_mul_σ0]
           _ = σ0 ^ 2 * τ0 * (σ0 * τ0) := by simp only [mul_assoc])
      | (have h : permR ^ 2 * permT * (permR ^ 2 * permT) = 1 := by decide
         rw [h, ρStdFun_1, ρStdFun_R2T]
         calc (1 : GLC 2) = σ0 ^ 3 * (τ0 * τ0) := by rw [σ0_cube, τ0_mul_τ0, mul_one]
           _ = σ0 ^ 2 * (σ0 * τ0) * τ0 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
           _ = σ0 ^ 2 * (τ0 * σ0 ^ 2) * τ0 := by rw [τ0_mul_σ0_sq]
           _ = σ0 ^ 2 * τ0 * (σ0 ^ 2 * τ0) := by simp only [mul_assoc])

private lemma σ0_sq_val : (σ0 ^ 2).val = mat2 (ω ^ 2) 0 0 ω := by
  rw [Units.val_pow_eq_pow_val, σ0_val, sq, mat2_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [mat2, Matrix.of_apply]
  · ring
  · ring
  · ring
  · linear_combination ω * hω_cube

private lemma σ0_τ0_val : (σ0 * τ0).val = mat2 0 ω (ω ^ 2) 0 := by
  simp only [Units.val_mul, σ0_val, τ0_val]
  rw [mat2_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma σ0_sq_τ0_val : (σ0 ^ 2 * τ0).val = mat2 0 (ω ^ 2) ω 0 := by
  simp only [Units.val_mul, σ0_sq_val, τ0_val]
  rw [mat2_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma ρStd_injective : Function.Injective ρStd := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  rcases perm_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exfalso
    have h00 : (ρStd permR).val 0 0 = (1 : GLC 2).val 0 0 := congrArg (fun g => g.val 0 0) hσ
    change σ0.val 0 0 = 1 at h00
    rw [σ0_val, mat2_00] at h00
    exact hω_ne_one h00
  · exfalso
    have h00 : (ρStd (permR ^ 2)).val 0 0 = (1 : GLC 2).val 0 0 := congrArg (fun g => g.val 0 0) hσ
    change (σ0 ^ 2).val 0 0 = 1 at h00
    rw [σ0_sq_val, mat2_00] at h00
    exact hω_sq_ne_one h00
  · exfalso
    have h00 : (ρStd permT).val 0 0 = (1 : GLC 2).val 0 0 := congrArg (fun g => g.val 0 0) hσ
    change τ0.val 0 0 = 1 at h00
    rw [τ0_val, mat2_00] at h00
    exact zero_ne_one h00
  · exfalso
    have h00 : (ρStd (permR * permT)).val 0 0 = (1 : GLC 2).val 0 0 :=
      congrArg (fun g => g.val 0 0) hσ
    change (σ0 * τ0).val 0 0 = 1 at h00
    rw [σ0_τ0_val, mat2_00] at h00
    exact zero_ne_one h00
  · exfalso
    have h00 : (ρStd (permR ^ 2 * permT)).val 0 0 = (1 : GLC 2).val 0 0 :=
      congrArg (fun g => g.val 0 0) hσ
    change (σ0 ^ 2 * τ0).val 0 0 = 1 at h00
    rw [σ0_sq_τ0_val, mat2_00] at h00
    exact zero_ne_one h00

private lemma sign_permR : Equiv.Perm.sign permR = 1 := by
  unfold permR
  rw [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
  decide

private lemma sign_permT : Equiv.Perm.sign permT = -1 := by
  unfold permT
  exact Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)

private lemma alt3_cases (σ : alternatingGroup (Fin 3)) :
    σ.val = 1 ∨ σ.val = permR ∨ σ.val = permR ^ 2 := by
  have hmem : Equiv.Perm.sign σ.val = 1 := Equiv.Perm.mem_alternatingGroup.mp σ.property
  rcases perm_cases σ.val with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exfalso; rw [h, sign_permT] at hmem; exact (by decide : (-1 : ℤˣ) ≠ 1) hmem
  · exfalso; rw [h, map_mul, sign_permR, sign_permT, one_mul] at hmem
    exact (by decide : (-1 : ℤˣ) ≠ 1) hmem
  · exfalso; rw [h, map_mul, map_pow, sign_permR, one_pow, sign_permT, one_mul] at hmem
    exact (by decide : (-1 : ℤˣ) ≠ 1) hmem

private lemma permR_mem_alt3 : permR ∈ alternatingGroup (Fin 3) :=
  Equiv.Perm.mem_alternatingGroup.mpr sign_permR

private lemma ρStd_det_one (σ : alternatingGroup (Fin 3)) : (ρStd σ.val).val.det = 1 := by
  have hR : (ρStd permR).val.det = 1 := by
    rw [show ρStd permR = σ0 from rfl, σ0_val, mat2_det]
    linear_combination hω_cube
  rcases alt3_cases σ with h | h | h
  · rw [h, map_one, Units.val_one]; exact Matrix.det_one
  · rw [h]; exact hR
  · rw [h, map_pow, Units.val_pow_eq_pow_val, Matrix.det_pow, hR, one_pow]

private def ρStdSL : alternatingGroup (Fin 3) →* SLC 2 where
  toFun σ := ⟨(ρStd σ.val).val, ρStd_det_one σ⟩
  map_one' := by
    apply Subtype.ext
    change (ρStd (1 : Equiv.Perm (Fin 3))).val = (1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [map_one, Units.val_one]
  map_mul' x y := by
    apply Subtype.ext
    change (ρStd (x.val * y.val)).val = (ρStd x.val).val * (ρStd y.val).val
    rw [map_mul, Units.val_mul]

private lemma ρStdSL_injective : Function.Injective ρStdSL := by
  intro x y h
  apply Subtype.ext
  apply ρStd_injective
  apply Units.ext
  exact congrArg Subtype.val h

private lemma no_S3_in_SL2 : ¬ ∃ ρ : Equiv.Perm (Fin 3) →* SLC 2, Function.Injective ρ := by
  rintro ⟨ρ, hinj⟩
  have inv_eq : ∀ g : Equiv.Perm (Fin 3), g ^ 2 = 1 → g ≠ 1 → (ρ g).val = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro g hg2 hg1
    set A : Matrix (Fin 2) (Fin 2) ℂ := (ρ g).val
    have hA2 : A * A = 1 := by
      have : (ρ (g * g)).val = (1 : SLC 2).val := by
        rw [← sq, hg2, map_one]
      rw [map_mul] at this
      exact this
    have hAdet : A.det = 1 := (ρ g).property
    have hch := mat2_cayley A
    rw [hA2, hAdet, one_smul] at hch
    set t : ℂ := A 0 0 + A 1 1
    have h2 : (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = t • A := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) hch
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at hij ⊢
      linear_combination hij
    have ht0 : t ≠ 0 := by
      intro ht
      rw [ht, zero_smul] at h2
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h2
      simp at h00
    have hAscal : A = (2 / t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      calc A = t⁻¹ • (t • A) := by rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
        _ = t⁻¹ • ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rw [h2]
        _ = (2 / t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rw [smul_smul, ← div_eq_inv_mul]
    set c : ℂ := 2 / t
    have hc2 : c ^ 2 = 1 := by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hA2
      rw [hAscal] at h00
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
      linear_combination h00
    have hc : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hc2
    rcases hc with hc1 | hcm1
    · exfalso
      apply hg1
      apply hinj
      rw [map_one]
      apply Subtype.ext
      rw [hc1, one_smul] at hAscal
      exact hAscal
    · rw [hcm1, neg_one_smul] at hAscal
      exact hAscal
  have h1 : (ρ (Equiv.swap 0 1)).val = -(1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    inv_eq (Equiv.swap 0 1) (by decide) (by decide)
  have h2 : (ρ (Equiv.swap 0 2)).val = -(1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    inv_eq (Equiv.swap 0 2) (by decide) (by decide)
  have heq : Equiv.swap (0 : Fin 3) 1 = Equiv.swap 0 2 :=
    hinj (Subtype.ext (h1.trans h2.symm))
  revert heq; decide

/-! Part 3: Uniqueness of faithful embeddings up to conjugation -/

private lemma conj_S3_in_GL2 (ρ : Equiv.Perm (Fin 3) →* GLC 2) (hinj : Function.Injective ρ) :
    ∃ P : GLC 2, ∀ σ : Equiv.Perm (Fin 3), ρ σ = P * ρStd σ * P⁻¹ := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := (ρ permR).val
  set B : Matrix (Fin 2) (Fin 2) ℂ := (ρ permT).val
  have hA3 : A * A * A = 1 := by
    have : (ρ (permR ^ 3)).val = (1 : GLC 2).val := by rw [permR_cube, map_one]
    rw [map_pow, Units.val_pow_eq_pow_val, pow_succ, pow_succ, pow_one, Units.val_one] at this
    exact this
  have hAne1 : A ≠ 1 := by
    intro h
    exact permR_ne_one (hinj (by rw [map_one]; exact Units.ext h))
  have hB2 : B * B = 1 := by
    have : (ρ (permT ^ 2)).val = (1 : GLC 2).val := by rw [permT_sq, map_one]
    rw [map_pow, Units.val_pow_eq_pow_val, sq, Units.val_one] at this
    exact this
  have hBAB : B * A * B = A * A := by
    have : (ρ (permT * permR * permT)).val = (ρ (permR ^ 2)).val := by rw [permT_conj_R]
    rw [map_mul, map_mul, map_pow, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, sq] at this
    exact this
  have hAdet_ne : A.det ≠ 0 := by
    intro h0
    have : A.det * (ρ permR).inv.det = 1 := by
      rw [← Matrix.det_mul, (ρ permR).val_inv, Matrix.det_one]
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hBdet_sq : B.det * B.det = 1 := by
    rw [← Matrix.det_mul, hB2, Matrix.det_one]
  have hAdet : A.det = 1 := by
    have h1 : (B * A * B).det = (A * A).det := congrArg Matrix.det hBAB
    simp only [Matrix.det_mul] at h1
    have h2 : A.det = A.det * A.det := by
      calc A.det = (B.det * B.det) * A.det := by rw [hBdet_sq, one_mul]
        _ = B.det * A.det * B.det := by ring
        _ = A.det * A.det := h1
    have h3 : A.det * (A.det - 1) = 0 := by linear_combination -h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hAdet_ne)
  set t : ℂ := A 0 0 + A 1 1
  have hA2 : A * A = t • A - 1 := by
    have hch := mat2_cayley A
    rw [hAdet, one_smul] at hch
    exact eq_sub_of_add_eq (by
      calc A * A + 1 = (A * A - t • A + 1) + t • A := by abel
        _ = 0 + t • A := by rw [hch]
        _ = t • A := zero_add _)
  have ht : t = -1 := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = (t ^ 2 - 1) • A - t • 1 := by
      calc (1 : Matrix (Fin 2) (Fin 2) ℂ) = (A * A) * A := hA3.symm
        _ = (t • A - 1) * A := by rw [hA2]
        _ = t • (A * A) - A := by rw [sub_mul, smul_mul_assoc, one_mul]
        _ = t • (t • A - 1) - A := by rw [hA2]
        _ = (t ^ 2 - 1) • A - t • 1 := by
            ext i j; simp [sq]; ring
    by_contra htne
    have htp1 : t + 1 ≠ 0 := fun h => htne (eq_neg_of_add_eq_zero_left h)
    have hscal : (t - 1) • A = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) h1
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      have hmul : (t + 1) * ((t - 1) * A i j - (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) = 0 := by
        linear_combination -hij
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left htp1)
    have htm1 : t - 1 ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hscal
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hscal
      simp at h00
    have hA_eq : A = (t - 1)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      calc A = (t - 1)⁻¹ • ((t - 1) • A) := by rw [smul_smul, inv_mul_cancel₀ htm1, one_smul]
        _ = (t - 1)⁻¹ • 1 := by rw [hscal]
    have hAA : A * A = A := by
      calc A * A = B * A * B := hBAB.symm
        _ = B * ((t - 1)⁻¹ • 1) * B := by rw [hA_eq]
        _ = (t - 1)⁻¹ • (B * B) := by rw [mul_smul_comm, mul_one, smul_mul_assoc]
        _ = (t - 1)⁻¹ • 1 := by rw [hB2]
        _ = A := hA_eq.symm
    have hA1 : A = 1 := by
      calc A = A * (A * A) := by rw [hAA, hAA]
        _ = A * A * A := by rw [mul_assoc]
        _ = 1 := hA3
    exact hAne1 hA1
  have hA_quad : A * A + A + 1 = 0 := by
    rw [hA2, ht]
    ext i j; simp; ring
  -- Construct eigenvector v1 of A with eigenvalue ω from M = A - ω^2 • 1
  set M : Matrix (Fin 2) (Fin 2) ℂ := A - (ω ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hM_ne : M ≠ 0 := by
    intro h0
    have hAeq : A = (ω ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := sub_eq_zero.mp h0
    have hd : A.det = ω ^ 4 := by
      rw [hAeq, Matrix.det_smul, Matrix.det_one]
      simp [Fintype.card_fin]; ring
    rw [hAdet] at hd
    have hω1 : ω = 1 := by linear_combination -hd - ω * hω_cube
    exact hω_ne_one hω1
  have hAM : A * M = ω • M := by
    have h1 : (A - ω • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * M = 0 := by
      calc (A - ω • 1) * (A - (ω ^ 2) • 1)
          = A * A + A + 1 := by
              rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
                smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
              ext i j
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
              linear_combination -hω_sq * A i j + hω_cube * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
        _ = 0 := hA_quad
    exact sub_eq_zero.mp (by rw [← h1, sub_mul, smul_mul_assoc, one_mul])
  have hex_col : ∃ k : Fin 2, (M 0 k ≠ 0 ∨ M 1 k ≠ 0) := by
    by_contra! hall
    apply hM_ne
    ext i j
    fin_cases i
    · exact (hall j).1
    · exact (hall j).2
  obtain ⟨k, hk⟩ := hex_col
  set x1 : ℂ := M 0 k
  set y1 : ℂ := M 1 k
  have hAx1 : A 0 0 * x1 + A 0 1 * y1 = ω * x1 := by
    have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 k) hAM
    simpa [Matrix.mul_apply, Fin.sum_univ_two, x1, y1] using h
  have hAy1 : A 1 0 * x1 + A 1 1 * y1 = ω * y1 := by
    have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 1 k) hAM
    simpa [Matrix.mul_apply, Fin.sum_univ_two, x1, y1] using h
  set x2 : ℂ := B 0 0 * x1 + B 0 1 * y1
  set y2 : ℂ := B 1 0 * x1 + B 1 1 * y1
  have hP_AB : A * mat2 x1 x2 y1 y2 = mat2 x1 x2 y1 y2 * mat2 ω 0 0 (ω ^ 2) := by
    have hAB : A * B = B * (A * A) := by
      calc A * B = B * (B * A * B) := by rw [← mul_assoc, ← mul_assoc, hB2, one_mul]
        _ = B * (A * A) := by rw [hBAB]
    have hA2x1 : (A * A) 0 0 * x1 + (A * A) 0 1 * y1 = ω ^ 2 * x1 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination A 0 0 * hAx1 + A 0 1 * hAy1 + ω * hAx1
    have hA2y1 : (A * A) 1 0 * x1 + (A * A) 1 1 * y1 = ω ^ 2 * y1 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination A 1 0 * hAx1 + A 1 1 * hAy1 + ω * hAy1
    have hAx2 : A 0 0 * x2 + A 0 1 * y2 = ω ^ 2 * x2 := by
      have h00 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) hAB
      have h01 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 1) hAB
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 hA2x1 hA2y1
      linear_combination x1 * h00 + y1 * h01 + B 0 0 * hA2x1 + B 0 1 * hA2y1
    have hAy2 : A 1 0 * x2 + A 1 1 * y2 = ω ^ 2 * y2 := by
      have h10 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 1 0) hAB
      have h11 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 1 1) hAB
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h10 h11 hA2x1 hA2y1
      linear_combination x1 * h10 + y1 * h11 + B 1 0 * hA2x1 + B 1 1 * hA2y1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hAx1
    · linear_combination hAx2
    · linear_combination hAy1
    · linear_combination hAy2
  have hP_B : B * mat2 x1 x2 y1 y2 = mat2 x1 x2 y1 y2 * mat2 0 1 1 0 := by
    have hBx2 : B 0 0 * x2 + B 0 1 * y2 = x1 := by
      have h00 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 0) hB2
      have h01 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 1) hB2
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01
      linear_combination x1 * h00 + y1 * h01
    have hBy2 : B 1 0 * x2 + B 1 1 * y2 = y1 := by
      have h10 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 1 0) hB2
      have h11 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 1 1) hB2
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h10 h11
      linear_combination x1 * h10 + y1 * h11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]
    · rfl
    · exact hBx2
    · rfl
    · exact hBy2
  have hPdet : x1 * y2 - x2 * y1 ≠ 0 := by
    intro h0
    have hAx2 : A 0 0 * x2 + A 0 1 * y2 = ω ^ 2 * x2 := by
      have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 1) hP_AB
      simp only [mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, mul_zero, zero_add] at h
      linear_combination h
    have hAy2 : A 1 0 * x2 + A 1 1 * y2 = ω ^ 2 * y2 := by
      have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 1 1) hP_AB
      simp only [mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, mul_zero, zero_add] at h
      linear_combination h
    have hBx2 : B 0 0 * x2 + B 0 1 * y2 = x1 := by
      have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 1) hP_B
      simpa [mat2, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hBy2 : B 1 0 * x2 + B 1 1 * y2 = y1 := by
      have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 1 1) hP_B
      simpa [mat2, Matrix.mul_apply, Fin.sum_univ_two] using h
    have hx2y2_ne : x2 ≠ 0 ∨ y2 ≠ 0 := by
      by_contra! hboth
      rcases hboth with ⟨hx20, hy20⟩
      rw [hx20, hy20, mul_zero, mul_zero, add_zero] at hBx2 hBy2
      rcases hk with h1 | h1
      · exact h1 hBx2.symm
      · exact h1 hBy2.symm
    rcases hk with hx1 | hy1
    · have hy2_eq : y2 = (x2 / x1) * y1 := by
        field_simp [hx1]; linear_combination h0
      have hx2_ne : x2 ≠ 0 := by
        rcases hx2y2_ne with h | h
        · exact h
        · intro hx20; rw [hx20, zero_div, zero_mul] at hy2_eq; exact h hy2_eq
      have : ω ^ 2 * x2 = ω * x2 := by
        calc ω ^ 2 * x2 = A 0 0 * x2 + A 0 1 * y2 := hAx2.symm
          _ = (x2 / x1) * (A 0 0 * x1 + A 0 1 * y1) := by rw [hy2_eq]; field_simp [hx1]; try ring
          _ = (x2 / x1) * (ω * x1) := by rw [hAx1]
          _ = ω * x2 := by field_simp [hx1]
      exact hω_ne_sq (mul_right_cancel₀ hx2_ne this).symm
    · have hx2_eq : x2 = (y2 / y1) * x1 := by
        field_simp [hy1]; linear_combination -h0
      have hy2_ne : y2 ≠ 0 := by
        rcases hx2y2_ne with h | h
        · intro hy20; rw [hy20, zero_div, zero_mul] at hx2_eq; exact h hx2_eq
        · exact h
      have : ω ^ 2 * y2 = ω * y2 := by
        calc ω ^ 2 * y2 = A 1 0 * x2 + A 1 1 * y2 := hAy2.symm
          _ = (y2 / y1) * (A 1 0 * x1 + A 1 1 * y1) := by rw [hx2_eq]; field_simp [hy1]; try ring
          _ = (y2 / y1) * (ω * y1) := by rw [hAy1]
          _ = ω * y2 := by field_simp [hy1]
      exact hω_ne_sq (mul_right_cancel₀ hy2_ne this).symm
  let P : GLC 2 := mkGL2 x1 x2 y1 y2 hPdet
  have hPR : ρ permR = P * ρStd permR * P⁻¹ := by
    apply eq_mul_inv_of_mul_eq
    apply Units.ext
    exact hP_AB
  have hPT : ρ permT = P * ρStd permT * P⁻¹ := by
    apply eq_mul_inv_of_mul_eq
    apply Units.ext
    exact hP_B
  refine ⟨P, fun σ => ?_⟩
  rcases perm_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · exact hPR
  · simp only [sq, map_mul, hPR]; group
  · exact hPT
  · simp only [map_mul, hPR, hPT]; group
  · simp only [sq, map_mul, hPR, hPT]; group

private lemma conj_A3_in_SL2 (ρ : alternatingGroup (Fin 3) →* SLC 2)
    (hinj : Function.Injective ρ) :
    ∃ P : SLC 2, ∀ σ : alternatingGroup (Fin 3), ρ σ = P * ρStdSL σ * P⁻¹ := by
  let rAlt : alternatingGroup (Fin 3) := ⟨permR, permR_mem_alt3⟩
  set A : Matrix (Fin 2) (Fin 2) ℂ := (ρ rAlt).val
  have hr3 : rAlt ^ 3 = 1 := Subtype.ext permR_cube
  have hrne1 : rAlt ≠ 1 := fun h => permR_ne_one (congrArg Subtype.val h)
  have hA3 : A * A * A = 1 := by
    have : (ρ (rAlt ^ 3)).val = (1 : SLC 2).val := by rw [hr3, map_one]
    rw [map_pow, pow_succ, pow_succ, pow_one] at this
    exact this
  have hAne1 : A ≠ 1 := fun h => hrne1 (hinj (by rw [map_one]; exact Subtype.ext h))
  have hAdet : A.det = 1 := (ρ rAlt).property
  set t : ℂ := A 0 0 + A 1 1
  have hA2 : A * A = t • A - 1 := by
    have hch := mat2_cayley A
    rw [hAdet, one_smul] at hch
    exact eq_sub_of_add_eq (by
      calc A * A + 1 = (A * A - t • A + 1) + t • A := by abel
        _ = 0 + t • A := by rw [hch]
        _ = t • A := zero_add _)
  have ht : t = -1 := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = (t ^ 2 - 1) • A - t • 1 := by
      calc (1 : Matrix (Fin 2) (Fin 2) ℂ) = (A * A) * A := hA3.symm
        _ = (t • A - 1) * A := by rw [hA2]
        _ = t • (A * A) - A := by rw [sub_mul, smul_mul_assoc, one_mul]
        _ = t • (t • A - 1) - A := by rw [hA2]
        _ = (t ^ 2 - 1) • A - t • 1 := by ext i j; simp [sq]; ring
    by_contra htne
    have htp1 : t + 1 ≠ 0 := fun h => htne (eq_neg_of_add_eq_zero_left h)
    have hscal : (t - 1) • A = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) h1
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      have hmul : (t + 1) * ((t - 1) * A i j - (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) = 0 := by
        linear_combination -hij
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left htp1)
    have htm1 : t - 1 ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hscal
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hscal
      simp at h00
    set c : ℂ := (t - 1)⁻¹
    have hA_eq : A = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      calc A = c • ((t - 1) • A) := by rw [smul_smul, inv_mul_cancel₀ htm1, one_smul]
        _ = c • 1 := by rw [hscal]
    have hc2 : c ^ 2 = 1 := by
      have hd : A.det = c ^ 2 := by
        rw [hA_eq, Matrix.det_smul, Matrix.det_one]; simp [Fintype.card_fin]
      exact hd.symm.trans hAdet
    have hc3 : c ^ 3 = 1 := by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hA3
      rw [hA_eq] at h00
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
      linear_combination h00
    have hc1 : c = 1 := by linear_combination hc3 - c * hc2
    rw [hc1, one_smul] at hA_eq
    exact hAne1 hA_eq
  have hA_quad : A * A + A + 1 = 0 := by
    rw [hA2, ht]; ext i j; simp; ring
  -- Eigenvector 1 for ω from M1 = A - ω^2 • 1
  set M1 : Matrix (Fin 2) (Fin 2) ℂ := A - (ω ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hM1_ne : M1 ≠ 0 := by
    intro h0
    have hAeq : A = (ω ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := sub_eq_zero.mp h0
    have hd : A.det = ω ^ 4 := by
      rw [hAeq, Matrix.det_smul, Matrix.det_one]; simp [Fintype.card_fin]; ring
    rw [hAdet] at hd
    exact hω_ne_one (by linear_combination -hd - ω * hω_cube)
  have hAM1 : A * M1 = ω • M1 := by
    have h1 : (A - ω • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * M1 = 0 := by
      calc (A - ω • 1) * (A - (ω ^ 2) • 1)
          = A * A + A + 1 := by
              rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
                smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
              ext i j
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
              linear_combination -hω_sq * A i j + hω_cube * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
        _ = 0 := hA_quad
    exact sub_eq_zero.mp (by rw [← h1, sub_mul, smul_mul_assoc, one_mul])
  -- Eigenvector 2 for ω^2 from M2 = A - ω • 1
  set M2 : Matrix (Fin 2) (Fin 2) ℂ := A - ω • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hM2_ne : M2 ≠ 0 := by
    intro h0
    have hAeq : A = ω • (1 : Matrix (Fin 2) (Fin 2) ℂ) := sub_eq_zero.mp h0
    have hd : A.det = ω ^ 2 := by
      rw [hAeq, Matrix.det_smul, Matrix.det_one]; simp [Fintype.card_fin]
    rw [hAdet] at hd
    exact hω_sq_ne_one hd.symm
  have hAM2 : A * M2 = (ω ^ 2) • M2 := by
    have h1 : (A - (ω ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * M2 = 0 := by
      calc (A - (ω ^ 2) • 1) * (A - ω • 1)
          = A * A + A + 1 := by
              rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
                smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
              ext i j
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
              linear_combination -hω_sq * A i j + hω_cube * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
        _ = 0 := hA_quad
    exact sub_eq_zero.mp (by rw [← h1, sub_mul, smul_mul_assoc, one_mul])
  have hex1 : ∃ k : Fin 2, M1 0 k ≠ 0 ∨ M1 1 k ≠ 0 := by
    by_contra! hall; apply hM1_ne; ext i j; fin_cases i; exact (hall j).1; exact (hall j).2
  have hex2 : ∃ k : Fin 2, M2 0 k ≠ 0 ∨ M2 1 k ≠ 0 := by
    by_contra! hall; apply hM2_ne; ext i j; fin_cases i; exact (hall j).1; exact (hall j).2
  obtain ⟨k1, hk1⟩ := hex1
  obtain ⟨k2, hk2⟩ := hex2
  set x1 : ℂ := M1 0 k1
  set y1 : ℂ := M1 1 k1
  set x2 : ℂ := M2 0 k2
  set y2 : ℂ := M2 1 k2
  have hAx1 : A 0 0 * x1 + A 0 1 * y1 = ω * x1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, x1, y1] using
      congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 k1) hAM1
  have hAy1 : A 1 0 * x1 + A 1 1 * y1 = ω * y1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, x1, y1] using
      congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 1 k1) hAM1
  have hAx2 : A 0 0 * x2 + A 0 1 * y2 = ω ^ 2 * x2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, x2, y2] using
      congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 0 k2) hAM2
  have hAy2 : A 1 0 * x2 + A 1 1 * y2 = ω ^ 2 * y2 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, x2, y2] using
      congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ => N 1 k2) hAM2
  set δ : ℂ := x1 * y2 - x2 * y1
  have hδ : δ ≠ 0 := by
    intro h0
    change x1 * y2 - x2 * y1 = 0 at h0
    rcases hk1 with hx1 | hy1
    · have hy2_eq : y2 = (x2 / x1) * y1 := by field_simp [hx1]; linear_combination h0
      have hx2_ne : x2 ≠ 0 := by
        rcases hk2 with h | h
        · exact h
        · intro hx20; rw [hx20, zero_div, zero_mul] at hy2_eq; exact h hy2_eq
      have : ω ^ 2 * x2 = ω * x2 := by
        calc ω ^ 2 * x2 = A 0 0 * x2 + A 0 1 * y2 := hAx2.symm
          _ = (x2 / x1) * (A 0 0 * x1 + A 0 1 * y1) := by rw [hy2_eq]; field_simp [hx1]; try ring
          _ = (x2 / x1) * (ω * x1) := by rw [hAx1]
          _ = ω * x2 := by field_simp [hx1]
      exact hω_ne_sq (mul_right_cancel₀ hx2_ne this).symm
    · have hx2_eq : x2 = (y2 / y1) * x1 := by field_simp [hy1]; linear_combination -h0
      have hy2_ne : y2 ≠ 0 := by
        rcases hk2 with h | h
        · intro hy20; rw [hy20, zero_div, zero_mul] at hx2_eq; exact h hx2_eq
        · exact h
      have : ω ^ 2 * y2 = ω * y2 := by
        calc ω ^ 2 * y2 = A 1 0 * x2 + A 1 1 * y2 := hAy2.symm
          _ = (y2 / y1) * (A 1 0 * x1 + A 1 1 * y1) := by rw [hx2_eq]; field_simp [hy1]; try ring
          _ = (y2 / y1) * (ω * y1) := by rw [hAy1]
          _ = ω * y2 := by field_simp [hy1]
      exact hω_ne_sq (mul_right_cancel₀ hy2_ne this).symm
  let P : SLC 2 := mkSL2 x1 (x2 / δ) y1 (y2 / δ) (by
    field_simp [hδ]; ring)
  have hPR : ρ rAlt = P * ρStdSL rAlt * P⁻¹ := by
    apply eq_mul_inv_of_mul_eq
    apply Subtype.ext
    change A * mat2 x1 (x2 / δ) y1 (y2 / δ) = mat2 x1 (x2 / δ) y1 (y2 / δ) * mat2 ω 0 0 (ω ^ 2)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hAx1
    · field_simp [hδ]; linear_combination hAx2
    · linear_combination hAy1
    · field_simp [hδ]; linear_combination hAy2
  refine ⟨P, fun σ => ?_⟩
  rcases alt3_cases σ with h | h | h
  · have hσ : σ = 1 := Subtype.ext h
    rw [hσ]; simp
  · have hσ : σ = rAlt := Subtype.ext h
    rw [hσ]; exact hPR
  · have hσ : σ = rAlt ^ 2 := Subtype.ext h
    rw [hσ]; simp only [sq, map_mul, hPR]; group

/-! Part 4: Surjectivity of the binary cubic map onto {D = Δ^6} -/

private lemma exists_pow_eq_complex (w : ℂ) {n : ℕ} (hn : 0 < n) : ∃ z : ℂ, z ^ n = w := by
  let P : Polynomial ℂ := Polynomial.X ^ n - Polynomial.C w
  have hdeg : P.degree ≠ 0 := by
    have hd : P.degree = (n : WithBot ℕ) := by
      have hlt : (Polynomial.C w).degree < (Polynomial.X ^ n : Polynomial ℂ).degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hn)
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    rw [hd]
    exact_mod_cast hn.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P hdeg
  refine ⟨z, ?_⟩
  have hev : Polynomial.eval z P = 0 := hz
  simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hev
  exact sub_eq_zero.mp hev

private lemma exists_mat2_of_disc_of_A3_ne_zero (p0 p1 p2 p3 Δ : ℂ) (hΔ : Δ ≠ 0)
    (hD : (p0 * p3 - p1 * p2) ^ 2 - 4 * (p0 * p2 - p1 ^ 2) * (p1 * p3 - p2 ^ 2) = Δ ^ 6)
    (hA3 : (p0 + (p0 ^ 2 * p3 - 3 * p0 * p1 * p2 + 2 * p1 ^ 3) / Δ ^ 3) / 2 ≠ 0) :
    ∃ a b c d : ℂ,
      a * d - b * c = Δ ∧
      a ^ 3 + b ^ 3 = p0 ∧
      a ^ 2 * c + b ^ 2 * d = p1 ∧
      a * c ^ 2 + b * d ^ 2 = p2 ∧
      c ^ 3 + d ^ 3 = p3 := by
  set u : ℂ := Δ ^ 2
  have hu : u ≠ 0 := pow_ne_zero 2 hΔ
  have hΔ3 : Δ ^ 3 ≠ 0 := pow_ne_zero 3 hΔ
  set r0 : ℂ := (p0 * p2 - p1 ^ 2) / u
  set r1 : ℂ := (p0 * p3 - p1 * p2) / u
  set Q0 : ℂ := p0 ^ 2 * p3 - 3 * p0 * p1 * p2 + 2 * p1 ^ 3
  set Q1 : ℂ := p0 * p1 * p3 - 2 * p0 * p2 ^ 2 + p1 ^ 2 * p2
  set A3 : ℂ := (p0 + Q0 / Δ ^ 3) / 2
  set A2C : ℂ := (p1 + Q1 / Δ ^ 3) / 2
  set AD : ℂ := (r1 + Δ) / 2
  obtain ⟨a, ha3⟩ := exists_pow_eq_complex A3 (by norm_num : 0 < 3)
  have ha : a ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at ha3; exact hA3 ha3.symm
  let b : ℂ := r0 / a
  let c : ℂ := A2C / a ^ 2
  let d : ℂ := AD / a
  have hA3_eq : 2 * Δ ^ 3 * A3 = p0 * Δ ^ 3 + Q0 := by
    simp only [A3]; field_simp [hΔ3]
  have hA2C_eq : 2 * Δ ^ 3 * A2C = p1 * Δ ^ 3 + Q1 := by
    simp only [A2C]; field_simp [hΔ3]
  have hr0_eq : Δ ^ 2 * r0 = p0 * p2 - p1 ^ 2 := by
    simp only [r0, u]; field_simp [hΔ]
  have hAD_eq : 2 * Δ ^ 2 * AD = p0 * p3 - p1 * p2 + Δ ^ 3 := by
    simp only [AD, r1, u]; field_simp [hΔ]
  have h45 : (4 : ℂ) * Δ ^ 5 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 5 hΔ)
  have h46 : (4 : ℂ) * Δ ^ 6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 6 hΔ)
  have h169 : (16 : ℂ) * Δ ^ 9 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 9 hΔ)
  refine ⟨a, b, c, d, ?_, ?_, ?_, ?_, ?_⟩
  · -- a * d - b * c = Δ
    change a * (AD / a) - (r0 / a) * (A2C / a ^ 2) = Δ
    have hkey : AD * A3 - r0 * A2C = Δ * A3 := by
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ h45
      rw [mul_zero]
      have h1 : 4 * Δ ^ 5 * (AD * A3 - r0 * A2C - Δ * A3) =
          (2 * Δ ^ 2 * AD) * (2 * Δ ^ 3 * A3) - 2 * (Δ ^ 2 * r0) * (2 * Δ ^ 3 * A2C) -
            2 * Δ ^ 3 * (2 * Δ ^ 3 * A3) := by ring
      rw [h1, hAD_eq, hA3_eq, hr0_eq, hA2C_eq]
      simp only [Q0, Q1]
      linear_combination p0 * hD
    field_simp [ha]
    rw [ha3]
    linear_combination hkey
  · -- a ^ 3 + b ^ 3 = p0
    change a ^ 3 + (r0 / a) ^ 3 = p0
    have hkey : A3 ^ 2 + r0 ^ 3 = p0 * A3 := by
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ h46
      rw [mul_zero]
      have h1 : 4 * Δ ^ 6 * (A3 ^ 2 + r0 ^ 3 - p0 * A3) =
          (2 * Δ ^ 3 * A3) ^ 2 + 4 * (Δ ^ 2 * r0) ^ 3 - 2 * p0 * Δ ^ 3 * (2 * Δ ^ 3 * A3) := by ring
      rw [h1, hA3_eq, hr0_eq]
      simp only [Q0]
      linear_combination p0 ^ 2 * hD
    field_simp [ha]
    rw [show a ^ 6 = (a ^ 3) ^ 2 by ring, ha3]
    linear_combination hkey
  · -- a ^ 2 * c + b ^ 2 * d = p1
    change a ^ 2 * (A2C / a ^ 2) + (r0 / a) ^ 2 * (AD / a) = p1
    have hkey : A2C * A3 + r0 ^ 2 * AD = p1 * A3 := by
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ h46
      rw [mul_zero]
      have h1 : 4 * Δ ^ 6 * (A2C * A3 + r0 ^ 2 * AD - p1 * A3) =
          (2 * Δ ^ 3 * A2C) * (2 * Δ ^ 3 * A3) + 2 * (Δ ^ 2 * r0) ^ 2 * (2 * Δ ^ 2 * AD) -
            2 * p1 * Δ ^ 3 * (2 * Δ ^ 3 * A3) := by ring
      rw [h1, hA2C_eq, hA3_eq, hr0_eq, hAD_eq]
      simp only [Q0, Q1]
      linear_combination p0 * p1 * hD
    field_simp [ha]
    rw [ha3]
    linear_combination hkey
  · -- a * c ^ 2 + b * d ^ 2 = p2
    change a * (A2C / a ^ 2) ^ 2 + (r0 / a) * (AD / a) ^ 2 = p2
    have hkey : A2C ^ 2 + r0 * AD ^ 2 = p2 * A3 := by
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ h46
      rw [mul_zero]
      have h1 : 4 * Δ ^ 6 * (A2C ^ 2 + r0 * AD ^ 2 - p2 * A3) =
          (2 * Δ ^ 3 * A2C) ^ 2 + (Δ ^ 2 * r0) * (2 * Δ ^ 2 * AD) ^ 2 -
            2 * p2 * Δ ^ 3 * (2 * Δ ^ 3 * A3) := by ring
      rw [h1, hA2C_eq, hr0_eq, hAD_eq, hA3_eq]
      simp only [Q0, Q1]
      linear_combination p0 * p2 * hD
    field_simp [ha]
    rw [ha3]
    linear_combination hkey
  · -- c ^ 3 + d ^ 3 = p3
    change (A2C / a ^ 2) ^ 3 + (AD / a) ^ 3 = p3
    have hkey : A2C ^ 3 + A3 * AD ^ 3 = p3 * A3 ^ 2 := by
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ h169
      rw [mul_zero]
      have h1 : 16 * Δ ^ 9 * (A2C ^ 3 + A3 * AD ^ 3 - p3 * A3 ^ 2) =
          2 * (2 * Δ ^ 3 * A2C) ^ 3 + (2 * Δ ^ 3 * A3) * (2 * Δ ^ 2 * AD) ^ 3 -
            4 * p3 * Δ ^ 3 * (2 * Δ ^ 3 * A3) ^ 2 := by ring
      rw [h1, hA2C_eq, hA3_eq, hAD_eq]
      simp only [Q0, Q1]
      linear_combination (-Δ ^ 6 * p0 + 6 * Δ ^ 3 * p0 * p1 * p2 - 4 * Δ ^ 3 * p1 ^ 3 +
        p0 ^ 3 * p3 ^ 2 - 4 * p0 ^ 2 * p2 ^ 3 + 3 * p0 * p1 ^ 2 * p2 ^ 2) * hD
    field_simp [ha]
    rw [show a ^ 6 = (a ^ 3) ^ 2 by ring, ha3]
    linear_combination hkey

private lemma exists_mat2_of_disc (p0 p1 p2 p3 Δ : ℂ) (hΔ : Δ ≠ 0)
    (hD : (p0 * p3 - p1 * p2) ^ 2 - 4 * (p0 * p2 - p1 ^ 2) * (p1 * p3 - p2 ^ 2) = Δ ^ 6) :
    ∃ a b c d : ℂ,
      a * d - b * c = Δ ∧
      a ^ 3 + b ^ 3 = p0 ∧
      a ^ 2 * c + b ^ 2 * d = p1 ∧
      a * c ^ 2 + b * d ^ 2 = p2 ∧
      c ^ 3 + d ^ 3 = p3 := by
  set Q0 : ℂ := p0 ^ 2 * p3 - 3 * p0 * p1 * p2 + 2 * p1 ^ 3
  set Q3 : ℂ := -p0 * p3 ^ 2 + 3 * p1 * p2 * p3 - 2 * p2 ^ 3
  set A3 : ℂ := (p0 + Q0 / Δ ^ 3) / 2
  set B3 : ℂ := (p0 - Q0 / Δ ^ 3) / 2
  set C3 : ℂ := (p3 + Q3 / Δ ^ 3) / 2
  set D3 : ℂ := (p3 - Q3 / Δ ^ 3) / 2
  by_cases hA3 : A3 ≠ 0
  · exact exists_mat2_of_disc_of_A3_ne_zero p0 p1 p2 p3 Δ hΔ hD hA3
  · rw [not_ne_iff] at hA3
    have hΔ3 : Δ ^ 3 ≠ 0 := pow_ne_zero 3 hΔ
    set r1 : ℂ := (p0 * p3 - p1 * p2) / Δ ^ 2
    set AD : ℂ := (r1 + Δ) / 2
    set BC : ℂ := (r1 - Δ) / 2
    have h86 : (8 : ℂ) * Δ ^ 6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 6 hΔ)
    have hA3_eq : 2 * Δ ^ 3 * A3 = p0 * Δ ^ 3 + Q0 := by simp only [A3]; field_simp [hΔ3]
    have hB3_eq : 2 * Δ ^ 3 * B3 = p0 * Δ ^ 3 - Q0 := by simp only [B3]; field_simp [hΔ3]
    have hC3_eq : 2 * Δ ^ 3 * C3 = p3 * Δ ^ 3 + Q3 := by simp only [C3]; field_simp [hΔ3]
    have hD3_eq : 2 * Δ ^ 3 * D3 = p3 * Δ ^ 3 - Q3 := by simp only [D3]; field_simp [hΔ3]
    have hAD_eq : 2 * Δ ^ 2 * AD = p0 * p3 - p1 * p2 + Δ ^ 3 := by
      simp only [AD, r1]; field_simp [hΔ]
    have hBC_eq : 2 * Δ ^ 2 * BC = p0 * p3 - p1 * p2 - Δ ^ 3 := by
      simp only [BC, r1]; field_simp [hΔ]
    have hAD3 : AD ^ 3 = A3 * D3 := by
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ h86
      rw [mul_zero]
      have h1 : 8 * Δ ^ 6 * (AD ^ 3 - A3 * D3) =
          (2 * Δ ^ 2 * AD) ^ 3 - 2 * (2 * Δ ^ 3 * A3) * (2 * Δ ^ 3 * D3) := by ring
      rw [h1, hAD_eq, hA3_eq, hD3_eq]
      simp only [Q0, Q3]
      linear_combination (-Δ ^ 3 - p0 * p3 + 3 * p1 * p2) * hD
    have hBC3 : BC ^ 3 = B3 * C3 := by
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ h86
      rw [mul_zero]
      have h1 : 8 * Δ ^ 6 * (BC ^ 3 - B3 * C3) =
          (2 * Δ ^ 2 * BC) ^ 3 - 2 * (2 * Δ ^ 3 * B3) * (2 * Δ ^ 3 * C3) := by ring
      rw [h1, hBC_eq, hB3_eq, hC3_eq]
      simp only [Q0, Q3]
      linear_combination (Δ ^ 3 - p0 * p3 + 3 * p1 * p2) * hD
    have hC3 : C3 ≠ 0 := by
      intro hC30
      rw [hA3, zero_mul] at hAD3
      rw [hC30, mul_zero] at hBC3
      have hAD0 : AD = 0 := eq_zero_of_pow_eq_zero hAD3
      have hBC0 : BC = 0 := eq_zero_of_pow_eq_zero hBC3
      have hsub : AD - BC = Δ := by simp only [AD, BC]; ring
      have hΔ0 : Δ = 0 := by linear_combination -hsub + hAD0 - hBC0
      exact hΔ hΔ0
    have hD' : (p3 * p0 - p2 * p1) ^ 2 - 4 * (p3 * p1 - p2 ^ 2) * (p2 * p0 - p1 ^ 2) = (-Δ) ^ 6 := by
      linear_combination hD
    have hA3' : (p3 + (p3 ^ 2 * p0 - 3 * p3 * p2 * p1 + 2 * p2 ^ 3) / (-Δ) ^ 3) / 2 ≠ 0 := by
      have heq : (p3 + (p3 ^ 2 * p0 - 3 * p3 * p2 * p1 + 2 * p2 ^ 3) / (-Δ) ^ 3) / 2 = C3 := by
        simp only [C3, Q3]
        field_simp [hΔ, hΔ3]
        ring
      rw [heq]; exact hC3
    obtain ⟨c, d, a, b, hdet, hp3, hp2, hp1, hp0⟩ :=
      exists_mat2_of_disc_of_A3_ne_zero p3 p2 p1 p0 (-Δ) (neg_ne_zero.mpr hΔ) hD' hA3'
    refine ⟨a, b, c, d, ?_, hp0, ?_, ?_, hp3⟩
    · linear_combination -hdet
    · linear_combination hp1
    · linear_combination hp2

/-! Part 5: Explicit isomorphism for GL(2, ℂ)/S₃ (standard embedding) -/

private def ΔGL (g : GLC 2) : ℂ :=
  entryGL 0 0 g * entryGL 1 1 g - entryGL 0 1 g * entryGL 1 0 g

private lemma ΔGL_ne_zero (g : GLC 2) : ΔGL g ≠ 0 :=
  (gl2_inv_entries g).2.2.2.2

private def ΔGL_inv (g : GLC 2) : ℂ := (ΔGL g)⁻¹
private def uGL (g : GLC 2) : ℂ := (ΔGL g) ^ 2
private def uGL_inv (g : GLC 2) : ℂ := (ΔGL_inv g) ^ 2

private def x0GL (g : GLC 2) : ℂ := (entryGL 0 0 g ^ 3 + entryGL 0 1 g ^ 3) * uGL_inv g
private def x1GL (g : GLC 2) : ℂ :=
  (entryGL 0 0 g ^ 2 * entryGL 1 0 g + entryGL 0 1 g ^ 2 * entryGL 1 1 g) * uGL_inv g
private def x2GL (g : GLC 2) : ℂ :=
  (entryGL 0 0 g * entryGL 1 0 g ^ 2 + entryGL 0 1 g * entryGL 1 1 g ^ 2) * uGL_inv g
private def x3GL (g : GLC 2) : ℂ := (entryGL 1 0 g ^ 3 + entryGL 1 1 g ^ 3) * uGL_inv g

private lemma ΔGL_mem : ΔGL ∈ regularGL 2 :=
  sub_mem (mul_mem (coordGL 0 0) (coordGL 1 1)) (mul_mem (coordGL 0 1) (coordGL 1 0))

private lemma ΔGL_inv_mem : ΔGL_inv ∈ regularGL 2 := by
  have heq : ΔGL_inv = fun g : GLC 2 =>
      entryGL 0 0 g⁻¹ * entryGL 1 1 g⁻¹ - entryGL 0 1 g⁻¹ * entryGL 1 0 g⁻¹ := by
    funext g
    obtain ⟨h00, h01, h10, h11, hΔ⟩ := gl2_inv_entries g
    simp only [ΔGL_inv, ΔGL, h00, h01, h10, h11]
    field_simp [hΔ]
  rw [heq]
  exact sub_mem (mul_mem (invCoordGL 0 0) (invCoordGL 1 1))
    (mul_mem (invCoordGL 0 1) (invCoordGL 1 0))

private lemma uGL_mem : uGL ∈ regularGL 2 := pow_mem ΔGL_mem 2
private lemma uGL_inv_mem : uGL_inv ∈ regularGL 2 := pow_mem ΔGL_inv_mem 2

private lemma x0GL_mem : x0GL ∈ regularGL 2 :=
  mul_mem (add_mem (pow_mem (coordGL 0 0) 3) (pow_mem (coordGL 0 1) 3)) uGL_inv_mem

private lemma x1GL_mem : x1GL ∈ regularGL 2 :=
  mul_mem (add_mem (mul_mem (pow_mem (coordGL 0 0) 2) (coordGL 1 0))
    (mul_mem (pow_mem (coordGL 0 1) 2) (coordGL 1 1))) uGL_inv_mem

private lemma x2GL_mem : x2GL ∈ regularGL 2 :=
  mul_mem (add_mem (mul_mem (coordGL 0 0) (pow_mem (coordGL 1 0) 2))
    (mul_mem (coordGL 0 1) (pow_mem (coordGL 1 1) 2))) uGL_inv_mem

private lemma x3GL_mem : x3GL ∈ regularGL 2 :=
  mul_mem (add_mem (pow_mem (coordGL 1 0) 3) (pow_mem (coordGL 1 1) 3)) uGL_inv_mem

private lemma mul_σ0_entries (g : GLC 2) :
    entryGL 0 0 (g * σ0) = entryGL 0 0 g * ω ∧
    entryGL 0 1 (g * σ0) = entryGL 0 1 g * ω ^ 2 ∧
    entryGL 1 0 (g * σ0) = entryGL 1 0 g * ω ∧
    entryGL 1 1 (g * σ0) = entryGL 1 1 g * ω ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [entryGL, Units.val_mul, σ0_val, mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mul_τ0_entries (g : GLC 2) :
    entryGL 0 0 (g * τ0) = entryGL 0 1 g ∧
    entryGL 0 1 (g * τ0) = entryGL 0 0 g ∧
    entryGL 1 0 (g * τ0) = entryGL 1 1 g ∧
    entryGL 1 1 (g * τ0) = entryGL 1 0 g := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [entryGL, Units.val_mul, τ0_val, mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ΔGL_mul_σ0 (g : GLC 2) : ΔGL (g * σ0) = ΔGL g := by
  obtain ⟨h00, h01, h10, h11⟩ := mul_σ0_entries g
  simp only [ΔGL, h00, h01, h10, h11]
  linear_combination (entryGL 0 0 g * entryGL 1 1 g - entryGL 0 1 g * entryGL 1 0 g) * hω_cube

private lemma ΔGL_mul_τ0 (g : GLC 2) : ΔGL (g * τ0) = -ΔGL g := by
  obtain ⟨h00, h01, h10, h11⟩ := mul_τ0_entries g
  simp only [ΔGL, h00, h01, h10, h11]
  ring

private lemma inv_of_σ0_τ0 (f : GLC 2 → ℂ)
    (hσ : ∀ g, f (g * σ0) = f g) (hτ : ∀ g, f (g * τ0) = f g) :
    ∀ (g : GLC 2) (h : ρStd.range), f (g * h.val) = f g := by
  rintro g ⟨_, σ, rfl⟩
  change f (g * ρStd σ) = f g
  rcases perm_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · exact hσ g
  · change f (g * (σ0 ^ 2)) = f g
    rw [sq, ← mul_assoc, hσ, hσ]
  · exact hτ g
  · change f (g * (σ0 * τ0)) = f g
    rw [← mul_assoc, hτ, hσ]
  · change f (g * (σ0 ^ 2 * τ0)) = f g
    rw [← mul_assoc, hτ, sq, ← mul_assoc, hσ, hσ]

private lemma uGL_inv_fixed : ∀ (g : GLC 2) (h : ρStd.range), uGL (g * h.val) = uGL g :=
  inv_of_σ0_τ0 uGL
    (fun g => by simp [uGL, ΔGL_mul_σ0])
    (fun g => by simp [uGL, ΔGL_mul_τ0])

private lemma uGL_inv_inv_fixed : ∀ (g : GLC 2) (h : ρStd.range), uGL_inv (g * h.val) = uGL_inv g :=
  inv_of_σ0_τ0 uGL_inv
    (fun g => by simp [uGL_inv, ΔGL_inv, ΔGL_mul_σ0])
    (fun g => by simp [uGL_inv, ΔGL_inv, ΔGL_mul_τ0])

private lemma x0GL_fixed : ∀ (g : GLC 2) (h : ρStd.range), x0GL (g * h.val) = x0GL g :=
  inv_of_σ0_τ0 x0GL
    (fun g => by
      obtain ⟨h00, h01, _, _⟩ := mul_σ0_entries g
      simp only [x0GL, uGL_inv, ΔGL_inv, ΔGL_mul_σ0, h00, h01]
      have h6 : (ω ^ 2) ^ 3 = 1 := by linear_combination (ω ^ 3 + 1) * hω_cube
      linear_combination (entryGL 0 0 g ^ 3 * hω_cube + entryGL 0 1 g ^ 3 * h6) * (ΔGL g)⁻¹ ^ 2)
    (fun g => by
      obtain ⟨h00, h01, _, _⟩ := mul_τ0_entries g
      simp only [x0GL, uGL_inv, ΔGL_inv, ΔGL_mul_τ0, h00, h01, inv_neg, neg_sq]
      ring)

private lemma x1GL_fixed : ∀ (g : GLC 2) (h : ρStd.range), x1GL (g * h.val) = x1GL g :=
  inv_of_σ0_τ0 x1GL
    (fun g => by
      obtain ⟨h00, h01, h10, h11⟩ := mul_σ0_entries g
      simp only [x1GL, uGL_inv, ΔGL_inv, ΔGL_mul_σ0, h00, h01, h10, h11]
      have h6 : (ω ^ 2) ^ 3 = 1 := by linear_combination (ω ^ 3 + 1) * hω_cube
      linear_combination (entryGL 0 0 g ^ 2 * entryGL 1 0 g * hω_cube +
        entryGL 0 1 g ^ 2 * entryGL 1 1 g * h6) * (ΔGL g)⁻¹ ^ 2)
    (fun g => by
      obtain ⟨h00, h01, h10, h11⟩ := mul_τ0_entries g
      simp only [x1GL, uGL_inv, ΔGL_inv, ΔGL_mul_τ0, h00, h01, h10, h11, inv_neg, neg_sq]
      ring)

private lemma x2GL_fixed : ∀ (g : GLC 2) (h : ρStd.range), x2GL (g * h.val) = x2GL g :=
  inv_of_σ0_τ0 x2GL
    (fun g => by
      obtain ⟨h00, h01, h10, h11⟩ := mul_σ0_entries g
      simp only [x2GL, uGL_inv, ΔGL_inv, ΔGL_mul_σ0, h00, h01, h10, h11]
      have h6 : (ω ^ 2) ^ 3 = 1 := by linear_combination (ω ^ 3 + 1) * hω_cube
      linear_combination (entryGL 0 0 g * entryGL 1 0 g ^ 2 * hω_cube +
        entryGL 0 1 g * entryGL 1 1 g ^ 2 * h6) * (ΔGL g)⁻¹ ^ 2)
    (fun g => by
      obtain ⟨h00, h01, h10, h11⟩ := mul_τ0_entries g
      simp only [x2GL, uGL_inv, ΔGL_inv, ΔGL_mul_τ0, h00, h01, h10, h11, inv_neg, neg_sq]
      ring)

private lemma x3GL_fixed : ∀ (g : GLC 2) (h : ρStd.range), x3GL (g * h.val) = x3GL g :=
  inv_of_σ0_τ0 x3GL
    (fun g => by
      obtain ⟨_, _, h10, h11⟩ := mul_σ0_entries g
      simp only [x3GL, uGL_inv, ΔGL_inv, ΔGL_mul_σ0, h10, h11]
      have h6 : (ω ^ 2) ^ 3 = 1 := by linear_combination (ω ^ 3 + 1) * hω_cube
      linear_combination (entryGL 1 0 g ^ 3 * hω_cube + entryGL 1 1 g ^ 3 * h6) * (ΔGL g)⁻¹ ^ 2)
    (fun g => by
      obtain ⟨_, _, h10, h11⟩ := mul_τ0_entries g
      simp only [x3GL, uGL_inv, ΔGL_inv, ΔGL_mul_τ0, h10, h11, inv_neg, neg_sq]
      ring)

private def genGLVec : Fin 5 → invariantsGL ρStd.range
  | 0 => ⟨⟨x0GL, x0GL_mem⟩, x0GL_fixed⟩
  | 1 => ⟨⟨x1GL, x1GL_mem⟩, x1GL_fixed⟩
  | 2 => ⟨⟨x2GL, x2GL_mem⟩, x2GL_fixed⟩
  | 3 => ⟨⟨x3GL, x3GL_mem⟩, x3GL_fixed⟩
  | 4 => ⟨⟨uGL, uGL_mem⟩, uGL_inv_fixed⟩

private lemma vec4_0 (a b c d : ℂ) : ![a, b, c, d] 0 = a := rfl
private lemma vec4_1 (a b c d : ℂ) : ![a, b, c, d] 1 = b := rfl
private lemma vec4_2 (a b c d : ℂ) : ![a, b, c, d] 2 = c := rfl
private lemma vec4_3 (a b c d : ℂ) : ![a, b, c, d] 3 = d := rfl

private lemma discEval_vec4 (a b c d : ℂ) :
    discEval ![a, b, c, d] = (a * d - b * c) ^ 2 - 4 * (a * c - b ^ 2) * (b * d - c ^ 2) := by
  simp only [discEval, discPoly, MvPolynomial.eval_sub, MvPolynomial.eval_mul,
    MvPolynomial.eval_pow, MvPolynomial.eval_X, MvPolynomial.eval_ofNat,
    vec4_0, vec4_1, vec4_2, vec4_3]

private lemma discEval_xGL (g : GLC 2) :
    discEval ![x0GL g, x1GL g, x2GL g, x3GL g] = uGL_inv g := by
  have hΔ := ΔGL_ne_zero g
  rw [discEval_vec4]
  simp only [x0GL, x1GL, x2GL, x3GL, uGL_inv, ΔGL_inv]
  field_simp [hΔ]
  simp only [ΔGL]
  ring

private lemma disc_mul_uGL (g : GLC 2) :
    uGL g * discEval ![x0GL g, x1GL g, x2GL g, x3GL g] = 1 := by
  rw [discEval_xGL]
  simp only [uGL, uGL_inv, ΔGL_inv]
  have hΔ := ΔGL_ne_zero g
  field_simp [hΔ]

private def ψGLRaw : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] invariantsGL ρStd.range :=
  MvPolynomial.aeval genGLVec

private lemma ψGLRaw_eval (P : MvPolynomial (Fin 5) ℂ) (g : GLC 2) :
    (ψGLRaw P).val.val g = MvPolynomial.eval ![x0GL g, x1GL g, x2GL g, x3GL g, uGL g] P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [ψGLRaw, MvPolynomial.aeval_C, MvPolynomial.eval_C]; rfl
  | add p q hp hq =>
    simp only [ψGLRaw, map_add] at hp hq ⊢
    exact congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    simp only [ψGLRaw, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at hp ⊢
    have hmul : (MvPolynomial.aeval genGLVec p * genGLVec i).val.val g =
        (MvPolynomial.aeval genGLVec p).val.val g * (genGLVec i).val.val g := rfl
    rw [hmul, hp]
    congr 1
    fin_cases i <;> rfl

private def ψGL : BinaryCubicOpenRing →ₐ[ℂ] invariantsGL ρStd.range :=
  Ideal.Quotient.liftₐ _ ψGLRaw (by
    intro P hP
    rw [Ideal.mem_span_singleton] at hP
    rcases hP with ⟨Q, rfl⟩
    rw [map_mul]
    suffices h0 : ψGLRaw (MvPolynomial.X 4 * discPoly5 - 1) = 0 by
      rw [h0, zero_mul]
    apply Subtype.ext; apply Subtype.ext; funext g
    change (ψGLRaw (MvPolynomial.X 4 * discPoly5 - 1)).val.val g = 0
    rw [ψGLRaw_eval]
    change MvPolynomial.eval ![x0GL g, x1GL g, x2GL g, x3GL g, uGL g]
        (MvPolynomial.X 4 * MvPolynomial.rename Fin.castSucc discPoly - 1) = 0
    simp only [map_sub, map_mul, MvPolynomial.eval_X, map_one, MvPolynomial.eval_rename]
    have hcomp : ![x0GL g, x1GL g, x2GL g, x3GL g, uGL g] ∘ Fin.castSucc =
        ![x0GL g, x1GL g, x2GL g, x3GL g] := by
      funext i; fin_cases i <;> rfl
    rw [hcomp]
    change uGL g * discEval ![x0GL g, x1GL g, x2GL g, x3GL g] - 1 = 0
    rw [disc_mul_uGL, sub_self])

private lemma ψGL_X (i : Fin 4) (g : GLC 2) :
    (ψGL (Ideal.Quotient.mk _ (MvPolynomial.X i.castSucc))).val.val g =
      ![x0GL g, x1GL g, x2GL g, x3GL g] i := by
  change (ψGLRaw (MvPolynomial.X i.castSucc)).val.val g = _
  rw [ψGLRaw_eval, MvPolynomial.eval_X]
  fin_cases i <;> rfl

-- Surjectivity of ψGL via the monomial induction on B0 + B0 * ΔGL
private def B0GL : Subalgebra ℂ (GLC 2 → ℂ) :=
  Algebra.adjoin ℂ ({x0GL, x1GL, x2GL, x3GL, uGL} : Set (GLC 2 → ℂ))

private lemma B0GL_le_range :
    ∀ f ∈ B0GL, ∃ y : BinaryCubicOpenRing, (ψGL y).val.val = f := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0), by funext x; exact ψGL_X 0 x⟩
    · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 1), by funext x; exact ψGL_X 1 x⟩
    · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 2), by funext x; exact ψGL_X 2 x⟩
    · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 3), by funext x; exact ψGL_X 3 x⟩
    · refine ⟨Ideal.Quotient.mk _ (MvPolynomial.X 4), by
        funext x
        change (ψGLRaw (MvPolynomial.X 4)).val.val x = uGL x
        rw [ψGLRaw_eval, MvPolynomial.eval_X]; rfl⟩
  | algebraMap c =>
    exact ⟨algebraMap ℂ BinaryCubicOpenRing c, by
      funext x
      rw [AlgHom.commutes]
      rfl⟩
  | add _ _ _ _ hx hy =>
    rcases hx with ⟨y1, rfl⟩; rcases hy with ⟨y2, rfl⟩
    exact ⟨y1 + y2, by rw [map_add]; rfl⟩
  | mul _ _ _ _ hx hy =>
    rcases hx with ⟨y1, rfl⟩; rcases hy with ⟨y2, rfl⟩
    exact ⟨y1 * y2, by rw [map_mul]; rfl⟩

private lemma x0_mem_B0 : x0GL ∈ B0GL := Algebra.subset_adjoin (by simp)
private lemma x1_mem_B0 : x1GL ∈ B0GL := Algebra.subset_adjoin (by simp)
private lemma x2_mem_B0 : x2GL ∈ B0GL := Algebra.subset_adjoin (by simp)
private lemma x3_mem_B0 : x3GL ∈ B0GL := Algebra.subset_adjoin (by simp)
private lemma u_mem_B0 : uGL ∈ B0GL := Algebra.subset_adjoin (by simp)

private lemma two_mem_B0GL : (2 : GLC 2 → ℂ) ∈ B0GL := by
  have : (2 : GLC 2 → ℂ) = algebraMap ℂ (GLC 2 → ℂ) 2 := funext fun _ => rfl
  rw [this]; exact B0GL.algebraMap_mem 2
private lemma three_mem_B0GL : (3 : GLC 2 → ℂ) ∈ B0GL := by
  have : (3 : GLC 2 → ℂ) = algebraMap ℂ (GLC 2 → ℂ) 3 := funext fun _ => rfl
  rw [this]; exact B0GL.algebraMap_mem 3
private lemma four_mem_B0GL : (4 : GLC 2 → ℂ) ∈ B0GL := by
  have : (4 : GLC 2 → ℂ) = algebraMap ℂ (GLC 2 → ℂ) 4 := funext fun _ => rfl
  rw [this]; exact B0GL.algebraMap_mem 4

private lemma u_inv_mem_B0 : uGL_inv ∈ B0GL := by
  have heq : uGL_inv =
      (x0GL * x3GL - x1GL * x2GL) ^ 2 -
        4 * (x0GL * x2GL - x1GL ^ 2) * (x1GL * x3GL - x2GL ^ 2) := by
    funext g
    have h := discEval_xGL g
    rw [discEval_vec4] at h
    exact h.symm
  rw [heq]
  exact sub_mem (pow_mem (sub_mem (mul_mem x0_mem_B0 x3_mem_B0) (mul_mem x1_mem_B0 x2_mem_B0)) 2)
    (mul_mem (mul_mem four_mem_B0GL
      (sub_mem (mul_mem x0_mem_B0 x2_mem_B0) (pow_mem x1_mem_B0 2)))
      (sub_mem (mul_mem x1_mem_B0 x3_mem_B0) (pow_mem x2_mem_B0 2)))

private lemma B0GL_τ0_inv {f : GLC 2 → ℂ} (hf : f ∈ B0GL) (g : GLC 2) :
    f (g * τ0) = f g := by
  obtain ⟨y, rfl⟩ := B0GL_le_range f hf
  exact (ψGL y).property g ⟨τ0, permT, rfl⟩

private def inB0Ext (f : GLC 2 → ℂ) : Prop :=
  ∃ b0 b1 : GLC 2 → ℂ, b0 ∈ B0GL ∧ b1 ∈ B0GL ∧ f = b0 + b1 * ΔGL

private lemma inB0Ext_of_mem {f : GLC 2 → ℂ} (hf : f ∈ B0GL) : inB0Ext f :=
  ⟨f, 0, hf, zero_mem B0GL, by simp⟩

private lemma inB0Ext_zero : inB0Ext 0 := inB0Ext_of_mem (zero_mem B0GL)
private lemma inB0Ext_one : inB0Ext 1 := inB0Ext_of_mem (one_mem B0GL)

private lemma inB0Ext_const (c : ℂ) : inB0Ext (algebraMap ℂ (GLC 2 → ℂ) c) :=
  inB0Ext_of_mem (B0GL.algebraMap_mem c)

private lemma inB0Ext_add {f g : GLC 2 → ℂ} (hf : inB0Ext f) (hg : inB0Ext g) :
    inB0Ext (f + g) := by
  rcases hf with ⟨b0, b1, hb0, hb1, rfl⟩
  rcases hg with ⟨c0, c1, hc0, hc1, rfl⟩
  refine ⟨b0 + c0, b1 + c1, add_mem hb0 hc0, add_mem hb1 hc1, ?_⟩
  funext x; simp [Pi.add_apply, Pi.mul_apply]; ring

private lemma inB0Ext_mul {f g : GLC 2 → ℂ} (hf : inB0Ext f) (hg : inB0Ext g) :
    inB0Ext (f * g) := by
  rcases hf with ⟨b0, b1, hb0, hb1, rfl⟩
  rcases hg with ⟨c0, c1, hc0, hc1, rfl⟩
  refine ⟨b0 * c0 + b1 * c1 * uGL, b0 * c1 + b1 * c0,
    add_mem (mul_mem hb0 hc0) (mul_mem (mul_mem hb1 hc1) u_mem_B0),
    add_mem (mul_mem hb0 hc1) (mul_mem hb1 hc0), ?_⟩
  funext x; simp [Pi.add_apply, Pi.mul_apply, uGL]; ring

private lemma inB0Ext_smul (c : ℂ) {f : GLC 2 → ℂ} (hf : inB0Ext f) :
    inB0Ext (c • f) := by
  have : c • f = algebraMap ℂ (GLC 2 → ℂ) c * f := by funext x; rfl
  rw [this]
  exact inB0Ext_mul (inB0Ext_const c) hf

-- The 12 generators of the A3-invariant monoid all lie in inB0Ext
private lemma ab_inB0Ext : inB0Ext (entryGL 0 0 * entryGL 0 1) := by
  apply inB0Ext_of_mem
  have heq : entryGL 0 0 * entryGL 0 1 = (x0GL * x2GL - x1GL ^ 2) * uGL := by
    funext g; have hΔ := ΔGL_ne_zero g
    change entryGL 0 0 g * entryGL 0 1 g = (x0GL g * x2GL g - x1GL g ^ 2) * uGL g
    simp only [x0GL, x1GL, x2GL, uGL, uGL_inv, ΔGL_inv]; field_simp [hΔ]; simp only [ΔGL]; ring
  rw [heq]
  exact mul_mem (sub_mem (mul_mem x0_mem_B0 x2_mem_B0) (pow_mem x1_mem_B0 2)) u_mem_B0

private lemma cd_inB0Ext : inB0Ext (entryGL 1 0 * entryGL 1 1) := by
  apply inB0Ext_of_mem
  have heq : entryGL 1 0 * entryGL 1 1 = (x1GL * x3GL - x2GL ^ 2) * uGL := by
    funext g; have hΔ := ΔGL_ne_zero g
    change entryGL 1 0 g * entryGL 1 1 g = (x1GL g * x3GL g - x2GL g ^ 2) * uGL g
    simp only [x1GL, x2GL, x3GL, uGL, uGL_inv, ΔGL_inv]; field_simp [hΔ]; simp only [ΔGL]; ring
  rw [heq]
  exact mul_mem (sub_mem (mul_mem x1_mem_B0 x3_mem_B0) (pow_mem x2_mem_B0 2)) u_mem_B0

private lemma ad_inB0Ext : inB0Ext (entryGL 0 0 * entryGL 1 1) := by
  refine ⟨algebraMap ℂ _ (1/2 : ℂ) * ((x0GL * x3GL - x1GL * x2GL) * uGL),
    algebraMap ℂ _ (1/2 : ℂ),
    mul_mem (B0GL.algebraMap_mem _)
      (mul_mem (sub_mem (mul_mem x0_mem_B0 x3_mem_B0) (mul_mem x1_mem_B0 x2_mem_B0)) u_mem_B0),
    B0GL.algebraMap_mem _, ?_⟩
  funext g; have hΔ := ΔGL_ne_zero g
  change entryGL 0 0 g * entryGL 1 1 g =
    (1 / 2 : ℂ) * ((x0GL g * x3GL g - x1GL g * x2GL g) * uGL g) + (1 / 2 : ℂ) * ΔGL g
  simp only [x0GL, x1GL, x2GL, x3GL, uGL, uGL_inv, ΔGL_inv]; field_simp [hΔ]; simp only [ΔGL]; ring

private lemma bc_inB0Ext : inB0Ext (entryGL 0 1 * entryGL 1 0) := by
  refine ⟨algebraMap ℂ _ (1/2 : ℂ) * ((x0GL * x3GL - x1GL * x2GL) * uGL),
    algebraMap ℂ _ (-1/2 : ℂ),
    mul_mem (B0GL.algebraMap_mem _)
      (mul_mem (sub_mem (mul_mem x0_mem_B0 x3_mem_B0) (mul_mem x1_mem_B0 x2_mem_B0)) u_mem_B0),
    B0GL.algebraMap_mem _, ?_⟩
  funext g; have hΔ := ΔGL_ne_zero g
  change entryGL 0 1 g * entryGL 1 0 g =
    (1 / 2 : ℂ) * ((x0GL g * x3GL g - x1GL g * x2GL g) * uGL g) + (-1 / 2 : ℂ) * ΔGL g
  simp only [x0GL, x1GL, x2GL, x3GL, uGL, uGL_inv, ΔGL_inv]; field_simp [hΔ]; simp only [ΔGL]; ring

private lemma a3_inB0Ext : inB0Ext (entryGL 0 0 ^ 3) := by
  refine ⟨algebraMap ℂ _ (1/2 : ℂ) * (x0GL * uGL),
    algebraMap ℂ _ (1/2 : ℂ) *
      ((x0GL ^ 2 * x3GL - 3 * x0GL * x1GL * x2GL + 2 * x1GL ^ 3) * uGL),
    mul_mem (B0GL.algebraMap_mem _) (mul_mem x0_mem_B0 u_mem_B0),
    mul_mem (B0GL.algebraMap_mem _)
      (mul_mem (add_mem (sub_mem (mul_mem (pow_mem x0_mem_B0 2) x3_mem_B0)
        (mul_mem (mul_mem (mul_mem three_mem_B0GL x0_mem_B0) x1_mem_B0) x2_mem_B0))
        (mul_mem two_mem_B0GL (pow_mem x1_mem_B0 3))) u_mem_B0), ?_⟩
  funext g; have hΔ := ΔGL_ne_zero g
  change entryGL 0 0 g ^ 3 = (1 / 2 : ℂ) * (x0GL g * uGL g) +
    (1 / 2 : ℂ) * ((x0GL g ^ 2 * x3GL g - 3 * x0GL g * x1GL g * x2GL g + 2 * x1GL g ^ 3) * uGL g) * ΔGL g
  simp only [x0GL, x1GL, x2GL, x3GL, uGL, uGL_inv, ΔGL_inv]; field_simp [hΔ]; simp only [ΔGL]; ring

private lemma b3_inB0Ext : inB0Ext (entryGL 0 1 ^ 3) := by
  refine ⟨algebraMap ℂ _ (1/2 : ℂ) * (x0GL * uGL),
    algebraMap ℂ _ (-1/2 : ℂ) *
      ((x0GL ^ 2 * x3GL - 3 * x0GL * x1GL * x2GL + 2 * x1GL ^ 3) * uGL),
    mul_mem (B0GL.algebraMap_mem _) (mul_mem x0_mem_B0 u_mem_B0),
    mul_mem (B0GL.algebraMap_mem _)
      (mul_mem (add_mem (sub_mem (mul_mem (pow_mem x0_mem_B0 2) x3_mem_B0)
        (mul_mem (mul_mem (mul_mem three_mem_B0GL x0_mem_B0) x1_mem_B0) x2_mem_B0))
        (mul_mem two_mem_B0GL (pow_mem x1_mem_B0 3))) u_mem_B0), ?_⟩
  funext g; have hΔ := ΔGL_ne_zero g
  change entryGL 0 1 g ^ 3 = (1 / 2 : ℂ) * (x0GL g * uGL g) +
    (-1 / 2 : ℂ) * ((x0GL g ^ 2 * x3GL g - 3 * x0GL g * x1GL g * x2GL g + 2 * x1GL g ^ 3) * uGL g) * ΔGL g
  simp only [x0GL, x1GL, x2GL, x3GL, uGL, uGL_inv, ΔGL_inv]; field_simp [hΔ]; simp only [ΔGL]; ring

private lemma a2c_inB0Ext : inB0Ext (entryGL 0 0 ^ 2 * entryGL 1 0) := by
  refine ⟨algebraMap ℂ _ (1/2 : ℂ) * (x1GL * uGL),
    algebraMap ℂ _ (1/2 : ℂ) *
      ((x0GL * x1GL * x3GL - 2 * x0GL * x2GL ^ 2 + x1GL ^ 2 * x2GL) * uGL),
    mul_mem (B0GL.algebraMap_mem _) (mul_mem x1_mem_B0 u_mem_B0),
    mul_mem (B0GL.algebraMap_mem _)
      (mul_mem (add_mem (sub_mem (mul_mem (mul_mem x0_mem_B0 x1_mem_B0) x3_mem_B0)
        (mul_mem (mul_mem two_mem_B0GL x0_mem_B0) (pow_mem x2_mem_B0 2)))
        (mul_mem (pow_mem x1_mem_B0 2) x2_mem_B0)) u_mem_B0), ?_⟩
  funext g; have hΔ := ΔGL_ne_zero g
  change entryGL 0 0 g ^ 2 * entryGL 1 0 g = (1 / 2 : ℂ) * (x1GL g * uGL g) +
    (1 / 2 : ℂ) * ((x0GL g * x1GL g * x3GL g - 2 * x0GL g * x2GL g ^ 2 + x1GL g ^ 2 * x2GL g) * uGL g) * ΔGL g
  simp only [x0GL, x1GL, x2GL, x3GL, uGL, uGL_inv, ΔGL_inv]; field_simp [hΔ]; simp only [ΔGL]; ring

private lemma b2d_inB0Ext : inB0Ext (entryGL 0 1 ^ 2 * entryGL 1 1) := by
  refine ⟨algebraMap ℂ _ (1/2 : ℂ) * (x1GL * uGL),
    algebraMap ℂ _ (-1/2 : ℂ) *
      ((x0GL * x1GL * x3GL - 2 * x0GL * x2GL ^ 2 + x1GL ^ 2 * x2GL) * uGL),
    mul_mem (B0GL.algebraMap_mem _) (mul_mem x1_mem_B0 u_mem_B0),
    mul_mem (B0GL.algebraMap_mem _)
      (mul_mem (add_mem (sub_mem (mul_mem (mul_mem x0_mem_B0 x1_mem_B0) x3_mem_B0)
        (mul_mem (mul_mem two_mem_B0GL x0_mem_B0) (pow_mem x2_mem_B0 2)))
        (mul_mem (pow_mem x1_mem_B0 2) x2_mem_B0)) u_mem_B0), ?_⟩
  funext g; have hΔ := ΔGL_ne_zero g
  change entryGL 0 1 g ^ 2 * entryGL 1 1 g = (1 / 2 : ℂ) * (x1GL g * uGL g) +
    (-1 / 2 : ℂ) * ((x0GL g * x1GL g * x3GL g - 2 * x0GL g * x2GL g ^ 2 + x1GL g ^ 2 * x2GL g) * uGL g) * ΔGL g
  simp only [x0GL, x1GL, x2GL, x3GL, uGL, uGL_inv, ΔGL_inv]; field_simp [hΔ]; simp only [ΔGL]; ring

private lemma ac2_inB0Ext : inB0Ext (entryGL 0 0 * entryGL 1 0 ^ 2) := by
  refine ⟨algebraMap ℂ _ (1/2 : ℂ) * (x2GL * uGL),
    algebraMap ℂ _ (1/2 : ℂ) *
      ((-x0GL * x2GL * x3GL + 2 * x1GL ^ 2 * x3GL - x1GL * x2GL ^ 2) * uGL),
    mul_mem (B0GL.algebraMap_mem _) (mul_mem x2_mem_B0 u_mem_B0),
    mul_mem (B0GL.algebraMap_mem _)
      (mul_mem (sub_mem (add_mem (mul_mem (mul_mem (neg_mem x0_mem_B0) x2_mem_B0) x3_mem_B0)
        (mul_mem (mul_mem two_mem_B0GL (pow_mem x1_mem_B0 2)) x3_mem_B0))
        (mul_mem x1_mem_B0 (pow_mem x2_mem_B0 2))) u_mem_B0), ?_⟩
  funext g; have hΔ := ΔGL_ne_zero g
  change entryGL 0 0 g * entryGL 1 0 g ^ 2 = (1 / 2 : ℂ) * (x2GL g * uGL g) +
    (1 / 2 : ℂ) * ((-x0GL g * x2GL g * x3GL g + 2 * x1GL g ^ 2 * x3GL g - x1GL g * x2GL g ^ 2) * uGL g) * ΔGL g
  simp only [x0GL, x1GL, x2GL, x3GL, uGL, uGL_inv, ΔGL_inv]; field_simp [hΔ]; simp only [ΔGL]; ring

private lemma bd2_inB0Ext : inB0Ext (entryGL 0 1 * entryGL 1 1 ^ 2) := by
  refine ⟨algebraMap ℂ _ (1/2 : ℂ) * (x2GL * uGL),
    algebraMap ℂ _ (-1/2 : ℂ) *
      ((-x0GL * x2GL * x3GL + 2 * x1GL ^ 2 * x3GL - x1GL * x2GL ^ 2) * uGL),
    mul_mem (B0GL.algebraMap_mem _) (mul_mem x2_mem_B0 u_mem_B0),
    mul_mem (B0GL.algebraMap_mem _)
      (mul_mem (sub_mem (add_mem (mul_mem (mul_mem (neg_mem x0_mem_B0) x2_mem_B0) x3_mem_B0)
        (mul_mem (mul_mem two_mem_B0GL (pow_mem x1_mem_B0 2)) x3_mem_B0))
        (mul_mem x1_mem_B0 (pow_mem x2_mem_B0 2))) u_mem_B0), ?_⟩
  funext g; have hΔ := ΔGL_ne_zero g
  change entryGL 0 1 g * entryGL 1 1 g ^ 2 = (1 / 2 : ℂ) * (x2GL g * uGL g) +
    (-1 / 2 : ℂ) * ((-x0GL g * x2GL g * x3GL g + 2 * x1GL g ^ 2 * x3GL g - x1GL g * x2GL g ^ 2) * uGL g) * ΔGL g
  simp only [x0GL, x1GL, x2GL, x3GL, uGL, uGL_inv, ΔGL_inv]; field_simp [hΔ]; simp only [ΔGL]; ring

private lemma c3_inB0Ext : inB0Ext (entryGL 1 0 ^ 3) := by
  refine ⟨algebraMap ℂ _ (1/2 : ℂ) * (x3GL * uGL),
    algebraMap ℂ _ (1/2 : ℂ) *
      ((-x0GL * x3GL ^ 2 + 3 * x1GL * x2GL * x3GL - 2 * x2GL ^ 3) * uGL),
    mul_mem (B0GL.algebraMap_mem _) (mul_mem x3_mem_B0 u_mem_B0),
    mul_mem (B0GL.algebraMap_mem _)
      (mul_mem (sub_mem (add_mem (mul_mem (neg_mem x0_mem_B0) (pow_mem x3_mem_B0 2))
        (mul_mem (mul_mem (mul_mem three_mem_B0GL x1_mem_B0) x2_mem_B0) x3_mem_B0))
        (mul_mem two_mem_B0GL (pow_mem x2_mem_B0 3))) u_mem_B0), ?_⟩
  funext g; have hΔ := ΔGL_ne_zero g
  change entryGL 1 0 g ^ 3 = (1 / 2 : ℂ) * (x3GL g * uGL g) +
    (1 / 2 : ℂ) * ((-x0GL g * x3GL g ^ 2 + 3 * x1GL g * x2GL g * x3GL g - 2 * x2GL g ^ 3) * uGL g) * ΔGL g
  simp only [x0GL, x1GL, x2GL, x3GL, uGL, uGL_inv, ΔGL_inv]; field_simp [hΔ]; simp only [ΔGL]; ring

private lemma d3_inB0Ext : inB0Ext (entryGL 1 1 ^ 3) := by
  refine ⟨algebraMap ℂ _ (1/2 : ℂ) * (x3GL * uGL),
    algebraMap ℂ _ (-1/2 : ℂ) *
      ((-x0GL * x3GL ^ 2 + 3 * x1GL * x2GL * x3GL - 2 * x2GL ^ 3) * uGL),
    mul_mem (B0GL.algebraMap_mem _) (mul_mem x3_mem_B0 u_mem_B0),
    mul_mem (B0GL.algebraMap_mem _)
      (mul_mem (sub_mem (add_mem (mul_mem (neg_mem x0_mem_B0) (pow_mem x3_mem_B0 2))
        (mul_mem (mul_mem (mul_mem three_mem_B0GL x1_mem_B0) x2_mem_B0) x3_mem_B0))
        (mul_mem two_mem_B0GL (pow_mem x2_mem_B0 3))) u_mem_B0), ?_⟩
  funext g; have hΔ := ΔGL_ne_zero g
  change entryGL 1 1 g ^ 3 = (1 / 2 : ℂ) * (x3GL g * uGL g) +
    (-1 / 2 : ℂ) * ((-x0GL g * x3GL g ^ 2 + 3 * x1GL g * x2GL g * x3GL g - 2 * x2GL g ^ 3) * uGL g) * ΔGL g
  simp only [x0GL, x1GL, x2GL, x3GL, uGL, uGL_inv, ΔGL_inv]; field_simp [hΔ]; simp only [ΔGL]; ring

-- Abstract monoid induction for ANY commutative algebra with 4 elements a, b, c, d
private lemma monoid_induction {R : Type*} [CommRing R] (P : R → Prop)
    (h1 : P 1) (hmul : ∀ x y, P x → P y → P (x * y))
    (a b c d : R)
    (hab : P (a * b)) (had : P (a * d)) (hbc : P (b * c)) (hcd : P (c * d))
    (ha3 : P (a ^ 3)) (ha2c : P (a ^ 2 * c)) (hac2 : P (a * c ^ 2)) (hc3 : P (c ^ 3))
    (hb3 : P (b ^ 3)) (hb2d : P (b ^ 2 * d)) (hbd2 : P (b * d ^ 2)) (hd3 : P (d ^ 3)) :
    ∀ n i j k l : ℕ, i + j + k + l = n → (i + j) % 3 = (k + l) % 3 →
      P (a ^ i * b ^ k * c ^ j * d ^ l) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j k l hsum hmod
    by_cases h10 : 0 < i + j ∧ 0 < k + l
    · rcases h10 with ⟨hij, hkl⟩
      rcases (show i > 0 ∨ j > 0 by omega) with hi | hj <;>
      rcases (show k > 0 ∨ l > 0 by omega) with hk | hl
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hrec := ih (i' + j + k' + l) (by omega) i' j k' l rfl (by omega)
        have heq : a ^ (i' + 1) * b ^ (k' + 1) * c ^ j * d ^ l =
            (a * b) * (a ^ i' * b ^ k' * c ^ j * d ^ l) := by ring
        rw [heq]; exact hmul _ _ hab hrec
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
        have hrec := ih (i' + j + k + l') (by omega) i' j k l' rfl (by omega)
        have heq : a ^ (i' + 1) * b ^ k * c ^ j * d ^ (l' + 1) =
            (a * d) * (a ^ i' * b ^ k * c ^ j * d ^ l') := by ring
        rw [heq]; exact hmul _ _ had hrec
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hrec := ih (i + j' + k' + l) (by omega) i j' k' l rfl (by omega)
        have heq : a ^ i * b ^ (k' + 1) * c ^ (j' + 1) * d ^ l =
            (b * c) * (a ^ i * b ^ k' * c ^ j' * d ^ l) := by ring
        rw [heq]; exact hmul _ _ hbc hrec
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
        have hrec := ih (i + j' + k + l') (by omega) i j' k l' rfl (by omega)
        have heq : a ^ i * b ^ k * c ^ (j' + 1) * d ^ (l' + 1) =
            (c * d) * (a ^ i * b ^ k * c ^ j' * d ^ l') := by ring
        rw [heq]; exact hmul _ _ hcd hrec
    · by_cases hkl0 : k + l = 0
      · have hk0 : k = 0 := by omega
        have hl0 : l = 0 := by omega
        subst hk0; subst hl0
        by_cases hij0 : i + j = 0
        · have hi0 : i = 0 := by omega
          have hj0 : j = 0 := by omega
          subst hi0; subst hj0; simpa using h1
        · have hij3 : i + j ≥ 3 := by omega
          by_cases hi3 : i ≥ 3
          · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 3 := ⟨i - 3, by omega⟩
            have hrec := ih (i' + j + 0 + 0) (by omega) i' j 0 0 rfl (by omega)
            have heq : a ^ (i' + 3) * b ^ 0 * c ^ j * d ^ 0 =
                a ^ 3 * (a ^ i' * b ^ 0 * c ^ j * d ^ 0) := by ring
            rw [heq]; exact hmul _ _ ha3 hrec
          · by_cases hi2 : i = 2
            · subst hi2
              obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
              have hrec := ih (0 + j' + 0 + 0) (by omega) 0 j' 0 0 rfl (by omega)
              have heq : a ^ 2 * b ^ 0 * c ^ (j' + 1) * d ^ 0 =
                  (a ^ 2 * c) * (a ^ 0 * b ^ 0 * c ^ j' * d ^ 0) := by ring
              rw [heq]; exact hmul _ _ ha2c hrec
            · by_cases hi1 : i = 1
              · subst hi1
                obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
                have hrec := ih (0 + j' + 0 + 0) (by omega) 0 j' 0 0 rfl (by omega)
                have heq : a ^ 1 * b ^ 0 * c ^ (j' + 2) * d ^ 0 =
                    (a * c ^ 2) * (a ^ 0 * b ^ 0 * c ^ j' * d ^ 0) := by ring
                rw [heq]; exact hmul _ _ hac2 hrec
              · have hi0 : i = 0 := by omega
                subst hi0
                obtain ⟨j', rfl⟩ : ∃ j', j = j' + 3 := ⟨j - 3, by omega⟩
                have hrec := ih (0 + j' + 0 + 0) (by omega) 0 j' 0 0 rfl (by omega)
                have heq : a ^ 0 * b ^ 0 * c ^ (j' + 3) * d ^ 0 =
                    c ^ 3 * (a ^ 0 * b ^ 0 * c ^ j' * d ^ 0) := by ring
                rw [heq]; exact hmul _ _ hc3 hrec
      · have hij0 : i + j = 0 := by omega
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0
        have hkl3 : k + l ≥ 3 := by omega
        by_cases hk3 : k ≥ 3
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
          have hrec := ih (0 + 0 + k' + l) (by omega) 0 0 k' l rfl (by omega)
          have heq : a ^ 0 * b ^ (k' + 3) * c ^ 0 * d ^ l =
              b ^ 3 * (a ^ 0 * b ^ k' * c ^ 0 * d ^ l) := by ring
          rw [heq]; exact hmul _ _ hb3 hrec
        · by_cases hk2 : k = 2
          · subst hk2
            obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
            have hrec := ih (0 + 0 + 0 + l') (by omega) 0 0 0 l' rfl (by omega)
            have heq : a ^ 0 * b ^ 2 * c ^ 0 * d ^ (l' + 1) =
                (b ^ 2 * d) * (a ^ 0 * b ^ 0 * c ^ 0 * d ^ l') := by ring
            rw [heq]; exact hmul _ _ hb2d hrec
          · by_cases hk1 : k = 1
            · subst hk1
              obtain ⟨l', rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
              have hrec := ih (0 + 0 + 0 + l') (by omega) 0 0 0 l' rfl (by omega)
              have heq : a ^ 0 * b ^ 1 * c ^ 0 * d ^ (l' + 2) =
                  (b * d ^ 2) * (a ^ 0 * b ^ 0 * c ^ 0 * d ^ l') := by ring
              rw [heq]; exact hmul _ _ hbd2 hrec
            · have hk0 : k = 0 := by omega
              subst hk0
              obtain ⟨l', rfl⟩ : ∃ l', l = l' + 3 := ⟨l - 3, by omega⟩
              have hrec := ih (0 + 0 + 0 + l') (by omega) 0 0 0 l' rfl (by omega)
              have heq : a ^ 0 * b ^ 0 * c ^ 0 * d ^ (l' + 3) =
                  d ^ 3 * (a ^ 0 * b ^ 0 * c ^ 0 * d ^ l') := by ring
              rw [heq]; exact hmul _ _ hd3 hrec

private lemma ω_avg (m : ℕ) :
    (1 + ω ^ m + (ω ^ 2) ^ m) = if m % 3 = 0 then 3 else 0 := by
  have hmod : ω ^ m = ω ^ (m % 3) := by
    conv_lhs => rw [← Nat.div_add_mod m 3]
    rw [pow_add, pow_mul, hω_cube, one_pow, one_mul]
  have hmod2 : (ω ^ 2) ^ m = (ω ^ 2) ^ (m % 3) := by
    conv_lhs => rw [← Nat.div_add_mod m 3]
    rw [pow_add, pow_mul, show (ω ^ 2) ^ 3 = 1 by linear_combination (ω ^ 3 + 1) * hω_cube,
      one_pow, one_mul]
  rw [hmod, hmod2]
  have hlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
  interval_cases (m % 3)
  · simp; ring
  · simp; linear_combination hω_sq
  · simp; linear_combination hω_sq + ω * hω_cube

private lemma regularGL2_rep (f : GLC 2 → ℂ) (hf : f ∈ regularGL 2) :
    ∃ (P : MvPolynomial (Fin 4) ℂ) (k : ℕ),
      f = fun g => MvPolynomial.eval ![entryGL 0 0 g, entryGL 0 1 g, entryGL 1 0 g, entryGL 1 1 g] P *
        ΔGL_inv g ^ k := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · fin_cases i <;> fin_cases j
      · exact ⟨MvPolynomial.X 0, 0, by funext g; simp⟩
      · exact ⟨MvPolynomial.X 1, 0, by funext g; simp⟩
      · exact ⟨MvPolynomial.X 2, 0, by funext g; simp⟩
      · exact ⟨MvPolynomial.X 3, 0, by funext g; simp⟩
    · fin_cases i <;> fin_cases j
      · refine ⟨MvPolynomial.X 3, 1, by funext g; simp [(gl2_inv_entries g).1, ΔGL_inv, ΔGL]⟩
      · refine ⟨-MvPolynomial.X 1, 1, by funext g; simp [(gl2_inv_entries g).2.1, ΔGL_inv, ΔGL]⟩
      · refine ⟨-MvPolynomial.X 2, 1, by funext g; simp [(gl2_inv_entries g).2.2.1, ΔGL_inv, ΔGL]⟩
      · refine ⟨MvPolynomial.X 0, 1, by funext g; simp [(gl2_inv_entries g).2.2.2.1, ΔGL_inv, ΔGL]⟩
  | algebraMap c =>
    exact ⟨MvPolynomial.C c, 0, by funext g; simp⟩
  | add _ _ _ _ hx hy =>
    rcases hx with ⟨P1, k1, rfl⟩; rcases hy with ⟨P2, k2, rfl⟩
    let Dp : MvPolynomial (Fin 4) ℂ :=
      MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2
    refine ⟨P1 * Dp ^ k2 + P2 * Dp ^ k1, k1 + k2, ?_⟩
    funext g
    have hΔ := ΔGL_ne_zero g
    simp only [Pi.add_apply, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
      Dp, MvPolynomial.eval_sub, MvPolynomial.eval_X, vec4_0, vec4_1, vec4_2, vec4_3, ΔGL_inv]
    change _ = (_ * (ΔGL g) ^ k2 + _ * (ΔGL g) ^ k1) * (ΔGL g)⁻¹ ^ (k1 + k2)
    simp only [add_mul, pow_add, inv_pow]
    field_simp [pow_ne_zero k1 hΔ, pow_ne_zero k2 hΔ]
  | mul _ _ _ _ hx hy =>
    rcases hx with ⟨P1, k1, rfl⟩; rcases hy with ⟨P2, k2, rfl⟩
    refine ⟨P1 * P2, k1 + k2, ?_⟩
    funext g
    simp only [Pi.mul_apply, MvPolynomial.eval_mul, pow_add]
    ring

private lemma ψGL_surjective : Function.Surjective ψGL := by
  intro f
  obtain ⟨P, k, hPk⟩ := regularGL2_rep f.val.val f.val.property
  -- Make exponent even: 2 * m
  let Dp : MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2
  obtain ⟨Q, m, hQm⟩ : ∃ (Q : MvPolynomial (Fin 4) ℂ) (m : ℕ),
      f.val.val = fun g =>
        MvPolynomial.eval ![entryGL 0 0 g, entryGL 0 1 g, entryGL 1 0 g, entryGL 1 1 g] Q *
          uGL_inv g ^ m := by
    by_cases he : Even k
    · rcases he with ⟨m, rfl⟩
      refine ⟨P, m, ?_⟩
      funext g; rw [hPk]; simp only [uGL_inv, ← pow_mul, two_mul]
    · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
      refine ⟨P * Dp, m + 1, ?_⟩
      funext g; rw [hPk]
      have hΔ := ΔGL_ne_zero g
      simp only [uGL_inv, ΔGL_inv, Dp, MvPolynomial.eval_mul, MvPolynomial.eval_sub,
        MvPolynomial.eval_X, vec4_0, vec4_1, vec4_2, vec4_3]
      change _ * (ΔGL g)⁻¹ ^ (2 * m + 1) = _ * ΔGL g * ((ΔGL g)⁻¹ ^ 2) ^ (m + 1)
      have hmul : ΔGL g * ((ΔGL g)⁻¹ ^ (2 * m + 1) * (ΔGL g)⁻¹) = (ΔGL g)⁻¹ ^ (2 * m + 1) := by
        rw [← mul_assoc, mul_comm (ΔGL g), mul_assoc, mul_inv_cancel₀ hΔ, mul_one]
      conv_rhs => rw [← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ, mul_assoc, hmul]
  let qFun : GLC 2 → ℂ := fun g =>
    MvPolynomial.eval ![entryGL 0 0 g, entryGL 0 1 g, entryGL 1 0 g, entryGL 1 1 g] Q
  have hq_inv : ∀ (g : GLC 2) (h : ρStd.range), qFun (g * h.val) = qFun g := by
    intro g h
    have hf := f.property g h
    have hu := uGL_inv_fixed g h
    have h1 : qFun (g * h.val) = f.val.val (g * h.val) * uGL (g * h.val) ^ m := by
      have hg := congrFun hQm (g * h.val)
      have hΔ := ΔGL_ne_zero (g * h.val)
      have hcancel : uGL_inv (g * h.val) ^ m * uGL (g * h.val) ^ m = 1 := by
        rw [← mul_pow]; simp only [uGL_inv, uGL, ΔGL_inv, ← mul_pow, inv_mul_cancel₀ hΔ, one_pow]
      change qFun (g * h.val) = _
      rw [hg, mul_assoc, hcancel, mul_one]
    have h2 : qFun g = f.val.val g * uGL g ^ m := by
      have hg := congrFun hQm g
      have hΔ := ΔGL_ne_zero g
      have hcancel : uGL_inv g ^ m * uGL g ^ m = 1 := by
        rw [← mul_pow]; simp only [uGL_inv, uGL, ΔGL_inv, ← mul_pow, inv_mul_cancel₀ hΔ, one_pow]
      change qFun g = _
      rw [hg, mul_assoc, hcancel, mul_one]
    rw [h1, h2, hf, hu]
  have hq_inExt : inB0Ext qFun := by
    have havg : qFun = (1 / 3 : ℂ) • ∑ d ∈ Q.support,
        (Q.coeff d * (if (d 0 + d 2 + 2 * (d 1 + d 3)) % 3 = 0 then (3 : ℂ) else 0)) •
        (entryGL 0 0 ^ d 0 * entryGL 0 1 ^ d 1 * entryGL 1 0 ^ d 2 * entryGL 1 1 ^ d 3) := by
      funext g
      have h0 := hq_inv g ⟨1, 1, map_one ρStd⟩
      have h1 := hq_inv g ⟨σ0, permR, rfl⟩
      have h2 := hq_inv g ⟨σ0 ^ 2, permR ^ 2, rfl⟩
      have hsum3 : qFun g = (1 / 3 : ℂ) * (qFun g + qFun (g * σ0) + qFun (g * σ0 ^ 2)) := by
        rw [h1, h2]; ring
      rw [hsum3]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
      congr 1
      have heval : ∀ x : GLC 2, qFun x = ∑ d ∈ Q.support,
          Q.coeff d * (entryGL 0 0 x ^ d 0 * entryGL 0 1 x ^ d 1 *
            entryGL 1 0 x ^ d 2 * entryGL 1 1 x ^ d 3) := by
        intro x
        simp only [qFun, MvPolynomial.eval_eq']
        apply Finset.sum_congr rfl
        intro d _
        rw [Fin.prod_univ_four]
        rfl
      rw [heval g, heval (g * σ0), heval (g * σ0 ^ 2), ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      obtain ⟨s00, s01, s10, s11⟩ := mul_σ0_entries g
      have s2 : entryGL 0 0 (g * σ0 ^ 2) = entryGL 0 0 g * ω ^ 2 ∧
          entryGL 0 1 (g * σ0 ^ 2) = entryGL 0 1 g * ω ∧
          entryGL 1 0 (g * σ0 ^ 2) = entryGL 1 0 g * ω ^ 2 ∧
          entryGL 1 1 (g * σ0 ^ 2) = entryGL 1 1 g * ω := by
        rw [sq, ← mul_assoc]
        obtain ⟨t00, t01, t10, t11⟩ := mul_σ0_entries (g * σ0)
        rw [t00, t01, t10, t11, s00, s01, s10, s11]
        refine ⟨by ring, ?_, by ring, ?_⟩
        · linear_combination entryGL 0 1 g * ω * hω_cube
        · linear_combination entryGL 1 1 g * ω * hω_cube
      rw [s00, s01, s10, s11, s2.1, s2.2.1, s2.2.2.1, s2.2.2.2]
      have hω1 : ω ^ d 0 * (ω ^ 2) ^ d 1 * ω ^ d 2 * (ω ^ 2) ^ d 3 =
          ω ^ (d 0 + d 2 + 2 * (d 1 + d 3)) := by
        simp only [← pow_mul, ← pow_add]; congr 1; ring
      have hω2 : (ω ^ 2) ^ d 0 * ω ^ d 1 * (ω ^ 2) ^ d 2 * ω ^ d 3 =
          (ω ^ 2) ^ (d 0 + d 2 + 2 * (d 1 + d 3)) := by
        have h4 : ω ^ 4 = ω := by linear_combination ω * hω_cube
        have hpow : (ω ^ 2) ^ (2 * (d 1 + d 3)) = ω ^ (d 1 + d 3) := by
          rw [← pow_mul, show 2 * (2 * (d 1 + d 3)) = 4 * (d 1 + d 3) by ring,
            pow_mul, h4]
        calc (ω ^ 2) ^ d 0 * ω ^ d 1 * (ω ^ 2) ^ d 2 * ω ^ d 3
            = (ω ^ 2) ^ (d 0 + d 2) * ω ^ (d 1 + d 3) := by rw [pow_add, pow_add]; ring
          _ = (ω ^ 2) ^ (d 0 + d 2) * (ω ^ 2) ^ (2 * (d 1 + d 3)) := by rw [hpow]
          _ = (ω ^ 2) ^ (d 0 + d 2 + 2 * (d 1 + d 3)) := by rw [← pow_add]
      have havg_d := ω_avg (d 0 + d 2 + 2 * (d 1 + d 3))
      calc Q.coeff d * (entryGL 0 0 g ^ d 0 * entryGL 0 1 g ^ d 1 * entryGL 1 0 g ^ d 2 * entryGL 1 1 g ^ d 3) +
            Q.coeff d * ((entryGL 0 0 g * ω) ^ d 0 * (entryGL 0 1 g * ω ^ 2) ^ d 1 *
              (entryGL 1 0 g * ω) ^ d 2 * (entryGL 1 1 g * ω ^ 2) ^ d 3) +
            Q.coeff d * ((entryGL 0 0 g * ω ^ 2) ^ d 0 * (entryGL 0 1 g * ω) ^ d 1 *
              (entryGL 1 0 g * ω ^ 2) ^ d 2 * (entryGL 1 1 g * ω) ^ d 3)
          = Q.coeff d * (1 + ω ^ (d 0 + d 2 + 2 * (d 1 + d 3)) +
              (ω ^ 2) ^ (d 0 + d 2 + 2 * (d 1 + d 3))) *
              (entryGL 0 0 g ^ d 0 * entryGL 0 1 g ^ d 1 * entryGL 1 0 g ^ d 2 * entryGL 1 1 g ^ d 3) := by
              rw [← hω1, ← hω2]; simp only [mul_pow]; ring
        _ = Q.coeff d * (if (d 0 + d 2 + 2 * (d 1 + d 3)) % 3 = 0 then (3 : ℂ) else 0) *
              (entryGL 0 0 g ^ d 0 * entryGL 0 1 g ^ d 1 * entryGL 1 0 g ^ d 2 * entryGL 1 1 g ^ d 3) := by
              rw [havg_d]
    rw [havg]
    apply inB0Ext_smul
    induction Q.support using Finset.cons_induction with
    | empty => simpa using inB0Ext_zero
    | cons d s hd ih =>
      rw [Finset.sum_cons]
      apply inB0Ext_add _ ih
      by_cases hdiv : (d 0 + d 2 + 2 * (d 1 + d 3)) % 3 = 0
      · apply inB0Ext_smul
        have hmod : (d 0 + d 2) % 3 = (d 1 + d 3) % 3 := by omega
        exact monoid_induction inB0Ext inB0Ext_one (fun _ _ => inB0Ext_mul)
          (entryGL 0 0) (entryGL 0 1) (entryGL 1 0) (entryGL 1 1)
          ab_inB0Ext ad_inB0Ext bc_inB0Ext cd_inB0Ext
          a3_inB0Ext a2c_inB0Ext ac2_inB0Ext c3_inB0Ext
          b3_inB0Ext b2d_inB0Ext bd2_inB0Ext d3_inB0Ext
          (d 0 + d 2 + d 1 + d 3) (d 0) (d 2) (d 1) (d 3) rfl hmod
      · simp [hdiv]; exact inB0Ext_zero
  rcases hq_inExt with ⟨b0, b1, hb0, hb1, hqeq⟩
  have hb1_zero : b1 = 0 := by
    funext g
    have hτ := hq_inv g ⟨τ0, permT, rfl⟩
    rw [hqeq] at hτ
    simp only [Pi.add_apply, Pi.mul_apply, B0GL_τ0_inv hb0, B0GL_τ0_inv hb1, ΔGL_mul_τ0] at hτ
    have h2 : 2 * b1 g * ΔGL g = 0 := by linear_combination -hτ
    have hΔ := ΔGL_ne_zero g
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    rcases mul_eq_zero.mp h2 with h | h
    · exact (mul_eq_zero.mp h).resolve_left h2ne
    · exact absurd h hΔ
  have hqB0 : qFun ∈ B0GL := by
    rw [hqeq, hb1_zero, zero_mul, add_zero]; exact hb0
  have hfB0 : f.val.val ∈ B0GL := by
    have : f.val.val = qFun * uGL_inv ^ m := by
      funext g; exact congrFun hQm g
    rw [this]
    exact mul_mem hqB0 (pow_mem u_inv_mem_B0 m)
  obtain ⟨y, hy⟩ := B0GL_le_range f.val.val hfB0
  exact ⟨y, Subtype.ext (Subtype.ext hy)⟩

-- Surjectivity of Φ_std onto {D ≠ 0}
private lemma ΦGL_surjective (x : Fin 4 → ℂ) (hx : discEval x ≠ 0) :
    ∃ g : GLC 2, ![x0GL g, x1GL g, x2GL g, x3GL g] = x := by
  set u : ℂ := (discEval x)⁻¹
  have hu : u ≠ 0 := inv_ne_zero hx
  obtain ⟨Δ, hΔ2⟩ := exists_pow_eq_complex u (by norm_num : 0 < 2)
  have hΔ : Δ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hΔ2; exact hu hΔ2.symm
  have hD : (u * x 0 * (u * x 3) - u * x 1 * (u * x 2)) ^ 2 -
      4 * (u * x 0 * (u * x 2) - (u * x 1) ^ 2) * (u * x 1 * (u * x 3) - (u * x 2) ^ 2) = Δ ^ 6 := by
    have hdx : (x 0 * x 3 - x 1 * x 2) ^ 2 - 4 * (x 0 * x 2 - x 1 ^ 2) * (x 1 * x 3 - x 2 ^ 2) =
        discEval x := by
      simp [discEval, discPoly]
    have hu3 : u ^ 4 * discEval x = u ^ 3 := by
      simp only [u]; field_simp [hx]
    calc (u * x 0 * (u * x 3) - u * x 1 * (u * x 2)) ^ 2 -
          4 * (u * x 0 * (u * x 2) - (u * x 1) ^ 2) * (u * x 1 * (u * x 3) - (u * x 2) ^ 2)
        = u ^ 4 * ((x 0 * x 3 - x 1 * x 2) ^ 2 -
            4 * (x 0 * x 2 - x 1 ^ 2) * (x 1 * x 3 - x 2 ^ 2)) := by ring
      _ = u ^ 4 * discEval x := by rw [hdx]
      _ = u ^ 3 := hu3
      _ = (Δ ^ 2) ^ 3 := by rw [hΔ2]
      _ = Δ ^ 6 := by ring
  obtain ⟨a, b, c, d, hdet, hp0, hp1, hp2, hp3⟩ :=
    exists_mat2_of_disc (u * x 0) (u * x 1) (u * x 2) (u * x 3) Δ hΔ hD
  let g : GLC 2 := mkGL2 a b c d (by rw [hdet]; exact hΔ)
  refine ⟨g, ?_⟩
  have hΔg : ΔGL g = Δ := hdet
  have huinv : uGL_inv g = u⁻¹ := by
    simp only [uGL_inv, ΔGL_inv, hΔg, ← hΔ2, inv_pow]
  funext i
  fin_cases i
  · change (a ^ 3 + b ^ 3) * uGL_inv g = x 0
    rw [hp0, huinv]; field_simp [hu]
  · change (a ^ 2 * c + b ^ 2 * d) * uGL_inv g = x 1
    rw [hp1, huinv]; field_simp [hu]
  · change (a * c ^ 2 + b * d ^ 2) * uGL_inv g = x 2
    rw [hp2, huinv]; field_simp [hu]
  · change (c ^ 3 + d ^ 3) * uGL_inv g = x 3
    rw [hp3, huinv]; field_simp [hu]

-- Helper: clear variable X 4 from a polynomial in Fin 5 modulo (X 4 * discPoly5 - 1)
private lemma clear_X4 (P : MvPolynomial (Fin 5) ℂ) :
    ∃ (N : ℕ) (G : MvPolynomial (Fin 4) ℂ),
      discPoly5 ^ N * P - MvPolynomial.rename Fin.castSucc G ∈
        Ideal.span ({MvPolynomial.X 4 * discPoly5 - 1} : Set (MvPolynomial (Fin 5) ℂ)) := by
  let I : Ideal (MvPolynomial (Fin 5) ℂ) := Ideal.span {MvPolynomial.X 4 * discPoly5 - 1}
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, MvPolynomial.C c, by simp⟩
  | add p q hp hq =>
    rcases hp with ⟨N1, G1, h1⟩; rcases hq with ⟨N2, G2, h2⟩
    refine ⟨N1 + N2, discPoly ^ N2 * G1 + discPoly ^ N1 * G2, ?_⟩
    have heq : discPoly5 ^ (N1 + N2) * (p + q) -
        MvPolynomial.rename Fin.castSucc (discPoly ^ N2 * G1 + discPoly ^ N1 * G2) =
        discPoly5 ^ N2 * (discPoly5 ^ N1 * p - MvPolynomial.rename Fin.castSucc G1) +
        discPoly5 ^ N1 * (discPoly5 ^ N2 * q - MvPolynomial.rename Fin.castSucc G2) := by
      simp only [map_add, map_mul, map_pow, discPoly5, pow_add]; ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  | mul_X p i hp =>
    rcases hp with ⟨N, G, hG⟩
    refine Fin.lastCases ?_ ?_ i
    · refine ⟨N + 1, G, ?_⟩
      have hgen : MvPolynomial.X 4 * discPoly5 - 1 ∈ I := Ideal.subset_span rfl
      have heq : discPoly5 ^ (N + 1) * (p * MvPolynomial.X (Fin.last 4)) -
          MvPolynomial.rename Fin.castSucc G =
          (discPoly5 ^ N * p - MvPolynomial.rename Fin.castSucc G) +
          (discPoly5 ^ N * p) * (MvPolynomial.X 4 * discPoly5 - 1) := by
        have h4 : Fin.last 4 = (4 : Fin 5) := rfl
        rw [h4, pow_succ]; ring
      rw [heq]
      exact Ideal.add_mem _ hG (Ideal.mul_mem_left _ _ hgen)
    · intro j
      refine ⟨N, G * MvPolynomial.X j, ?_⟩
      have heq : discPoly5 ^ N * (p * MvPolynomial.X j.castSucc) -
          MvPolynomial.rename Fin.castSucc (G * MvPolynomial.X j) =
          (discPoly5 ^ N * p - MvPolynomial.rename Fin.castSucc G) *
            MvPolynomial.X j.castSucc := by
        simp only [map_mul, MvPolynomial.rename_X]; ring
      rw [heq]
      exact Ideal.mul_mem_right _ _ hG

private lemma discPoly_ne_zero : discPoly ≠ 0 := by
  intro h0
  have h1 : discEval ![1, 0, 0, 1] = 0 := by
    change MvPolynomial.eval ![1, 0, 0, 1] discPoly = 0
    rw [h0, map_zero]
  rw [discEval_vec4] at h1
  norm_num at h1

private lemma ψGL_injective : Function.Injective ψGL := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro y hy
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨N, G, hNG⟩ := clear_X4 P
  have hG_eval : ∀ x : Fin 4 → ℂ, discEval x ≠ 0 → MvPolynomial.eval x G = 0 := by
    intro x hx
    obtain ⟨g, hg⟩ := ΦGL_surjective x hx
    have h0 : (ψGL (Ideal.Quotient.mk _ (discPoly5 ^ N * P - MvPolynomial.rename Fin.castSucc G))).val.val g = 0 := by
      have : Ideal.Quotient.mk _ (discPoly5 ^ N * P - MvPolynomial.rename Fin.castSucc G) =
          (0 : BinaryCubicOpenRing) := (Ideal.Quotient.eq_zero_iff_mem).mpr hNG
      rw [this, map_zero]; rfl
    have hP0 : (ψGL (Ideal.Quotient.mk _ P)).val.val g = 0 := by rw [hy]; rfl
    have hsub : (ψGL (Ideal.Quotient.mk _ (discPoly5 ^ N * P - MvPolynomial.rename Fin.castSucc G))).val.val g =
        (ψGL (Ideal.Quotient.mk _ (discPoly5 ^ N))).val.val g * (ψGL (Ideal.Quotient.mk _ P)).val.val g -
        (ψGL (Ideal.Quotient.mk _ (MvPolynomial.rename Fin.castSucc G))).val.val g := by
      simp only [map_sub, map_mul]; rfl
    rw [hsub, hP0, mul_zero, zero_sub, neg_eq_zero] at h0
    have hGeq : (ψGL (Ideal.Quotient.mk _ (MvPolynomial.rename Fin.castSucc G))).val.val g =
        MvPolynomial.eval ![x0GL g, x1GL g, x2GL g, x3GL g] G := by
      change (ψGLRaw (MvPolynomial.rename Fin.castSucc G)).val.val g = _
      rw [ψGLRaw_eval, MvPolynomial.eval_rename]
      have hvec : ![x0GL g, x1GL g, x2GL g, x3GL g, uGL g] ∘ Fin.castSucc =
          ![x0GL g, x1GL g, x2GL g, x3GL g] := by
        funext i; fin_cases i <;> rfl
      rw [hvec]
    rw [hGeq, hg] at h0
    exact h0
  have hGD_zero : G * discPoly = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero, MvPolynomial.eval_mul]
    by_cases hx : discEval x = 0
    · change MvPolynomial.eval x G * discEval x = 0
      rw [hx, mul_zero]
    · rw [hG_eval x hx, zero_mul]
  have hG0 : G = 0 := (mul_eq_zero.mp hGD_zero).resolve_right discPoly_ne_zero
  rw [hG0, map_zero, sub_zero] at hNG
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hgen : MvPolynomial.X 4 * discPoly5 - 1 ∈
      Ideal.span ({MvPolynomial.X 4 * discPoly5 - 1} : Set (MvPolynomial (Fin 5) ℂ)) :=
    Ideal.subset_span rfl
  have hpow : (MvPolynomial.X 4 * discPoly5) ^ N - 1 ∈
      Ideal.span ({MvPolynomial.X 4 * discPoly5 - 1} : Set (MvPolynomial (Fin 5) ℂ)) := by
    obtain ⟨R, hR⟩ := sub_dvd_pow_sub_pow (MvPolynomial.X 4 * discPoly5) 1 N
    rw [one_pow] at hR
    rw [hR]
    exact Ideal.mul_mem_right _ _ hgen
  have hPmem : P = MvPolynomial.X 4 ^ N * (discPoly5 ^ N * P) -
      ((MvPolynomial.X 4 * discPoly5) ^ N - 1) * P := by
    rw [mul_pow]; ring
  rw [hPmem]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hNG) (Ideal.mul_mem_right _ _ hpow)

private def eGLStd : BinaryCubicOpenRing ≃ₐ[ℂ] invariantsGL ρStd.range :=
  AlgEquiv.ofBijective ψGL ⟨ψGL_injective, ψGL_surjective⟩

-- Conjugation equivalence for arbitrary faithful ρ : S₃ ↪ GL(2, ℂ)
private def rightTranslateGLAlgEquiv (ρ : Equiv.Perm (Fin 3) →* GLC 2) (P : GLC 2)
    (hP : ∀ σ, ρ σ = P * ρStd σ * P⁻¹) :
    invariantsGL ρStd.range ≃ₐ[ℂ] invariantsGL ρ.range where
  toFun f := ⟨⟨fun g => f.val.val (g * P), rightTranslateGL P f.val.val f.val.property⟩, by
    rintro g ⟨_, σ, rfl⟩
    change f.val.val (g * ρ σ * P) = f.val.val (g * P)
    rw [hP σ]
    have heq : g * (P * ρStd σ * P⁻¹) * P = (g * P) * ρStd σ := by group
    rw [heq]
    exact f.property (g * P) ⟨ρStd σ, σ, rfl⟩⟩
  invFun f := ⟨⟨fun g => f.val.val (g * P⁻¹), rightTranslateGL P⁻¹ f.val.val f.val.property⟩, by
    rintro g ⟨_, σ, rfl⟩
    change f.val.val (g * ρStd σ * P⁻¹) = f.val.val (g * P⁻¹)
    have heq : g * ρStd σ * P⁻¹ = (g * P⁻¹) * ρ σ := by rw [hP σ]; group
    rw [heq]
    exact f.property (g * P⁻¹) ⟨ρ σ, σ, rfl⟩⟩
  left_inv f := Subtype.ext (Subtype.ext (funext fun g => by simp [mul_assoc]))
  right_inv f := Subtype.ext (Subtype.ext (funext fun g => by simp [mul_assoc]))
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma gl2_S3_theorem (ρ : Equiv.Perm (Fin 3) →* GLC 2) (hinj : Function.Injective ρ) :
    ∃ e : BinaryCubicOpenRing ≃ₐ[ℂ] invariantsGL ρ.range,
      let Φ : GLC 2 → Fin 4 → ℂ := fun g i =>
        (e (Ideal.Quotient.mk _ (MvPolynomial.X i.castSucc))).val.val g
      (∀ g : GLC 2, discEval (Φ g) ≠ 0) ∧
      (∀ x : Fin 4 → ℂ, discEval x ≠ 0 → ∃ g : GLC 2, Φ g = x) ∧
      (∀ g₁ g₂ : GLC 2, Φ g₁ = Φ g₂ ↔ ∃ σ : Equiv.Perm (Fin 3), g₂ = g₁ * ρ σ) := by
  obtain ⟨P, hP⟩ := conj_S3_in_GL2 ρ hinj
  let e := eGLStd.trans (rightTranslateGLAlgEquiv ρ P hP)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro g
    dsimp only
    have hΦ : (fun i : Fin 4 => (e (Ideal.Quotient.mk _ (MvPolynomial.X i.castSucc))).val.val g) =
        ![x0GL (g * P), x1GL (g * P), x2GL (g * P), x3GL (g * P)] := by
      funext i; exact ψGL_X i (g * P)
    rw [hΦ, discEval_xGL]
    exact pow_ne_zero 2 (inv_ne_zero (ΔGL_ne_zero (g * P)))
  · intro x hx
    obtain ⟨g0, hg0⟩ := ΦGL_surjective x hx
    refine ⟨g0 * P⁻¹, ?_⟩
    funext i
    change (ψGL (Ideal.Quotient.mk _ (MvPolynomial.X i.castSucc))).val.val (g0 * P⁻¹ * P) = x i
    rw [inv_mul_cancel_right, ψGL_X i g0]
    exact congrFun hg0 i
  · intro g1 g2
    constructor
    · intro hΦ
      have h12 : ![x0GL (g1 * P), x1GL (g1 * P), x2GL (g1 * P), x3GL (g1 * P)] =
          ![x0GL (g2 * P), x1GL (g2 * P), x2GL (g2 * P), x3GL (g2 * P)] := by
        funext i
        have hi := congrFun hΦ i
        change (ψGL (Ideal.Quotient.mk _ (MvPolynomial.X i.castSucc))).val.val (g1 * P) =
          (ψGL (Ideal.Quotient.mk _ (MvPolynomial.X i.castSucc))).val.val (g2 * P) at hi
        rwa [ψGL_X, ψGL_X] at hi
      have hu12 : uGL (g1 * P) = uGL (g2 * P) := by
        have hd : discEval ![x0GL (g1 * P), x1GL (g1 * P), x2GL (g1 * P), x3GL (g1 * P)] =
            discEval ![x0GL (g2 * P), x1GL (g2 * P), x2GL (g2 * P), x3GL (g2 * P)] :=
          congrArg discEval h12
        have h1 := disc_mul_uGL (g1 * P)
        have h2 := disc_mul_uGL (g2 * P)
        have hne : discEval ![x0GL (g1 * P), x1GL (g1 * P), x2GL (g1 * P), x3GL (g1 * P)] ≠ 0 := by
          rw [discEval_xGL]; exact pow_ne_zero 2 (inv_ne_zero (ΔGL_ne_zero (g1 * P)))
        rw [← hd] at h2
        exact mul_right_cancel₀ hne (h1.trans h2.symm)
      have hall : ∀ f : invariantsGL ρStd.range, f.val.val (g1 * P) = f.val.val (g2 * P) := by
        intro f
        obtain ⟨y, rfl⟩ := ψGL_surjective f
        obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
        change (ψGLRaw Q).val.val (g1 * P) = (ψGLRaw Q).val.val (g2 * P)
        rw [ψGLRaw_eval, ψGLRaw_eval]
        have hvec : ![x0GL (g1 * P), x1GL (g1 * P), x2GL (g1 * P), x3GL (g1 * P), uGL (g1 * P)] =
            ![x0GL (g2 * P), x1GL (g2 * P), x2GL (g2 * P), x3GL (g2 * P), uGL (g2 * P)] := by
          funext i
          fin_cases i
          · exact congrFun h12 0
          · exact congrFun h12 1
          · exact congrFun h12 2
          · exact congrFun h12 3
          · exact hu12
        rw [hvec]
      obtain ⟨⟨_, σ, rfl⟩, hcos⟩ := separateGL ρStd.range (g1 * P) (g2 * P) hall
      refine ⟨σ, ?_⟩
      calc g2 = (g2 * P) * P⁻¹ := by group
        _ = (g1 * P * ρStd σ) * P⁻¹ := by rw [hcos]
        _ = g1 * (P * ρStd σ * P⁻¹) := by group
        _ = g1 * ρ σ := by rw [hP σ]
    · rintro ⟨σ, rfl⟩
      funext i
      exact (e (Ideal.Quotient.mk _ (MvPolynomial.X i.castSucc))).property g1 ⟨ρ σ, σ, rfl⟩ |>.symm

/-! Part 6: Explicit isomorphism for SL(2, ℂ)/A₃ -/

private def p0SL (g : SLC 2) : ℂ := entrySL 0 0 g ^ 3 + entrySL 0 1 g ^ 3
private def p1SL (g : SLC 2) : ℂ := entrySL 0 0 g ^ 2 * entrySL 1 0 g + entrySL 0 1 g ^ 2 * entrySL 1 1 g
private def p2SL (g : SLC 2) : ℂ := entrySL 0 0 g * entrySL 1 0 g ^ 2 + entrySL 0 1 g * entrySL 1 1 g ^ 2
private def p3SL (g : SLC 2) : ℂ := entrySL 1 0 g ^ 3 + entrySL 1 1 g ^ 3

private lemma sl2_det_eq (g : SLC 2) :
    entrySL 0 0 g * entrySL 1 1 g - entrySL 0 1 g * entrySL 1 0 g = 1 := by
  have h : g.val.det = 1 := g.property
  rw [Matrix.det_fin_two] at h
  exact h

private lemma p0SL_mem : p0SL ∈ regularSL 2 :=
  add_mem (pow_mem (coordSL 0 0) 3) (pow_mem (coordSL 0 1) 3)
private lemma p1SL_mem : p1SL ∈ regularSL 2 :=
  add_mem (mul_mem (pow_mem (coordSL 0 0) 2) (coordSL 1 0))
    (mul_mem (pow_mem (coordSL 0 1) 2) (coordSL 1 1))
private lemma p2SL_mem : p2SL ∈ regularSL 2 :=
  add_mem (mul_mem (coordSL 0 0) (pow_mem (coordSL 1 0) 2))
    (mul_mem (coordSL 0 1) (pow_mem (coordSL 1 1) 2))
private lemma p3SL_mem : p3SL ∈ regularSL 2 :=
  add_mem (pow_mem (coordSL 1 0) 3) (pow_mem (coordSL 1 1) 3)

private lemma mul_σ0SL_entries (g : SLC 2) :
    entrySL 0 0 (g * σ0SL) = entrySL 0 0 g * ω ∧
    entrySL 0 1 (g * σ0SL) = entrySL 0 1 g * ω ^ 2 ∧
    entrySL 1 0 (g * σ0SL) = entrySL 1 0 g * ω ∧
    entrySL 1 1 (g * σ0SL) = entrySL 1 1 g * ω ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (g.val * σ0SL.val) 0 0 = entrySL 0 0 g * ω
    simp [entrySL, σ0SL, mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  · change (g.val * σ0SL.val) 0 1 = entrySL 0 1 g * ω ^ 2
    simp [entrySL, σ0SL, mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  · change (g.val * σ0SL.val) 1 0 = entrySL 1 0 g * ω
    simp [entrySL, σ0SL, mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  · change (g.val * σ0SL.val) 1 1 = entrySL 1 1 g * ω ^ 2
    simp [entrySL, σ0SL, mkSL2, mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma inv_of_σ0SL (f : SLC 2 → ℂ) (hσ : ∀ g, f (g * σ0SL) = f g) :
    ∀ (g : SLC 2) (h : ρStdSL.range), f (g * h.val) = f g := by
  rintro g ⟨_, σ, rfl⟩
  change f (g * ρStdSL σ) = f g
  rcases alt3_cases σ with h | h | h
  · have : σ = 1 := Subtype.ext h; rw [this, map_one, mul_one]
  · have : ρStdSL σ = σ0SL := Subtype.ext (by
      change (ρStd σ.val).val = mat2 ω 0 0 (ω ^ 2); rw [h]; exact σ0_val)
    rw [this]; exact hσ g
  · have : ρStdSL σ = σ0SL * σ0SL := Subtype.ext (by
      change (ρStd σ.val).val = mat2 ω 0 0 (ω ^ 2) * mat2 ω 0 0 (ω ^ 2)
      rw [h]; change (σ0 ^ 2).val = _; rw [σ0_sq_val, mat2_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp only [mat2, Matrix.of_apply]
      · ring
      · ring
      · ring
      · linear_combination -ω * hω_cube)
    rw [this, ← mul_assoc, hσ, hσ]

private lemma p0SL_fixed : ∀ (g : SLC 2) (h : ρStdSL.range), p0SL (g * h.val) = p0SL g :=
  inv_of_σ0SL p0SL fun g => by
    obtain ⟨h00, h01, _, _⟩ := mul_σ0SL_entries g
    simp only [p0SL, h00, h01]
    have h6 : (ω ^ 2) ^ 3 = 1 := by linear_combination (ω ^ 3 + 1) * hω_cube
    linear_combination entrySL 0 0 g ^ 3 * hω_cube + entrySL 0 1 g ^ 3 * h6

private lemma p1SL_fixed : ∀ (g : SLC 2) (h : ρStdSL.range), p1SL (g * h.val) = p1SL g :=
  inv_of_σ0SL p1SL fun g => by
    obtain ⟨h00, h01, h10, h11⟩ := mul_σ0SL_entries g
    simp only [p1SL, h00, h01, h10, h11]
    have h6 : (ω ^ 2) ^ 3 = 1 := by linear_combination (ω ^ 3 + 1) * hω_cube
    linear_combination entrySL 0 0 g ^ 2 * entrySL 1 0 g * hω_cube +
      entrySL 0 1 g ^ 2 * entrySL 1 1 g * h6

private lemma p2SL_fixed : ∀ (g : SLC 2) (h : ρStdSL.range), p2SL (g * h.val) = p2SL g :=
  inv_of_σ0SL p2SL fun g => by
    obtain ⟨h00, h01, h10, h11⟩ := mul_σ0SL_entries g
    simp only [p2SL, h00, h01, h10, h11]
    have h6 : (ω ^ 2) ^ 3 = 1 := by linear_combination (ω ^ 3 + 1) * hω_cube
    linear_combination entrySL 0 0 g * entrySL 1 0 g ^ 2 * hω_cube +
      entrySL 0 1 g * entrySL 1 1 g ^ 2 * h6

private lemma p3SL_fixed : ∀ (g : SLC 2) (h : ρStdSL.range), p3SL (g * h.val) = p3SL g :=
  inv_of_σ0SL p3SL fun g => by
    obtain ⟨_, _, h10, h11⟩ := mul_σ0SL_entries g
    simp only [p3SL, h10, h11]
    have h6 : (ω ^ 2) ^ 3 = 1 := by linear_combination (ω ^ 3 + 1) * hω_cube
    linear_combination entrySL 1 0 g ^ 3 * hω_cube + entrySL 1 1 g ^ 3 * h6

private def genSLVec : Fin 4 → invariantsSL ρStdSL.range
  | 0 => ⟨⟨p0SL, p0SL_mem⟩, p0SL_fixed⟩
  | 1 => ⟨⟨p1SL, p1SL_mem⟩, p1SL_fixed⟩
  | 2 => ⟨⟨p2SL, p2SL_mem⟩, p2SL_fixed⟩
  | 3 => ⟨⟨p3SL, p3SL_mem⟩, p3SL_fixed⟩

private lemma discEval_pSL (g : SLC 2) :
    discEval ![p0SL g, p1SL g, p2SL g, p3SL g] = 1 := by
  have hd := sl2_det_eq g
  rw [discEval_vec4]
  simp only [p0SL, p1SL, p2SL, p3SL]
  have h6 : (entrySL 0 0 g * entrySL 1 1 g - entrySL 0 1 g * entrySL 1 0 g) ^ 6 = 1 := by
    rw [hd, one_pow]
  linear_combination h6

private def ψSLRaw : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] invariantsSL ρStdSL.range :=
  MvPolynomial.aeval genSLVec

private lemma ψSLRaw_eval (P : MvPolynomial (Fin 4) ℂ) (g : SLC 2) :
    (ψSLRaw P).val.val g = MvPolynomial.eval ![p0SL g, p1SL g, p2SL g, p3SL g] P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [ψSLRaw, MvPolynomial.aeval_C, MvPolynomial.eval_C]; rfl
  | add p q hp hq =>
    simp only [ψSLRaw, map_add] at hp hq ⊢
    exact congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    simp only [ψSLRaw, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at hp ⊢
    have hmul : (MvPolynomial.aeval genSLVec p * genSLVec i).val.val g =
        (MvPolynomial.aeval genSLVec p).val.val g * (genSLVec i).val.val g := rfl
    rw [hmul, hp]
    congr 1
    fin_cases i <;> rfl

private def ψSL : BinaryCubicUnitDiscRing →ₐ[ℂ] invariantsSL ρStdSL.range :=
  Ideal.Quotient.liftₐ _ ψSLRaw (by
    intro P hP
    rw [Ideal.mem_span_singleton] at hP
    rcases hP with ⟨Q, rfl⟩
    rw [map_mul]
    suffices h0 : ψSLRaw (discPoly - 1) = 0 by rw [h0, zero_mul]
    apply Subtype.ext; apply Subtype.ext; funext g
    change (ψSLRaw (discPoly - 1)).val.val g = 0
    rw [ψSLRaw_eval, map_sub, map_one]
    exact sub_eq_zero.mpr (discEval_pSL g))

private lemma ψSL_X (i : Fin 4) (g : SLC 2) :
    (ψSL (Ideal.Quotient.mk _ (MvPolynomial.X i))).val.val g =
      ![p0SL g, p1SL g, p2SL g, p3SL g] i := by
  change (ψSLRaw (MvPolynomial.X i)).val.val g = _
  rw [ψSLRaw_eval, MvPolynomial.eval_X]

private def B0SL : Subalgebra ℂ (SLC 2 → ℂ) :=
  Algebra.adjoin ℂ ({p0SL, p1SL, p2SL, p3SL} : Set (SLC 2 → ℂ))

private lemma B0SL_le_range :
    ∀ f ∈ B0SL, ∃ y : BinaryCubicUnitDiscRing, (ψSL y).val.val = f := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with rfl | rfl | rfl | rfl
    · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0), by funext x; exact ψSL_X 0 x⟩
    · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 1), by funext x; exact ψSL_X 1 x⟩
    · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 2), by funext x; exact ψSL_X 2 x⟩
    · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 3), by funext x; exact ψSL_X 3 x⟩
  | algebraMap c =>
    exact ⟨algebraMap ℂ BinaryCubicUnitDiscRing c, by funext x; rw [AlgHom.commutes]; rfl⟩
  | add _ _ _ _ hx hy =>
    rcases hx with ⟨y1, rfl⟩; rcases hy with ⟨y2, rfl⟩
    exact ⟨y1 + y2, by rw [map_add]; rfl⟩
  | mul _ _ _ _ hx hy =>
    rcases hx with ⟨y1, rfl⟩; rcases hy with ⟨y2, rfl⟩
    exact ⟨y1 * y2, by rw [map_mul]; rfl⟩

private lemma p0_mem_B0SL : p0SL ∈ B0SL := Algebra.subset_adjoin (by simp)
private lemma p1_mem_B0SL : p1SL ∈ B0SL := Algebra.subset_adjoin (by simp)
private lemma p2_mem_B0SL : p2SL ∈ B0SL := Algebra.subset_adjoin (by simp)
private lemma p3_mem_B0SL : p3SL ∈ B0SL := Algebra.subset_adjoin (by simp)

private lemma two_mem_B0SL : (2 : SLC 2 → ℂ) ∈ B0SL := by
  have : (2 : SLC 2 → ℂ) = algebraMap ℂ (SLC 2 → ℂ) 2 := funext fun _ => rfl
  rw [this]; exact B0SL.algebraMap_mem 2
private lemma three_mem_B0SL : (3 : SLC 2 → ℂ) ∈ B0SL := by
  have : (3 : SLC 2 → ℂ) = algebraMap ℂ (SLC 2 → ℂ) 3 := funext fun _ => rfl
  rw [this]; exact B0SL.algebraMap_mem 3

private lemma regularSL2_rep (f : SLC 2 → ℂ) (hf : f ∈ regularSL 2) :
    ∃ P : MvPolynomial (Fin 4) ℂ,
      f = fun g => MvPolynomial.eval ![entrySL 0 0 g, entrySL 0 1 g, entrySL 1 0 g, entrySL 1 1 g] P := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨⟨i, j⟩, rfl⟩
    fin_cases i <;> fin_cases j
    · exact ⟨MvPolynomial.X 0, by funext g; simp⟩
    · exact ⟨MvPolynomial.X 1, by funext g; simp⟩
    · exact ⟨MvPolynomial.X 2, by funext g; simp⟩
    · exact ⟨MvPolynomial.X 3, by funext g; simp⟩
  | algebraMap c => exact ⟨MvPolynomial.C c, by funext g; simp⟩
  | add _ _ _ _ hx hy =>
    rcases hx with ⟨P1, rfl⟩; rcases hy with ⟨P2, rfl⟩
    exact ⟨P1 + P2, by funext g; simp⟩
  | mul _ _ _ _ hx hy =>
    rcases hx with ⟨P1, rfl⟩; rcases hy with ⟨P2, rfl⟩
    exact ⟨P1 * P2, by funext g; simp⟩

private lemma ψSL_surjective : Function.Surjective ψSL := by
  intro f
  obtain ⟨Q, hQ⟩ := regularSL2_rep f.val.val f.val.property
  have hab : entrySL 0 0 * entrySL 0 1 ∈ B0SL := by
    have heq : entrySL 0 0 * entrySL 0 1 = p0SL * p2SL - p1SL ^ 2 := by
      funext g; have hd := sl2_det_eq g
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, p0SL, p1SL, p2SL]
      have h2 : (entrySL 0 0 g * entrySL 1 1 g - entrySL 0 1 g * entrySL 1 0 g) ^ 2 = 1 := by
        rw [hd, one_pow]
      linear_combination -entrySL 0 0 g * entrySL 0 1 g * h2
    rw [heq]; exact sub_mem (mul_mem p0_mem_B0SL p2_mem_B0SL) (pow_mem p1_mem_B0SL 2)
  have hcd : entrySL 1 0 * entrySL 1 1 ∈ B0SL := by
    have heq : entrySL 1 0 * entrySL 1 1 = p1SL * p3SL - p2SL ^ 2 := by
      funext g; have hd := sl2_det_eq g
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, p1SL, p2SL, p3SL]
      have h2 : (entrySL 0 0 g * entrySL 1 1 g - entrySL 0 1 g * entrySL 1 0 g) ^ 2 = 1 := by
        rw [hd, one_pow]
      linear_combination -entrySL 1 0 g * entrySL 1 1 g * h2
    rw [heq]; exact sub_mem (mul_mem p1_mem_B0SL p3_mem_B0SL) (pow_mem p2_mem_B0SL 2)
  have had : entrySL 0 0 * entrySL 1 1 ∈ B0SL := by
    have heq : entrySL 0 0 * entrySL 1 1 =
        algebraMap ℂ _ (1/2 : ℂ) * (p0SL * p3SL - p1SL * p2SL + 1) := by
      funext g; have hd := sl2_det_eq g
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.one_apply, p0SL, p1SL, p2SL, p3SL]
      change entrySL 0 0 g * entrySL 1 1 g = (1/2 : ℂ) * _
      have h2 : (entrySL 0 0 g * entrySL 1 1 g - entrySL 0 1 g * entrySL 1 0 g) ^ 2 = 1 := by
        rw [hd, one_pow]
      linear_combination -(1/2 : ℂ) * (entrySL 0 0 g * entrySL 1 1 g + entrySL 0 1 g * entrySL 1 0 g) * h2 +
        (1/2 : ℂ) * hd
    rw [heq]
    exact mul_mem (B0SL.algebraMap_mem _)
      (add_mem (sub_mem (mul_mem p0_mem_B0SL p3_mem_B0SL) (mul_mem p1_mem_B0SL p2_mem_B0SL))
        (one_mem B0SL))
  have hbc : entrySL 0 1 * entrySL 1 0 ∈ B0SL := by
    have heq : (entrySL 0 1 : SLC 2 → ℂ) * entrySL 1 0 = entrySL 0 0 * entrySL 1 1 - 1 := by
      funext g; have hd := sl2_det_eq g
      change entrySL 0 1 g * entrySL 1 0 g = entrySL 0 0 g * entrySL 1 1 g - 1
      linear_combination -hd
    rw [heq]
    exact sub_mem had (one_mem B0SL)
  have ha3 : entrySL 0 0 ^ 3 ∈ B0SL := by
    have heq : entrySL 0 0 ^ 3 = algebraMap ℂ _ (1/2 : ℂ) *
        (p0SL + (p0SL ^ 2 * p3SL - 3 * p0SL * p1SL * p2SL + 2 * p1SL ^ 3)) := by
      funext g; have hd := sl2_det_eq g
      change entrySL 0 0 g ^ 3 = (1/2 : ℂ) *
        (p0SL g + (p0SL g ^ 2 * p3SL g - 3 * p0SL g * p1SL g * p2SL g + 2 * p1SL g ^ 3))
      simp only [p0SL, p1SL, p2SL, p3SL]
      have h3 : (entrySL 0 0 g * entrySL 1 1 g - entrySL 0 1 g * entrySL 1 0 g) ^ 3 = 1 := by
        rw [hd, one_pow]
      linear_combination -(1/2 : ℂ) * (entrySL 0 0 g ^ 3 - entrySL 0 1 g ^ 3) * h3
    rw [heq]
    exact mul_mem (B0SL.algebraMap_mem _)
      (add_mem p0_mem_B0SL (add_mem (sub_mem (mul_mem (pow_mem p0_mem_B0SL 2) p3_mem_B0SL)
        (mul_mem (mul_mem (mul_mem three_mem_B0SL p0_mem_B0SL) p1_mem_B0SL) p2_mem_B0SL))
        (mul_mem two_mem_B0SL (pow_mem p1_mem_B0SL 3))))
  have hb3 : entrySL 0 1 ^ 3 ∈ B0SL := by
    have heq : entrySL 0 1 ^ 3 = p0SL - entrySL 0 0 ^ 3 := by
      funext g; simp [p0SL]
    rw [heq]; exact sub_mem p0_mem_B0SL ha3
  have ha2c : entrySL 0 0 ^ 2 * entrySL 1 0 ∈ B0SL := by
    have heq : entrySL 0 0 ^ 2 * entrySL 1 0 = algebraMap ℂ _ (1/2 : ℂ) *
        (p1SL + (p0SL * p1SL * p3SL - 2 * p0SL * p2SL ^ 2 + p1SL ^ 2 * p2SL)) := by
      funext g; have hd := sl2_det_eq g
      change entrySL 0 0 g ^ 2 * entrySL 1 0 g = (1/2 : ℂ) *
        (p1SL g + (p0SL g * p1SL g * p3SL g - 2 * p0SL g * p2SL g ^ 2 + p1SL g ^ 2 * p2SL g))
      simp only [p0SL, p1SL, p2SL, p3SL]
      have h3 : (entrySL 0 0 g * entrySL 1 1 g - entrySL 0 1 g * entrySL 1 0 g) ^ 3 = 1 := by
        rw [hd, one_pow]
      linear_combination -(1/2 : ℂ) * (entrySL 0 0 g ^ 2 * entrySL 1 0 g -
        entrySL 0 1 g ^ 2 * entrySL 1 1 g) * h3
    rw [heq]
    exact mul_mem (B0SL.algebraMap_mem _)
      (add_mem p1_mem_B0SL (add_mem (sub_mem (mul_mem (mul_mem p0_mem_B0SL p1_mem_B0SL) p3_mem_B0SL)
        (mul_mem (mul_mem two_mem_B0SL p0_mem_B0SL) (pow_mem p2_mem_B0SL 2)))
        (mul_mem (pow_mem p1_mem_B0SL 2) p2_mem_B0SL)))
  have hb2d : entrySL 0 1 ^ 2 * entrySL 1 1 ∈ B0SL := by
    have heq : entrySL 0 1 ^ 2 * entrySL 1 1 = p1SL - entrySL 0 0 ^ 2 * entrySL 1 0 := by
      funext g; simp [p1SL]
    rw [heq]; exact sub_mem p1_mem_B0SL ha2c
  have hac2 : entrySL 0 0 * entrySL 1 0 ^ 2 ∈ B0SL := by
    have heq : entrySL 0 0 * entrySL 1 0 ^ 2 = algebraMap ℂ _ (1/2 : ℂ) *
        (p2SL + (-p0SL * p2SL * p3SL + 2 * p1SL ^ 2 * p3SL - p1SL * p2SL ^ 2)) := by
      funext g; have hd := sl2_det_eq g
      change entrySL 0 0 g * entrySL 1 0 g ^ 2 = (1/2 : ℂ) *
        (p2SL g + (-p0SL g * p2SL g * p3SL g + 2 * p1SL g ^ 2 * p3SL g - p1SL g * p2SL g ^ 2))
      simp only [p0SL, p1SL, p2SL, p3SL]
      have h3 : (entrySL 0 0 g * entrySL 1 1 g - entrySL 0 1 g * entrySL 1 0 g) ^ 3 = 1 := by
        rw [hd, one_pow]
      linear_combination -(1/2 : ℂ) * (entrySL 0 0 g * entrySL 1 0 g ^ 2 -
        entrySL 0 1 g * entrySL 1 1 g ^ 2) * h3
    rw [heq]
    exact mul_mem (B0SL.algebraMap_mem _)
      (add_mem p2_mem_B0SL (sub_mem (add_mem (mul_mem (mul_mem (neg_mem p0_mem_B0SL) p2_mem_B0SL) p3_mem_B0SL)
        (mul_mem (mul_mem two_mem_B0SL (pow_mem p1_mem_B0SL 2)) p3_mem_B0SL))
        (mul_mem p1_mem_B0SL (pow_mem p2_mem_B0SL 2))))
  have hbd2 : entrySL 0 1 * entrySL 1 1 ^ 2 ∈ B0SL := by
    have heq : entrySL 0 1 * entrySL 1 1 ^ 2 = p2SL - entrySL 0 0 * entrySL 1 0 ^ 2 := by
      funext g; simp [p2SL]
    rw [heq]; exact sub_mem p2_mem_B0SL hac2
  have hc3 : entrySL 1 0 ^ 3 ∈ B0SL := by
    have heq : entrySL 1 0 ^ 3 = algebraMap ℂ _ (1/2 : ℂ) *
        (p3SL + (-p0SL * p3SL ^ 2 + 3 * p1SL * p2SL * p3SL - 2 * p2SL ^ 3)) := by
      funext g; have hd := sl2_det_eq g
      change entrySL 1 0 g ^ 3 = (1/2 : ℂ) *
        (p3SL g + (-p0SL g * p3SL g ^ 2 + 3 * p1SL g * p2SL g * p3SL g - 2 * p2SL g ^ 3))
      simp only [p0SL, p1SL, p2SL, p3SL]
      have h3 : (entrySL 0 0 g * entrySL 1 1 g - entrySL 0 1 g * entrySL 1 0 g) ^ 3 = 1 := by
        rw [hd, one_pow]
      linear_combination -(1/2 : ℂ) * (entrySL 1 0 g ^ 3 - entrySL 1 1 g ^ 3) * h3
    rw [heq]
    exact mul_mem (B0SL.algebraMap_mem _)
      (add_mem p3_mem_B0SL (sub_mem (add_mem (mul_mem (neg_mem p0_mem_B0SL) (pow_mem p3_mem_B0SL 2))
        (mul_mem (mul_mem (mul_mem three_mem_B0SL p1_mem_B0SL) p2_mem_B0SL) p3_mem_B0SL))
        (mul_mem two_mem_B0SL (pow_mem p2_mem_B0SL 3))))
  have hd3 : entrySL 1 1 ^ 3 ∈ B0SL := by
    have heq : entrySL 1 1 ^ 3 = p3SL - entrySL 1 0 ^ 3 := by
      funext g; simp [p3SL]
    rw [heq]; exact sub_mem p3_mem_B0SL hc3
  have hfB0 : f.val.val ∈ B0SL := by
    have havg : f.val.val = (1 / 3 : ℂ) • ∑ d ∈ Q.support,
        (Q.coeff d * (if (d 0 + d 2 + 2 * (d 1 + d 3)) % 3 = 0 then (3 : ℂ) else 0)) •
        (entrySL 0 0 ^ d 0 * entrySL 0 1 ^ d 1 * entrySL 1 0 ^ d 2 * entrySL 1 1 ^ d 3) := by
      funext g
      have h1 : ∀ x : SLC 2, f.val.val (x * σ0SL) = f.val.val x := by
        intro x
        have hmem : σ0SL ∈ ρStdSL.range := by
          refine ⟨⟨permR, permR_mem_alt3⟩, Subtype.ext ?_⟩
          change (ρStd permR).val = mat2 ω 0 0 (ω ^ 2); exact σ0_val
        exact f.property x ⟨σ0SL, hmem⟩
      have h2 : f.val.val (g * (σ0SL * σ0SL)) = f.val.val g := by
        rw [← mul_assoc, h1, h1]
      have hsum3 : f.val.val g = (1 / 3 : ℂ) *
          (f.val.val g + f.val.val (g * σ0SL) + f.val.val (g * (σ0SL * σ0SL))) := by
        rw [h1 g, h2]; ring
      rw [hsum3]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
      congr 1
      have heval : ∀ x : SLC 2, f.val.val x = ∑ d ∈ Q.support,
          Q.coeff d * (entrySL 0 0 x ^ d 0 * entrySL 0 1 x ^ d 1 *
            entrySL 1 0 x ^ d 2 * entrySL 1 1 x ^ d 3) := by
        intro x
        rw [congrFun hQ x, MvPolynomial.eval_eq']
        apply Finset.sum_congr rfl
        intro d _
        rw [Fin.prod_univ_four]
        rfl
      rw [heval g, heval (g * σ0SL), heval (g * (σ0SL * σ0SL)), ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      obtain ⟨s00, s01, s10, s11⟩ := mul_σ0SL_entries g
      have s2 : entrySL 0 0 (g * (σ0SL * σ0SL)) = entrySL 0 0 g * ω ^ 2 ∧
          entrySL 0 1 (g * (σ0SL * σ0SL)) = entrySL 0 1 g * ω ∧
          entrySL 1 0 (g * (σ0SL * σ0SL)) = entrySL 1 0 g * ω ^ 2 ∧
          entrySL 1 1 (g * (σ0SL * σ0SL)) = entrySL 1 1 g * ω := by
        rw [← mul_assoc]
        obtain ⟨t00, t01, t10, t11⟩ := mul_σ0SL_entries (g * σ0SL)
        rw [t00, t01, t10, t11, s00, s01, s10, s11]
        refine ⟨by ring, ?_, by ring, ?_⟩
        · linear_combination entrySL 0 1 g * ω * hω_cube
        · linear_combination entrySL 1 1 g * ω * hω_cube
      rw [s00, s01, s10, s11, s2.1, s2.2.1, s2.2.2.1, s2.2.2.2]
      have hω1 : ω ^ d 0 * (ω ^ 2) ^ d 1 * ω ^ d 2 * (ω ^ 2) ^ d 3 =
          ω ^ (d 0 + d 2 + 2 * (d 1 + d 3)) := by
        simp only [← pow_mul, ← pow_add]; congr 1; ring
      have hω2 : (ω ^ 2) ^ d 0 * ω ^ d 1 * (ω ^ 2) ^ d 2 * ω ^ d 3 =
          (ω ^ 2) ^ (d 0 + d 2 + 2 * (d 1 + d 3)) := by
        have h4 : ω ^ 4 = ω := by linear_combination ω * hω_cube
        have hpow : (ω ^ 2) ^ (2 * (d 1 + d 3)) = ω ^ (d 1 + d 3) := by
          rw [← pow_mul, show 2 * (2 * (d 1 + d 3)) = 4 * (d 1 + d 3) by ring, pow_mul, h4]
        calc (ω ^ 2) ^ d 0 * ω ^ d 1 * (ω ^ 2) ^ d 2 * ω ^ d 3
            = (ω ^ 2) ^ (d 0 + d 2) * ω ^ (d 1 + d 3) := by rw [pow_add, pow_add]; ring
          _ = (ω ^ 2) ^ (d 0 + d 2) * (ω ^ 2) ^ (2 * (d 1 + d 3)) := by rw [hpow]
          _ = (ω ^ 2) ^ (d 0 + d 2 + 2 * (d 1 + d 3)) := by rw [← pow_add]
      have havg_d := ω_avg (d 0 + d 2 + 2 * (d 1 + d 3))
      calc Q.coeff d * (entrySL 0 0 g ^ d 0 * entrySL 0 1 g ^ d 1 * entrySL 1 0 g ^ d 2 * entrySL 1 1 g ^ d 3) +
            Q.coeff d * ((entrySL 0 0 g * ω) ^ d 0 * (entrySL 0 1 g * ω ^ 2) ^ d 1 *
              (entrySL 1 0 g * ω) ^ d 2 * (entrySL 1 1 g * ω ^ 2) ^ d 3) +
            Q.coeff d * ((entrySL 0 0 g * ω ^ 2) ^ d 0 * (entrySL 0 1 g * ω) ^ d 1 *
              (entrySL 1 0 g * ω ^ 2) ^ d 2 * (entrySL 1 1 g * ω) ^ d 3)
          = Q.coeff d * (1 + ω ^ (d 0 + d 2 + 2 * (d 1 + d 3)) +
              (ω ^ 2) ^ (d 0 + d 2 + 2 * (d 1 + d 3))) *
              (entrySL 0 0 g ^ d 0 * entrySL 0 1 g ^ d 1 * entrySL 1 0 g ^ d 2 * entrySL 1 1 g ^ d 3) := by
              rw [← hω1, ← hω2]; simp only [mul_pow]; ring
        _ = Q.coeff d * (if (d 0 + d 2 + 2 * (d 1 + d 3)) % 3 = 0 then (3 : ℂ) else 0) *
              (entrySL 0 0 g ^ d 0 * entrySL 0 1 g ^ d 1 * entrySL 1 0 g ^ d 2 * entrySL 1 1 g ^ d 3) := by
              rw [havg_d]
    rw [havg]
    apply Subalgebra.smul_mem
    apply Subalgebra.sum_mem
    intro d _
    by_cases hdiv : (d 0 + d 2 + 2 * (d 1 + d 3)) % 3 = 0
    · apply Subalgebra.smul_mem
      have hmod : (d 0 + d 2) % 3 = (d 1 + d 3) % 3 := by omega
      exact monoid_induction (fun x => x ∈ B0SL) (one_mem B0SL) (fun _ _ => mul_mem)
        (entrySL 0 0) (entrySL 0 1) (entrySL 1 0) (entrySL 1 1)
        hab had hbc hcd ha3 ha2c hac2 hc3 hb3 hb2d hbd2 hd3
        (d 0 + d 2 + d 1 + d 3) (d 0) (d 2) (d 1) (d 3) rfl hmod
    · simp [hdiv]
  obtain ⟨y, hy⟩ := B0SL_le_range f.val.val hfB0
  exact ⟨y, Subtype.ext (Subtype.ext hy)⟩

private lemma ΦSL_surjective (x : Fin 4 → ℂ) (hx : discEval x = 1) :
    ∃ g : SLC 2, ![p0SL g, p1SL g, p2SL g, p3SL g] = x := by
  have hD : (x 0 * x 3 - x 1 * x 2) ^ 2 - 4 * (x 0 * x 2 - x 1 ^ 2) * (x 1 * x 3 - x 2 ^ 2) =
      (1 : ℂ) ^ 6 := by
    rw [one_pow]; simpa [discEval, discPoly] using hx
  obtain ⟨a, b, c, d, hdet, hp0, hp1, hp2, hp3⟩ :=
    exists_mat2_of_disc (x 0) (x 1) (x 2) (x 3) 1 one_ne_zero hD
  refine ⟨mkSL2 a b c d hdet, ?_⟩
  funext i; fin_cases i
  · exact hp0
  · exact hp1
  · exact hp2
  · exact hp3

-- Elementary injectivity of ψSL using degree-4 homogeneity of discPoly
private lemma discPoly_eval_smul (t : ℂ) (x : Fin 4 → ℂ) :
    discEval (fun i => t * x i) = t ^ 4 * discEval x := by
  simp only [discEval, discPoly, MvPolynomial.eval_sub, MvPolynomial.eval_mul,
    MvPolynomial.eval_pow, MvPolynomial.eval_X, MvPolynomial.eval_ofNat]
  ring

private lemma homogeneousComponent_eval_smul (P : MvPolynomial (Fin 4) ℂ) (m : ℕ) (t : ℂ)
    (x : Fin 4 → ℂ) :
    MvPolynomial.eval (fun i => t * x i) (MvPolynomial.homogeneousComponent m P) =
      t ^ m * MvPolynomial.eval x (MvPolynomial.homogeneousComponent m P) := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : d.sum (fun _ n => n) = m := by
    have hne : MvPolynomial.coeff d (MvPolynomial.homogeneousComponent m P) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_homogeneousComponent] at hne
    split_ifs at hne with h
    · exact h
    · exact absurd rfl hne
  have hprod : ∏ i : Fin 4, (t * x i) ^ d i = t ^ (d.sum fun _ n => n) * ∏ i : Fin 4, x i ^ d i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    simp [Finsupp.sum_fintype]
  rw [hprod, hdeg]; ring

private lemma ψSL_injective : Function.Injective ψSL := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro y hy
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hF_vanish : ∀ x : Fin 4 → ℂ, discEval x = 1 → MvPolynomial.eval x F = 0 := by
    intro x hx
    obtain ⟨g, hg⟩ := ΦSL_surjective x hx
    have h0 : (ψSL (Ideal.Quotient.mk _ F)).val.val g = 0 := by rw [hy]; rfl
    change (ψSLRaw F).val.val g = 0 at h0
    rw [ψSLRaw_eval, hg] at h0
    exact h0
  let N : ℕ := F.totalDegree + 1
  have hF_decomp : F = ∑ k ∈ Finset.range (4 * N), MvPolynomial.homogeneousComponent k F := by
    have hsum := (MvPolynomial.sum_homogeneousComponent F).symm
    conv_lhs => rw [hsum]
    apply Finset.sum_subset (Finset.range_mono (by omega : F.totalDegree + 1 ≤ 4 * N))
    intro k _ hk
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hd
    · by_contra hne
      have hsupp : d ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
      have htd : d.sum (fun _ n => n) ≤ F.totalDegree :=
        Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ n => n) hsupp
      have hd' : d.sum (fun _ n => n) = k := hd
      rw [Finset.mem_range] at hk
      omega
    · rfl
  -- Group into 4 residue classes mod 4
  let H : Fin 4 → MvPolynomial (Fin 4) ℂ := fun r =>
    ∑ j ∈ Finset.range N, MvPolynomial.homogeneousComponent (4 * j + r.val) F
  have hF_eq_H : F = H 0 + H 1 + H 2 + H 3 := by
    rw [hF_decomp]
    have hsplit : ∀ M : ℕ, ∑ k ∈ Finset.range (4 * M), MvPolynomial.homogeneousComponent k F =
        (∑ j ∈ Finset.range M, MvPolynomial.homogeneousComponent (4 * j + 0) F) +
        (∑ j ∈ Finset.range M, MvPolynomial.homogeneousComponent (4 * j + 1) F) +
        (∑ j ∈ Finset.range M, MvPolynomial.homogeneousComponent (4 * j + 2) F) +
        (∑ j ∈ Finset.range M, MvPolynomial.homogeneousComponent (4 * j + 3) F) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [show 4 * (M + 1) = (4 * M + 3) + 1 by ring, Finset.sum_range_succ,
          show 4 * M + 3 = (4 * M + 2) + 1 by ring, Finset.sum_range_succ,
          show 4 * M + 2 = (4 * M + 1) + 1 by ring, Finset.sum_range_succ,
          show 4 * M + 1 = (4 * M) + 1 by ring, Finset.sum_range_succ, ih,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [add_zero]
        ring
    exact hsplit N
  have hH_mem : ∀ r : Fin 4, H r ∈ Ideal.span ({discPoly - 1} : Set (MvPolynomial (Fin 4) ℂ)) := by
    intro r
    -- Define weighted sum W = ∑_{j < N} discPoly^(N - j) * Q_j
    let W : MvPolynomial (Fin 4) ℂ :=
      ∑ j ∈ Finset.range N, discPoly ^ (N - j) * MvPolynomial.homogeneousComponent (4 * j + r.val) F
    have hW0 : W = 0 := by
      have hWD : W * discPoly = 0 := by
        apply MvPolynomial.funext
        intro x
        rw [map_zero, MvPolynomial.eval_mul]
        by_cases hx : discEval x = 0
        · change MvPolynomial.eval x W * discEval x = 0; rw [hx, mul_zero]
        · suffices MvPolynomial.eval x W = 0 by rw [this, zero_mul]
          obtain ⟨t, ht4⟩ := exists_pow_eq_complex (discEval x)⁻¹ (by norm_num : 0 < 4)
          have ht : t ≠ 0 := by
            intro h0; rw [h0, zero_pow (by norm_num)] at ht4; exact inv_ne_zero hx ht4.symm
          have hFk : ∀ k : Fin 4, MvPolynomial.eval (fun i => (Complex.I ^ k.val * t) * x i) F = 0 := by
            intro k
            apply hF_vanish
            rw [discPoly_eval_smul, mul_pow, ← pow_mul, mul_comm k.val 4, pow_mul,
              show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num,
              one_pow, one_mul, ht4, inv_mul_cancel₀ hx]
          have hHeval : ∀ (s : Fin 4) (k : Fin 4),
              MvPolynomial.eval (fun i => (Complex.I ^ k.val * t) * x i) (H s) =
                (Complex.I ^ k.val) ^ s.val * MvPolynomial.eval (fun i => t * x i) (H s) := by
            intro s k
            simp only [H, map_sum, homogeneousComponent_eval_smul]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            have hI4j : (Complex.I ^ k.val) ^ (4 * j) = 1 := by
              rw [← pow_mul, show k.val * (4 * j) = 4 * (k.val * j) by ring, pow_mul,
                show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num,
                one_pow]
            rw [mul_pow, pow_add, hI4j, one_mul]
            ring
          have hHr_zero : MvPolynomial.eval (fun i => t * x i) (H r) = 0 := by
            have h0 := hFk 0
            have h1 := hFk 1
            have h2 := hFk 2
            have h3 := hFk 3
            rw [hF_eq_H] at h0 h1 h2 h3
            simp only [map_add, hHeval] at h0 h1 h2 h3
            have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
            have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
            have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI2]; norm_num
            set v0 := MvPolynomial.eval (fun i => t * x i) (H 0)
            set v1 := MvPolynomial.eval (fun i => t * x i) (H 1)
            set v2 := MvPolynomial.eval (fun i => t * x i) (H 2)
            set v3 := MvPolynomial.eval (fun i => t * x i) (H 3)
            have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
            simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, pow_zero, pow_one, one_mul,
              one_pow] at h0 h1 h2 h3
            have h1' : v0 + Complex.I * v1 - v2 - Complex.I * v3 = 0 := by
              linear_combination h1 - v2 * hI2 - v3 * hI3
            have h2' : v0 - v1 + v2 - v3 = 0 := by
              have h21 : (Complex.I ^ 2) ^ 2 = 1 := by rw [hI2]; norm_num
              have h23 : (Complex.I ^ 2) ^ 3 = -1 := by rw [hI2]; norm_num
              linear_combination h2 - v1 * hI2 - v2 * h21 - v3 * h23
            have h3' : v0 - Complex.I * v1 - v2 + Complex.I * v3 = 0 := by
              have h32 : (Complex.I ^ 3) ^ 2 = -1 := by rw [hI3]; linear_combination hI2
              have h33 : (Complex.I ^ 3) ^ 3 = Complex.I := by
                rw [hI3]; linear_combination -Complex.I * hI2
              linear_combination h3 - v1 * hI3 - v2 * h32 - v3 * h33
            fin_cases r
            · change v0 = 0
              have : 4 * v0 = 0 := by linear_combination h0 + h1' + h2' + h3'
              exact (mul_eq_zero.mp this).resolve_left (by norm_num)
            · change v1 = 0
              have : 4 * v1 = 0 := by
                calc 4 * v1 = (v0 + v1 + v2 + v3) - Complex.I * (v0 + Complex.I * v1 - v2 - Complex.I * v3)
                    - (v0 - v1 + v2 - v3) + Complex.I * (v0 - Complex.I * v1 - v2 + Complex.I * v3) := by
                      ring_nf; rw [hI2]; ring
                  _ = 0 := by rw [h0, h1', h2', h3']; ring
              exact (mul_eq_zero.mp this).resolve_left (by norm_num)
            · change v2 = 0
              have : 4 * v2 = 0 := by linear_combination h0 - h1' + h2' - h3'
              exact (mul_eq_zero.mp this).resolve_left (by norm_num)
            · change v3 = 0
              have : 4 * v3 = 0 := by
                calc 4 * v3 = (v0 + v1 + v2 + v3) + Complex.I * (v0 + Complex.I * v1 - v2 - Complex.I * v3)
                    - (v0 - v1 + v2 - v3) - Complex.I * (v0 - Complex.I * v1 - v2 + Complex.I * v3) := by
                      ring_nf; rw [hI2]; ring
                  _ = 0 := by rw [h0, h1', h2', h3']; ring
              exact (mul_eq_zero.mp this).resolve_left (by norm_num)
          have hW_eq : t ^ r.val * MvPolynomial.eval x W =
              (discEval x) ^ N * MvPolynomial.eval (fun i => t * x i) (H r) := by
            simp only [W, H, map_sum, map_mul, map_pow, homogeneousComponent_eval_smul]
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            have hle : j ≤ N := le_of_lt (Finset.mem_range.mp hj)
            change t ^ r.val * ((discEval x) ^ (N - j) * _) =
              (discEval x) ^ N * (t ^ (4 * j + r.val) * _)
            have hpow : (discEval x) ^ N * t ^ (4 * j + r.val) =
                t ^ r.val * (discEval x) ^ (N - j) := by
              rw [pow_add t (4 * j) r.val, pow_mul, ht4, inv_pow]
              have hsplit : (discEval x) ^ N = (discEval x) ^ (N - j) * (discEval x) ^ j := by
                rw [← pow_add, Nat.sub_add_cancel hle]
              rw [hsplit]
              field_simp [hx]
            calc t ^ r.val * ((discEval x) ^ (N - j) * MvPolynomial.eval x (MvPolynomial.homogeneousComponent (4 * j + r.val) F))
                = (t ^ r.val * (discEval x) ^ (N - j)) * MvPolynomial.eval x (MvPolynomial.homogeneousComponent (4 * j + r.val) F) := by ring
              _ = ((discEval x) ^ N * t ^ (4 * j + r.val)) * MvPolynomial.eval x (MvPolynomial.homogeneousComponent (4 * j + r.val) F) := by rw [hpow]
              _ = (discEval x) ^ N * (t ^ (4 * j + r.val) * MvPolynomial.eval x (MvPolynomial.homogeneousComponent (4 * j + r.val) F)) := by ring
          rw [hHr_zero, mul_zero] at hW_eq
          exact (mul_eq_zero.mp hW_eq).resolve_left (pow_ne_zero r.val ht)
      exact (mul_eq_zero.mp hWD).resolve_right discPoly_ne_zero
    have hdiff : H r = H r - W := by rw [hW0, sub_zero]
    rw [hdiff]
    simp only [H, W, ← Finset.sum_sub_distrib]
    apply Ideal.sum_mem
    intro j _
    have hgen : discPoly - 1 ∈ Ideal.span ({discPoly - 1} : Set (MvPolynomial (Fin 4) ℂ)) :=
      Ideal.subset_span rfl
    obtain ⟨R, hR⟩ := sub_dvd_pow_sub_pow discPoly 1 (N - j)
    rw [one_pow] at hR
    have hsub : MvPolynomial.homogeneousComponent (4 * j + r.val) F -
        discPoly ^ (N - j) * MvPolynomial.homogeneousComponent (4 * j + r.val) F =
        -(discPoly ^ (N - j) - 1) * MvPolynomial.homogeneousComponent (4 * j + r.val) F := by ring
    rw [hsub, hR]
    exact Ideal.mul_mem_right _ _ (neg_mem (Ideal.mul_mem_right _ _ hgen))
  rw [hF_eq_H]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (hH_mem 0) (hH_mem 1)) (hH_mem 2)) (hH_mem 3)

private def eSLStd : BinaryCubicUnitDiscRing ≃ₐ[ℂ] invariantsSL ρStdSL.range :=
  AlgEquiv.ofBijective ψSL ⟨ψSL_injective, ψSL_surjective⟩

private def rightTranslateSLAlgEquiv (ρ : alternatingGroup (Fin 3) →* SLC 2) (P : SLC 2)
    (hP : ∀ σ, ρ σ = P * ρStdSL σ * P⁻¹) :
    invariantsSL ρStdSL.range ≃ₐ[ℂ] invariantsSL ρ.range where
  toFun f := ⟨⟨fun g => f.val.val (g * P), rightTranslateSL P f.val.val f.val.property⟩, by
    rintro g ⟨_, σ, rfl⟩
    change f.val.val (g * ρ σ * P) = f.val.val (g * P)
    rw [hP σ]
    have heq : g * (P * ρStdSL σ * P⁻¹) * P = (g * P) * ρStdSL σ := by group
    rw [heq]
    exact f.property (g * P) ⟨ρStdSL σ, σ, rfl⟩⟩
  invFun f := ⟨⟨fun g => f.val.val (g * P⁻¹), rightTranslateSL P⁻¹ f.val.val f.val.property⟩, by
    rintro g ⟨_, σ, rfl⟩
    change f.val.val (g * ρStdSL σ * P⁻¹) = f.val.val (g * P⁻¹)
    have heq : g * ρStdSL σ * P⁻¹ = (g * P⁻¹) * ρ σ := by rw [hP σ]; group
    rw [heq]
    exact f.property (g * P⁻¹) ⟨ρ σ, σ, rfl⟩⟩
  left_inv f := Subtype.ext (Subtype.ext (funext fun g => by simp [mul_assoc]))
  right_inv f := Subtype.ext (Subtype.ext (funext fun g => by simp [mul_assoc]))
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma sl2_A3_theorem (ρ : alternatingGroup (Fin 3) →* SLC 2)
    (hinj : Function.Injective ρ) :
    ∃ e : BinaryCubicUnitDiscRing ≃ₐ[ℂ] invariantsSL ρ.range,
      let Φ : SLC 2 → Fin 4 → ℂ := fun g i =>
        (e (Ideal.Quotient.mk _ (MvPolynomial.X i))).val.val g
      (∀ g : SLC 2, discEval (Φ g) = 1) ∧
      (∀ x : Fin 4 → ℂ, discEval x = 1 → ∃ g : SLC 2, Φ g = x) ∧
      (∀ g₁ g₂ : SLC 2, Φ g₁ = Φ g₂ ↔ ∃ σ : alternatingGroup (Fin 3), g₂ = g₁ * ρ σ) := by
  obtain ⟨P, hP⟩ := conj_A3_in_SL2 ρ hinj
  let e := eSLStd.trans (rightTranslateSLAlgEquiv ρ P hP)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro g
    dsimp only
    have hΦ : (fun i : Fin 4 => (e (Ideal.Quotient.mk _ (MvPolynomial.X i))).val.val g) =
        ![p0SL (g * P), p1SL (g * P), p2SL (g * P), p3SL (g * P)] := by
      funext i; exact ψSL_X i (g * P)
    rw [hΦ]
    exact discEval_pSL (g * P)
  · intro x hx
    obtain ⟨g0, hg0⟩ := ΦSL_surjective x hx
    refine ⟨g0 * P⁻¹, ?_⟩
    funext i
    change (ψSL (Ideal.Quotient.mk _ (MvPolynomial.X i))).val.val (g0 * P⁻¹ * P) = x i
    rw [inv_mul_cancel_right, ψSL_X i g0]
    exact congrFun hg0 i
  · intro g1 g2
    constructor
    · intro hΦ
      have h12 : ![p0SL (g1 * P), p1SL (g1 * P), p2SL (g1 * P), p3SL (g1 * P)] =
          ![p0SL (g2 * P), p1SL (g2 * P), p2SL (g2 * P), p3SL (g2 * P)] := by
        funext i
        have hi := congrFun hΦ i
        change (ψSL (Ideal.Quotient.mk _ (MvPolynomial.X i))).val.val (g1 * P) =
          (ψSL (Ideal.Quotient.mk _ (MvPolynomial.X i))).val.val (g2 * P) at hi
        rwa [ψSL_X, ψSL_X] at hi
      have hall : ∀ f : invariantsSL ρStdSL.range, f.val.val (g1 * P) = f.val.val (g2 * P) := by
        intro f
        obtain ⟨y, rfl⟩ := ψSL_surjective f
        obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
        change (ψSLRaw Q).val.val (g1 * P) = (ψSLRaw Q).val.val (g2 * P)
        rw [ψSLRaw_eval, ψSLRaw_eval, h12]
      obtain ⟨⟨_, σ, rfl⟩, hcos⟩ := separateSL ρStdSL.range (g1 * P) (g2 * P) hall
      refine ⟨σ, ?_⟩
      calc g2 = (g2 * P) * P⁻¹ := by group
        _ = (g1 * P * ρStdSL σ) * P⁻¹ := by rw [hcos]
        _ = g1 * (P * ρStdSL σ * P⁻¹) := by group
        _ = g1 * ρ σ := by rw [hP σ]
    · rintro ⟨σ, rfl⟩
      funext i
      exact (e (Ideal.Quotient.mk _ (MvPolynomial.X i))).property g1 ⟨ρ σ, σ, rfl⟩ |>.symm

end
end OMA.P_mo_71771_c3

theorem OMA.solution : type_of% @OMA.S_mo_71771_c3.main :=
  ⟨⟨OMA.P_mo_71771_c3.ρStd, OMA.P_mo_71771_c3.ρStd_injective⟩,
   OMA.P_mo_71771_c3.gl2_S3_theorem,
   OMA.P_mo_71771_c3.no_S3_in_SL2,
   ⟨OMA.P_mo_71771_c3.ρStdSL, OMA.P_mo_71771_c3.ρStdSL_injective⟩,
   OMA.P_mo_71771_c3.sl2_A3_theorem,
   OMA.P_mo_71771_c3.generalGL,
   OMA.P_mo_71771_c3.generalSL⟩
