import OMAStatements.S_mo_37004_c3

/-!
Proof of `OMA.S_mo_37004_c3.main`.

The affine-cover finiteness lemmas (`finite_cubic`, `unit_cubic`, `scubic`,
`tcubic`, `onS`, `onT`) are adapted from `mo-37004-c2`.
The gluing isomorphism `Localization.Away s ≃ₐ[A] Localization.Away t` sends
`s ↦ t⁻¹` and `t ↦ s⁻¹`, proved generically for any base ring `R` and `a, b : R`.
Non-integrality of `s` over `A` is proved algebraically by mapping `A` into
`L = Localization.Away (1 - X^3 : ℂ[X])` via `x ↦ (1 - t^3)⁻¹`, `y ↦ t (1 - t^3)⁻¹`,
extending `S → Localization.Away t` via `s ↦ t⁻¹`, clearing `t^d` using injectivity
of `L → Localization.Away t`, and evaluating at `t = 0`.
-/

open Polynomial OMA.S_mo_37004_c3

namespace OMA.P_mo_37004_c3

section Finiteness

variable {R : Type} [CommRing R] {a b : R} {I : Ideal R[X]}

private theorem finite_cubic (ha : IsUnit a)
    (h : C a * X ^ 3 - C b ∈ I) : Module.Finite R (R[X] ⧸ I) := by
  obtain ⟨u, hu⟩ := ha.exists_left_inv
  have le : Ideal.span {X ^ 3 - C (u * b)} ≤ I := by
    apply (Ideal.span_singleton_le_iff_mem I).mpr
    have hm := I.mul_mem_left (C u) h
    rwa [mul_sub, ← mul_assoc, ← map_mul, hu, map_one, one_mul, ← map_mul] at hm
  let : Module.Finite R (R[X] ⧸ Ideal.span {X ^ 3 - C (u * b)}) :=
    (monic_X_pow_sub_C (u * b) (n := 3) (by norm_num)).finite_adjoinRoot
  exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ R le).toLinearMap
    (Ideal.Quotient.factor_surjective le)

private theorem unit_cubic (hb : IsUnit b)
    (h : C a * X ^ 3 - C b ∈ I) : IsUnit (Ideal.Quotient.mk I X) := by
  have he := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_sub, sub_eq_zero, map_mul, map_pow] at he
  have hu := (hb.map (C : R →+* R[X])).map (Ideal.Quotient.mk I)
  rw [← he] at hu
  exact (isUnit_pow_iff (by norm_num : 3 ≠ 0)).mp (isUnit_of_mul_isUnit_right hu)

private theorem scubic (a b : R) :
    C (a - 1) * X ^ 3 - C a ∈ sIdeal a b := by
  have h₁ : C a - C b * X ∈ sIdeal a b := Ideal.subset_span (by simp)
  have h₂ : C b - C (a - 1) * X ^ 2 ∈ sIdeal a b := Ideal.subset_span (by simp)
  convert (sIdeal a b).neg_mem ((sIdeal a b).add_mem h₁
    ((sIdeal a b).mul_mem_left X h₂)) using 1
  ring

private theorem tcubic (a b : R) :
    C a * X ^ 3 - C (a - 1) ∈ tIdeal a b := Ideal.subset_span (by simp)

private theorem onS (a b : R) (h : IsUnit (a - 1)) :
    IsUnit (Ideal.Quotient.mk (tIdeal a b) X) ∧ Module.Finite R (R[X] ⧸ sIdeal a b) :=
  ⟨unit_cubic h (tcubic a b), finite_cubic h (scubic a b)⟩

private theorem onT (a b : R) (h : IsUnit a) :
    IsUnit (Ideal.Quotient.mk (sIdeal a b) X) ∧ Module.Finite R (R[X] ⧸ tIdeal a b) :=
  ⟨unit_cubic h (scubic a b), finite_cubic h (tcubic a b)⟩

end Finiteness

section Gluing

private lemma algMap_quot {R : Type} [CommRing R] (I : Ideal R[X]) (r : R) :
    algebraMap R (R[X] ⧸ I) r = Ideal.Quotient.mk I (C r) := by
  rw [IsScalarTower.algebraMap_apply R R[X] (R[X] ⧸ I), Ideal.Quotient.algebraMap_eq,
    Polynomial.algebraMap_eq]

private theorem glue_charts_general {R : Type} [CommRing R] (a b : R) :
    ∃ e : Localization.Away (Ideal.Quotient.mk (sIdeal a b) X) ≃ₐ[R]
          Localization.Away (Ideal.Quotient.mk (tIdeal a b) X),
      e (algebraMap (R[X] ⧸ sIdeal a b) _ (Ideal.Quotient.mk (sIdeal a b) X)) *
        algebraMap (R[X] ⧸ tIdeal a b) _ (Ideal.Quotient.mk (tIdeal a b) X) = 1 := by
  let S' := R[X] ⧸ sIdeal a b
  let T' := R[X] ⧸ tIdeal a b
  let s' : S' := Ideal.Quotient.mk (sIdeal a b) X
  let t' : T' := Ideal.Quotient.mk (tIdeal a b) X
  let Ls := Localization.Away s'
  let Lt := Localization.Away t'
  have hs_rel1 : algebraMap R S' a - algebraMap R S' b * s' = 0 := by
    have h : C a - C b * X ∈ sIdeal a b := Ideal.subset_span (by simp)
    have hm := Ideal.Quotient.eq_zero_iff_mem.mpr h
    simp only [map_sub, map_mul] at hm
    rw [algMap_quot, algMap_quot]
    exact hm
  have hs_rel2 : algebraMap R S' b - algebraMap R S' (a - 1) * s' ^ 2 = 0 := by
    have h : C b - C (a - 1) * X ^ 2 ∈ sIdeal a b := Ideal.subset_span (by simp)
    have hm := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [map_sub, map_mul, map_pow] at hm
    rw [algMap_quot, algMap_quot]
    exact hm
  have ht_rel1 : algebraMap R T' b - algebraMap R T' a * t' = 0 := by
    have h : C b - C a * X ∈ tIdeal a b := Ideal.subset_span (by simp)
    have hm := Ideal.Quotient.eq_zero_iff_mem.mpr h
    simp only [map_sub, map_mul] at hm
    rw [algMap_quot, algMap_quot]
    exact hm
  have ht_rel2 : algebraMap R T' a * t' ^ 3 - algebraMap R T' (a - 1) = 0 := by
    have h : C a * X ^ 3 - C (a - 1) ∈ tIdeal a b := Ideal.subset_span (by simp)
    have hm := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [map_sub, map_mul, map_pow] at hm
    rw [algMap_quot, algMap_quot]
    exact hm
  let uS : Lsˣ := (IsLocalization.Away.algebraMap_isUnit s').unit
  let uT : Ltˣ := (IsLocalization.Away.algebraMap_isUnit t').unit
  let sL : Ls := algebraMap S' Ls s'
  let tL : Lt := algebraMap T' Lt t'
  let sInv : Ls := ↑uS⁻¹
  let tInv : Lt := ↑uT⁻¹
  have hsMul : sL * sInv = 1 := uS.mul_inv
  have htMul : tL * tInv = 1 := uT.mul_inv
  have htMul' : tInv * tL = 1 := uT.inv_mul
  -- Map S' →+* Lt sending s' ↦ tInv
  have hT1 : algebraMap R Lt b - algebraMap R Lt a * tL = 0 := by
    have h := congrArg (algebraMap T' Lt) ht_rel1
    simpa only [map_sub, map_mul, map_zero, ← IsScalarTower.algebraMap_apply] using h
  have hT2 : algebraMap R Lt a * tL ^ 3 - algebraMap R Lt (a - 1) = 0 := by
    have h := congrArg (algebraMap T' Lt) ht_rel2
    simpa only [map_sub, map_mul, map_pow, map_zero, ← IsScalarTower.algebraMap_apply] using h
  let f0 : R[X] →+* Lt := Polynomial.eval₂RingHom (algebraMap R Lt) tInv
  have hf0 : ∀ p ∈ sIdeal a b, f0 p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun c _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hp
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · simp only [f0, coe_eval₂RingHom, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X]
      linear_combination -tInv * hT1 - algebraMap R Lt a * htMul
    · simp only [f0, coe_eval₂RingHom, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
      linear_combination hT1 + tInv ^ 2 * hT2 -
        algebraMap R Lt a * tL * (1 + tL * tInv) * htMul
  let f : S' →+* Lt := Ideal.Quotient.lift (sIdeal a b) f0 hf0
  have hfs : f s' = tInv := by
    show f0 X = tInv
    simp only [f0, coe_eval₂RingHom, eval₂_X]
  have hfUnit : IsUnit (f s') := by
    rw [hfs]
    exact uT⁻¹.isUnit
  let fRing : Ls →+* Lt := IsLocalization.Away.lift s' (g := f) hfUnit
  have hfLift : ∀ z : S', fRing (algebraMap S' Ls z) = f z := fun z =>
    IsLocalization.Away.lift_eq (x := s') (g := f) hfUnit z
  let fL : Ls →ₐ[R] Lt :=
    { fRing with
      commutes' := fun r => by
        change fRing (algebraMap R Ls r) = algebraMap R Lt r
        rw [IsScalarTower.algebraMap_apply R S' Ls r, hfLift, algMap_quot]
        show f0 (C r) = algebraMap R Lt r
        simp only [f0, coe_eval₂RingHom, eval₂_C] }
  -- Map T' →+* Ls sending t' ↦ sInv
  have hS1 : algebraMap R Ls a - algebraMap R Ls b * sL = 0 := by
    have h := congrArg (algebraMap S' Ls) hs_rel1
    simpa only [map_sub, map_mul, map_zero, ← IsScalarTower.algebraMap_apply] using h
  have hS2 : algebraMap R Ls b - algebraMap R Ls (a - 1) * sL ^ 2 = 0 := by
    have h := congrArg (algebraMap S' Ls) hs_rel2
    simpa only [map_sub, map_mul, map_pow, map_zero, ← IsScalarTower.algebraMap_apply] using h
  let g0 : R[X] →+* Ls := Polynomial.eval₂RingHom (algebraMap R Ls) sInv
  have hg0 : ∀ p ∈ tIdeal a b, g0 p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun c _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hp
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · simp only [g0, coe_eval₂RingHom, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X]
      linear_combination -sInv * hS1 - algebraMap R Ls b * hsMul
    · simp only [g0, coe_eval₂RingHom, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
      linear_combination sInv ^ 3 * hS1 + sInv ^ 2 * hS2 +
        algebraMap R Ls b * sInv ^ 2 * hsMul +
        algebraMap R Ls (a - 1) * (sL * sInv + 1) * hsMul
  let g : T' →+* Ls := Ideal.Quotient.lift (tIdeal a b) g0 hg0
  have hgt : g t' = sInv := by
    show g0 X = sInv
    simp only [g0, coe_eval₂RingHom, eval₂_X]
  have hgUnit : IsUnit (g t') := by
    rw [hgt]
    exact uS⁻¹.isUnit
  let gRing : Lt →+* Ls := IsLocalization.Away.lift t' (g := g) hgUnit
  have hgLift : ∀ z : T', gRing (algebraMap T' Lt z) = g z := fun z =>
    IsLocalization.Away.lift_eq (x := t') (g := g) hgUnit z
  let gL : Lt →ₐ[R] Ls :=
    { gRing with
      commutes' := fun r => by
        change gRing (algebraMap R Lt r) = algebraMap R Ls r
        rw [IsScalarTower.algebraMap_apply R T' Lt r, hgLift, algMap_quot]
        show g0 (C r) = algebraMap R Ls r
        simp only [g0, coe_eval₂RingHom, eval₂_C] }
  -- Verify mutual inverses
  have hfsL : fL sL = tInv := by
    change fRing (algebraMap S' Ls s') = tInv
    rw [hfLift, hfs]
  have hgtL : gL tL = sInv := by
    change gRing (algebraMap T' Lt t') = sInv
    rw [hgLift, hgt]
  have hg_tInv : gL tInv = sL := by
    have h1 : gL tInv * sInv = 1 := by
      rw [← hgtL, ← map_mul, htMul', map_one]
    calc gL tInv = gL tInv * (sInv * sL) := by rw [mul_comm sInv sL, hsMul, mul_one]
      _ = (gL tInv * sInv) * sL := by rw [mul_assoc]
      _ = sL := by rw [h1, one_mul]
  have hf_sInv : fL sInv = tL := by
    have h1 : fL sInv * tInv = 1 := by
      rw [← hfsL, ← map_mul, mul_comm sInv sL, hsMul, map_one]
    calc fL sInv = fL sInv * (tInv * tL) := by rw [htMul', mul_one]
      _ = (fL sInv * tInv) * tL := by rw [mul_assoc]
      _ = tL := by rw [h1, one_mul]
  have hgf : gL.comp fL = AlgHom.id R Ls := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers s')
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext
    · intro r
      change gL (fL (algebraMap S' Ls (Ideal.Quotient.mk (sIdeal a b) (C r)))) =
        algebraMap S' Ls (Ideal.Quotient.mk (sIdeal a b) (C r))
      rw [← algMap_quot, ← IsScalarTower.algebraMap_apply R S' Ls r, fL.commutes, gL.commutes]
    · change gL (fL sL) = sL
      rw [hfsL, hg_tInv]
  have hfg : fL.comp gL = AlgHom.id R Lt := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers t')
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext
    · intro r
      change fL (gL (algebraMap T' Lt (Ideal.Quotient.mk (tIdeal a b) (C r)))) =
        algebraMap T' Lt (Ideal.Quotient.mk (tIdeal a b) (C r))
      rw [← algMap_quot, ← IsScalarTower.algebraMap_apply R T' Lt r, gL.commutes, fL.commutes]
    · change fL (gL tL) = tL
      rw [hgtL, hf_sInv]
  refine ⟨AlgEquiv.ofAlgHom fL gL hfg hgf, ?_⟩
  change fL sL * tL = 1
  rw [hfsL, htMul']

private theorem glue_charts :
    ∃ e : Localization.Away s ≃ₐ[A] Localization.Away t,
      e (algebraMap S (Localization.Away s) s) * algebraMap T (Localization.Away t) t = 1 :=
  glue_charts_general x y

end Gluing

section NonIntegrality

private theorem not_integral_s : ¬ IsIntegral A s := by
  intro hs
  obtain ⟨p, hp, hps⟩ := hs
  let f : ℂ[X] := 1 - X ^ 3
  have hf_eval0 : Polynomial.eval (0 : ℂ) f = 1 := by simp [f]
  have hf_ne : f ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at hf_eval0
    exact zero_ne_one hf_eval0
  let L := Localization.Away f
  have hleL : Submonoid.powers f ≤ nonZeroDivisors ℂ[X] := by
    rintro z ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hf_ne)
  have : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L hleL
  have hinjL : Function.Injective (algebraMap ℂ[X] L) := IsLocalization.injective L hleL
  let tL : L := algebraMap ℂ[X] L X
  have htL_ne : tL ≠ 0 := by
    intro h
    have h0 : algebraMap ℂ[X] L X = algebraMap ℂ[X] L 0 := by rw [map_zero]; exact h
    exact Polynomial.X_ne_zero (hinjL h0)
  let u : Lˣ := (IsLocalization.Away.algebraMap_isUnit f).unit
  let uInv : L := ↑u⁻¹
  have huEq : (u : L) = 1 - tL ^ 3 := by
    change algebraMap ℂ[X] L (1 - X ^ 3) = 1 - tL ^ 3
    simp [tL]
  have huMul : uInv * (1 - tL ^ 3) = 1 := by
    rw [← huEq]
    exact u.inv_mul
  -- Map α : A →ₐ[ℂ] L sending x ↦ uInv, y ↦ tL * uInv
  let α0 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L := MvPolynomial.aeval ![uInv, tL * uInv]
  have hα0 : ∀ q ∈ Ideal.span
      {(MvPolynomial.X 1 ^ 3 - MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 - 1) :
        MvPolynomial (Fin 2) ℂ)}, α0 q = 0 := by
    intro q hq
    rw [Ideal.mem_span_singleton] at hq
    obtain ⟨c, rfl⟩ := hq
    rw [map_mul]
    have hcurve : α0 (MvPolynomial.X 1 ^ 3 - MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 - 1)) = 0 := by
      simp only [α0, map_sub, map_pow, map_mul, map_one, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -uInv ^ 2 * huMul
    rw [hcurve, zero_mul]
  let α : A →ₐ[ℂ] L := Ideal.Quotient.liftₐ _ α0 hα0
  have hαx : α x = uInv := by
    show α0 (MvPolynomial.X 0) = uInv
    simp [α0]
  have hαy : α y = tL * uInv := by
    show α0 (MvPolynomial.X 1) = tL * uInv
    simp [α0]
  -- Localize L at tL to get K, with injective map L →+* K
  let K := Localization.Away tL
  have hleK : Submonoid.powers tL ≤ nonZeroDivisors L := by
    rintro z ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n htL_ne)
  have hinjK : Function.Injective (algebraMap L K) := IsLocalization.injective K hleK
  let w : Kˣ := (IsLocalization.Away.algebraMap_isUnit tL).unit
  let tK : K := algebraMap L K tL
  let tKInv : K := ↑w⁻¹
  have hwMul : tK * tKInv = 1 := w.mul_inv
  let αK : A →+* K := (algebraMap L K).comp α.toRingHom
  let xK : K := αK x
  let yK : K := αK y
  have hxK : xK = algebraMap L K uInv := by
    change algebraMap L K (α x) = _
    rw [hαx]
  have hyK : yK = tK * xK := by
    change algebraMap L K (α y) = _
    rw [hαy, map_mul, hxK]
  have hxK_rel : xK * (1 - tK ^ 3) = 1 := by
    have h := congrArg (algebraMap L K) huMul
    simpa only [map_mul, map_sub, map_one, map_pow, ← hxK] using h
  -- Map β : S →+* K extending αK and sending s ↦ tKInv
  let β0 : A[X] →+* K := Polynomial.eval₂RingHom αK tKInv
  have hβ0 : ∀ q ∈ sIdeal x y, β0 q = 0 := by
    intro q hq
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun c _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hq
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · simp only [β0, coe_eval₂RingHom, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X]
      change xK - yK * tKInv = 0
      rw [hyK]
      linear_combination -xK * hwMul
    · simp only [β0, coe_eval₂RingHom, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
        eval₂_one, map_sub, map_one]
      change yK - (xK - 1) * tKInv ^ 2 = 0
      rw [hyK]
      linear_combination -tKInv ^ 2 * hxK_rel - tK * xK * (1 + tK * tKInv) * hwMul
  let β : S →+* K := Ideal.Quotient.lift (sIdeal x y) β0 hβ0
  have hβ_alg : β.comp (algebraMap A S) = αK := by
    apply RingHom.ext
    intro a
    change β (algebraMap A S a) = αK a
    rw [algMap_quot]
    show β0 (C a) = αK a
    simp only [β0, coe_eval₂RingHom, eval₂_C]
  have hβs : β s = tKInv := by
    show β0 X = tKInv
    simp only [β0, coe_eval₂RingHom, eval₂_X]
  -- Apply β to p(s) = 0
  have hpK : Polynomial.eval₂ αK tKInv p = 0 := by
    have h1 : Polynomial.eval₂ (algebraMap A S) s p = 0 := hps
    have h2 := congrArg β h1
    rw [Polynomial.hom_eval₂, hβ_alg, hβs, map_zero] at h2
    exact h2
  -- Clear denominators by multiplying by tK ^ d
  set d := p.natDegree
  let r : L := ∑ i ∈ Finset.range (d + 1), α (p.coeff i) * tL ^ (d - i)
  have hrK : algebraMap L K r = 0 := by
    have hsum : algebraMap L K r =
        tK ^ d * ∑ i ∈ Finset.range (d + 1), αK (p.coeff i) * tKInv ^ i := by
      simp only [r, map_sum, map_mul, map_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : tK ^ d * tKInv ^ i = tK ^ (d - i) := by
        calc tK ^ d * tKInv ^ i
            = (tK ^ (d - i) * tK ^ i) * tKInv ^ i := by
                rw [← pow_add, Nat.sub_add_cancel hid]
          _ = tK ^ (d - i) * (tK * tKInv) ^ i := by rw [mul_assoc, mul_pow]
          _ = tK ^ (d - i) := by rw [hwMul, one_pow, mul_one]
      change αK (p.coeff i) * tK ^ (d - i) = tK ^ d * (αK (p.coeff i) * tKInv ^ i)
      rw [← hpow]
      ring
    rw [hsum, ← Polynomial.eval₂_eq_sum_range, hpK, mul_zero]
  have hr0 : r = 0 := hinjK (by rw [hrK, map_zero])
  -- Evaluate at t = 0
  have hevUnit : IsUnit (Polynomial.evalRingHom (0 : ℂ) f) := by
    change IsUnit (Polynomial.eval (0 : ℂ) f)
    rw [hf_eval0]
    exact isUnit_one
  let ev0 : L →+* ℂ := IsLocalization.Away.lift f (g := Polynomial.evalRingHom (0 : ℂ)) hevUnit
  have hev_tL : ev0 tL = 0 := by
    change ev0 (algebraMap ℂ[X] L X) = 0
    rw [IsLocalization.Away.lift_eq (x := f) (g := Polynomial.evalRingHom (0 : ℂ)) hevUnit X]
    simp
  have hev_r : ev0 r = 1 := by
    simp only [r, map_sum, map_mul, map_pow, hev_tL]
    rw [Finset.sum_eq_single d]
    · rw [hp.coeff_natDegree, map_one, map_one, Nat.sub_self, pow_zero, mul_one]
    · intro i hi hid
      have hpos : d - i ≠ 0 := by
        have := Finset.mem_range.mp hi
        omega
      rw [zero_pow hpos, mul_zero]
    · intro h
      exact absurd (Finset.self_mem_range_succ d) h
  have h10 : (1 : ℂ) = 0 := by
    rw [← hev_r, hr0, map_zero]
  exact one_ne_zero h10

end NonIntegrality

end OMA.P_mo_37004_c3

open OMA.P_mo_37004_c3

theorem OMA.solution : type_of% @OMA.S_mo_37004_c3.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let J := Ideal.span ({x - 1, x} : Set A)
    apply (Ideal.eq_top_iff_one J).mpr
    have hx : x ∈ J := Ideal.subset_span (by simp)
    have hy : x - 1 ∈ J := Ideal.subset_span (by simp)
    simpa only [sub_sub_cancel] using J.sub_mem hx hy
  · unfold finiteOn
    apply onS
    rw [← map_one (algebraMap A (Localization.Away (x - 1))), ← map_sub]
    exact IsLocalization.Away.algebraMap_isUnit (x - 1)
  · unfold finiteOn
    apply onT
    exact IsLocalization.Away.algebraMap_isUnit x
  · exact glue_charts
  · exact not_integral_s
