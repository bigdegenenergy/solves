import OMAStatements.S_mo_219455_c2
import Mathlib

open CategoryTheory Polynomial
open scoped Polynomial

namespace OMA.P_mo_219455_c2





lemma splits_of_subsingleton_gal (f : ℚ[X]) (h : Subsingleton f.Gal) : f.Splits := by
  have : Normal ℚ f.SplittingField := Polynomial.SplittingField.instNormal f
  have : IsGalois ℚ f.SplittingField := ⟨⟩
  have hcard : Nat.card f.Gal = Module.finrank ℚ f.SplittingField :=
    IsGalois.card_aut_eq_finrank ℚ f.SplittingField
  have h1 : Module.finrank ℚ f.SplittingField = 1 := by
    rw [← hcard, Nat.card_unique]
  have hbij : Function.Bijective (algebraMap ℚ f.SplittingField) := by
    have hinj : Function.Injective (algebraMap ℚ f.SplittingField) :=
      (algebraMap ℚ f.SplittingField).injective
    have hsurj : Function.Surjective (algebraMap ℚ f.SplittingField) := by
      intro y
      have hy : y ∈ (Algebra.linearMap ℚ f.SplittingField).range := by
        have h1' : Module.finrank ℚ (Algebra.linearMap ℚ f.SplittingField).range = 1 := by
          rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
        rw [Submodule.eq_top_of_finrank_eq (h1'.trans h1.symm)]
        trivial
      rcases hy with ⟨x, hx⟩
      exact ⟨x, hx⟩
    exact ⟨hinj, hsurj⟩
  let e : ℚ ≃+* f.SplittingField := RingEquiv.ofBijective (algebraMap ℚ f.SplittingField) hbij
  have hsp : (f.map (algebraMap ℚ f.SplittingField)).Splits := Polynomial.SplittingField.splits f
  have hsp' : ((f.map (algebraMap ℚ f.SplittingField)).map e.symm.toRingHom).Splits :=
    hsp.map e.symm.toRingHom
  have heq : (f.map (algebraMap ℚ f.SplittingField)).map e.symm.toRingHom = f := by
    rw [Polynomial.map_map]
    have hcomp : e.symm.toRingHom.comp (algebraMap ℚ f.SplittingField) = RingHom.id ℚ := by
      ext x
      exact e.symm_apply_apply x
    rw [hcomp, Polynomial.map_id]
  rwa [heq] at hsp'

lemma subsingleton_gal_of_splits (f : ℚ[X]) (h : f.Splits) : Subsingleton f.Gal := by
  haveI : f.IsSplittingField ℚ ℚ := by
    refine ⟨?_, ?_⟩
    · simpa [Polynomial.map_id] using h
    · rw [eq_top_iff]
      intro x _
      exact Subalgebra.algebraMap_mem _ x
  let e : ℚ ≃ₐ[ℚ] f.SplittingField := Polynomial.IsSplittingField.algEquiv ℚ f
  refine ⟨fun g₁ g₂ => ?_⟩
  change (g₁ : f.SplittingField ≃ₐ[ℚ] f.SplittingField) = g₂
  apply AlgEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx : e x = algebraMap ℚ f.SplittingField x := by
    simpa using e.commutes x
  rw [hx]
  exact (AlgEquiv.commutes (g₁ : f.SplittingField ≃ₐ[ℚ] f.SplittingField) x).trans
    (AlgEquiv.commutes (g₂ : f.SplittingField ≃ₐ[ℚ] f.SplittingField) x).symm

lemma preserves_splits_of_galois_related
    (T : ℚ[X] →ₗ[ℚ] ℚ[X]) (F : GrpCat.{v} ⥤ GrpCat.{v})
    (hrel : ∀ f : ℚ[X], Nonempty ((T f).Gal ≃* F.obj (GrpCat.of (ULift.{v} f.Gal))))
    (f : ℚ[X]) (hf : f.Splits) : (T f).Splits := by
  have hsubf : Subsingleton f.Gal := subsingleton_gal_of_splits f hf
  have hsub0 : Subsingleton (0 : ℚ[X]).Gal := subsingleton_gal_of_splits 0 Polynomial.Splits.zero
  haveI : Unique (ULift.{v} f.Gal) := uniqueOfSubsingleton ⟨1⟩
  haveI : Unique (ULift.{v} (0 : ℚ[X]).Gal) := uniqueOfSubsingleton ⟨1⟩
  have e0f : ULift.{v} f.Gal ≃* ULift.{v} (0 : ℚ[X]).Gal := MulEquiv.ofUnique
  let iso0f : GrpCat.of (ULift.{v} f.Gal) ≅ GrpCat.of (ULift.{v} (0 : ℚ[X]).Gal) :=
    e0f.toGrpIso
  let isoF : F.obj (GrpCat.of (ULift.{v} f.Gal)) ≅ F.obj (GrpCat.of (ULift.{v} (0 : ℚ[X]).Gal)) :=
    F.mapIso iso0f
  obtain ⟨e1⟩ := hrel f
  obtain ⟨e2⟩ := hrel 0
  have hT0 : T 0 = 0 := map_zero T
  rw [hT0] at e2
  let eAll : (T f).Gal ≃* (0 : ℚ[X]).Gal :=
    (e1.trans isoF.groupIsoToMulEquiv).trans e2.symm
  have hsubTf : Subsingleton (T f).Gal := eAll.toEquiv.subsingleton
  exact splits_of_subsingleton_gal (T f) hsubTf

lemma gal_mul_comp_linear_equiv (D f : ℚ[X]) (a b : ℚ) (hD0 : D ≠ 0) (hDs : D.Splits)
    (ha : a ≠ 0) :
    Nonempty ((D * f.comp (C a * X + C b)).Gal ≃* f.Gal) := by
  by_cases hf0 : f = 0
  · subst hf0
    rw [Polynomial.zero_comp, mul_zero]
    exact ⟨MulEquiv.refl _⟩
  let g : ℚ[X] := D * f.comp (C a * X + C b)
  let K := f.SplittingField
  have hcomp_ne : f.comp (C a * X + C b) ≠ 0 := by
    intro h0
    have hlin : (C a * X + C b).comp (C a⁻¹ * X + C (-b / a)) = X := by
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp,
        Polynomial.X_comp]
      have h1 : C a * (C a⁻¹ * X + C (-b / a)) + C b =
          (C a * C a⁻¹) * X + (C a * C (-b / a) + C b) := by ring
      rw [h1, ← C_mul, ← C_mul, ← C_add, mul_inv_cancel₀ ha,
        mul_div_cancel₀ (-b) ha, neg_add_cancel, C_1, C_0, one_mul, add_zero]
    have hinv : (f.comp (C a * X + C b)).comp (C a⁻¹ * X + C (-b / a)) = f := by
      rw [Polynomial.comp_assoc, hlin, Polynomial.comp_X]
    rw [h0, Polynomial.zero_comp] at hinv
    exact hf0 hinv.symm
  have hg0 : g ≠ 0 := mul_ne_zero hD0 hcomp_ne
  haveI : g.IsSplittingField ℚ K := by
    refine ⟨?_, ?_⟩
    · change ((D * f.comp (C a * X + C b)).map (algebraMap ℚ K)).Splits
      rw [Polynomial.map_mul, Polynomial.map_comp]
      refine Polynomial.Splits.mul (hDs.map (algebraMap ℚ K)) ?_
      refine (Polynomial.SplittingField.splits f).comp_of_natDegree_le_one ?_
      have hdeg1 : (C a * X + C b).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
      exact Polynomial.natDegree_map_le.trans hdeg1
    · have htop : Algebra.adjoin ℚ (f.rootSet K) = ⊤ :=
        Polynomial.SplittingField.adjoin_rootSet f
      rw [eq_top_iff, ← htop, Algebra.adjoin_le_iff]
      intro α hα
      have hα_root : Polynomial.aeval α f = 0 := (Polynomial.mem_rootSet.mp hα).2
      let β : K := (α - algebraMap ℚ K b) / algebraMap ℚ K a
      have haK : algebraMap ℚ K a ≠ 0 := by simpa using ha
      have hβ_mem : β ∈ g.rootSet K := by
        rw [Polynomial.mem_rootSet]
        refine ⟨hg0, ?_⟩
        simp only [g, map_mul, Polynomial.aeval_comp, map_add, Polynomial.aeval_C,
          Polynomial.aeval_X]
        have hcalc : algebraMap ℚ K a * β + algebraMap ℚ K b = α := by
          simp only [β]
          rw [mul_div_cancel₀ _ haK]
          ring
        rw [hcalc, hα_root, mul_zero]
      have hβ_adj : β ∈ Algebra.adjoin ℚ (g.rootSet K) := Algebra.subset_adjoin hβ_mem
      have hα_eq : α = algebraMap ℚ K a * β + algebraMap ℚ K b := by
        simp only [β]
        rw [mul_div_cancel₀ _ haK]
        ring
      rw [hα_eq]
      exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ a) hβ_adj) (Subalgebra.algebraMap_mem _ b)
  let e : K ≃ₐ[ℚ] g.SplittingField := Polynomial.IsSplittingField.algEquiv K g
  exact ⟨AlgEquiv.autCongr e.symm⟩





lemma natDegree_eq_zero_of_dvd_derivative {p : ℚ[X]} (hp0 : p ≠ 0) (hdvd : p ∣ derivative p) :
    p.natDegree = 0 := by
  by_contra h
  have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero h
  have hder0 : derivative p ≠ 0 := by
    intro h0
    have hc := congr_arg (fun q : ℚ[X] => q.coeff (p.natDegree - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have hsub : p.natDegree - 1 + 1 = p.natDegree := Nat.sub_add_cancel hpos
    have hcast : ((p.natDegree - 1 : ℕ) : ℚ) + 1 = (p.natDegree : ℚ) := by exact_mod_cast hsub
    rw [hsub, hcast] at hc
    have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hnat : ((p.natDegree : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr h
    exact mul_ne_zero hlc hnat hc
  have hlt : (derivative p).natDegree < p.natDegree := Polynomial.natDegree_derivative_lt h
  have hle : p.natDegree ≤ (derivative p).natDegree := Polynomial.natDegree_le_of_dvd hdvd hder0
  omega

lemma wronskian_ne_zero {P Q : ℚ[X]} (hcop : IsCoprime P Q)
    (hdeg : 2 ≤ max P.natDegree Q.natDegree) :
    P * derivative Q - derivative P * Q ≠ 0 := by
  intro h0
  have heq : P * derivative Q = derivative P * Q := sub_eq_zero.mp h0
  have hP0 : P ≠ 0 := by
    intro hP
    subst hP
    have hQunit : IsUnit Q := isCoprime_zero_left.mp hcop
    have hQd : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQunit
    simp [hQd] at hdeg
  have hQ0 : Q ≠ 0 := by
    intro hQ
    subst hQ
    have hPunit : IsUnit P := isCoprime_zero_right.mp hcop
    have hPd : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hPunit
    simp [hPd] at hdeg
  have hPdvd : P ∣ derivative P := hcop.dvd_of_dvd_mul_right ⟨derivative Q, by rw [← heq]⟩
  have hQdvd : Q ∣ derivative Q := hcop.symm.dvd_of_dvd_mul_left ⟨derivative P, by rw [heq, mul_comm]⟩
  have hPd : P.natDegree = 0 := natDegree_eq_zero_of_dvd_derivative hP0 hPdvd
  have hQd : Q.natDegree = 0 := natDegree_eq_zero_of_dvd_derivative hQ0 hQdvd
  simp [hPd, hQd] at hdeg

lemma clear_denom_poly (P : ℚ[X]) :
    ∃ (M : ℕ) (P₀ : ℤ[X]), 0 < M ∧ P₀.map (Int.castRingHom ℚ) = C (M : ℚ) * P := by
  let M : ℕ := ∏ i ∈ P.support, (P.coeff i).den
  have hMpos : 0 < M := Finset.prod_pos fun i _ => (P.coeff i).pos
  have hdiv : ∀ i : ℕ, ∃ z : ℤ, (z : ℚ) = (M : ℚ) * P.coeff i := by
    intro i
    by_cases hi : i ∈ P.support
    · have hd : (P.coeff i).den ∣ M := Finset.dvd_prod_of_mem _ hi
      rcases hd with ⟨k, hk⟩
      refine ⟨(k : ℤ) * (P.coeff i).num, ?_⟩
      have hmul : P.coeff i * ((P.coeff i).den : ℚ) = ((P.coeff i).num : ℚ) := Rat.mul_den_eq_num _
      rw [hk]
      push_cast
      linear_combination -(k : ℚ) * hmul
    · have hc0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      refine ⟨0, ?_⟩
      simp [hc0]
  choose z hz using hdiv
  let P₀ : ℤ[X] := ∑ i ∈ P.support, monomial i (z i)
  refine ⟨M, P₀, hMpos, ?_⟩
  ext i
  simp only [P₀, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Polynomial.coeff_C_mul]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i]
    · simp [hz i]
    · intro b _ hbi
      simp [hbi]
    · intro hni
      exact (hni hi).elim
  · rw [Finset.sum_eq_zero]
    · simp [Polynomial.notMem_support_iff.mp hi]
    · intro b hb
      have hbi : b ≠ i := fun h => hi (h ▸ hb)
      simp [hbi]

lemma splits_zmod_of_splits_rat (p : ℕ) [Fact p.Prime] :
    ∀ n : ℕ, ∀ H : ℤ[X], H.natDegree = n →
      (H.map (Int.castRingHom ℚ)).Splits →
      ¬ ((p : ℤ) ∣ H.leadingCoeff) →
      (H.map (Int.castRingHom (ZMod p))).Splits := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H hdeg hsp hlc
    by_cases hn : n = 0
    · apply Polynomial.Splits.of_natDegree_le_one
      have hle : (H.map (Int.castRingHom (ZMod p))).natDegree ≤ H.natDegree :=
        Polynomial.natDegree_map_le
      omega
    · have hH0 : H ≠ 0 := by
        intro h0
        subst h0
        simp at hdeg
        exact hn hdeg.symm
      have hmap_deg : (H.map (Int.castRingHom ℚ)).natDegree = n := by
        rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int, hdeg]
      have hmap0 : H.map (Int.castRingHom ℚ) ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hmap_deg
        exact hn hmap_deg.symm
      have hdeg_ne0 : (H.map (Int.castRingHom ℚ)).degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hmap0, hmap_deg]
        exact_mod_cast hn
      let r : ℚ := Polynomial.rootOfSplits hsp hdeg_ne0
      have hr : (H.map (Int.castRingHom ℚ)).IsRoot r :=
        Polynomial.eval_rootOfSplits hsp hdeg_ne0
      let L : ℤ[X] := C (r.den : ℤ) * X - C r.num
      have hL1 : L.coeff 1 = (r.den : ℤ) := by
        simp only [L, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C]
        simp
      have hL0 : L.coeff 0 = -r.num := by
        simp only [L, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C]
        simp
      have hLprim : L.IsPrimitive := by
        rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
        intro c hc
        have h1 : c ∣ L.coeff 1 := by
          rcases hc with ⟨q, hq⟩
          refine ⟨q.coeff 1, ?_⟩
          have := congr_arg (fun f : ℤ[X] => f.coeff 1) hq
          simpa using this
        have h0 : c ∣ L.coeff 0 := by
          rcases hc with ⟨q, hq⟩
          refine ⟨q.coeff 0, ?_⟩
          have := congr_arg (fun f : ℤ[X] => f.coeff 0) hq
          simpa using this
        rw [hL1] at h1
        rw [hL0] at h0
        have h1' : c.natAbs ∣ r.den := Int.natAbs_dvd_natAbs.mpr h1
        have h0' : c.natAbs ∣ r.num.natAbs := by
          have := Int.natAbs_dvd_natAbs.mpr h0
          simpa using this
        have hgcd : c.natAbs ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h0' h1'
        rw [r.reduced] at hgcd
        have hc1 : c.natAbs = 1 := Nat.eq_one_of_dvd_one hgcd
        exact Int.isUnit_iff_natAbs_eq.mpr hc1
      have hLdvd_rat : L.map (Int.castRingHom ℚ) ∣ H.map (Int.castRingHom ℚ) := by
        have hXr : X - C r ∣ H.map (Int.castRingHom ℚ) := Polynomial.dvd_iff_isRoot.mpr hr
        have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
        have hrmul : (r.den : ℚ) * r = (r.num : ℚ) := by
          rw [mul_comm]
          exact Rat.mul_den_eq_num r
        have hLmap : L.map (Int.castRingHom ℚ) = C (r.den : ℚ) * (X - C r) := by
          simp only [L, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
            Int.coe_castRingHom, Int.cast_natCast]
          rw [mul_sub, ← C_mul, hrmul]
        rw [hLmap]
        rcases hXr with ⟨q, hq⟩
        refine ⟨C ((r.den : ℚ)⁻¹) * q, ?_⟩
        rw [hq]
        calc (X - C r) * q
            = (C (r.den : ℚ) * C ((r.den : ℚ)⁻¹)) * ((X - C r) * q) := by
              rw [← C_mul, mul_inv_cancel₀ hden0, C_1, one_mul]
          _ = C (r.den : ℚ) * (X - C r) * (C ((r.den : ℚ)⁻¹) * q) := by ring
      have hLdvd : L ∣ H :=
        (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast L H hLprim).mpr hLdvd_rat
      rcases hLdvd with ⟨H₁, hH1⟩
      have hH1_ne : H₁ ≠ 0 := fun h0 => hH0 (by rw [hH1, h0, mul_zero])
      have hLdeg_le : L.natDegree ≤ 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      have hLdeg : L.natDegree = 1 := by
        apply le_antisymm hLdeg_le
        apply Polynomial.le_natDegree_of_ne_zero
        rw [hL1]
        exact Nat.cast_ne_zero.mpr r.den_nz
      have hL_ne : L ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hLdeg
        omega
      have hH1_deg : H₁.natDegree < n := by
        have hsum : H.natDegree = L.natDegree + H₁.natDegree := by
          rw [hH1, Polynomial.natDegree_mul hL_ne hH1_ne]
        omega
      have hlc1 : ¬ ((p : ℤ) ∣ H₁.leadingCoeff) := by
        intro hd
        apply hlc
        rw [hH1, Polynomial.leadingCoeff_mul]
        exact dvd_mul_of_dvd_right hd _
      have hsp1 : (H₁.map (Int.castRingHom ℚ)).Splits := by
        refine hsp.of_dvd hmap0 ?_
        refine ⟨L.map (Int.castRingHom ℚ), ?_⟩
        rw [hH1, Polynomial.map_mul, mul_comm]
      have hsp1_mod : (H₁.map (Int.castRingHom (ZMod p))).Splits :=
        ih H₁.natDegree hH1_deg H₁ rfl hsp1 hlc1
      have hL_mod : (L.map (Int.castRingHom (ZMod p))).Splits := by
        apply Polynomial.Splits.of_natDegree_le_one
        have : (L.map (Int.castRingHom (ZMod p))).natDegree ≤ L.natDegree := Polynomial.natDegree_map_le
        omega
      rw [hH1, Polynomial.map_mul]
      exact hL_mod.mul hsp1_mod

lemma natDegree_le_one_of_coprime_splits_pencil {P Q : ℚ[X]} (hcop : IsCoprime P Q)
    (hsp : ∀ t : ℤ, (P + C (t : ℚ) * Q).Splits) :
    P.natDegree ≤ 1 ∧ Q.natDegree ≤ 1 := by
  by_contra h
  have hd_ge2 : 2 ≤ max P.natDegree Q.natDegree := by omega
  obtain ⟨MP, P₁, hMPpos, hP₁⟩ := clear_denom_poly P
  obtain ⟨MQ, Q₁, hMQpos, hQ₁⟩ := clear_denom_poly Q
  let M : ℕ := MP * MQ
  let P₀ : ℤ[X] := C (MQ : ℤ) * P₁
  let Q₀ : ℤ[X] := C (MP : ℤ) * Q₁
  have hMpos : 0 < M := Nat.mul_pos hMPpos hMQpos
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hP₀ : P₀.map (Int.castRingHom ℚ) = C (M : ℚ) * P := by
    simp only [P₀, M, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast,
      hP₁, Nat.cast_mul, C_mul]
    ring
  have hQ₀ : Q₀.map (Int.castRingHom ℚ) = C (M : ℚ) * Q := by
    simp only [Q₀, M, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast,
      hQ₁, Nat.cast_mul, C_mul]
    ring
  have hP₀_deg : P₀.natDegree = P.natDegree := by
    have h1 := congr_arg Polynomial.natDegree hP₀
    rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int,
      Polynomial.natDegree_C_mul hM0] at h1
    exact h1
  have hQ₀_deg : Q₀.natDegree = Q.natDegree := by
    have h1 := congr_arg Polynomial.natDegree hQ₀
    rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int,
      Polynomial.natDegree_C_mul hM0] at h1
    exact h1
  let d : ℕ := max P₀.natDegree Q₀.natDegree
  have hd2 : 2 ≤ d := by omega
  have hcop' := hcop
  obtain ⟨U, V, hUV⟩ := hcop'
  obtain ⟨MU, U₁, hMUpos, hU₁⟩ := clear_denom_poly U
  obtain ⟨MV, V₁, hMVpos, hV₁⟩ := clear_denom_poly V
  let U₀ : ℤ[X] := C (MV : ℤ) * U₁
  let V₀ : ℤ[X] := C (MU : ℤ) * V₁
  let R : ℤ := (MU * MV * M : ℕ)
  have hR0 : R ≠ 0 := by
    have hpos : 0 < MU * MV * M := Nat.mul_pos (Nat.mul_pos hMUpos hMVpos) hMpos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hBezout : U₀ * P₀ + V₀ * Q₀ = C R := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
      U₀, V₀, R, hP₀, hQ₀, hU₁, hV₁, Int.cast_natCast, Int.cast_mul, Nat.cast_mul]
    have hmul : C ((MU : ℚ) * (MV : ℚ) * (M : ℚ)) * (U * P + V * Q) =
        C ((MU : ℚ) * (MV : ℚ) * (M : ℚ)) := by
      rw [hUV, mul_one]
    rw [← hmul]
    simp only [C_mul]
    ring
  let W : ℤ[X] := P₀ * derivative Q₀ - derivative P₀ * Q₀
  have hW_ne0 : W ≠ 0 := by
    intro h0
    have hWq : W.map (Int.castRingHom ℚ) = 0 := by rw [h0, Polynomial.map_zero]
    simp only [W, Polynomial.map_sub, Polynomial.map_mul, ← Polynomial.derivative_map, hP₀, hQ₀,
      Polynomial.derivative_C_mul] at hWq
    have hWfac : C (M : ℚ) * C (M : ℚ) * (P * derivative Q - derivative P * Q) = 0 := by
      rw [← hWq]; ring
    have hC0 : C (M : ℚ) * C (M : ℚ) ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hM0) (Polynomial.C_ne_zero.mpr hM0)
    exact wronskian_ne_zero hcop hd_ge2 ((mul_eq_zero.mp hWfac).resolve_left hC0)
  have hW_deg : W.natDegree ≤ 2 * d - 1 := by
    have hP_le : P₀.natDegree ≤ d := le_max_left _ _
    have hQ_le : Q₀.natDegree ≤ d := le_max_right _ _
    have h1 : (P₀ * derivative Q₀).natDegree ≤ 2 * d - 1 := by
      calc (P₀ * derivative Q₀).natDegree
          ≤ P₀.natDegree + (derivative Q₀).natDegree := Polynomial.natDegree_mul_le
        _ ≤ d + (d - 1) := add_le_add hP_le ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hQ_le 1))
        _ = 2 * d - 1 := by omega
    have h2 : (derivative P₀ * Q₀).natDegree ≤ 2 * d - 1 := by
      calc (derivative P₀ * Q₀).natDegree
          ≤ (derivative P₀).natDegree + Q₀.natDegree := Polynomial.natDegree_mul_le
        _ ≤ (d - 1) + d := add_le_add ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right hP_le 1)) hQ_le
        _ = 2 * d - 1 := by omega
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
  have hlead_ne : P₀.coeff d ≠ 0 ∨ Q₀.coeff d ≠ 0 := by
    rcases max_choice P₀.natDegree Q₀.natDegree with hmax | hmax
    · left
      have hP0_ne : P₀ ≠ 0 := by
        intro h0
        have : d = 0 := by dsimp [d]; rw [hmax, h0, Polynomial.natDegree_zero]
        omega
      have hdP : d = P₀.natDegree := hmax
      rw [hdP]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP0_ne
    · right
      have hQ0_ne : Q₀ ≠ 0 := by
        intro h0
        have : d = 0 := by dsimp [d]; rw [hmax, h0, Polynomial.natDegree_zero]
        omega
      have hdQ : d = Q₀.natDegree := hmax
      rw [hdQ]
      exact Polynomial.leadingCoeff_ne_zero.mpr hQ0_ne
  let B : ℕ := max (4 * d + 1) (max R.natAbs (max W.leadingCoeff.natAbs (max (P₀.coeff d).natAbs (Q₀.coeff d).natAbs))) + 1
  obtain ⟨p, hpB, hp_prime⟩ := Nat.exists_infinite_primes B
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hp_gt4d : 4 * d < p := by omega
  have hp_ndvd_R : ¬ ((p : ℤ) ∣ R) := by
    intro hdvd
    have habs : p ∣ R.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
    have hle : p ≤ R.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hR0) habs
    omega
  have hp_ndvd_Wlc : ¬ ((p : ℤ) ∣ W.leadingCoeff) := by
    intro hdvd
    have hWlc0 : W.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hW_ne0
    have habs : p ∣ W.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
    have hle : p ≤ W.leadingCoeff.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hWlc0) habs
    omega
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let Pb : (ZMod p)[X] := P₀.map φ
  let Qb : (ZMod p)[X] := Q₀.map φ
  let Wb : (ZMod p)[X] := W.map φ
  have hPbQb_no_common : ∀ x : ZMod p, ¬ (Pb.eval x = 0 ∧ Qb.eval x = 0) := by
    intro x ⟨hPx, hQx⟩
    have hBe : (U₀.map φ).eval x * Pb.eval x + (V₀.map φ).eval x * Qb.eval x = φ R := by
      have hmap := congr_arg (fun f : ℤ[X] => (f.map φ).eval x) hBezout
      simpa [Pb, Qb] using hmap
    rw [hPx, hQx, mul_zero, mul_zero, add_zero] at hBe
    have hRmod : (R : ZMod p) = 0 := hBe.symm
    exact hp_ndvd_R ((ZMod.intCast_zmod_eq_zero_iff_dvd R p).mp hRmod)
  have hWb_ne0 : Wb ≠ 0 := by
    intro h0
    have hc := congr_arg (fun f : (ZMod p)[X] => f.coeff W.natDegree) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    exact hp_ndvd_Wlc ((ZMod.intCast_zmod_eq_zero_iff_dvd W.leadingCoeff p).mp hc)
  have hWb_deg : Wb.natDegree ≤ 2 * d - 1 :=
    Polynomial.natDegree_map_le.trans hW_deg
  have hlead_bar : Pb.coeff d ≠ 0 ∨ Qb.coeff d ≠ 0 := by
    rcases hlead_ne with hne | hne
    · left
      rw [Polynomial.coeff_map]
      intro h0
      have hdvd : (p : ℤ) ∣ P₀.coeff d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
      have hle : p ≤ (P₀.coeff d).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hdvd)
      omega
    · right
      rw [Polynomial.coeff_map]
      intro h0
      have hdvd : (p : ℤ) ∣ Q₀.coeff d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
      have hle : p ≤ (Q₀.coeff d).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hdvd)
      omega
  let h : ZMod p → (ZMod p)[X] := fun t => Pb + C t * Qb
  let badDeg : Finset (ZMod p) := Finset.univ.filter (fun t => (h t).coeff d = 0)
  let badW : Finset (ZMod p) := Finset.univ.filter (fun t => ∃ x : ZMod p, (h t).IsRoot x ∧ Wb.IsRoot x)
  let good : Finset (ZMod p) := Finset.univ \ (badDeg ∪ badW)
  have hbadDeg_card : badDeg.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t₁ ht₁ t₂ ht₂
    simp only [badDeg, Finset.mem_filter, Finset.mem_univ, true_and, h, Polynomial.coeff_add,
      Polynomial.coeff_C_mul] at ht₁ ht₂
    rcases hlead_bar with hPne | hQne
    · by_cases hQ0 : Qb.coeff d = 0
      · rw [hQ0, mul_zero, add_zero] at ht₁; exact (hPne ht₁).elim
      · have hdiff : (t₁ - t₂) * Qb.coeff d = 0 := by linear_combination ht₁ - ht₂
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQ0)
    · have hdiff : (t₁ - t₂) * Qb.coeff d = 0 := by linear_combination ht₁ - ht₂
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hQne)
  have hbadW_card : badW.card ≤ 2 * d - 1 := by
    let S : Finset (ZMod p) := Wb.roots.toFinset
    have hsub : badW ⊆ S.image (fun x => -Pb.eval x / Qb.eval x) := by
      intro t ht
      simp only [badW, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨x, htx, hWx⟩
      rw [Finset.mem_image]
      refine ⟨x, ?_, ?_⟩
      · simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots hWb_ne0]
        exact hWx
      · have hev : Pb.eval x + t * Qb.eval x = 0 := by
          simpa [h, Polynomial.IsRoot] using htx
        have hQx : Qb.eval x ≠ 0 := by
          intro h0
          rw [h0, mul_zero, add_zero] at hev
          exact hPbQb_no_common x ⟨hev, h0⟩
        field_simp [hQx]
        linear_combination -hev
    calc badW.card
        ≤ (S.image (fun x => -Pb.eval x / Qb.eval x)).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
      _ ≤ Wb.roots.card := Multiset.toFinset_card_le _
      _ ≤ Wb.natDegree := Polynomial.card_roots' Wb
      _ ≤ 2 * d - 1 := hWb_deg
  have hgood_card : p ≤ good.card + 2 * d := by
    have hs : good.card + (badDeg ∪ badW).card = (Finset.univ : Finset (ZMod p)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    rw [Finset.card_univ, ZMod.card] at hs
    have hu : (badDeg ∪ badW).card ≤ badDeg.card + badW.card := Finset.card_union_le _ _
    omega
  have hgood_roots : ∀ t ∈ good, (h t).roots.toFinset.card = d := by
    intro t ht
    have ht_ndeg : (h t).coeff d ≠ 0 := by
      intro hc
      have hmem : t ∈ badDeg := by simp [badDeg, hc]
      exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_left _ hmem)
    have ht_nW : ∀ x : ZMod p, (h t).IsRoot x → ¬ Wb.IsRoot x := by
      intro x htx hWx
      have hmem : t ∈ badW := by simp only [badW, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨x, htx, hWx⟩
      exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_right _ hmem)
    let Ht : ℤ[X] := P₀ + C (t.val : ℤ) * Q₀
    have hHt_map : Ht.map φ = h t := by
      simp only [Ht, h, Pb, Qb, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, φ,
        Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hHt_deg_le : Ht.natDegree ≤ d := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (le_max_left _ _) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (le_max_right _ _)
    have hht_deg_le : (h t).natDegree ≤ d := by
      rw [← hHt_map]
      exact Polynomial.natDegree_map_le.trans hHt_deg_le
    have hht_deg : (h t).natDegree = d :=
      le_antisymm hht_deg_le (Polynomial.le_natDegree_of_ne_zero ht_ndeg)
    have hHt_deg : Ht.natDegree = d := by
      have hle : d ≤ Ht.natDegree := by
        rw [← hht_deg, ← hHt_map]
        exact Polynomial.natDegree_map_le
      exact le_antisymm hHt_deg_le hle
    have hHt_lc : ¬ ((p : ℤ) ∣ Ht.leadingCoeff) := by
      intro hdvd
      have h0 : φ Ht.leadingCoeff = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      have hc : (h t).coeff d = φ (Ht.coeff d) := by rw [← hHt_map, Polynomial.coeff_map]
      rw [Polynomial.leadingCoeff, hHt_deg] at h0
      exact ht_ndeg (hc.trans h0)
    have hHt_sp_rat : (Ht.map (Int.castRingHom ℚ)).Splits := by
      have heq : Ht.map (Int.castRingHom ℚ) = C (M : ℚ) * (P + C ((t.val : ℤ) : ℚ) * Q) := by
        simp only [Ht, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hP₀, hQ₀,
          Int.coe_castRingHom]
        ring
      rw [heq]
      exact (Polynomial.Splits.C _).mul (hsp t.val)
    have hht_sp : (h t).Splits := by
      rw [← hHt_map]
      exact splits_zmod_of_splits_rat p d Ht hHt_deg hHt_sp_rat hHt_lc
    have hht_ne0 : h t ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hht_deg; omega
    have hnodup : (h t).roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro x
      by_contra hgt
      have h2 : 2 ≤ (h t).roots.count x := by omega
      have hroot : (h t).IsRoot x := by
        have hmem : x ∈ (h t).roots := Multiset.count_pos.mp (by omega)
        exact (Polynomial.mem_roots hht_ne0).mp hmem
      have hder_root : (derivative (h t)).IsRoot x := by
        have hdvd2 : (X - C x) ^ 2 ∣ h t := by
          rw [← Polynomial.le_rootMultiplicity_iff hht_ne0, ← Polynomial.count_roots]
          exact h2
        rcases hdvd2 with ⟨q, hq⟩
        rw [Polynomial.IsRoot, hq, Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
        simp [pow_two]
      have hWx : Wb.IsRoot x := by
        have hWb_eq : Wb = Pb * derivative Qb - derivative Pb * Qb := by
          simp [Wb, W, Pb, Qb, Polynomial.derivative_map]
        rw [Polynomial.IsRoot, hWb_eq]
        have hev1 : Pb.eval x + t * Qb.eval x = 0 := by simpa [h, Polynomial.IsRoot] using hroot
        have hev2 : (derivative Pb).eval x + t * (derivative Qb).eval x = 0 := by
          have : derivative (h t) = derivative Pb + C t * derivative Qb := by
            simp [h]
          rw [Polynomial.IsRoot, this] at hder_root
          simpa using hder_root
        simp only [Polynomial.eval_sub, Polynomial.eval_mul]
        linear_combination (derivative Qb).eval x * hev1 - Qb.eval x * hev2
      exact ht_nW x hroot hWx
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hht_sp.natDegree_eq_card_roots, hht_deg]
  have hdisj : (good : Set (ZMod p)).PairwiseDisjoint (fun t => (h t).roots.toFinset) := by
    intro t₁ ht₁ t₂ ht₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 : Pb.eval x + t₁ * Qb.eval x = 0 := by
      have hne1 : h t₁ ≠ 0 := by
        intro h0
        have := hgood_roots t₁ ht₁
        rw [h0, Polynomial.roots_zero] at this
        simp at this; omega
      have hr1 := (Polynomial.mem_roots hne1).mp (Multiset.mem_toFinset.mp hx₁)
      simpa [h, Polynomial.IsRoot] using hr1
    have h2 : Pb.eval x + t₂ * Qb.eval x = 0 := by
      have hne2 : h t₂ ≠ 0 := by
        intro h0
        have := hgood_roots t₂ ht₂
        rw [h0, Polynomial.roots_zero] at this
        simp at this; omega
      have hr2 := (Polynomial.mem_roots hne2).mp (Multiset.mem_toFinset.mp hx₂)
      simpa [h, Polynomial.IsRoot] using hr2
    have hQ0 : Qb.eval x = 0 := by
      have hdiff : (t₁ - t₂) * Qb.eval x = 0 := by linear_combination h1 - h2
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    have hP0 : Pb.eval x = 0 := by
      rw [hQ0, mul_zero, add_zero] at h1
      exact h1
    exact hPbQb_no_common x ⟨hP0, hQ0⟩
  have hcard_union : (good.biUnion (fun t => (h t).roots.toFinset)).card ≤ p := by
    calc (good.biUnion (fun t => (h t).roots.toFinset)).card
        ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = p := ZMod.card p
  rw [Finset.card_biUnion hdisj] at hcard_union
  have hsum : ∑ t ∈ good, (h t).roots.toFinset.card = good.card * d := by
    rw [Finset.sum_const_nat hgood_roots]
  rw [hsum] at hcard_union
  have h2g : 2 * good.card ≤ good.card * d := by nlinarith
  omega





lemma eq_C_mul_X_add_C_of_natDegree_le_one {p : ℚ[X]} (h : p.natDegree ≤ 1) :
    p = C (p.coeff 1) * X + C (p.coeff 0) := by
  ext n
  rcases n with _ | _ | k
  · simp
  · simp
  · have hgt : p.natDegree < k + 2 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

lemma isCoprime_of_natDegree_eq_one_not_root {p L : ℚ[X]} (hL : L.natDegree = 1)
    (hroot : p.eval (-L.coeff 0 / L.coeff 1) ≠ 0) :
    IsCoprime p L := by
  let a : ℚ := L.coeff 1
  let b : ℚ := L.coeff 0
  have ha : a ≠ 0 := by
    intro h0
    have hlc : L.leadingCoeff = a := by rw [Polynomial.leadingCoeff, hL]
    have hL0 : L ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hL; omega
    exact Polynomial.leadingCoeff_ne_zero.mpr hL0 (hlc.trans h0)
  let r : ℚ := -b / a
  have hLeq : L = C a * (X - C r) := by
    have h1 : L = C a * X + C b := eq_C_mul_X_add_C_of_natDegree_le_one hL.le
    rw [h1, mul_sub, ← C_mul]
    have hmul : a * r = -b := by simp only [r]; field_simp [ha]
    rw [hmul, C_neg, sub_neg_eq_add]
  let v : ℚ := p.eval r
  have hpr : v ≠ 0 := hroot
  have hXr_dvd : X - C r ∣ p - C v := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
      sub_self]
  rcases hXr_dvd with ⟨q, hq⟩
  refine ⟨C v⁻¹, -C (v⁻¹ * a⁻¹) * q, ?_⟩
  have hsub : p = (X - C r) * q + C v := by linear_combination hq
  rw [hLeq, hsub]
  have hcalc : C v⁻¹ * ((X - C r) * q + C v) + -C (v⁻¹ * a⁻¹) * q * (C a * (X - C r)) =
      C v⁻¹ * ((X - C r) * q + C v) - (C v⁻¹ * (C a⁻¹ * C a)) * ((X - C r) * q) := by
    rw [C_mul]
    ring
  rw [hcalc, ← C_mul, inv_mul_cancel₀ ha, C_1, mul_one]
  calc C v⁻¹ * ((X - C r) * q + C v) - C v⁻¹ * ((X - C r) * q)
      = C v⁻¹ * C v := by ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hpr, C_1]

lemma splitPencil_gcd {A B : ℚ[X]} (hsp : ∀ t : ℤ, (A + C (t : ℚ) * B).Splits)
    (hne : A ≠ 0 ∨ B ≠ 0) :
    let D := EuclideanDomain.gcd A B
    D ≠ 0 ∧ D.Splits ∧ A = D * (A / D) ∧ B = D * (B / D) ∧
      IsCoprime (A / D) (B / D) ∧ (A / D).natDegree ≤ 1 ∧ (B / D).natDegree ≤ 1 := by
  intro D
  have hD_ne0 : D ≠ 0 := by
    intro h0
    have hA0 : A = 0 := zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left A B)
    have hB0 : B = 0 := zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right A B)
    exact hne.elim (fun h => h hA0) (fun h => h hB0)
  have hAeq : A = D * (A / D) :=
    (EuclideanDomain.mul_div_cancel' hD_ne0 (EuclideanDomain.gcd_dvd_left A B)).symm
  have hBeq : B = D * (B / D) :=
    (EuclideanDomain.mul_div_cancel' hD_ne0 (EuclideanDomain.gcd_dvd_right A B)).symm
  have hDs : D.Splits := by
    rcases hne with hA0 | hB0
    · have hAs : A.Splits := by simpa using hsp 0
      exact hAs.of_dvd hA0 (EuclideanDomain.gcd_dvd_left A B)
    · by_cases hA0 : A = 0
      · have hBs : B.Splits := by
          have := hsp 1
          simpa [hA0] using this
        exact hBs.of_dvd hB0 (EuclideanDomain.gcd_dvd_right A B)
      · have hAs : A.Splits := by simpa using hsp 0
        exact hAs.of_dvd hA0 (EuclideanDomain.gcd_dvd_left A B)
  have hcop : IsCoprime (A / D) (B / D) := by
    refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
    have hbez : D = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B :=
      EuclideanDomain.gcd_eq_gcd_ab A B
    have hmul : D * (EuclideanDomain.gcdA A B * (A / D) + EuclideanDomain.gcdB A B * (B / D)) = D * 1 := by
      rw [mul_one]
      calc D * (EuclideanDomain.gcdA A B * (A / D) + EuclideanDomain.gcdB A B * (B / D))
          = (D * (A / D)) * EuclideanDomain.gcdA A B + (D * (B / D)) * EuclideanDomain.gcdB A B := by ring
        _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [← hAeq, ← hBeq]
        _ = D := hbez.symm
    exact mul_left_cancel₀ hD_ne0 hmul
  have hsp' : ∀ t : ℤ, (A / D + C (t : ℚ) * (B / D)).Splits := by
    intro t
    by_cases h0 : A + C (t : ℚ) * B = 0
    · have hmul : D * (A / D + C (t : ℚ) * (B / D)) = 0 := by
        calc D * (A / D + C (t : ℚ) * (B / D))
            = D * (A / D) + C (t : ℚ) * (D * (B / D)) := by ring
          _ = A + C (t : ℚ) * B := by rw [← hAeq, ← hBeq]
          _ = 0 := h0
      rw [(mul_eq_zero.mp hmul).resolve_left hD_ne0]
      exact Polynomial.Splits.zero
    · refine (hsp t).of_dvd h0 ?_
      refine ⟨D, ?_⟩
      calc A + C (t : ℚ) * B
          = D * (A / D) + C (t : ℚ) * (D * (B / D)) := by rw [← hAeq, ← hBeq]
        _ = (A / D + C (t : ℚ) * (B / D)) * D := by ring
  have hdeg := natDegree_le_one_of_coprime_splits_pencil hcop hsp'
  exact ⟨hD_ne0, hDs, hAeq, hBeq, hcop, hdeg.1, hdeg.2⟩

lemma all_split_subspace (W : Submodule ℚ ℚ[X]) (hW : ∀ p ∈ W, p.Splits) :
    ∃ D : ℚ[X], D.Splits ∧ ∀ p ∈ W, ∃ a b : ℚ, p = D * (C a * X + C b) := by
  by_cases hbot : ∀ p ∈ W, p = 0
  · refine ⟨1, Polynomial.Splits.one, fun p hp => ⟨0, 0, by simp [hbot p hp]⟩⟩
  push Not at hbot
  rcases hbot with ⟨p₀, hp₀W, hp₀0⟩
  by_cases hdim1 : ∀ p ∈ W, ∃ c : ℚ, p = C c * p₀
  · refine ⟨p₀, hW p₀ hp₀W, fun p hp => ?_⟩
    rcases hdim1 p hp with ⟨c, hc⟩
    exact ⟨0, c, by rw [hc]; simp [mul_comm]⟩
  push Not at hdim1
  rcases hdim1 with ⟨p₁, hp₁W, hp₁_nlin⟩
  have hsp01 : ∀ t : ℤ, (p₀ + C (t : ℚ) * p₁).Splits := by
    intro t
    have hmem : p₀ + C (t : ℚ) * p₁ ∈ W := by
      have : C (t : ℚ) * p₁ = (t : ℚ) • p₁ := by rw [Polynomial.smul_eq_C_mul]
      rw [this]
      exact W.add_mem hp₀W (W.smul_mem _ hp₁W)
    exact hW _ hmem
  obtain ⟨hD0, hDs, hp₀_eq, hp₁_eq, hcop01, hL0deg, hL1deg⟩ :=
    splitPencil_gcd hsp01 (Or.inl hp₀0)
  set D := EuclideanDomain.gcd p₀ p₁
  set L₀ := p₀ / D
  set L₁ := p₁ / D
  have hL0_ne0 : L₀ ≠ 0 := fun h0 => hp₀0 (by rw [hp₀_eq, h0, mul_zero])
  have hL1_nlin : ∀ c : ℚ, L₁ ≠ C c * L₀ := by
    intro c hc
    apply hp₁_nlin c
    rw [hp₁_eq, hp₀_eq, hc]
    ring
  refine ⟨D, hDs, fun p hpW => ?_⟩
  by_cases hp0 : p = 0
  · exact ⟨0, 0, by simp [hp0]⟩
  set E := EuclideanDomain.gcd p D
  have hE0 : E ≠ 0 := fun h0 => hD0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right p D))
  have hp_eq : p = E * (p / E) :=
    (EuclideanDomain.mul_div_cancel' hE0 (EuclideanDomain.gcd_dvd_left p D)).symm
  have hD_eq : D = E * (D / E) :=
    (EuclideanDomain.mul_div_cancel' hE0 (EuclideanDomain.gcd_dvd_right p D)).symm
  set p' := p / E
  set D' := D / E
  have hD'0 : D' ≠ 0 := fun h0 => hD0 (by rw [hD_eq, h0, mul_zero])
  have hp'0 : p' ≠ 0 := fun h0 => hp0 (by rw [hp_eq, h0, mul_zero])
  have hcop_pD : IsCoprime p' D' := by
    refine ⟨EuclideanDomain.gcdA p D, EuclideanDomain.gcdB p D, ?_⟩
    have hbez : E = p * EuclideanDomain.gcdA p D + D * EuclideanDomain.gcdB p D :=
      EuclideanDomain.gcd_eq_gcd_ab p D
    have hmul : E * (EuclideanDomain.gcdA p D * p' + EuclideanDomain.gcdB p D * D') = E * 1 := by
      rw [mul_one]
      calc E * (EuclideanDomain.gcdA p D * p' + EuclideanDomain.gcdB p D * D')
          = (E * p') * EuclideanDomain.gcdA p D + (E * D') * EuclideanDomain.gcdB p D := by ring
        _ = p * EuclideanDomain.gcdA p D + D * EuclideanDomain.gcdB p D := by rw [← hp_eq, ← hD_eq]
        _ = E := hbez.symm
    exact mul_left_cancel₀ hE0 hmul
  let badT : Finset ℚ :=
    (p'.roots.toFinset.image (fun x => L₁.eval x / L₀.eval x)) ∪ {L₁.coeff 1 / L₀.coeff 1}
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset badT
  have ht_lead : t ≠ L₁.coeff 1 / L₀.coeff 1 := by
    intro heq
    exact ht (Finset.mem_union_right _ (Finset.mem_singleton.mpr heq))
  have ht_roots : ∀ x ∈ p'.roots.toFinset, t ≠ L₁.eval x / L₀.eval x := by
    intro x hx heq
    exact ht (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, heq.symm⟩))
  let Lt : ℚ[X] := L₁ - C t * L₀
  have hLt_deg_le : Lt.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le hL1deg ?_)
    exact (Polynomial.natDegree_C_mul_le t L₀).trans hL0deg
  have hLt_c1 : Lt.coeff 1 ≠ 0 := by
    simp only [Lt, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    by_cases h0 : L₀.coeff 1 = 0
    · rw [h0, mul_zero, sub_zero]
      intro h1
      let b0 := L₀.coeff 0
      let b1 := L₁.coeff 0
      have hL0c : L₀ = C b0 := by
        have := eq_C_mul_X_add_C_of_natDegree_le_one hL0deg
        simpa [h0, b0] using this
      have hL1c : L₁ = C b1 := by
        have := eq_C_mul_X_add_C_of_natDegree_le_one hL1deg
        simpa [h1, b1] using this
      have hL0c0 : b0 ≠ 0 := fun hz => hL0_ne0 (by rw [hL0c, hz, C_0])
      apply hL1_nlin (b1 / b0)
      rw [hL1c, hL0c, ← C_mul, div_mul_cancel₀ _ hL0c0]
    · intro hsub
      apply ht_lead
      field_simp [h0]
      linear_combination -hsub
  have hLt_deg : Lt.natDegree = 1 :=
    le_antisymm hLt_deg_le (Polynomial.le_natDegree_of_ne_zero hLt_c1)
  have hcop_pLt : IsCoprime p' Lt := by
    apply isCoprime_of_natDegree_eq_one_not_root hLt_deg
    intro hev
    let r : ℚ := -Lt.coeff 0 / Lt.coeff 1
    have hr_mem : r ∈ p'.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp'0]
      exact hev
    have hLtr : Lt.eval r = 0 := by
      have h1 := eq_C_mul_X_add_C_of_natDegree_le_one hLt_deg_le
      conv_lhs => rw [h1]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
      field_simp [hLt_c1]
      ring
    have hL0r : L₀.eval r ≠ 0 := by
      intro h0
      have hL1r : L₁.eval r = 0 := by
        have : L₁.eval r - t * L₀.eval r = 0 := by simpa [Lt] using hLtr
        rwa [h0, mul_zero, sub_zero] at this
      rcases hcop01 with ⟨u, v, huv⟩
      have := congr_arg (fun f : ℚ[X] => f.eval r) huv
      simp [h0, hL1r] at this
    have hteq : t = L₁.eval r / L₀.eval r := by
      have : L₁.eval r - t * L₀.eval r = 0 := by simpa [Lt] using hLtr
      field_simp [hL0r]
      linear_combination -this
    exact ht_roots r hr_mem hteq
  have hcop_all : IsCoprime p' (D' * Lt) := hcop_pD.mul_right hcop_pLt
  have hsp_pencil : ∀ s : ℤ, (p' + C (s : ℚ) * (D' * Lt)).Splits := by
    intro s
    have hDLt_mem : D * Lt ∈ W := by
      have heq : D * Lt = p₁ - t • p₀ := by
        rw [Polynomial.smul_eq_C_mul, hp₁_eq, hp₀_eq]
        simp only [Lt]
        ring
      rw [heq]
      exact W.sub_mem hp₁W (W.smul_mem t hp₀W)
    have hmem : p + C (s : ℚ) * (D * Lt) ∈ W := by
      rw [← Polynomial.smul_eq_C_mul]
      exact W.add_mem hpW (W.smul_mem _ hDLt_mem)
    have hsp_s : (p + C (s : ℚ) * (D * Lt)).Splits := hW _ hmem
    have hfac : p + C (s : ℚ) * (D * Lt) = E * (p' + C (s : ℚ) * (D' * Lt)) := by
      conv_lhs => rw [hp_eq, hD_eq]
      ring
    by_cases h0 : p + C (s : ℚ) * (D * Lt) = 0
    · rw [hfac] at h0
      rw [(mul_eq_zero.mp h0).resolve_left hE0]
      exact Polynomial.Splits.zero
    · exact hsp_s.of_dvd h0 ⟨E, by rw [hfac, mul_comm]⟩
  obtain ⟨hp'_deg, hD'Lt_deg⟩ := natDegree_le_one_of_coprime_splits_pencil hcop_all hsp_pencil
  have hLt_ne0 : Lt ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hLt_deg; omega
  have hD'_deg : D'.natDegree = 0 := by
    have hsum := Polynomial.natDegree_mul hD'0 hLt_ne0
    omega
  let d0 := D'.coeff 0
  let a1 := p'.coeff 1
  let a0 := p'.coeff 0
  have hD'_eqC : D' = C d0 := Polynomial.eq_C_of_natDegree_eq_zero hD'_deg
  have hD'c0 : d0 ≠ 0 := fun h0 => hD'0 (by rw [hD'_eqC, h0, C_0])
  have hE_eq : E = D * C d0⁻¹ := by
    rw [hD_eq, hD'_eqC, mul_assoc, ← C_mul, mul_inv_cancel₀ hD'c0, C_1, mul_one]
  have hp'_lin : p' = C a1 * X + C a0 := eq_C_mul_X_add_C_of_natDegree_le_one hp'_deg
  refine ⟨d0⁻¹ * a1, d0⁻¹ * a0, ?_⟩
  rw [hp_eq, hE_eq, hp'_lin]
  simp only [C_mul]
  ring

noncomputable def homogEval {m : ℕ} (f : ℚ[X]) (d₀ : ℕ) (A B : MvPolynomial (Fin m) ℚ) :
    MvPolynomial (Fin m) ℚ :=
  ∑ i ∈ Finset.range (d₀ + 1), MvPolynomial.C (f.coeff i) * (-B) ^ i * A ^ (d₀ - i)

lemma eval_homogEval {m : ℕ} (f : ℚ[X]) (d₀ : ℕ) (hf : f.natDegree ≤ d₀)
    (A B : MvPolynomial (Fin m) ℚ) (y : Fin m → ℚ) (hA : MvPolynomial.eval y A ≠ 0) :
    MvPolynomial.eval y (homogEval f d₀ A B) =
      (MvPolynomial.eval y A) ^ d₀ * f.eval (-MvPolynomial.eval y B / MvPolynomial.eval y A) := by
  simp only [homogEval, map_sum, map_mul, map_pow, map_neg, MvPolynomial.eval_C]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hile : i ≤ d₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hdiv : (-MvPolynomial.eval y B / MvPolynomial.eval y A) ^ i =
      (-MvPolynomial.eval y B) ^ i / (MvPolynomial.eval y A) ^ i := div_pow _ _ _
  rw [hdiv]
  have hpow : (MvPolynomial.eval y A) ^ d₀ =
      (MvPolynomial.eval y A) ^ (d₀ - i) * (MvPolynomial.eval y A) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hile]
  have hAi0 : (MvPolynomial.eval y A) ^ i ≠ 0 := pow_ne_zero i hA
  rw [hpow]
  field_simp [hAi0]

lemma no_rank1_linear_sequence {m : ℕ} (hm : 2 ≤ m) (L : Fin (m + 1) → ℚ[X])
    (hdeg : ∀ k : Fin (m + 1), (L k).natDegree ≤ 1)
    (hspan : ¬ ∃ L₀ : ℚ[X], ∀ k : Fin (m + 1), ∃ c : ℚ, L k = C c * L₀)
    (hminor : ∀ i j : Fin m,
      L ⟨m - i.1, by omega⟩ * L ⟨m - 1 - j.1, by omega⟩ =
      L ⟨m - j.1, by omega⟩ * L ⟨m - 1 - i.1, by omega⟩) : False := by
  have hrow1_ne : ∃ i : Fin m, L ⟨m - i.1, by omega⟩ ≠ 0 := by
    by_contra h
    push Not at h
    apply hspan
    refine ⟨L ⟨0, by omega⟩, fun k => ?_⟩
    by_cases hk : k.1 = 0
    · refine ⟨1, ?_⟩
      have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
      rw [hk0, C_1, one_mul]
    · refine ⟨0, ?_⟩
      have hspec := h ⟨m - k.1, by omega⟩
      have heq : (⟨m - (m - k.1), by omega⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp; omega)
      rw [heq] at hspec
      rw [hspec, C_0, zero_mul]
  have hrow2_ne : ∃ j : Fin m, L ⟨m - 1 - j.1, by omega⟩ ≠ 0 := by
    by_contra h
    push Not at h
    apply hspan
    refine ⟨L ⟨m, by omega⟩, fun k => ?_⟩
    by_cases hk : k.1 = m
    · refine ⟨1, ?_⟩
      have hkm : k = ⟨m, by omega⟩ := Fin.ext hk
      rw [hkm, C_1, one_mul]
    · refine ⟨0, ?_⟩
      have hspec := h ⟨m - 1 - k.1, by omega⟩
      have heq : (⟨m - 1 - (m - 1 - k.1), by omega⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp; omega)
      rw [heq] at hspec
      rw [hspec, C_0, zero_mul]
  obtain ⟨j₀, hj₀⟩ := hrow2_ne
  obtain ⟨i₀, hi₀⟩ := hrow1_ne
  have hpair_ne : L ⟨m - j₀.1, by omega⟩ ≠ 0 := by
    intro h0
    have hm' := hminor i₀ j₀
    rw [h0, zero_mul] at hm'
    rcases mul_eq_zero.mp hm' with h1 | h2
    · exact hi₀ h1
    · exact hj₀ h2
  set A := L ⟨m - j₀.1, by omega⟩
  set B := L ⟨m - 1 - j₀.1, by omega⟩
  set G := EuclideanDomain.gcd A B
  have hG0 : G ≠ 0 := fun h0 => hpair_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left A B))
  set p := A / G
  set q := B / G
  have hAeq : A = G * p := (EuclideanDomain.mul_div_cancel' hG0 (EuclideanDomain.gcd_dvd_left A B)).symm
  have hBeq : B = G * q := (EuclideanDomain.mul_div_cancel' hG0 (EuclideanDomain.gcd_dvd_right A B)).symm
  have hp0 : p ≠ 0 := fun h0 => hpair_ne (by rw [hAeq, h0, mul_zero])
  have hq0 : q ≠ 0 := fun h0 => hj₀ (by rw [hBeq, h0, mul_zero])
  have hcop_pq : IsCoprime p q := by
    refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
    have hbez : G = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B :=
      EuclideanDomain.gcd_eq_gcd_ab A B
    have hmul : G * (EuclideanDomain.gcdA A B * p + EuclideanDomain.gcdB A B * q) = G * 1 := by
      rw [mul_one]
      calc G * (EuclideanDomain.gcdA A B * p + EuclideanDomain.gcdB A B * q)
          = (G * p) * EuclideanDomain.gcdA A B + (G * q) * EuclideanDomain.gcdB A B := by ring
        _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [← hAeq, ← hBeq]
        _ = G := hbez.symm
    exact mul_left_cancel₀ hG0 hmul
  have hstep : ∀ k : ℕ, (hk : k < m) → L ⟨k + 1, by omega⟩ * q = L ⟨k, by omega⟩ * p := by
    intro k hk
    have hmin := hminor ⟨m - 1 - k, by omega⟩ j₀
    have hi1 : (⟨m - (m - 1 - k), by omega⟩ : Fin (m + 1)) = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hi2 : (⟨m - 1 - (m - 1 - k), by omega⟩ : Fin (m + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi1, hi2] at hmin
    have hmul : G * (L ⟨k + 1, by omega⟩ * q) = G * (L ⟨k, by omega⟩ * p) := by
      calc G * (L ⟨k + 1, by omega⟩ * q)
          = L ⟨k + 1, by omega⟩ * B := by rw [hBeq]; ring
        _ = A * L ⟨k, by omega⟩ := hmin
        _ = G * (L ⟨k, by omega⟩ * p) := by rw [hAeq]; ring
    exact mul_left_cancel₀ hG0 hmul
  have hpow : ∀ k : ℕ, (hk : k ≤ m) → L ⟨k, by omega⟩ * q ^ k = L ⟨0, by omega⟩ * p ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := hstep k (by omega)
      have h2 := ih (by omega)
      calc L ⟨k + 1, by omega⟩ * q ^ (k + 1)
          = (L ⟨k + 1, by omega⟩ * q) * q ^ k := by ring
        _ = (L ⟨k, by omega⟩ * p) * q ^ k := by rw [h1]
        _ = (L ⟨k, by omega⟩ * q ^ k) * p := by ring
        _ = (L ⟨0, by omega⟩ * p ^ k) * p := by rw [h2]
        _ = L ⟨0, by omega⟩ * p ^ (k + 1) := by ring
  have hL0_ne0 : L ⟨0, by omega⟩ ≠ 0 := by
    intro h0
    have hjm := hpow (m - 1 - j₀.1) (by omega)
    rw [h0, zero_mul] at hjm
    have hqj : q ^ (m - 1 - j₀.1) ≠ 0 := pow_ne_zero _ hq0
    exact hj₀ ((mul_eq_zero.mp hjm).resolve_right hqj)
  have hLm_ne0 : L ⟨m, by omega⟩ ≠ 0 := by
    intro h0
    have hm_eq := hpow m (le_refl m)
    rw [h0, zero_mul] at hm_eq
    exact hL0_ne0 ((mul_eq_zero.mp hm_eq.symm).resolve_right (pow_ne_zero m hp0))
  have hm_eq := hpow m (le_refl m)
  have hcop_pow : IsCoprime (p ^ m) (q ^ m) := (hcop_pq.pow_left).pow_right
  have hq_dvd : q ^ m ∣ L ⟨0, by omega⟩ :=
    hcop_pow.symm.dvd_of_dvd_mul_right ⟨L ⟨m, by omega⟩, by rw [← hm_eq]; ring⟩
  have hp_dvd : p ^ m ∣ L ⟨m, by omega⟩ :=
    hcop_pow.dvd_of_dvd_mul_right ⟨L ⟨0, by omega⟩, by rw [hm_eq]; ring⟩
  have hq_deg : q.natDegree = 0 := by
    have hle : (q ^ m).natDegree ≤ (L ⟨0, by omega⟩).natDegree :=
      Polynomial.natDegree_le_of_dvd hq_dvd hL0_ne0
    rw [Polynomial.natDegree_pow] at hle
    have hL0d := hdeg ⟨0, by omega⟩
    nlinarith
  have hp_deg : p.natDegree = 0 := by
    have hle : (p ^ m).natDegree ≤ (L ⟨m, by omega⟩).natDegree :=
      Polynomial.natDegree_le_of_dvd hp_dvd hLm_ne0
    rw [Polynomial.natDegree_pow] at hle
    have hLmd := hdeg ⟨m, by omega⟩
    nlinarith
  let q0 := q.coeff 0
  let p0 := p.coeff 0
  have hqC : q = C q0 := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hpC : p = C p0 := Polynomial.eq_C_of_natDegree_eq_zero hp_deg
  have hqc0 : q0 ≠ 0 := fun h0 => hq0 (by rw [hqC, h0, C_0])
  apply hspan
  refine ⟨L ⟨0, by omega⟩, fun k => ?_⟩
  refine ⟨(p0 / q0) ^ k.1, ?_⟩
  have hk_eq := hpow k.1 (by omega)
  rw [hqC, hpC, ← C_pow, ← C_pow] at hk_eq
  have hmul : L k * C (q0 ^ k.1) = C ((p0 / q0) ^ k.1) * L ⟨0, by omega⟩ * C (q0 ^ k.1) := by
    rw [hk_eq]
    have h1 : (p0 / q0) ^ k.1 * q0 ^ k.1 = p0 ^ k.1 := by
      rw [← mul_pow, div_mul_cancel₀ _ hqc0]
    calc L ⟨0, by omega⟩ * C (p0 ^ k.1)
        = C ((p0 / q0) ^ k.1 * q0 ^ k.1) * L ⟨0, by omega⟩ := by
          rw [h1, mul_comm]
      _ = C ((p0 / q0) ^ k.1) * L ⟨0, by omega⟩ * C (q0 ^ k.1) := by
          rw [C_mul]; ring
  exact mul_right_cancel₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero k.1 hqc0)) hmul





lemma isCoprime_of_natDegree_le_one_linIndep {L₀ L₁ : ℚ[X]}
    (h0 : L₀.natDegree ≤ 1) (h1 : L₁.natDegree ≤ 1)
    (hL0 : L₀ ≠ 0) (hind : ∀ c : ℚ, L₁ ≠ C c * L₀) :
    IsCoprime L₀ L₁ := by
  let a0 := L₀.coeff 1
  let b0 := L₀.coeff 0
  let a1 := L₁.coeff 1
  let b1 := L₁.coeff 0
  have hL0eq : L₀ = C a0 * X + C b0 := eq_C_mul_X_add_C_of_natDegree_le_one h0
  have hL1eq : L₁ = C a1 * X + C b1 := eq_C_mul_X_add_C_of_natDegree_le_one h1
  have hdet : a0 * b1 - b0 * a1 ≠ 0 := by
    intro h0d
    by_cases ha0 : a0 = 0
    · have hb0 : b0 ≠ 0 := fun hz => hL0 (by rw [hL0eq, ha0, hz]; simp)
      have ha1 : a1 = 0 := by
        rw [ha0, zero_mul, zero_sub, neg_eq_zero] at h0d
        exact (mul_eq_zero.mp h0d).resolve_left hb0
      apply hind (b1 / b0)
      rw [hL1eq, hL0eq, ha0, ha1]
      simp only [C_0, zero_mul, zero_add, ← C_mul, div_mul_cancel₀ _ hb0]
    · apply hind (a1 / a0)
      rw [hL1eq, hL0eq]
      have hb1 : b1 = (a1 / a0) * b0 := by
        field_simp [ha0]; linear_combination h0d
      rw [hb1, mul_add, ← mul_assoc, ← C_mul, ← C_mul, div_mul_cancel₀ _ ha0]
  let d := a0 * b1 - b0 * a1
  refine ⟨C (-a1 / d), C (a0 / d), ?_⟩
  rw [hL0eq, hL1eq]
  have hcalc : C (-a1 / d) * (C a0 * X + C b0) + C (a0 / d) * (C a1 * X + C b1) =
      (C (-a1 / d) * C a0 + C (a0 / d) * C a1) * X +
      (C (-a1 / d) * C b0 + C (a0 / d) * C b1) := by ring
  rw [hcalc, ← C_mul, ← C_mul, ← C_mul, ← C_mul, ← C_add, ← C_add]
  have hX0 : -a1 / d * a0 + a0 / d * a1 = 0 := by
    have hd' : d ≠ 0 := hdet
    field_simp [hd']; ring
  have hC1 : -a1 / d * b0 + a0 / d * b1 = 1 := by
    have hd' : d ≠ 0 := hdet
    field_simp [hd']; dsimp only [d]; ring
  rw [hX0, hC1, C_0, C_1, zero_mul, zero_add]

lemma split_prod_X_add_C {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (∏ i ∈ s, (X + C (f i))).Splits := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.Splits.one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine (Polynomial.Splits.of_natDegree_le_one ?_).mul ih
    exact (Polynomial.natDegree_add_le _ _).trans (by simp)

lemma split_prod_X_sub_C {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (∏ i ∈ s, (X - C (f i))).Splits := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.Splits.one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (Polynomial.Splits.X_sub_C _).mul ih

lemma no_minimal_ge_three (T : ℚ[X] →ₗ[ℚ] ℚ[X])
    (hT : ∀ f : ℚ[X], f.Splits → (T f).Splits)
    (m : ℕ) (hm : 2 ≤ m) (D : ℚ[X]) (hD0 : D ≠ 0)
    (L : Fin (m + 1) → ℚ[X])
    (hLdeg : ∀ k : Fin (m + 1), (L k).natDegree ≤ 1)
    (hTpow : ∀ k : Fin (m + 1), T (X ^ k.1) = D * L k)
    (hspan : ¬ ∃ L₀ : ℚ[X], ∀ k : Fin (m + 1), ∃ c : ℚ, L k = C c * L₀)
    (hPN_not : ¬ ∃ a b : ℚ, T (X ^ (m + 1)) = D * (C a * X + C b)) : False := by
  let a : Fin (m + 1) → ℚ := fun k => (L k).coeff 1
  let b : Fin (m + 1) → ℚ := fun k => (L k).coeff 0
  have hLeq : ∀ k : Fin (m + 1), L k = C (a k) * X + C (b k) :=
    fun k => eq_C_mul_X_add_C_of_natDegree_le_one (hLdeg k)
  set PN := T (X ^ (m + 1))
  set E := EuclideanDomain.gcd PN D
  have hE0 : E ≠ 0 := fun h0 => hD0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right PN D))
  have hPN_eq : PN = E * (PN / E) :=
    (EuclideanDomain.mul_div_cancel' hE0 (EuclideanDomain.gcd_dvd_left PN D)).symm
  have hD_eq : D = E * (D / E) :=
    (EuclideanDomain.mul_div_cancel' hE0 (EuclideanDomain.gcd_dvd_right PN D)).symm
  set P' := PN / E
  set D' := D / E
  have hD'0 : D' ≠ 0 := fun h0 => hD0 (by rw [hD_eq, h0, mul_zero])
  have hcop_PD : IsCoprime P' D' := by
    refine ⟨EuclideanDomain.gcdA PN D, EuclideanDomain.gcdB PN D, ?_⟩
    have hbez : E = PN * EuclideanDomain.gcdA PN D + D * EuclideanDomain.gcdB PN D :=
      EuclideanDomain.gcd_eq_gcd_ab PN D
    have hmul : E * (EuclideanDomain.gcdA PN D * P' + EuclideanDomain.gcdB PN D * D') = E * 1 := by
      rw [mul_one]
      calc E * (EuclideanDomain.gcdA PN D * P' + EuclideanDomain.gcdB PN D * D')
          = (E * P') * EuclideanDomain.gcdA PN D + (E * D') * EuclideanDomain.gcdB PN D := by ring
        _ = PN * EuclideanDomain.gcdA PN D + D * EuclideanDomain.gcdB PN D := by rw [← hPN_eq, ← hD_eq]
        _ = E := hbez.symm
    exact mul_left_cancel₀ hE0 hmul
  let A : MvPolynomial (Fin m) ℚ :=
    MvPolynomial.C (a ⟨m, by omega⟩) +
      ∑ k : Fin m, MvPolynomial.C (a ⟨m - 1 - k.1, by omega⟩) * MvPolynomial.X k
  let B : MvPolynomial (Fin m) ℚ :=
    MvPolynomial.C (b ⟨m, by omega⟩) +
      ∑ k : Fin m, MvPolynomial.C (b ⟨m - 1 - k.1, by omega⟩) * MvPolynomial.X k
  let Γ : MvPolynomial (Fin m) ℚ :=
    ∑ k : Fin m, MvPolynomial.C (a ⟨m - k.1, by omega⟩) * MvPolynomial.X k
  let Δ : MvPolynomial (Fin m) ℚ :=
    ∑ k : Fin m, MvPolynomial.C (b ⟨m - k.1, by omega⟩) * MvPolynomial.X k
  let d₀ : ℕ := max P'.natDegree D'.natDegree
  let F : MvPolynomial (Fin m) ℚ :=
    A * (A * homogEval P' d₀ A B + homogEval D' d₀ A B * (Δ * A - Γ * B))
  let esymm_vec : Fin m → MvPolynomial (Fin m) ℚ :=
    fun k => MvPolynomial.esymm (Fin m) ℚ (k.1 + 1)
  have hF_eval_esymm : ∀ r : Fin m → ℚ,
      MvPolynomial.eval r (MvPolynomial.aeval esymm_vec F) = 0 := by
    intro r
    let y : Fin m → ℚ := fun k => MvPolynomial.eval r (esymm_vec k)
    have hev_eq : MvPolynomial.eval r (MvPolynomial.aeval esymm_vec F) = MvPolynomial.eval y F := by
      rw [MvPolynomial.aeval_def]
      exact (MvPolynomial.eval_assoc (R := ℚ) esymm_vec r F).symm
    rw [hev_eq]
    by_cases hAy : MvPolynomial.eval y A = 0
    · simp [F, hAy]
    -- Vieta expansion for q_r = ∏ (X + C (r i))
    let qr : ℚ[X] := ∏ i : Fin m, (X + C (r i))
    have hvieta : qr = ∑ j ∈ Finset.range (m + 1),
        C (MvPolynomial.eval r (MvPolynomial.esymm (Fin m) ℚ j)) * X ^ (m - j) := by
      have hmv := MvPolynomial.prod_C_add_X_eq_sum_esymm (σ := Fin m) (R := ℚ)
      have hcard : Fintype.card (Fin m) = m := Fintype.card_fin m
      rw [hcard] at hmv
      have hmap := congr_arg (Polynomial.map (MvPolynomial.eval r)) hmv
      simp only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
        MvPolynomial.eval_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow] at hmap
      exact hmap
    have hqr_sum : qr = X ^ m + ∑ k : Fin m, C (y k) * X ^ (m - 1 - k.1) := by
      rw [hvieta, Finset.sum_range_succ']
      simp only [Nat.sub_zero, MvPolynomial.esymm_zero, map_one, C_1, one_mul, add_comm]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun k => C (MvPolynomial.eval r (MvPolynomial.esymm (Fin m) ℚ (k + 1))) * X ^ (m - 1 - k))]
      apply Finset.sum_congr rfl
      intro k _
      have : m - (k + 1) = m - 1 - k := by omega
      rw [this]
    have hXqr_sum : X * qr = X ^ (m + 1) + ∑ k : Fin m, C (y k) * X ^ (m - k.1) := by
      rw [hqr_sum, mul_add, Finset.mul_sum]
      have h1 : (X : ℚ[X]) * X ^ m = X ^ (m + 1) := by ring
      rw [h1]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      have hexp : m - 1 - k.1 + 1 = m - k.1 := by omega
      calc X * (C (y k) * X ^ (m - 1 - k.1))
          = C (y k) * (X ^ (m - 1 - k.1) * X) := by ring
        _ = C (y k) * X ^ (m - 1 - k.1 + 1) := by rw [pow_succ]
        _ = C (y k) * X ^ (m - k.1) := by rw [hexp]
    have hTqr : T qr = D * (C (MvPolynomial.eval y A) * X + C (MvPolynomial.eval y B)) := by
      rw [hqr_sum, map_add, map_sum]
      have h1 : T (X ^ m) = D * L ⟨m, by omega⟩ := hTpow ⟨m, by omega⟩
      have h2 : ∀ k : Fin m, T (C (y k) * X ^ (m - 1 - k.1)) =
          D * (C (y k) * L ⟨m - 1 - k.1, by omega⟩) := by
        intro k
        rw [← Polynomial.smul_eq_C_mul, map_smul, hTpow ⟨m - 1 - k.1, by omega⟩,
          Polynomial.smul_eq_C_mul]
        ring
      rw [h1, Finset.sum_congr rfl (fun k _ => h2 k), ← Finset.mul_sum, ← mul_add]
      congr 1
      simp only [A, B, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        C_add, map_sum, C_mul, add_mul, Finset.sum_mul]
      rw [hLeq ⟨m, by omega⟩]
      have hsumL : ∑ k : Fin m, C (y k) * L ⟨m - 1 - k.1, by omega⟩ =
          (∑ k : Fin m, C (a ⟨m - 1 - k.1, by omega⟩) * C (y k) * X) +
          (∑ k : Fin m, C (b ⟨m - 1 - k.1, by omega⟩) * C (y k)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [hLeq ⟨m - 1 - k.1, by omega⟩]
        ring
      rw [hsumL]
      ring
    have hTXqr : T (X * qr) = PN + D * (C (MvPolynomial.eval y Γ) * X + C (MvPolynomial.eval y Δ)) := by
      rw [hXqr_sum, map_add, map_sum]
      have h2 : ∀ k : Fin m, T (C (y k) * X ^ (m - k.1)) =
          D * (C (y k) * L ⟨m - k.1, by omega⟩) := by
        intro k
        rw [← Polynomial.smul_eq_C_mul, map_smul, hTpow ⟨m - k.1, by omega⟩,
          Polynomial.smul_eq_C_mul]
        ring
      rw [Finset.sum_congr rfl (fun k _ => h2 k), ← Finset.mul_sum]
      congr 2
      simp only [Γ, Δ, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        C_mul, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [hLeq ⟨m - k.1, by omega⟩]
      ring
    let Qy : ℚ[X] := C (MvPolynomial.eval y A) * X + C (MvPolynomial.eval y B)
    let Ry : ℚ[X] := C (MvPolynomial.eval y Γ) * X + C (MvPolynomial.eval y Δ)
    have hQy_deg : Qy.natDegree = 1 := by
      apply le_antisymm
      · exact (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
      · exact Polynomial.le_natDegree_of_ne_zero (by simpa [Qy] using hAy)
    have hQy_c1 : Qy.coeff 1 = MvPolynomial.eval y A := by simp [Qy]
    have hQy_c0 : Qy.coeff 0 = MvPolynomial.eval y B := by simp [Qy]
    have hroot_PR : (P' + D' * Ry).eval (-MvPolynomial.eval y B / MvPolynomial.eval y A) = 0 := by
      by_contra hne
      have hcop_Q : IsCoprime (P' + D' * Ry) Qy := by
        apply isCoprime_of_natDegree_eq_one_not_root hQy_deg
        rwa [hQy_c0, hQy_c1]
      have hcop_D : IsCoprime (P' + D' * Ry) D' := by
        rcases hcop_PD with ⟨u, v, huv⟩
        refine ⟨u, v - u * Ry, ?_⟩
        linear_combination huv
      have hcop_DQ : IsCoprime (P' + D' * Ry) (D' * Qy) := hcop_D.mul_right hcop_Q
      have hsp_p : ∀ t : ℤ, ((P' + D' * Ry) + C (t : ℚ) * (D' * Qy)).Splits := by
        intro t
        have hf_sp : ((X + C (t : ℚ)) * qr).Splits :=
          (Polynomial.Splits.of_natDegree_le_one (by exact (Polynomial.natDegree_add_le _ _).trans (by simp))).mul
            (split_prod_X_add_C Finset.univ r)
        have hT_sp : (T ((X + C (t : ℚ)) * qr)).Splits := hT _ hf_sp
        have hT_eq : T ((X + C (t : ℚ)) * qr) = E * ((P' + D' * Ry) + C (t : ℚ) * (D' * Qy)) := by
          have hlin : (X + C (t : ℚ)) * qr = X * qr + (t : ℚ) • qr := by
            rw [Polynomial.smul_eq_C_mul]; ring
          rw [hlin, map_add, map_smul, hTXqr, hTqr, Polynomial.smul_eq_C_mul]
          conv_lhs => rw [hPN_eq, hD_eq]
          ring
        by_cases h0 : T ((X + C (t : ℚ)) * qr) = 0
        · rw [hT_eq] at h0
          rw [(mul_eq_zero.mp h0).resolve_left hE0]
          exact Polynomial.Splits.zero
        · exact hT_sp.of_dvd h0 ⟨E, by rw [hT_eq, mul_comm]⟩
      obtain ⟨hPR_deg, hDQ_deg⟩ := natDegree_le_one_of_coprime_splits_pencil hcop_DQ hsp_p
      have hQy_ne0 : Qy ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hQy_deg; omega
      have hD'_deg : D'.natDegree = 0 := by
        have hsum := Polynomial.natDegree_mul hD'0 hQy_ne0
        omega
      let d0 := D'.coeff 0
      let p1 := P'.coeff 1
      let p0 := P'.coeff 0
      have hD'C : D' = C d0 := Polynomial.eq_C_of_natDegree_eq_zero hD'_deg
      have hD'c0 : d0 ≠ 0 := fun h0 => hD'0 (by rw [hD'C, h0, C_0])
      have hRy_deg : Ry.natDegree ≤ 1 := by
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
      have hD'Ry_deg : (D' * Ry).natDegree ≤ 1 := by
        rw [hD'C]; exact (Polynomial.natDegree_C_mul_le _ _).trans hRy_deg
      have hP'_deg : P'.natDegree ≤ 1 := by
        have : P' = (P' + D' * Ry) - D' * Ry := by ring
        rw [this]
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le hPR_deg hD'Ry_deg)
      apply hPN_not
      have hE_eq : E = D * C d0⁻¹ := by
        rw [hD_eq, hD'C, mul_assoc, ← C_mul, mul_inv_cancel₀ hD'c0, C_1, mul_one]
      have hP'lin : P' = C p1 * X + C p0 := eq_C_mul_X_add_C_of_natDegree_le_one hP'_deg
      refine ⟨d0⁻¹ * p1, d0⁻¹ * p0, ?_⟩
      rw [hPN_eq, hE_eq, hP'lin]
      simp only [C_mul]
      ring
    -- Now compute MvPolynomial.eval y F = 0 from hroot_PR
    simp only [F, map_mul, map_add, map_sub]
    rw [eval_homogEval P' d₀ (le_max_left _ _) A B y hAy,
        eval_homogEval D' d₀ (le_max_right _ _) A B y hAy]
    have hPR_exp : P'.eval (-MvPolynomial.eval y B / MvPolynomial.eval y A) +
        D'.eval (-MvPolynomial.eval y B / MvPolynomial.eval y A) *
          (MvPolynomial.eval y Γ * (-MvPolynomial.eval y B / MvPolynomial.eval y A) +
            MvPolynomial.eval y Δ) = 0 := by
      simpa [Ry] using hroot_PR
    have hcalc : MvPolynomial.eval y A * ((MvPolynomial.eval y A) ^ d₀ *
        P'.eval (-MvPolynomial.eval y B / MvPolynomial.eval y A)) +
      (MvPolynomial.eval y A) ^ d₀ *
        D'.eval (-MvPolynomial.eval y B / MvPolynomial.eval y A) *
        (MvPolynomial.eval y Δ * MvPolynomial.eval y A -
          MvPolynomial.eval y Γ * MvPolynomial.eval y B) =
      (MvPolynomial.eval y A) ^ (d₀ + 1) *
        (P'.eval (-MvPolynomial.eval y B / MvPolynomial.eval y A) +
          D'.eval (-MvPolynomial.eval y B / MvPolynomial.eval y A) *
            (MvPolynomial.eval y Γ * (-MvPolynomial.eval y B / MvPolynomial.eval y A) +
              MvPolynomial.eval y Δ)) := by
      field_simp [hAy]
      ring
    rw [hcalc, hPR_exp, mul_zero, mul_zero]
  have hF_aeval0 : MvPolynomial.aeval esymm_vec F = 0 := by
    apply MvPolynomial.funext
    intro r
    rw [hF_eval_esymm r, map_zero]
  have hF0 : F = 0 := by
    have hinj := (MvPolynomial.esymmAlgEquiv (Fin m) ℚ (Fintype.card_fin m)).injective
    apply hinj
    apply Subtype.ext
    rw [map_zero]
    change (MvPolynomial.esymmAlgHom (Fin m) ℚ m F).val = 0
    rw [MvPolynomial.esymmAlgHom_apply]
    exact hF_aeval0
  -- From F = 0, for all y with eval y A ≠ 0, P'(x) + D'(x) * (eval y Δ + x * eval y Γ) = 0
  have hrel_y : ∀ y : Fin m → ℚ, MvPolynomial.eval y A ≠ 0 →
      P'.eval (-MvPolynomial.eval y B / MvPolynomial.eval y A) +
        D'.eval (-MvPolynomial.eval y B / MvPolynomial.eval y A) *
          (MvPolynomial.eval y Δ + (-MvPolynomial.eval y B / MvPolynomial.eval y A) * MvPolynomial.eval y Γ) = 0 := by
    intro y hAy
    have hFy : MvPolynomial.eval y F = 0 := by rw [hF0, map_zero]
    simp only [F, map_mul, map_add, map_sub] at hFy
    rw [eval_homogEval P' d₀ (le_max_left _ _) A B y hAy,
        eval_homogEval D' d₀ (le_max_right _ _) A B y hAy] at hFy
    have h1 := (mul_eq_zero.mp hFy).resolve_left hAy
    have hcalc : MvPolynomial.eval y A * ((MvPolynomial.eval y A) ^ d₀ *
        P'.eval (-MvPolynomial.eval y B / MvPolynomial.eval y A)) +
      (MvPolynomial.eval y A) ^ d₀ *
        D'.eval (-MvPolynomial.eval y B / MvPolynomial.eval y A) *
        (MvPolynomial.eval y Δ * MvPolynomial.eval y A -
          MvPolynomial.eval y Γ * MvPolynomial.eval y B) =
      (MvPolynomial.eval y A) ^ (d₀ + 1) *
        (P'.eval (-MvPolynomial.eval y B / MvPolynomial.eval y A) +
          D'.eval (-MvPolynomial.eval y B / MvPolynomial.eval y A) *
            (MvPolynomial.eval y Δ + (-MvPolynomial.eval y B / MvPolynomial.eval y A) * MvPolynomial.eval y Γ)) := by
      field_simp [hAy]
      ring
    rw [hcalc] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero (d₀ + 1) hAy)
  -- Helper: evaluate B + x * A and Δ + x * Γ
  have hev_BA : ∀ (y : Fin m → ℚ) (x : ℚ),
      MvPolynomial.eval y B + x * MvPolynomial.eval y A =
        (L ⟨m, by omega⟩).eval x + ∑ k : Fin m, (L ⟨m - 1 - k.1, by omega⟩).eval x * y k := by
    intro y x
    simp only [A, B, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      mul_add, Finset.mul_sum]
    have h1 : ∀ k : Fin (m + 1), (L k).eval x = a k * x + b k := by
      intro k; rw [hLeq k]; simp
    rw [h1 ⟨m, by omega⟩]
    have h2 : ∑ k : Fin m, (L ⟨m - 1 - k.1, by omega⟩).eval x * y k =
        (∑ k : Fin m, b ⟨m - 1 - k.1, by omega⟩ * y k) +
        (∑ k : Fin m, x * (a ⟨m - 1 - k.1, by omega⟩ * y k)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [h1 ⟨m - 1 - k.1, by omega⟩]
      ring
    rw [h2]
    ring
  have hev_DG : ∀ (y : Fin m → ℚ) (x : ℚ),
      MvPolynomial.eval y Δ + x * MvPolynomial.eval y Γ =
        ∑ k : Fin m, (L ⟨m - k.1, by omega⟩).eval x * y k := by
    intro y x
    simp only [Γ, Δ, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hLeq ⟨m - k.1, by omega⟩]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  -- Show there exists k₀ : Fin m with L (m - 1 - k₀) ≠ 0
  have hk₀_ex : ∃ k₀ : Fin m, L ⟨m - 1 - k₀.1, by omega⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    apply hspan
    refine ⟨L ⟨m, by omega⟩, fun k => ?_⟩
    by_cases hk : k.1 = m
    · exact ⟨1, by rw [show k = ⟨m, by omega⟩ from Fin.ext hk, C_1, one_mul]⟩
    · refine ⟨0, ?_⟩
      have hspec := h ⟨m - 1 - k.1, by omega⟩
      have heq : (⟨m - 1 - (m - 1 - k.1), by omega⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp; omega)
      rw [heq] at hspec
      rw [hspec, C_0, zero_mul]
  obtain ⟨k₀, hk₀_ne⟩ := hk₀_ex
  -- For any x with D'.eval x ≠ 0 and (L (m - 1 - k₀)).eval x ≠ 0, build y₀ with eval y₀ A ≠ 0 and eval y₀ B + x * eval y₀ A = 0
  have hy₀_ex : ∀ x : ℚ, (L ⟨m - 1 - k₀.1, by omega⟩).eval x ≠ 0 →
      ∃ y₀ : Fin m → ℚ, MvPolynomial.eval y₀ A ≠ 0 ∧ MvPolynomial.eval y₀ B + x * MvPolynomial.eval y₀ A = 0 := by
    intro x hxLk₀
    by_cases hdet_ex : ∃ k₁ k₂ : Fin m,
        a ⟨m - 1 - k₁.1, by omega⟩ * b ⟨m - 1 - k₂.1, by omega⟩ ≠
        a ⟨m - 1 - k₂.1, by omega⟩ * b ⟨m - 1 - k₁.1, by omega⟩
    · rcases hdet_ex with ⟨k₁, k₂, hdet⟩
      have hk12 : k₁ ≠ k₂ := fun h => hdet (by rw [h])
      let a₁ := a ⟨m - 1 - k₁.1, by omega⟩
      let a₂ := a ⟨m - 1 - k₂.1, by omega⟩
      let v₁ := (L ⟨m - 1 - k₁.1, by omega⟩).eval x
      let v₂ := (L ⟨m - 1 - k₂.1, by omega⟩).eval x
      have hv_det : a₁ * v₂ - a₂ * v₁ ≠ 0 := by
        have h1 : v₁ = a₁ * x + b ⟨m - 1 - k₁.1, by omega⟩ := by
          dsimp only [v₁, a₁]; rw [hLeq ⟨m - 1 - k₁.1, by omega⟩]; simp
        have h2 : v₂ = a₂ * x + b ⟨m - 1 - k₂.1, by omega⟩ := by
          dsimp only [v₂, a₂]; rw [hLeq ⟨m - 1 - k₂.1, by omega⟩]; simp
        rw [h1, h2]
        intro h0
        apply hdet
        linear_combination h0
      let det := a₁ * v₂ - a₂ * v₁
      let r₁ := 1 - a ⟨m, by omega⟩
      let r₂ := -(L ⟨m, by omega⟩).eval x
      let c₁ := (r₁ * v₂ - a₂ * r₂) / det
      let c₂ := (a₁ * r₂ - r₁ * v₁) / det
      let y₀ : Fin m → ℚ := fun k => if k = k₁ then c₁ else if k = k₂ then c₂ else 0
      refine ⟨y₀, ?_, ?_⟩
      · have hA_eq : MvPolynomial.eval y₀ A = a ⟨m, by omega⟩ + a₁ * c₁ + a₂ * c₂ := by
          simp only [A, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
          have hsum : ∑ k : Fin m, a ⟨m - 1 - k.1, by omega⟩ * y₀ k = a₁ * c₁ + a₂ * c₂ := by
            rw [Finset.sum_eq_add k₁ k₂ hk12]
            · simp [y₀, hk12.symm, a₁, a₂]
            · intro k _ h; simp [y₀, h.1, h.2]
            · intro h; exact (h (Finset.mem_univ _)).elim
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hsum]; ring
        rw [hA_eq]
        have h1 : a ⟨m, by omega⟩ + a₁ * c₁ + a₂ * c₂ = 1 := by
          simp only [c₁, c₂, r₁, det]
          field_simp [hv_det]; ring
        rw [h1]; exact one_ne_zero
      · rw [hev_BA]
        have hsum : ∑ k : Fin m, (L ⟨m - 1 - k.1, by omega⟩).eval x * y₀ k = v₁ * c₁ + v₂ * c₂ := by
          rw [Finset.sum_eq_add k₁ k₂ hk12]
          · simp [y₀, hk12.symm, v₁, v₂]
          · intro k _ h; simp [y₀, h.1, h.2]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum]
        have hvdet' : det ≠ 0 := hv_det
        dsimp only [c₁, c₂, r₂]
        field_simp [hvdet']
        dsimp only [det]
        ring
    · push_neg at hdet_ex
      -- All L (m - 1 - k) are proportional to L (m - 1 - k₀), so L m is lin indep from L (m - 1 - k₀)
      have hdet_m : a ⟨m, by omega⟩ * b ⟨m - 1 - k₀.1, by omega⟩ ≠
          a ⟨m - 1 - k₀.1, by omega⟩ * b ⟨m, by omega⟩ := by
        intro h0
        apply hspan
        refine ⟨L ⟨m - 1 - k₀.1, by omega⟩, fun k => ?_⟩
        have hdet_k : a k * b ⟨m - 1 - k₀.1, by omega⟩ = a ⟨m - 1 - k₀.1, by omega⟩ * b k := by
          by_cases hkm : k.1 = m
          · have hk : k = ⟨m, by omega⟩ := Fin.ext hkm
            rw [hk]; exact h0
          · have hk' := hdet_ex ⟨m - 1 - k.1, by omega⟩ k₀
            have heq : (⟨m - 1 - (m - 1 - k.1), by omega⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp; omega)
            rw [heq] at hk'
            exact hk'
        by_cases ha0 : a ⟨m - 1 - k₀.1, by omega⟩ = 0
        · have hb0 : b ⟨m - 1 - k₀.1, by omega⟩ ≠ 0 := fun hz =>
            hk₀_ne (by rw [hLeq ⟨m - 1 - k₀.1, by omega⟩, ha0, hz]; simp)
          have hak : a k = 0 := by
            rw [ha0, zero_mul] at hdet_k
            exact (mul_eq_zero.mp hdet_k).resolve_right hb0
          refine ⟨b k / b ⟨m - 1 - k₀.1, by omega⟩, ?_⟩
          rw [hLeq k, hLeq ⟨m - 1 - k₀.1, by omega⟩, hak, ha0]
          simp only [C_0, zero_mul, zero_add, ← C_mul, div_mul_cancel₀ _ hb0]
        · refine ⟨a k / a ⟨m - 1 - k₀.1, by omega⟩, ?_⟩
          rw [hLeq k, hLeq ⟨m - 1 - k₀.1, by omega⟩]
          have hbk : b k = (a k / a ⟨m - 1 - k₀.1, by omega⟩) * b ⟨m - 1 - k₀.1, by omega⟩ := by
            field_simp [ha0]; linear_combination -hdet_k
          rw [hbk, mul_add, ← mul_assoc, ← C_mul, ← C_mul, div_mul_cancel₀ _ ha0]
      let c₀ := -(L ⟨m, by omega⟩).eval x / (L ⟨m - 1 - k₀.1, by omega⟩).eval x
      let y₀ : Fin m → ℚ := fun k => if k = k₀ then c₀ else 0
      refine ⟨y₀, ?_, ?_⟩
      · have hA_eq : MvPolynomial.eval y₀ A = a ⟨m, by omega⟩ + a ⟨m - 1 - k₀.1, by omega⟩ * c₀ := by
          simp only [A, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
          rw [Finset.sum_eq_single k₀]
          · simp [y₀]
          · intro k _ hk; simp [y₀, hk]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hA_eq]
        intro h0
        have h1 : (L ⟨m, by omega⟩).eval x = a ⟨m, by omega⟩ * x + b ⟨m, by omega⟩ := by
          rw [hLeq ⟨m, by omega⟩]; simp
        have h2 : (L ⟨m - 1 - k₀.1, by omega⟩).eval x =
            a ⟨m - 1 - k₀.1, by omega⟩ * x + b ⟨m - 1 - k₀.1, by omega⟩ := by
          rw [hLeq ⟨m - 1 - k₀.1, by omega⟩]; simp
        have h3 : a ⟨m, by omega⟩ * (L ⟨m - 1 - k₀.1, by omega⟩).eval x -
            a ⟨m - 1 - k₀.1, by omega⟩ * (L ⟨m, by omega⟩).eval x = 0 := by
          have := congr_arg (· * (L ⟨m - 1 - k₀.1, by omega⟩).eval x) h0
          simp only [c₀, zero_mul] at this
          field_simp [hxLk₀] at this
          linear_combination this
        rw [h1, h2] at h3
        apply hdet_m
        linear_combination h3
      · rw [hev_BA]
        rw [Finset.sum_eq_single k₀]
        · simp only [y₀, ↓reduceIte, c₀]
          field_simp [hxLk₀]; ring
        · intro k _ hk; simp [y₀, hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
  -- Now prove every 2×2 minor vanishes as a polynomial
  apply no_rank1_linear_sequence hm L hLdeg hspan
  intro i j
  by_cases hij : i = j
  · rw [hij]
  apply Polynomial.funext
  -- Show the difference polynomial has infinitely many roots, hence is 0
  set diffP : ℚ[X] := L ⟨m - i.1, by omega⟩ * L ⟨m - 1 - j.1, by omega⟩ -
      L ⟨m - j.1, by omega⟩ * L ⟨m - 1 - i.1, by omega⟩
  suffices hdiff0 : diffP = 0 by
    intro x
    have := congr_arg (fun f : ℚ[X] => f.eval x) (sub_eq_zero.mp hdiff0)
    exact this
  by_contra hdiff_ne
  let badX : Finset ℚ := diffP.roots.toFinset ∪ D'.roots.toFinset ∪
      (L ⟨m - 1 - k₀.1, by omega⟩).roots.toFinset
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset badX
  have hx_diff : diffP.eval x ≠ 0 := by
    intro h0
    exact hx (Finset.mem_union_left _ (Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff_ne).mpr h0))))
  have hx_D' : D'.eval x ≠ 0 := by
    intro h0
    exact hx (Finset.mem_union_left _ (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD'0).mpr h0))))
  have hx_Lk₀ : (L ⟨m - 1 - k₀.1, by omega⟩).eval x ≠ 0 := by
    intro h0
    exact hx (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hk₀_ne).mpr h0)))
  obtain ⟨y₀, hy₀A, hy₀BA⟩ := hy₀_ex x hx_Lk₀
  let u : Fin m → ℚ := fun k =>
    if k = i then (L ⟨m - 1 - j.1, by omega⟩).eval x
    else if k = j then -(L ⟨m - 1 - i.1, by omega⟩).eval x
    else 0
  let sA : ℚ := ∑ k : Fin m, a ⟨m - 1 - k.1, by omega⟩ * u k
  -- Pick t ≠ 0 such that eval y₀ A + t * sA ≠ 0
  obtain ⟨t, ht0, htA⟩ : ∃ t : ℚ, t ≠ 0 ∧ MvPolynomial.eval y₀ A + t * sA ≠ 0 := by
    by_cases hsA : sA = 0
    · exact ⟨1, one_ne_zero, by simpa [hsA] using hy₀A⟩
    · let badT : Finset ℚ := {0, -MvPolynomial.eval y₀ A / sA}
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset badT
      refine ⟨t, fun h0 => ht (by simp [badT, h0]), fun h1 => ht ?_⟩
      simp only [badT, Finset.mem_insert, Finset.mem_singleton]
      right
      field_simp [hsA]
      linear_combination h1
  let y₁ : Fin m → ℚ := fun k => y₀ k + t * u k
  have hy₁A : MvPolynomial.eval y₁ A = MvPolynomial.eval y₀ A + t * sA := by
    simp only [A, y₁, sA, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hsum : ∑ k : Fin m, a ⟨m - 1 - k.1, by omega⟩ * (t * u k) =
        ∑ k : Fin m, t * (a ⟨m - 1 - k.1, by omega⟩ * u k) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]; ring
  have hy₁A_ne : MvPolynomial.eval y₁ A ≠ 0 := by rw [hy₁A]; exact htA
  have hu_orth : ∑ k : Fin m, (L ⟨m - 1 - k.1, by omega⟩).eval x * u k = 0 := by
    rw [Finset.sum_eq_add i j hij]
    · simp only [u, ↓reduceIte, Ne.symm hij]; ring
    · intro k _ h; simp [u, h.1, h.2]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hy₁BA : MvPolynomial.eval y₁ B + x * MvPolynomial.eval y₁ A = 0 := by
    rw [hev_BA]
    have hsum : ∑ k : Fin m, (L ⟨m - 1 - k.1, by omega⟩).eval x * y₁ k =
        (∑ k : Fin m, (L ⟨m - 1 - k.1, by omega⟩).eval x * y₀ k) +
        t * (∑ k : Fin m, (L ⟨m - 1 - k.1, by omega⟩).eval x * u k) := by
      simp only [y₁, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [hsum, hu_orth, mul_zero, add_zero, ← hev_BA]
    exact hy₀BA
  have hx0 : -MvPolynomial.eval y₀ B / MvPolynomial.eval y₀ A = x := by
    field_simp [hy₀A]; linear_combination -hy₀BA
  have hx1 : -MvPolynomial.eval y₁ B / MvPolynomial.eval y₁ A = x := by
    field_simp [hy₁A_ne]; linear_combination -hy₁BA
  have heq0 := hrel_y y₀ hy₀A
  have heq1 := hrel_y y₁ hy₁A_ne
  rw [hx0, hev_DG] at heq0
  rw [hx1, hev_DG] at heq1
  have hsum1 : ∑ k : Fin m, (L ⟨m - k.1, by omega⟩).eval x * y₁ k =
      (∑ k : Fin m, (L ⟨m - k.1, by omega⟩).eval x * y₀ k) +
      t * (∑ k : Fin m, (L ⟨m - k.1, by omega⟩).eval x * u k) := by
    simp only [y₁, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _; ring
  rw [hsum1] at heq1
  have hdiff_sum : D'.eval x * (t * ∑ k : Fin m, (L ⟨m - k.1, by omega⟩).eval x * u k) = 0 := by
    linear_combination heq1 - heq0
  have hwu : ∑ k : Fin m, (L ⟨m - k.1, by omega⟩).eval x * u k = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hdiff_sum).resolve_left hx_D')).resolve_left ht0
  rw [Finset.sum_eq_add i j hij] at hwu
  · simp only [u, ↓reduceIte, Ne.symm hij] at hwu
    apply hx_diff
    simp only [diffP, Polynomial.eval_sub, Polynomial.eval_mul]
    linear_combination hwu
  · intro k _ h; simp [u, h.1, h.2]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim





noncomputable def homogPoly (p : ℚ[X]) (d : ℕ) (L₀ L₁ : ℚ[X]) : ℚ[X] :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff k) * L₀ ^ (d - k) * L₁ ^ k

lemma homogPoly_mul_X_sub_C (p : ℚ[X]) (d : ℕ) (hp : p.natDegree ≤ d) (r : ℚ) (L₀ L₁ : ℚ[X]) :
    homogPoly (p * (X - C r)) (d + 1) L₀ L₁ = homogPoly p d L₀ L₁ * (L₁ - C r * L₀) := by
  have hterm1 : ∀ k : ℕ, C (p.coeff k) * L₀ ^ (d - k) * L₁ ^ k * L₁ =
      C (p.coeff k) * L₀ ^ (d - k) * L₁ ^ (k + 1) := by
    intro k
    rw [mul_assoc (C (p.coeff k) * L₀ ^ (d - k)), ← pow_succ]
  have hterm2 : ∀ k ≤ d, C (p.coeff k) * L₀ ^ (d - k) * L₁ ^ k * (C r * L₀) =
      C (r * p.coeff k) * L₀ ^ (d + 1 - k) * L₁ ^ k := by
    intro k hkd
    have hexp : d + 1 - k = d - k + 1 := by omega
    rw [hexp, pow_succ, C_mul]
    rw [mul_assoc (C (p.coeff k) * L₀ ^ (d - k)), mul_comm (L₁ ^ k) (C r * L₀),
        ← mul_assoc (C (p.coeff k) * L₀ ^ (d - k)), mul_assoc (C (p.coeff k)),
        mul_comm (L₀ ^ (d - k)) (C r * L₀), ← mul_assoc (C (p.coeff k)),
        mul_comm (C (p.coeff k)) (C r * L₀), mul_assoc (C r) L₀,
        mul_comm L₀ (C (p.coeff k)), ← mul_assoc (C r) (C (p.coeff k)),
        mul_assoc (C r * C (p.coeff k)) L₀, mul_comm L₀ (L₀ ^ (d - k)),
        ← mul_assoc (C r * C (p.coeff k))]
  have h1 : homogPoly p d L₀ L₁ * (L₁ - C r * L₀) =
      (∑ k ∈ Finset.range (d + 1), C (p.coeff k) * L₀ ^ (d - k) * L₁ ^ (k + 1)) -
      (∑ k ∈ Finset.range (d + 1), C (r * p.coeff k) * L₀ ^ (d + 1 - k) * L₁ ^ k) := by
    dsimp only [homogPoly]
    rw [mul_sub, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun k _ => hterm1 k),
      Finset.sum_congr rfl (fun k hk => hterm2 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))]
  rw [h1]
  have hsum1 : ∑ k ∈ Finset.range (d + 1), C (p.coeff k) * L₀ ^ (d - k) * L₁ ^ (k + 1) =
      ∑ j ∈ Finset.range (d + 2),
        (if j = 0 then 0 else C (p.coeff (j - 1)) * L₀ ^ (d + 1 - j) * L₁ ^ j) := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro k _
    have hexp : d + 1 - (k + 1) = d - k := by omega
    rw [hexp]
  have hsum2 : ∑ k ∈ Finset.range (d + 1), C (r * p.coeff k) * L₀ ^ (d + 1 - k) * L₁ ^ k =
      ∑ j ∈ Finset.range (d + 2), C (r * p.coeff j) * L₀ ^ (d + 1 - j) * L₁ ^ j := by
    conv_rhs => rw [Finset.sum_range_succ]
    have hcoeff0 : p.coeff (d + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hcoeff0]
  rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
  dsimp only [homogPoly]
  apply Finset.sum_congr rfl
  intro j _
  have hcoeff : (p * (X - C r)).coeff j = (if j = 0 then 0 else p.coeff (j - 1)) - r * p.coeff j := by
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C, mul_comm (p.coeff j) r]
    rcases j with _ | j
    · simp
    · simp [Polynomial.coeff_mul_X]
  rw [hcoeff]
  rcases j with _ | j
  · simp only [↓reduceIte, zero_sub, C_neg, neg_mul, zero_mul]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, C_sub,
      sub_mul]

lemma homogPoly_prod_X_sub_C {ι : Type*} (s : Finset ι) (r : ι → ℚ) (L₀ L₁ : ℚ[X]) :
    homogPoly (∏ i ∈ s, (X - C (r i))) s.card L₀ L₁ = ∏ i ∈ s, (L₁ - C (r i) * L₀) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [homogPoly]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha, mul_comm (X - C (r a)),
      mul_comm (L₁ - C (r a) * L₀)]
    have hdeg : (∏ i ∈ s, (X - C (r i))).natDegree ≤ s.card := by
      calc (∏ i ∈ s, (X - C (r i))).natDegree
          ≤ ∑ i ∈ s, (X - C (r i)).natDegree := Polynomial.natDegree_prod_le _ _
        _ = ∑ _i ∈ s, 1 := Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_sub_C (r i)
        _ = s.card := by simp
    rw [homogPoly_mul_X_sub_C _ s.card hdeg (r a) L₀ L₁, ih]

lemma exists_distinct_avoiding (n : ℕ) (S : Finset ℚ) :
    ∃ x : Fin n → ℚ, Function.Injective x ∧ ∀ i, x i ∉ S := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨x, hx_inj, hx_not⟩ := ih
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (S ∪ Finset.univ.image x)
    have hyS : y ∉ S := fun h => hy (Finset.mem_union_left _ h)
    have hyx : ∀ i : Fin n, y ≠ x i := fun i heq =>
      hy (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩))
    let x' : Fin (n + 1) → ℚ := Fin.cons y x
    refine ⟨x', ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => rfl) (fun j' hij => ?_) j
        simp only [x', Fin.cons_zero, Fin.cons_succ] at hij
        exact (hyx j' hij).elim
      · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
        · simp only [x', Fin.cons_zero, Fin.cons_succ] at hij
          exact (hyx i' hij.symm).elim
        · simp only [x', Fin.cons_succ] at hij
          exact congr_arg Fin.succ (hx_inj hij)
    · intro i
      refine Fin.cases hyS hx_not i

lemma prod_X_sub_C_dvd_of_roots {m : ℕ} (x : Fin m → ℚ) (hx : Function.Injective x)
    (Q : ℚ[X]) (hdvd : ∀ i : Fin m, X - C (x i) ∣ Q) :
    (∏ i : Fin m, (X - C (x i))) ∣ Q := by
  have hgen : ∀ s : Finset (Fin m), (∏ i ∈ s, (X - C (x i))) ∣ Q := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop : IsCoprime (X - C (x a)) (∏ i ∈ s, (X - C (x i))) := by
        apply IsCoprime.prod_right
        intro b hb
        have hne : x a ≠ x b := fun heq => ha (hx heq ▸ hb)
        refine ⟨C ((x b - x a)⁻¹), C (-(x b - x a)⁻¹), ?_⟩
        have hsub : x b - x a ≠ 0 := sub_ne_zero.mpr hne.symm
        have h1 : C (x b - x a)⁻¹ * (X - C (x a)) + C (-(x b - x a)⁻¹) * (X - C (x b)) =
            C ((x b - x a)⁻¹ * (x b - x a)) := by
          simp only [C_sub, C_neg, C_mul]
          ring
        rw [h1, inv_mul_cancel₀ hsub, C_1]
      exact hcop.mul_dvd (hdvd a) ih
  exact hgen Finset.univ

lemma case_N_eq_two (T : ℚ[X] →ₗ[ℚ] ℚ[X])
    (hT : ∀ f : ℚ[X], f.Splits → (T f).Splits)
    (D L₀ L₁ : ℚ[X]) (hD0 : D ≠ 0) (hDs : D.Splits)
    (hL0deg : L₀.natDegree ≤ 1) (hL1deg : L₁.natDegree ≤ 1)
    (hT1 : T 1 = D * L₀) (hTX : T X = D * L₁)
    (hL0_ne : L₀ ≠ 0) (hind : ∀ c : ℚ, L₁ ≠ C c * L₀)
    (hP2_not : ¬ ∃ a b : ℚ, T (X ^ 2) = D * (C a * X + C b)) :
    ∃ E₀ : ℚ[X], E₀ ≠ 0 ∧ E₀.Splits ∧
      T 1 = E₀ * L₀ ^ 2 ∧ T X = E₀ * L₀ * L₁ ∧ T (X ^ 2) = E₀ * L₁ ^ 2 := by
  have hcop01 : IsCoprime L₀ L₁ := isCoprime_of_natDegree_le_one_linIndep hL0deg hL1deg hL0_ne hind
  set P₂ := T (X ^ 2)
  set E := EuclideanDomain.gcd P₂ D
  have hE0 : E ≠ 0 := fun h0 => hD0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right P₂ D))
  have hP2_eq : P₂ = E * (P₂ / E) :=
    (EuclideanDomain.mul_div_cancel' hE0 (EuclideanDomain.gcd_dvd_left P₂ D)).symm
  have hD_eq : D = E * (D / E) :=
    (EuclideanDomain.mul_div_cancel' hE0 (EuclideanDomain.gcd_dvd_right P₂ D)).symm
  set P' := P₂ / E
  set D' := D / E
  have hD'0 : D' ≠ 0 := fun h0 => hD0 (by rw [hD_eq, h0, mul_zero])
  have hcop_PD : IsCoprime P' D' := by
    refine ⟨EuclideanDomain.gcdA P₂ D, EuclideanDomain.gcdB P₂ D, ?_⟩
    have hbez : E = P₂ * EuclideanDomain.gcdA P₂ D + D * EuclideanDomain.gcdB P₂ D :=
      EuclideanDomain.gcd_eq_gcd_ab P₂ D
    have hmul : E * (EuclideanDomain.gcdA P₂ D * P' + EuclideanDomain.gcdB P₂ D * D') = E * 1 := by
      rw [mul_one]
      calc E * (EuclideanDomain.gcdA P₂ D * P' + EuclideanDomain.gcdB P₂ D * D')
          = (E * P') * EuclideanDomain.gcdA P₂ D + (E * D') * EuclideanDomain.gcdB P₂ D := by ring
        _ = P₂ * EuclideanDomain.gcdA P₂ D + D * EuclideanDomain.gcdB P₂ D := by rw [← hP2_eq, ← hD_eq]
        _ = E := hbez.symm
    exact mul_left_cancel₀ hE0 hmul
  -- For every t : ℚ with (L₁ - C t * L₀).natDegree = 1, the root of L₁ - C t * L₀ is a root of P' - C t * D' * L₁
  have hroot_t : ∀ t : ℚ, (L₁ - C t * L₀).natDegree = 1 →
      (P' - C t * D' * L₁).eval (-(L₁ - C t * L₀).coeff 0 / (L₁ - C t * L₀).coeff 1) = 0 := by
    intro t htdeg
    by_contra hne
    set Lt := L₁ - C t * L₀
    have hcop_Lt : IsCoprime (P' - C t * D' * L₁) Lt :=
      isCoprime_of_natDegree_eq_one_not_root htdeg hne
    have hcop_D' : IsCoprime (P' - C t * D' * L₁) D' := by
      rcases hcop_PD with ⟨u, v, huv⟩
      refine ⟨u, v + u * (C t * L₁), ?_⟩
      linear_combination huv
    have hcop_all : IsCoprime (P' - C t * D' * L₁) (D' * Lt) := hcop_D'.mul_right hcop_Lt
    have hsp_s : ∀ s : ℤ, ((P' - C t * D' * L₁) + C (s : ℚ) * (D' * Lt)).Splits := by
      intro s
      have hf_sp : ((X + C (s : ℚ)) * (X - C t)).Splits :=
        (Polynomial.Splits.of_natDegree_le_one ((Polynomial.natDegree_add_le _ _).trans (by simp))).mul
          (Polynomial.Splits.X_sub_C t)
      have hT_sp : (T ((X + C (s : ℚ)) * (X - C t))).Splits := hT _ hf_sp
      have hlin : (X + C (s : ℚ)) * (X - C t) = X ^ 2 - t • X + (s : ℚ) • (X - t • (1 : ℚ[X])) := by
        simp only [Polynomial.smul_eq_C_mul]; ring
      have hT_eq : T ((X + C (s : ℚ)) * (X - C t)) =
          E * ((P' - C t * D' * L₁) + C (s : ℚ) * (D' * Lt)) := by
        rw [hlin, map_add, map_sub, map_smul, map_smul, map_sub, map_smul, hT1, hTX]
        simp only [Polynomial.smul_eq_C_mul, Lt]
        change P₂ - C t * (D * L₁) + C (s : ℚ) * (D * L₁ - C t * (D * L₀)) = _
        conv_lhs => rw [hP2_eq, hD_eq]
        ring
      by_cases h0 : T ((X + C (s : ℚ)) * (X - C t)) = 0
      · rw [hT_eq] at h0
        rw [(mul_eq_zero.mp h0).resolve_left hE0]
        exact Polynomial.Splits.zero
      · exact hT_sp.of_dvd h0 ⟨E, by rw [hT_eq, mul_comm]⟩
    obtain ⟨hdeg1, hdeg2⟩ := natDegree_le_one_of_coprime_splits_pencil hcop_all hsp_s
    have hLt_ne0 : Lt ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at htdeg; omega
    have hD'_deg : D'.natDegree = 0 := by
      have hsum := Polynomial.natDegree_mul hD'0 hLt_ne0
      omega
    let d0 := D'.coeff 0
    let p1 := P'.coeff 1
    let p0 := P'.coeff 0
    have hD'C : D' = C d0 := Polynomial.eq_C_of_natDegree_eq_zero hD'_deg
    have hD'c0 : d0 ≠ 0 := fun h0 => hD'0 (by rw [hD'C, h0, C_0])
    have hP'_deg : P'.natDegree ≤ 1 := by
      have : P' = (P' - C t * D' * L₁) + C (t * d0) * L₁ := by
        rw [hD'C, C_mul]; ring
      rw [this]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le hdeg1 ((Polynomial.natDegree_C_mul_le _ _).trans hL1deg))
    apply hP2_not
    have hE_eq : E = D * C d0⁻¹ := by
      rw [hD_eq, hD'C, mul_assoc, ← C_mul, mul_inv_cancel₀ hD'c0, C_1, mul_one]
    have hP'lin : P' = C p1 * X + C p0 := eq_C_mul_X_add_C_of_natDegree_le_one hP'_deg
    refine ⟨d0⁻¹ * p1, d0⁻¹ * p0, ?_⟩
    rw [hP2_eq, hE_eq, hP'lin]
    simp only [C_mul]
    ring
  -- Deduce P' * L₀ = D' * L₁ ^ 2
  have hpoly_eq : P' * L₀ = D' * L₁ ^ 2 := by
    set diffP : ℚ[X] := P' * L₀ - D' * L₁ ^ 2
    suffices h0 : diffP = 0 from sub_eq_zero.mp h0
    by_contra hne
    let badX : Finset ℚ := diffP.roots.toFinset ∪ L₀.roots.toFinset ∪
        (L₀.coeff 1 • L₁ - L₁.coeff 1 • L₀).roots.toFinset
    -- Actually, we only need L₀.eval x ≠ 0 and L₁.coeff 1 - (L₁.eval x / L₀.eval x) * L₀.coeff 1 ≠ 0!
    -- Wait: L₁.coeff 1 * L₀.eval x - L₁.eval x * L₀.coeff 1 = L₁.coeff 1 * L₀.coeff 0 - L₁.coeff 0 * L₀.coeff 1 ≠ 0 ALWAYS!
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (diffP.roots.toFinset ∪ L₀.roots.toFinset)
    have hx_diff : diffP.eval x ≠ 0 := fun h0 =>
      hx (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr h0)))
    have hx_L0 : L₀.eval x ≠ 0 := fun h0 =>
      hx (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hL0_ne).mpr h0)))
    let t : ℚ := L₁.eval x / L₀.eval x
    have ht_c1 : (L₁ - C t * L₀).coeff 1 ≠ 0 := by
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      intro h0
      let a0 := L₀.coeff 1
      let b0 := L₀.coeff 0
      let a1 := L₁.coeff 1
      let b1 := L₁.coeff 0
      have hL0eq : L₀ = C a0 * X + C b0 := eq_C_mul_X_add_C_of_natDegree_le_one hL0deg
      have hL1eq : L₁ = C a1 * X + C b1 := eq_C_mul_X_add_C_of_natDegree_le_one hL1deg
      have hdet0 : a1 * b0 - b1 * a0 = 0 := by
        have h1 : a1 * L₀.eval x - L₁.eval x * a0 = 0 := by
          have := congr_arg (· * L₀.eval x) h0
          simp only [t, zero_mul] at this
          field_simp [hx_L0] at this
          linear_combination this
        have hev0 : L₀.eval x = a0 * x + b0 := by rw [hL0eq]; simp
        have hev1 : L₁.eval x = a1 * x + b1 := by rw [hL1eq]; simp
        rw [hev0, hev1] at h1
        linear_combination h1
      by_cases ha0 : a0 = 0
      · have hb0 : b0 ≠ 0 := fun hz => hL0_ne (by rw [hL0eq, ha0, hz]; simp)
        have ha1 : a1 = 0 := by
          rw [ha0, mul_zero, sub_zero] at hdet0
          exact (mul_eq_zero.mp hdet0).resolve_right hb0
        apply hind (b1 / b0)
        rw [hL1eq, hL0eq, ha0, ha1]
        simp only [C_0, zero_mul, zero_add, ← C_mul, div_mul_cancel₀ _ hb0]
      · apply hind (a1 / a0)
        rw [hL1eq, hL0eq]
        have hb1 : b1 = (a1 / a0) * b0 := by
          field_simp [ha0]; linear_combination -hdet0
        rw [hb1, mul_add, ← mul_assoc, ← C_mul, ← C_mul, div_mul_cancel₀ _ ha0]
    have ht_deg_le : (L₁ - C t * L₀).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le hL1deg ((Polynomial.natDegree_C_mul_le _ _).trans hL0deg))
    have ht_deg : (L₁ - C t * L₀).natDegree = 1 :=
      le_antisymm ht_deg_le (Polynomial.le_natDegree_of_ne_zero ht_c1)
    have hrx : -(L₁ - C t * L₀).coeff 0 / (L₁ - C t * L₀).coeff 1 = x := by
      have hev : (L₁ - C t * L₀).eval x = 0 := by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, t]
        field_simp [hx_L0]; ring
      have hlin := eq_C_mul_X_add_C_of_natDegree_le_one ht_deg_le
      have hev' : (L₁ - C t * L₀).coeff 1 * x + (L₁ - C t * L₀).coeff 0 = 0 := by
        have := congr_arg (Polynomial.eval x) hlin
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at this
        rwa [← this]
      field_simp [ht_c1]
      linear_combination -hev'
    have hrt := hroot_t t ht_deg
    rw [hrx] at hrt
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, t] at hrt
    apply hx_diff
    simp only [diffP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
    have := congr_arg (· * L₀.eval x) hrt
    simp only [zero_mul] at this
    field_simp [hx_L0] at this
    linear_combination this
  -- Deduce D' = C c * L₀ and P' = C c * L₁ ^ 2
  have hL0_dvd_D' : L₀ ∣ D' :=
    (hcop01.pow_right (n := 2)).dvd_of_dvd_mul_right ⟨P', by rw [← hpoly_eq, mul_comm]⟩
  have hD'_dvd_L0 : D' ∣ L₀ :=
    hcop_PD.symm.dvd_of_dvd_mul_left ⟨L₁ ^ 2, by rw [hpoly_eq]⟩
  rcases hL0_dvd_D' with ⟨q₁, hq1⟩
  rcases hD'_dvd_L0 with ⟨q₂, hq2⟩
  have hq12 : q₁ * q₂ = 1 := by
    have hmul : L₀ * (q₁ * q₂) = L₀ * 1 := by rw [mul_one, ← mul_assoc, ← hq1, ← hq2]
    exact mul_left_cancel₀ hL0_ne hmul
  have hq1_unit : IsUnit q₁ := isUnit_iff_exists_inv.mpr ⟨q₂, hq12⟩
  have hq1_deg : q₁.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq1_unit
  let c : ℚ := q₁.coeff 0
  have hq1_eq : q₁ = C c := Polynomial.eq_C_of_natDegree_eq_zero hq1_deg
  have hc0 : c ≠ 0 := fun h0 => hD'0 (by rw [hq1, hq1_eq, h0, C_0, mul_zero])
  have hD'_eq : D' = C c * L₀ := by rw [hq1, hq1_eq, mul_comm]
  have hP'_eq : P' = C c * L₁ ^ 2 := by
    have hmul : L₀ * P' = L₀ * (C c * L₁ ^ 2) := by
      calc L₀ * P' = P' * L₀ := mul_comm _ _
        _ = D' * L₁ ^ 2 := hpoly_eq
        _ = L₀ * (C c * L₁ ^ 2) := by rw [hD'_eq]; ring
    exact mul_left_cancel₀ hL0_ne hmul
  refine ⟨E * C c, mul_ne_zero hE0 (Polynomial.C_ne_zero.mpr hc0), ?_, ?_, ?_, ?_⟩
  · refine hDs.of_dvd hD0 ⟨L₀, ?_⟩
    rw [hD_eq, hD'_eq]; ring
  · rw [hT1, hD_eq, hD'_eq]; ring
  · rw [hTX, hD_eq, hD'_eq]; ring
  · change P₂ = E * C c * L₁ ^ 2
    rw [hP2_eq, hP'_eq]; ring

lemma case_2A_classification (T : ℚ[X] →ₗ[ℚ] ℚ[X])
    (hT : ∀ f : ℚ[X], f.Splits → (T f).Splits)
    (D₀ : ℚ[X]) (a b : ℚ) (hD₀ : D₀ ≠ 0) (ha : a ≠ 0)
    (hT0 : T 1 = D₀) (hT1 : T X = D₀ * (C a * X + C b))
    (hT2 : T (X ^ 2) = D₀ * (C a * X + C b) ^ 2) :
    ∀ f : ℚ[X], T f = D₀ * f.comp (C a * X + C b) := by
  let L : ℚ[X] := C a * X + C b
  have hpow : ∀ n : ℕ, T (X ^ n) = D₀ * L ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | _ | m
      · simpa [L] using hT0
      · simpa [L] using hT1
      · simpa [L] using hT2
      · let n := m + 3
        have hn3 : 3 ≤ n := by omega
        set Pn := T (X ^ n)
        by_contra hne
        let diffP : ℚ[X] := Pn - D₀ * L ^ n
        have hdiff_ne : diffP ≠ 0 := sub_ne_zero.mpr hne
        obtain ⟨x, hx_inj, hx_not⟩ := exists_distinct_avoiding (n - 1)
          (D₀.roots.toFinset ∪ diffP.roots.toFinset)
        let r : Fin (n - 1) → ℚ := fun i => a * x i + b
        let q : ℚ[X] := ∏ i : Fin (n - 1), (X - C (r i))
        have hq_deg : q.natDegree = n - 1 := by
          have h := Polynomial.natDegree_prod_of_monic (s := Finset.univ)
            (f := fun i : Fin (n - 1) => X - C (r i)) (fun i _ => Polynomial.monic_X_sub_C _)
          simpa [q] using h
        have hq_sum : q = ∑ k ∈ Finset.range n, C (q.coeff k) * X ^ k := by
          have h := Polynomial.as_sum_range' q n (by omega)
          simpa [Polynomial.C_mul_X_pow_eq_monomial] using h
        have hq_lc : q.coeff (n - 1) = 1 := by
          have hmon : q.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
          rw [← hq_deg]
          exact hmon.leadingCoeff
        have hTq : T q = D₀ * q.comp L := by
          conv_lhs => rw [hq_sum]
          rw [map_sum]
          have hterm : ∀ k ∈ Finset.range n, T (C (q.coeff k) * X ^ k) = D₀ * (C (q.coeff k) * L ^ k) := by
            intro k hk
            have hkn : k < n := Finset.mem_range.mp hk
            rw [← Polynomial.smul_eq_C_mul, map_smul, ih k hkn, Polynomial.smul_eq_C_mul]
            ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          congr 1
          conv_rhs => rw [hq_sum]
          rw [Polynomial.sum_comp]
          apply Finset.sum_congr rfl
          intro k _
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
        have hTXq : T (X * q) = Pn + D₀ * (L * q.comp L - L ^ n) := by
          have hXq_sum : X * q = X ^ n + ∑ k ∈ Finset.range (n - 1), C (q.coeff k) * X ^ (k + 1) := by
            conv_lhs => rw [hq_sum, Finset.mul_sum]
            rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel (by omega)).symm, Finset.sum_range_succ,
              hq_lc, C_1, one_mul, add_comm]
            congr 1
            · rw [← pow_succ']
            · apply Finset.sum_congr rfl
              intro k _; ring
          rw [hXq_sum, map_add, map_sum]
          have hterm : ∀ k ∈ Finset.range (n - 1), T (C (q.coeff k) * X ^ (k + 1)) =
              D₀ * (C (q.coeff k) * L ^ (k + 1)) := by
            intro k hk
            have hkn : k + 1 < n := by have := Finset.mem_range.mp hk; omega
            rw [← Polynomial.smul_eq_C_mul, map_smul, ih (k + 1) hkn, Polynomial.smul_eq_C_mul]
            ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          congr 2
          have hLq : L * q.comp L = L ^ n + ∑ k ∈ Finset.range (n - 1), C (q.coeff k) * L ^ (k + 1) := by
            conv_lhs => rw [hq_sum, Polynomial.sum_comp, Finset.mul_sum]
            rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel (by omega)).symm, Finset.sum_range_succ,
              hq_lc, C_1, one_mul, Polynomial.pow_comp, Polynomial.X_comp, add_comm]
            congr 1
            · rw [← pow_succ']
            · apply Finset.sum_congr rfl
              intro k _
              rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
              ring
          rw [hLq]; ring
        have hqL_ne0 : q.comp L ≠ 0 := by
          intro h0
          have hinv : (q.comp L).comp (C a⁻¹ * X + C (-b / a)) = q := by
            rw [Polynomial.comp_assoc]
            have hlin : L.comp (C a⁻¹ * X + C (-b / a)) = X := by
              simp only [L, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
              have h1 : C a * (C a⁻¹ * X + C (-b / a)) + C b =
                  (C a * C a⁻¹) * X + (C a * C (-b / a) + C b) := by ring
              rw [h1, ← C_mul, ← C_mul, ← C_add, mul_inv_cancel₀ ha,
                mul_div_cancel₀ (-b) ha, neg_add_cancel, C_1, C_0, one_mul, add_zero]
            rw [hlin, Polynomial.comp_X]
          rw [h0, Polynomial.zero_comp] at hinv
          have hq0 : q ≠ 0 := by intro hq; rw [hq, Polynomial.natDegree_zero] at hq_deg; omega
          exact hq0 hinv.symm
        have hTq_ne0 : T q ≠ 0 := by rw [hTq]; exact mul_ne_zero hD₀ hqL_ne0
        have hsp_u : ∀ u : ℤ, (T (X * q) + C (u : ℚ) * T q).Splits := by
          intro u
          have hf_sp : ((X + C (u : ℚ)) * q).Splits :=
            (Polynomial.Splits.of_natDegree_le_one ((Polynomial.natDegree_add_le _ _).trans (by simp))).mul
              (split_prod_X_sub_C Finset.univ r)
          have hlin : (X + C (u : ℚ)) * q = X * q + (u : ℚ) • q := by
            rw [Polynomial.smul_eq_C_mul]; ring
          have h := hT _ hf_sp
          rwa [hlin, map_add, map_smul, Polynomial.smul_eq_C_mul] at h
        obtain ⟨hG0, _, hTXq_eq, hTq_eq, _, _, hdeg_Q⟩ :=
          splitPencil_gcd hsp_u (Or.inr hTq_ne0)
        set G := EuclideanDomain.gcd (T (X * q)) (T q)
        set Q := T q / G
        have hQ_ne0 : Q ≠ 0 := fun h0 => hTq_ne0 (by rw [hTq_eq, h0, mul_zero])
        have hdvd_Q : ∀ i : Fin (n - 1), X - C (x i) ∣ Q := by
          intro i
          have hxi_root_Tq : (T q).eval (x i) = 0 := by
            rw [hTq, Polynomial.eval_mul, Polynomial.eval_comp]
            have hLxi : L.eval (x i) = r i := by simp [L, r]
            rw [hLxi]
            have hqri : q.eval (r i) = 0 := by
              simp only [q, Polynomial.eval_prod]
              exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
            rw [hqri, mul_zero]
          have hxi_not_TXq : (T (X * q)).eval (x i) ≠ 0 := by
            rw [hTXq]
            have hLxi : L.eval (x i) = r i := by simp [L, r]
            have hqri : (q.comp L).eval (x i) = 0 := by
              rw [Polynomial.eval_comp, hLxi]
              simp only [q, Polynomial.eval_prod]
              exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
            have hev : (Pn + D₀ * (L * q.comp L - L ^ n)).eval (x i) = diffP.eval (x i) := by
              simp only [diffP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
                Polynomial.eval_pow, hqri, mul_zero, zero_sub]
              ring
            rw [hev]
            intro h0
            exact hx_not i (Finset.mem_union_right _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff_ne).mpr h0)))
          have hxi_not_G : G.eval (x i) ≠ 0 := by
            intro h0
            apply hxi_not_TXq
            rw [hTXq_eq, Polynomial.eval_mul, h0, zero_mul]
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
          rw [hTq_eq, Polynomial.eval_mul] at hxi_root_Tq
          exact (mul_eq_zero.mp hxi_root_Tq).resolve_left hxi_not_G
        have hprod_dvd : (∏ i : Fin (n - 1), (X - C (x i))) ∣ Q :=
          prod_X_sub_C_dvd_of_roots x hx_inj Q hdvd_Q
        have hdeg_prod : (∏ i : Fin (n - 1), (X - C (x i))).natDegree = n - 1 := by
          have h := Polynomial.natDegree_prod_of_monic (s := Finset.univ)
            (f := fun i : Fin (n - 1) => X - C (x i)) (fun i _ => Polynomial.monic_X_sub_C _)
          simpa using h
        have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hQ_ne0
        omega
  -- Extend from X^n to all f : ℚ[X] by linearity
  intro f
  rw [Polynomial.as_sum_range f, map_sum, Polynomial.sum_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  conv_lhs => rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, hpow k,
    Polynomial.smul_eq_C_mul]
  conv_rhs => rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp]
  ring

lemma case_2B_impossible (T : ℚ[X] →ₗ[ℚ] ℚ[X])
    (hT : ∀ f : ℚ[X], f.Splits → (T f).Splits)
    (E₀ L₀ L₁ : ℚ[X]) (hE₀ : E₀ ≠ 0)
    (hL0deg : L₀.natDegree = 1) (hL1deg : L₁.natDegree ≤ 1)
    (hcop01 : IsCoprime L₀ L₁)
    (hT0 : T 1 = E₀ * L₀ ^ 2) (hT1 : T X = E₀ * L₀ * L₁)
    (hT2 : T (X ^ 2) = E₀ * L₁ ^ 2) : False := by
  have hL0_ne : L₀ ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hL0deg; omega
  have hT1_ne : T 1 ≠ 0 := by rw [hT0]; exact mul_ne_zero hE₀ (pow_ne_zero 2 hL0_ne)
  let a₀ : ℚ := L₀.coeff 1
  let b₀ : ℚ := L₀.coeff 0
  have ha₀ : a₀ ≠ 0 := by
    intro h0
    have hlc : L₀.leadingCoeff = a₀ := by rw [Polynomial.leadingCoeff, hL0deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hL0_ne (hlc.trans h0)
  let r₀ : ℚ := -b₀ / a₀
  have hL0_eq : L₀ = C a₀ * (X - C r₀) := by
    have h1 : L₀ = C a₀ * X + C b₀ := eq_C_mul_X_add_C_of_natDegree_le_one hL0deg.le
    rw [h1, mul_sub, ← C_mul]
    have hmul : a₀ * r₀ = -b₀ := by simp only [r₀]; field_simp [ha₀]
    rw [hmul, C_neg, sub_neg_eq_add]
  let M : ℕ := (T 1).rootMultiplicity r₀
  have hM2 : 2 ≤ M := by
    rw [Polynomial.le_rootMultiplicity_iff hT1_ne]
    refine ⟨E₀ * C (a₀ ^ 2), ?_⟩
    rw [hT0, hL0_eq, mul_pow, ← C_pow]
    ring
  have hXr0_dvd : (X - C r₀) ^ M ∣ T 1 := Polynomial.pow_rootMultiplicity_dvd (T 1) r₀
  have hL0M_dvd : L₀ ^ M ∣ T 1 := by
    rcases hXr0_dvd with ⟨q, hq⟩
    refine ⟨C (a₀ ^ M)⁻¹ * q, ?_⟩
    rw [hq, hL0_eq, mul_pow, ← C_pow]
    have hc : a₀ ^ M ≠ 0 := pow_ne_zero M ha₀
    calc (X - C r₀) ^ M * q
        = (C (a₀ ^ M) * C (a₀ ^ M)⁻¹) * ((X - C r₀) ^ M * q) := by
          rw [← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
      _ = C (a₀ ^ M) * (X - C r₀) ^ M * (C (a₀ ^ M)⁻¹ * q) := by ring
  rcases hL0M_dvd with ⟨E₁, hT1_E1⟩
  have hE₁_ne : E₁ ≠ 0 := fun h0 => hT1_ne (by rw [hT1_E1, h0, mul_zero])
  have hL0_ndvd_E1 : ¬ (L₀ ∣ E₁) := by
    intro ⟨q, hq⟩
    have hM1 : (X - C r₀) ^ (M + 1) ∣ T 1 := by
      refine ⟨C (a₀ ^ (M + 1)) * q, ?_⟩
      rw [hT1_E1, hq, hL0_eq, mul_pow, ← C_pow, pow_succ (X - C r₀) M, pow_succ a₀ M, C_mul]
      ring
    have hle := (Polynomial.le_rootMultiplicity_iff hT1_ne).mpr hM1
    omega
  -- Check E₀ = E₁ * L₀ ^ (M - 2)
  have hE0_eq : E₀ = E₁ * L₀ ^ (M - 2) := by
    have hmul : L₀ ^ 2 * E₀ = L₀ ^ 2 * (E₁ * L₀ ^ (M - 2)) := by
      calc L₀ ^ 2 * E₀ = E₀ * L₀ ^ 2 := mul_comm _ _
        _ = T 1 := hT0.symm
        _ = L₀ ^ M * E₁ := hT1_E1
        _ = L₀ ^ 2 * (E₁ * L₀ ^ (M - 2)) := by
          have hexp : M = 2 + (M - 2) := by omega
          conv_lhs => rw [hexp, pow_add]
          ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hL0_ne) hmul
  -- Prove by strong induction for n ≤ M + 1: L₀ * T (X^n) = E₁ * L₀ ^ (M + 1 - n) * L₁ ^ n
  have hind_all : ∀ n : ℕ, n ≤ M + 1 → L₀ * T (X ^ n) = E₁ * L₀ ^ (M + 1 - n) * L₁ ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hnM
      rcases n with _ | _ | _ | m
      · rw [pow_zero, hT1_E1, pow_zero, mul_one, Nat.sub_zero, pow_succ]; ring
      · rw [pow_one, hT1, hE0_eq, pow_one]
        have hexp : M - 2 + 2 = M := by omega
        calc L₀ * (E₁ * L₀ ^ (M - 2) * L₀ * L₁)
            = E₁ * (L₀ ^ (M - 2) * L₀ ^ 2) * L₁ := by ring
          _ = E₁ * L₀ ^ (M - 2 + 2) * L₁ := by rw [← pow_add]
          _ = E₁ * L₀ ^ M * L₁ := by rw [hexp]
      · rw [hT2, hE0_eq]
        have hexp : M - 2 + 1 = M + 1 - 2 := by omega
        calc L₀ * (E₁ * L₀ ^ (M - 2) * L₁ ^ 2)
            = E₁ * (L₀ ^ (M - 2) * L₀ ^ 1) * L₁ ^ 2 := by ring
          _ = E₁ * L₀ ^ (M - 2 + 1) * L₁ ^ 2 := by rw [← pow_add]
          _ = E₁ * L₀ ^ (M + 1 - 2) * L₁ ^ 2 := by rw [hexp]
      · let n := m + 3
        have hn3 : 3 ≤ n := by omega
        have hprev : ∀ k < n, T (X ^ k) = E₁ * L₀ ^ (M - k) * L₁ ^ k := by
          intro k hk
          have h1 := ih k hk (by omega)
          have hexp : M + 1 - k = (M - k) + 1 := by omega
          rw [hexp, pow_succ] at h1
          have hmul : L₀ * T (X ^ k) = L₀ * (E₁ * L₀ ^ (M - k) * L₁ ^ k) := by
            rw [h1]; ring
          exact mul_left_cancel₀ hL0_ne hmul
        set Pn := T (X ^ n)
        by_contra hne
        let diffP : ℚ[X] := L₀ * Pn - E₁ * L₀ ^ (M + 1 - n) * L₁ ^ n
        have hdiff_ne : diffP ≠ 0 := sub_ne_zero.mpr hne
        obtain ⟨x, hx_inj, hx_not⟩ := exists_distinct_avoiding (n - 1)
          (L₀.roots.toFinset ∪ E₁.roots.toFinset ∪ diffP.roots.toFinset)
        have hxL0 : ∀ i, L₀.eval (x i) ≠ 0 := fun i h0 =>
          hx_not i (Finset.mem_union_left _ (Finset.mem_union_left _
            (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hL0_ne).mpr h0))))
        let r : Fin (n - 1) → ℚ := fun i => L₁.eval (x i) / L₀.eval (x i)
        let q : ℚ[X] := ∏ i : Fin (n - 1), (X - C (r i))
        have hq_deg : q.natDegree = n - 1 := by
          have h := Polynomial.natDegree_prod_of_monic (s := Finset.univ)
            (f := fun i : Fin (n - 1) => X - C (r i)) (fun i _ => Polynomial.monic_X_sub_C _)
          simpa [q] using h
        have hq_sum : q = ∑ k ∈ Finset.range n, C (q.coeff k) * X ^ k := by
          have h := Polynomial.as_sum_range' q n (by omega)
          simpa [Polynomial.C_mul_X_pow_eq_monomial] using h
        have hq_lc : q.coeff (n - 1) = 1 := by
          have hmon : q.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
          rw [← hq_deg]
          exact hmon.leadingCoeff
        have hTq : T q = E₁ * L₀ ^ (M + 1 - n) * ∏ i : Fin (n - 1), (L₁ - C (r i) * L₀) := by
          conv_lhs => rw [hq_sum]
          rw [map_sum]
          have hterm : ∀ k ∈ Finset.range n, T (C (q.coeff k) * X ^ k) =
              E₁ * L₀ ^ (M + 1 - n) * (C (q.coeff k) * L₀ ^ (n - 1 - k) * L₁ ^ k) := by
            intro k hk
            have hkn : k < n := Finset.mem_range.mp hk
            rw [← Polynomial.smul_eq_C_mul, map_smul, hprev k hkn, Polynomial.smul_eq_C_mul]
            have hexp : M + 1 - n + (n - 1 - k) = M - k := by omega
            calc C (q.coeff k) * (E₁ * L₀ ^ (M - k) * L₁ ^ k)
                = C (q.coeff k) * (E₁ * (L₀ ^ (M + 1 - n) * L₀ ^ (n - 1 - k)) * L₁ ^ k) := by
                  rw [← pow_add, hexp]
              _ = E₁ * L₀ ^ (M + 1 - n) * (C (q.coeff k) * L₀ ^ (n - 1 - k) * L₁ ^ k) := by ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          congr 1
          have hcard : (Finset.univ : Finset (Fin (n - 1))).card = n - 1 := Fintype.card_fin _
          have hhom := homogPoly_prod_X_sub_C (Finset.univ : Finset (Fin (n - 1))) r L₀ L₁
          rw [hcard] at hhom
          have hrange : (n - 1) + 1 = n := by omega
          simpa only [homogPoly, hrange, q] using hhom
        have hL0TXq : L₀ * T (X * q) = L₀ * Pn + E₁ * L₀ ^ (M + 1 - n) *
            (L₁ * (∏ i : Fin (n - 1), (L₁ - C (r i) * L₀)) - L₁ ^ n) := by
          have hXq_sum : X * q = X ^ n + ∑ k ∈ Finset.range (n - 1), C (q.coeff k) * X ^ (k + 1) := by
            conv_lhs => rw [hq_sum, Finset.mul_sum]
            rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel (by omega)).symm, Finset.sum_range_succ,
              hq_lc, C_1, one_mul, add_comm]
            congr 1
            · rw [← pow_succ']
            · apply Finset.sum_congr rfl; intro k _; ring
          rw [hXq_sum, map_add, map_sum, mul_add, Finset.mul_sum]
          congr 1
          have hterm : ∀ k ∈ Finset.range (n - 1), L₀ * T (C (q.coeff k) * X ^ (k + 1)) =
              E₁ * L₀ ^ (M + 1 - n) * (C (q.coeff k) * L₀ ^ (n - 1 - k) * L₁ ^ (k + 1)) := by
            intro k hk
            have hkn : k + 1 < n := by have := Finset.mem_range.mp hk; omega
            rw [← Polynomial.smul_eq_C_mul, map_smul, hprev (k + 1) hkn, Polynomial.smul_eq_C_mul]
            have hexp : M + 1 - n + (n - 1 - k) = (M - (k + 1)) + 1 := by omega
            calc L₀ * (C (q.coeff k) * (E₁ * L₀ ^ (M - (k + 1)) * L₁ ^ (k + 1)))
                = C (q.coeff k) * (E₁ * (L₀ ^ (M - (k + 1)) * L₀) * L₁ ^ (k + 1)) := by ring
              _ = C (q.coeff k) * (E₁ * L₀ ^ ((M - (k + 1)) + 1) * L₁ ^ (k + 1)) := by
                  rw [← pow_succ L₀ (M - (k + 1))]
              _ = C (q.coeff k) * (E₁ * (L₀ ^ (M + 1 - n) * L₀ ^ (n - 1 - k)) * L₁ ^ (k + 1)) := by
                  rw [← pow_add, hexp]
              _ = E₁ * L₀ ^ (M + 1 - n) * (C (q.coeff k) * L₀ ^ (n - 1 - k) * L₁ ^ (k + 1)) := by ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          congr 1
          have hcard : (Finset.univ : Finset (Fin (n - 1))).card = n - 1 := Fintype.card_fin _
          have hhom := homogPoly_prod_X_sub_C (Finset.univ : Finset (Fin (n - 1))) r L₀ L₁
          rw [hcard] at hhom
          rw [← hhom]
          simp only [homogPoly, Finset.mul_sum]
          rw [Finset.sum_range_succ, hq_lc, C_1, one_mul, Nat.sub_self, pow_zero, one_mul]
          have hpow1 : L₁ * L₁ ^ (n - 1) = L₁ ^ n := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [hpow1]
          have hsum_eq : ∑ k ∈ Finset.range (n - 1), L₁ * (C (q.coeff k) * L₀ ^ (n - 1 - k) * L₁ ^ k) =
              ∑ k ∈ Finset.range (n - 1), C (q.coeff k) * L₀ ^ (n - 1 - k) * L₁ ^ (k + 1) :=
            Finset.sum_congr rfl fun k _ => by ring
          rw [hsum_eq]; ring
        have hfac_ne0 : ∀ i : Fin (n - 1), L₁ - C (r i) * L₀ ≠ 0 := by
          intro i h0
          have hL1_eq : L₁ = C (r i) * L₀ := sub_eq_zero.mp h0
          rcases hcop01 with ⟨u, v, huv⟩
          rw [hL1_eq] at huv
          have hdvd : L₀ ∣ 1 := ⟨u + v * C (r i), by linear_combination huv.symm⟩
          have hunit : IsUnit L₀ := isUnit_of_dvd_one hdvd
          have h0d := Polynomial.natDegree_eq_zero_of_isUnit hunit
          omega
        have hTq_ne0 : T q ≠ 0 := by
          rw [hTq]
          refine mul_ne_zero (mul_ne_zero hE₁_ne (pow_ne_zero _ hL0_ne)) ?_
          exact Finset.prod_ne_zero_iff.mpr (fun i _ => hfac_ne0 i)
        have hsp_u : ∀ u : ℤ, (T (X * q) + C (u : ℚ) * T q).Splits := by
          intro u
          have hf_sp : ((X + C (u : ℚ)) * q).Splits :=
            (Polynomial.Splits.of_natDegree_le_one ((Polynomial.natDegree_add_le _ _).trans (by simp))).mul
              (split_prod_X_sub_C Finset.univ r)
          have hlin : (X + C (u : ℚ)) * q = X * q + (u : ℚ) • q := by
            rw [Polynomial.smul_eq_C_mul]; ring
          have h := hT _ hf_sp
          rwa [hlin, map_add, map_smul, Polynomial.smul_eq_C_mul] at h
        obtain ⟨hG0, _, hTXq_eq, hTq_eq, _, _, hdeg_Q⟩ :=
          splitPencil_gcd hsp_u (Or.inr hTq_ne0)
        set G := EuclideanDomain.gcd (T (X * q)) (T q)
        set Q := T q / G
        have hQ_ne0 : Q ≠ 0 := fun h0 => hTq_ne0 (by rw [hTq_eq, h0, mul_zero])
        have hdvd_Q : ∀ i : Fin (n - 1), X - C (x i) ∣ Q := by
          intro i
          have hfac_zero : (L₁ - C (r i) * L₀).eval (x i) = 0 := by
            simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, r]
            field_simp [hxL0 i]; ring
          have hprod_zero : (∏ j : Fin (n - 1), (L₁ - C (r j) * L₀)).eval (x i) = 0 := by
            rw [Polynomial.eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ i) hfac_zero
          have hTq_zero : (T q).eval (x i) = 0 := by
            rw [hTq, Polynomial.eval_mul, hprod_zero, mul_zero]
          have hTXq_ne : (T (X * q)).eval (x i) ≠ 0 := by
            intro h0
            have hL0ev := congr_arg (Polynomial.eval (x i)) hL0TXq
            rw [Polynomial.eval_mul, h0, mul_zero] at hL0ev
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_pow, hprod_zero, mul_zero, zero_sub] at hL0ev
            have hdiff0 : diffP.eval (x i) = 0 := by
              simp only [diffP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
              linear_combination -hL0ev
            exact hx_not i (Finset.mem_union_right _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff_ne).mpr hdiff0)))
          have hG_ne : G.eval (x i) ≠ 0 := by
            intro h0
            apply hTXq_ne
            rw [hTXq_eq, Polynomial.eval_mul, h0, zero_mul]
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
          rw [hTq_eq, Polynomial.eval_mul] at hTq_zero
          exact (mul_eq_zero.mp hTq_zero).resolve_left hG_ne
        have hprod_dvd : (∏ i : Fin (n - 1), (X - C (x i))) ∣ Q :=
          prod_X_sub_C_dvd_of_roots x hx_inj Q hdvd_Q
        have hdeg_prod : (∏ i : Fin (n - 1), (X - C (x i))).natDegree = n - 1 := by
          have h := Polynomial.natDegree_prod_of_monic (s := Finset.univ)
            (f := fun i : Fin (n - 1) => X - C (x i)) (fun i _ => Polynomial.monic_X_sub_C _)
          simpa using h
        have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hQ_ne0
        omega
  -- At n = M + 1: L₀ * T (X ^ (M + 1)) = E₁ * L₁ ^ (M + 1), contradiction!
  have hfinal := hind_all (M + 1) (le_refl _)
  rw [Nat.sub_self, pow_zero, mul_one] at hfinal
  have hL0_dvd_E1 : L₀ ∣ E₁ :=
    (hcop01.pow_right (n := M + 1)).dvd_of_dvd_mul_right ⟨T (X ^ (M + 1)), hfinal.symm⟩
  exact hL0_ndvd_E1 hL0_dvd_E1


lemma no_dim_one_prev (T : ℚ[X] →ₗ[ℚ] ℚ[X])
    (hT : ∀ f : ℚ[X], f.Splits → (T f).Splits)
    (N : ℕ) (hN2 : 2 ≤ N)
    (Wprev WN : Submodule ℚ ℚ[X])
    (hWprev_split : ∀ p ∈ Wprev, p.Splits)
    (hWN_not : ¬ ∀ p ∈ WN, p.Splits)
    (hWN_decomp : ∀ p ∈ WN, ∃ (c : ℚ) (q : ℚ[X]), q ∈ Wprev ∧ p = C c * T (X ^ N) + q)
    (p₀ : ℚ[X]) (ck : Fin N → ℚ)
    (hTp₀ : ∀ k : Fin N, T (X ^ k.1) = C (ck k) * p₀)
    (hWprev_p0 : ∀ q ∈ Wprev, ∃ c : ℚ, q = C c * p₀)
    (hne_ck : ∃ k : Fin N, ck k ≠ 0) : False := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun k => ck k ≠ 0)
  have hSne : S.Nonempty := by
    rcases hne_ck with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let k₀ : Fin N := S.max' hSne
  have hk₀_ne : ck k₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hk₀_max : ∀ k : Fin N, k₀.1 < k.1 → ck k = 0 := by
    intro k hlt
    by_contra hne
    have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hle : k ≤ k₀ := Finset.le_max' S k hmem
    exact absurd hlt (not_lt.mpr hle)
  let q : ℚ[X] := (X - C (1 : ℚ)) ^ (N - 1 - k₀.1) * X ^ k₀.1
  have hq_sp : q.Splits := ((Polynomial.Splits.X_sub_C (1 : ℚ)).pow _).mul (Polynomial.Splits.X.pow _)
  have hq_deg : q.natDegree = N - 1 := by
    have h1 : ((X - C (1 : ℚ)) ^ (N - 1 - k₀.1)).Monic :=
      (Polynomial.monic_X_sub_C (1 : ℚ)).pow _
    have h2 : (X ^ k₀.1 : ℚ[X]).Monic := Polynomial.monic_X_pow _
    rw [Polynomial.natDegree_mul h1.ne_zero h2.ne_zero, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_pow]
    omega
  have hq_lc : q.coeff (N - 1) = 1 := by
    have hmon : q.Monic := ((Polynomial.monic_X_sub_C (1 : ℚ)).pow _).mul (Polynomial.monic_X_pow _)
    rw [← hq_deg]
    exact hmon.leadingCoeff
  have hq_coeff_lt : ∀ j < k₀.1, q.coeff j = 0 := by
    intro j hj
    simp only [q, Polynomial.coeff_mul_X_pow']
    simp [not_le.mpr hj]
  have hq_coeff_k0 : q.coeff k₀.1 = (-1 : ℚ) ^ (N - 1 - k₀.1) := by
    simp only [q, Polynomial.coeff_mul_X_pow', le_refl, ↓reduceIte, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  have hq_sum : q = ∑ j ∈ Finset.range N, C (q.coeff j) * X ^ j := by
    have h := Polynomial.as_sum_range' q N (by omega)
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using h
  let lam : ℚ := (-1 : ℚ) ^ (N - 1 - k₀.1) * ck k₀
  have hlam0 : lam ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hk₀_ne
  have hTq : T q = C lam * p₀ := by
    conv_lhs => rw [hq_sum]
    rw [map_sum]
    rw [Finset.sum_eq_single k₀.1]
    · rw [← Polynomial.smul_eq_C_mul, map_smul, hTp₀ k₀, Polynomial.smul_eq_C_mul,
        hq_coeff_k0, ← mul_assoc, ← C_mul]
    · intro j hj hjk
      have hjN : j < N := Finset.mem_range.mp hj
      rw [← Polynomial.smul_eq_C_mul, map_smul, hTp₀ ⟨j, hjN⟩, Polynomial.smul_eq_C_mul]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · rw [hq_coeff_lt j hlt, C_0, zero_mul]
      · rw [hk₀_max ⟨j, hjN⟩ hgt, C_0, zero_mul, mul_zero]
    · intro hni; exact (hni (Finset.mem_range.mpr k₀.2)).elim
  have hTXq_ex : ∃ mu : ℚ, T (X * q) = T (X ^ N) + C mu * p₀ := by
    have hXq_sum : X * q = X ^ N + ∑ j : Fin (N - 1), C (q.coeff j.1) * X ^ (j.1 + 1) := by
      conv_lhs => rw [hq_sum, Finset.mul_sum]
      rw [show N = (N - 1) + 1 from (Nat.sub_add_cancel (by omega)).symm, Finset.sum_range_succ,
        hq_lc, C_1, one_mul, add_comm]
      congr 1
      · rw [← pow_succ']
      · rw [Fin.sum_univ_eq_sum_range (fun j => C (q.coeff j) * X ^ (j + 1))]
        apply Finset.sum_congr rfl; intro j _; ring
    rw [hXq_sum, map_add, map_sum]
    refine ⟨∑ j : Fin (N - 1), q.coeff j.1 * ck ⟨j.1 + 1, by omega⟩, ?_⟩
    congr 1
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Polynomial.smul_eq_C_mul, map_smul, hTp₀ ⟨j.1 + 1, by omega⟩,
      Polynomial.smul_eq_C_mul, C_mul, mul_assoc]
  obtain ⟨mu, hTXq⟩ := hTXq_ex
  have hall_lin : ∀ s : ℚ, (T (X ^ N) + C s * p₀).Splits := by
    intro s
    let t : ℚ := (s - mu) / lam
    have hf_sp : ((X + C t) * q).Splits :=
      (Polynomial.Splits.of_natDegree_le_one ((Polynomial.natDegree_add_le _ _).trans (by simp))).mul hq_sp
    have hlin : (X + C t) * q = X * q + t • q := by rw [Polynomial.smul_eq_C_mul]; ring
    have hsp := hT _ hf_sp
    rw [hlin, map_add, map_smul, hTXq, hTq, Polynomial.smul_eq_C_mul] at hsp
    have heq : T (X ^ N) + C mu * p₀ + C t * (C lam * p₀) = T (X ^ N) + C s * p₀ := by
      have h1 : mu + t * lam = s := by simp only [t]; field_simp [hlam0]; ring
      calc T (X ^ N) + C mu * p₀ + C t * (C lam * p₀)
          = T (X ^ N) + (C mu + C t * C lam) * p₀ := by ring
        _ = T (X ^ N) + C (mu + t * lam) * p₀ := by rw [← C_mul, ← C_add]
        _ = T (X ^ N) + C s * p₀ := by rw [h1]
    rwa [heq] at hsp
  apply hWN_not
  intro p hp
  obtain ⟨c, q', hq', rfl⟩ := hWN_decomp p hp
  obtain ⟨d, hq'_eq⟩ := hWprev_p0 q' hq'
  rw [hq'_eq]
  by_cases hc0 : c = 0
  · rw [hc0, C_0, zero_mul, zero_add]
    rw [← hq'_eq]
    exact hWprev_split q' hq'
  · have heq : C c * T (X ^ N) + C d * p₀ = C c * (T (X ^ N) + C (d / c) * p₀) := by
      rw [mul_add, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hc0]
    rw [heq]
    exact (Polynomial.Splits.C c).mul (hall_lin (d / c))

lemma classify_preserves_splits (T : ℚ[X] →ₗ[ℚ] ℚ[X])
    (hT : ∀ f : ℚ[X], f.Splits → (T f).Splits) :
    (∃ D : ℚ[X], D.Splits ∧ ∀ f : ℚ[X], ∃ a b : ℚ, T f = D * (C a * X + C b)) ∨
    (∃ (D : ℚ[X]) (a b : ℚ), D ≠ 0 ∧ D.Splits ∧ a ≠ 0 ∧
      ∀ f : ℚ[X], T f = D * f.comp (C a * X + C b)) := by
  classical
  by_cases hall : ∀ f : ℚ[X], (T f).Splits
  · left
    have hrange : ∀ p ∈ LinearMap.range T, p.Splits := by
      rintro _ ⟨f, rfl⟩
      exact hall f
    obtain ⟨D, hDs, hD⟩ := all_split_subspace (LinearMap.range T) hrange
    exact ⟨D, hDs, fun f => hD (T f) ⟨f, rfl⟩⟩
  · right
    push Not at hall
    let W : ℕ → Submodule ℚ ℚ[X] := fun n =>
      Submodule.span ℚ (Set.range (fun k : Fin (n + 1) => T (X ^ k.1)))
    have hex : ∃ n : ℕ, ¬ ∀ p ∈ W n, p.Splits := by
      rcases hall with ⟨f, hf⟩
      refine ⟨f.natDegree, fun h => hf (h (T f) ?_)⟩
      have hf_eq : T f = ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k • T (X ^ k) := by
        conv_lhs => rw [Polynomial.as_sum_range f]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul]
      rw [hf_eq]
      refine Submodule.sum_mem _ fun k hk => ?_
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩
    let N : ℕ := Nat.find hex
    have hN_not : ¬ ∀ p ∈ W N, p.Splits := Nat.find_spec hex
    have hN_min : ∀ n < N, ∀ p ∈ W n, p.Splits := fun n hn => not_not.mp (Nat.find_min hex hn)
    have hW1_split : ∀ p ∈ W 1, p.Splits := by
      intro p hp
      have hsub : W 1 ≤ Submodule.span ℚ {T 1, T X} := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        fin_cases k
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
      have hp' := hsub hp
      rw [Submodule.mem_span_pair] at hp'
      rcases hp' with ⟨c₀, c₁, rfl⟩
      have heq : c₀ • T 1 + c₁ • T X = T (C c₁ * X + C c₀) := by
        have hC0 : C c₀ = c₀ • (1 : ℚ[X]) := by rw [Polynomial.smul_eq_C_mul, mul_one]
        rw [map_add, ← Polynomial.smul_eq_C_mul, map_smul, hC0, map_smul, add_comm]
      rw [heq]
      refine hT _ (Polynomial.Splits.of_natDegree_le_one ?_)
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
    have hW0_split : ∀ p ∈ W 0, p.Splits := by
      intro p hp
      have hsub : W 0 ≤ W 1 := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span ⟨⟨k.1, by omega⟩, rfl⟩
      exact hW1_split p (hsub hp)
    have hN2 : 2 ≤ N := by
      by_contra hlt
      have hle1 : N = 0 ∨ N = 1 := by omega
      rcases hle1 with h0 | h1
      · exact hN_not (h0 ▸ hW0_split)
      · exact hN_not (h1 ▸ hW1_split)
    have hprev_split : ∀ p ∈ W (N - 1), p.Splits := hN_min (N - 1) (by omega)
    obtain ⟨D, hDs, hD_mem⟩ := all_split_subspace (W (N - 1)) hprev_split
    have hTpow_mem : ∀ k : Fin N, T (X ^ k.1) ∈ W (N - 1) := by
      intro k
      apply Submodule.subset_span
      refine ⟨⟨k.1, by omega⟩, rfl⟩
    have hTpow_ex : ∀ k : Fin N, ∃ a b : ℚ, T (X ^ k.1) = D * (C a * X + C b) :=
      fun k => hD_mem (T (X ^ k.1)) (hTpow_mem k)
    choose a_k b_k hab_k using hTpow_ex
    let L : Fin N → ℚ[X] := fun k => C (a_k k) * X + C (b_k k)
    have hLdeg : ∀ k : Fin N, (L k).natDegree ≤ 1 := fun k =>
      (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
    have hTpow : ∀ k : Fin N, T (X ^ k.1) = D * L k := hab_k
    have hWN_decomp : ∀ p ∈ W N, ∃ (c : ℚ) (q : ℚ[X]), q ∈ W (N - 1) ∧ p = C c * T (X ^ N) + q := by
      intro p hp
      have hsub : W N ≤ Submodule.span ℚ ({T (X ^ N)} : Set ℚ[X]) ⊔ W (N - 1) := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        dsimp only
        by_cases hk : k.1 = N
        · rw [hk]
          exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
        · exact Submodule.mem_sup_right (hTpow_mem ⟨k.1, by omega⟩)
      have hp' := hsub hp
      rw [Submodule.mem_sup] at hp'
      rcases hp' with ⟨u, hu, q, hq, rfl⟩
      rw [Submodule.mem_span_singleton] at hu
      rcases hu with ⟨c, rfl⟩
      exact ⟨c, q, hq, by rw [Polynomial.smul_eq_C_mul]⟩
    have hPN_not : ¬ ∃ a b : ℚ, T (X ^ N) = D * (C a * X + C b) := by
      rintro ⟨aN, bN, hPN⟩
      apply hN_not
      intro p hp
      obtain ⟨c, q, hq, rfl⟩ := hWN_decomp p hp
      obtain ⟨aq, bq, hq_eq⟩ := hD_mem q hq
      have heq : C c * T (X ^ N) + q = D * (C (c * aN + aq) * X + C (c * bN + bq)) := by
        rw [hPN, hq_eq, C_add, C_add, C_mul, C_mul]; ring
      rw [heq]
      refine hDs.mul (Polynomial.Splits.of_natDegree_le_one ?_)
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
          ((Polynomial.natDegree_C _).le.trans (by omega)))
    have hD0 : D ≠ 0 := by
      intro h0
      apply hN_not
      intro p hp
      obtain ⟨c, q, hq, rfl⟩ := hWN_decomp p hp
      obtain ⟨aq, bq, hq_eq⟩ := hD_mem q hq
      rw [h0, zero_mul] at hq_eq
      rw [hq_eq, add_zero, ← Polynomial.smul_eq_C_mul, ← map_smul, Polynomial.smul_eq_C_mul]
      exact hT _ ((Polynomial.Splits.C c).mul (Polynomial.Splits.X.pow N))
    have hspan : ¬ ∃ L₀ : ℚ[X], ∀ k : Fin N, ∃ c : ℚ, L k = C c * L₀ := by
      rintro ⟨L₀, hL₀⟩
      choose ck hck using hL₀
      let p₀ : ℚ[X] := D * L₀
      have hTp₀ : ∀ k : Fin N, T (X ^ k.1) = C (ck k) * p₀ := fun k => by
        rw [hTpow k, hck k]; simp only [p₀]; ring
      have hWprev_p0 : ∀ q ∈ W (N - 1), ∃ c : ℚ, q = C c * p₀ := by
        intro q hq
        have hsub : W (N - 1) ≤ Submodule.span ℚ {p₀} := by
          rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          dsimp only
          have hkN : k.1 < N := by omega
          change T (X ^ (⟨k.1, hkN⟩ : Fin N).1) ∈ _
          rw [hTp₀ ⟨k.1, hkN⟩, ← Polynomial.smul_eq_C_mul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        have hq' := hsub hq
        rw [Submodule.mem_span_singleton] at hq'
        rcases hq' with ⟨c, rfl⟩
        exact ⟨c, by rw [Polynomial.smul_eq_C_mul]⟩
      by_cases hall0 : ∀ k : Fin N, ck k = 0
      · apply hN_not
        intro p hp
        obtain ⟨c, q, hq, rfl⟩ := hWN_decomp p hp
        have hq0 : q = 0 := by
          have hsub : W (N - 1) ≤ ⊥ := by
            rw [Submodule.span_le]
            rintro _ ⟨k, rfl⟩
            dsimp only
            have hkN : k.1 < N := by omega
            change T (X ^ (⟨k.1, hkN⟩ : Fin N).1) ∈ _
            rw [hTp₀ ⟨k.1, hkN⟩, hall0 ⟨k.1, hkN⟩, C_0, zero_mul]
            rfl
          exact hsub hq
        rw [hq0, add_zero, ← Polynomial.smul_eq_C_mul, ← map_smul, Polynomial.smul_eq_C_mul]
        exact hT _ ((Polynomial.Splits.C c).mul (Polynomial.Splits.X.pow N))
      · push Not at hall0
        exact no_dim_one_prev T hT N hN2 (W (N - 1)) (W N) hprev_split hN_not hWN_decomp
          p₀ ck hTp₀ hWprev_p0 hall0
    by_cases hN3 : 3 ≤ N
    · let m := N - 1
      have hm2 : 2 ≤ m := by omega
      have hNm : N = m + 1 := by omega
      let L' : Fin (m + 1) → ℚ[X] := fun k => L ⟨k.1, by omega⟩
      exfalso
      apply no_minimal_ge_three T hT m hm2 D hD0 L'
        (fun k => hLdeg ⟨k.1, by omega⟩)
        (fun k => hTpow ⟨k.1, by omega⟩)
      · rintro ⟨L₀, hL₀⟩
        exact hspan ⟨L₀, fun k => hL₀ ⟨k.1, by omega⟩⟩
      · simpa [← hNm] using hPN_not
    · have hNeq2 : N = 2 := by omega
      let L₀ : ℚ[X] := L ⟨0, by omega⟩
      let L₁ : ℚ[X] := L ⟨1, by omega⟩
      have hT1 : T 1 = D * L₀ := by simpa using hTpow ⟨0, by omega⟩
      have hTX : T X = D * L₁ := by simpa using hTpow ⟨1, by omega⟩
      have hL0deg : L₀.natDegree ≤ 1 := hLdeg ⟨0, by omega⟩
      have hL1deg : L₁.natDegree ≤ 1 := hLdeg ⟨1, by omega⟩
      have hL0_ne : L₀ ≠ 0 := by
        intro h0
        apply hspan
        refine ⟨L₁, fun k => ?_⟩
        have hk : k.1 = 0 ∨ k.1 = 1 := by omega
        rcases hk with h | h
        · exact ⟨0, by rw [show k = ⟨0, by omega⟩ from Fin.ext h]; simp [L₀, h0]⟩
        · exact ⟨1, by rw [show k = ⟨1, by omega⟩ from Fin.ext h]; simp [L₁]⟩
      have hind : ∀ c : ℚ, L₁ ≠ C c * L₀ := by
        intro c hc
        apply hspan
        refine ⟨L₀, fun k => ?_⟩
        have hk : k.1 = 0 ∨ k.1 = 1 := by omega
        rcases hk with h | h
        · exact ⟨1, by rw [show k = ⟨0, by omega⟩ from Fin.ext h]; simp [L₀]⟩
        · exact ⟨c, by rw [show k = ⟨1, by omega⟩ from Fin.ext h]; exact hc⟩
      have hP2_not : ¬ ∃ a b : ℚ, T (X ^ 2) = D * (C a * X + C b) := by
        simpa [hNeq2] using hPN_not
      obtain ⟨E₀, hE₀, hE₀s, hE1, hEX, hEX2⟩ :=
        case_N_eq_two T hT D L₀ L₁ hD0 hDs hL0deg hL1deg hT1 hTX hL0_ne hind hP2_not
      have hcop01 : IsCoprime L₀ L₁ :=
        isCoprime_of_natDegree_le_one_linIndep hL0deg hL1deg hL0_ne hind
      by_cases hL0d : L₀.natDegree = 1
      · exact (case_2B_impossible T hT E₀ L₀ L₁ hE₀ hL0d hL1deg hcop01 hE1 hEX hEX2).elim
      · have hL0d0 : L₀.natDegree = 0 := by omega
        let c₀ : ℚ := L₀.coeff 0
        have hL0C : L₀ = C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hL0d0
        have hc₀ : c₀ ≠ 0 := fun h0 => hL0_ne (by rw [hL0C, h0, C_0])
        let D₀ : ℚ[X] := E₀ * C (c₀ ^ 2)
        have hD₀_ne : D₀ ≠ 0 := mul_ne_zero hE₀ (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hc₀))
        have hD₀_sp : D₀.Splits := hE₀s.mul (Polynomial.Splits.C _)
        let a : ℚ := L₁.coeff 1 / c₀
        let b : ℚ := L₁.coeff 0 / c₀
        have ha : a ≠ 0 := by
          intro h0
          have h1 : L₁.coeff 1 = 0 := by
            have := congr_arg (· * c₀) h0
            simp only [a, zero_mul] at this
            rwa [div_mul_cancel₀ _ hc₀] at this
          let l0 := L₁.coeff 0
          have hL1c : L₁ = C l0 := by
            have := eq_C_mul_X_add_C_of_natDegree_le_one hL1deg
            simpa [h1, l0] using this
          apply hind (l0 / c₀)
          rw [hL1c, hL0C, ← C_mul, div_mul_cancel₀ _ hc₀]
        have hL1_eq : L₁ = C c₀ * (C a * X + C b) := by
          let l1 := L₁.coeff 1
          let l0 := L₁.coeff 0
          have hlin : L₁ = C l1 * X + C l0 := eq_C_mul_X_add_C_of_natDegree_le_one hL1deg
          have ha' : c₀ * a = l1 := mul_div_cancel₀ l1 hc₀
          have hb' : c₀ * b = l0 := mul_div_cancel₀ l0 hc₀
          rw [hlin, mul_add, ← mul_assoc, ← C_mul, ← C_mul, ha', hb']
        have hT0' : T 1 = D₀ := by rw [hE1, hL0C, ← C_pow]
        have hT1' : T X = D₀ * (C a * X + C b) := by
          rw [hEX, hL0C, hL1_eq]
          simp only [D₀, pow_two, C_mul]
          ring
        have hT2' : T (X ^ 2) = D₀ * (C a * X + C b) ^ 2 := by
          rw [hEX2, hL1_eq, mul_pow, ← C_pow]
          simp only [D₀]
          ring
        exact ⟨D₀, a, b, hD₀_ne, hD₀_sp, ha, case_2A_classification T hT D₀ a b hD₀_ne ha hT0' hT1' hT2'⟩

end OMA.P_mo_219455_c2


theorem OMA.solution : type_of% @OMA.S_mo_219455_c2.main := by
  intro T F
  constructor
  · intro hrel
    have hT : ∀ f : ℚ[X], f.Splits → (T f).Splits :=
      OMA.P_mo_219455_c2.preserves_splits_of_galois_related T F hrel
    rcases OMA.P_mo_219455_c2.classify_preserves_splits T hT with
      ⟨D, hDs, hD⟩ | ⟨D, a, b, hD0, hDs, ha, hTf⟩
    · left
      refine ⟨fun f => ?_, D, hDs, hD⟩
      obtain ⟨af, bf, hf⟩ := hD f
      have hsp : (T f).Splits := by
        rw [hf]
        refine hDs.mul (Polynomial.Splits.of_natDegree_le_one ?_)
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
      have hsub : Subsingleton (T f).Gal := OMA.P_mo_219455_c2.subsingleton_gal_of_splits (T f) hsp
      obtain ⟨e⟩ := hrel f
      exact e.symm.toEquiv.subsingleton
    · right
      refine ⟨fun f => ?_, D, a, b, hD0, hDs, ha, hTf⟩
      obtain ⟨e1⟩ := hrel f
      obtain ⟨e2⟩ := OMA.P_mo_219455_c2.gal_mul_comp_linear_equiv D f a b hD0 hDs ha
      rw [← hTf f] at e2
      exact ⟨e1.symm.trans e2⟩
  · rintro (⟨hF, D, hDs, hD⟩ | ⟨hF, D, a, b, hD0, hDs, ha, hTf⟩)
    · intro f
      obtain ⟨af, bf, hf⟩ := hD f
      have hsp : (T f).Splits := by
        rw [hf]
        refine hDs.mul (Polynomial.Splits.of_natDegree_le_one ?_)
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
      have : Subsingleton (T f).Gal := OMA.P_mo_219455_c2.subsingleton_gal_of_splits (T f) hsp
      have : Subsingleton (F.obj (GrpCat.of (ULift f.Gal))) := hF f
      have : Unique (T f).Gal := uniqueOfSubsingleton 1
      have : Unique (F.obj (GrpCat.of (ULift f.Gal))) := uniqueOfSubsingleton 1
      exact ⟨MulEquiv.ofUnique⟩
    · intro f
      obtain ⟨e1⟩ := OMA.P_mo_219455_c2.gal_mul_comp_linear_equiv D f a b hD0 hDs ha
      rw [← hTf f] at e1
      obtain ⟨e2⟩ := hF f
      exact ⟨e1.trans e2.symm⟩
