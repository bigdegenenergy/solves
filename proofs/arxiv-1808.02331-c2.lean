import OMAStatements.S_arxiv_1808_02331_c2

open OMA.S_arxiv_1808_02331_c2
open scoped BigOperators nonZeroDivisors

namespace OMA.P_arxiv_1808_02331_c2

open Filter Ideal NumberField Polynomial IsDedekindDomain

/-! Section 1: Matrix representation over AlgebraicClosure Q, descent to NumberField K, reduction mod p -/

lemma isAlgClosed_divisionRing_bijective {k D : Type*} [Field k] [IsAlgClosed k]
    [DivisionRing D] [Algebra k D] [Module.Finite k D] :
    Function.Bijective (algebraMap k D) := by
  haveI : Algebra.IsIntegral k D := Algebra.IsIntegral.of_finite k D
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

lemma matrix_central_idempotent_eq_zero_or_one {L : Type*} [Field L] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) L)
    (hcomm : ∀ N : Matrix (Fin r) (Fin r) L, M * N = N * M)
    (hidem : M * M = M) : M = 0 ∨ M = 1 := by
  by_cases hr : r = 0
  · subst hr
    left
    ext i
    exact Fin.elim0 i
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    let i0 : Fin r := ⟨0, hrpos⟩
    let c : L := M i0 i0
    have hM : M = c • (1 : Matrix (Fin r) (Fin r) L) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have h1 := congr_fun (congr_fun (hcomm (Matrix.single i0 i 1)) i0) i
        simpa [c, Matrix.mul_apply, Matrix.single] using h1.symm
      · have h1 := congr_fun (congr_fun (hcomm (Matrix.single j j 1)) i) j
        simpa [Matrix.mul_apply, Matrix.single, Matrix.one_apply, hij, Ne.symm hij] using h1
    rw [hM] at hidem
    have hcc : c * c = c := by
      have h1 := congr_fun (congr_fun hidem i0) i0
      simpa [Matrix.mul_apply, Matrix.one_apply] using h1
    have hc : c = 0 ∨ c = 1 := by
      have hsub : c * (c - 1) = 0 := by linear_combination hcc
      rcases mul_eq_zero.mp hsub with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases hc with hc0 | hc1
    · left; rw [hM, hc0, zero_smul]
    · right; rw [hM, hc1, one_smul]

lemma exists_hom_matrix_algebraicClosure (G : Type) [Group G] [Fintype G] [Nontrivial G] :
    ∃ (r : ℕ) (_ : 0 < r)
      (φ : MonoidAlgebra (AlgebraicClosure ℚ) G →ₐ[AlgebraicClosure ℚ]
        Matrix (Fin r) (Fin r) (AlgebraicClosure ℚ)),
      Function.Surjective φ ∧
      φ (∑ g : G, MonoidAlgebra.single g (1 : AlgebraicClosure ℚ)) = 0 := by
  let L := AlgebraicClosure ℚ
  have hm_ne : (Fintype.card G : L) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  haveI : NeZero (Nat.card G : L) := ⟨by rw [Nat.card_eq_fintype_card]; exact hm_ne⟩
  haveI : IsSemisimpleRing (MonoidAlgebra L G) := inferInstance
  obtain ⟨t, D, d, hD_div, hD_alg, hD_fin, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite L (MonoidAlgebra L G)
  let s : MonoidAlgebra L G := ∑ g : G, MonoidAlgebra.single g (1 : L)
  let e0 : MonoidAlgebra L G := ((Fintype.card G : L)⁻¹) • s
  have hs_mul_left : ∀ g : G, MonoidAlgebra.single g (1 : L) * s = s := by
    intro g
    simp only [s, Finset.mul_sum, MonoidAlgebra.single_mul_single, mul_one]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun x => MonoidAlgebra.single x (1 : L))
  have hs_mul_right : ∀ g : G, s * MonoidAlgebra.single g (1 : L) = s := by
    intro g
    simp only [s, Finset.sum_mul, MonoidAlgebra.single_mul_single, one_mul]
    exact Equiv.sum_comp (Equiv.mulRight g) (fun x => MonoidAlgebra.single x (1 : L))
  have hs_comm : ∀ a : MonoidAlgebra L G, a * s = s * a := by
    intro a
    induction a using MonoidAlgebra.induction_on with
    | of g => exact (hs_mul_left g).trans (hs_mul_right g).symm
    | add x y hx hy => simp [add_mul, mul_add, hx, hy]
    | smul r x hx => simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hx]
  have hs_sq : s * s = (Fintype.card G : L) • s := by
    simp only [s, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun g _ => hs_mul_left g)]
    rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have he0_idem : e0 * e0 = e0 := by
    simp only [e0, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hs_sq, smul_smul]
    rw [inv_mul_cancel₀ hm_ne, mul_one]
  have he0_comm : ∀ a : MonoidAlgebra L G, a * e0 = e0 * a := by
    intro a
    simp only [e0, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hs_comm]
  have he0_ne_one : e0 ≠ 1 := by
    intro h1
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hcoeff := congr_arg (fun z : MonoidAlgebra L G => z.coeff g) h1
    have h_lhs : e0.coeff g = (Fintype.card G : L)⁻¹ := by
      simp [e0, s, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
        Finset.sum_ite_eq', Finset.mem_univ]
    have h_rhs : (1 : MonoidAlgebra L G).coeff g = 0 := by
      simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, hg.symm]
    rw [h_lhs, h_rhs] at hcoeff
    exact inv_ne_zero hm_ne hcoeff
  have he_ne_one : e e0 ≠ 1 := by
    intro h1
    apply he0_ne_one
    apply e.injective
    simpa using h1
  have hex_i : ∃ i : Fin t, (e e0) i ≠ 1 := by
    by_contra h_all
    push_neg at h_all
    apply he_ne_one
    funext i
    exact h_all i
  obtain ⟨i, hi⟩ := hex_i
  let r := d i
  have hr : 0 < r := Nat.pos_of_ne_zero (hd i).ne
  letI := hD_div i
  letI := hD_alg i
  haveI := hD_fin i
  let eD : L ≃ₐ[L] D i :=
    AlgEquiv.ofBijective (Algebra.ofId L (D i)) isAlgClosed_divisionRing_bijective
  let proj : (Π j, Matrix (Fin (d j)) (Fin (d j)) (D j)) →ₐ[L]
      Matrix (Fin r) (Fin r) (D i) :=
    Pi.evalAlgHom L (fun j => Matrix (Fin (d j)) (Fin (d j)) (D j)) i
  let matEquiv : Matrix (Fin r) (Fin r) (D i) ≃ₐ[L] Matrix (Fin r) (Fin r) L :=
    eD.symm.mapMatrix
  let φ : MonoidAlgebra L G →ₐ[L] Matrix (Fin r) (Fin r) L :=
    matEquiv.toAlgHom.comp (proj.comp e.toAlgHom)
  have hproj_surj : Function.Surjective proj := fun X => by
    classical
    refine ⟨fun j => if hji : j = i then hji ▸ X else 0, ?_⟩
    simp [proj]
  have hφ_surj : Function.Surjective φ :=
    matEquiv.surjective.comp (hproj_surj.comp e.surjective)
  have hφ_e0_comm : ∀ N : Matrix (Fin r) (Fin r) L, φ e0 * N = N * φ e0 := by
    intro N
    obtain ⟨a, ha⟩ := hφ_surj N
    rw [← ha, ← map_mul, ← map_mul, he0_comm]
  have hφ_e0_idem : φ e0 * φ e0 = φ e0 := by
    rw [← map_mul, he0_idem]
  have hφ_e0_ne_one : φ e0 ≠ 1 := by
    intro h1
    apply hi
    apply matEquiv.injective
    simpa [φ, proj] using h1
  have hφ_e0_zero : φ e0 = 0 := by
    rcases matrix_central_idempotent_eq_zero_or_one (φ e0) hφ_e0_comm hφ_e0_idem with h0 | h1
    · exact h0
    · exact absurd h1 hφ_e0_ne_one
  have hφ_s_zero : φ s = 0 := by
    have hs_eq : s = (Fintype.card G : L) • e0 := by
      simp only [e0, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
    rw [hs_eq, map_smul, hφ_e0_zero, smul_zero]
  exact ⟨r, hr, φ, hφ_surj, hφ_s_zero⟩

lemma exists_nat_mul_mem_ringOfIntegers {K : Type*} [Field K] [NumberField K] (w : K) :
    ∃ n : ℕ, 0 < n ∧ ∃ y : 𝓞 K, (y : K) = (n : K) * w := by
  obtain ⟨⟨b, hb0⟩, a, hab⟩ := IsLocalization.exists_integer_multiple (𝓞 K)⁰ w
  have hb_ne : (b : K) ≠ 0 := by
    intro h
    apply nonZeroDivisors.ne_zero hb0
    exact RingOfIntegers.coe_eq_zero_iff.mp h
  let p : ℚ[X] := minpoly ℚ (b : K)
  have hp_int : IsIntegral ℚ (b : K) := Algebra.IsIntegral.isIntegral (b : K)
  have hp_irred : Irreducible p := minpoly.irreducible hp_int
  have hp_c0 : p.coeff 0 ≠ 0 := by
    intro hc0
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc0
    rcases hp_irred.isUnit_or_isUnit hq with hX | hq_unit
    · exact Polynomial.not_isUnit_X hX
    · obtain ⟨c, hc_ne, hc⟩ := Polynomial.isUnit_iff.mp hq_unit
      have heval : aeval (b : K) p = 0 := minpoly.aeval ℚ (b : K)
      rw [hq, ← hc, map_mul, aeval_X, aeval_C, mul_eq_zero] at heval
      rcases heval with hb' | hc'
      · exact hb_ne hb'
      · exact hc_ne.ne_zero ((algebraMap ℚ K).injective (by simpa using hc'))
  obtain ⟨d, hd0, hnorm⟩ := IsLocalization.integerNormalization_spec ℤ⁰ p
  let q : ℤ[X] := IsLocalization.integerNormalization ℤ⁰ p
  have hq_c0 : q.coeff 0 ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun f : ℚ[X] => f.coeff 0) hnorm
    simp only [q] at h0
    rw [coeff_map, h0, map_zero, Polynomial.coeff_smul, zsmul_eq_mul, eq_comm, mul_eq_zero] at h1
    rcases h1 with hd' | hc'
    · exact nonZeroDivisors.ne_zero hd0 (by exact_mod_cast hd')
    · exact hp_c0 hc'
  have hq_eval : Polynomial.eval₂ (algebraMap ℤ K) (b : K) q = 0 := by
    have h1 : Polynomial.eval₂ (algebraMap ℤ K) (b : K) q =
        aeval (b : K) (q.map (algebraMap ℤ ℚ)) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
      exact RingHom.ext_int _ _
    rw [h1, hnorm, map_zsmul, minpoly.aeval ℚ (b : K), smul_zero]
  have hdivX : X * q.divX + C (q.coeff 0) = q := Polynomial.X_mul_divX_add q
  have heval_divX := congr_arg (Polynomial.eval₂ (algebraMap ℤ K) (b : K)) hdivX
  rw [hq_eval, eval₂_add, eval₂_mul, eval₂_X, eval₂_C] at heval_divX
  let c : 𝓞 K := Polynomial.eval₂ (algebraMap ℤ (𝓞 K)) b q.divX
  have hc_coe : (c : K) = Polynomial.eval₂ (algebraMap ℤ K) (b : K) q.divX := by
    dsimp only [c]
    rw [RingOfIntegers.coe_eq_algebraMap, Polynomial.hom_eval₂,
      show (algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K)) = algebraMap ℤ K from RingHom.ext_int _ _]
  have h_eq : ((q.coeff 0 : ℤ) : K) = - ((b : K) * (c : K)) := by
    rw [hc_coe]
    linear_combination heval_divX
  let n : ℕ := (q.coeff 0).natAbs
  have hn_pos : 0 < n := Int.natAbs_pos.mpr hq_c0
  have hwb : w * (b : K) = (a : K) := by
    rw [mul_comm]
    simpa [Algebra.smul_def, RingOfIntegers.coe_eq_algebraMap] using hab.symm
  rcases Int.natAbs_eq (q.coeff 0) with hpos | hneg
  · refine ⟨n, hn_pos, -(a * c), ?_⟩
    have hnK : (n : K) = ((q.coeff 0 : ℤ) : K) := by
      have : (n : ℤ) = q.coeff 0 := hpos.symm
      exact_mod_cast this
    rw [hnK, h_eq]
    simp only [map_neg, map_mul, ← RingOfIntegers.coe_eq_algebraMap]
    linear_combination (c : K) * hwb
  · refine ⟨n, hn_pos, a * c, ?_⟩
    have hnK : (n : K) = -((q.coeff 0 : ℤ) : K) := by
      have : (n : ℤ) = -(q.coeff 0) := by omega
      exact_mod_cast this
    rw [hnK, h_eq, neg_neg]
    simp only [map_mul, ← RingOfIntegers.coe_eq_algebraMap]
    linear_combination - (c : K) * hwb

lemma mapMatrix_injective {R S : Type*} [Semiring R] [Semiring S] {n : Type*}
    [Fintype n] [DecidableEq n] {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (f.mapMatrix (m := n)) := by
  intro A B h
  ext i j
  exact hf (congr_fun (congr_fun h i) j)

set_option maxHeartbeats 400000 in
lemma exists_numberField_reduction (G : Type) [Group G] [Fintype G] [Nontrivial G] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (r : ℕ) (_ : 0 < r) (N : ℕ) (_ : 0 < N),
      ∀ (p : ℕ) (hp : p.Prime) (_ : ¬ p ∣ N) (P : Ideal (𝓞 K)) (_ : P.IsPrime)
        (_ : P.absNorm = p),
        ∃ ψ : MonoidAlgebra (ZMod p) G →+* Matrix (Fin r) (Fin r) (ZMod p),
          Function.Surjective ψ ∧
          ψ (∑ g : G, MonoidAlgebra.single g (1 : ZMod p)) = 0 := by
  classical
  obtain ⟨r, hr, φ, hφ_surj, hφ_s_zero⟩ := exists_hom_matrix_algebraicClosure G
  let L := AlgebraicClosure ℚ
  choose x_pre hx_pre using fun p : Fin r × Fin r => hφ_surj (Matrix.single p.1 p.2 (1 : L))
  let S1 : Finset L := Finset.univ.image (fun p : G × Fin r × Fin r =>
    φ (MonoidAlgebra.single p.1 (1 : L)) p.2.1 p.2.2)
  let S2 : Finset L := Finset.univ.image (fun p : (Fin r × Fin r) × G =>
    (x_pre p.1).coeff p.2)
  let S0 : Finset L := S1 ∪ S2
  let K_sub : IntermediateField ℚ L := IntermediateField.adjoin ℚ (S0 : Set L)
  have hS0_int : ∀ z ∈ (S0 : Set L), IsIntegral ℚ z := by
    haveI : Algebra.IsAlgebraic ℚ L := AlgebraicClosure.isAlgebraic ℚ
    exact fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  haveI : FiniteDimensional ℚ K_sub := IntermediateField.finiteDimensional_adjoin hS0_int
  haveI : NumberField K_sub := ⟨⟩
  choose n_z hn_z y_z hy_z using fun z : S0 =>
    exists_nat_mul_mem_ringOfIntegers (⟨z.1, IntermediateField.subset_adjoin _ _ z.2⟩ : K_sub)
  let N : ℕ := ∏ z : S0, n_z z
  have hN_pos : 0 < N := Finset.prod_pos fun z _ => hn_z z
  have hN_mul : ∀ (z : L) (hz : z ∈ S0), ∃ y : 𝓞 K_sub,
      (y : K_sub) = (N : K_sub) * ⟨z, IntermediateField.subset_adjoin _ _ hz⟩ := by
    intro z hz
    let z0 : S0 := ⟨z, hz⟩
    let rest : ℕ := ∏ w ∈ Finset.univ.erase z0, n_z w
    have hN_eq : N = rest * n_z z0 := by
      dsimp only [N, rest]
      rw [← Finset.mul_prod_erase Finset.univ n_z (Finset.mem_univ z0), mul_comm]
    refine ⟨(rest : 𝓞 K_sub) * y_z z0, ?_⟩
    have hcoe : (((rest : 𝓞 K_sub) * y_z z0 : 𝓞 K_sub) : K_sub) = (rest : K_sub) * (y_z z0 : K_sub) := by
      simp
    rw [hcoe, hy_z z0, hN_eq, Nat.cast_mul, mul_assoc]
  let A_loc := Localization.Away (N : 𝓞 K_sub)
  have hN_unit_K : IsUnit (algebraMap (𝓞 K_sub) K_sub (N : 𝓞 K_sub)) := by
    refine IsUnit.mk0 _ ?_
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr hN_pos.ne'
  let ι : A_loc →+* K_sub := IsLocalization.Away.lift (N : 𝓞 K_sub) hN_unit_K
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, s⟩, hz_eq⟩ := IsLocalization.surj (Submonoid.powers (N : 𝓞 K_sub)) z
    have h_app := congr_arg ι hz_eq
    rw [map_mul, hz, zero_mul, IsLocalization.Away.lift_eq] at h_app
    have ha : a = 0 := RingOfIntegers.coe_eq_zero_iff.mp h_app.symm
    rw [ha, map_zero] at hz_eq
    exact (IsLocalization.map_units A_loc s).mul_left_eq_zero.mp hz_eq
  let ι_K : K_sub →+* L := K_sub.val.toRingHom
  have hιK_inj : Function.Injective ι_K := Subtype.val_injective
  let coeff_A : ∀ (z : L), z ∈ S0 → A_loc := fun z hz =>
    Localization.mk (hN_mul z hz).choose ⟨(N : 𝓞 K_sub), 1, pow_one _⟩
  have hcoeff_A_spec : ∀ (z : L) (hz : z ∈ S0),
      ι_K (ι (coeff_A z hz)) = z := by
    intro z hz
    have h1 : ι (coeff_A z hz) * (N : K_sub) = ((hN_mul z hz).choose : K_sub) := by
      have hmk : coeff_A z hz * algebraMap (𝓞 K_sub) A_loc (N : 𝓞 K_sub) =
          algebraMap (𝓞 K_sub) A_loc (hN_mul z hz).choose := by
        dsimp only [coeff_A]
        rw [Localization.mk_eq_mk', mul_comm]
        exact IsLocalization.mk'_spec' A_loc (hN_mul z hz).choose
          (⟨(N : 𝓞 K_sub), 1, pow_one _⟩ : Submonoid.powers (N : 𝓞 K_sub))
      have h2 := congr_arg ι hmk
      rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h2
      simpa [RingOfIntegers.coe_eq_algebraMap] using h2
    have hN_ne : (N : K_sub) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have h2 : ι (coeff_A z hz) = ⟨z, IntermediateField.subset_adjoin _ _ hz⟩ := by
      apply mul_right_cancel₀ hN_ne
      rw [h1, (hN_mul z hz).choose_spec, mul_comm]
    rw [h2]
    rfl
  let U : G → Matrix (Fin r) (Fin r) A_loc := fun g a b =>
    coeff_A (φ (MonoidAlgebra.single g (1 : L)) a b)
      (Finset.mem_union_left S2 (Finset.mem_image_of_mem _ (Finset.mem_univ (g, a, b))))
  have hU_map : ∀ g : G, (ι_K.comp ι).mapMatrix (U g) = φ (MonoidAlgebra.single g (1 : L)) := by
    intro g
    ext a b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    exact hcoeff_A_spec (φ (MonoidAlgebra.single g (1 : L)) a b)
      (Finset.mem_union_left S2 (Finset.mem_image_of_mem _ (Finset.mem_univ (g, a, b))))
  have hcomp_inj : Function.Injective (ι_K.comp ι) := hιK_inj.comp hι_inj
  have hU_one : U 1 = 1 := by
    apply mapMatrix_injective hcomp_inj
    rw [map_one, hU_map 1]
    have h1 : MonoidAlgebra.single (1 : G) (1 : L) = 1 := rfl
    rw [h1, map_one]
  have hU_mul : ∀ g h : G, U (g * h) = U g * U h := by
    intro g h
    apply mapMatrix_injective hcomp_inj
    rw [map_mul, hU_map, hU_map, hU_map, ← map_mul, MonoidAlgebra.single_mul_single, mul_one]
  let U_hom : G →* Matrix (Fin r) (Fin r) A_loc :=
    { toFun := U, map_one' := hU_one, map_mul' := hU_mul }
  let Φ_loc : MonoidAlgebra A_loc G →ₐ[A_loc] Matrix (Fin r) (Fin r) A_loc :=
    MonoidAlgebra.lift A_loc (Matrix (Fin r) (Fin r) A_loc) G U_hom
  have hΦ_sum_zero : Φ_loc (∑ g : G, MonoidAlgebra.single g (1 : A_loc)) = 0 := by
    apply mapMatrix_injective hcomp_inj
    rw [map_zero, map_sum, map_sum]
    have hsum : (∑ g : G, (ι_K.comp ι).mapMatrix (Φ_loc (MonoidAlgebra.single g (1 : A_loc)))) =
        ∑ g : G, φ (MonoidAlgebra.single g (1 : L)) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      simp [Φ_loc, U_hom, hU_map]
    rw [hsum, ← map_sum, hφ_s_zero]
  let X_loc : Fin r × Fin r → MonoidAlgebra A_loc G := fun p =>
    ∑ g : G, MonoidAlgebra.single g (coeff_A ((x_pre p).coeff g)
      (Finset.mem_union_right S1 (Finset.mem_image_of_mem _ (Finset.mem_univ (p, g)))))
  have hΦ_X : ∀ p : Fin r × Fin r, Φ_loc (X_loc p) = Matrix.single p.1 p.2 (1 : A_loc) := by
    intro p
    apply mapMatrix_injective hcomp_inj
    have h_rhs : (ι_K.comp ι).mapMatrix (Matrix.single p.1 p.2 (1 : A_loc)) =
        Matrix.single p.1 p.2 (1 : L) := by
      ext a b
      simp [Matrix.single, apply_ite]
    rw [h_rhs, ← hx_pre p]
    have h_lhs : (ι_K.comp ι).mapMatrix (Φ_loc (X_loc p)) =
        ∑ g : G, (x_pre p).coeff g • φ (MonoidAlgebra.single g (1 : L)) := by
      simp only [X_loc, map_sum, Φ_loc, MonoidAlgebra.lift_single]
      refine Finset.sum_congr rfl fun g _ => ?_
      ext a b
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, map_mul, RingHom.comp_apply,
        hcoeff_A_spec ((x_pre p).coeff g)
          (Finset.mem_union_right S1 (Finset.mem_image_of_mem _ (Finset.mem_univ (p, g))))]
      have hg := congr_fun (congr_fun (hU_map g) a) b
      rw [RingHom.mapMatrix_apply, Matrix.map_apply] at hg
      dsimp only [U_hom, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hg]
    rw [h_lhs]
    have hx_decomp : x_pre p = ∑ g : G, (x_pre p).coeff g • MonoidAlgebra.single g (1 : L) := by
      ext g
      simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
    conv_rhs => rw [hx_decomp, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul]
  refine ⟨K_sub, inferInstance, inferInstance, r, hr, N, hN_pos, ?_⟩
  intro p hp hpN P hP hPnorm
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hPnorm
    exact hp.ne_zero hPnorm.symm
  have hP_max : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP_ne_bot hP
  letI : Field (𝓞 K_sub ⧸ P) := Ideal.Quotient.field P
  have hcard_nat : Nat.card (𝓞 K_sub ⧸ P) = p := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hPnorm]
  have hfin : Finite (𝓞 K_sub ⧸ P) :=
    Nat.finite_of_card_ne_zero (hcard_nat.symm ▸ hp.ne_zero)
  letI := Fintype.ofFinite (𝓞 K_sub ⧸ P)
  have hcard_fin : Fintype.card (𝓞 K_sub ⧸ P) = p := by
    rw [← Nat.card_eq_fintype_card, hcard_nat]
  let e_P : ZMod p ≃+* (𝓞 K_sub ⧸ P) := ZMod.ringEquivOfPrime (𝓞 K_sub ⧸ P) hp hcard_fin
  let π_P : 𝓞 K_sub →+* ZMod p := e_P.symm.toRingHom.comp (Ideal.Quotient.mk P)
  have hN_unit_p : IsUnit (π_P (N : 𝓞 K_sub)) := by
    rw [map_natCast]
    haveI : Fact p.Prime := ⟨hp⟩
    refine IsUnit.mk0 _ ?_
    intro h0
    exact hpN ((ZMod.natCast_eq_zero_iff N p).mp h0)
  let ρ_P : A_loc →+* ZMod p := IsLocalization.Away.lift (N : 𝓞 K_sub) hN_unit_p
  let ψ : MonoidAlgebra (ZMod p) G →ₐ[ZMod p] Matrix (Fin r) (Fin r) (ZMod p) :=
    MonoidAlgebra.lift (ZMod p) (Matrix (Fin r) (Fin r) (ZMod p)) G
      ((RingHom.mapMatrix ρ_P).toMonoidHom.comp U_hom)
  have hψ_compat : ∀ z : MonoidAlgebra A_loc G,
      ψ (MonoidAlgebra.mapRingHom G ρ_P z) = ρ_P.mapMatrix (Φ_loc z) := by
    intro z
    induction z using MonoidAlgebra.induction with
    | zero => simp
    | single_add g c u _ _ ih =>
      simp only [map_add, MonoidAlgebra.mapRingHom_single, ψ, Φ_loc, MonoidAlgebra.lift_single,
        MonoidHom.coe_comp, Function.comp_apply, RingHom.mapMatrix_apply, ih]
      ext i j
      simp [Matrix.smul_apply, Matrix.map_apply]
  refine ⟨ψ.toRingHom, ?_, ?_⟩
  · intro M
    have hM_sum : M = ∑ a : Fin r, ∑ b : Fin r, M a b • Matrix.single a b (1 : ZMod p) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_and]
      simp
    refine ⟨∑ a : Fin r, ∑ b : Fin r,
      M a b • MonoidAlgebra.mapRingHom G ρ_P (X_loc (a, b)), ?_⟩
    rw [map_sum]
    conv_rhs => rw [hM_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change ψ (M a b • MonoidAlgebra.mapRingHom G ρ_P (X_loc (a, b))) =
      M a b • Matrix.single a b (1 : ZMod p)
    rw [map_smul, hψ_compat, hΦ_X (a, b)]
    ext i j
    simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.single,
      Matrix.of_apply, smul_eq_mul]
    split_ifs <;> simp
  · have hs_eq : (∑ g : G, MonoidAlgebra.single g (1 : ZMod p)) =
        MonoidAlgebra.mapRingHom G ρ_P (∑ g : G, MonoidAlgebra.single g (1 : A_loc)) := by
      simp [map_sum, MonoidAlgebra.mapRingHom_single]
    change ψ _ = 0
    rw [hs_eq, hψ_compat, hΦ_sum_zero, map_zero]

/-! Section 2: Divergence of sum of reciprocals of degree-1 primes in K -/

def DegreeOnePrimes (K : Type*) [Field K] [NumberField K] : Type :=
  { p : ℕ // p.Prime ∧ ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.absNorm = p }

lemma card_heightOneSpectrum_over_prime_le (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v ∈ T, Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal) :
    T.card ≤ Module.finrank ℚ K := by
  let d := Module.finrank ℚ K
  let I_p : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hI_p_le : I_p ≤ ∏ v ∈ T, v.asIdeal := by
    have hcop : Pairwise fun v w : HeightOneSpectrum (𝓞 K) =>
        IsCoprime v.asIdeal w.asIdeal := by
      intro v w hvw
      haveI := Ring.DimensionLEOne.maximalOfPrime v.ne_bot v.isPrime
      haveI := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
      exact Ideal.isCoprime_of_isMaximal (fun h => hvw (HeightOneSpectrum.ext h))
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun v _ w _ hvw => hcop hvw)]
    exact le_iInf₂ hT
  have hdvd : (∏ v ∈ T, v.asIdeal).absNorm ∣ I_p.absNorm :=
    Ideal.absNorm_dvd_absNorm_of_le hI_p_le
  have hIp_norm : I_p.absNorm = p ^ d := by
    rw [Ideal.absNorm_span_singleton]
    have hp_coe : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
    rw [hp_coe, Algebra.norm_algebraMap, RingOfIntegers.rank]
    simp [Int.natAbs_pow, d]
  have hprod_norm : (∏ v ∈ T, v.asIdeal).absNorm = ∏ v ∈ T, v.asIdeal.absNorm :=
    map_prod Ideal.absNorm _ T
  rw [hprod_norm, hIp_norm] at hdvd
  have hp_le_each : ∀ v ∈ T, p ≤ v.asIdeal.absNorm := by
    intro v hv
    have hv_dvd : v.asIdeal.absNorm ∣ p ^ d :=
      dvd_trans (Finset.dvd_prod_of_mem (fun w : HeightOneSpectrum (𝓞 K) => w.asIdeal.absNorm) hv) hdvd
    have hv_gt : 1 < v.asIdeal.absNorm := by
      have hne0 : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
      have hne1 : v.asIdeal.absNorm ≠ 1 := by
        intro h1
        exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
      omega
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hv_dvd
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [hk] at hv_gt
      · exact hpos
    rw [hk]
    exact Nat.le_self_pow hk0.ne' p
  have hp_pow_le : p ^ T.card ≤ p ^ d := by
    calc p ^ T.card = ∏ _v ∈ T, p := by simp
      _ ≤ ∏ v ∈ T, v.asIdeal.absNorm := Finset.prod_le_prod' hp_le_each
      _ ≤ p ^ d := Nat.le_of_dvd (pow_pos hp.pos d) hdvd
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hp_pow_le

lemma heightOneSpectrum_absNorm_eq_prime_pow (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ (p : ℕ) (k : ℕ), p.Prime ∧ 1 ≤ k ∧ v.asIdeal.absNorm = p ^ k ∧
      Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal := by
  haveI := Ring.DimensionLEOne.maximalOfPrime v.ne_bot v.isPrime
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hne0 : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
  have hcard_eq : v.asIdeal.absNorm = Nat.card (𝓞 K ⧸ v.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfin : Finite (𝓞 K ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (hcard_eq ▸ hne0)
  letI := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  obtain ⟨k, hp, hcard⟩ := FiniteField.card (𝓞 K ⧸ v.asIdeal) (ringChar (𝓞 K ⧸ v.asIdeal))
  refine ⟨ringChar (𝓞 K ⧸ v.asIdeal), k, hp, k.pos, ?_, ?_⟩
  · rw [hcard_eq, Nat.card_eq_fintype_card, hcard]
  · rw [Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
    simp

set_option maxHeartbeats 800000 in
lemma not_summable_one_div_degreeOnePrimes (K : Type*) [Field K] [NumberField K] :
    ¬ Summable (fun p : DegreeOnePrimes K => (1 / (p.1 : ℝ))) := by
  classical
  intro hsum_P1
  let d := Module.finrank ℚ K
  have hsum_sq : Summable (fun n : ℕ => (1 / ((n : ℝ) ^ 2))) := by
    simpa using (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have hsum_v : Summable (fun v : HeightOneSpectrum (𝓞 K) =>
      (1 / (v.asIdeal.absNorm : ℝ))) := by
    refine summable_of_sum_le
      (c := (d : ℝ) * (∑' p : DegreeOnePrimes K, (1 / (p.1 : ℝ))) +
        (d : ℝ) * (∑' n : ℕ, (1 / ((n : ℝ) ^ 2))))
      (fun v => by positivity) fun F => ?_
    choose p_of k_of hp_of hk_of hnorm_of hspan_of using
      fun v : HeightOneSpectrum (𝓞 K) => heightOneSpectrum_absNorm_eq_prime_pow K v
    let F1 := F.filter (fun v => k_of v = 1)
    let F2 := F.filter (fun v => 2 ≤ k_of v)
    have hF_split : F = F1 ∪ F2 := by
      ext v
      simp only [F1, F2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hv
        rcases lt_or_ge (k_of v) 2 with hlt | hge
        · exact Or.inl ⟨hv, by have := hk_of v; omega⟩
        · exact Or.inr ⟨hv, hge⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hF_disj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [F1, F2, Finset.mem_filter] at hv1 hv2
      omega
    have hsum_split : ∑ v ∈ F, (1 / (v.asIdeal.absNorm : ℝ)) =
        ∑ v ∈ F1, (1 / (v.asIdeal.absNorm : ℝ)) + ∑ v ∈ F2, (1 / (v.asIdeal.absNorm : ℝ)) := by
      rw [hF_split, Finset.sum_union hF_disj]
    rw [hsum_split]
    let mk_P1 : Π v ∈ F1, DegreeOnePrimes K := fun v hv =>
      ⟨p_of v, hp_of v, ⟨v.asIdeal, v.isPrime, by
        have hk1 : k_of v = 1 := (Finset.mem_filter.mp hv).2
        rw [hnorm_of v, hk1, pow_one]⟩⟩
    let S_P1 : Finset (DegreeOnePrimes K) := F1.attach.image (fun v => mk_P1 v.1 v.2)
    have hF1_le : ∑ v ∈ F1, (1 / (v.asIdeal.absNorm : ℝ)) ≤
        (d : ℝ) * ∑' p : DegreeOnePrimes K, (1 / (p.1 : ℝ)) := by
      calc ∑ v ∈ F1, (1 / (v.asIdeal.absNorm : ℝ))
          = ∑ v ∈ F1.attach, (1 / ((mk_P1 v.1 v.2).1 : ℝ)) := by
            rw [← Finset.sum_attach]
            refine Finset.sum_congr rfl fun v _ => ?_
            have hk1 : k_of v.1 = 1 := (Finset.mem_filter.mp v.2).2
            simp [mk_P1, hnorm_of v.1, hk1]
        _ = ∑ q ∈ S_P1, ∑ v ∈ F1.attach with mk_P1 v.1 v.2 = q, (1 / (q.1 : ℝ)) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : F1 => mk_P1 v.1 v.2)
              (fun v hv => Finset.mem_image_of_mem _ hv)]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun v hv => ?_
            rw [(Finset.mem_filter.mp hv).2]
        _ ≤ ∑ q ∈ S_P1, (d : ℝ) * (1 / (q.1 : ℝ)) := by
            refine Finset.sum_le_sum fun q _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            let T_q : Finset (HeightOneSpectrum (𝓞 K)) :=
              (F1.attach.filter (fun v => mk_P1 v.1 v.2 = q)).image Subtype.val
            have hcard_eq : (F1.attach.filter (fun v => mk_P1 v.1 v.2 = q)).card = T_q.card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
            rw [hcard_eq]
            exact_mod_cast card_heightOneSpectrum_over_prime_le K q.1 q.2.1 T_q (fun v hv => by
              rw [Finset.mem_image] at hv
              obtain ⟨⟨v', hv'⟩, hv'_mem, rfl⟩ := hv
              have hmk : mk_P1 v' hv' = q := (Finset.mem_filter.mp hv'_mem).2
              have hp_eq : p_of v' = q.1 := congr_arg Subtype.val hmk
              rw [← hp_eq]
              exact hspan_of v')
        _ = (d : ℝ) * ∑ q ∈ S_P1, (1 / (q.1 : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ (d : ℝ) * ∑' q : DegreeOnePrimes K, (1 / (q.1 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
            exact hsum_P1.sum_le_tsum S_P1 (fun _ _ => by positivity)
    let S_p2 : Finset ℕ := F2.image p_of
    have hF2_le : ∑ v ∈ F2, (1 / (v.asIdeal.absNorm : ℝ)) ≤
        (d : ℝ) * ∑' n : ℕ, (1 / ((n : ℝ) ^ 2)) := by
      calc ∑ v ∈ F2, (1 / (v.asIdeal.absNorm : ℝ))
          ≤ ∑ v ∈ F2, (1 / ((p_of v : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hk2 : 2 ≤ k_of v := (Finset.mem_filter.mp hv).2
            have hp_pos : (0 : ℝ) < (p_of v : ℝ) := Nat.cast_pos.mpr (hp_of v).pos
            rw [hnorm_of v]
            push_cast
            refine one_div_le_one_div_of_le (by positivity) ?_
            exact_mod_cast Nat.pow_le_pow_right (hp_of v).pos hk2
        _ = ∑ q ∈ S_p2, ∑ v ∈ F2 with p_of v = q, (1 / ((q : ℝ) ^ 2)) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := p_of)
              (fun v hv => Finset.mem_image_of_mem p_of hv)]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun v hv => ?_
            rw [(Finset.mem_filter.mp hv).2]
        _ ≤ ∑ q ∈ S_p2, (d : ℝ) * (1 / ((q : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rcases Finset.mem_image.mp hq with ⟨v0, _, rfl⟩
            exact_mod_cast card_heightOneSpectrum_over_prime_le K (p_of v0) (hp_of v0)
              (F2.filter (fun v => p_of v = p_of v0)) (fun v hv => by
                rw [Finset.mem_filter] at hv
                rw [← hv.2]
                exact hspan_of v)
        _ = (d : ℝ) * ∑ q ∈ S_p2, (1 / ((q : ℝ) ^ 2)) := by rw [← Finset.mul_sum]
        _ ≤ (d : ℝ) * ∑' n : ℕ, (1 / ((n : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
            exact hsum_sq.sum_le_tsum S_p2 (fun _ _ => by positivity)
    exact add_le_add hF1_le hF2_le
  have hsum_I : Summable (fun I : (Ideal (𝓞 K))⁰ => (1 / (I.1.absNorm : ℝ))) := by
    refine summable_of_sum_le
      (c := Real.exp (2 * ∑' v : HeightOneSpectrum (𝓞 K), (1 / (v.asIdeal.absNorm : ℝ))))
      (fun _ => by positivity) fun F => ?_
    let PF : Finset (HeightOneSpectrum (𝓞 K)) := F.biUnion fun I =>
      (Ideal.hasFiniteMulSupport (nonZeroDivisors.ne_zero I.2)).toFinset
    let exp_v : HeightOneSpectrum (𝓞 K) → Ideal (𝓞 K) → ℕ := fun v I =>
      (Associates.mk v.asIdeal).count (Associates.mk I).factors
    let g_exp : (Ideal (𝓞 K))⁰ → ℕ := fun I =>
      PF.sup fun w : HeightOneSpectrum (𝓞 K) => exp_v w I.1
    let M_exp : ℕ := 1 + F.sup g_exp
    let exp_map : (Ideal (𝓞 K))⁰ → PF → Fin M_exp := fun I v =>
      if hI : I ∈ F then
        ⟨exp_v v.1 I.1, by
          have hle1 : exp_v v.1 I.1 ≤ g_exp I :=
            Finset.le_sup (f := fun w : HeightOneSpectrum (𝓞 K) => exp_v w I.1) v.2
          have hle2 : g_exp I ≤ F.sup g_exp := Finset.le_sup (f := g_exp) hI
          omega⟩
      else ⟨0, by omega⟩
    have h_prod_eq : ∀ I ∈ F,
        I.1 = ∏ v ∈ PF, v.asIdeal ^ exp_v v I.1 := by
      intro I hI
      have hI_ne : I.1 ≠ ⊥ := nonZeroDivisors.ne_zero I.2
      have hfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) =>
          v.maxPowDividing I.1) ⊆ (PF : Set (HeightOneSpectrum (𝓞 K))) := by
        intro v hv
        exact Finset.mem_biUnion.mpr ⟨I, hI, (Set.Finite.mem_toFinset _).mpr hv⟩
      conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_factorization hI_ne]
      exact finprod_eq_prod_of_mulSupport_subset _ hfin
    have h_inj : Set.InjOn exp_map F := by
      intro I1 hI1 I2 hI2 heq
      ext1
      rw [h_prod_eq I1 hI1, h_prod_eq I2 hI2]
      refine Finset.prod_congr rfl fun v hv => ?_
      have h1 := congr_arg (fun f : PF → Fin M_exp => (f ⟨v, hv⟩).1) heq
      dsimp only [exp_map] at h1
      rw [dif_pos (Finset.mem_coe.mp hI1), dif_pos (Finset.mem_coe.mp hI2)] at h1
      exact congr_arg (v.asIdeal ^ ·) h1
    have h_norm_eq : ∀ I ∈ F, (1 / (I.1.absNorm : ℝ)) =
        ∏ v : PF, (1 / (v.1.asIdeal.absNorm : ℝ)) ^ (exp_map I v).1 := by
      intro I hI
      conv_lhs => rw [h_prod_eq I hI, map_prod Ideal.absNorm]
      push_cast
      rw [← Finset.prod_coe_sort PF]
      simp [exp_map, hI, map_pow, one_div, inv_pow, Finset.prod_inv_distrib]
    calc ∑ I ∈ F, (1 / (I.1.absNorm : ℝ))
        = ∑ I ∈ F, ∏ v : PF, (1 / (v.1.asIdeal.absNorm : ℝ)) ^ (exp_map I v).1 :=
          Finset.sum_congr rfl h_norm_eq
      _ = ∑ f ∈ F.image exp_map,
            ∏ v : PF, (1 / (v.1.asIdeal.absNorm : ℝ)) ^ (f v).1 :=
          (Finset.sum_image (f := fun f : PF → Fin M_exp =>
            ∏ v : PF, (1 / (v.1.asIdeal.absNorm : ℝ)) ^ (f v).1) h_inj).symm
      _ ≤ ∑ f : PF → Fin M_exp,
            ∏ v : PF, (1 / (v.1.asIdeal.absNorm : ℝ)) ^ (f v).1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      _ = ∏ v : PF, ∑ e : Fin M_exp, (1 / (v.1.asIdeal.absNorm : ℝ)) ^ e.1 :=
          (Fintype.prod_sum (fun (v : PF) (e : Fin M_exp) =>
            (1 / (v.1.asIdeal.absNorm : ℝ)) ^ e.1)).symm
      _ ≤ ∏ v : PF, Real.exp (2 * (1 / (v.1.asIdeal.absNorm : ℝ))) := by
          refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            fun v _ => ?_
          have hv_ge2 : (2 : ℝ) ≤ (v.1.asIdeal.absNorm : ℝ) := by
            have hne0 : v.1.asIdeal.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.1.ne_bot
            have hne1 : v.1.asIdeal.absNorm ≠ 1 := by
              intro h1
              exact v.1.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
            exact_mod_cast (by omega : 2 ≤ v.1.asIdeal.absNorm)
          let x : ℝ := 1 / (v.1.asIdeal.absNorm : ℝ)
          have hx0 : 0 ≤ x := by positivity
          have hx12 : x ≤ 1 / 2 := by
            simpa [x] using one_div_le_one_div_of_le (by norm_num) hv_ge2
          have hx_lt1 : x < 1 := by linarith
          calc ∑ e : Fin M_exp, x ^ e.1
              = ∑ e ∈ Finset.range M_exp, x ^ e := Fin.sum_univ_eq_sum_range (fun e => x ^ e) M_exp
            _ ≤ (1 - x)⁻¹ := by
                rw [geom_sum_eq hx_lt1.ne]
                have h1x_pos : 0 < 1 - x := by linarith
                have hx1_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hx_lt1.ne
                rw [show (x ^ M_exp - 1) / (x - 1) = (1 - x ^ M_exp) / (1 - x) by
                  field_simp [h1x_pos.ne', hx1_ne]; ring]
                rw [div_le_iff₀ h1x_pos, inv_mul_cancel₀ h1x_pos.ne']
                have : 0 ≤ x ^ M_exp := pow_nonneg hx0 _
                linarith
            _ ≤ 1 + 2 * x := by
                have h1x_pos : 0 < 1 - x := by linarith
                rw [inv_le_iff_one_le_mul₀ h1x_pos]
                nlinarith
            _ ≤ Real.exp (2 * x) := by
                simpa [add_comm] using Real.add_one_le_exp (2 * x)
      _ = Real.exp (2 * ∑ v ∈ PF, (1 / (v.asIdeal.absNorm : ℝ))) := by
          rw [← Real.exp_sum, Finset.sum_coe_sort PF (fun v : HeightOneSpectrum (𝓞 K) =>
            2 * (1 / (v.asIdeal.absNorm : ℝ))), ← Finset.mul_sum]
      _ ≤ Real.exp (2 * ∑' v : HeightOneSpectrum (𝓞 K), (1 / (v.asIdeal.absNorm : ℝ))) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          exact hsum_v.sum_le_tsum PF (fun _ _ => by positivity)
  let C : ℝ := (2 ^ InfinitePlace.nrRealPlaces K * (2 * Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      Units.regulator K * classNumber K) / (Units.torsionOrder K * Real.sqrt |discr K|)
  have hC_pos : 0 < C := by
    refine div_pos ?_ ?_
    · exact mul_pos (mul_pos (by positivity) (Units.regulator_pos K)) (Nat.cast_pos.mpr (classNumber_pos K))
    · exact mul_pos (Nat.cast_pos.mpr (Units.torsionOrder_pos K)) <|
        Real.sqrt_pos_of_pos <| abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  obtain ⟨F_cut, hF_cut⟩ := Metric.tendsto_atTop.mp hsum_I.hasSum (C / 16) (by positivity)
  have h_tail : ∀ F : Finset (Ideal (𝓞 K))⁰, Disjoint F F_cut →
      ∑ I ∈ F, (1 / (I.1.absNorm : ℝ)) < C / 16 := by
    intro F hdisj
    have h_le_tsum : ∑ I ∈ F_cut ∪ F, (1 / (I.1.absNorm : ℝ)) ≤
        ∑' I : (Ideal (𝓞 K))⁰, (1 / (I.1.absNorm : ℝ)) :=
      hsum_I.sum_le_tsum (F_cut ∪ F) (fun _ _ => by positivity)
    have h1 := hF_cut (F_cut ∪ F) Finset.subset_union_left
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h_le_tsum)] at h1
    have h2 : ∑ I ∈ F_cut, (1 / (I.1.absNorm : ℝ)) ≤ ∑' I : (Ideal (𝓞 K))⁰,
        (1 / (I.1.absNorm : ℝ)) :=
      hsum_I.sum_le_tsum F_cut (fun _ _ => by positivity)
    have h3 : ∑ I ∈ F_cut ∪ F, (1 / (I.1.absNorm : ℝ)) =
        ∑ I ∈ F_cut, (1 / (I.1.absNorm : ℝ)) + ∑ I ∈ F, (1 / (I.1.absNorm : ℝ)) :=
      Finset.sum_union hdisj.symm
    have h4 := hF_cut F_cut le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)] at h4
    have h5 : ∑ I ∈ F_cut ∪ F, (1 / (I.1.absNorm : ℝ)) ≥ ∑ I ∈ F_cut, (1 / (I.1.absNorm : ℝ)) := by
      rw [h3]
      linarith [Finset.sum_nonneg (fun (I : (Ideal (𝓞 K))⁰) (_ : I ∈ F) =>
        show (0 : ℝ) ≤ 1 / (I.1.absNorm : ℝ) by positivity)]
    linarith
  let M_cut : ℕ := F_cut.sup (fun I => I.1.absNorm)
  have htend := Ideal.tendsto_norm_le_div_atTop₀ K
  obtain ⟨R1, hR1⟩ := Metric.tendsto_atTop.mp htend (C / 4) (by positivity)
  let s : ℝ := max (2 * (M_cut : ℝ) + 2) (2 * max R1 1)
  have hs_pos : 0 < s := by
    have : 2 ≤ s := le_trans (by linarith [show (0 : ℝ) ≤ M_cut by positivity]) (le_max_left _ _)
    linarith
  have hs2_pos : 0 < s / 2 := by linarith
  have hs_ge_R1 : R1 ≤ s := by
    have : R1 ≤ max R1 1 := le_max_left _ _
    have : max R1 1 ≤ 2 * max R1 1 := by linarith [le_max_right R1 1]
    exact le_trans ‹R1 ≤ max R1 1› (le_trans this (le_max_right _ _))
  have hs2_ge_R1 : R1 ≤ s / 2 := by
    have : R1 ≤ max R1 1 := le_max_left _ _
    have : 2 * max R1 1 ≤ s := le_max_right _ _
    linarith
  have hs2_gt_M : (M_cut : ℝ) < s / 2 := by
    have : 2 * (M_cut : ℝ) + 2 ≤ s := le_max_left _ _
    linarith
  have h_upper : (Nat.card {I : (Ideal (𝓞 K))⁰ // (I.1.absNorm : ℝ) ≤ s / 2} : ℝ) / (s / 2) <
      5 / 4 * C := by
    have h1 := hR1 (s / 2) hs2_ge_R1
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have h_lower : 3 / 4 * C < (Nat.card {I : (Ideal (𝓞 K))⁰ // (I.1.absNorm : ℝ) ≤ s} : ℝ) / s := by
    have h1 := hR1 s hs_ge_R1
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have hfin_s : Finite {I : (Ideal (𝓞 K))⁰ // (I.1.absNorm : ℝ) ≤ s} := by
    have hs0 : 0 ≤ s := hs_pos.le
    simp_rw [← Nat.le_floor_iff hs0]
    exact Ideal.finite_setOfPred_absNorm_le₀ ⌊s⌋₊
  have hfin_s2 : Finite {I : (Ideal (𝓞 K))⁰ // (I.1.absNorm : ℝ) ≤ s / 2} := by
    have hs0 : 0 ≤ s / 2 := hs2_pos.le
    simp_rw [← Nat.le_floor_iff hs0]
    exact Ideal.finite_setOfPred_absNorm_le₀ ⌊s / 2⌋₊
  letI := Fintype.ofFinite {I : (Ideal (𝓞 K))⁰ // (I.1.absNorm : ℝ) ≤ s}
  letI := Fintype.ofFinite {I : (Ideal (𝓞 K))⁰ // (I.1.absNorm : ℝ) ≤ s / 2}
  let Fs : Finset (Ideal (𝓞 K))⁰ :=
    (Finset.univ : Finset {I : (Ideal (𝓞 K))⁰ // (I.1.absNorm : ℝ) ≤ s}).map
      ⟨Subtype.val, Subtype.val_injective⟩
  let Fs2 : Finset (Ideal (𝓞 K))⁰ :=
    (Finset.univ : Finset {I : (Ideal (𝓞 K))⁰ // (I.1.absNorm : ℝ) ≤ s / 2}).map
      ⟨Subtype.val, Subtype.val_injective⟩
  let F_win : Finset (Ideal (𝓞 K))⁰ := Fs.filter (fun I => s / 2 < (I.1.absNorm : ℝ))
  have hFs_card : (Fs.card : ℝ) = Nat.card {I : (Ideal (𝓞 K))⁰ // (I.1.absNorm : ℝ) ≤ s} := by
    simp [Fs, Nat.card_eq_fintype_card]
  have hFs2_card : (Fs2.card : ℝ) = Nat.card {I : (Ideal (𝓞 K))⁰ // (I.1.absNorm : ℝ) ≤ s / 2} := by
    simp [Fs2, Nat.card_eq_fintype_card]
  have hFs_sub : Fs ⊆ F_win ∪ Fs2 := by
    intro I hI
    rw [Finset.mem_union, Finset.mem_filter]
    by_cases h : s / 2 < (I.1.absNorm : ℝ)
    · exact Or.inl ⟨hI, h⟩
    · right
      rw [Finset.mem_map]
      exact ⟨⟨I, le_of_not_gt h⟩, Finset.mem_univ _, rfl⟩
  have hcard_win_le : Fs.card ≤ F_win.card + Fs2.card :=
    le_trans (Finset.card_le_card hFs_sub) (Finset.card_union_le _ _)
  have hwin_lower : C / 8 * s < (F_win.card : ℝ) := by
    have h1 : 3 / 4 * C * s < (Fs.card : ℝ) := by
      rw [hFs_card]
      exact (lt_div_iff₀ hs_pos).mp h_lower
    have h2 : (Fs2.card : ℝ) < 5 / 8 * C * s := by
      rw [hFs2_card]
      have h3 : (Nat.card {I : (Ideal (𝓞 K))⁰ // (I.1.absNorm : ℝ) ≤ s / 2} : ℝ) <
          5 / 4 * C * (s / 2) := (div_lt_iff₀ hs2_pos).mp h_upper
      linarith
    have h3 : (Fs.card : ℝ) ≤ (F_win.card : ℝ) + (Fs2.card : ℝ) := by exact_mod_cast hcard_win_le
    linarith
  have hwin_disj : Disjoint F_win F_cut := by
    rw [Finset.disjoint_left]
    intro I hI1 hI2
    have hgt : s / 2 < (I.1.absNorm : ℝ) := (Finset.mem_filter.mp hI1).2
    have hle : I.1.absNorm ≤ M_cut := Finset.le_sup (f := fun J : (Ideal (𝓞 K))⁰ => J.1.absNorm) hI2
    have hle_r : (I.1.absNorm : ℝ) ≤ (M_cut : ℝ) := by exact_mod_cast hle
    linarith
  have hwin_sum_lower : C / 8 < ∑ I ∈ F_win, (1 / (I.1.absNorm : ℝ)) := by
    have h_each : ∀ I ∈ F_win, 1 / s ≤ 1 / (I.1.absNorm : ℝ) := by
      intro I hI
      have hmem := (Finset.mem_filter.mp hI).1
      rw [Finset.mem_map] at hmem
      obtain ⟨⟨I', hI'⟩, _, rfl⟩ := hmem
      have hpos : (0 : ℝ) < (I'.1.absNorm : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I'))
      exact one_div_le_one_div_of_le hpos hI'
    calc C / 8 = (C / 8 * s) / s := by field_simp [hs_pos.ne']
      _ < (F_win.card : ℝ) * (1 / s) := by
          rw [mul_one_div]
          exact div_lt_div_of_pos_right hwin_lower hs_pos
      _ = ∑ _I ∈ F_win, (1 / s) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ I ∈ F_win, (1 / (I.1.absNorm : ℝ)) := Finset.sum_le_sum h_each
  have hwin_sum_upper := h_tail F_win hwin_disj
  linarith

lemma exists_finset_primes_sum_ge (K : Type*) [Field K] [NumberField K]
    (N B0 : ℕ) (hN : 0 < N) (M : ℝ) :
    ∃ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ B0 ≤ p ∧ ¬ (p ∣ N) ∧
        ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.absNorm = p) ∧
      M ≤ ∑ p ∈ S, (1 / (p : ℝ)) := by
  classical
  by_contra h_none
  push_neg at h_none
  have hfin_bad : Set.Finite { p : DegreeOnePrimes K | p.1 < B0 ∨ p.1 ∣ N } := by
    let B_max := max B0 N
    have hsub : { p : DegreeOnePrimes K | p.1 < B0 ∨ p.1 ∣ N } ⊆
        Subtype.val ⁻¹' (Set.Iic B_max) := by
      intro p hp
      rcases hp with h1 | h2
      · exact le_trans h1.le (le_max_left _ _)
      · exact le_trans (Nat.le_of_dvd hN h2) (le_max_right _ _)
    exact ((Set.finite_Iic B_max).preimage (Subtype.val_injective.injOn)).subset hsub
  let Bad : Finset (DegreeOnePrimes K) := hfin_bad.toFinset
  have hsum_P1 : Summable (fun p : DegreeOnePrimes K => (1 / (p.1 : ℝ))) := by
    refine summable_of_sum_le
      (c := max M 0 + ∑ p ∈ Bad, (1 / (p.1 : ℝ)))
      (fun _ => by positivity) fun F => ?_
    let Good := F.filter (fun q => q ∉ Bad)
    let S_good : Finset ℕ := Good.image Subtype.val
    have hGood_prop : ∀ p ∈ S_good, p.Prime ∧ B0 ≤ p ∧ ¬ (p ∣ N) ∧
        ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.absNorm = p := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hq_not_bad : q ∉ Bad := ((@Finset.mem_filter _ (fun q => q ∉ Bad) _ F q).mp hq).2
      have hq_not_set : ¬ (q.1 < B0 ∨ q.1 ∣ N) := fun hmem =>
        hq_not_bad ((Set.Finite.mem_toFinset hfin_bad).mpr hmem)
      push Not at hq_not_set
      exact ⟨q.2.1, hq_not_set.1, hq_not_set.2, q.2.2⟩
    have hGood_lt : ∑ p ∈ Good, (1 / (p.1 : ℝ)) < M := by
      have h1 := h_none S_good hGood_prop
      have hsum_eq : ∑ p ∈ Good, (1 / (p.1 : ℝ)) = ∑ p ∈ S_good, (1 / (p : ℝ)) := by
        refine Finset.sum_bij (fun q _ => q.1) (fun q hq => Finset.mem_image_of_mem _ hq)
          (fun x _ y _ h => Subtype.ext h)
          (fun p hp => by
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
            exact ⟨q, hq, rfl⟩)
          (fun _ _ => rfl)
      rw [hsum_eq]
      exact h1
    have hF_sub : F ⊆ Good ∪ Bad := by
      intro p hp
      by_cases h : p ∈ Bad
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ ((@Finset.mem_filter _ (fun q => q ∉ Bad) _ F p).mpr ⟨hp, h⟩)
    have hGood_disj : Disjoint Good Bad :=
      Finset.disjoint_left.mpr fun q hq hb =>
        ((@Finset.mem_filter _ (fun q => q ∉ Bad) _ F q).mp hq).2 hb
    calc ∑ p ∈ F, (1 / (p.1 : ℝ))
        ≤ ∑ p ∈ Good ∪ Bad, (1 / (p.1 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ => by positivity)
      _ = ∑ p ∈ Good, (1 / (p.1 : ℝ)) + ∑ p ∈ Bad, (1 / (p.1 : ℝ)) :=
          Finset.sum_union hGood_disj
      _ ≤ max M 0 + ∑ p ∈ Bad, (1 / (p.1 : ℝ)) := by
          gcongr
          exact le_trans hGood_lt.le (le_max_left _ _)
  exact not_summable_one_div_degreeOnePrimes K hsum_P1

/-! Section 3: Matrix determinant probability and uniform fiber lemma -/

lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, (1 - f i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hf1 i (Finset.mem_insert_of_mem hi))
    have h1 : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr ha1)
    have h_sum_nonneg : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    nlinarith

lemma det_zero_prob_bounds (p : ℕ) (hp : p.Prime) (r : ℕ) (hr : 0 < r) (hpr : 10 * r ≤ p) :
    let q_p : ℝ := (Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p) // A.det = 0 } : ℝ) /
      (p : ℝ) ^ (r * r)
    1 / (p : ℝ) ≤ q_p ∧ q_p ≤ 11 / (10 * (p : ℝ)) := by
  intro q_p
  haveI : Fact p.Prime := ⟨hp⟩
  let eGL : { A : Matrix (Fin r) (Fin r) (ZMod p) // A.det ≠ 0 } ≃
      Matrix.GeneralLinearGroup (Fin r) (ZMod p) :=
    { toFun := fun A => Matrix.GeneralLinearGroup.mkOfDetNeZero A.1 A.2
      invFun := fun M => ⟨M.1, M.det_ne_zero⟩
      left_inv := fun A => by ext; rfl
      right_inv := fun M => by ext; rfl }
  have hcard_gl : Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p) // A.det ≠ 0 } =
      ∏ i : Fin r, (p ^ r - p ^ (i : ℕ)) := by
    rw [Nat.card_congr eGL, Matrix.card_GL_field, ZMod.card]
  have hcard_tot : Nat.card (Matrix (Fin r) (Fin r) (ZMod p)) = p ^ (r * r) := by
    rw [Nat.card_eq_fintype_card]
    rw [show Fintype.card (Matrix (Fin r) (Fin r) (ZMod p)) =
      Fintype.card (Fin r → Fin r → ZMod p) from Fintype.card_congr (Equiv.refl _)]
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
  have hcard_split : Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p) // A.det = 0 } +
      Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p) // A.det ≠ 0 } = p ^ (r * r) := by
    rw [← hcard_tot, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hle : Fintype.card { A : Matrix (Fin r) (Fin r) (ZMod p) // A.det = 0 } ≤
        Fintype.card (Matrix (Fin r) (Fin r) (ZMod p)) := Fintype.card_subtype_le _
    have hcompl := Fintype.card_subtype_compl (fun A : Matrix (Fin r) (Fin r) (ZMod p) => A.det = 0)
    change Fintype.card { A : Matrix (Fin r) (Fin r) (ZMod p) // A.det = 0 } +
      Fintype.card { A : Matrix (Fin r) (Fin r) (ZMod p) // ¬ A.det = 0 } = _
    rw [hcompl]
    exact Nat.add_sub_cancel' hle
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hpr_pos : (0 : ℝ) < (p : ℝ) ^ (r * r) := pow_pos hp_pos _
  have h1_sub : 1 - q_p = (Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p) // A.det ≠ 0 } : ℝ) /
      (p : ℝ) ^ (r * r) := by
    have hsplit_r : (Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p) // A.det = 0 } : ℝ) +
        (Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p) // A.det ≠ 0 } : ℝ) = (p : ℝ) ^ (r * r) := by
      exact_mod_cast hcard_split
    dsimp [q_p]
    rw [one_sub_div hpr_pos.ne']
    congr 1
    linarith
  have hprod_eq : (Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p) // A.det ≠ 0 } : ℝ) /
      (p : ℝ) ^ (r * r) = ∏ i : Fin r, (1 - (1 : ℝ) / (p : ℝ) ^ (r - (i : ℕ))) := by
    rw [hcard_gl]
    push_cast
    have hpow_rr : (p : ℝ) ^ (r * r) = ∏ _i : Fin r, (p : ℝ) ^ r := by
      simp [Finset.prod_const, Fintype.card_fin, ← pow_mul]
    rw [hpow_rr, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi_le : (i : ℕ) ≤ r := le_of_lt i.2
    have hle_pow : p ^ (i : ℕ) ≤ p ^ r := Nat.pow_le_pow_right hp.pos hi_le
    rw [Nat.cast_sub hle_pow]
    push_cast
    rw [sub_div, div_self (pow_pos hp_pos r).ne', one_div]
    congr 1
    have hsub_add : (r - (i : ℕ)) + (i : ℕ) = r := Nat.sub_add_cancel hi_le
    rw [div_eq_iff (pow_pos hp_pos r).ne']
    have h1 : (p : ℝ) ^ r = (p : ℝ) ^ (r - (i : ℕ)) * (p : ℝ) ^ (i : ℕ) := by
      rw [← pow_add, hsub_add]
    rw [h1]
    field_simp [hp_pos.ne']
  rw [hprod_eq] at h1_sub
  let ilast : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hi_last : ilast ∈ Finset.univ := Finset.mem_univ _
  have h_last_eq : r - (ilast : ℕ) = 1 := by dsimp [ilast]; omega
  constructor
  · have h_le : ∏ i : Fin r, (1 - (1 : ℝ) / (p : ℝ) ^ (r - (i : ℕ))) ≤
        1 - (1 : ℝ) / (p : ℝ) := by
      have hsplit := Finset.mul_prod_erase Finset.univ
        (fun i : Fin r => 1 - (1 : ℝ) / (p : ℝ) ^ (r - (i : ℕ))) hi_last
      have h_rest : ∏ i ∈ Finset.univ.erase ilast,
          (1 - (1 : ℝ) / (p : ℝ) ^ (r - (i : ℕ))) ≤ 1 := by
        refine Finset.prod_le_one (fun i _ => ?_) (fun i _ => ?_)
        · have : (1 : ℝ) / (p : ℝ) ^ (r - (i : ℕ)) ≤ 1 := by
            rw [one_div]
            exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp.one_lt.le))
          linarith
        · have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ (r - (i : ℕ)) := by positivity
          linarith
      have h_fac_nonneg : 0 ≤ 1 - (1 : ℝ) / (p : ℝ) := by
        have : (1 : ℝ) / (p : ℝ) ≤ 1 := by
          rw [one_div]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
        linarith
      rw [← hsplit, h_last_eq, pow_one]
      calc (1 - 1 / (p : ℝ)) * _ ≤ (1 - 1 / (p : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left h_rest h_fac_nonneg
        _ = 1 - 1 / (p : ℝ) := mul_one _
    linarith
  · have h_ge := prod_one_sub_ge_one_sub_sum Finset.univ
      (fun i : Fin r => (1 : ℝ) / (p : ℝ) ^ (r - (i : ℕ)))
      (fun _ _ => by positivity)
      (fun i _ => by
        rw [one_div]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp.one_lt.le)))
    have hsum_le : ∑ i : Fin r, (1 : ℝ) / (p : ℝ) ^ (r - (i : ℕ)) ≤ 11 / (10 * (p : ℝ)) := by
      rw [← Finset.add_sum_erase Finset.univ _ hi_last]
      rw [h_last_eq, pow_one]
      have h_rest_each : ∀ i ∈ Finset.univ.erase ilast,
          (1 : ℝ) / (p : ℝ) ^ (r - (i : ℕ)) ≤ 1 / (p : ℝ) ^ 2 := by
        intro i hi
        have hne : i ≠ ilast := (Finset.mem_erase.mp hi).1
        have h2 : 2 ≤ r - (i : ℕ) := by
          have : (i : ℕ) < r := i.2
          have : (i : ℕ) ≠ r - 1 := fun h => hne (Fin.ext h)
          omega
        refine one_div_le_one_div_of_le (pow_pos hp_pos 2) ?_
        exact pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) h2
      have h_rest_sum : ∑ i ∈ Finset.univ.erase ilast,
          (1 : ℝ) / (p : ℝ) ^ (r - (i : ℕ)) ≤ (r - 1 : ℝ) / (p : ℝ) ^ 2 := by
        calc ∑ i ∈ Finset.univ.erase ilast,
              (1 : ℝ) / (p : ℝ) ^ (r - (i : ℕ))
            ≤ ∑ _i ∈ Finset.univ.erase ilast,
                (1 : ℝ) / (p : ℝ) ^ 2 := Finset.sum_le_sum h_rest_each
          _ = ((Finset.univ.erase ilast).card : ℝ) *
                (1 / (p : ℝ) ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = (r - 1 : ℝ) / (p : ℝ) ^ 2 := by
              rw [Finset.card_erase_of_mem hi_last, Finset.card_fin, Nat.cast_sub hr,
                Nat.cast_one, mul_one_div]
      have hpr_r : (10 : ℝ) * (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr
      have hrp : (r - 1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (10 * (p : ℝ)) := by
        rw [div_le_div_iff₀ (pow_pos hp_pos 2) (by positivity)]
        nlinarith
      linarith [show (1 : ℝ) / (p : ℝ) + 1 / (10 * (p : ℝ)) = 11 / (10 * (p : ℝ)) by ring]
    linarith

lemma addMonoidHom_surjective_fiber_card {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Finite V] [Finite W] (f : V →+ W) (hf : Function.Surjective f) (w : W) :
    Nat.card { v : V // f v = w } = Nat.card f.ker := by
  classical
  obtain ⟨v0, hv0⟩ := hf w
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨v, hv⟩ => ⟨v - v0, by simp [AddMonoidHom.mem_ker, hv, hv0]⟩
      invFun := fun ⟨u, hu⟩ => ⟨u + v0, by
        rw [AddMonoidHom.mem_ker] at hu
        simp [hu, hv0]⟩
      left_inv := fun ⟨v, _⟩ => by ext; simp
      right_inv := fun ⟨u, _⟩ => by ext; simp }

lemma addMonoidHom_surjective_card_mul_ker {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Finite V] [Finite W] (f : V →+ W) (hf : Function.Surjective f) :
    Nat.card W * Nat.card f.ker = Nat.card V := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite W
  letI := Fintype.ofFinite f.ker
  have h1 : Fintype.card V = ∑ w : W, Nat.card { v : V // f v = w } := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h1]
  simp_rw [addMonoidHom_surjective_fiber_card f hf, Nat.card_eq_fintype_card]
  simp [Finset.sum_const, nsmul_eq_mul]

lemma uniform_fiber_det_zero_card {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (p : ℕ) (hp : p.Prime) [Fact p.Prime] (r : ℕ)
    (hpm : ¬ p ∣ Fintype.card G)
    (ψ : MonoidAlgebra (ZMod p) G →+* Matrix (Fin r) (Fin r) (ZMod p))
    (hψ_surj : Function.Surjective ψ)
    (hψ_sum : ψ (∑ g : G, MonoidAlgebra.single g (1 : ZMod p)) = 0)
    (d : ZMod p) :
    Nat.card { v : ({g : G // g ≠ 1} → ZMod p) //
      (ψ (MonoidAlgebra.single 1 (d - ∑ g, v g) +
        ∑ g : {g : G // g ≠ 1}, MonoidAlgebra.single g.1 (v g))).det = 0 } *
      Nat.card (Matrix (Fin r) (Fin r) (ZMod p)) =
    Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p) // A.det = 0 } *
      Nat.card ({g : G // g ≠ 1} → ZMod p) := by
  classical
  let eval_g : ({g : G // g ≠ 1} → ZMod p) → MonoidAlgebra (ZMod p) G :=
    fun v => MonoidAlgebra.single 1 (d - ∑ g, v g) +
      ∑ g : {g : G // g ≠ 1}, MonoidAlgebra.single g.1 (v g)
  change Nat.card { v : ({g : G // g ≠ 1} → ZMod p) // (ψ (eval_g v)).det = 0 } *
      Nat.card (Matrix (Fin r) (Fin r) (ZMod p)) =
    Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p) // A.det = 0 } *
      Nat.card ({g : G // g ≠ 1} → ZMod p)
  let L : ({g : G // g ≠ 1} → ZMod p) →+ MonoidAlgebra (ZMod p) G :=
    { toFun := fun v => MonoidAlgebra.single 1 (- ∑ g, v g) +
        ∑ g : {g : G // g ≠ 1}, MonoidAlgebra.single g.1 (v g)
      map_zero' := by simp
      map_add' := fun u v => by
        simp only [Pi.add_apply, Finset.sum_add_distrib, neg_add,
          MonoidAlgebra.single_add]
        abel }
  let f : ({g : G // g ≠ 1} → ZMod p) →+ Matrix (Fin r) (Fin r) (ZMod p) :=
    ψ.toAddMonoidHom.comp L
  have h_eval_eq : ∀ v, ψ (eval_g v) = ψ (MonoidAlgebra.single 1 d) + f v := by
    intro v
    have h1 : eval_g v = MonoidAlgebra.single 1 d + L v := by
      dsimp only [eval_g, L, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [sub_eq_add_neg, MonoidAlgebra.single_add]
      abel
    rw [h1, map_add]
    rfl
  have hf_surj : Function.Surjective f := by
    intro M
    obtain ⟨z, hz⟩ := hψ_surj M
    have hm_ne : (Fintype.card G : ZMod p) ≠ 0 := by
      intro h0
      exact hpm ((ZMod.natCast_eq_zero_iff (Fintype.card G) p).mp h0)
    let c : ZMod p := (∑ g : G, z.coeff g) * (Fintype.card G : ZMod p)⁻¹
    let s : MonoidAlgebra (ZMod p) G := ∑ g : G, MonoidAlgebra.single g (1 : ZMod p)
    let z' : MonoidAlgebra (ZMod p) G := z - c • s
    have hψ_z' : ψ z' = M := by
      have hsc : c • s = MonoidAlgebra.single 1 c * s := by
        simp only [s, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp [MonoidAlgebra.smul_single']
      rw [show z' = z - MonoidAlgebra.single 1 c * s by rw [← hsc], map_sub, map_mul,
        hψ_sum, mul_zero, sub_zero, hz]
    have hsum_z' : ∑ g : G, z'.coeff g = 0 := by
      have hsum_s : ∑ g : G, s.coeff g = (Fintype.card G : ZMod p) := by
        have : ∀ g : G, s.coeff g = 1 := fun g => by
          simp [s, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
        simp [this]
      simp only [z', MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_smul_apply,
        smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_s, c, mul_assoc,
        inv_mul_cancel₀ hm_ne, mul_one, sub_self]
    have hz'_eq : z' = L (fun g => z'.coeff g.1) := by
      have h1 : z' = MonoidAlgebra.single 1 (z'.coeff 1) +
          ∑ g : {g : G // g ≠ 1}, MonoidAlgebra.single g.1 (z'.coeff g.1) := by
        ext x
        simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
          Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]
        by_cases hx : x = 1
        · subst hx
          rw [Finset.sum_eq_zero]
          · simp
          · intro g _; simp [g.2, Ne.symm g.2]
        · rw [if_neg (Ne.symm hx), zero_add]
          rw [Finset.sum_eq_single (⟨x, hx⟩ : {g : G // g ≠ 1})]
          · simp
          · intro g _ hne
            exact if_neg (fun h => hne (Subtype.ext h))
          · intro h; exact absurd (Finset.mem_univ _) h
      have hc1 : z'.coeff 1 = - ∑ g : {g : G // g ≠ 1}, z'.coeff g.1 := by
        have hsum_split : (∑ g : G, z'.coeff g) =
            z'.coeff 1 + ∑ g : {g : G // g ≠ 1}, z'.coeff g.1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : G))]
          congr 1
          refine Finset.sum_bij (fun g hg => ⟨g, (Finset.mem_erase.mp hg).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
            (fun g _ => ⟨g.1, Finset.mem_erase.mpr ⟨g.2, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hsum_split] at hsum_z'
        exact eq_neg_of_add_eq_zero_left hsum_z'
      conv_lhs => rw [h1, hc1]
      rfl
    refine ⟨fun g => z'.coeff g.1, ?_⟩
    change ψ (L (fun g => z'.coeff g.1)) = M
    rw [← hz'_eq, hψ_z']
  let A0 := ψ (MonoidAlgebra.single 1 d)
  letI : Fintype f.ker := Fintype.ofFinite f.ker
  have hcard_lhs : Nat.card { v // (ψ (eval_g v)).det = 0 } =
      Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p) // A.det = 0 } *
        Nat.card f.ker := by
    have heqv : { v // (ψ (eval_g v)).det = 0 } ≃
        Σ A : { A : Matrix (Fin r) (Fin r) (ZMod p) // A.det = 0 },
          { v // f v = A.1 - A0 } :=
      { toFun := fun ⟨v, hv⟩ => ⟨⟨ψ (eval_g v), hv⟩, ⟨v, by dsimp only [A0]; rw [h_eval_eq v]; abel⟩⟩
        invFun := fun ⟨A, ⟨v, hv⟩⟩ => ⟨v, by
          have h1 : ψ (eval_g v) = A.1 := by rw [h_eval_eq v, hv]; abel
          rw [h1]; exact A.2⟩
        left_inv := fun ⟨v, _⟩ => rfl
        right_inv := fun ⟨A, ⟨v, hv⟩⟩ => by
          ext1
          · ext1; dsimp only; rw [h_eval_eq v, hv]; abel
          · rfl }
    rw [Nat.card_congr heqv, Nat.card_sigma]
    simp_rw [addMonoidHom_surjective_fiber_card f hf_surj]
    simp [Finset.sum_const]
  rw [hcard_lhs, mul_assoc, mul_comm (Nat.card f.ker), addMonoidHom_surjective_card_mul_ker f hf_surj]

/-! Section 4: Combinatorics of grade, divisors, Q-cubes, and Chebyshev bounds -/

lemma grade_conv {G : Type} [Group G] [Fintype G] (b c : G → ℕ) :
    OMA.S_arxiv_1808_02331_c2.grade (fun x => ∑ y, b y * c (y⁻¹ * x)) =
      OMA.S_arxiv_1808_02331_c2.grade b * OMA.S_arxiv_1808_02331_c2.grade c := by
  unfold OMA.S_arxiv_1808_02331_c2.grade
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft y⁻¹) c

lemma card_fin_sum_eq (n : ℕ) :
    ∀ k : ℕ, Nat.card { f : Fin (k + 1) → ℕ // ∑ i, f i = n } = Nat.choose (n + k) k := by
  intro k
  induction k generalizing n with
  | zero =>
    have heqv : { f : Fin 1 → ℕ // ∑ i, f i = n } ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨fun _ => n, by simp⟩
        left_inv := fun ⟨f, hf⟩ => by
          ext i
          rw [Fin.eq_zero i]
          simpa using hf.symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heqv]
    simp
  | succ k ih =>
    have heqv : { f : Fin (k + 2) → ℕ // ∑ i, f i = n } ≃
        Σ j : Fin (n + 1), { g : Fin (k + 1) → ℕ // ∑ i, g i = n - j.1 } :=
      { toFun := fun ⟨f, hf⟩ =>
          ⟨⟨f 0, by
            have h0 : f 0 ≤ ∑ i, f i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
            omega⟩,
           ⟨fun i => f i.succ, by
            have hsplit : ∑ i : Fin (k + 2), f i = f 0 + ∑ i : Fin (k + 1), f i.succ :=
              Fin.sum_univ_succ f
            exact Nat.eq_sub_of_add_eq' (hsplit.symm.trans hf)⟩⟩
        invFun := fun ⟨j, ⟨g, hg⟩⟩ =>
          ⟨Fin.cons j.1 g, by
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have hj : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
            omega⟩
        left_inv := fun ⟨f, _⟩ => by
          ext i
          refine Fin.cases ?_ (fun i => ?_) i <;> simp
        right_inv := fun ⟨j, ⟨g, _⟩⟩ => by
          ext <;> simp }
    haveI : ∀ j : Fin (n + 1), Finite { g : Fin (k + 1) → ℕ // ∑ i, g i = n - j.1 } := by
      intro j
      refine Finite.of_injective (fun g => fun i : Fin (k + 1) => (⟨g.1 i, by
        have h1 : g.1 i ≤ ∑ x, g.1 x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h2 := g.2
        omega⟩ : Fin (n + 1))) (fun g1 g2 h => by
          ext1; ext i; exact congr_arg Fin.val (congr_fun h i))
    rw [Nat.card_congr heqv, Nat.card_sigma]
    simp_rw [ih]
    rw [Fin.sum_univ_eq_sum_range (fun j => Nat.choose (n - j + k) k) (n + 1)]
    have hrev := Finset.sum_range_reflect (fun j => Nat.choose (j + k) k) (n + 1)
    have hcong : ∑ j ∈ Finset.range (n + 1), Nat.choose (n - j + k) k =
        ∑ j ∈ Finset.range (n + 1), Nat.choose (j + k) k := by
      rw [← hrev]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have : n + 1 - 1 - j = n - j := by omega
      rw [this]
    rw [hcong]
    simpa [Nat.add_assoc] using Nat.sum_range_add_choose n k

lemma card_grade_eq_choose (G : Type) [Fintype G] [Nonempty G] (n : ℕ) :
    Nat.card { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = n } =
      Nat.choose (n + Fintype.card G - 1) (Fintype.card G - 1) := by
  let m := Fintype.card G
  have hm : 0 < m := Fintype.card_pos
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  let eG : G ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hk
  have heqv : { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = n } ≃
      { f : Fin (k + 1) → ℕ // ∑ i, f i = n } :=
    { toFun := fun ⟨a, ha⟩ => ⟨fun i => a (eG.symm i), by
        unfold OMA.S_arxiv_1808_02331_c2.grade at ha
        exact (Equiv.sum_comp eG.symm a).trans ha⟩
      invFun := fun ⟨f, hf⟩ => ⟨fun g => f (eG g), by
        unfold OMA.S_arxiv_1808_02331_c2.grade
        exact (Equiv.sum_comp eG f).trans hf⟩
      left_inv := fun ⟨a, _⟩ => by ext g; simp
      right_inv := fun ⟨f, _⟩ => by ext i; simp }
  rw [Nat.card_congr heqv, card_fin_sum_eq]
  have hsub : Fintype.card G - 1 = k := by omega
  have hsub2 : n + k = n + Fintype.card G - 1 := by omega
  rw [hsub, hsub2]

lemma choose_prod_le (r d e : ℕ) (hr : 1 ≤ r) (hd : 10 * (r + 1) ^ 2 ≤ d)
    (he : 10 * (r + 1) ^ 2 ≤ e) :
    Nat.choose (d + r) r * Nat.choose (e + r) r ≤ 3 * Nat.choose (d * e + r) r := by
  have hdesc_d : Nat.factorial r * Nat.choose (d + r) r = (d + r).descFactorial r :=
    (Nat.descFactorial_eq_factorial_mul_choose (d + r) r).symm
  have hdesc_e : Nat.factorial r * Nat.choose (e + r) r = (e + r).descFactorial r :=
    (Nat.descFactorial_eq_factorial_mul_choose (e + r) r).symm
  have hdesc_n : Nat.factorial r * Nat.choose (d * e + r) r = (d * e + r).descFactorial r :=
    (Nat.descFactorial_eq_factorial_mul_choose (d * e + r) r).symm
  have hdesc_prod : ∀ x : ℕ, (x + r).descFactorial r = ∏ i ∈ Finset.range r, (x + r - i) :=
    fun x => Nat.descFactorial_eq_prod_range (x + r) r
  have hstep : ∀ i ∈ Finset.range r,
      (4 * r) * ((d + r - i) * (e + r - i)) ≤ (4 * r + 1) * (d * e + r - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    set t := r - i
    have ht1 : 1 ≤ t := by omega
    have htr : t ≤ r := by omega
    have h1 : d + r - i = d + t := by omega
    have h2 : e + r - i = e + t := by omega
    have h3 : d * e + r - i = d * e + t := by omega
    rw [h1, h2, h3]
    have hd_ge : 10 * r * r ≤ d := by nlinarith only [hd]
    have he_ge : 10 * r * r ≤ e := by nlinarith only [he]
    have htd : 4 * r * t * d ≤ 4 * r * r * d := by gcongr
    have hte : 4 * r * t * e ≤ 4 * r * r * e := by gcongr
    have hde1 : 10 * (4 * r * r * d) ≤ 4 * (d * e) := by
      have : (10 * r * r) * (4 * d) ≤ e * (4 * d) := Nat.mul_le_mul_right (4 * d) he_ge
      linarith only [this]
    have hde2 : 10 * (4 * r * r * e) ≤ 4 * (d * e) := by
      have : (10 * r * r) * (4 * e) ≤ d * (4 * e) := Nat.mul_le_mul_right (4 * e) hd_ge
      linarith only [this]
    have ht2 : 4 * r * (t * t) ≤ 4 * r * (r * r) := by gcongr
    have hde3 : 10 * (4 * r * (r * r)) ≤ 2 * (d * e) := by
      have h1 : 10 * r * r * (10 * r * r) ≤ d * e := Nat.mul_le_mul hd_ge he_ge
      have h2 : r * r * r ≤ r * r * r * r := by
        have := Nat.mul_le_mul_left (r * r * r) hr
        simpa [mul_assoc] using this
      nlinarith only [h1, h2]
    have h_diff : 4 * r * t * (d + e) + 4 * r * (t * t) ≤ d * e := by
      have hsum1 : 10 * (4 * r * t * d + 4 * r * t * e + 4 * r * (t * t)) ≤ 10 * (d * e) := by
        linarith only [htd, hte, ht2, hde1, hde2, hde3]
      have hsum2 : 10 * (4 * r * t * (d + e) + 4 * r * (t * t)) ≤ 10 * (d * e) :=
        calc 10 * (4 * r * t * (d + e) + 4 * r * (t * t))
            = 10 * (4 * r * t * d + 4 * r * t * e + 4 * r * (t * t)) := by ring
          _ ≤ 10 * (d * e) := hsum1
      omega
    calc (4 * r) * ((d + t) * (e + t))
        = (4 * r) * (d * e) + (4 * r * t * (d + e) + 4 * r * (t * t)) := by ring
      _ ≤ (4 * r) * (d * e) + d * e := by linarith only [h_diff]
      _ ≤ (4 * r + 1) * (d * e + t) := by
          have : 0 ≤ (4 * r + 1) * t := Nat.zero_le _
          nlinarith only [this]
  have hprod_ineq : (4 * r) ^ r * ((d + r).descFactorial r * (e + r).descFactorial r) ≤
      (4 * r + 1) ^ r * (d * e + r).descFactorial r := by
    rw [hdesc_prod d, hdesc_prod e, hdesc_prod (d * e), ← Finset.prod_mul_distrib]
    have hpow1 : (4 * r) ^ r = ∏ _i ∈ Finset.range r, (4 * r) := by simp
    have hpow2 : (4 * r + 1) ^ r = ∏ _i ∈ Finset.range r, (4 * r + 1) := by simp
    rw [hpow1, hpow2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' hstep
  have hpow_real : ((4 * r + 1 : ℝ) ^ r) ≤ 3 * ((4 * r : ℝ) ^ r) := by
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    have h4r_pos : (0 : ℝ) < 4 * (r : ℝ) := by positivity
    have h1 : (4 * (r : ℝ) + 1) / (4 * (r : ℝ)) = 1 + 1 / (4 * (r : ℝ)) := by
      field_simp [hr_pos.ne']
    have h2 : ((4 * (r : ℝ) + 1) / (4 * (r : ℝ))) ^ r ≤ Real.exp ((r : ℝ) * (1 / (4 * (r : ℝ)))) := by
      calc ((4 * (r : ℝ) + 1) / (4 * (r : ℝ))) ^ r
          = (1 + 1 / (4 * (r : ℝ))) ^ r := by rw [h1]
        _ ≤ (Real.exp (1 / (4 * (r : ℝ)))) ^ r := by
            gcongr
            rw [add_comm 1 _]
            exact Real.add_one_le_exp _
        _ = Real.exp ((r : ℝ) * (1 / (4 * (r : ℝ)))) := by rw [← Real.exp_nat_mul]
    have h3 : (r : ℝ) * (1 / (4 * (r : ℝ))) ≤ 1 := by
      rw [mul_one_div, div_le_one h4r_pos]
      linarith
    have h4 : Real.exp ((r : ℝ) * (1 / (4 * (r : ℝ)))) < 3 :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr h3) (lt_trans Real.exp_one_lt_d9 (by norm_num))
    rw [div_pow, div_le_iff₀ (pow_pos h4r_pos r)] at h2
    exact le_trans h2 (mul_le_mul_of_nonneg_right h4.le (pow_nonneg h4r_pos.le r))
  have hpow_nat : (4 * r + 1) ^ r ≤ 3 * (4 * r) ^ r := by exact_mod_cast hpow_real
  have h_final : (4 * r) ^ r * (Nat.factorial r * (Nat.choose (d + r) r * Nat.choose (e + r) r)) ≤
      (4 * r) ^ r * (3 * Nat.factorial r * Nat.choose (d * e + r) r) := by
    have h_lhs : (4 * r) ^ r * (Nat.factorial r * (Nat.factorial r *
        (Nat.choose (d + r) r * Nat.choose (e + r) r))) ≤
        (4 * r + 1) ^ r * (Nat.factorial r * Nat.choose (d * e + r) r) := by
      have : Nat.factorial r * (Nat.factorial r * (Nat.choose (d + r) r * Nat.choose (e + r) r)) =
          (Nat.factorial r * Nat.choose (d + r) r) * (Nat.factorial r * Nat.choose (e + r) r) := by
        ring
      rw [this, hdesc_d, hdesc_e, hdesc_n]
      exact hprod_ineq
    have h_fac_le : Nat.choose (d + r) r * Nat.choose (e + r) r ≤
        Nat.factorial r * (Nat.choose (d + r) r * Nat.choose (e + r) r) :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
    have h_le1 : (4 * r) ^ r * (Nat.factorial r * (Nat.choose (d + r) r * Nat.choose (e + r) r)) ≤
        (4 * r) ^ r * (Nat.factorial r * (Nat.factorial r *
          (Nat.choose (d + r) r * Nat.choose (e + r) r))) := by
      gcongr
    have h_le2 : (4 * r + 1) ^ r * (Nat.factorial r * Nat.choose (d * e + r) r) ≤
        3 * (4 * r) ^ r * (Nat.factorial r * Nat.choose (d * e + r) r) := by
      gcongr
    linarith [show 3 * (4 * r) ^ r * (Nat.factorial r * Nat.choose (d * e + r) r) =
      (4 * r) ^ r * (3 * Nat.factorial r * Nat.choose (d * e + r) r) by ring]
  have h4r_pos : 0 < (4 * r) ^ r := pow_pos (by omega) r
  have hfac_pos : 0 < Nat.factorial r := Nat.factorial_pos r
  have h1 := Nat.le_of_mul_le_mul_left h_final h4r_pos
  have h2 : Nat.factorial r * (Nat.choose (d + r) r * Nat.choose (e + r) r) ≤
      Nat.factorial r * (3 * Nat.choose (d * e + r) r) := by
    linarith
  exact Nat.le_of_mul_le_mul_left h2 hfac_pos

lemma card_divisors_le_two_pow {n : ℕ} (hn : 2 ≤ n) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  classical
  let f : ℕ → Multiset ℕ := fun d => (d.primeFactorsList : Multiset ℕ)
  have h_inj : Set.InjOn f n.divisors := by
    intro d1 hd1 d2 hd2 heq
    have hd1_pos : d1 ≠ 0 := by
      intro h0; subst h0; simp at hd1
    have hd2_pos : d2 ≠ 0 := by
      intro h0; subst h0; simp at hd2
    have h1 : d1 = (f d1).prod := by simp [f, Nat.prod_primeFactorsList hd1_pos]
    have h2 : d2 = (f d2).prod := by simp [f, Nat.prod_primeFactorsList hd2_pos]
    rw [h1, h2, heq]
  have h_sub : n.divisors.image f ⊆ ((n.primeFactorsList : Multiset ℕ).powerset).toFinset := by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
    rw [Multiset.mem_toFinset, Multiset.mem_powerset]
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hn0 : n ≠ 0 := by omega
    exact Multiset.coe_le.mpr (Nat.primeFactorsList_sublist_of_dvd hd_dvd hn0).subperm
  calc n.divisors.card = (n.divisors.image f).card := (Finset.card_image_of_injOn h_inj).symm
    _ ≤ ((n.primeFactorsList : Multiset ℕ).powerset).toFinset.card := Finset.card_le_card h_sub
    _ ≤ ((n.primeFactorsList : Multiset ℕ).powerset).card := Multiset.toFinset_card_le _
    _ = 2 ^ n.primeFactorsList.length := by
        rw [Multiset.card_powerset, Multiset.coe_card]

lemma card_grade_boundary_le (G : Type) [Group G] [Fintype G] [Nontrivial G] (d T : ℕ) :
    (Nat.card { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ a 1 < T } : ℝ) ≤
      (T : ℝ) * ((Fintype.card G : ℝ) - 1) / ((d : ℝ) + (Fintype.card G : ℝ) - 1) *
        (Nat.card { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d } : ℝ) := by
  classical
  let m := Fintype.card G
  have hm2 : 2 ≤ m := Fintype.one_lt_card
  obtain ⟨r, hr⟩ : ∃ r, m = r + 2 := ⟨m - 2, (Nat.sub_add_cancel hm2).symm⟩
  let G' := { g : G // g ≠ 1 }
  have hG'_card : Fintype.card G' = r + 1 := by
    have : Fintype.card G' = m - 1 := Fintype.card_subtype_compl (fun g : G => g = 1)
    omega
  let eG' : G' ≃ Fin (r + 1) := Fintype.equivFinOfCardEq hG'_card
  let toSigma : { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ a 1 < T } →
      Σ j : Fin T, { f : Fin (r + 1) → ℕ // ∑ i, f i = d - j.1 } :=
    fun a => ⟨⟨a.1 1, a.2.2⟩, ⟨fun i => a.1 (eG'.symm i).1, by
      have h1 : (∑ g : G, a.1 g) = a.1 1 + ∑ g : G', a.1 g.1 := by
        rw [← Finset.add_sum_erase Finset.univ a.1 (Finset.mem_univ (1 : G))]
        congr 1
        refine Finset.sum_bij (fun g hg => ⟨g, (Finset.mem_erase.mp hg).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun g _ => ⟨g.1, Finset.mem_erase.mpr ⟨g.2, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      have h2 : ∑ i : Fin (r + 1), a.1 (eG'.symm i).1 = ∑ g : G', a.1 g.1 :=
        Equiv.sum_comp eG'.symm (fun g : G' => a.1 g.1)
      have h3 : ∑ g : G, a.1 g = d := a.2.1
      exact Nat.eq_sub_of_add_eq' (by rw [h2, ← h1]; exact h3)⟩⟩
  have hinj : Function.Injective toSigma := by
    intro a1 a2 heq
    ext1
    ext g
    have h1 : a1.1 1 = a2.1 1 := congr_arg (fun s => s.1.1) heq
    by_cases hg : g = 1
    · subst hg; exact h1
    · have h_sigma : ∀ {j1 j2 : Fin T} {f1 : { f : Fin (r + 1) → ℕ // ∑ i, f i = d - j1.1 }}
          {f2 : { f : Fin (r + 1) → ℕ // ∑ i, f i = d - j2.1 }},
          (⟨j1, f1⟩ : Σ j : Fin T, { f : Fin (r + 1) → ℕ // ∑ i, f i = d - j.1 }) = ⟨j2, f2⟩ →
          ∀ i, f1.1 i = f2.1 i := by
        rintro j1 j2 f1 f2 h i
        cases h
        rfl
      have := h_sigma heq (eG' ⟨g, hg⟩)
      simpa [toSigma] using this
  haveI hfin_sig : ∀ j : Fin T, Finite { f : Fin (r + 1) → ℕ // ∑ i, f i = d - j.1 } := by
    intro j
    refine Finite.of_injective (fun f => fun i : Fin (r + 1) => (⟨f.1 i, by
      have h1 : f.1 i ≤ ∑ x, f.1 x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 := f.2
      omega⟩ : Fin (d + 1))) (fun f1 f2 h => by
        ext1; ext i; exact congr_arg Fin.val (congr_fun h i))
  haveI : Finite { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ a 1 < T } :=
    Finite.of_injective toSigma hinj
  have hcard_le : Nat.card { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ a 1 < T } ≤
      T * Nat.choose (d + r) r := by
    calc Nat.card { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ a 1 < T }
        ≤ Nat.card (Σ j : Fin T, { f : Fin (r + 1) → ℕ // ∑ i, f i = d - j.1 }) :=
          Nat.card_le_card_of_injective toSigma hinj
      _ = ∑ j : Fin T, Nat.card { f : Fin (r + 1) → ℕ // ∑ i, f i = d - j.1 } :=
          @Nat.card_sigma _ _ _ hfin_sig
      _ = ∑ j : Fin T, Nat.choose (d - j.1 + r) r := by
          simp_rw [card_fin_sum_eq]
      _ ≤ ∑ _j : Fin T, Nat.choose (d + r) r := by
          refine Finset.sum_le_sum fun j _ => Nat.choose_le_choose r (by omega)
      _ = T * Nat.choose (d + r) r := by simp [Finset.sum_const, nsmul_eq_mul]
  have hchoose_eq : (d + r + 1) * Nat.choose (d + r) r =
      Nat.choose (d + r + 1) (r + 1) * (r + 1) :=
    Nat.add_one_mul_choose_eq (d + r) r
  have hcard_tot : Nat.card { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d } =
      Nat.choose (d + r + 1) (r + 1) := by
    rw [card_grade_eq_choose]
    have h1 : Fintype.card G - 1 = r + 1 := by omega
    have h2 : d + Fintype.card G - 1 = d + r + 1 := by omega
    rw [h1, h2]
  rw [hcard_tot]
  have hdenom_pos : (0 : ℝ) < (d : ℝ) + (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) + (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + m)
    linarith
  have h_real_id : ((d + r + 1 : ℕ) : ℝ) * (Nat.choose (d + r) r : ℝ) =
      (Nat.choose (d + r + 1) (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
    exact_mod_cast hchoose_eq
  have hm1_eq : (m : ℝ) - 1 = ((r + 1 : ℕ) : ℝ) := by
    have : (m : ℝ) = (r + 2 : ℕ) := by exact_mod_cast hr
    push_cast [this]; ring
  have hdm1_eq : (d : ℝ) + (m : ℝ) - 1 = ((d + r + 1 : ℕ) : ℝ) := by
    have : (m : ℝ) = (r + 2 : ℕ) := by exact_mod_cast hr
    push_cast [this]; ring
  have h_le_real : (Nat.card { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ a 1 < T } : ℝ) ≤
      (T : ℝ) * (Nat.choose (d + r) r : ℝ) := by exact_mod_cast hcard_le
  rw [div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
  change _ ≤ (T : ℝ) * ((m : ℝ) - 1) * (Nat.choose (d + r + 1) (r + 1) : ℝ)
  rw [hm1_eq, hdm1_eq]
  nlinarith only [h_real_id, h_le_real]

lemma modAlg_conv {G : Type} [Group G] [Fintype G] (p : ℕ) (b c : G → ℕ) :
    (∑ g : G, MonoidAlgebra.single g ((∑ y, b y * c (y⁻¹ * g) : ℕ) : ZMod p)) =
      (∑ y : G, MonoidAlgebra.single y (b y : ZMod p)) *
      (∑ z : G, MonoidAlgebra.single z (c z : ZMod p)) := by
  classical
  ext x
  simp only [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.finset_sum_apply,
    Finsupp.single_apply]
  rw [Finset.sum_eq_single x]
  · rw [if_pos rfl, Nat.cast_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (y⁻¹ * x)]
    · simp
    · intro z _ hz
      have hne : y * z ≠ x := fun h => hz (by rw [← h, inv_mul_cancel_left])
      simp [hne, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro g _ hg; simp [hg, hg.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pi_indicator_upper_markov {S Ω : Type} [Fintype S] [DecidableEq S] [Fintype Ω]
    (V : S → Type) [∀ p, Fintype (V p)]
    (eΩ : Ω ≃ Π p : S, V p)
    (ind : Π p : S, V p → ℝ) (prob : S → ℝ) (μ : ℝ)
    (hind01 : ∀ p v, ind p v = 0 ∨ ind p v = 1)
    (hprob_ge : ∀ p, 0 ≤ prob p)
    (hμ_eq : μ = ∑ p : S, prob p)
    (hμ_pos : 0 < μ)
    (hsum : ∀ p, ∑ v : V p, ind p v = prob p * (Fintype.card (V p) : ℝ)) :
    (Nat.card { ω : Ω // 7 / 5 * μ ≤ ∑ p : S, ind p (eΩ ω p) } : ℝ) ≤
      25 / (4 * μ) * (Fintype.card Ω : ℝ) := by
  classical
  let X_sum : Ω → ℝ := fun ω => ∑ p : S, ind p (eΩ ω p)
  have hΩ_card_eq : (Fintype.card Ω : ℝ) = ∏ p : S, (Fintype.card (V p) : ℝ) := by
    rw [Fintype.card_congr eΩ, Fintype.card_pi]
    push_cast
    rfl
  have h_single : ∀ p : S, ∑ ω : Ω, ind p (eΩ ω p) = prob p * (Fintype.card Ω : ℝ) := by
    intro p
    rw [Fintype.sum_equiv eΩ _ (fun f => ind p (f p)) (fun _ => rfl)]
    let F : Π q : S, V q → ℝ := fun q v => if hqp : q = p then ind p (hqp ▸ v) else 1
    have h_prod : (∑ f : Π q : S, V q, ind p (f p)) = ∏ q : S, ∑ v : V q, F q v := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_eq_single p]
      · simp [F]
      · intro q _ hqp; simp [F, hqp]
      · intro hp; exact absurd (Finset.mem_univ _) hp
    rw [h_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
    have hp_sum : ∑ v : V p, F p v = prob p * (Fintype.card (V p) : ℝ) := by
      have hFp : ∀ v : V p, F p v = ind p v := fun v => by simp [F]
      simp_rw [hFp]
      exact hsum p
    have h_rest : ∏ q ∈ Finset.univ.erase p, ∑ v : V q, F q v =
        ∏ q ∈ Finset.univ.erase p, (Fintype.card (V q) : ℝ) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      simp [F, hqp, Finset.sum_const, nsmul_eq_mul]
    rw [hp_sum, h_rest, mul_assoc, hΩ_card_eq, ← Finset.mul_prod_erase Finset.univ
      (fun q : S => (Fintype.card (V q) : ℝ)) (Finset.mem_univ p)]
  have h_pair : ∀ p1 p2 : S, p1 ≠ p2 →
      ∑ ω : Ω, ind p1 (eΩ ω p1) * ind p2 (eΩ ω p2) =
        prob p1 * prob p2 * (Fintype.card Ω : ℝ) := by
    intro p1 p2 hp12
    rw [Fintype.sum_equiv eΩ _ (fun f => ind p1 (f p1) * ind p2 (f p2)) (fun _ => rfl)]
    let F : Π q : S, V q → ℝ := fun q v =>
      if h1 : q = p1 then ind p1 (h1 ▸ v) else if h2 : q = p2 then ind p2 (h2 ▸ v) else 1
    have h_prod : (∑ f : Π q : S, V q, ind p1 (f p1) * ind p2 (f p2)) =
        ∏ q : S, ∑ v : V q, F q v := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hmul : (∏ q : S, F q (f q)) = F p1 (f p1) * F p2 (f p2) *
          ∏ q ∈ (Finset.univ.erase p1).erase p2, F q (f q) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun q => F q (f q)) (Finset.mem_univ p1)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase p1) (fun q => F q (f q))
          (Finset.mem_erase.mpr ⟨hp12.symm, Finset.mem_univ p2⟩)]
        ring
      rw [hmul]
      have hFp1 : F p1 (f p1) = ind p1 (f p1) := by simp [F]
      have hFp2 : F p2 (f p2) = ind p2 (f p2) := by simp [F, hp12.symm]
      have hFrest : ∏ q ∈ (Finset.univ.erase p1).erase p2, F q (f q) = 1 := by
        refine Finset.prod_eq_one fun q hq => ?_
        have hq2 := (Finset.mem_erase.mp hq).1
        have hq1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
        simp [F, hq1, hq2]
      rw [hFp1, hFp2, hFrest, mul_one]
    rw [h_prod]
    have h_rhs_prod : (∏ q : S, ∑ v : V q, F q v) =
        (∑ v1 : V p1, F p1 v1) * (∑ v2 : V p2, F p2 v2) *
          ∏ q ∈ (Finset.univ.erase p1).erase p2, ∑ v : V q, F q v := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p1)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase p1) _
        (Finset.mem_erase.mpr ⟨hp12.symm, Finset.mem_univ p2⟩)]
      ring
    rw [h_rhs_prod]
    have hs1 : ∑ v1 : V p1, F p1 v1 = prob p1 * (Fintype.card (V p1) : ℝ) := by
      have hF1 : ∀ v1, F p1 v1 = ind p1 v1 := fun v1 => by simp [F]
      simp_rw [hF1]; exact hsum p1
    have hs2 : ∑ v2 : V p2, F p2 v2 = prob p2 * (Fintype.card (V p2) : ℝ) := by
      have hF2 : ∀ v2, F p2 v2 = ind p2 v2 := fun v2 => by simp [F, hp12.symm]
      simp_rw [hF2]; exact hsum p2
    have hs_rest : ∏ q ∈ (Finset.univ.erase p1).erase p2, ∑ _v : V q, F q _v =
        ∏ q ∈ (Finset.univ.erase p1).erase p2, (Fintype.card (V q) : ℝ) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq2 := (Finset.mem_erase.mp hq).1
      have hq1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      simp [F, hq1, hq2, Finset.sum_const, nsmul_eq_mul]
    rw [hs1, hs2, hs_rest, hΩ_card_eq]
    have h_card_split : (∏ q : S, (Fintype.card (V q) : ℝ)) =
        (Fintype.card (V p1) : ℝ) * (Fintype.card (V p2) : ℝ) *
          ∏ q ∈ (Finset.univ.erase p1).erase p2, (Fintype.card (V q) : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p1)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase p1) _
        (Finset.mem_erase.mpr ⟨hp12.symm, Finset.mem_univ p2⟩)]
      ring
    rw [h_card_split]
    ring
  have h_sum_X : ∑ ω : Ω, X_sum ω = μ * (Fintype.card Ω : ℝ) := by
    dsimp [X_sum]
    rw [Finset.sum_comm]
    simp_rw [h_single, ← Finset.sum_mul, ← hμ_eq]
  have h_sum_X2 : ∑ ω : Ω, X_sum ω ^ 2 ≤ (μ + μ ^ 2) * (Fintype.card Ω : ℝ) := by
    have h_expand : ∀ ω : Ω, X_sum ω ^ 2 = ∑ p1 : S, ∑ p2 : S,
        ind p1 (eΩ ω p1) * ind p2 (eΩ ω p2) := by
      intro ω; dsimp [X_sum]; rw [sq, Finset.sum_mul_sum]
    simp_rw [h_expand]
    rw [Finset.sum_comm]
    have h_diag : ∀ p1 : S, ∑ ω : Ω, ind p1 (eΩ ω p1) * ind p1 (eΩ ω p1) =
        prob p1 * (Fintype.card Ω : ℝ) := by
      intro p1
      have h01 : ∀ ω : Ω, ind p1 (eΩ ω p1) * ind p1 (eΩ ω p1) = ind p1 (eΩ ω p1) := fun ω => by
        rcases hind01 p1 (eΩ ω p1) with h | h <;> simp [h]
      simp_rw [h01]
      exact h_single p1
    have h_split : ∀ p1 : S, (∑ ω : Ω, ∑ p2 : S, ind p1 (eΩ ω p1) * ind p2 (eΩ ω p2)) =
        prob p1 * (Fintype.card Ω : ℝ) +
          ∑ p2 ∈ Finset.univ.erase p1, prob p1 * prob p2 * (Fintype.card Ω : ℝ) := by
      intro p1
      rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p1)]
      rw [h_diag p1]
      congr 1
      refine Finset.sum_congr rfl fun p2 hp2 => ?_
      exact h_pair p1 p2 (Finset.mem_erase.mp hp2).1.symm
    simp_rw [h_split]
    rw [Finset.sum_add_distrib]
    have h_off : (∑ p1 : S, ∑ p2 ∈ Finset.univ.erase p1, prob p1 * prob p2 * (Fintype.card Ω : ℝ)) ≤
        μ ^ 2 * (Fintype.card Ω : ℝ) := by
      calc (∑ p1 : S, ∑ p2 ∈ Finset.univ.erase p1, prob p1 * prob p2 * (Fintype.card Ω : ℝ))
          ≤ ∑ p1 : S, ∑ p2 : S, prob p1 * prob p2 * (Fintype.card Ω : ℝ) := by
            refine Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset p1 Finset.univ) fun p2 _ _ =>
                mul_nonneg (mul_nonneg (hprob_ge p1) (hprob_ge p2)) (Nat.cast_nonneg _)
        _ = μ ^ 2 * (Fintype.card Ω : ℝ) := by
            rw [hμ_eq, sq, Finset.sum_mul_sum]
            simp_rw [Finset.sum_mul]
    have h_diag_sum : ∑ x : S, prob x * (Fintype.card Ω : ℝ) = μ * (Fintype.card Ω : ℝ) := by
      rw [← Finset.sum_mul, ← hμ_eq]
    rw [h_diag_sum]
    linarith
  have h_var : ∑ ω : Ω, (X_sum ω - μ) ^ 2 ≤ μ * (Fintype.card Ω : ℝ) := by
    have h_ex : ∑ ω : Ω, (X_sum ω - μ) ^ 2 =
        ∑ ω : Ω, X_sum ω ^ 2 - 2 * μ * ∑ ω : Ω, X_sum ω + ∑ _ω : Ω, μ ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ ω : Ω, 2 * X_sum ω * μ = 2 * μ * ∑ ω : Ω, X_sum ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => by ring
      rw [h1]
    rw [h_ex, h_sum_X]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have h_markov : (Fintype.card { ω : Ω // 7 / 5 * μ ≤ X_sum ω } : ℝ) * ((2 / 5 * μ) ^ 2) ≤
      ∑ ω : Ω, (X_sum ω - μ) ^ 2 := by
    have h_sub : (Fintype.card { ω : Ω // 7 / 5 * μ ≤ X_sum ω } : ℝ) * ((2 / 5 * μ) ^ 2) =
        ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => 7 / 5 * μ ≤ X_sum ω), (2 / 5 * μ) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
    rw [h_sub]
    calc ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => 7 / 5 * μ ≤ X_sum ω), (2 / 5 * μ) ^ 2
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Ω => 7 / 5 * μ ≤ X_sum ω), (X_sum ω - μ) ^ 2 := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hle : 7 / 5 * μ ≤ X_sum ω := (Finset.mem_filter.mp hω).2
          have hdiff : 2 / 5 * μ ≤ X_sum ω - μ := by linarith
          exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hμ_pos.le) hdiff 2
      _ ≤ ∑ ω : Ω, (X_sum ω - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ => sq_nonneg _
  have h_pos_sq : 0 < (2 / 5 * μ) ^ 2 := pow_pos (mul_pos (by norm_num) hμ_pos) 2
  rw [← le_div_iff₀ h_pos_sq] at h_markov
  rw [Nat.card_eq_fintype_card]
  calc (Fintype.card { ω : Ω // 7 / 5 * μ ≤ X_sum ω } : ℝ)
      ≤ (∑ ω : Ω, (X_sum ω - μ) ^ 2) / (2 / 5 * μ) ^ 2 := h_markov
    _ ≤ (μ * (Fintype.card Ω : ℝ)) / (2 / 5 * μ) ^ 2 :=
        div_le_div_of_nonneg_right h_var h_pos_sq.le
    _ = 25 / (4 * μ) * (Fintype.card Ω : ℝ) := by
        field_simp [hμ_pos.ne']
        ring

lemma pi_indicator_lower_markov {S Ω2 : Type} [Fintype S] [DecidableEq S] [Fintype Ω2]
    (W : S → Type) [∀ p, Fintype (W p)]
    (eΩ2 : Ω2 ≃ Π p : S, W p)
    (ind : Π p : S, W p → ℝ) (prob : S → ℝ) (μ1 μ2 : ℝ)
    (hind01 : ∀ p w, ind p w = 0 ∨ ind p w = 1)
    (hprob_ge : ∀ p, 0 ≤ prob p)
    (hμ2_eq : μ2 = ∑ p : S, prob p)
    (hμ1_pos : 0 < μ1)
    (hμ2_bounds : 9 / 5 * μ1 ≤ μ2 ∧ μ2 ≤ 2 * μ1)
    (hsum : ∀ p, ∑ w : W p, ind p w = prob p * (Fintype.card (W p) : ℝ)) :
    (Nat.card { ω : Ω2 // ∑ p : S, ind p (eΩ2 ω p) < 7 / 5 * μ1 } : ℝ) ≤
      (14 / μ1) * (Fintype.card Ω2 : ℝ) := by
  classical
  let Z_sum : Ω2 → ℝ := fun ω => ∑ p : S, ind p (eΩ2 ω p)
  have hΩ2_card_eq : (Fintype.card Ω2 : ℝ) = ∏ p : S, (Fintype.card (W p) : ℝ) := by
    rw [Fintype.card_congr eΩ2, Fintype.card_pi]
    push_cast
    rfl
  have h_single : ∀ p : S, ∑ ω : Ω2, ind p (eΩ2 ω p) = prob p * (Fintype.card Ω2 : ℝ) := by
    intro p
    rw [Fintype.sum_equiv eΩ2 _ (fun f => ind p (f p)) (fun _ => rfl)]
    let F : Π q : S, W q → ℝ := fun q w => if hqp : q = p then ind p (hqp ▸ w) else 1
    have h_prod : (∑ f : Π q : S, W q, ind p (f p)) = ∏ q : S, ∑ w : W q, F q w := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_eq_single p]
      · simp [F]
      · intro q _ hqp; simp [F, hqp]
      · intro hp; exact absurd (Finset.mem_univ _) hp
    rw [h_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
    have hp_sum : ∑ w : W p, F p w = prob p * (Fintype.card (W p) : ℝ) := by
      have hFp : ∀ w : W p, F p w = ind p w := fun w => by simp [F]
      simp_rw [hFp]
      exact hsum p
    have h_rest : ∏ q ∈ Finset.univ.erase p, ∑ w : W q, F q w =
        ∏ q ∈ Finset.univ.erase p, (Fintype.card (W q) : ℝ) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      simp [F, hqp, Finset.sum_const, nsmul_eq_mul]
    rw [hp_sum, h_rest, mul_assoc, hΩ2_card_eq, ← Finset.mul_prod_erase Finset.univ
      (fun q : S => (Fintype.card (W q) : ℝ)) (Finset.mem_univ p)]
  have h_pair : ∀ p1 p2 : S, p1 ≠ p2 →
      ∑ ω : Ω2, ind p1 (eΩ2 ω p1) * ind p2 (eΩ2 ω p2) =
        prob p1 * prob p2 * (Fintype.card Ω2 : ℝ) := by
    intro p1 p2 hp12
    rw [Fintype.sum_equiv eΩ2 _ (fun f => ind p1 (f p1) * ind p2 (f p2)) (fun _ => rfl)]
    let F : Π q : S, W q → ℝ := fun q w =>
      if h1 : q = p1 then ind p1 (h1 ▸ w) else if h2 : q = p2 then ind p2 (h2 ▸ w) else 1
    have h_prod : (∑ f : Π q : S, W q, ind p1 (f p1) * ind p2 (f p2)) =
        ∏ q : S, ∑ w : W q, F q w := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hmul : (∏ q : S, F q (f q)) = F p1 (f p1) * F p2 (f p2) *
          ∏ q ∈ (Finset.univ.erase p1).erase p2, F q (f q) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun q => F q (f q)) (Finset.mem_univ p1)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase p1) (fun q => F q (f q))
          (Finset.mem_erase.mpr ⟨hp12.symm, Finset.mem_univ p2⟩)]
        ring
      rw [hmul]
      have hFp1 : F p1 (f p1) = ind p1 (f p1) := by simp [F]
      have hFp2 : F p2 (f p2) = ind p2 (f p2) := by simp [F, hp12.symm]
      have hFrest : ∏ q ∈ (Finset.univ.erase p1).erase p2, F q (f q) = 1 := by
        refine Finset.prod_eq_one fun q hq => ?_
        have hq2 := (Finset.mem_erase.mp hq).1
        have hq1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
        simp [F, hq1, hq2]
      rw [hFp1, hFp2, hFrest, mul_one]
    rw [h_prod]
    have h_rhs_prod : (∏ q : S, ∑ w : W q, F q w) =
        (∑ w1 : W p1, F p1 w1) * (∑ w2 : W p2, F p2 w2) *
          ∏ q ∈ (Finset.univ.erase p1).erase p2, ∑ w : W q, F q w := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p1)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase p1) _
        (Finset.mem_erase.mpr ⟨hp12.symm, Finset.mem_univ p2⟩)]
      ring
    rw [h_rhs_prod]
    have hs1 : ∑ w1 : W p1, F p1 w1 = prob p1 * (Fintype.card (W p1) : ℝ) := by
      have hF1 : ∀ w1, F p1 w1 = ind p1 w1 := fun w1 => by simp [F]
      simp_rw [hF1]; exact hsum p1
    have hs2 : ∑ w2 : W p2, F p2 w2 = prob p2 * (Fintype.card (W p2) : ℝ) := by
      have hF2 : ∀ w2, F p2 w2 = ind p2 w2 := fun w2 => by simp [F, hp12.symm]
      simp_rw [hF2]; exact hsum p2
    have hs_rest : ∏ q ∈ (Finset.univ.erase p1).erase p2, ∑ _w : W q, F q _w =
        ∏ q ∈ (Finset.univ.erase p1).erase p2, (Fintype.card (W q) : ℝ) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq2 := (Finset.mem_erase.mp hq).1
      have hq1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      simp [F, hq1, hq2, Finset.sum_const, nsmul_eq_mul]
    rw [hs1, hs2, hs_rest, hΩ2_card_eq]
    have h_card_split : (∏ q : S, (Fintype.card (W q) : ℝ)) =
        (Fintype.card (W p1) : ℝ) * (Fintype.card (W p2) : ℝ) *
          ∏ q ∈ (Finset.univ.erase p1).erase p2, (Fintype.card (W q) : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p1)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase p1) _
        (Finset.mem_erase.mpr ⟨hp12.symm, Finset.mem_univ p2⟩)]
      ring
    rw [h_card_split]
    ring
  have h_sum_Z : ∑ ω : Ω2, Z_sum ω = μ2 * (Fintype.card Ω2 : ℝ) := by
    dsimp [Z_sum]
    rw [Finset.sum_comm]
    simp_rw [h_single, ← Finset.sum_mul, ← hμ2_eq]
  have h_sum_Z2 : ∑ ω : Ω2, Z_sum ω ^ 2 ≤ (μ2 + μ2 ^ 2) * (Fintype.card Ω2 : ℝ) := by
    have h_expand : ∀ ω : Ω2, Z_sum ω ^ 2 = ∑ p1 : S, ∑ p2 : S,
        ind p1 (eΩ2 ω p1) * ind p2 (eΩ2 ω p2) := by
      intro ω; dsimp [Z_sum]; rw [sq, Finset.sum_mul_sum]
    simp_rw [h_expand]
    rw [Finset.sum_comm]
    have h_diag : ∀ p1 : S, ∑ ω : Ω2, ind p1 (eΩ2 ω p1) * ind p1 (eΩ2 ω p1) =
        prob p1 * (Fintype.card Ω2 : ℝ) := by
      intro p1
      have h01 : ∀ ω : Ω2, ind p1 (eΩ2 ω p1) * ind p1 (eΩ2 ω p1) = ind p1 (eΩ2 ω p1) := fun ω => by
        rcases hind01 p1 (eΩ2 ω p1) with h | h <;> simp [h]
      simp_rw [h01]
      exact h_single p1
    have h_split : ∀ p1 : S, (∑ ω : Ω2, ∑ p2 : S, ind p1 (eΩ2 ω p1) * ind p2 (eΩ2 ω p2)) =
        prob p1 * (Fintype.card Ω2 : ℝ) +
          ∑ p2 ∈ Finset.univ.erase p1, prob p1 * prob p2 * (Fintype.card Ω2 : ℝ) := by
      intro p1
      rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p1)]
      rw [h_diag p1]
      congr 1
      refine Finset.sum_congr rfl fun p2 hp2 => ?_
      exact h_pair p1 p2 (Finset.mem_erase.mp hp2).1.symm
    simp_rw [h_split]
    rw [Finset.sum_add_distrib]
    have h_off : (∑ p1 : S, ∑ p2 ∈ Finset.univ.erase p1, prob p1 * prob p2 * (Fintype.card Ω2 : ℝ)) ≤
        μ2 ^ 2 * (Fintype.card Ω2 : ℝ) := by
      calc (∑ p1 : S, ∑ p2 ∈ Finset.univ.erase p1, prob p1 * prob p2 * (Fintype.card Ω2 : ℝ))
          ≤ ∑ p1 : S, ∑ p2 : S, prob p1 * prob p2 * (Fintype.card Ω2 : ℝ) := by
            refine Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset p1 Finset.univ) fun p2 _ _ =>
                mul_nonneg (mul_nonneg (hprob_ge p1) (hprob_ge p2)) (Nat.cast_nonneg _)
        _ = μ2 ^ 2 * (Fintype.card Ω2 : ℝ) := by
            rw [hμ2_eq, sq, Finset.sum_mul_sum]
            simp_rw [Finset.sum_mul]
    have h_diag_sum : ∑ x : S, prob x * (Fintype.card Ω2 : ℝ) = μ2 * (Fintype.card Ω2 : ℝ) := by
      rw [← Finset.sum_mul, ← hμ2_eq]
    rw [h_diag_sum]
    linarith
  have h_var : ∑ ω : Ω2, (Z_sum ω - μ2) ^ 2 ≤ μ2 * (Fintype.card Ω2 : ℝ) := by
    have h_ex : ∑ ω : Ω2, (Z_sum ω - μ2) ^ 2 =
        ∑ ω : Ω2, Z_sum ω ^ 2 - 2 * μ2 * ∑ ω : Ω2, Z_sum ω + ∑ _ω : Ω2, μ2 ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ ω : Ω2, 2 * Z_sum ω * μ2 = 2 * μ2 * ∑ ω : Ω2, Z_sum ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => by ring
      rw [h1]
    rw [h_ex, h_sum_Z]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have h_markov : (Fintype.card { ω : Ω2 // Z_sum ω < 7 / 5 * μ1 } : ℝ) * ((2 / 5 * μ1) ^ 2) ≤
      ∑ ω : Ω2, (Z_sum ω - μ2) ^ 2 := by
    have h_sub : (Fintype.card { ω : Ω2 // Z_sum ω < 7 / 5 * μ1 } : ℝ) * ((2 / 5 * μ1) ^ 2) =
        ∑ _ω ∈ Finset.univ.filter (fun ω : Ω2 => Z_sum ω < 7 / 5 * μ1), (2 / 5 * μ1) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
    rw [h_sub]
    calc ∑ _ω ∈ Finset.univ.filter (fun ω : Ω2 => Z_sum ω < 7 / 5 * μ1), (2 / 5 * μ1) ^ 2
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Ω2 => Z_sum ω < 7 / 5 * μ1), (Z_sum ω - μ2) ^ 2 := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hlt : Z_sum ω < 7 / 5 * μ1 := (Finset.mem_filter.mp hω).2
          have hdiff : 2 / 5 * μ1 ≤ μ2 - Z_sum ω := by linarith [hμ2_bounds.1]
          calc (2 / 5 * μ1) ^ 2 ≤ (μ2 - Z_sum ω) ^ 2 :=
                pow_le_pow_left₀ (mul_nonneg (by norm_num) hμ1_pos.le) hdiff 2
            _ = (Z_sum ω - μ2) ^ 2 := by ring
      _ ≤ ∑ ω : Ω2, (Z_sum ω - μ2) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ω _ _ => sq_nonneg _
  have h_pos_sq : 0 < (2 / 5 * μ1) ^ 2 := pow_pos (mul_pos (by norm_num) hμ1_pos) 2
  rw [← le_div_iff₀ h_pos_sq] at h_markov
  rw [Nat.card_eq_fintype_card]
  calc (Fintype.card { ω : Ω2 // Z_sum ω < 7 / 5 * μ1 } : ℝ)
      ≤ (∑ ω : Ω2, (Z_sum ω - μ2) ^ 2) / (2 / 5 * μ1) ^ 2 := h_markov
    _ ≤ (μ2 * (Fintype.card Ω2 : ℝ)) / (2 / 5 * μ1) ^ 2 :=
        div_le_div_of_nonneg_right h_var h_pos_sq.le
    _ ≤ (2 * μ1 * (Fintype.card Ω2 : ℝ)) / (2 / 5 * μ1) ^ 2 := by
        gcongr; exact hμ2_bounds.2
    _ = 25 / (2 * μ1) * (Fintype.card Ω2 : ℝ) := by
        field_simp [hμ1_pos.ne']
        ring
    _ ≤ (14 / μ1) * (Fintype.card Ω2 : ℝ) := by
        have : 25 / (2 * μ1) ≤ 14 / μ1 := by
          rw [div_le_div_iff₀ (mul_pos (by norm_num) hμ1_pos) hμ1_pos]
          linarith
        gcongr

lemma monoidAlgebra_eval_local_eq {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (a : G → ℕ) (d : ℕ) (ha : OMA.S_arxiv_1808_02331_c2.grade a = d) (p : ℕ) :
    (∑ g : G, MonoidAlgebra.single g (a g : ZMod p)) =
      MonoidAlgebra.single 1 ((d : ZMod p) - ∑ g : { g : G // g ≠ 1 }, (a g.1 : ZMod p)) +
        ∑ g : { g : G // g ≠ 1 }, MonoidAlgebra.single g.1 (a g.1 : ZMod p) := by
  let G' := { g : G // g ≠ 1 }
  have h_split : (∑ g : G, MonoidAlgebra.single g (a g : ZMod p)) =
      MonoidAlgebra.single 1 (a 1 : ZMod p) +
        ∑ g : G', MonoidAlgebra.single g.1 (a g.1 : ZMod p) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : G))]
    congr 1
    refine Finset.sum_bij (fun g hg => ⟨g, (Finset.mem_erase.mp hg).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
      (fun g _ => ⟨g.1, Finset.mem_erase.mpr ⟨g.2, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)
  have h_a1 : (a 1 : ZMod p) = (d : ZMod p) - ∑ g : G', (a g.1 : ZMod p) := by
    have hsum_nat : a 1 + ∑ g : G', a g.1 = d := by
      have h1 : (∑ g : G, a g) = a 1 + ∑ g : G', a g.1 := by
        rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ (1 : G))]
        congr 1
        refine Finset.sum_bij (fun g hg => ⟨g, (Finset.mem_erase.mp hg).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun g _ => ⟨g.1, Finset.mem_erase.mpr ⟨g.2, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      dsimp [OMA.S_arxiv_1808_02331_c2.grade] at ha
      omega
    have hsum_mod : (a 1 : ZMod p) + ∑ g : G', (a g.1 : ZMod p) = (d : ZMod p) := by
      simpa [Nat.cast_add, Nat.cast_sum] using congr_arg (Nat.cast (R := ZMod p)) hsum_nat
    exact eq_sub_of_add_eq hsum_mod
  rw [h_split, h_a1]

abbrev cubeGoodQ (G : Type) [Group G] [Fintype G] [DecidableEq G] (Q d : ℕ) : Type :=
  { q : { g : G // g ≠ 1 } → ℕ // ∑ g, q g * Q + (Fintype.card G - 1) * Q ≤ d }

lemma cubeGoodQ_finite (G : Type) [Group G] [Fintype G] [DecidableEq G] (Q : ℕ) (hQ_pos : 0 < Q) (d : ℕ) :
    Finite (cubeGoodQ G Q d) := by
  refine Finite.of_injective (fun q : cubeGoodQ G Q d => fun g : { g : G // g ≠ 1 } => (⟨q.1 g, by
    have h1 : q.1 g * Q ≤ ∑ g' : { g : G // g ≠ 1 }, q.1 g' * Q :=
      Finset.single_le_sum (f := fun g' : { g : G // g ≠ 1 } => q.1 g' * Q)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
    have h2 : q.1 g * Q ≤ d := le_trans h1 (le_trans (Nat.le_add_right _ _) q.2)
    have h3 : q.1 g ≤ q.1 g * Q := Nat.le_mul_of_pos_right _ hQ_pos
    omega⟩ : Fin (d + 1))) (fun q1 q2 h => by
      ext1; ext g; exact congr_arg Fin.val (congr_fun h g))

def cubeMk (G : Type) [Group G] [Fintype G] [DecidableEq G] (Q : ℕ) (hQ_pos : 0 < Q) (d : ℕ)
    (p : cubeGoodQ G Q d × ({ g : G // g ≠ 1 } → ZMod Q)) :
    { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d } :=
  letI : NeZero Q := ⟨hQ_pos.ne'⟩
  let G' := { g : G // g ≠ 1 }
  let q := p.1
  let ω := p.2
  ⟨fun g => if hg : g = 1 then d - ∑ g' : G', (q.1 g' * Q + (ω g').val)
    else q.1 ⟨g, hg⟩ * Q + (ω ⟨g, hg⟩).val, by
    have hG'_card : Fintype.card G' = Fintype.card G - 1 := by
      rw [Fintype.card_subtype_compl]; simp
    have hsum_le : ∑ g' : G', (q.1 g' * Q + (ω g').val) ≤ d := by
      calc ∑ g' : G', (q.1 g' * Q + (ω g').val)
          = ∑ g' : G', q.1 g' * Q + ∑ g' : G', (ω g').val := Finset.sum_add_distrib
        _ ≤ ∑ g' : G', q.1 g' * Q + ∑ _g' : G', Q := by
            gcongr with g'
            exact (ZMod.val_lt (ω g')).le
        _ = ∑ g' : G', q.1 g' * Q + (Fintype.card G - 1) * Q := by
            simp [Finset.sum_const, nsmul_eq_mul, hG'_card]
        _ ≤ d := q.2
    have h_split : (∑ g : G, if hg : g = 1 then d - ∑ g' : G', (q.1 g' * Q + (ω g').val)
        else q.1 ⟨g, hg⟩ * Q + (ω ⟨g, hg⟩).val) =
        (d - ∑ g' : G', (q.1 g' * Q + (ω g').val)) +
          ∑ g' : G', (q.1 g' * Q + (ω g').val) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : G))]
      simp only [dif_pos rfl]
      congr 1
      refine Finset.sum_bij (fun g hg => ⟨g, (Finset.mem_erase.mp hg).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun g _ => ⟨g.1, Finset.mem_erase.mpr ⟨g.2, Finset.mem_univ _⟩, rfl⟩)
        (fun g hg => by simp [(Finset.mem_erase.mp hg).1])
    dsimp [OMA.S_arxiv_1808_02331_c2.grade]
    rw [h_split]
    exact Nat.sub_add_cancel hsum_le⟩

lemma cubeMk_inj (G : Type) [Group G] [Fintype G] [DecidableEq G] (Q : ℕ) (hQ_pos : 0 < Q) (d : ℕ) :
    Function.Injective (cubeMk G Q hQ_pos d) := by
  haveI : NeZero Q := ⟨hQ_pos.ne'⟩
  intro ⟨q1, ω1⟩ ⟨q2, ω2⟩ heq
  have hval : ∀ g' : { g : G // g ≠ 1 }, q1.1 g' * Q + (ω1 g').val = q2.1 g' * Q + (ω2 g').val := by
    intro g'
    have h1 := congr_fun (congr_arg Subtype.val heq) g'.1
    simpa [cubeMk, g'.2] using h1
  have hq_eq : q1 = q2 := by
    ext1; ext g'
    have h1 := congr_arg (· / Q) (hval g')
    rw [mul_comm (q1.1 g') Q, mul_comm (q2.1 g') Q, Nat.mul_add_div hQ_pos, Nat.mul_add_div hQ_pos,
      Nat.div_eq_of_lt (ZMod.val_lt (ω1 g')), Nat.div_eq_of_lt (ZMod.val_lt (ω2 g')),
      add_zero, add_zero] at h1
    exact h1
  have hω_eq : ω1 = ω2 := by
    ext g'
    have h1 := congr_arg (· % Q) (hval g')
    simp only [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (ZMod.val_lt (ω1 g')), Nat.mod_eq_of_lt (ZMod.val_lt (ω2 g'))] at h1
    exact ZMod.val_injective Q h1
  exact Prod.ext hq_eq hω_eq

lemma cubeMk_rem (G : Type) [Group G] [Fintype G] [DecidableEq G] (Q : ℕ) (hQ_pos : 0 < Q) (d : ℕ)
    (q : cubeGoodQ G Q d) (ω : { g : G // g ≠ 1 } → ZMod Q) :
    (fun g : { g : G // g ≠ 1 } => ((cubeMk G Q hQ_pos d (q, ω)).1 g.1 : ZMod Q)) = ω := by
  haveI : NeZero Q := ⟨hQ_pos.ne'⟩
  ext g'
  simp [cubeMk, g'.2, ZMod.natCast_zmod_val]

lemma cubeMk_not_in_range (G : Type) [Group G] [Fintype G] [DecidableEq G] (Q : ℕ) (hQ_pos : 0 < Q)
    (d : ℕ) (a : { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d })
    (hnot : ∀ p : cubeGoodQ G Q d × ({ g : G // g ≠ 1 } → ZMod Q), cubeMk G Q hQ_pos d p ≠ a) :
    a.1 1 < (Fintype.card G - 1) * Q := by
  haveI : NeZero Q := ⟨hQ_pos.ne'⟩
  let G' := { g : G // g ≠ 1 }
  by_contra hge
  push_neg at hge
  let q0 : G' → ℕ := fun g' => a.1 g'.1 / Q
  let ω0 : G' → ZMod Q := fun g' => (a.1 g'.1 : ZMod Q)
  have hsum_nat : a.1 1 + ∑ g' : G', a.1 g'.1 = d := by
    have h1 : (∑ g : G, a.1 g) = a.1 1 + ∑ g' : G', a.1 g'.1 := by
      rw [← Finset.add_sum_erase Finset.univ a.1 (Finset.mem_univ (1 : G))]
      congr 1
      refine Finset.sum_bij (fun g hg => ⟨g, (Finset.mem_erase.mp hg).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun g _ => ⟨g.1, Finset.mem_erase.mpr ⟨g.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    have ha := a.2
    dsimp [OMA.S_arxiv_1808_02331_c2.grade] at ha
    omega
  have hq0_bound : ∑ g' : G', q0 g' * Q + (Fintype.card G - 1) * Q ≤ d := by
    have h1 : ∑ g' : G', q0 g' * Q ≤ ∑ g' : G', a.1 g'.1 := by
      refine Finset.sum_le_sum fun g' _ => ?_
      rw [mul_comm]
      exact Nat.mul_div_le (a.1 g'.1) Q
    omega
  apply hnot ⟨⟨q0, hq0_bound⟩, ω0⟩
  ext1; ext g
  by_cases hg : g = 1
  · subst hg
    have h_eq : ∑ g' : G', (q0 g' * Q + (ω0 g').val) = ∑ g' : G', a.1 g'.1 := by
      refine Finset.sum_congr rfl fun g' _ => ?_
      dsimp [q0, ω0]
      rw [ZMod.val_natCast, mul_comm, Nat.div_add_mod]
    dsimp only [cubeMk]
    rw [dif_pos rfl, h_eq]
    exact (Nat.eq_sub_of_add_eq hsum_nat).symm
  · simp only [cubeMk, dif_neg hg, q0, ω0, ZMod.val_natCast, mul_comm (a.1 _ / Q) Q,
      Nat.div_add_mod]

lemma cube_mu1_bounds {G : Type} [Group G] [Fintype G] [Nontrivial G]
    (r : ℕ) (hr : 0 < r)
    (S : Finset ℕ)
    (hS_prop : ∀ p ∈ S, p.Prime ∧ 10 * r ≤ p ∧ 10 ≤ p ∧ ¬ p ∣ Fintype.card G) :
    let μ1 : ℝ := ∑ p : S,
      (Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p.1) // A.det = 0 } : ℝ) /
        (p.1 : ℝ) ^ (r * r)
    ∑ p ∈ S, (1 / (p : ℝ)) ≤ μ1 ∧ μ1 ≤ (11 / 10) * ∑ p ∈ S, (1 / (p : ℝ)) := by
  intro μ1
  haveI : ∀ p : S, Fact (p.1).Prime := fun p => ⟨(hS_prop p.1 p.2).1⟩
  let q_prob : S → ℝ := fun p =>
    (Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p.1) // A.det = 0 } : ℝ) /
      (p.1 : ℝ) ^ (r * r)
  have hq_bounds : ∀ p : S, 1 / (p.1 : ℝ) ≤ q_prob p ∧ q_prob p ≤ 11 / (10 * (p.1 : ℝ)) :=
    fun p => det_zero_prob_bounds p.1 (hS_prop p.1 p.2).1 r hr (hS_prop p.1 p.2).2.1
  have hsum_eq : μ1 = ∑ p : S, q_prob p := rfl
  have hsum_inv : ∑ p ∈ S, (1 / (p : ℝ)) = ∑ p : S, (1 / (p.1 : ℝ)) :=
    (Finset.sum_coe_sort S (fun p => (1 / (p : ℝ)))).symm
  rw [hsum_eq, hsum_inv]
  constructor
  · exact Finset.sum_le_sum fun p _ => (hq_bounds p).1
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have := (hq_bounds p).2
    linarith [show (11 / 10 : ℝ) * (1 / (p.1 : ℝ)) = 11 / (10 * (p.1 : ℝ)) by ring]

lemma cube_single_bound {G : Type} [Group G] [Fintype G] [DecidableEq G] [Nontrivial G]
    (r : ℕ) (hr : 0 < r)
    (S : Finset ℕ) (hS_ne : S.Nonempty)
    (hS_prop : ∀ p ∈ S, p.Prime ∧ 10 * r ≤ p ∧ 10 ≤ p ∧ ¬ p ∣ Fintype.card G)
    (ψ : Π p : S, MonoidAlgebra (ZMod p.1) G →+* Matrix (Fin r) (Fin r) (ZMod p.1))
    (hψ_surj : ∀ p : S, Function.Surjective (ψ p))
    (hψ_sum : ∀ p : S, ψ p (∑ g : G, MonoidAlgebra.single g (1 : ZMod p.1)) = 0) :
    let Q := ∏ p ∈ S, p
    let μ1 : ℝ := ∑ p : S,
      (Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p.1) // A.det = 0 } : ℝ) /
        (p.1 : ℝ) ^ (r * r)
    let bad : (G → ℕ) → ℝ := fun a => ∑ p : S,
      if (ψ p (∑ g : G, MonoidAlgebra.single g (a g : ZMod p.1))).det = 0 then (1 : ℝ) else 0
    ∀ d : ℕ, 1 ≤ d →
      (Nat.card { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ 7 / 5 * μ1 ≤ bad a } : ℝ) ≤
        (25 / (4 * μ1) + ((Fintype.card G) ^ 2 * Q : ℝ) / d) *
          (Nat.card { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d } : ℝ) := by
  classical
  intro Q μ1 bad d hd_pos
  let m := Fintype.card G
  let G' := { g : G // g ≠ 1 }
  let Ω := G' → ZMod Q
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (hS_prop p hp).1.pos
  haveI : NeZero Q := ⟨hQ_pos.ne'⟩
  haveI : ∀ p : S, Fact (p.1).Prime := fun p => ⟨(hS_prop p.1 p.2).1⟩
  let q_prob : S → ℝ := fun p =>
    (Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p.1) // A.det = 0 } : ℝ) /
      (p.1 : ℝ) ^ (r * r)
  have hq_bounds : ∀ p : S, 1 / (p.1 : ℝ) ≤ q_prob p ∧ q_prob p ≤ 11 / (10 * (p.1 : ℝ)) := by
    intro p
    exact det_zero_prob_bounds p.1 (hS_prop p.1 p.2).1 r hr (hS_prop p.1 p.2).2.1
  have hμ1_bounds : ∑ p ∈ S, (1 / (p : ℝ)) ≤ μ1 ∧ μ1 ≤ (11 / 10) * ∑ p ∈ S, (1 / (p : ℝ)) := by
    have hsum_eq : μ1 = ∑ p : S, q_prob p := rfl
    have hsum_inv : ∑ p ∈ S, (1 / (p : ℝ)) = ∑ p : S, (1 / (p.1 : ℝ)) :=
      (Finset.sum_coe_sort S (fun p => (1 / (p : ℝ)))).symm
    rw [hsum_eq, hsum_inv]
    constructor
    · exact Finset.sum_le_sum fun p _ => (hq_bounds p).1
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have := (hq_bounds p).2
      linarith [show (11 / 10 : ℝ) * (1 / (p.1 : ℝ)) = 11 / (10 * (p.1 : ℝ)) by ring]
  have hμ1_pos : 0 < μ1 := by
    obtain ⟨p0, hp0⟩ := hS_ne
    have h1 : (0 : ℝ) < 1 / (p0 : ℝ) := by
      have : 0 < p0 := (hS_prop p0 hp0).1.pos
      positivity
    have h2 : 1 / (p0 : ℝ) ≤ ∑ p ∈ S, (1 / (p : ℝ)) :=
      Finset.single_le_sum (f := fun p : ℕ => (1 / (p : ℝ))) (fun p _ => by positivity) hp0
    linarith [hμ1_bounds.1]
  -- CRT equivalence Omega ~= Pi p : S, (G' -> ZMod p.1)
  have hcop : Pairwise (fun p1 p2 : S => Nat.Coprime p1.1 p2.1) := by
    intro p1 p2 hne
    have hp1 := (hS_prop p1.1 p1.2).1
    have hp2 := (hS_prop p2.1 p2.2).1
    exact (hp1.coprime_iff_not_dvd).mpr fun h =>
      hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp1 hp2).mp h))
  have hQ_eq : Q = ∏ p : S, p.1 := (Finset.prod_coe_sort S (fun p => p)).symm
  let eZ : ZMod Q ≃+* Π p : S, ZMod p.1 :=
    (ZMod.ringEquivCongr hQ_eq).trans (ZMod.prodEquivPi (fun p : S => p.1) hcop)
  have heZ_apply : ∀ (x : ZMod Q) (p : S),
      eZ x p = ZMod.castHom (Finset.dvd_prod_of_mem (id : ℕ → ℕ) p.2) (ZMod p.1) x := by
    intro x p
    simp only [eZ, RingEquiv.trans_apply, ZMod.prodEquivPi_apply]
    have h1 : (ZMod.castHom (Finset.dvd_prod_of_mem (fun q : S => q.1) (Finset.mem_univ p)) (ZMod p.1)).comp
        (ZMod.ringEquivCongr hQ_eq).toRingHom =
        ZMod.castHom (Finset.dvd_prod_of_mem (id : ℕ → ℕ) p.2) (ZMod p.1) :=
      RingHom.ext_zmod _ _
    exact RingHom.congr_fun h1 x
  let eΩ : Ω ≃ Π p : S, (G' → ZMod p.1) :=
    { toFun := fun ω p g => eZ (ω g) p
      invFun := fun f g => eZ.symm (fun p => f p g)
      left_inv := fun ω => by ext g; simp
      right_inv := fun f => by ext p g; simp }
  let eval_local : ℕ → Π p : S, (G' → ZMod p.1) → MonoidAlgebra (ZMod p.1) G :=
    fun d p v => MonoidAlgebra.single 1 ((d : ZMod p.1) - ∑ g, v g) +
      ∑ g : G', MonoidAlgebra.single g.1 (v g)
  let ind_single : ℕ → Π p : S, (G' → ZMod p.1) → ℝ :=
    fun d p v => if (ψ p (eval_local d p v)).det = 0 then 1 else 0
  have hind_sum_p : ∀ (d : ℕ) (p : S),
      ∑ v : (G' → ZMod p.1), ind_single d p v =
        q_prob p * (Fintype.card (G' → ZMod p.1) : ℝ) := by
    intro d p
    have hcard := uniform_fiber_det_zero_card p.1 (hS_prop p.1 p.2).1 r
      (hS_prop p.1 p.2).2.2.2 (ψ p) (hψ_surj p) (hψ_sum p) (d : ZMod p.1)
    have hcard_r : (Nat.card { v : (G' → ZMod p.1) // (ψ p (eval_local d p v)).det = 0 } : ℝ) *
        (Nat.card (Matrix (Fin r) (Fin r) (ZMod p.1)) : ℝ) =
        (Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p.1) // A.det = 0 } : ℝ) *
        (Nat.card (G' → ZMod p.1) : ℝ) := by
      exact_mod_cast hcard
    have hmat_card : (Nat.card (Matrix (Fin r) (Fin r) (ZMod p.1)) : ℝ) = (p.1 : ℝ) ^ (r * r) := by
      rw [Nat.card_eq_fintype_card]
      rw [show Fintype.card (Matrix (Fin r) (Fin r) (ZMod p.1)) =
        Fintype.card (Fin r → Fin r → ZMod p.1) from Fintype.card_congr (Equiv.refl _)]
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
      push_cast; rfl
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr (hS_prop p.1 p.2).1.pos
    have hmat_pos : (0 : ℝ) < (p.1 : ℝ) ^ (r * r) := pow_pos hp_pos _
    have hsum_eq : ∑ v : (G' → ZMod p.1), ind_single d p v =
        (Nat.card { v : (G' → ZMod p.1) // (ψ p (eval_local d p v)).det = 0 } : ℝ) := by
      rw [Nat.card_eq_fintype_card]
      simp [ind_single, Fintype.card_subtype]
    rw [hsum_eq, ← Nat.card_eq_fintype_card (α := G' → ZMod p.1)]
    rw [hmat_card] at hcard_r
    dsimp [q_prob]
    rw [div_mul_eq_mul_div, eq_div_iff hmat_pos.ne']
    exact hcard_r
  have hΩ_card_eq : (Fintype.card Ω : ℝ) = ∏ p : S, (Fintype.card (G' → ZMod p.1) : ℝ) := by
    rw [Fintype.card_congr eΩ, Fintype.card_pi]
    push_cast
    rfl
  -- Relation between bad a and eΩ (rem a)
  let rem_a : (G → ℕ) → Ω := fun a g => (a g.1 : ZMod Q)
  have h_bad_eq_omega : ∀ (a : G → ℕ), OMA.S_arxiv_1808_02331_c2.grade a = d →
      bad a = ∑ p : S, ind_single d p (eΩ (rem_a a) p) := by
    intro a ha
    dsimp [bad, ind_single]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h_proj_val : ∀ g : G', eΩ (rem_a a) p g = (a g.1 : ZMod p.1) := fun g => by
      dsimp [eΩ, rem_a]; rw [heZ_apply, map_natCast]
    have h_alg_eq : (∑ g : G, MonoidAlgebra.single g (a g : ZMod p.1)) =
        eval_local d p (eΩ (rem_a a) p) := by
      rw [monoidAlgebra_eval_local_eq a d ha p.1]
      simp only [eval_local]
      congr 1
      · congr 2; exact Finset.sum_congr rfl fun g _ => (h_proj_val g).symm
      · exact Finset.sum_congr rfl fun g _ => by rw [h_proj_val]
    rw [h_alg_eq]
  have hq_nonneg : ∀ p : S, 0 ≤ q_prob p := fun p => by
    have hp0 : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr (hS_prop p.1 p.2).1.pos
    have h1 : (0 : ℝ) < 1 / (p.1 : ℝ) := div_pos one_pos hp0
    linarith [(hq_bounds p).1]
  have hΩ_markov : (Nat.card { ω : Ω // 7 / 5 * μ1 ≤ ∑ p : S, ind_single d p (eΩ ω p) } : ℝ) ≤
      25 / (4 * μ1) * (Fintype.card Ω : ℝ) :=
    pi_indicator_upper_markov (fun p : S => G' → ZMod p.1) eΩ (ind_single d) q_prob μ1
      (fun p v => by dsimp [ind_single]; split_ifs <;> simp) hq_nonneg rfl hμ1_pos (hind_sum_p d)
  haveI := cubeGoodQ_finite G Q hQ_pos d
  letI := Fintype.ofFinite (cubeGoodQ G Q d)
  let Bd := { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d }
  haveI : Finite Bd := by
    refine Finite.of_injective (fun a : Bd => fun g : G => (⟨a.1 g, by
      have h1 : a.1 g ≤ ∑ x : G, a.1 x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
      have h2 : OMA.S_arxiv_1808_02331_c2.grade a.1 = d := a.2
      dsimp [OMA.S_arxiv_1808_02331_c2.grade] at h2
      omega⟩ : Fin (d + 1))) (fun a1 a2 h => by
        ext1; ext g; exact congr_arg Fin.val (congr_fun h g))
  letI : Fintype Bd := Fintype.ofFinite Bd
  let S_bad : Finset Bd := Finset.univ.filter (fun a => 7 / 5 * μ1 ≤ bad a.1)
  let S_cubes : Finset Bd := S_bad.filter (fun a => ∃ p : cubeGoodQ G Q d × Ω, cubeMk G Q hQ_pos d p = a)
  let S_bdry : Finset Bd := S_bad.filter (fun a => ¬ ∃ p : cubeGoodQ G Q d × Ω, cubeMk G Q hQ_pos d p = a)
  have h_split : S_bad.card ≤ S_cubes.card + S_bdry.card := by
    have : S_bad ⊆ S_cubes ∪ S_bdry := by
      intro a ha
      by_cases h : ∃ p : cubeGoodQ G Q d × Ω, cubeMk G Q hQ_pos d p = a
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h⟩)
    exact le_trans (Finset.card_le_card this) (Finset.card_union_le _ _)
  have h_cubes_le : (S_cubes.card : ℝ) ≤ 25 / (4 * μ1) * (Nat.card Bd : ℝ) := by
    let Ω_bad := { ω : Ω // 7 / 5 * μ1 ≤ ∑ p : S, ind_single d p (eΩ ω p) }
    have h_inj_cube : S_cubes.card ≤ Nat.card Ω_bad * Fintype.card (cubeGoodQ G Q d) := by
      have h_sub : ∀ a ∈ S_cubes, ∃ p : Ω_bad × cubeGoodQ G Q d, cubeMk G Q hQ_pos d (p.2, p.1.1) = a := by
        intro a ha
        have ha_mem := Finset.mem_filter.mp ha
        obtain ⟨⟨q, ω⟩, hqω⟩ := ha_mem.2
        have ha_bad : 7 / 5 * μ1 ≤ bad a.1 := (Finset.mem_filter.mp ha_mem.1).2
        have hω_bad : 7 / 5 * μ1 ≤ ∑ p : S, ind_single d p (eΩ ω p) := by
          have hrem := cubeMk_rem G Q hQ_pos d q ω
          change rem_a (cubeMk G Q hQ_pos d (q, ω)).1 = ω at hrem
          rw [← hrem, hqω, ← h_bad_eq_omega a.1 a.2]
          exact ha_bad
        exact ⟨⟨⟨ω, hω_bad⟩, q⟩, hqω⟩
      choose g hg using fun a : S_cubes => h_sub a.1 a.2
      have hg_inj : Function.Injective g := by
        intro a1 a2 heq
        ext1
        rw [← hg a1, ← hg a2, heq]
      calc S_cubes.card = Fintype.card S_cubes := (Fintype.card_coe S_cubes).symm
        _ ≤ Fintype.card (Ω_bad × cubeGoodQ G Q d) := Fintype.card_le_of_injective g hg_inj
        _ = Fintype.card Ω_bad * Fintype.card (cubeGoodQ G Q d) := Fintype.card_prod _ _
        _ = Nat.card Ω_bad * Fintype.card (cubeGoodQ G Q d) := by rw [Nat.card_eq_fintype_card]
    have hGoodQ_prod : (Fintype.card (cubeGoodQ G Q d) : ℝ) * (Fintype.card Ω : ℝ) ≤ (Nat.card Bd : ℝ) := by
      exact_mod_cast (by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_prod]
        exact Fintype.card_le_of_injective (cubeMk G Q hQ_pos d) (cubeMk_inj G Q hQ_pos d))
    have h1 : (S_cubes.card : ℝ) ≤ (Fintype.card (cubeGoodQ G Q d) : ℝ) * (Nat.card Ω_bad : ℝ) := by
      exact_mod_cast (by simpa [mul_comm] using h_inj_cube)
    calc (S_cubes.card : ℝ)
        ≤ (Fintype.card (cubeGoodQ G Q d) : ℝ) * (Nat.card Ω_bad : ℝ) := h1
      _ ≤ (Fintype.card (cubeGoodQ G Q d) : ℝ) * (25 / (4 * μ1) * (Fintype.card Ω : ℝ)) :=
          mul_le_mul_of_nonneg_left hΩ_markov (Nat.cast_nonneg _)
      _ = 25 / (4 * μ1) * ((Fintype.card (cubeGoodQ G Q d) : ℝ) * (Fintype.card Ω : ℝ)) := by ring
      _ ≤ 25 / (4 * μ1) * (Nat.card Bd : ℝ) :=
          mul_le_mul_of_nonneg_left hGoodQ_prod (div_nonneg (by norm_num) (mul_pos (by norm_num) hμ1_pos).le)
  have h_bdry_le : (S_bdry.card : ℝ) ≤ ((m ^ 2 * Q : ℝ) / d) * (Nat.card Bd : ℝ) := by
    have h_sub_bdry : S_bdry.card ≤ Nat.card { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ a 1 < (m - 1) * Q } := by
      let f_bdry : S_bdry → { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ a 1 < (m - 1) * Q } := fun a =>
        ⟨a.1.1, a.1.2, cubeMk_not_in_range G Q hQ_pos d a.1 (not_exists.mp (Finset.mem_filter.mp a.2).2)⟩
      have hf_inj : Function.Injective f_bdry := by
        intro a1 a2 heq
        ext1; ext1
        exact congr_arg (fun x : { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ a 1 < (m - 1) * Q } => x.1) heq
      haveI : Finite { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ a 1 < (m - 1) * Q } := by
        refine Finite.of_injective (fun a => fun g : G => (⟨a.1 g, by
          have h1 : a.1 g ≤ ∑ x, a.1 x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
          have h2 := a.2.1; dsimp [OMA.S_arxiv_1808_02331_c2.grade] at h2; omega⟩ : Fin (d + 1))) (fun a1 a2 h => by
            ext1; ext g; exact congr_arg Fin.val (congr_fun h g))
      letI := Fintype.ofFinite { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ a 1 < (m - 1) * Q }
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe S_bdry]
      exact Fintype.card_le_of_injective f_bdry hf_inj
    have h1 : (S_bdry.card : ℝ) ≤
        ((m : ℝ) - 1) ^ 2 * (Q : ℝ) / ((d : ℝ) + (m : ℝ) - 1) * (Nat.card Bd : ℝ) := by
      have hb := card_grade_boundary_le G d ((m - 1) * Q)
      have h_cast : (S_bdry.card : ℝ) ≤
          (Nat.card { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ a 1 < (m - 1) * Q } : ℝ) := by
        exact_mod_cast h_sub_bdry
      have hm1_cast : (((m - 1) * Q : ℕ) : ℝ) = ((m : ℝ) - 1) * (Q : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by have : 2 ≤ m := Fintype.one_lt_card; omega), Nat.cast_one]
      refine le_trans h_cast (le_trans hb (le_of_eq ?_))
      change (((m - 1) * Q : ℕ) : ℝ) * ((m : ℝ) - 1) / ((d : ℝ) + (m : ℝ) - 1) * (Nat.card Bd : ℝ) = _
      rw [hm1_cast]
      ring
    have hm2 : 2 ≤ m := Fintype.one_lt_card
    have h_coeff : ((m : ℝ) - 1) ^ 2 * (Q : ℝ) / ((d : ℝ) + (m : ℝ) - 1) ≤ (m ^ 2 * Q : ℝ) / d := by
      have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have hdm_pos : (0 : ℝ) < (d : ℝ) + (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) + (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + m)
        linarith
      rw [div_le_div_iff₀ hdm_pos hd_pos_r]
      have hm1_sq : ((m : ℝ) - 1) ^ 2 ≤ (m : ℝ) ^ 2 := by
        have hm0 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        nlinarith only [hm0]
      have hd_le : (d : ℝ) ≤ (d : ℝ) + (m : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        linarith
      have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := by positivity
      calc ((m : ℝ) - 1) ^ 2 * (Q : ℝ) * (d : ℝ)
          ≤ (m : ℝ) ^ 2 * (Q : ℝ) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm1_sq hQ0) hd_pos_r.le
        _ ≤ (m : ℝ) ^ 2 * (Q : ℝ) * ((d : ℝ) + (m : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hd_le (mul_nonneg (sq_nonneg _) hQ0)
    exact le_trans h1 (mul_le_mul_of_nonneg_right h_coeff (Nat.cast_nonneg _))
  have h_tot_card : (Nat.card { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ 7 / 5 * μ1 ≤ bad a } : ℝ) =
      (S_bad.card : ℝ) := by
    have heqv : { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ 7 / 5 * μ1 ≤ bad a } ≃ S_bad :=
      { toFun := fun a => ⟨⟨a.1, a.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2.2⟩⟩
        invFun := fun a => ⟨a.1.1, a.1.2, (Finset.mem_filter.mp a.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  have h_split_r : (S_bad.card : ℝ) ≤ (S_cubes.card : ℝ) + (S_bdry.card : ℝ) := by
    exact_mod_cast h_split
  rw [h_tot_card]
  linarith

lemma cube_pair_bound {G : Type} [Group G] [Fintype G] [DecidableEq G] [Nontrivial G]
    (r : ℕ) (hr : 0 < r)
    (S : Finset ℕ) (hS_ne : S.Nonempty)
    (hS_prop : ∀ p ∈ S, p.Prime ∧ 10 * r ≤ p ∧ 10 ≤ p ∧ ¬ p ∣ Fintype.card G)
    (ψ : Π p : S, MonoidAlgebra (ZMod p.1) G →+* Matrix (Fin r) (Fin r) (ZMod p.1))
    (hψ_surj : ∀ p : S, Function.Surjective (ψ p))
    (hψ_sum : ∀ p : S, ψ p (∑ g : G, MonoidAlgebra.single g (1 : ZMod p.1)) = 0) :
    let Q := ∏ p ∈ S, p
    let μ1 : ℝ := ∑ p : S,
      (Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p.1) // A.det = 0 } : ℝ) /
        (p.1 : ℝ) ^ (r * r)
    let bad : (G → ℕ) → ℝ := fun a => ∑ p : S,
      if (ψ p (∑ g : G, MonoidAlgebra.single g (a g : ZMod p.1))).det = 0 then (1 : ℝ) else 0
    ∀ d e : ℕ, 1 ≤ d → 1 ≤ e →
      (Nat.card { bc : { b : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade b = d } ×
          { c : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade c = e } //
        bad (fun x => ∑ y, bc.1.1 y * bc.2.1 (y⁻¹ * x)) < 7 / 5 * μ1 } : ℝ) ≤
        (14 / μ1 + 2 * ((Fintype.card G) ^ 2 * Q : ℝ) / min d e) *
          (Nat.card { b : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade b = d } : ℝ) *
          (Nat.card { c : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade c = e } : ℝ) := by
  classical
  intro Q μ1 bad d e hd_pos he_pos
  let m := Fintype.card G
  let G' := { g : G // g ≠ 1 }
  let Ω := G' → ZMod Q
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (hS_prop p hp).1.pos
  haveI : NeZero Q := ⟨hQ_pos.ne'⟩
  haveI : ∀ p : S, Fact (p.1).Prime := fun p => ⟨(hS_prop p.1 p.2).1⟩
  let q_prob : S → ℝ := fun p =>
    (Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p.1) // A.det = 0 } : ℝ) /
      (p.1 : ℝ) ^ (r * r)
  have hq_bounds : ∀ p : S, 1 / (p.1 : ℝ) ≤ q_prob p ∧ q_prob p ≤ 11 / (10 * (p.1 : ℝ)) :=
    fun p => det_zero_prob_bounds p.1 (hS_prop p.1 p.2).1 r hr (hS_prop p.1 p.2).2.1
  have hμ1_pos : 0 < μ1 := by
    obtain ⟨p0, hp0⟩ := hS_ne
    have h1 : (0 : ℝ) < 1 / (p0 : ℝ) := by
      have : 0 < p0 := (hS_prop p0 hp0).1.pos
      positivity
    have h2 : 1 / (p0 : ℝ) ≤ ∑ p : S, (1 / (p.1 : ℝ)) := by
      have hsum_inv : ∑ p ∈ S, (1 / (p : ℝ)) = ∑ p : S, (1 / (p.1 : ℝ)) :=
        (Finset.sum_coe_sort S (fun p => (1 / (p : ℝ)))).symm
      rw [← hsum_inv]
      exact Finset.single_le_sum (f := fun p : ℕ => (1 / (p : ℝ))) (fun _ _ => by positivity) hp0
    have h3 : ∑ p : S, (1 / (p.1 : ℝ)) ≤ μ1 := Finset.sum_le_sum fun p _ => (hq_bounds p).1
    linarith
  have hcop : Pairwise (fun p1 p2 : S => Nat.Coprime p1.1 p2.1) := by
    intro p1 p2 hne
    have hp1 := (hS_prop p1.1 p1.2).1
    have hp2 := (hS_prop p2.1 p2.2).1
    exact (hp1.coprime_iff_not_dvd).mpr fun h =>
      hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp1 hp2).mp h))
  have hQ_eq : Q = ∏ p : S, p.1 := (Finset.prod_coe_sort S (fun p => p)).symm
  let eZ : ZMod Q ≃+* Π p : S, ZMod p.1 :=
    (ZMod.ringEquivCongr hQ_eq).trans (ZMod.prodEquivPi (fun p : S => p.1) hcop)
  have heZ_apply : ∀ (x : ZMod Q) (p : S),
      eZ x p = ZMod.castHom (Finset.dvd_prod_of_mem (id : ℕ → ℕ) p.2) (ZMod p.1) x := by
    intro x p
    simp only [eZ, RingEquiv.trans_apply, ZMod.prodEquivPi_apply]
    have h1 : (ZMod.castHom (Finset.dvd_prod_of_mem (fun q : S => q.1) (Finset.mem_univ p)) (ZMod p.1)).comp
        (ZMod.ringEquivCongr hQ_eq).toRingHom =
        ZMod.castHom (Finset.dvd_prod_of_mem (id : ℕ → ℕ) p.2) (ZMod p.1) :=
      RingHom.ext_zmod _ _
    exact RingHom.congr_fun h1 x
  let eΩ : Ω ≃ Π p : S, (G' → ZMod p.1) :=
    { toFun := fun ω p g => eZ (ω g) p
      invFun := fun f g => eZ.symm (fun p => f p g)
      left_inv := fun ω => by ext g; simp
      right_inv := fun f => by ext p g; simp }
  let eval_local : ℕ → Π p : S, (G' → ZMod p.1) → MonoidAlgebra (ZMod p.1) G :=
    fun n p v => MonoidAlgebra.single 1 ((n : ZMod p.1) - ∑ g, v g) +
      ∑ g : G', MonoidAlgebra.single g.1 (v g)
  let ind_single : ℕ → Π p : S, (G' → ZMod p.1) → ℝ :=
    fun n p v => if (ψ p (eval_local n p v)).det = 0 then 1 else 0
  have hind_sum_p : ∀ (n : ℕ) (p : S),
      ∑ v : (G' → ZMod p.1), ind_single n p v =
        q_prob p * (Fintype.card (G' → ZMod p.1) : ℝ) := by
    intro n p
    have hcard := uniform_fiber_det_zero_card p.1 (hS_prop p.1 p.2).1 r
      (hS_prop p.1 p.2).2.2.2 (ψ p) (hψ_surj p) (hψ_sum p) (n : ZMod p.1)
    have hcard_r : (Nat.card { v : (G' → ZMod p.1) // (ψ p (eval_local n p v)).det = 0 } : ℝ) *
        (Nat.card (Matrix (Fin r) (Fin r) (ZMod p.1)) : ℝ) =
        (Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p.1) // A.det = 0 } : ℝ) *
        (Nat.card (G' → ZMod p.1) : ℝ) := by
      exact_mod_cast hcard
    have hmat_card : (Nat.card (Matrix (Fin r) (Fin r) (ZMod p.1)) : ℝ) = (p.1 : ℝ) ^ (r * r) := by
      rw [Nat.card_eq_fintype_card]
      rw [show Fintype.card (Matrix (Fin r) (Fin r) (ZMod p.1)) =
        Fintype.card (Fin r → Fin r → ZMod p.1) from Fintype.card_congr (Equiv.refl _)]
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
      push_cast; rfl
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr (hS_prop p.1 p.2).1.pos
    have hmat_pos : (0 : ℝ) < (p.1 : ℝ) ^ (r * r) := pow_pos hp_pos _
    have hsum_eq : ∑ v : (G' → ZMod p.1), ind_single n p v =
        (Nat.card { v : (G' → ZMod p.1) // (ψ p (eval_local n p v)).det = 0 } : ℝ) := by
      rw [Nat.card_eq_fintype_card]
      simp [ind_single, Finset.sum_ite, Finset.filter_eq', Fintype.card_subtype]
    rw [hsum_eq, ← Nat.card_eq_fintype_card (α := G' → ZMod p.1)]
    rw [hmat_card] at hcard_r
    dsimp [q_prob]
    rw [div_mul_eq_mul_div, eq_div_iff hmat_pos.ne']
    exact hcard_r
  let rem_a : (G → ℕ) → Ω := fun a g => (a g.1 : ZMod Q)
  haveI := cubeGoodQ_finite G Q hQ_pos d
  haveI := cubeGoodQ_finite G Q hQ_pos e
  letI := Fintype.ofFinite (cubeGoodQ G Q d)
  letI := Fintype.ofFinite (cubeGoodQ G Q e)
  let ind_pair : Π p : S, (G' → ZMod p.1) × (G' → ZMod p.1) → ℝ := fun p ⟨v1, v2⟩ =>
    if (ψ p (eval_local d p v1)).det = 0 ∨ (ψ p (eval_local e p v2)).det = 0 then 1 else 0
  let r_prob : S → ℝ := fun p => 2 * q_prob p - (q_prob p) ^ 2
  let μ2 : ℝ := ∑ p : S, r_prob p
  have hind_pair_sum : ∀ p : S,
      ∑ v : (G' → ZMod p.1) × (G' → ZMod p.1), ind_pair p v =
        r_prob p * (Fintype.card ((G' → ZMod p.1) × (G' → ZMod p.1)) : ℝ) := by
    intro p
    have h_comp : ∀ v1 v2 : (G' → ZMod p.1),
        (1 - ind_pair p (v1, v2)) = (1 - ind_single d p v1) * (1 - ind_single e p v2) := by
      intro v1 v2
      dsimp [ind_pair, ind_single]
      split_ifs <;> norm_num <;> tauto
    have h_sum_comp : (∑ v : (G' → ZMod p.1) × (G' → ZMod p.1), (1 - ind_pair p v)) =
        (∑ v1 : (G' → ZMod p.1), (1 - ind_single d p v1)) *
          (∑ v2 : (G' → ZMod p.1), (1 - ind_single e p v2)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [h_comp]
      rw [Finset.sum_mul_sum]
    have h1d : (∑ v1 : (G' → ZMod p.1), (1 - ind_single d p v1)) =
        (1 - q_prob p) * (Fintype.card (G' → ZMod p.1) : ℝ) := by
      rw [Finset.sum_sub_distrib, hind_sum_p d p]
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h1e : (∑ v2 : (G' → ZMod p.1), (1 - ind_single e p v2)) =
        (1 - q_prob p) * (Fintype.card (G' → ZMod p.1) : ℝ) := by
      rw [Finset.sum_sub_distrib, hind_sum_p e p]
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [Finset.sum_sub_distrib] at h_sum_comp
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul] at h_sum_comp
    rw [h1d, h1e] at h_sum_comp
    rw [Fintype.card_prod]
    push_cast at h_sum_comp ⊢
    dsimp [r_prob]
    linarith
  have hr_ge : ∀ p : S, (9 / 5) * q_prob p ≤ r_prob p ∧ r_prob p ≤ 2 * q_prob p := by
    intro p
    have hp10 : (10 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (hS_prop p.1 p.2).2.2.1
    have hq_le : q_prob p ≤ 11 / 100 := by
      have := (hq_bounds p).2
      have : 11 / (10 * (p.1 : ℝ)) ≤ 11 / 100 := by
        gcongr; linarith
      linarith
    have hq0 : 0 ≤ q_prob p := by
      have hp0 : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr (hS_prop p.1 p.2).1.pos
      have h1 : (0 : ℝ) < 1 / (p.1 : ℝ) := div_pos one_pos hp0
      linarith [(hq_bounds p).1]
    dsimp [r_prob]
    constructor <;> nlinarith
  have hμ2_bounds : 9 / 5 * μ1 ≤ μ2 ∧ μ2 ≤ 2 * μ1 := by
    dsimp [μ2, μ1]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun p _ => (hr_ge p).1,
      Finset.sum_le_sum fun p _ => (hr_ge p).2⟩
  have hμ2_pos : 0 < μ2 := by linarith
  let eΩ2 : Ω × Ω ≃ Π p : S, ((G' → ZMod p.1) × (G' → ZMod p.1)) :=
    { toFun := fun ⟨ω1, ω2⟩ p => (eΩ ω1 p, eΩ ω2 p)
      invFun := fun f => (eΩ.symm (fun p => (f p).1), eΩ.symm (fun p => (f p).2))
      left_inv := fun ⟨ω1, ω2⟩ => by ext <;> simp
      right_inv := fun f => by ext p <;> simp }
  have hind2_01 : ∀ p (w : (G' → ZMod p.1) × (G' → ZMod p.1)),
      ind_pair p w = 0 ∨ ind_pair p w = 1 := fun p w => by
    dsimp [ind_pair]; split_ifs <;> simp
  have hr_nonneg : ∀ p : S, 0 ≤ r_prob p := fun p => by
    have hp0 : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr (hS_prop p.1 p.2).1.pos
    have h1 : (0 : ℝ) < 1 / (p.1 : ℝ) := div_pos one_pos hp0
    linarith [(hr_ge p).1, (hq_bounds p).1]
  have hΩ2_markov : (Nat.card { ω : Ω × Ω //
      ∑ p : S, ind_pair p (eΩ ω.1 p, eΩ ω.2 p) < 7 / 5 * μ1 } : ℝ) ≤
      (14 / μ1) * (Fintype.card Ω : ℝ) ^ 2 := by
    have h_raw := pi_indicator_lower_markov
      (fun p : S => (G' → ZMod p.1) × (G' → ZMod p.1)) eΩ2 ind_pair r_prob μ1 μ2
      hind2_01 hr_nonneg rfl hμ1_pos hμ2_bounds hind_pair_sum
    have hΩ2_card : (Fintype.card (Ω × Ω) : ℝ) = (Fintype.card Ω : ℝ) ^ 2 := by
      rw [Fintype.card_prod]; push_cast; ring
    rw [hΩ2_card] at h_raw
    exact h_raw
  -- Relate bad (conv b c) to ind_pair
  have h_bad_conv_eq : ∀ (b c : G → ℕ), OMA.S_arxiv_1808_02331_c2.grade b = d → OMA.S_arxiv_1808_02331_c2.grade c = e →
      bad (fun x => ∑ y, b y * c (y⁻¹ * x)) =
        ∑ p : S, ind_pair p (eΩ (rem_a b) p, eΩ (rem_a c) p) := by
    intro b c hb hc
    dsimp [bad, ind_pair]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hb_proj : ∀ g : G', eΩ (rem_a b) p g = (b g.1 : ZMod p.1) := fun g => by
      dsimp [eΩ, rem_a]; rw [heZ_apply, map_natCast]
    have hc_proj : ∀ g : G', eΩ (rem_a c) p g = (c g.1 : ZMod p.1) := fun g => by
      dsimp [eΩ, rem_a]; rw [heZ_apply, map_natCast]
    have hb_eq : (∑ g : G, MonoidAlgebra.single g (b g : ZMod p.1)) =
        eval_local d p (eΩ (rem_a b) p) := by
      rw [monoidAlgebra_eval_local_eq b d hb p.1]
      simp only [eval_local]
      congr 1
      · congr 2; exact Finset.sum_congr rfl fun g _ => (hb_proj g).symm
      · exact Finset.sum_congr rfl fun g _ => by rw [hb_proj]
    have hc_eq : (∑ g : G, MonoidAlgebra.single g (c g : ZMod p.1)) =
        eval_local e p (eΩ (rem_a c) p) := by
      rw [monoidAlgebra_eval_local_eq c e hc p.1]
      simp only [eval_local]
      congr 1
      · congr 2; exact Finset.sum_congr rfl fun g _ => (hc_proj g).symm
      · exact Finset.sum_congr rfl fun g _ => by rw [hc_proj]
    rw [modAlg_conv, hb_eq, hc_eq, map_mul, Matrix.det_mul]
    simp [mul_eq_zero]
  -- Combine cubes and boundaries for Bd x Be
  let Bd := { b : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade b = d }
  let Be := { c : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade c = e }
  haveI : Finite Bd := by
    refine Finite.of_injective (fun a : Bd => fun g : G => (⟨a.1 g, by
      have h1 : a.1 g ≤ ∑ x, a.1 x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
      have h2 := a.2; dsimp [OMA.S_arxiv_1808_02331_c2.grade] at h2; omega⟩ : Fin (d + 1))) (fun a1 a2 h => by
        ext1; ext g; exact congr_arg Fin.val (congr_fun h g))
  haveI : Finite Be := by
    refine Finite.of_injective (fun a : Be => fun g : G => (⟨a.1 g, by
      have h1 : a.1 g ≤ ∑ x, a.1 x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
      have h2 := a.2; dsimp [OMA.S_arxiv_1808_02331_c2.grade] at h2; omega⟩ : Fin (e + 1))) (fun a1 a2 h => by
        ext1; ext g; exact congr_arg Fin.val (congr_fun h g))
  letI : Fintype Bd := Fintype.ofFinite Bd
  letI : Fintype Be := Fintype.ofFinite Be
  let S_pair_bad : Finset (Bd × Be) := Finset.univ.filter
    (fun bc => bad (fun x => ∑ y, bc.1.1 y * bc.2.1 (y⁻¹ * x)) < 7 / 5 * μ1)
  let S_pair_cubes : Finset (Bd × Be) := S_pair_bad.filter
    (fun bc => (∃ p1 : cubeGoodQ G Q d × Ω, cubeMk G Q hQ_pos d p1 = bc.1) ∧
      (∃ p2 : cubeGoodQ G Q e × Ω, cubeMk G Q hQ_pos e p2 = bc.2))
  let S_pair_bdry1 : Finset (Bd × Be) := S_pair_bad.filter
    (fun bc => ¬ ∃ p1 : cubeGoodQ G Q d × Ω, cubeMk G Q hQ_pos d p1 = bc.1)
  let S_pair_bdry2 : Finset (Bd × Be) := S_pair_bad.filter
    (fun bc => ¬ ∃ p2 : cubeGoodQ G Q e × Ω, cubeMk G Q hQ_pos e p2 = bc.2)
  have h_pair_split : S_pair_bad.card ≤ S_pair_cubes.card + S_pair_bdry1.card + S_pair_bdry2.card := by
    have hsub : S_pair_bad ⊆ S_pair_cubes ∪ S_pair_bdry1 ∪ S_pair_bdry2 := by
      intro bc hbc
      by_cases h1 : ∃ p1 : cubeGoodQ G Q d × Ω, cubeMk G Q hQ_pos d p1 = bc.1
      · by_cases h2 : ∃ p2 : cubeGoodQ G Q e × Ω, cubeMk G Q hQ_pos e p2 = bc.2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbc, h1, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbc, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbc, h1⟩))
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h_pcubes_le : (S_pair_cubes.card : ℝ) ≤ (14 / μ1) * (Nat.card Bd : ℝ) * (Nat.card Be : ℝ) := by
    let Ω2_bad := { ω : Ω × Ω // ∑ p : S, ind_pair p (eΩ ω.1 p, eΩ ω.2 p) < 7 / 5 * μ1 }
    have h_sub : ∀ bc ∈ S_pair_cubes,
        ∃ p : (cubeGoodQ G Q d × cubeGoodQ G Q e) × Ω2_bad,
          (cubeMk G Q hQ_pos d (p.1.1, p.2.1.1), cubeMk G Q hQ_pos e (p.1.2, p.2.1.2)) = bc := by
      intro bc hbc
      have hmem := Finset.mem_filter.mp hbc
      obtain ⟨⟨⟨q1, ω1⟩, h1⟩, ⟨⟨q2, ω2⟩, h2⟩⟩ := hmem.2
      have hbad : bad (fun x => ∑ y, bc.1.1 y * bc.2.1 (y⁻¹ * x)) < 7 / 5 * μ1 :=
        (Finset.mem_filter.mp hmem.1).2
      have hω_bad : ∑ p : S, ind_pair p (eΩ ω1 p, eΩ ω2 p) < 7 / 5 * μ1 := by
        have hr1 := cubeMk_rem G Q hQ_pos d q1 ω1
        have hr2 := cubeMk_rem G Q hQ_pos e q2 ω2
        change rem_a (cubeMk G Q hQ_pos d (q1, ω1)).1 = ω1 at hr1
        change rem_a (cubeMk G Q hQ_pos e (q2, ω2)).1 = ω2 at hr2
        rw [← hr1, ← hr2, h1, h2, ← h_bad_conv_eq bc.1.1 bc.2.1 bc.1.2 bc.2.2]
        exact hbad
      exact ⟨⟨(q1, q2), ⟨(ω1, ω2), hω_bad⟩⟩, Prod.ext h1 h2⟩
    choose g hg using fun bc : S_pair_cubes => h_sub bc.1 bc.2
    have hg_inj : Function.Injective g := by
      intro x1 x2 heq
      ext1
      rw [← hg x1, ← hg x2, heq]
    have h_card_nat : S_pair_cubes.card ≤
        Fintype.card (cubeGoodQ G Q d) * Fintype.card (cubeGoodQ G Q e) * Nat.card Ω2_bad := by
      calc S_pair_cubes.card = Fintype.card S_pair_cubes := (Fintype.card_coe S_pair_cubes).symm
        _ ≤ Fintype.card ((cubeGoodQ G Q d × cubeGoodQ G Q e) × Ω2_bad) := Fintype.card_le_of_injective g hg_inj
        _ = Fintype.card (cubeGoodQ G Q d) * Fintype.card (cubeGoodQ G Q e) * Nat.card Ω2_bad := by
            rw [Fintype.card_prod, Fintype.card_prod, Nat.card_eq_fintype_card]
    have hGoodQ_d : (Fintype.card (cubeGoodQ G Q d) : ℝ) * (Fintype.card Ω : ℝ) ≤ (Nat.card Bd : ℝ) := by
      exact_mod_cast (by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_prod]
        exact Fintype.card_le_of_injective (cubeMk G Q hQ_pos d) (cubeMk_inj G Q hQ_pos d))
    have hGoodQ_e : (Fintype.card (cubeGoodQ G Q e) : ℝ) * (Fintype.card Ω : ℝ) ≤ (Nat.card Be : ℝ) := by
      exact_mod_cast (by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_prod]
        exact Fintype.card_le_of_injective (cubeMk G Q hQ_pos e) (cubeMk_inj G Q hQ_pos e))
    have h1 : (S_pair_cubes.card : ℝ) ≤
        (Fintype.card (cubeGoodQ G Q d) : ℝ) * (Fintype.card (cubeGoodQ G Q e) : ℝ) * (Nat.card Ω2_bad : ℝ) := by
      exact_mod_cast h_card_nat
    calc (S_pair_cubes.card : ℝ)
        ≤ (Fintype.card (cubeGoodQ G Q d) : ℝ) * (Fintype.card (cubeGoodQ G Q e) : ℝ) * (Nat.card Ω2_bad : ℝ) := h1
      _ ≤ (Fintype.card (cubeGoodQ G Q d) : ℝ) * (Fintype.card (cubeGoodQ G Q e) : ℝ) *
            ((14 / μ1) * (Fintype.card Ω : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hΩ2_markov (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (14 / μ1) * ((Fintype.card (cubeGoodQ G Q d) : ℝ) * (Fintype.card Ω : ℝ)) *
            ((Fintype.card (cubeGoodQ G Q e) : ℝ) * (Fintype.card Ω : ℝ)) := by ring
      _ ≤ (14 / μ1) * (Nat.card Bd : ℝ) * (Nat.card Be : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hGoodQ_d (div_nonneg (by norm_num) hμ1_pos.le))
            hGoodQ_e (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (mul_nonneg (div_nonneg (by norm_num) hμ1_pos.le) (Nat.cast_nonneg _))
  have h_bdry1_le : (S_pair_bdry1.card : ℝ) ≤
      ((m ^ 2 * Q : ℝ) / min d e) * (Nat.card Bd : ℝ) * (Nat.card Be : ℝ) := by
    let B_b1 := { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ a 1 < (m - 1) * Q }
    haveI : Finite B_b1 := by
      refine Finite.of_injective (fun a : B_b1 => fun g : G => (⟨a.1 g, by
        have h1 : a.1 g ≤ ∑ x, a.1 x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
        have h2 := a.2.1; dsimp [OMA.S_arxiv_1808_02331_c2.grade] at h2; omega⟩ : Fin (d + 1))) (fun a1 a2 h => by
          ext1; ext g; exact congr_arg Fin.val (congr_fun h g))
    letI : Fintype B_b1 := Fintype.ofFinite B_b1
    let f1 : S_pair_bdry1 → B_b1 × Be := fun bc =>
      ⟨⟨bc.1.1.1, bc.1.1.2, cubeMk_not_in_range G Q hQ_pos d bc.1.1 (not_exists.mp (Finset.mem_filter.mp bc.2).2)⟩, bc.1.2⟩
    have hf1_inj : Function.Injective f1 := by
      intro x1 x2 heq
      ext1
      have h1 : x1.1.1.1 = x2.1.1.1 := congr_arg (fun p : B_b1 × Be => p.1.1) heq
      have h2 : x1.1.2 = x2.1.2 := congr_arg (fun p : B_b1 × Be => p.2) heq
      exact Prod.ext (Subtype.ext h1) h2
    have hcard_le : S_pair_bdry1.card ≤ Nat.card B_b1 * Nat.card Be := by
      rw [← Fintype.card_coe S_pair_bdry1, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ← Fintype.card_prod]
      exact Fintype.card_le_of_injective f1 hf1_inj
    have h_b1_bound := card_grade_boundary_le G d ((m - 1) * Q)
    have hm2 : 2 ≤ m := Fintype.one_lt_card
    have hm1_cast : (((m - 1) * Q : ℕ) : ℝ) = ((m : ℝ) - 1) * (Q : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have h_b1_r : (Nat.card B_b1 : ℝ) ≤
        ((m : ℝ) - 1) ^ 2 * (Q : ℝ) / ((d : ℝ) + (m : ℝ) - 1) * (Nat.card Bd : ℝ) := by
      refine le_trans h_b1_bound (le_of_eq ?_)
      change (((m - 1) * Q : ℕ) : ℝ) * ((m : ℝ) - 1) / ((d : ℝ) + (m : ℝ) - 1) * (Nat.card Bd : ℝ) = _
      rw [hm1_cast]
      ring
    have h_coeff : ((m : ℝ) - 1) ^ 2 * (Q : ℝ) / ((d : ℝ) + (m : ℝ) - 1) ≤ (m ^ 2 * Q : ℝ) / min d e := by
      have hmin_pos : (0 : ℝ) < min (d : ℝ) (e : ℝ) := lt_min (Nat.cast_pos.mpr hd_pos) (Nat.cast_pos.mpr he_pos)
      have hdm_pos : (0 : ℝ) < (d : ℝ) + (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) + (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + m)
        linarith
      rw [Nat.cast_min, div_le_div_iff₀ hdm_pos hmin_pos]
      have hm1_sq : ((m : ℝ) - 1) ^ 2 ≤ (m : ℝ) ^ 2 := by
        have hm0 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        nlinarith only [hm0]
      have hmin_le : min (d : ℝ) (e : ℝ) ≤ (d : ℝ) + (m : ℝ) - 1 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        exact le_trans (min_le_left _ _) (by linarith)
      have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := by positivity
      calc ((m : ℝ) - 1) ^ 2 * (Q : ℝ) * min (d : ℝ) (e : ℝ)
          ≤ (m : ℝ) ^ 2 * (Q : ℝ) * min (d : ℝ) (e : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm1_sq hQ0) hmin_pos.le
        _ ≤ (m : ℝ) ^ 2 * (Q : ℝ) * ((d : ℝ) + (m : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hmin_le (mul_nonneg (sq_nonneg _) hQ0)
    calc (S_pair_bdry1.card : ℝ)
        ≤ (Nat.card B_b1 : ℝ) * (Nat.card Be : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (((m : ℝ) - 1) ^ 2 * (Q : ℝ) / ((d : ℝ) + (m : ℝ) - 1) * (Nat.card Bd : ℝ)) *
            (Nat.card Be : ℝ) := by gcongr
      _ ≤ ((m ^ 2 * Q : ℝ) / min d e * (Nat.card Bd : ℝ)) * (Nat.card Be : ℝ) := by
          gcongr
      _ = (m ^ 2 * Q : ℝ) / min d e * (Nat.card Bd : ℝ) * (Nat.card Be : ℝ) := by ring
  have h_bdry2_le : (S_pair_bdry2.card : ℝ) ≤
      ((m ^ 2 * Q : ℝ) / min d e) * (Nat.card Bd : ℝ) * (Nat.card Be : ℝ) := by
    let B_b2 := { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = e ∧ a 1 < (m - 1) * Q }
    haveI : Finite B_b2 := by
      refine Finite.of_injective (fun a : B_b2 => fun g : G => (⟨a.1 g, by
        have h1 : a.1 g ≤ ∑ x, a.1 x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
        have h2 := a.2.1; dsimp [OMA.S_arxiv_1808_02331_c2.grade] at h2; omega⟩ : Fin (e + 1))) (fun a1 a2 h => by
          ext1; ext g; exact congr_arg Fin.val (congr_fun h g))
    letI : Fintype B_b2 := Fintype.ofFinite B_b2
    let f2 : S_pair_bdry2 → Bd × B_b2 := fun bc =>
      ⟨bc.1.1, ⟨bc.1.2.1, bc.1.2.2, cubeMk_not_in_range G Q hQ_pos e bc.1.2 (not_exists.mp (Finset.mem_filter.mp bc.2).2)⟩⟩
    have hf2_inj : Function.Injective f2 := by
      intro x1 x2 heq
      ext1
      have h1 : x1.1.1 = x2.1.1 := congr_arg (fun p : Bd × B_b2 => p.1) heq
      have h2 : x1.1.2.1 = x2.1.2.1 := congr_arg (fun p : Bd × B_b2 => p.2.1) heq
      exact Prod.ext h1 (Subtype.ext h2)
    have hcard_le : S_pair_bdry2.card ≤ Nat.card Bd * Nat.card B_b2 := by
      rw [← Fintype.card_coe S_pair_bdry2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ← Fintype.card_prod]
      exact Fintype.card_le_of_injective f2 hf2_inj
    have h_b2_bound := card_grade_boundary_le G e ((m - 1) * Q)
    have hm2 : 2 ≤ m := Fintype.one_lt_card
    have hm1_cast : (((m - 1) * Q : ℕ) : ℝ) = ((m : ℝ) - 1) * (Q : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have h_b2_r : (Nat.card B_b2 : ℝ) ≤
        ((m : ℝ) - 1) ^ 2 * (Q : ℝ) / ((e : ℝ) + (m : ℝ) - 1) * (Nat.card Be : ℝ) := by
      refine le_trans h_b2_bound (le_of_eq ?_)
      change (((m - 1) * Q : ℕ) : ℝ) * ((m : ℝ) - 1) / ((e : ℝ) + (m : ℝ) - 1) * (Nat.card Be : ℝ) = _
      rw [hm1_cast]
      ring
    have h_coeff : ((m : ℝ) - 1) ^ 2 * (Q : ℝ) / ((e : ℝ) + (m : ℝ) - 1) ≤ (m ^ 2 * Q : ℝ) / min d e := by
      have hmin_pos : (0 : ℝ) < min (d : ℝ) (e : ℝ) := lt_min (Nat.cast_pos.mpr hd_pos) (Nat.cast_pos.mpr he_pos)
      have hem_pos : (0 : ℝ) < (e : ℝ) + (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (e : ℝ) + (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ e + m)
        linarith
      rw [Nat.cast_min, div_le_div_iff₀ hem_pos hmin_pos]
      have hm1_sq : ((m : ℝ) - 1) ^ 2 ≤ (m : ℝ) ^ 2 := by
        have hm0 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        nlinarith only [hm0]
      have hmin_le : min (d : ℝ) (e : ℝ) ≤ (e : ℝ) + (m : ℝ) - 1 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        exact le_trans (min_le_right _ _) (by linarith)
      have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := by positivity
      calc ((m : ℝ) - 1) ^ 2 * (Q : ℝ) * min (d : ℝ) (e : ℝ)
          ≤ (m : ℝ) ^ 2 * (Q : ℝ) * min (d : ℝ) (e : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm1_sq hQ0) hmin_pos.le
        _ ≤ (m : ℝ) ^ 2 * (Q : ℝ) * ((e : ℝ) + (m : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hmin_le (mul_nonneg (sq_nonneg _) hQ0)
    calc (S_pair_bdry2.card : ℝ)
        ≤ (Nat.card Bd : ℝ) * (Nat.card B_b2 : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (Nat.card Bd : ℝ) *
            (((m : ℝ) - 1) ^ 2 * (Q : ℝ) / ((e : ℝ) + (m : ℝ) - 1) * (Nat.card Be : ℝ)) := by
          gcongr
      _ ≤ (Nat.card Bd : ℝ) * ((m ^ 2 * Q : ℝ) / min d e * (Nat.card Be : ℝ)) := by
          gcongr
      _ = (m ^ 2 * Q : ℝ) / min d e * (Nat.card Bd : ℝ) * (Nat.card Be : ℝ) := by ring
  have h_tot_card : (Nat.card { bc : Bd × Be //
      bad (fun x => ∑ y, bc.1.1 y * bc.2.1 (y⁻¹ * x)) < 7 / 5 * μ1 } : ℝ) =
      (S_pair_bad.card : ℝ) := by
    have heqv : { bc : Bd × Be // bad (fun x => ∑ y, bc.1.1 y * bc.2.1 (y⁻¹ * x)) < 7 / 5 * μ1 } ≃
        S_pair_bad :=
      { toFun := fun bc => ⟨bc.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bc.2⟩⟩
        invFun := fun bc => ⟨bc.1, (Finset.mem_filter.mp bc.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  have h_split_r : (S_pair_bad.card : ℝ) ≤
      (S_pair_cubes.card : ℝ) + (S_pair_bdry1.card : ℝ) + (S_pair_bdry2.card : ℝ) := by
    exact_mod_cast h_pair_split
  rw [h_tot_card]
  dsimp only [m, Bd, Be] at h_pcubes_le h_bdry1_le h_bdry2_le ⊢
  rw [Nat.cast_min] at h_bdry1_le h_bdry2_le ⊢
  have h_alg :
      14 / μ1 * (Nat.card { b : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade b = d } : ℝ) *
        (Nat.card { c : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade c = e } : ℝ) +
      ((Fintype.card G : ℝ) ^ 2 * (Q : ℝ) / (min d e : ℝ)) *
        (Nat.card { b : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade b = d } : ℝ) *
        (Nat.card { c : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade c = e } : ℝ) +
      ((Fintype.card G : ℝ) ^ 2 * (Q : ℝ) / (min d e : ℝ)) *
        (Nat.card { b : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade b = d } : ℝ) *
        (Nat.card { c : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade c = e } : ℝ) =
      (14 / μ1 + 2 * ((Fintype.card G : ℝ) ^ 2 * (Q : ℝ)) / (min d e : ℝ)) *
        (Nat.card { b : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade b = d } : ℝ) *
        (Nat.card { c : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade c = e } : ℝ) := by ring
  linarith

lemma cube_chebyshev_bounds {G : Type} [Group G] [Fintype G] [Nontrivial G]
    (r : ℕ) (hr : 0 < r)
    (S : Finset ℕ) (hS_ne : S.Nonempty)
    (hS_prop : ∀ p ∈ S, p.Prime ∧ 10 * r ≤ p ∧ 10 ≤ p ∧ ¬ p ∣ Fintype.card G)
    (ψ : Π p : S, MonoidAlgebra (ZMod p.1) G →+* Matrix (Fin r) (Fin r) (ZMod p.1))
    (hψ_surj : ∀ p : S, Function.Surjective (ψ p))
    (hψ_sum : ∀ p : S, ψ p (∑ g : G, MonoidAlgebra.single g (1 : ZMod p.1)) = 0) :
    let Q := ∏ p ∈ S, p
    let μ1 : ℝ := ∑ p : S,
      (Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p.1) // A.det = 0 } : ℝ) /
        (p.1 : ℝ) ^ (r * r)
    let bad : (G → ℕ) → ℝ := fun a => ∑ p : S,
      if (ψ p (∑ g : G, MonoidAlgebra.single g (a g : ZMod p.1))).det = 0 then (1 : ℝ) else 0
    (∑ p ∈ S, (1 / (p : ℝ)) ≤ μ1 ∧ μ1 ≤ (11 / 10) * ∑ p ∈ S, (1 / (p : ℝ))) ∧
    (∀ d : ℕ, 1 ≤ d →
      (Nat.card { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d ∧ 7 / 5 * μ1 ≤ bad a } : ℝ) ≤
        (25 / (4 * μ1) + ((Fintype.card G) ^ 2 * Q : ℝ) / d) *
          (Nat.card { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = d } : ℝ)) ∧
    (∀ d e : ℕ, 1 ≤ d → 1 ≤ e →
      (Nat.card { bc : { b : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade b = d } ×
          { c : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade c = e } //
        bad (fun x => ∑ y, bc.1.1 y * bc.2.1 (y⁻¹ * x)) < 7 / 5 * μ1 } : ℝ) ≤
        (14 / μ1 + 2 * ((Fintype.card G) ^ 2 * Q : ℝ) / min d e) *
          (Nat.card { b : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade b = d } : ℝ) *
          (Nat.card { c : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade c = e } : ℝ)) := by
  classical
  exact ⟨cube_mu1_bounds r hr S hS_prop,
    cube_single_bound r hr S hS_ne hS_prop ψ hψ_surj hψ_sum,
    cube_pair_bound r hr S hS_ne hS_prop ψ hψ_surj hψ_sum⟩

/-! Section 5: Main theorem -/

end OMA.P_arxiv_1808_02331_c2

open OMA.P_arxiv_1808_02331_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1808_02331_c2.main := by
  classical
  intro G _ _ _ k ε hε
  obtain ⟨K, _, _, r, hr, N, hN_pos, h_red⟩ := exists_numberField_reduction G
  let m := Fintype.card G
  have hm2 : 2 ≤ m := Fintype.one_lt_card
  let M_target : ℝ := (100 * (2 ^ k : ℝ) + 20) / ε
  have hM_pos : 0 < M_target := by positivity
  let B0 : ℕ := max (10 * r) (max 10 (m + 1))
  let N_prod : ℕ := N * m
  have hNprod_pos : 0 < N_prod := Nat.mul_pos hN_pos Fintype.card_pos
  obtain ⟨S, hS_prop, hS_sum⟩ := exists_finset_primes_sum_ge K N_prod B0 hNprod_pos M_target
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hS_sum
    linarith
  have hS_clean : ∀ p ∈ S, p.Prime ∧ 10 * r ≤ p ∧ 10 ≤ p ∧ ¬ p ∣ m := by
    intro p hp
    obtain ⟨hp_prime, hpB0, hpNprod, _⟩ := hS_prop p hp
    have h1 : 10 * r ≤ p := le_trans (le_max_left _ _) hpB0
    have h2 : 10 ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpB0
    have h3 : ¬ p ∣ m := fun hm => hpNprod (dvd_mul_of_dvd_right hm N)
    exact ⟨hp_prime, h1, h2, h3⟩
  have h_red_S : ∀ p : S, ∃ ψ : MonoidAlgebra (ZMod p.1) G →+* Matrix (Fin r) (Fin r) (ZMod p.1),
      Function.Surjective ψ ∧ ψ (∑ g : G, MonoidAlgebra.single g (1 : ZMod p.1)) = 0 := by
    intro p
    obtain ⟨hp_prime, _, hpNprod, ⟨P, hP_prime, hP_norm⟩⟩ := hS_prop p.1 p.2
    have hpN : ¬ p.1 ∣ N := fun hN => hpNprod (dvd_mul_of_dvd_left hN m)
    exact h_red p.1 hp_prime hpN P hP_prime hP_norm
  choose ψ hψ_surj hψ_sum using h_red_S
  let Q := ∏ p ∈ S, p
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (hS_clean p hp).1.pos
  obtain ⟨hμ1_bounds, h_single_bound, h_pair_bound⟩ :=
    cube_chebyshev_bounds r hr S hS_ne hS_clean ψ hψ_surj hψ_sum
  set μ1 : ℝ := ∑ p : S,
    (Nat.card { A : Matrix (Fin r) (Fin r) (ZMod p.1) // A.det = 0 } : ℝ) /
      (p.1 : ℝ) ^ (r * r)
  have hμ1_ge : M_target ≤ μ1 := le_trans hS_sum hμ1_bounds.1
  have hμ1_pos : 0 < μ1 := lt_of_lt_of_le hM_pos hμ1_ge
  let B_nat : ℕ := max (10 * m ^ 2) (Nat.ceil ((20 * (2 ^ k + 1) * (m ^ 2 * Q : ℝ)) / ε))
  have hB_pos : (0 : ℝ) < B_nat := by
    have : 10 * m ^ 2 ≤ B_nat := le_max_left _ _
    exact_mod_cast (by nlinarith : 0 < B_nat)
  refine ⟨B_nat, ?_⟩
  intro n hn2 hn_k hn_min
  let An := { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = n }
  let A_comp := { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = n ∧ IsComposite a }
  let bad : (G → ℕ) → ℝ := fun a => ∑ p : S,
    if (ψ p (∑ g : G, MonoidAlgebra.single g (a g : ZMod p.1))).det = 0 then (1 : ℝ) else 0
  let A_bad_single := { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = n ∧ 7 / 5 * μ1 ≤ bad a }
  haveI hAn_fin : Finite An := by
    refine Finite.of_injective (fun a : An => fun g : G => (⟨a.1 g, by
      have h1 : a.1 g ≤ ∑ x, a.1 x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
      have h2 := a.2; dsimp [OMA.S_arxiv_1808_02331_c2.grade] at h2; omega⟩ : Fin (n + 1))) (fun a1 a2 h => by
        ext1; ext g; exact congr_arg Fin.val (congr_fun h g))
  haveI hAcomp_fin : Finite A_comp :=
    Finite.of_injective (fun a : A_comp => (⟨a.1, a.2.1⟩ : An)) (fun _ _ h =>
      Subtype.ext (congr_arg (fun x : An => x.1) h))
  haveI hAbad_fin : Finite A_bad_single :=
    Finite.of_injective (fun a : A_bad_single => (⟨a.1, a.2.1⟩ : An)) (fun _ _ h =>
      Subtype.ext (congr_arg (fun x : An => x.1) h))
  letI := Fintype.ofFinite An
  letI := Fintype.ofFinite A_comp
  letI := Fintype.ofFinite A_bad_single
  have hAn_pos : (0 : ℝ) < (Nat.card An : ℝ) := by
    rw [card_grade_eq_choose]
    have h1 : m - 1 ≤ n + m - 1 := by omega
    exact_mod_cast Nat.choose_pos h1
  let divs : Finset ℕ := n.divisors.filter (fun d => 2 ≤ d ∧ 2 ≤ n / d)
  let pair_bad_set : Π d ∈ divs, Finset { a : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade a = n } := fun d _ =>
    let Bd := { b : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade b = d }
    let Be := { c : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade c = n / d }
    Finset.univ.filter (fun a : An => ∃ bc : Bd × Be,
      (∀ x, a.1 x = ∑ y, bc.1.1 y * bc.2.1 (y⁻¹ * x)) ∧ bad a.1 < 7 / 5 * μ1)
  have h_comp_cover : (Nat.card A_comp : ℝ) ≤ (Nat.card A_bad_single : ℝ) +
      ∑ d : divs, ((pair_bad_set d.1 d.2).card : ℝ) := by
    let S_comp : Finset An := Finset.univ.filter (fun a : An => IsComposite a.1)
    have hcard_comp : Nat.card A_comp = S_comp.card := by
      have heqv : A_comp ≃ S_comp :=
        { toFun := fun a => ⟨⟨a.1, a.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2.2⟩⟩
          invFun := fun a => ⟨a.1.1, a.1.2, (Finset.mem_filter.mp a.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe]
    let S_bad : Finset An := Finset.univ.filter (fun a : An => 7 / 5 * μ1 ≤ bad a.1)
    have hcard_bad : Nat.card A_bad_single = S_bad.card := by
      have heqv : A_bad_single ≃ S_bad :=
        { toFun := fun a => ⟨⟨a.1, a.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2.2⟩⟩
          invFun := fun a => ⟨a.1.1, a.1.2, (Finset.mem_filter.mp a.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hsub : S_comp ⊆ S_bad ∪ divs.attach.biUnion (fun d => pair_bad_set d.1 d.2) := by
      intro a ha
      rw [Finset.mem_union]
      by_cases hbad : 7 / 5 * μ1 ≤ bad a.1
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
      · right
        push_neg at hbad
        obtain ⟨b, c, hb2, hc2, hconv⟩ := (Finset.mem_filter.mp ha).2
        have hgrade_mul : OMA.S_arxiv_1808_02331_c2.grade b * OMA.S_arxiv_1808_02331_c2.grade c = n := by
          have ha_eq : a.1 = fun x => ∑ y, b y * c (y⁻¹ * x) := funext hconv
          rw [← grade_conv b c, ← ha_eq]
          exact a.2
        have hd_dvd : OMA.S_arxiv_1808_02331_c2.grade b ∣ n := ⟨OMA.S_arxiv_1808_02331_c2.grade c, hgrade_mul.symm⟩
        have hc_eq : OMA.S_arxiv_1808_02331_c2.grade c = n / OMA.S_arxiv_1808_02331_c2.grade b := by
          rw [← hgrade_mul, Nat.mul_div_cancel_left _ (by omega)]
        have hd_mem : OMA.S_arxiv_1808_02331_c2.grade b ∈ divs := by
          refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩, hb2, ?_⟩
          rw [← hc_eq]
          exact hc2
        refine Finset.mem_biUnion.mpr ⟨⟨OMA.S_arxiv_1808_02331_c2.grade b, hd_mem⟩, Finset.mem_attach _ _, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨⟨b, rfl⟩, ⟨c, hc_eq⟩⟩, hconv, hbad⟩⟩
    have hle_nat : S_comp.card ≤ S_bad.card + ∑ d : divs, (pair_bad_set d.1 d.2).card := by
      calc S_comp.card
          ≤ (S_bad ∪ divs.attach.biUnion (fun d => pair_bad_set d.1 d.2)).card :=
            Finset.card_le_card hsub
        _ ≤ S_bad.card + (divs.attach.biUnion (fun d => pair_bad_set d.1 d.2)).card :=
            Finset.card_union_le _ _
        _ ≤ S_bad.card + ∑ d ∈ divs.attach, (pair_bad_set d.1 d.2).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ = S_bad.card + ∑ d : divs, (pair_bad_set d.1 d.2).card := by
            rw [Finset.univ_eq_attach]
    rw [hcard_comp, hcard_bad]
    exact_mod_cast hle_nat
  have h_each_div : ∀ d : divs,
      ((pair_bad_set d.1 d.2).card : ℝ) ≤
        3 * (14 / μ1 + 2 * (m ^ 2 * Q : ℝ) / B_nat) * (Nat.card An : ℝ) := by
    intro ⟨d, hd⟩
    have hd_mem := Finset.mem_filter.mp hd
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_mem.1).1
    have hd2 : 2 ≤ d := hd_mem.2.1
    have he2 : 2 ≤ n / d := hd_mem.2.2
    have hde_eq : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    have hd_min : B_nat ≤ d := by
      have hp_dvd_d : d.minFac ∣ d := Nat.minFac_dvd d
      have hp_prime : d.minFac.Prime := Nat.minFac_prime (by omega)
      have hp_dvd_n : d.minFac ∣ n := dvd_trans hp_dvd_d hd_dvd
      have h1 : n.minFac ≤ d.minFac := Nat.minFac_le_of_dvd hp_prime.two_le hp_dvd_n
      have h2 : d.minFac ≤ d := Nat.minFac_le (by omega)
      omega
    have he_min : B_nat ≤ n / d := by
      have he_dvd : (n / d) ∣ n := ⟨d, by rw [mul_comm, hde_eq]⟩
      have hp_dvd_e : (n / d).minFac ∣ (n / d) := Nat.minFac_dvd (n / d)
      have hp_prime : (n / d).minFac.Prime := Nat.minFac_prime (by omega)
      have hp_dvd_n : (n / d).minFac ∣ n := dvd_trans hp_dvd_e he_dvd
      have h1 : n.minFac ≤ (n / d).minFac := Nat.minFac_le_of_dvd hp_prime.two_le hp_dvd_n
      have h2 : (n / d).minFac ≤ n / d := Nat.minFac_le (by omega)
      omega
    have hd_pos : 1 ≤ d := by omega
    have he_pos : 1 ≤ n / d := by omega
    let Bd := { b : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade b = d }
    let Be := { c : G → ℕ // OMA.S_arxiv_1808_02331_c2.grade c = n / d }
    haveI hBd_fin : Finite Bd := by
      refine Finite.of_injective (fun a : Bd => fun g : G => (⟨a.1 g, by
        have h1 : a.1 g ≤ ∑ x, a.1 x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
        have h2 := a.2; dsimp [OMA.S_arxiv_1808_02331_c2.grade] at h2; omega⟩ : Fin (d + 1))) (fun a1 a2 h => by
          ext1; ext g; exact congr_arg Fin.val (congr_fun h g))
    haveI hBe_fin : Finite Be := by
      refine Finite.of_injective (fun a : Be => fun g : G => (⟨a.1 g, by
        have h1 : a.1 g ≤ ∑ x, a.1 x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
        have h2 := a.2; dsimp [OMA.S_arxiv_1808_02331_c2.grade] at h2; omega⟩ : Fin (n / d + 1))) (fun a1 a2 h => by
          ext1; ext g; exact congr_arg Fin.val (congr_fun h g))
    have h_card_pair_le : (pair_bad_set d hd).card ≤
        Nat.card { bc : Bd × Be // bad (fun x => ∑ y, bc.1.1 y * bc.2.1 (y⁻¹ * x)) < 7 / 5 * μ1 } := by
      have h_sub : ∀ a ∈ pair_bad_set d hd,
          ∃ bc : { bc : Bd × Be // bad (fun x => ∑ y, bc.1.1 y * bc.2.1 (y⁻¹ * x)) < 7 / 5 * μ1 },
            (fun x => ∑ y, bc.1.1.1 y * bc.1.2.1 (y⁻¹ * x)) = a.1 := by
        intro a ha
        obtain ⟨bc, hconv, hbad⟩ := (Finset.mem_filter.mp ha).2
        refine ⟨⟨bc, ?_⟩, (funext hconv).symm⟩
        simpa [show (fun x => ∑ y, bc.1.1 y * bc.2.1 (y⁻¹ * x)) = a.1 from (funext hconv).symm] using hbad
      choose g hg using fun a : pair_bad_set d hd => h_sub a.1 a.2
      have hg_inj : Function.Injective g := by
        intro a1 a2 heq
        ext1; ext1
        rw [← hg a1, ← hg a2, heq]
      letI := Fintype.ofFinite Bd
      letI := Fintype.ofFinite Be
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (pair_bad_set d hd)]
      exact Fintype.card_le_of_injective g hg_inj
    have h_pb := h_pair_bound d (n / d) hd_pos he_pos
    rw [Nat.cast_min] at h_pb
    have h_min_le : (B_nat : ℝ) ≤ min (d : ℝ) ((n / d : ℕ) : ℝ) :=
      le_min (by exact_mod_cast hd_min) (by exact_mod_cast he_min)
    have h_Bnat_pos : (0 : ℝ) < B_nat := by
      have : 1 ≤ B_nat := by
        have : 10 * m ^ 2 ≤ B_nat := le_max_left _ _
        nlinarith
      exact_mod_cast this
    have h_inv_le : 2 * (m ^ 2 * Q : ℝ) / min (d : ℝ) ((n / d : ℕ) : ℝ) ≤
        2 * (m ^ 2 * Q : ℝ) / B_nat := by
      gcongr
    have h_choose_prod : (Nat.card Bd : ℝ) * (Nat.card Be : ℝ) ≤ 3 * (Nat.card An : ℝ) := by
      rw [card_grade_eq_choose G d, card_grade_eq_choose G (n / d), card_grade_eq_choose G n]
      have h1 : 10 * (m - 1 + 1) ^ 2 ≤ d := by
        have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
        rw [this]
        exact le_trans (le_max_left _ _) hd_min
      have h2 : 10 * (m - 1 + 1) ^ 2 ≤ n / d := by
        have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
        rw [this]
        exact le_trans (le_max_left _ _) he_min
      have h3 := choose_prod_le (m - 1) d (n / d) (by omega) h1 h2
      have h_eq1 : d + (m - 1) = d + m - 1 := by omega
      have h_eq2 : n / d + (m - 1) = n / d + m - 1 := by omega
      have h_eq3 : d * (n / d) + (m - 1) = n + m - 1 := by rw [hde_eq]; omega
      rw [h_eq1, h_eq2, h_eq3] at h3
      exact_mod_cast h3
    calc ((pair_bad_set d hd).card : ℝ)
        ≤ (Nat.card { bc : Bd × Be //
            bad (fun x => ∑ y, bc.1.1 y * bc.2.1 (y⁻¹ * x)) < 7 / 5 * μ1 } : ℝ) := by
          exact_mod_cast h_card_pair_le
      _ ≤ (14 / μ1 + 2 * (m ^ 2 * Q : ℝ) / min (d : ℝ) ((n / d : ℕ) : ℝ)) *
            (Nat.card Bd : ℝ) * (Nat.card Be : ℝ) := h_pb
      _ ≤ (14 / μ1 + 2 * (m ^ 2 * Q : ℝ) / B_nat) *
            ((Nat.card Bd : ℝ) * (Nat.card Be : ℝ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (add_le_add le_rfl h_inv_le)
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ ≤ (14 / μ1 + 2 * (m ^ 2 * Q : ℝ) / B_nat) * (3 * (Nat.card An : ℝ)) :=
          mul_le_mul_of_nonneg_left h_choose_prod
            (add_nonneg (div_nonneg (by norm_num) hμ1_pos.le)
              (div_nonneg (mul_nonneg (by norm_num) (by positivity)) hB_pos.le))
      _ = 3 * (14 / μ1 + 2 * (m ^ 2 * Q : ℝ) / B_nat) * (Nat.card An : ℝ) := by ring
  have h_divs_card : (divs.card : ℝ) ≤ (2 ^ k : ℝ) := by
    have h1 : divs.card ≤ n.divisors.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : n.divisors.card ≤ 2 ^ n.primeFactorsList.length := card_divisors_le_two_pow hn2
    have h3 : 2 ^ n.primeFactorsList.length ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hn_k
    exact_mod_cast le_trans h1 (le_trans h2 h3)
  have h_single_n : (Nat.card A_bad_single : ℝ) ≤
      (25 / (4 * μ1) + (m ^ 2 * Q : ℝ) / B_nat) * (Nat.card An : ℝ) := by
    have h1 := h_single_bound n (by omega)
    have h2 : (m ^ 2 * Q : ℝ) / n ≤ (m ^ 2 * Q : ℝ) / B_nat := by
      have hBn : (B_nat : ℝ) ≤ n := by
        have hmin_le : n.minFac ≤ n := Nat.minFac_le (by omega)
        exact_mod_cast le_trans hn_min hmin_le
      exact div_le_div_of_nonneg_left (by positivity) hB_pos hBn
    have hAn0 : 0 ≤ (Nat.card An : ℝ) := hAn_pos.le
    have h3 : 25 / (4 * μ1) + (m ^ 2 * Q : ℝ) / n ≤ 25 / (4 * μ1) + (m ^ 2 * Q : ℝ) / B_nat := by
      linarith only [h2]
    exact le_trans h1 (mul_le_mul_of_nonneg_right h3 hAn0)
  have h_sum_divs : (∑ d : divs, ((pair_bad_set d.1 d.2).card : ℝ)) ≤
      (2 ^ k : ℝ) * 3 * (14 / μ1 + 2 * (m ^ 2 * Q : ℝ) / B_nat) * (Nat.card An : ℝ) := by
    calc (∑ d : divs, ((pair_bad_set d.1 d.2).card : ℝ))
        ≤ ∑ _d : divs, (3 * (14 / μ1 + 2 * (m ^ 2 * Q : ℝ) / B_nat) * (Nat.card An : ℝ)) :=
          Finset.sum_le_sum fun d _ => h_each_div d
      _ = (divs.card : ℝ) * (3 * (14 / μ1 + 2 * (m ^ 2 * Q : ℝ) / B_nat) * (Nat.card An : ℝ)) := by
          simp [Finset.sum_const, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ (2 ^ k : ℝ) * (3 * (14 / μ1 + 2 * (m ^ 2 * Q : ℝ) / B_nat) * (Nat.card An : ℝ)) :=
          mul_le_mul_of_nonneg_right h_divs_card
            (mul_nonneg (mul_nonneg (by norm_num)
              (add_nonneg (div_nonneg (by norm_num) hμ1_pos.le)
                (div_nonneg (mul_nonneg (by norm_num) (by positivity)) hB_pos.le)))
              hAn_pos.le)
      _ = (2 ^ k : ℝ) * 3 * (14 / μ1 + 2 * (m ^ 2 * Q : ℝ) / B_nat) * (Nat.card An : ℝ) := by ring
  have h_comp_bound : (Nat.card A_comp : ℝ) ≤
      ((25 / (4 * μ1) + (2 ^ k : ℝ) * 3 * 14 / μ1) +
        (1 + 6 * (2 ^ k : ℝ)) * ((m ^ 2 * Q : ℝ) / B_nat)) * (Nat.card An : ℝ) := by
    calc (Nat.card A_comp : ℝ)
        ≤ (Nat.card A_bad_single : ℝ) + ∑ d : divs, ((pair_bad_set d.1 d.2).card : ℝ) := h_comp_cover
      _ ≤ (25 / (4 * μ1) + (m ^ 2 * Q : ℝ) / B_nat) * (Nat.card An : ℝ) +
            (2 ^ k : ℝ) * 3 * (14 / μ1 + 2 * (m ^ 2 * Q : ℝ) / B_nat) * (Nat.card An : ℝ) :=
          add_le_add h_single_n h_sum_divs
      _ = ((25 / (4 * μ1) + (2 ^ k : ℝ) * 3 * 14 / μ1) +
            (1 + 6 * (2 ^ k : ℝ)) * ((m ^ 2 * Q : ℝ) / B_nat)) * (Nat.card An : ℝ) := by ring
  have h_term1 : 25 / (4 * μ1) + (2 ^ k : ℝ) * 3 * 14 / μ1 < ε / 2 := by
    have h1 : 25 / (4 * μ1) + (2 ^ k : ℝ) * 3 * 14 / μ1 ≤ (42 * (2 ^ k : ℝ) + 7) / μ1 := by
      have : 25 / (4 * μ1) ≤ 7 / μ1 := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hμ1_pos) hμ1_pos]
        linarith
      have h2 : (2 ^ k : ℝ) * 3 * 14 / μ1 = 42 * (2 ^ k : ℝ) / μ1 := by ring
      rw [h2, add_div]
      linarith
    have h2 : (42 * (2 ^ k : ℝ) + 7) / μ1 ≤ (42 * (2 ^ k : ℝ) + 7) / M_target :=
      div_le_div_of_nonneg_left (by positivity) hM_pos hμ1_ge
    have h3 : (42 * (2 ^ k : ℝ) + 7) / M_target < ε / 2 := by
      dsimp [M_target]
      rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
      nlinarith
    exact lt_of_le_of_lt (le_trans h1 h2) h3
  have h_term2 : (1 + 6 * (2 ^ k : ℝ)) * ((m ^ 2 * Q : ℝ) / B_nat) < ε / 2 := by
    have hB_ge : (20 * (2 ^ k + 1 : ℝ) * (m ^ 2 * Q : ℝ)) / ε ≤ B_nat := by
      have := Nat.le_ceil ((20 * (2 ^ k + 1 : ℝ) * (m ^ 2 * Q : ℝ)) / ε)
      exact le_trans this (Nat.cast_le.mpr (le_max_right (10 * m ^ 2) _))
    have hB_pos : (0 : ℝ) < B_nat := by
      have : 10 * m ^ 2 ≤ B_nat := le_max_left _ _
      exact_mod_cast (by nlinarith : 0 < B_nat)
    have hdiv : (m ^ 2 * Q : ℝ) / B_nat ≤ ε / (20 * (2 ^ k + 1 : ℝ)) := by
      rw [div_le_div_iff₀ hB_pos (by positivity)]
      have h_mul := (div_le_iff₀ hε).mp hB_ge
      nlinarith
    have h1 : (1 + 6 * (2 ^ k : ℝ)) * ((m ^ 2 * Q : ℝ) / B_nat) ≤
        (1 + 6 * (2 ^ k : ℝ)) * (ε / (20 * (2 ^ k + 1 : ℝ))) := by
      gcongr
    have h2 : (1 + 6 * (2 ^ k : ℝ)) * (ε / (20 * (2 ^ k + 1 : ℝ))) < ε / 2 := by
      have h_pos : (0 : ℝ) < 20 * (2 ^ k + 1 : ℝ) := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ h_pos (by norm_num)]
      have : (1 : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have h_ratio_lt : (Nat.card A_comp : ℝ) / (Nat.card An : ℝ) < ε := by
    rw [div_lt_iff₀ hAn_pos]
    have h_sum_lt : ((25 / (4 * μ1) + (2 ^ k : ℝ) * 3 * 14 / μ1) +
        (1 + 6 * (2 ^ k : ℝ)) * ((m ^ 2 * Q : ℝ) / B_nat)) < ε := by linarith
    exact lt_of_le_of_lt h_comp_bound (mul_lt_mul_of_pos_right h_sum_lt hAn_pos)
  simpa [compositeRatio, A_comp, An] using h_ratio_lt
