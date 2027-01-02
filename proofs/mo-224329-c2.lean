import OMAStatements.S_mo_224329_c2

open OMA.S_mo_224329_c2
open Finset Polynomial

namespace OMA.P_mo_224329_c2

noncomputable def f (z : ℂ) : ℂ := 1 + 2 * (z + z⁻¹)

theorem inv_pow {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    z ^ (n - 1) = z⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, Nat.sub_add_cancel hn, hz]

theorem f_ne {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) : f z ≠ 0 := by
  intro hf
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hn (hz ▸ isIntegral_one)
  have hj := (hi.add (hi.pow (n - 1))).neg
  rw [inv_pow hn hz] at hj
  have he : -(z + z⁻¹) = algebraMap ℚ ℂ (1 / 2) := by
    unfold f at hf
    norm_num at hf ⊢
    linear_combination -hf / 2
  rw [he] at hj
  have hq := (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hj
  obtain ⟨i, hi⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have h : (i : ℚ) = 1 / 2 := hi
  have h' : (2 : ℚ) * i = 1 := by linarith
  exact (by omega : ¬ (2 : ℤ) * i = 1) (by exact_mod_cast h')

theorem closed_form (r s : ℂ) (ha : r + s = -1) (hb : r * s = 4) :
    ∀ n : ℕ, (t n : ℂ) = 2 * 2 ^ n - r ^ n - s ^ n := by
  have hr : r ^ 2 + r + 4 = 0 := by linear_combination r * ha - hb
  have hs : s ^ 2 + s + 4 = 0 := by linear_combination s * ha - hb
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | k
    · norm_num [t]
    · norm_num [t]
      linear_combination ha
    · norm_num [t]
      linear_combination hr + hs - ha
    · simp only [t, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      rw [ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
      simp only [pow_succ (_ : ℂ) (k + 2), pow_succ (_ : ℂ) (k + 1), pow_succ (_ : ℂ) k]
      linear_combination (r ^ k * (r - 2)) * hr + (s ^ k * (s - 2)) * hs

noncomputable def P (n : ℕ) : ℝ := ∏ z ∈ primitiveRoots n ℂ, ‖f z‖

theorem P_ne (n : ℕ) (hn : 0 < n) : P n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun z hz =>
    norm_ne_zero_iff.mpr (f_ne hn ((mem_primitiveRoots hn).mp hz).pow_eq_one)

theorem divisor_prod (n : ℕ) (hn : 0 < n) :
    ∏ d ∈ n.divisors, P d = (t n : ℝ) := by
  classical
  let u : ℂ := (Real.sqrt 15 : ℝ) * Complex.I
  have hu : u ^ 2 = -15 := by
    dsimp [u]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let a : ℂ := (-1 + u) / 4
  let b : ℂ := (-1 - u) / 4
  have hab : a * b = 1 := by
    dsimp [a, b]
    linear_combination -hu / 16
  have has : a + b = -1 / 2 := by dsimp [a, b]; ring
  have hc : starRingEnd ℂ a = b := by
    dsimp only [a, b, u]
    rw [map_div₀, map_add, map_neg, map_one, map_mul, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat, mul_neg, sub_eq_add_neg]
  have hclosed := closed_form (2 * a) (2 * b)
    (by linear_combination 2 * has) (by linear_combination 4 * hab) n
  have ht : (t n : ℂ) = 2 ^ n * ((a ^ n - 1) * (b ^ n - 1)) := by
    rw [hclosed, mul_pow, mul_pow]
    have h := congrArg (fun z : ℂ => z ^ n) hab
    simp only [mul_pow, one_pow] at h
    linear_combination -(2 : ℂ) ^ n * h
  have ht' : (t n : ℝ) = 2 ^ n * Complex.normSq (a ^ n - 1) := by
    apply Complex.ofReal_injective
    push_cast
    rw [ht, Complex.normSq_eq_conj_mul_self, map_sub, map_pow, hc, map_one, mul_comm (a ^ n - 1)]
  let S := nthRootsFinset n (1 : ℂ)
  have hprim := Complex.isPrimitiveRoot_exp n hn.ne'
  have hdis : (n.divisors : Set ℕ).PairwiseDisjoint (fun d => primitiveRoots d ℂ) :=
    fun x _ y _ hxy => IsPrimitiveRoot.disjoint hxy
  have hprod (v : ℂ) : ∏ z ∈ S, (v - z) = v ^ n - 1 := by
    have h := congrArg (eval v) (X_pow_sub_one_eq_prod hn hprim)
    simpa [S, eval_prod] using h.symm
  have hcard : S.card = n := hprim.card_nthRootsFinset
  simp only [P]
  rw [← Finset.prod_biUnion hdis, ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
  change ∏ z ∈ S, ‖f z‖ = _
  have he (z : ℂ) (hz : z ∈ S) : ‖f z‖ = 2 * ‖a - z‖ * ‖b - z‖ := by
    have hz' := (mem_nthRootsFinset hn (1 : ℂ)).mp hz
    have hz0 := ne_zero_of_mem_nthRootsFinset one_ne_zero hz
    have hz1 : ‖z‖ = 1 := by
      have h : ‖z‖ ^ n = 1 ^ n := by rw [← norm_pow, hz', norm_one, one_pow]
      exact (pow_left_inj₀ (norm_nonneg z) zero_le_one hn.ne').mp h
    have hh : f z * z = 2 * (a - z) * (b - z) := by
      unfold f
      field_simp
      linear_combination 2 * z * has - 2 * hab
    have h := congrArg (fun x : ℂ => ‖x‖) hh
    simpa [norm_mul, hz1, show ‖(2 : ℂ)‖ = 2 by norm_num] using h
  rw [Finset.prod_congr rfl he, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, hcard, ← norm_prod, ← norm_prod, hprod, hprod, ht']
  have hc' : starRingEnd ℂ (a ^ n - 1) = b ^ n - 1 := by
    rw [map_sub, map_pow, hc, map_one]
  rw [← hc', Complex.norm_conj, ← Complex.norm_mul_self_eq_normSq, mul_assoc]

theorem P_eq (n : ℕ) (hn : 0 < n) : P n = (N n : ℝ) := by
  have ht (k : ℕ) (hk : 0 < k) : (t k : ℝ) ≠ 0 := by
    rw [← divisor_prod k hk]
    exact Finset.prod_ne_zero_iff.mpr fun d hd => P_ne d (Nat.pos_of_mem_divisors hd)
  have h := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero P_ne ht).mp
    divisor_prod n hn
  rw [Nat.prod_divisorsAntidiagonal' (fun i j => (t j : ℝ) ^ ArithmeticFunction.moebius i)] at h
  rw [← h]
  simp [N, Rat.cast_prod, Rat.cast_zpow]

end OMA.P_mo_224329_c2

open OMA.P_mo_224329_c2

theorem OMA.solution : type_of% @OMA.S_mo_224329_c2.main := by
  classical
  intro n hn ζ hζ
  let K := CyclotomicField n ℚ
  letI : NeZero (n : ℚ) := ⟨by exact_mod_cast (NeZero.ne n)⟩
  letI : IsCyclotomicExtension {n} ℚ K :=
    CyclotomicField.isCyclotomicExtension (n := n) (K := ℚ)
  let x : NumberField.RingOfIntegers K := 1 + 2 * (ζ + ζ ^ (n - 1))
  change |Algebra.norm ℚ (x : K)| = N n ∧ (IsUnit x ↔ N n = 1)
  have hz : IsPrimitiveRoot (ζ : K) n :=
    hζ.map_of_injective (f := algebraMap (NumberField.RingOfIntegers K) K) Subtype.coe_injective
  have he : ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : K))‖ = P n := by
    rw [Algebra.norm_eq_prod_embeddings, norm_prod]
    conv_rhs => rw [P, ← Finset.prod_attach, ← Finset.univ_eq_attach]
    refine Fintype.prod_equiv
      (hz.embeddingsEquivPrimitiveRoots ℂ (cyclotomic.irreducible_rat (NeZero.pos n))) _ _ fun σ => ?_
    rw [IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe]
    have hσ := hz.map_of_injective (f := σ) σ.injective
    simp only [x, f, map_add, map_mul, map_pow, map_one, map_ofNat]
    rw [inv_pow (NeZero.pos n) hσ.pow_eq_one]
  have h : |Algebra.norm ℚ (x : K)| = N n := by
    rw [P_eq n (NeZero.pos n)] at he
    apply (Rat.cast_injective (α := ℝ))
    simpa [Complex.norm_ratCast, Rat.cast_abs] using he
  exact ⟨h, by rw [NumberField.isUnit_iff_norm, RingOfIntegers.coe_norm, h]⟩
