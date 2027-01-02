import OMAStatements.S_mo_412192_c3

/-! The full structural bridge missing in mo-412192-c2 comes from:
(1) the degree-two quotient map on translated Weierstrass models and the resulting
universal quadratic trace formula for 2-isogenies;
(2) Jacobi theta identities proved via level-one modular forms of weights 4 and 6 and
the Landen duplication identity on formal power series, which identify the three
two-isogeny neighbours of qCurve over Frac(ℚ⟦q^{1/2}⟧) with j(q²), j(q^{1/2}), and
j(−q^{1/2});
(3) coefficient comparison on formal Laurent series, which uniquely forces the trace
polynomial to be (J − a)² + 3a − 2b.

The coefficient convolution and trace calculation follow mo-412192-c2. -/

open PowerSeries OMA.S_mo_412192_c3
open WeierstrassCurve
open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries
open Complex Filter Topology
open scoped Real UpperHalfPlane Manifold

namespace OMA.P_mo_412192_c3

/-! Part 1: Basic power-series coefficients of Δ and qJ -/

private lemma coeff_two_mul (f g : PowerSeries ℚ) :
    coeff 2 (f * g) = coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g +
      coeff 2 f * coeff 0 g := by
  have h : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := rfl
  rw [PowerSeries.coeff_mul, h]
  simp [add_assoc]

private lemma coeff_three_mul (f g : PowerSeries ℚ) :
    coeff 3 (f * g) = coeff 0 f * coeff 3 g + coeff 1 f * coeff 2 g +
      coeff 2 f * coeff 1 g + coeff 3 f * coeff 0 g := by
  have h : Finset.HasAntidiagonal.antidiagonal (3 : ℕ) =
      {(0, 3), (1, 2), (2, 1), (3, 0)} := rfl
  rw [PowerSeries.coeff_mul, h]
  simp [add_assoc]

private lemma coeff_one_mul' (f g : PowerSeries ℚ) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_one_mul, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
  ring

private lemma delta_data :
    coeff 0 delta = 0 ∧ constantCoeff deltaUnit = 1 ∧
      coeff 1 deltaUnit = -24 ∧ coeff 2 deltaUnit = 252 := by
  have e40 : constantCoeff e4 = 1 := by simp [e4]
  have e60 : constantCoeff e6 = 1 := by simp [e6]
  have e41 : coeff 1 e4 = 240 := by norm_num [e4]
  have e42 : coeff 2 e4 = 2160 := by norm_num [e4, Nat.prime_two.divisors]
  have e43 : coeff 3 e4 = 6720 := by norm_num [e4, Nat.prime_three.divisors]
  have e61 : coeff 1 e6 = -504 := by norm_num [e6]
  have e62 : coeff 2 e6 = -16632 := by norm_num [e6, Nat.prime_two.divisors]
  have e63 : coeff 3 e6 = -122976 := by norm_num [e6, Nat.prime_three.divisors]
  simp only [← coeff_zero_eq_constantCoeff_apply] at e40 e60
  norm_num [deltaUnit, constantCoeff_mk, delta, pow_succ, coeff_three_mul, coeff_two_mul,
    coeff_one_mul', coeff_zero_eq_constantCoeff_apply, e41, e42, e43, e61, e62, e63,
    show constantCoeff e4 = 1 by simpa [coeff_zero_eq_constantCoeff_apply] using e40,
    show constantCoeff e6 = 1 by simpa [coeff_zero_eq_constantCoeff_apply] using e60,
    PowerSeries.coeff_one]

private lemma delta_shift : delta = X * deltaUnit := by
  ext n
  cases n with
  | zero =>
    rw [delta_data.1, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
  | succ n =>
    rw [coeff_succ_X_mul, deltaUnit, coeff_mk]

private lemma unit_inv : deltaUnit * invOfUnit deltaUnit 1 = 1 :=
  mul_invOfUnit _ _ (by simpa using delta_data.2.1)

private lemma j_data : constantCoeff qJ = 1 ∧ coeff 1 qJ = 744 ∧ coeff 2 qJ = 196884 := by
  let u := invOfUnit deltaUnit 1
  have d0 : constantCoeff deltaUnit = 1 := delta_data.2.1
  have d1 : coeff 1 deltaUnit = -24 := delta_data.2.2.1
  have d2 : coeff 2 deltaUnit = 252 := delta_data.2.2.2
  have u0 : constantCoeff u = 1 := by simp [u, constantCoeff_invOfUnit]
  have u1 : coeff 1 u = 24 := by
    have h := congrArg (coeff 1) unit_inv
    change coeff 1 (deltaUnit * u) = coeff 1 1 at h
    norm_num [coeff_one_mul, d0, d1, u0, PowerSeries.coeff_one] at h
    linarith
  have u2 : coeff 2 u = 324 := by
    have h := congrArg (coeff 2) unit_inv
    change coeff 2 (deltaUnit * u) = coeff 2 1 at h
    norm_num [coeff_two_mul, coeff_zero_eq_constantCoeff_apply, d0, d1, d2, u0, u1,
      PowerSeries.coeff_one] at h
    linarith
  have e40 : constantCoeff e4 = 1 := by simp [e4]
  have e41 : coeff 1 e4 = 240 := by norm_num [e4]
  have e42 : coeff 2 e4 = 2160 := by norm_num [e4, Nat.prime_two.divisors]
  change constantCoeff (e4 ^ 3 * u) = 1 ∧
    coeff 1 (e4 ^ 3 * u) = 744 ∧ coeff 2 (e4 ^ 3 * u) = 196884
  rw [show e4 ^ 3 = e4 * e4 * e4 by ring]
  norm_num [coeff_two_mul, coeff_one_mul, coeff_zero_eq_constantCoeff_apply, e40, e41, e42,
    u0, u1, u2]

/-! Part 2: Properties of substPow and substNeg -/

private lemma coeff_substPow (k : ℕ) (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (substPow k f) = if k ∣ n then coeff (n / k) f else 0 :=
  coeff_mk n _

private lemma coeff_substPow_mul {k : ℕ} (hk : 0 < k) (f : PowerSeries ℚ) (m : ℕ) :
    coeff (k * m) (substPow k f) = coeff m f := by
  rw [coeff_substPow, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left m hk]

private lemma substPow_injective {k : ℕ} (hk : 0 < k) : Function.Injective (substPow k) := by
  intro f g h
  ext m
  have := congrArg (coeff (k * m)) h
  simpa only [coeff_substPow_mul hk] using this

private lemma substPow_zero (k : ℕ) : substPow k 0 = 0 := by
  ext n; simp [coeff_substPow]

private lemma substPow_one {k : ℕ} (hk : 0 < k) : substPow k 1 = 1 := by
  ext n
  simp only [coeff_substPow, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn]
    split_ifs with hd hdiv
    · exfalso
      rcases hd with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m hk] at hdiv
      exact hn (by simp [hdiv])
    · rfl
    · rfl

private lemma substPow_C {k : ℕ} (hk : 0 < k) (a : ℚ) : substPow k (C a) = C a := by
  ext n
  simp only [coeff_substPow, PowerSeries.coeff_C]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn]
    split_ifs with hd hdiv
    · exfalso
      rcases hd with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m hk] at hdiv
      exact hn (by simp [hdiv])
    · rfl
    · rfl

private lemma substPow_add (k : ℕ) (f g : PowerSeries ℚ) :
    substPow k (f + g) = substPow k f + substPow k g := by
  ext n
  simp only [map_add, coeff_substPow]
  split_ifs <;> ring

private lemma substPow_mul {k : ℕ} (hk : 0 < k) (f g : PowerSeries ℚ) :
    substPow k (f * g) = substPow k f * substPow k g := by
  ext n
  rw [coeff_substPow]
  by_cases hd : k ∣ n
  · rw [if_pos hd]
    rcases hd with ⟨m, rfl⟩
    rw [Nat.mul_div_cancel_left m hk, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    symm
    let emb : ℕ × ℕ → ℕ × ℕ := fun p => (k * p.1, k * p.2)
    have hinj : Function.Injective emb := by
      intro p q h
      simp only [emb, Prod.mk.injEq] at h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hk h.1)
        (Nat.eq_of_mul_eq_mul_left hk h.2)
    have hsub : (Finset.HasAntidiagonal.antidiagonal m).image emb ⊆ Finset.HasAntidiagonal.antidiagonal (k * m) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      dsimp [emb]; rw [← mul_add, hp]
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [emb, coeff_substPow_mul hk]
    · intro q hq hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      by_cases h1 : k ∣ q.1
      · by_cases h2 : k ∣ q.2
        · exfalso
          rcases h1 with ⟨a, ha⟩
          rcases h2 with ⟨b, hb⟩
          apply hnot
          refine Finset.mem_image.mpr ⟨(a, b), ?_, ?_⟩
          · rw [Finset.HasAntidiagonal.mem_antidiagonal]
            exact Nat.eq_of_mul_eq_mul_left hk (by rw [mul_add, ← ha, ← hb, hq])
          · exact Prod.ext ha.symm hb.symm
        · simp [coeff_substPow, h2]
      · simp [coeff_substPow, h1]
  · rw [if_neg hd, PowerSeries.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    by_cases h1 : k ∣ q.1
    · have h2 : ¬ (k ∣ q.2) := fun h2 => hd (hq ▸ dvd_add h1 h2)
      simp [coeff_substPow, h2]
    · simp [coeff_substPow, h1]

private noncomputable def substPowHom {k : ℕ} (hk : 0 < k) : PowerSeries ℚ →+* PowerSeries ℚ where
  toFun := substPow k
  map_one' := substPow_one hk
  map_mul' := substPow_mul hk
  map_zero' := substPow_zero k
  map_add' := substPow_add k

private lemma substPow_X {k : ℕ} (hk : 0 < k) : substPow k X = X ^ k := by
  ext n
  rw [coeff_substPow, coeff_X_pow]
  by_cases hn : n = k
  · subst hn
    rw [if_pos dvd_rfl, Nat.div_self hk, coeff_X, if_pos rfl, if_pos rfl]
  · rw [if_neg hn]
    split_ifs with hd
    · rw [coeff_X]
      have hne : n / k ≠ 1 := by
        intro h1
        rcases hd with ⟨m, rfl⟩
        rw [Nat.mul_div_cancel_left m hk] at h1
        exact hn (by simp [h1])
      rw [if_neg hne]
    · rfl

private lemma substPow_two_two (f : PowerSeries ℚ) :
    substPow 2 (substPow 2 f) = substPow 4 f := by
  ext n
  simp only [coeff_substPow]
  by_cases h4 : 4 ∣ n
  · rcases h4 with ⟨m, rfl⟩
    have h2 : 2 ∣ 4 * m := ⟨2 * m, by ring⟩
    have h2' : 2 ∣ 4 * m / 2 := ⟨m, by omega⟩
    rw [if_pos h2, if_pos h2', if_pos ⟨m, rfl⟩, Nat.div_div_eq_div_mul]
  · rw [if_neg h4]
    split_ifs with h2 h2'
    · exfalso
      rcases h2 with ⟨a, rfl⟩
      rw [Nat.mul_div_cancel_left a (by norm_num)] at h2'
      rcases h2' with ⟨b, rfl⟩
      exact h4 ⟨b, by ring⟩
    · rfl
    · rfl

private lemma substNeg_substPow_two (f : PowerSeries ℚ) :
    substNeg (substPow 2 f) = substPow 2 f := by
  ext n
  rw [substNeg, coeff_rescale, coeff_substPow]
  split_ifs with h
  · rcases h with ⟨m, rfl⟩
    simp [pow_mul]
  · simp

private lemma substNeg_X : substNeg X = -X := by
  ext n; rw [substNeg, coeff_rescale, map_neg, coeff_X]
  split_ifs with hn
  · subst hn; simp
  · simp

private lemma substNeg_substNeg (f : PowerSeries ℚ) : substNeg (substNeg f) = f := by
  ext n; rw [substNeg, substNeg, coeff_rescale, coeff_rescale]
  rw [← mul_assoc, ← mul_pow]; norm_num

private lemma substNeg_C (a : ℚ) : substNeg (C a) = C a := by
  ext n; rw [substNeg, coeff_rescale, PowerSeries.coeff_C]
  split_ifs with hn
  · subst hn; simp
  · simp

/-! Part 3: Formal theta series and the Landen duplication identity -/

open Classical in
private noncomputable def theta3PS : PowerSeries ℚ :=
  mk fun n => if n = 0 then 1 else if ∃ k : ℕ, k * k = n then 2 else 0

private noncomputable def theta4PS : PowerSeries ℚ := substNeg theta3PS

open Classical in
private noncomputable def theta2FactorPS : PowerSeries ℚ :=
  mk fun n => if ∃ k : ℕ, k * (k + 1) = n then 2 else 0

private noncomputable def a3PS : PowerSeries ℚ := theta3PS ^ 4
private noncomputable def a4PS : PowerSeries ℚ := theta4PS ^ 4
private noncomputable def a2PS : PowerSeries ℚ := X * theta2FactorPS ^ 4

private lemma theta3_coeff_card (B m : ℕ) (hm : m ≤ B) :
    coeff m theta3PS =
      (((Finset.Icc (-(B : ℤ)) B).filter (fun x : ℤ => x ^ 2 = (m : ℤ))).card : ℚ) := by
  classical
  rw [theta3PS, coeff_mk]
  by_cases hm0 : m = 0
  · subst hm0
    have hset : (Finset.Icc (-(B : ℤ)) B).filter (fun x : ℤ => x ^ 2 = (0 : ℤ)) = {0} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, sq_eq_zero_iff]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨⟨by omega, by omega⟩, rfl⟩
    rw [if_pos rfl]
    simp only [Nat.cast_zero, hset, Finset.card_singleton, Nat.cast_one]
  · rw [if_neg hm0]
    by_cases hsq : ∃ k : ℕ, k * k = m
    · rw [if_pos hsq]
      rcases hsq with ⟨k, hk⟩
      have hkpos : 0 < k := by
        by_contra h0; push Not at h0; interval_cases k; simp at hk; exact hm0 hk.symm
      have hkle : k ≤ B := by nlinarith
      have hset : (Finset.Icc (-(B : ℤ)) B).filter (fun x : ℤ => x ^ 2 = (m : ℤ)) =
          {(k : ℤ), -(k : ℤ)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hx⟩
          have h1 : x ^ 2 = (k : ℤ) ^ 2 := by rw [hx, ← hk]; push_cast; ring
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with rfl | rfl <;> tauto
        · rintro (rfl | rfl)
          · exact ⟨⟨by omega, by omega⟩, by rw [← hk]; push_cast; ring⟩
          · exact ⟨⟨by omega, by omega⟩, by rw [← hk]; push_cast; ring⟩
      have hne : (k : ℤ) ≠ -(k : ℤ) := by omega
      rw [hset, Finset.card_pair hne]; norm_num
    · rw [if_neg hsq]
      have hset : (Finset.Icc (-(B : ℤ)) B).filter (fun x : ℤ => x ^ 2 = (m : ℤ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        apply hsq
        refine ⟨x.natAbs, ?_⟩
        zify
        rw [← sq, sq_abs, hx]
      rw [hset]; simp

private lemma theta2Factor_coeff_card (B m : ℕ) (hm : m ≤ B) :
    coeff m theta2FactorPS =
      (((Finset.Icc (-((B + 1) : ℤ)) (B + 1)).filter
        (fun x : ℤ => x * (x + 1) = (m : ℤ))).card : ℚ) := by
  classical
  rw [theta2FactorPS, coeff_mk]
  by_cases hpr : ∃ k : ℕ, k * (k + 1) = m
  · rw [if_pos hpr]
    rcases hpr with ⟨k, hk⟩
    have hkle : k ≤ B := by nlinarith
    have hset : (Finset.Icc (-((B + 1) : ℤ)) (B + 1)).filter
        (fun x : ℤ => x * (x + 1) = (m : ℤ)) = {(k : ℤ), -((k + 1 : ℕ) : ℤ)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hx⟩
        have h1 : (2 * x + 1) ^ 2 = (2 * (k : ℤ) + 1) ^ 2 := by
          have hm' : (m : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by rw [← hk]; push_cast; ring
          rw [hm'] at hx
          linear_combination 4 * hx
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h2 | h2
        · left; omega
        · right; omega
      · rintro (rfl | rfl)
        · exact ⟨⟨by omega, by omega⟩, by rw [← hk]; push_cast; ring⟩
        · exact ⟨⟨by omega, by omega⟩, by rw [← hk]; push_cast; ring⟩
    have hne : (k : ℤ) ≠ -((k + 1 : ℕ) : ℤ) := by omega
    rw [hset, Finset.card_pair hne]; norm_num
  · rw [if_neg hpr]
    have hset : (Finset.Icc (-((B + 1) : ℤ)) (B + 1)).filter
        (fun x : ℤ => x * (x + 1) = (m : ℤ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      apply hpr
      by_cases hx0 : 0 ≤ x
      · lift x to ℕ using hx0
        exact ⟨x, by exact_mod_cast hx⟩
      · refine ⟨(-x - 1).toNat, ?_⟩
        have h1 : 0 ≤ -x - 1 := by omega
        have h2 : (((-x - 1).toNat : ℕ) : ℤ) = -x - 1 := Int.toNat_of_nonneg h1
        zify
        rw [h2]
        linear_combination hx
    rw [hset]; simp

private lemma theta3_sq_coeff_card (N : ℕ) :
    coeff N (theta3PS ^ 2) =
      ((((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).filter
        (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 = (N : ℤ))).card : ℚ) := by
  rw [sq, PowerSeries.coeff_mul]
  let S := Finset.Icc (-(N : ℤ)) N
  have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, coeff p.1 theta3PS * coeff p.2 theta3PS =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        (((S.filter (fun x : ℤ => x ^ 2 = (p.1 : ℤ))).card *
          (S.filter (fun y : ℤ => y ^ 2 = (p.2 : ℤ))).card : ℕ) : ℚ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [theta3_coeff_card N p.1 (by omega), theta3_coeff_card N p.2 (by omega), Nat.cast_mul]
  rw [h1, ← Nat.cast_sum]
  congr 1
  symm
  rw [Finset.card_eq_sum_ones]
  have hpart : (S ×ˢ S).filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 = (N : ℤ)) =
      (Finset.HasAntidiagonal.antidiagonal N).biUnion (fun ab =>
        (S.filter (fun x : ℤ => x ^ 2 = (ab.1 : ℤ))) ×ˢ
        (S.filter (fun y : ℤ => y ^ 2 = (ab.2 : ℤ)))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      refine ⟨((x ^ 2).toNat, (y ^ 2).toNat), ?_, ?_⟩
      · have hx2 : ((x ^ 2).toNat : ℤ) = x ^ 2 := Int.toNat_of_nonneg (sq_nonneg x)
        have hy2 : ((y ^ 2).toNat : ℤ) = y ^ 2 := Int.toNat_of_nonneg (sq_nonneg y)
        omega
      · exact ⟨⟨hx, (Int.toNat_of_nonneg (sq_nonneg x)).symm⟩,
          ⟨hy, (Int.toNat_of_nonneg (sq_nonneg y)).symm⟩⟩
    · rintro ⟨⟨a, b⟩, hab, ⟨hx, hxa⟩, ⟨hy, hyb⟩⟩
      exact ⟨⟨hx, hy⟩, by omega⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product]
  · intro ab _ cd _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
    apply hne
    exact Prod.ext (by omega) (by omega)

private lemma theta2Factor_sq_coeff_card (M : ℕ) :
    coeff M (theta2FactorPS ^ 2) =
      ((((Finset.Icc (-((M + 1) : ℤ)) (M + 1)) ×ˢ (Finset.Icc (-((M + 1) : ℤ)) (M + 1))).filter
        (fun p : ℤ × ℤ => p.1 * (p.1 + 1) + p.2 * (p.2 + 1) = (M : ℤ))).card : ℚ) := by
  rw [sq, PowerSeries.coeff_mul]
  let T := Finset.Icc (-((M + 1) : ℤ)) (M + 1)
  have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal M, coeff p.1 theta2FactorPS * coeff p.2 theta2FactorPS =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal M,
        (((T.filter (fun x : ℤ => x * (x + 1) = (p.1 : ℤ))).card *
          (T.filter (fun y : ℤ => y * (y + 1) = (p.2 : ℤ))).card : ℕ) : ℚ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [theta2Factor_coeff_card M p.1 (by omega), theta2Factor_coeff_card M p.2 (by omega),
      Nat.cast_mul]
  rw [h1, ← Nat.cast_sum]
  congr 1
  symm
  rw [Finset.card_eq_sum_ones]
  have hpart : (T ×ˢ T).filter (fun p : ℤ × ℤ => p.1 * (p.1 + 1) + p.2 * (p.2 + 1) = (M : ℤ)) =
      (Finset.HasAntidiagonal.antidiagonal M).biUnion (fun ab =>
        (T.filter (fun x : ℤ => x * (x + 1) = (ab.1 : ℤ))) ×ˢ
        (T.filter (fun y : ℤ => y * (y + 1) = (ab.2 : ℤ)))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      have hnn1 : 0 ≤ x * (x + 1) := by
        rcases le_or_gt 0 x with h | h
        · nlinarith
        · have : x ≤ -1 := by omega
          nlinarith
      have hnn2 : 0 ≤ y * (y + 1) := by
        rcases le_or_gt 0 y with h | h
        · nlinarith
        · have : y ≤ -1 := by omega
          nlinarith
      refine ⟨((x * (x + 1)).toNat, (y * (y + 1)).toNat), ?_, ?_⟩
      · have hx2 : ((x * (x + 1)).toNat : ℤ) = x * (x + 1) := Int.toNat_of_nonneg hnn1
        have hy2 : ((y * (y + 1)).toNat : ℤ) = y * (y + 1) := Int.toNat_of_nonneg hnn2
        omega
      · exact ⟨⟨hx, (Int.toNat_of_nonneg hnn1).symm⟩, ⟨hy, (Int.toNat_of_nonneg hnn2).symm⟩⟩
    · rintro ⟨⟨a, b⟩, hab, ⟨hx, hxa⟩, ⟨hy, hyb⟩⟩
      exact ⟨⟨hx, hy⟩, by omega⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product]
  · intro ab _ cd _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
    apply hne
    exact Prod.ext (by omega) (by omega)

private lemma landen_theta3_sq :
    theta3PS ^ 2 = substPow 2 (theta3PS ^ 2) + X * substPow 2 (theta2FactorPS ^ 2) := by
  ext N
  rw [map_add, coeff_substPow]
  rcases Nat.even_or_odd N with ⟨M, rfl⟩ | ⟨M, rfl⟩
  · have hN : M + M = 2 * M := by omega
    rw [hN, if_pos (dvd_mul_right 2 M), Nat.mul_div_cancel_left M (by norm_num)]
    have hX : coeff (2 * M) (X * substPow 2 (theta2FactorPS ^ 2)) = 0 := by
      cases M with
      | zero => simp [coeff_zero_eq_constantCoeff_apply]
      | succ m =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, coeff_succ_X_mul, coeff_substPow]
        rw [if_neg (by omega)]
    rw [hX, add_zero, theta3_sq_coeff_card (2 * M), theta3_sq_coeff_card M]
    congr 1
    symm
    refine Finset.card_bij (fun p _ => (p.1 + p.2, p.1 - p.2)) ?_ ?_ ?_
    · intro ⟨u, v⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
      push_cast; linear_combination 2 * h.2
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    · intro ⟨x, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
      have hpar : (x + y) % 2 = 0 := by
        have hsq : (x ^ 2 + y ^ 2) % 2 = 0 := by rw [h.2]; omega
        have hx : x ^ 2 % 2 = x % 2 := by
          rcases Int.emod_two_eq_zero_or_one x with h1 | h1 <;> simp [sq, Int.mul_emod, h1]
        have hy : y ^ 2 % 2 = y % 2 := by
          rcases Int.emod_two_eq_zero_or_one y with h1 | h1 <;> simp [sq, Int.mul_emod, h1]
        omega
      let u := (x + y) / 2
      let v := (x - y) / 2
      have hu : 2 * u = x + y := by omega
      have hv : 2 * v = x - y := by omega
      have huv : u ^ 2 + v ^ 2 = (M : ℤ) := by
        have : 4 * (u ^ 2 + v ^ 2) = 2 * (x ^ 2 + y ^ 2) := by
          linear_combination (2 * u + x + y) * hu + (2 * v + x - y) * hv
        omega
      refine ⟨(u, v), ?_, Prod.ext (by omega) (by omega)⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, huv⟩
  · rw [if_neg (by omega), zero_add, coeff_succ_X_mul, coeff_substPow_mul (by norm_num),
      theta3_sq_coeff_card (2 * M + 1), theta2Factor_sq_coeff_card M]
    congr 1
    symm
    refine Finset.card_bij (fun p _ => (p.1 + p.2 + 1, p.1 - p.2)) ?_ ?_ ?_
    · intro ⟨u, v⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
      have heq : (u + v + 1) ^ 2 + (u - v) ^ 2 = ((2 * M + 1 : ℕ) : ℤ) := by
        push_cast; linear_combination 2 * h.2
      refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, heq⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    · intro ⟨x, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
      have hpar : (x + y) % 2 = 1 := by
        have hsq : (x ^ 2 + y ^ 2) % 2 = 1 := by rw [h.2]; omega
        have hx : x ^ 2 % 2 = x % 2 := by
          rcases Int.emod_two_eq_zero_or_one x with h1 | h1 <;> simp [sq, Int.mul_emod, h1]
        have hy : y ^ 2 % 2 = y % 2 := by
          rcases Int.emod_two_eq_zero_or_one y with h1 | h1 <;> simp [sq, Int.mul_emod, h1]
        omega
      let u := (x + y - 1) / 2
      let v := (x - y - 1) / 2
      have hu : 2 * u = x + y - 1 := by omega
      have hv : 2 * v = x - y - 1 := by omega
      have huv : u * (u + 1) + v * (v + 1) = (M : ℤ) := by
        have hsum : (u + v + 1) ^ 2 + (u - v) ^ 2 = x ^ 2 + y ^ 2 := by
          have hx1 : u + v + 1 = x := by omega
          have hy1 : u - v = y := by omega
          rw [hx1, hy1]
        have : 2 * (u * (u + 1) + v * (v + 1)) + 1 = (u + v + 1) ^ 2 + (u - v) ^ 2 := by ring
        omega
      refine ⟨(u, v), ?_, Prod.ext (by omega) (by omega)⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hu0 : 0 ≤ u * (u + 1) := by
        rcases le_or_gt 0 u with h0 | h0
        · nlinarith
        · have : u ≤ -1 := by omega
          nlinarith
      have hv0 : 0 ≤ v * (v + 1) := by
        rcases le_or_gt 0 v with h0 | h0
        · nlinarith
        · have : v ≤ -1 := by omega
          nlinarith
      exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, huv⟩

private lemma landen_theta4_sq :
    theta4PS ^ 2 = substPow 2 (theta3PS ^ 2) - X * substPow 2 (theta2FactorPS ^ 2) := by
  have h := congrArg (PowerSeries.rescale (-1 : ℚ)) landen_theta3_sq
  rw [map_pow, map_add, map_mul] at h
  change theta4PS ^ 2 = substNeg (substPow 2 (theta3PS ^ 2)) +
    substNeg X * substNeg (substPow 2 (theta2FactorPS ^ 2)) at h
  rw [substNeg_substPow_two, substNeg_substPow_two, substNeg_X] at h
  rw [h]; ring

/-! Part 4: Analytic Jacobi theta identities via level-one modular forms -/

private noncomputable def θ₃ (τ : ℍ) : ℂ := jacobiTheta (τ : ℂ)
private noncomputable def θ₄ (τ : ℍ) : ℂ := jacobiTheta ((τ : ℂ) + 1)
private noncomputable def θ₂Factor (τ : ℍ) : ℂ := jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ)
private noncomputable def θ₂ (τ : ℍ) : ℂ := cexp (π * Complex.I * (τ : ℂ) / 4) * θ₂Factor τ

private noncomputable def A₃ (τ : ℍ) : ℂ := θ₃ τ ^ 4
private noncomputable def A₄ (τ : ℍ) : ℂ := θ₄ τ ^ 4
private noncomputable def A₂ (τ : ℍ) : ℂ := θ₂ τ ^ 4

private lemma exp_pi_I_even (k : ℤ) (hk : Even k) : cexp (π * Complex.I * (k : ℂ)) = 1 := by
  rcases hk with ⟨m, rfl⟩
  have : π * Complex.I * ((m + m : ℤ) : ℂ) = (m : ℤ) * (2 * π * Complex.I) := by push_cast; ring
  rw [this]
  exact Complex.exp_int_mul_two_pi_mul_I m

private lemma coe_T_smul (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
  have h : ModularGroup.T • τ = (1 : ℝ) +ᵥ τ := UpperHalfPlane.modular_T_smul τ
  rw [h, UpperHalfPlane.coe_vadd]
  push_cast; ring

private lemma coe_S_smul (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul]
  simp [inv_neg, neg_div, one_div]

private lemma S_smul_S_smul (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  ext
  rw [coe_S_smul, coe_S_smul]
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  field_simp

private lemma θ₄_eq_jacobiTheta₂ (τ : ℍ) : θ₄ τ = jacobiTheta₂ (1 / 2) (τ : ℂ) := by
  unfold θ₄
  rw [jacobiTheta_eq_jacobiTheta₂]
  unfold jacobiTheta₂ jacobiTheta₂_term
  refine tsum_congr fun n => ?_
  have hev : Even (n ^ 2 - n) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨2 * k ^ 2 - k, by ring⟩
    · exact ⟨2 * k ^ 2 + k, by ring⟩
  have hexp : 2 * π * Complex.I * n * 0 + π * Complex.I * n ^ 2 * ((τ : ℂ) + 1) =
      (2 * π * Complex.I * n * (1 / 2) + π * Complex.I * n ^ 2 * (τ : ℂ)) +
        π * Complex.I * ((n ^ 2 - n : ℤ) : ℂ) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, exp_pi_I_even _ hev, mul_one]

private lemma A₃_T (τ : ℍ) : A₃ (ModularGroup.T • τ) = A₄ τ := by
  rw [A₃, A₄, θ₃, θ₄, coe_T_smul]

private lemma A₄_T (τ : ℍ) : A₄ (ModularGroup.T • τ) = A₃ τ := by
  simp only [A₃, A₄, θ₃, θ₄, coe_T_smul]
  have h : (τ : ℂ) + 1 + 1 = 2 + (τ : ℂ) := by ring
  rw [h, jacobiTheta_two_add]

private lemma θ₂Factor_T (τ : ℍ) : θ₂Factor (ModularGroup.T • τ) = θ₂Factor τ := by
  simp only [θ₂Factor, coe_T_smul]
  unfold jacobiTheta₂ jacobiTheta₂_term
  refine tsum_congr fun n => ?_
  have hev : Even (n + n ^ 2) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k + 2 * k ^ 2, by ring⟩
    · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
  have hexp : 2 * π * Complex.I * n * (((τ : ℂ) + 1) / 2) + π * Complex.I * n ^ 2 * ((τ : ℂ) + 1) =
      (2 * π * Complex.I * n * ((τ : ℂ) / 2) + π * Complex.I * n ^ 2 * (τ : ℂ)) +
        π * Complex.I * ((n + n ^ 2 : ℤ) : ℂ) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, exp_pi_I_even _ hev, mul_one]

private lemma A₂_T (τ : ℍ) : A₂ (ModularGroup.T • τ) = -A₂ τ := by
  simp only [A₂, θ₂, θ₂Factor_T, coe_T_smul, mul_pow]
  rw [show π * Complex.I * ((τ : ℂ) + 1) / 4 = π * Complex.I / 4 + π * Complex.I * (τ : ℂ) / 4 by ring]
  rw [Complex.exp_add, mul_pow, ← Complex.exp_nat_mul]
  have h4 : (4 : ℕ) * (π * Complex.I / 4) = π * Complex.I := by push_cast; ring
  rw [h4, Complex.exp_pi_mul_I]
  ring

private lemma cpow_half_pow_four {z : ℂ} (hz : z ≠ 0) : (z ^ (1 / 2 : ℂ)) ^ 4 = z ^ 2 := by
  have h2 : z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) = z := by
    rw [← Complex.cpow_add _ _ hz]
    norm_num
  calc (z ^ (1 / 2 : ℂ)) ^ 4
      = (z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ)) ^ 2 := by ring
    _ = z ^ 2 := by rw [h2]

private lemma A₃_S (τ : ℍ) : A₃ (ModularGroup.S • τ) = -(τ : ℂ) ^ 2 * A₃ τ := by
  simp only [A₃, θ₃]
  rw [jacobiTheta_S_smul, mul_pow]
  have hne : -Complex.I * (τ : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (UpperHalfPlane.ne_zero τ)
  rw [cpow_half_pow_four hne]
  have : (-Complex.I * (τ : ℂ)) ^ 2 = -(τ : ℂ) ^ 2 := by
    rw [mul_pow, neg_sq, Complex.I_sq]; ring
  rw [this]

private lemma A₄_S (τ : ℍ) : A₄ (ModularGroup.S • τ) = -(τ : ℂ) ^ 2 * A₂ τ := by
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := coe_S_smul τ
  have hθ : θ₄ (ModularGroup.S • τ) =
      1 / (-Complex.I * (-1 / (τ : ℂ))) ^ (1 / 2 : ℂ) * θ₂ τ := by
    rw [θ₄_eq_jacobiTheta₂, hS, jacobiTheta₂_functional_equation]
    have h1 : -1 / (-1 / (τ : ℂ)) = (τ : ℂ) := by field_simp
    have h2 : (1 / 2 : ℂ) / (-1 / (τ : ℂ)) = -((τ : ℂ) / 2) := by field_simp
    have h3 : -π * Complex.I * (1 / 2 : ℂ) ^ 2 / (-1 / (τ : ℂ)) = π * Complex.I * (τ : ℂ) / 4 := by
      field_simp; ring
    rw [h1, h2, h3, jacobiTheta₂_neg_left, θ₂, θ₂Factor, mul_assoc]
  rw [A₄, hθ, mul_pow, one_div, inv_pow]
  have hne : -Complex.I * (-1 / (τ : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (div_ne_zero (by norm_num) hτ)
  rw [cpow_half_pow_four hne]
  have hsq : ((-Complex.I * (-1 / (τ : ℂ))) ^ 2)⁻¹ = -(τ : ℂ) ^ 2 := by
    have : (-Complex.I * (-1 / (τ : ℂ))) ^ 2 = -((τ : ℂ) ^ 2)⁻¹ := by
      rw [mul_pow, neg_sq, Complex.I_sq]; field_simp
    rw [this, inv_neg, inv_inv]
  rw [hsq, A₂]

private lemma A₂_S (τ : ℍ) : A₂ (ModularGroup.S • τ) = -(τ : ℂ) ^ 2 * A₄ τ := by
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have h := A₄_S (ModularGroup.S • τ)
  rw [S_smul_S_smul, coe_S_smul] at h
  have : -(τ : ℂ) ^ 2 * A₄ τ = -(τ : ℂ) ^ 2 * (-(-1 / (τ : ℂ)) ^ 2 * A₂ (ModularGroup.S • τ)) := by
    rw [← h]
  rw [this]
  field_simp [hτ]

private lemma qParam_two (τ : ℍ) : Function.Periodic.qParam 2 τ = cexp (π * Complex.I * (τ : ℂ)) := by
  simp only [Function.Periodic.qParam]
  congr 1; push_cast; ring

private lemma hasSum_θ₃ (τ : ℍ) :
    HasSum (fun n : ℕ => ((theta3PS.coeff n : ℚ) : ℂ) • Function.Periodic.qParam 2 τ ^ n) (θ₃ τ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, pow_zero, smul_eq_mul, mul_one]
  have h0 : theta3PS.coeff 0 = 1 := by classical simp [theta3PS]
  rw [h0, Rat.cast_one]
  let f : ℕ → ℕ := fun k => (k + 1) * (k + 1) - 1
  have hf : Function.Injective f := by
    intro a b h
    have ha : 1 ≤ (a + 1) * (a + 1) := by nlinarith
    have hb : 1 ≤ (b + 1) * (b + 1) := by nlinarith
    have hsq : (a + 1) * (a + 1) = (b + 1) * (b + 1) := by dsimp [f] at h; omega
    nlinarith
  refine (hf.hasSum_iff ?_).mp ?_
  · intro m hm
    have hnot : ¬ ∃ k : ℕ, k * k = m + 1 := by
      rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk
      | succ k =>
        apply hm
        exact ⟨k, by dsimp [f]; omega⟩
    classical simp [theta3PS, hnot]
  · have hnat := (hasSum_nat_jacobiTheta τ.2).mul_left 2
    have hrhs : 2 * ((jacobiTheta (τ : ℂ) - 1) / 2) = θ₃ τ - 1 := by unfold θ₃; ring
    rw [hrhs] at hnat
    refine hnat.congr_fun fun k => ?_
    dsimp [Function.comp, f]
    have h1 : (k + 1) * (k + 1) - 1 + 1 = (k + 1) * (k + 1) := by
      have : 1 ≤ (k + 1) * (k + 1) := by nlinarith
      omega
    rw [h1]
    have hc : theta3PS.coeff ((k + 1) * (k + 1)) = 2 := by
      classical rw [theta3PS, coeff_mk, if_neg (by nlinarith), if_pos ⟨k + 1, rfl⟩]
    rw [hc, Rat.cast_ofNat, qParam_two, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring

private lemma hasSum_θ₄ (τ : ℍ) :
    HasSum (fun n : ℕ => ((theta4PS.coeff n : ℚ) : ℂ) • Function.Periodic.qParam 2 τ ^ n) (θ₄ τ) := by
  have h := hasSum_θ₃ (ModularGroup.T • τ)
  have hθ : θ₃ (ModularGroup.T • τ) = θ₄ τ := by rw [θ₃, θ₄, coe_T_smul]
  have hq : Function.Periodic.qParam 2 ((ModularGroup.T • τ : ℍ) : ℂ) =
      -Function.Periodic.qParam 2 (τ : ℂ) := by
    rw [qParam_two, qParam_two, coe_T_smul]
    rw [show π * Complex.I * ((τ : ℂ) + 1) = π * Complex.I + π * Complex.I * (τ : ℂ) by ring]
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [hθ, hq] at h
  refine h.congr_fun fun n => ?_
  rw [theta4PS, substNeg, coeff_rescale]
  simp only [smul_eq_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

private lemma hasSum_θ₂Factor (τ : ℍ) :
    HasSum (fun n : ℕ => ((theta2FactorPS.coeff n : ℚ) : ℂ) • Function.Periodic.qParam 2 τ ^ n)
      (θ₂Factor τ) := by
  have hint := hasSum_jacobiTheta₂_term ((τ : ℂ) / 2) τ.2
  change HasSum (fun n : ℤ => jacobiTheta₂_term n ((τ : ℂ) / 2) (τ : ℂ)) (θ₂Factor τ) at hint
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := fun s => match s with | Sum.inl k => (k : ℤ) | Sum.inr k => -(k : ℤ) - 1
      invFun := fun n => if 0 ≤ n then Sum.inl n.toNat else Sum.inr (-n - 1).toNat
      left_inv := fun s => by
        cases s with
        | inl k => simp
        | inr k =>
          have hneg : ¬ (0 ≤ -(k : ℤ) - 1) := by omega
          simp only [hneg, ↓reduceIte]
          congr 1; omega
      right_inv := fun n => by
        by_cases hn : 0 ≤ n
        · simp [hn, Int.toNat_of_nonneg hn]
        · simp only [hn, ↓reduceIte]
          have h1 : 0 ≤ -n - 1 := by omega
          rw [Int.toNat_of_nonneg h1]; omega }
  have hsum := e.hasSum_iff.mpr hint
  have hterm : ∀ k : ℕ, jacobiTheta₂_term (k : ℤ) ((τ : ℂ) / 2) (τ : ℂ) =
      Function.Periodic.qParam 2 τ ^ (k * (k + 1)) := by
    intro k
    rw [jacobiTheta₂_term, qParam_two, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hterm' : ∀ k : ℕ, jacobiTheta₂_term (-(k : ℤ) - 1) ((τ : ℂ) / 2) (τ : ℂ) =
      Function.Periodic.qParam 2 τ ^ (k * (k + 1)) := by
    intro k
    rw [jacobiTheta₂_term, qParam_two, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have h2 : HasSum (fun k : ℕ => 2 * Function.Periodic.qParam 2 τ ^ (k * (k + 1))) (θ₂Factor τ) := by
    have hs1 : Summable (fun k : ℕ => jacobiTheta₂_term (e (Sum.inl k)) ((τ : ℂ) / 2) (τ : ℂ)) :=
      hsum.summable.comp_injective Sum.inl_injective
    have hs2 : Summable (fun k : ℕ => jacobiTheta₂_term (e (Sum.inr k)) ((τ : ℂ) / 2) (τ : ℂ)) :=
      hsum.summable.comp_injective Sum.inr_injective
    have hA : HasSum (fun k : ℕ => Function.Periodic.qParam 2 τ ^ (k * (k + 1)))
        (∑' k : ℕ, jacobiTheta₂_term (e (Sum.inl k)) ((τ : ℂ) / 2) (τ : ℂ)) :=
      hs1.hasSum.congr_fun fun k => (hterm k).symm
    have hB : HasSum (fun k : ℕ => Function.Periodic.qParam 2 τ ^ (k * (k + 1)))
        (∑' k : ℕ, jacobiTheta₂_term (e (Sum.inr k)) ((τ : ℂ) / 2) (τ : ℂ)) :=
      hs2.hasSum.congr_fun fun k => (hterm' k).symm
    have htsum : (∑' k : ℕ, jacobiTheta₂_term (e (Sum.inl k)) ((τ : ℂ) / 2) (τ : ℂ)) +
        (∑' k : ℕ, jacobiTheta₂_term (e (Sum.inr k)) ((τ : ℂ) / 2) (τ : ℂ)) = θ₂Factor τ :=
      (HasSum.sum hs1.hasSum hs2.hasSum).unique hsum
    have hAB := hA.add hB
    rw [htsum] at hAB
    refine hAB.congr_fun fun k => by ring
  let f : ℕ → ℕ := fun k => k * (k + 1)
  have hf : Function.Injective f := by
    intro a b h
    dsimp [f] at h
    nlinarith
  refine (hf.hasSum_iff ?_).mp ?_
  · intro n hn
    have hnot : ¬ ∃ k : ℕ, k * (k + 1) = n := fun ⟨k, hk⟩ => hn ⟨k, hk⟩
    classical simp [theta2FactorPS, hnot]
  · refine h2.congr_fun fun k => ?_
    dsimp [Function.comp, f]
    classical rw [theta2FactorPS, coeff_mk, if_pos ⟨k, rfl⟩]
    simp

private lemma A₂_eq_qParam_mul (τ : ℍ) : A₂ τ = Function.Periodic.qParam 2 τ * θ₂Factor τ ^ 4 := by
  rw [A₂, θ₂, mul_pow, ← Complex.exp_nat_mul, qParam_two]
  congr 2; push_cast; ring

private lemma mdifferentiable_θ₃ : MDiff θ₃ := mdifferentiable_jacobiTheta

private lemma mdifferentiable_θ₄ : MDiff θ₄ := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine fun z hz => DifferentiableAt.differentiableWithinAt ?_
  have h1 : DifferentiableAt ℂ jacobiTheta (z + 1) :=
    differentiableAt_jacobiTheta (by simpa using hz)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => w + 1) z :=
    differentiableAt_id.add (differentiableAt_const 1)
  have h3 := h1.comp z h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp [θ₄, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

private lemma mdifferentiable_θ₂Factor : MDiff θ₂Factor := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine fun z hz => DifferentiableAt.differentiableWithinAt ?_
  have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2) (z / 2, z) :=
    (hasFDerivAt_jacobiTheta₂ (z / 2) hz).differentiableAt
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (w / 2, w)) z :=
    (differentiableAt_id.div_const 2).prodMk differentiableAt_id
  have h3 : DifferentiableAt ℂ (fun w : ℂ => jacobiTheta₂ (w / 2) w) z :=
    DifferentiableAt.comp (f := fun w : ℂ => (w / 2, w))
      (g := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2) z h1 h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp [θ₂Factor, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

private lemma mdifferentiable_qParam_two : MDiff (fun τ : ℍ => Function.Periodic.qParam 2 τ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine fun z hz => DifferentiableAt.differentiableWithinAt ?_
  have h1 : DifferentiableAt ℂ (fun w : ℂ => cexp (π * Complex.I * w)) z :=
    (differentiableAt_id.const_mul (π * Complex.I)).cexp
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp [qParam_two, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

private lemma mdifferentiable_A₃ : MDiff A₃ := mdifferentiable_θ₃.pow 4
private lemma mdifferentiable_A₄ : MDiff A₄ := mdifferentiable_θ₄.pow 4
private lemma mdifferentiable_A₂ : MDiff A₂ := by
  have : A₂ = fun τ : ℍ => Function.Periodic.qParam 2 τ * θ₂Factor τ ^ 4 := funext A₂_eq_qParam_mul
  rw [this]
  exact mdifferentiable_qParam_two.mul (mdifferentiable_θ₂Factor.pow 4)

private lemma isBoundedAtImInfty_θ₃ : IsBoundedAtImInfty θ₃ :=
  isBoundedAtImInfty_of_hasSum_qExpansion (h := 2) (by norm_num) hasSum_θ₃

private lemma isBoundedAtImInfty_θ₄ : IsBoundedAtImInfty θ₄ :=
  isBoundedAtImInfty_of_hasSum_qExpansion (h := 2) (by norm_num) hasSum_θ₄

private lemma isBoundedAtImInfty_θ₂Factor : IsBoundedAtImInfty θ₂Factor :=
  isBoundedAtImInfty_of_hasSum_qExpansion (h := 2) (by norm_num) hasSum_θ₂Factor

private lemma periodic_two_of_T_sq {f : ℍ → ℂ}
    (h : ∀ τ : ℍ, f (ModularGroup.T • (ModularGroup.T • τ)) = f τ) :
    Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 2 := by
  intro z
  simp only [Function.comp_apply]
  by_cases hz : 0 < z.im
  · have hz2 : 0 < (z + 2).im := by simpa using hz
    let τ : ℍ := ⟨z, hz⟩
    have hTT : UpperHalfPlane.ofComplex (z + 2) = ModularGroup.T • (ModularGroup.T • τ) := by
      ext
      simp only [UpperHalfPlane.ofComplex_apply_of_im_pos hz2, coe_T_smul, τ]
      ring
    rw [hTT, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    exact h τ
  · have hz2 : ¬ (0 < (z + 2).im) := by simpa using hz
    rw [UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz2)]

private lemma periodic_θ₃ : Function.Periodic (θ₃ ∘ UpperHalfPlane.ofComplex) 2 :=
  periodic_two_of_T_sq fun τ => by
    simp only [θ₃, coe_T_smul]
    have : (τ : ℂ) + 1 + 1 = 2 + (τ : ℂ) := by ring
    rw [this, jacobiTheta_two_add]

private lemma periodic_θ₄ : Function.Periodic (θ₄ ∘ UpperHalfPlane.ofComplex) 2 :=
  periodic_two_of_T_sq fun τ => by
    simp only [θ₄, coe_T_smul]
    have : (τ : ℂ) + 1 + 1 + 1 = 2 + ((τ : ℂ) + 1) := by ring
    rw [this, jacobiTheta_two_add]

private lemma periodic_θ₂Factor : Function.Periodic (θ₂Factor ∘ UpperHalfPlane.ofComplex) 2 :=
  periodic_two_of_T_sq fun τ => by rw [θ₂Factor_T, θ₂Factor_T]

private lemma periodic_qParam_two :
    Function.Periodic ((fun τ : ℍ => Function.Periodic.qParam 2 τ) ∘ UpperHalfPlane.ofComplex) 2 :=
  periodic_two_of_T_sq fun τ => by
    rw [qParam_two, qParam_two, coe_T_smul, coe_T_smul]
    rw [show π * Complex.I * ((τ : ℂ) + 1 + 1) =
      π * Complex.I * (τ : ℂ) + (1 : ℤ) * (2 * π * Complex.I) by push_cast; ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma analytic_θ₃ : AnalyticAt ℂ (cuspFunction 2 θ₃) 0 :=
  analyticAt_cuspFunction_zero (by norm_num) periodic_θ₃ mdifferentiable_θ₃ isBoundedAtImInfty_θ₃

private lemma analytic_θ₄ : AnalyticAt ℂ (cuspFunction 2 θ₄) 0 :=
  analyticAt_cuspFunction_zero (by norm_num) periodic_θ₄ mdifferentiable_θ₄ isBoundedAtImInfty_θ₄

private lemma analytic_θ₂Factor : AnalyticAt ℂ (cuspFunction 2 θ₂Factor) 0 :=
  analyticAt_cuspFunction_zero (by norm_num) periodic_θ₂Factor mdifferentiable_θ₂Factor
    isBoundedAtImInfty_θ₂Factor

private lemma analytic_qParam_two :
    AnalyticAt ℂ (cuspFunction 2 (fun τ : ℍ => Function.Periodic.qParam 2 τ)) 0 := by
  refine analyticAt_cuspFunction_zero (by norm_num) periodic_qParam_two mdifferentiable_qParam_two ?_
  have h0 : Tendsto (fun τ : ℍ => Function.Periodic.qParam 2 τ) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty (by norm_num)
  exact h0.isBigO_one ℝ

private lemma qExp_coeff_unique_fun {f : ℍ → ℂ} {c : ℕ → ℂ} {h : ℝ} (hh : 0 < h)
    (hfanalytic : AnalyticAt ℂ (cuspFunction h f) 0)
    (hf : ∀ τ : ℍ, HasSum (fun m => c m • Function.Periodic.qParam h τ ^ m) (f τ)) (m : ℕ) :
    c m = (qExpansion h f).coeff m := by
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction hh hfanalytic hf).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction h f)
      (FormalMultilinearSeries.ofScalars ℂ fun n => (qExpansion h f).coeff n) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm]
      using hfanalytic.hasFPowerSeriesAt
  simpa using congr_arg (FormalMultilinearSeries.coeff · m) (h1.eq_formalMultilinearSeries h2)

private lemma tendsto_θ₃ : Tendsto θ₃ atImInfty (𝓝 1) := by
  have h := (analytic_θ₃.continuousAt.tendsto.comp
    (qParam_tendsto_atImInfty (h := 2) (by norm_num)))
  have h0 : cuspFunction 2 θ₃ 0 = 1 := by
    have hc := qExp_coeff_unique_fun (h := 2) (by norm_num) analytic_θ₃ hasSum_θ₃ 0
    rw [qExpansion_coeff] at hc
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero] at hc
    rw [← hc]
    classical simp [theta3PS]
  rw [h0] at h
  refine h.congr fun τ => ?_
  exact UpperHalfPlane.eq_cuspFunction (h := 2) τ (by norm_num) periodic_θ₃

private lemma tendsto_θ₄ : Tendsto θ₄ atImInfty (𝓝 1) := by
  have h := (analytic_θ₄.continuousAt.tendsto.comp
    (qParam_tendsto_atImInfty (h := 2) (by norm_num)))
  have h0 : cuspFunction 2 θ₄ 0 = 1 := by
    have hc := qExp_coeff_unique_fun (h := 2) (by norm_num) analytic_θ₄ hasSum_θ₄ 0
    rw [qExpansion_coeff] at hc
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero] at hc
    rw [← hc]
    classical simp [theta4PS, substNeg, theta3PS]
  rw [h0] at h
  refine h.congr fun τ => ?_
  exact UpperHalfPlane.eq_cuspFunction (h := 2) τ (by norm_num) periodic_θ₄

private lemma tendsto_θ₂Factor : Tendsto θ₂Factor atImInfty (𝓝 2) := by
  have h := (analytic_θ₂Factor.continuousAt.tendsto.comp
    (qParam_tendsto_atImInfty (h := 2) (by norm_num)))
  have h0 : cuspFunction 2 θ₂Factor 0 = 2 := by
    have hc := qExp_coeff_unique_fun (h := 2) (by norm_num) analytic_θ₂Factor
      hasSum_θ₂Factor 0
    rw [qExpansion_coeff] at hc
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero] at hc
    rw [← hc]
    classical rw [theta2FactorPS, coeff_mk, if_pos ⟨0, rfl⟩]
    norm_num
  rw [h0] at h
  refine h.congr fun τ => ?_
  exact UpperHalfPlane.eq_cuspFunction (h := 2) τ (by norm_num) periodic_θ₂Factor

private lemma tendsto_A₃ : Tendsto A₃ atImInfty (𝓝 1) := by
  have h := tendsto_θ₃.pow 4
  rw [one_pow] at h
  exact h

private lemma tendsto_A₄ : Tendsto A₄ atImInfty (𝓝 1) := by
  have h := tendsto_θ₄.pow 4
  rw [one_pow] at h
  exact h

private lemma tendsto_A₂ : Tendsto A₂ atImInfty (𝓝 0) := by
  have hA : A₂ = fun τ : ℍ => Function.Periodic.qParam 2 τ * θ₂Factor τ ^ 4 :=
    funext A₂_eq_qParam_mul
  rw [hA]
  have h := (qParam_tendsto_atImInfty (h := 2) (by norm_num)).mul (tendsto_θ₂Factor.pow 4)
  rw [zero_mul] at h
  exact h

private lemma denom_S (τ : ℍ) : denom (ModularGroup.S : SL(2, ℤ)) τ = (τ : ℂ) :=
  ModularGroup.denom_S τ

private lemma denom_T (τ : ℍ) : denom (ModularGroup.T : SL(2, ℤ)) τ = 1 := by
  rw [ModularGroup.denom_apply]
  simp [ModularGroup.T]

private noncomputable def mkLevelOneForm (k : ℤ) (f : ℍ → ℂ)
    (hS : ∀ τ : ℍ, f (ModularGroup.S • τ) = (τ : ℂ) ^ k * f τ)
    (hT : ∀ τ : ℍ, f (ModularGroup.T • τ) = f τ)
    (hhol : MDiff f) (hbdd : IsBoundedAtImInfty f) : ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨γ, rfl⟩
    refine SlashInvariantForm.slash_action_generators_SL2Z ?_ ?_ γ
    · ext τ
      rw [SL_slash_apply, denom_S, hS, mul_right_comm, ← zpow_add₀ (UpperHalfPlane.ne_zero τ)]
      simp
    · ext τ
      rw [SL_slash_apply, denom_T, hT]
      simp
  holo' := hhol
  bdd_at_cusps' := by
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have hinv : f ∣[k] γ = f := by
      refine SlashInvariantForm.slash_action_generators_SL2Z ?_ ?_ γ
      · ext τ
        rw [SL_slash_apply, denom_S, hS, mul_right_comm, ← zpow_add₀ (UpperHalfPlane.ne_zero τ)]
        simp
      · ext τ
        rw [SL_slash_apply, denom_T, hT]
        simp
    rw [hinv]
    exact hbdd

private lemma levelOne_eq_zero_of_lt_twelve {k : ℤ} (hk : k < 12) (f : ModularForm 𝒮ℒ k)
    (h0 : Tendsto f atImInfty (𝓝 0)) : ∀ τ : ℍ, f τ = 0 := by
  have hc0 : (qExpansion 1 f).coeff 0 = 0 := by
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL)
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)]
    exact h0.limUnder_eq
  have hzero : toCuspForm f hc0 = 0 :=
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) (toCuspForm f hc0)
  intro τ
  exact congrArg (fun g : CuspForm 𝒮ℒ k => g τ) hzero

private lemma analytic_jacobi_identity (τ : ℍ) : A₃ τ = A₂ τ + A₄ τ := by
  let f : ℍ → ℂ := fun z => (A₄ z - A₃ z + A₂ z) ^ 2
  have hT : ∀ z : ℍ, f (ModularGroup.T • z) = f z := fun z => by
    show (A₄ (ModularGroup.T • z) - A₃ (ModularGroup.T • z) + A₂ (ModularGroup.T • z)) ^ 2 =
      (A₄ z - A₃ z + A₂ z) ^ 2
    rw [A₄_T, A₃_T, A₂_T]; ring
  have hS : ∀ z : ℍ, f (ModularGroup.S • z) = (z : ℂ) ^ (4 : ℤ) * f z := fun z => by
    show (A₄ (ModularGroup.S • z) - A₃ (ModularGroup.S • z) + A₂ (ModularGroup.S • z)) ^ 2 =
      (z : ℂ) ^ (4 : ℤ) * (A₄ z - A₃ z + A₂ z) ^ 2
    rw [A₄_S, A₃_S, A₂_S, zpow_ofNat]; ring
  have hhol : MDiff f := ((mdifferentiable_A₄.sub mdifferentiable_A₃).add mdifferentiable_A₂).pow 2
  have htend : Tendsto f atImInfty (𝓝 0) := by
    have h1 := ((tendsto_A₄.sub tendsto_A₃).add tendsto_A₂).pow 2
    have hval : ((1 : ℂ) - 1 + 0) ^ 2 = 0 := by norm_num
    rw [hval] at h1
    exact h1
  let F : ModularForm 𝒮ℒ 4 := mkLevelOneForm 4 f hS hT hhol (htend.isBigO_one ℝ)
  have h0 : F τ = 0 := levelOne_eq_zero_of_lt_twelve (by norm_num) F htend τ
  have hsq : (A₄ τ - A₃ τ + A₂ τ) ^ 2 = 0 := h0
  linear_combination -(eq_zero_of_pow_eq_zero hsq)

private lemma analytic_E4_identity (τ : ℍ) :
    E₄ τ = (1 / 2 : ℂ) * (A₂ τ ^ 2 + A₃ τ ^ 2 + A₄ τ ^ 2) := by
  let g : ℍ → ℂ := fun z => (1 / 2 : ℂ) * (A₂ z ^ 2 + A₃ z ^ 2 + A₄ z ^ 2)
  have hT : ∀ z : ℍ, g (ModularGroup.T • z) = g z := fun z => by
    show (1 / 2 : ℂ) * (A₂ (ModularGroup.T • z) ^ 2 + A₃ (ModularGroup.T • z) ^ 2 +
      A₄ (ModularGroup.T • z) ^ 2) = (1 / 2 : ℂ) * (A₂ z ^ 2 + A₃ z ^ 2 + A₄ z ^ 2)
    rw [A₂_T, A₃_T, A₄_T]; ring
  have hS : ∀ z : ℍ, g (ModularGroup.S • z) = (z : ℂ) ^ (4 : ℤ) * g z := fun z => by
    show (1 / 2 : ℂ) * (A₂ (ModularGroup.S • z) ^ 2 + A₃ (ModularGroup.S • z) ^ 2 +
      A₄ (ModularGroup.S • z) ^ 2) = (z : ℂ) ^ (4 : ℤ) *
        ((1 / 2 : ℂ) * (A₂ z ^ 2 + A₃ z ^ 2 + A₄ z ^ 2))
    rw [A₂_S, A₃_S, A₄_S, zpow_ofNat]; ring
  have hhol : MDiff g :=
    (mdifferentiable_const).mul
      (((mdifferentiable_A₂.pow 2).add (mdifferentiable_A₃.pow 2)).add (mdifferentiable_A₄.pow 2))
  have htendg : Tendsto g atImInfty (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 / 2 : ℂ))).mul
      (((tendsto_A₂.pow 2).add (tendsto_A₃.pow 2)).add (tendsto_A₄.pow 2))
    have hval : (1 / 2 : ℂ) * ((0 : ℂ) ^ 2 + 1 ^ 2 + 1 ^ 2) = 1 := by norm_num
    rw [hval] at h1
    exact h1
  let G : ModularForm 𝒮ℒ 4 := mkLevelOneForm 4 g hS hT hhol (htendg.isBigO_one ℝ)
  have htendE4 : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) := by
    have h := (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos
      one_mem_strictPeriods_SL).continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty (h := 1) one_pos)
    have h0 : cuspFunction 1 E₄ 0 = 1 := by
      have hc := E_qExpansion_coeff_zero (show 3 ≤ 4 by norm_num) ⟨2, rfl⟩
      rw [UpperHalfPlane.qExpansion_coeff_zero one_pos
        (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
        (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)] at hc
      rw [UpperHalfPlane.cuspFunction_apply_zero one_pos
        (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
        (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)]
      exact hc
    rw [h0] at h
    exact h.congr fun z =>
      SlashInvariantFormClass.eq_cuspFunction E₄ z one_mem_strictPeriods_SL one_ne_zero
  have htend : Tendsto ((G - E₄ : ModularForm 𝒮ℒ 4) : ℍ → ℂ) atImInfty (𝓝 0) := by
    have hsub := htendg.sub htendE4
    rw [sub_self] at hsub
    exact hsub
  have h0 := levelOne_eq_zero_of_lt_twelve (by norm_num) (G - E₄) htend τ
  change g τ - E₄ τ = 0 at h0
  linear_combination -h0

private lemma analytic_E6_identity (τ : ℍ) :
    E₆ τ = (1 / 2 : ℂ) * (A₃ τ + A₄ τ) * (A₃ τ + A₂ τ) * (A₄ τ - A₂ τ) := by
  let g : ℍ → ℂ := fun z => (1 / 2 : ℂ) * (A₃ z + A₄ z) * (A₃ z + A₂ z) * (A₄ z - A₂ z)
  have hT : ∀ z : ℍ, g (ModularGroup.T • z) = g z := fun z => by
    show (1 / 2 : ℂ) * (A₃ (ModularGroup.T • z) + A₄ (ModularGroup.T • z)) *
      (A₃ (ModularGroup.T • z) + A₂ (ModularGroup.T • z)) *
      (A₄ (ModularGroup.T • z) - A₂ (ModularGroup.T • z)) =
      (1 / 2 : ℂ) * (A₃ z + A₄ z) * (A₃ z + A₂ z) * (A₄ z - A₂ z)
    rw [A₂_T, A₃_T, A₄_T]; ring
  have hS : ∀ z : ℍ, g (ModularGroup.S • z) = (z : ℂ) ^ (6 : ℤ) * g z := fun z => by
    show (1 / 2 : ℂ) * (A₃ (ModularGroup.S • z) + A₄ (ModularGroup.S • z)) *
      (A₃ (ModularGroup.S • z) + A₂ (ModularGroup.S • z)) *
      (A₄ (ModularGroup.S • z) - A₂ (ModularGroup.S • z)) =
      (z : ℂ) ^ (6 : ℤ) * ((1 / 2 : ℂ) * (A₃ z + A₄ z) * (A₃ z + A₂ z) * (A₄ z - A₂ z))
    rw [A₂_S, A₃_S, A₄_S, zpow_ofNat]; ring
  have hhol : MDiff g :=
    (((mdifferentiable_const).mul (mdifferentiable_A₃.add mdifferentiable_A₄)).mul
      (mdifferentiable_A₃.add mdifferentiable_A₂)).mul (mdifferentiable_A₄.sub mdifferentiable_A₂)
  have htendg : Tendsto g atImInfty (𝓝 1) := by
    have h1 := (((tendsto_const_nhds (x := (1 / 2 : ℂ))).mul
      (tendsto_A₃.add tendsto_A₄)).mul (tendsto_A₃.add tendsto_A₂)).mul (tendsto_A₄.sub tendsto_A₂)
    have hval : (1 / 2 : ℂ) * ((1 : ℂ) + 1) * (1 + 0) * (1 - 0) = 1 := by norm_num
    rw [hval] at h1
    exact h1
  let G : ModularForm 𝒮ℒ 6 := mkLevelOneForm 6 g hS hT hhol (htendg.isBigO_one ℝ)
  have htendE6 : Tendsto (E₆ : ℍ → ℂ) atImInfty (𝓝 1) := by
    have h := (ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos
      one_mem_strictPeriods_SL).continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty (h := 1) one_pos)
    have h0 : cuspFunction 1 E₆ 0 = 1 := by
      have hc := E_qExpansion_coeff_zero (show 3 ≤ 6 by norm_num) ⟨3, rfl⟩
      rw [UpperHalfPlane.qExpansion_coeff_zero one_pos
        (ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL)
        (SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL)] at hc
      rw [UpperHalfPlane.cuspFunction_apply_zero one_pos
        (ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL)
        (SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL)]
      exact hc
    rw [h0] at h
    exact h.congr fun z =>
      SlashInvariantFormClass.eq_cuspFunction E₆ z one_mem_strictPeriods_SL one_ne_zero
  have htend : Tendsto ((G - E₆ : ModularForm 𝒮ℒ 6) : ℍ → ℂ) atImInfty (𝓝 0) := by
    have hsub := htendg.sub htendE6
    rw [sub_self] at hsub
    exact hsub
  have h0 := levelOne_eq_zero_of_lt_twelve (by norm_num) (G - E₆) htend τ
  change g τ - E₆ τ = 0 at h0
  linear_combination -h0

/-! Part 5: Transfer via qExpansion 2 to PowerSeries ℚ -/

private lemma analytic_mul {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction 2 f) 0) (hg : AnalyticAt ℂ (cuspFunction 2 g) 0) :
    AnalyticAt ℂ (cuspFunction 2 (f * g)) 0 := by
  rw [cuspFunction_mul hf.continuousAt hg.continuousAt]
  exact hf.mul hg

private lemma analytic_add {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction 2 f) 0) (hg : AnalyticAt ℂ (cuspFunction 2 g) 0) :
    AnalyticAt ℂ (cuspFunction 2 (f + g)) 0 := by
  rw [cuspFunction_add hf.continuousAt hg.continuousAt]
  exact hf.add hg

private lemma analytic_sub {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction 2 f) 0) (hg : AnalyticAt ℂ (cuspFunction 2 g) 0) :
    AnalyticAt ℂ (cuspFunction 2 (f - g)) 0 := by
  rw [cuspFunction_sub hf.continuousAt hg.continuousAt]
  exact hf.sub hg

private lemma cuspFunction_two_one : cuspFunction 2 (1 : ℍ → ℂ) = fun _ => 1 := by
  ext z
  by_cases hz : z = 0
  · subst hz
    simp only [cuspFunction, Function.Periodic.cuspFunction, Function.update_self]
    change (𝓝[≠] (0 : ℂ)).limUnder (fun _ => (1 : ℂ)) = 1
    exact (tendsto_const_nhds.mono_left nhdsWithin_le_nhds).limUnder_eq
  · simp [cuspFunction, Function.Periodic.cuspFunction, hz]

private lemma analytic_pow {f : ℍ → ℂ} (hf : AnalyticAt ℂ (cuspFunction 2 f) 0) :
    ∀ n : ℕ, AnalyticAt ℂ (cuspFunction 2 (f ^ n)) 0
  | 0 => by
    have h1 : (f ^ 0 : ℍ → ℂ) = 1 := rfl
    rw [h1, cuspFunction_two_one]
    exact analyticAt_const
  | n + 1 => by
    rw [pow_succ]
    exact analytic_mul (analytic_pow hf n) hf

private lemma qExpansion_pow {f : ℍ → ℂ} (hf : AnalyticAt ℂ (cuspFunction 2 f) 0) :
    ∀ n : ℕ, qExpansion 2 (f ^ n) = qExpansion 2 f ^ n
  | 0 => by
    refine PowerSeries.ext fun m => ?_
    have h1 : (f ^ 0 : ℍ → ℂ) = 1 := rfl
    rw [h1, pow_zero, qExpansion_coeff, cuspFunction_two_one, PowerSeries.coeff_one]
    cases m with
    | zero => simp
    | succ m =>
      rw [if_neg (Nat.succ_ne_zero m), iteratedDeriv_const, if_neg (Nat.succ_ne_zero m), mul_zero]
  | n + 1 => by
    rw [pow_succ, pow_succ, qExpansion_mul (analytic_pow hf n) hf, qExpansion_pow hf n]

private lemma qExp2_θ₃ : qExpansion 2 θ₃ = PowerSeries.map (algebraMap ℚ ℂ) theta3PS := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_map]
  exact (qExp_coeff_unique_fun (h := 2) (by norm_num) analytic_θ₃ hasSum_θ₃ n).symm

private lemma qExp2_θ₄ : qExpansion 2 θ₄ = PowerSeries.map (algebraMap ℚ ℂ) theta4PS := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_map]
  exact (qExp_coeff_unique_fun (h := 2) (by norm_num) analytic_θ₄ hasSum_θ₄ n).symm

private lemma qExp2_θ₂Factor :
    qExpansion 2 θ₂Factor = PowerSeries.map (algebraMap ℚ ℂ) theta2FactorPS := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_map]
  exact (qExp_coeff_unique_fun (h := 2) (by norm_num) analytic_θ₂Factor
    hasSum_θ₂Factor n).symm

private lemma qExp2_qParam_two : qExpansion 2 (fun τ : ℍ => Function.Periodic.qParam 2 τ) = X := by
  refine PowerSeries.ext fun n => ?_
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ => ((X : PowerSeries ℂ).coeff m) •
      Function.Periodic.qParam 2 τ ^ m) (Function.Periodic.qParam 2 τ) := fun τ => by
    have h1 := hasSum_single (b := (1 : ℕ)) (f := fun m : ℕ => ((X : PowerSeries ℂ).coeff m) •
        Function.Periodic.qParam 2 τ ^ m) (fun m hm => by simp [coeff_X, hm])
    simpa [coeff_X] using h1
  exact (qExp_coeff_unique_fun (h := 2) (by norm_num)
    analytic_qParam_two hsum n).symm

private lemma analytic_A₃ : AnalyticAt ℂ (cuspFunction 2 A₃) 0 := analytic_pow analytic_θ₃ 4
private lemma analytic_A₄ : AnalyticAt ℂ (cuspFunction 2 A₄) 0 := analytic_pow analytic_θ₄ 4
private lemma analytic_A₂ : AnalyticAt ℂ (cuspFunction 2 A₂) 0 := by
  have : A₂ = (fun τ : ℍ => Function.Periodic.qParam 2 τ) * θ₂Factor ^ 4 := funext A₂_eq_qParam_mul
  rw [this]
  exact analytic_mul analytic_qParam_two (analytic_pow analytic_θ₂Factor 4)

private lemma qExp2_A₃ : qExpansion 2 A₃ = PowerSeries.map (algebraMap ℚ ℂ) a3PS := by
  have hA : A₃ = θ₃ ^ 4 := rfl
  rw [hA, qExpansion_pow analytic_θ₃ 4, qExp2_θ₃, a3PS, map_pow]

private lemma qExp2_A₄ : qExpansion 2 A₄ = PowerSeries.map (algebraMap ℚ ℂ) a4PS := by
  have hA : A₄ = θ₄ ^ 4 := rfl
  rw [hA, qExpansion_pow analytic_θ₄ 4, qExp2_θ₄, a4PS, map_pow]

private lemma qExp2_A₂ : qExpansion 2 A₂ = PowerSeries.map (algebraMap ℚ ℂ) a2PS := by
  have hA : A₂ = (fun τ : ℍ => Function.Periodic.qParam 2 τ) * θ₂Factor ^ 4 :=
    funext A₂_eq_qParam_mul
  rw [hA, UpperHalfPlane.qExpansion_mul analytic_qParam_two (analytic_pow analytic_θ₂Factor 4),
    qExp2_qParam_two, qExpansion_pow analytic_θ₂Factor 4, qExp2_θ₂Factor, a2PS,
    map_mul, PowerSeries.map_X, map_pow]

private lemma qExp1_E4_coeff (m : ℕ) : (qExpansion 1 E₄).coeff m = ((e4.coeff m : ℚ) : ℂ) := by
  have h1 := E_qExpansion_coeff (show 3 ≤ 4 by norm_num) ⟨2, rfl⟩ 1
  rw [E₄_qExpansion_coeff_one] at h1
  simp only [one_ne_zero, ↓reduceIte, ArithmeticFunction.sigma_one, Nat.cast_one, mul_one] at h1
  have hcoef : -(2 * (4 : ℕ) / bernoulli 4 : ℂ) = 240 := h1.symm
  have hm := E_qExpansion_coeff (show 3 ≤ 4 by norm_num) ⟨2, rfl⟩ m
  rw [hcoef] at hm
  rw [hm, e4, coeff_mk]
  split_ifs with hz
  · simp
  · rw [ArithmeticFunction.sigma_apply]
    push_cast; ring_nf

private lemma qExp1_E6_coeff (m : ℕ) : (qExpansion 1 E₆).coeff m = ((e6.coeff m : ℚ) : ℂ) := by
  have h1 := E_qExpansion_coeff (show 3 ≤ 6 by norm_num) ⟨3, rfl⟩ 1
  rw [E₆_qExpansion_coeff_one] at h1
  simp only [one_ne_zero, ↓reduceIte, ArithmeticFunction.sigma_one, Nat.cast_one, mul_one] at h1
  have hcoef : -(2 * (6 : ℕ) / bernoulli 6 : ℂ) = -504 := h1.symm
  have hm := E_qExpansion_coeff (show 3 ≤ 6 by norm_num) ⟨3, rfl⟩ m
  rw [hcoef] at hm
  rw [hm, e6, coeff_mk]
  split_ifs with hz
  · simp
  · rw [ArithmeticFunction.sigma_apply]
    push_cast; ring_nf

private lemma qExp2_of_levelOne {k : ℤ} (F : ModularForm 𝒮ℒ k) (g : PowerSeries ℚ)
    (hg : ∀ m : ℕ, (qExpansion 1 F).coeff m = ((g.coeff m : ℚ) : ℂ)) :
    qExpansion 2 (F : ℍ → ℂ) = PowerSeries.map (algebraMap ℚ ℂ) (substPow 2 g) := by
  have : Fact (IsCusp OnePoint.infty 𝒮ℒ) :=
    ⟨(𝒮ℒ).isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL⟩
  have hper1 : Function.Periodic ((F : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL
  have hper2 : Function.Periodic ((F : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) 2 := by
    intro z
    have h1 := hper1 z
    have h2 := hper1 (z + 1)
    simpa [add_assoc, one_add_one_eq_two] using h2.trans h1
  have han2 : AnalyticAt ℂ (cuspFunction 2 (F : ℍ → ℂ)) 0 :=
    analyticAt_cuspFunction_zero (by norm_num) hper2 F.holo'
      (ModularFormClass.bdd_at_infty F)
  have hsum2 : ∀ τ : ℍ, HasSum (fun n : ℕ => (((substPow 2 g).coeff n : ℚ) : ℂ) •
      Function.Periodic.qParam 2 τ ^ n) (F τ) := by
    intro τ
    have hsum1 := UpperHalfPlane.hasSum_qExpansion one_pos hper1 F.holo'
      (ModularFormClass.bdd_at_infty F) τ
    let f : ℕ → ℕ := fun m => 2 * m
    have hf : Function.Injective f := fun a b h => by dsimp [f] at h; omega
    refine (hf.hasSum_iff ?_).mp ?_
    · intro n hn
      have hnot : ¬ (2 ∣ n) := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
      simp [coeff_substPow, hnot]
    · refine hsum1.congr_fun fun m => ?_
      dsimp [Function.comp, f]
      rw [coeff_substPow_mul (by norm_num), hg m]
      have hq : Function.Periodic.qParam 1 τ = Function.Periodic.qParam 2 τ ^ 2 := by
        rw [qParam_two, Function.Periodic.qParam, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hq, ← pow_mul]
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_map]
  exact (qExp_coeff_unique_fun (h := 2) (by norm_num) han2 hsum2 n).symm

private lemma powerSeries_rat_eq_of_map {f g : PowerSeries ℚ}
    (h : PowerSeries.map (algebraMap ℚ ℂ) f = PowerSeries.map (algebraMap ℚ ℂ) g) : f = g := by
  refine PowerSeries.ext fun n => ?_
  have hn := congrArg (coeff n) h
  simp only [PowerSeries.coeff_map] at hn
  exact Rat.cast_injective hn

private lemma a3_eq_a2_add_a4 : a3PS = a2PS + a4PS := by
  apply powerSeries_rat_eq_of_map
  have hfun : A₃ = A₂ + A₄ := funext analytic_jacobi_identity
  have hq := congrArg (qExpansion 2) hfun
  rw [qExpansion_add analytic_A₂ analytic_A₄, qExp2_A₃, qExp2_A₂, qExp2_A₄, ← map_add] at hq
  exact hq

private lemma substPow_e4_eq : substPow 2 e4 = C (1 / 2) * (a2PS ^ 2 + a3PS ^ 2 + a4PS ^ 2) := by
  apply powerSeries_rat_eq_of_map
  have hfun : (E₄ : ℍ → ℂ) = (1 / 2 : ℂ) • (A₂ ^ 2 + A₃ ^ 2 + A₄ ^ 2) := by
    ext τ; exact analytic_E4_identity τ
  have hq := congrArg (qExpansion 2) hfun
  have hA22 := analytic_pow analytic_A₂ 2
  have hA32 := analytic_pow analytic_A₃ 2
  have hA42 := analytic_pow analytic_A₄ 2
  rw [qExp2_of_levelOne E₄ e4 qExp1_E4_coeff,
    qExpansion_smul (analytic_add (analytic_add hA22 hA32) hA42),
    qExpansion_add (analytic_add hA22 hA32) hA42,
    qExpansion_add hA22 hA32,
    qExpansion_pow analytic_A₂ 2, qExpansion_pow analytic_A₃ 2, qExpansion_pow analytic_A₄ 2,
    qExp2_A₂, qExp2_A₃, qExp2_A₄] at hq
  rw [hq]
  simp only [map_mul, map_add, map_pow, PowerSeries.map_C]
  rw [PowerSeries.smul_eq_C_mul, show (1 / 2 : ℂ) = (algebraMap ℚ ℂ) (1 / 2) by norm_num]

private lemma substPow_e6_eq :
    substPow 2 e6 = C (1 / 2) * (a3PS + a4PS) * (a3PS + a2PS) * (a4PS - a2PS) := by
  apply powerSeries_rat_eq_of_map
  have hfun : (E₆ : ℍ → ℂ) = (1 / 2 : ℂ) • ((A₃ + A₄) * (A₃ + A₂) * (A₄ - A₂)) := by
    ext τ
    change E₆ τ = (1 / 2 : ℂ) * ((A₃ τ + A₄ τ) * (A₃ τ + A₂ τ) * (A₄ τ - A₂ τ))
    rw [analytic_E6_identity τ]; ring
  have hq := congrArg (qExpansion 2) hfun
  have h1 := analytic_add analytic_A₃ analytic_A₄
  have h2 := analytic_add analytic_A₃ analytic_A₂
  have h3 := analytic_sub analytic_A₄ analytic_A₂
  rw [qExp2_of_levelOne E₆ e6 qExp1_E6_coeff,
    qExpansion_smul (analytic_mul (analytic_mul h1 h2) h3),
    qExpansion_mul (analytic_mul h1 h2) h3,
    qExpansion_mul h1 h2,
    qExpansion_add analytic_A₃ analytic_A₄,
    qExpansion_add analytic_A₃ analytic_A₂,
    qExpansion_sub analytic_A₄ analytic_A₂,
    qExp2_A₂, qExp2_A₃, qExp2_A₄] at hq
  rw [hq]
  simp only [map_mul, map_add, map_sub, PowerSeries.map_C]
  rw [PowerSeries.smul_eq_C_mul, show (1 / 2 : ℂ) = (algebraMap ℚ ℂ) (1 / 2) by norm_num]
  ring

/-! Part 6: Elliptic-curve 2-isogeny geometry over any characteristic-zero field -/

section Curve

variable {K : Type*} [Field K]

private lemma modelJ_eq_j (W : WeierstrassCurve K) [W.IsElliptic] :
    modelJ W = W.j := by
  rw [modelJ, WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ', div_eq_mul_inv,
    mul_comm]

private lemma short_c4 (A B : K) : (shortModel A B).c₄ = -48 * A := by
  simp [shortModel, c₄, b₂, b₄]
  ring

private lemma short_c6 (A B : K) : (shortModel A B).c₆ = -864 * B := by
  simp [shortModel, c₆, b₂, b₄, b₆]
  ring

private lemma short_delta (A B : K) : (shortModel A B).Δ = 16 * (-4 * A ^ 3 - 27 * B ^ 2) := by
  simp [shortModel, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

private lemma pointed_c4 (u v : K) : (pointedModel u v).c₄ = 16 * (u ^ 2 - 3 * v) := by
  simp [pointedModel, c₄, b₂, b₄]
  ring

private lemma pointed_delta (u v : K) :
    (pointedModel u v).Δ = 16 * v ^ 2 * (u ^ 2 - 4 * v) := by
  simp [pointedModel, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

private lemma quotient_c4 (u v : K) : (quotientModel u v).c₄ = 16 * (u ^ 2 + 12 * v) := by
  rw [quotientModel, pointed_c4]
  ring

private lemma quotient_delta (u v : K) :
    (quotientModel u v).Δ = 256 * v * (u ^ 2 - 4 * v) ^ 2 := by
  rw [quotientModel, pointed_delta]
  ring

variable [CharZero K]

private lemma quotient_properties (u v : K) (hv : v ≠ 0) (hw : u ^ 2 - 4 * v ≠ 0) :
    (quotientModel u v).Δ ≠ 0 ∧
    (∀ x y : K, x ≠ 0 → y ^ 2 = x ^ 3 + u * x ^ 2 + v * x →
      let W := (pointedModel u v).toAffine
      W.addX x 0 (y / x) = v / x ∧
      W.addY x 0 y (y / x) = -v * y / x ^ 2 ∧
      quotientY v x y ^ 2 =
        quotientX u v x ^ 3 - 2 * u * quotientX u v x ^ 2 +
          (u ^ 2 - 4 * v) * quotientX u v x) ∧
    (∀ x y : K, x ≠ 0 →
      quotientX u v (v / x) = quotientX u v x ∧
      quotientY v (v / x) (-v * y / x ^ 2) = quotientY v x y) ∧
    (∀ x z : K, x ≠ 0 → z ≠ 0 →
      (quotientX u v x = quotientX u v z ↔ x = z ∨ x * z = v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [quotient_delta]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hv) (pow_ne_zero _ hw)
  · intro x y hx hy
    dsimp only
    have hX : (pointedModel u v).toAffine.addX x 0 (y / x) = v / x := by
      simp [Affine.addX, pointedModel]
      rw [div_pow, hy]
      field_simp
      ring
    refine ⟨hX, ?_, ?_⟩
    · unfold Affine.addY Affine.negAddY
      rw [hX]
      simp [Affine.negY, pointedModel]
      field_simp
      ring
    · unfold quotientY quotientX
      rw [mul_pow, hy]
      field_simp
      ring
  · intro x y hx
    constructor <;> simp only [quotientX, quotientY] <;> field_simp <;> ring
  · intro x z hx hz
    rw [← sub_eq_zero]
    have h : quotientX u v x - quotientX u v z =
        (x - z) * (x * z - v) / (x * z) := by
      unfold quotientX
      field_simp
      ring
    rw [h, div_eq_zero_iff]
    simp [hx, hz, mul_eq_zero, sub_eq_zero]

private lemma pointed_parameters (u v : K) (hv : v ≠ 0) (hw : u ^ 2 - 4 * v ≠ 0) :
    let T := 256 * v / (u ^ 2 - 4 * v)
    modelJ (pointedModel u v) = (T + 256) ^ 3 / T ^ 2 ∧
      modelJ (quotientModel u v) = (T + 16) ^ 3 / T := by
  dsimp only
  unfold modelJ
  rw [pointed_c4, pointed_delta, quotient_c4, quotient_delta]
  set w := u ^ 2 - 4 * v with hwdef
  change w ≠ 0 at hw
  have h₁ : 256 * v / w + 256 = 256 * (u ^ 2 - 3 * v) / w := by
    apply (eq_div_iff hw).2
    rw [add_mul, div_mul_cancel₀ _ hw, hwdef]
    ring
  have h₂ : 256 * v / w + 16 = 16 * (u ^ 2 + 12 * v) / w := by
    apply (eq_div_iff hw).2
    rw [add_mul, div_mul_cancel₀ _ hw, hwdef]
    ring
  rw [h₁, h₂]
  constructor <;> (field_simp [hv, hw]; try ring)

omit [CharZero K] in
private lemma rotate {A B r s t : K} (h : IsRootTriple A B r s t) :
    IsRootTriple A B s t r := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> first | linear_combination h₁ | linear_combination h₂ |
    linear_combination h₃

omit [CharZero K] in
private lemma root_from_triple {A B r s t : K} (h : IsRootTriple A B r s t) :
    r ^ 3 + A * r + B = 0 := by
  obtain ⟨hs, ha, hb⟩ := h
  have ht : t = -r - s := by linear_combination hs
  rw [← ha, ← hb, ht]
  ring

omit [CharZero K] in
private lemma translated_invariants (A B r : K) (hr : r ^ 3 + A * r + B = 0) :
    (pointedModel (3 * r) (3 * r ^ 2 + A)).c₄ = (shortModel A B).c₄ ∧
      (pointedModel (3 * r) (3 * r ^ 2 + A)).Δ = (shortModel A B).Δ := by
  rw [pointed_c4, short_c4, pointed_delta, short_delta]
  have hb : B = -(r ^ 3 + A * r) := by linear_combination hr
  rw [hb]
  constructor <;> ring

private lemma branch_parameters (A B r s t : K)
    (hΔ : (shortModel A B).Δ ≠ 0) (h : IsRootTriple A B r s t) :
    (r - s) ≠ 0 ∧ (r - t) ≠ 0 ∧ (s - t) ≠ 0 ∧ param r s t ≠ 0 ∧
    modelJ (shortModel A B) = (param r s t + 256) ^ 3 / param r s t ^ 2 ∧
    neighbour A r = (param r s t + 16) ^ 3 / param r s t := by
  obtain ⟨hs, ha, hb⟩ := h
  have ht : t = -r - s := by linear_combination hs
  have hv : 3 * r ^ 2 + A = (r - s) * (r - t) := by rw [← ha, ht]; ring
  have hw : (3 * r) ^ 2 - 4 * (3 * r ^ 2 + A) = (s - t) ^ 2 := by
    rw [← ha, ht]
    ring
  have hr := root_from_triple (show IsRootTriple A B r s t from ⟨hs, ha, hb⟩)
  obtain ⟨hc, hd⟩ := translated_invariants A B r hr
  have hd' : (pointedModel (3 * r) (3 * r ^ 2 + A)).Δ ≠ 0 := hd ▸ hΔ
  rw [pointed_delta] at hd'
  obtain ⟨hv', hw'⟩ := mul_ne_zero_iff.mp hd'
  have hv'' : 3 * r ^ 2 + A ≠ 0 := by
    intro hz
    simp [hz] at hv'
  have hrt : (r - s) * (r - t) ≠ 0 := hv ▸ hv''
  obtain ⟨hrs, hrt⟩ := mul_ne_zero_iff.mp hrt
  have hst : s - t ≠ 0 := by
    intro hz
    simp [hw, hz] at hw'
  have hparam : param r s t = 256 * (3 * r ^ 2 + A) /
      ((3 * r) ^ 2 - 4 * (3 * r ^ 2 + A)) := by rw [hw, hv, param, mul_assoc]
  have hj : modelJ (pointedModel (3 * r) (3 * r ^ 2 + A)) =
      modelJ (shortModel A B) := by simp only [modelJ, hc, hd]
  have ⟨hsource, htarget⟩ := pointed_parameters (3 * r) (3 * r ^ 2 + A) hv'' hw'
  refine ⟨hrs, hrt, hst, ?_, ?_, ?_⟩
  · rw [hparam]
    exact div_ne_zero (mul_ne_zero (by norm_num) hv'') hw'
  · rwa [hj, ← hparam] at hsource
  · rwa [← hparam] at htarget

private lemma param_symmetric (r s t : K) (hrs : r - s ≠ 0) (hrt : r - t ≠ 0)
    (hst : s - t ≠ 0) :
    let T := param r s t
    let U := param s t r
    let V := param t r s
    T * U + T * V + U * V = 3 * 256 ^ 2 ∧ T * U * V = -(256 ^ 3) := by
  have hts : t - s ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hst).symm
  have htr : t - r ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hrt).symm
  have hsr : s - r ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hrs).symm
  dsimp [param]
  constructor <;> field_simp <;> ring

private lemma trace_calc (J T U V : K) (hT : T ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hJ : J = (T + 256) ^ 3 / T ^ 2)
    (hp : T * U + T * V + U * V = 3 * 256 ^ 2) (hq : T * U * V = -(256 ^ 3)) :
    (T + 16) ^ 3 / T + (U + 16) ^ 3 / U + (V + 16) ^ 3 / V =
      J ^ 2 + (-1488 : K) * J + 162000 := by
  have hs : T + U + V = J - 3 * 256 := by
    have h := (eq_div_iff (pow_ne_zero 2 hT)).mp hJ
    apply (mul_right_inj' (pow_ne_zero 2 hT)).mp
    linear_combination -hq + T * hp - h
  have hi : 1 / T + 1 / U + 1 / V = -(3 / 256 : K) := by
    field_simp
    linear_combination 256 * hp + 3 * hq
  have expand (x : K) (hx : x ≠ 0) :
      (x + 16) ^ 3 / x = x ^ 2 + 48 * x + 768 + 4096 * (1 / x) := by
    field_simp
    ring
  rw [expand T hT, expand U hU, expand V hV]
  calc
    _ = (T + U + V) ^ 2 - 2 * (T * U + T * V + U * V) +
        48 * (T + U + V) + 3 * 768 + 4096 * (1 / T + 1 / U + 1 / V) := by ring
    _ = _ := by rw [hs, hp, hi]; ring

private lemma zero_branch (T : K) (hT : T ≠ 0) (h : (0 : K) = (T + 256) ^ 3 / T ^ 2) :
    (T + 16) ^ 3 / T = 16 * (16 - 1) ^ 3 := by
  have hc : (T + 256) ^ 3 = 0 := by
    have hh := (eq_div_iff (pow_ne_zero 2 hT)).mp h
    simpa using hh.symm
  rw [show T = -256 by linear_combination (eq_zero_of_pow_eq_zero hc : T + 256 = 0)]
  norm_num

private lemma all_branches (A B r s t : K) (hΔ : (shortModel A B).Δ ≠ 0)
    (h : IsRootTriple A B r s t) :
    let J := modelJ (shortModel A B)
    let T := param r s t
    T ≠ 0 ∧ J = (T + 256) ^ 3 / T ^ 2 ∧
    neighbour A r = (T + 16) ^ 3 / T ∧
    levelTwoTrace A r s t = J ^ 2 + ((-1488 : ℚ) : K) * J + ((162000 : ℚ) : K) ∧
    (J = 0 → neighbour A r = 16 * (16 - 1) ^ 3 ∧
      neighbour A s = 16 * (16 - 1) ^ 3 ∧ neighbour A t = 16 * (16 - 1) ^ 3) := by
  obtain ⟨hrs, hrt, hst, hp, hJ, hR⟩ := branch_parameters A B r s t hΔ h
  obtain ⟨_, _, _, hq, hJ', hS⟩ := branch_parameters A B s t r hΔ (rotate h)
  obtain ⟨_, _, _, hz, hJ'', hT⟩ := branch_parameters A B t r s hΔ (rotate (rotate h))
  obtain ⟨h₂, h₃⟩ := param_symmetric r s t hrs hrt hst
  refine ⟨hp, hJ, hR, ?_, ?_⟩
  · unfold levelTwoTrace
    rw [hR, hS, hT]
    push_cast
    exact trace_calc _ _ _ _ hp hq hz hJ h₂ h₃
  · intro hj
    rw [hj] at hJ hJ' hJ''
    exact ⟨hR.trans (zero_branch _ hp hJ),
      hS.trans (zero_branch _ hq hJ'), hT.trans (zero_branch _ hz hJ'')⟩

end Curve

/-! Part 7: The qCurve bridge and identification of its three 2-neighbours -/

private lemma qField_charZero : CharZero QField :=
  charZero_of_injective_ringHom (f := qImage.comp C)
    ((IsFractionRing.injective (PowerSeries ℚ) QField).comp C_injective)

private lemma qImage_X_ne_zero : qImage X ≠ 0 :=
  fun h => X_ne_zero ((IsFractionRing.injective (PowerSeries ℚ) QField)
    (h.trans qImage.map_zero.symm))

private lemma qImage_C_rat (q : ℚ) : qImage (C q) = (q : QField) := by
  let _ : CharZero QField := qField_charZero
  exact map_ratCast (qImage.comp C) q

private lemma qImage_delta_eq : qImage e4 ^ 3 / qImage delta = jAtHalf := by
  have hx := qImage_X_ne_zero
  have hd : qImage deltaUnit ≠ 0 := by
    intro h
    have H := congrArg constantCoeff ((IsFractionRing.injective _ _) (h.trans qImage.map_zero.symm))
    rw [delta_data.2.1, map_zero] at H
    exact one_ne_zero H
  have hΔ : qImage delta = qImage X * qImage deltaUnit := by rw [delta_shift, map_mul]
  have hu : qImage deltaUnit * qImage (invOfUnit deltaUnit 1) = 1 := by
    rw [← map_mul, unit_inv, map_one]
  rw [hΔ, jAtHalf, qJ, map_mul, map_pow]
  field_simp [hx, hd]
  linear_combination -(qImage e4 ^ 3) * hu

private lemma qImage_substNeg_delta_eq :
    qImage (substNeg e4) ^ 3 / qImage (substNeg delta) = jAtNegHalf := by
  have hx := qImage_X_ne_zero
  have hdu0 : constantCoeff (substNeg deltaUnit) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, substNeg, coeff_rescale]
    simpa [coeff_zero_eq_constantCoeff_apply] using delta_data.2.1
  have hd : qImage (substNeg deltaUnit) ≠ 0 := by
    intro h
    have H := congrArg constantCoeff ((IsFractionRing.injective _ _) (h.trans qImage.map_zero.symm))
    rw [hdu0, map_zero] at H
    exact one_ne_zero H
  have hΔ : substNeg delta = -X * substNeg deltaUnit := by
    have h := congrArg (PowerSeries.rescale (-1 : ℚ)) delta_shift
    rw [map_mul] at h
    change substNeg delta = substNeg X * substNeg deltaUnit at h
    rwa [substNeg_X] at h
  have hu : substNeg deltaUnit * substNeg (invOfUnit deltaUnit 1) = 1 := by
    have h := congrArg (PowerSeries.rescale (-1 : ℚ)) unit_inv
    rw [map_mul, map_one] at h
    exact h
  have hqJ : substNeg qJ = substNeg e4 ^ 3 * substNeg (invOfUnit deltaUnit 1) := by
    have hdef : qJ = e4 ^ 3 * invOfUnit deltaUnit 1 := rfl
    have h := congrArg (PowerSeries.rescale (-1 : ℚ)) hdef
    rw [map_mul, map_pow] at h
    exact h
  have hΔ' : qImage (substNeg delta) = (-qImage X) * qImage (substNeg deltaUnit) := by
    rw [hΔ, map_mul, map_neg]
  have hu' : qImage (substNeg deltaUnit) * qImage (substNeg (invOfUnit deltaUnit 1)) = 1 := by
    rw [← map_mul, hu, map_one]
  rw [hΔ', jAtNegHalf, hqJ, map_mul, map_pow]
  field_simp [hx, hd]
  linear_combination (qImage (substNeg e4) ^ 3) * hu'

private lemma qImage_substPow_delta_eq {k : ℕ} (hk : 0 < k) :
    qImage (substPow k delta) ≠ 0 ∧
      qImage (substPow k e4) ^ 3 / qImage (substPow k delta) =
        qImage (substPow k qJ) / qImage (X ^ k) := by
  have hx := qImage_X_ne_zero
  have hxk : qImage (X ^ k) ≠ 0 := by rw [map_pow]; exact pow_ne_zero k hx
  have hdu0 : constantCoeff (substPow k deltaUnit) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_substPow, if_pos (dvd_zero k), Nat.zero_div]
    simpa [coeff_zero_eq_constantCoeff_apply] using delta_data.2.1
  have hd : qImage (substPow k deltaUnit) ≠ 0 := by
    intro h
    have H := congrArg constantCoeff ((IsFractionRing.injective _ _) (h.trans qImage.map_zero.symm))
    rw [hdu0, map_zero] at H
    exact one_ne_zero H
  have hΔ : substPow k delta = X ^ k * substPow k deltaUnit := by
    have h := congrArg (substPowHom hk) delta_shift
    rw [map_mul] at h
    change substPow k delta = substPow k X * substPow k deltaUnit at h
    rwa [substPow_X hk] at h
  have hu : substPow k deltaUnit * substPow k (invOfUnit deltaUnit 1) = 1 := by
    have h := congrArg (substPowHom hk) unit_inv
    rw [map_mul, map_one] at h
    exact h
  have hqJ : substPow k qJ = substPow k e4 ^ 3 * substPow k (invOfUnit deltaUnit 1) := by
    have hdef : qJ = e4 ^ 3 * invOfUnit deltaUnit 1 := rfl
    have h := congrArg (substPowHom hk) hdef
    rw [map_mul, map_pow] at h
    exact h
  have hΔ' : qImage (substPow k delta) = qImage (X ^ k) * qImage (substPow k deltaUnit) := by
    rw [hΔ, map_mul]
  have hu' : qImage (substPow k deltaUnit) * qImage (substPow k (invOfUnit deltaUnit 1)) = 1 := by
    rw [← map_mul, hu, map_one]
  refine ⟨hΔ'.symm ▸ mul_ne_zero hxk hd, ?_⟩
  rw [hΔ', hqJ, map_mul, map_pow]
  have he4p : qImage (substPow k e4 ^ 3) = qImage (substPow k e4) ^ 3 := map_pow _ _ _
  rw [he4p]
  field_simp [hxk, hd]
  linear_combination -(qImage (substPow k e4) ^ 3) * hu'

private lemma qCurve_bridge : qCurve.Δ ≠ 0 ∧ modelJ qCurve = jAtQ := by
  let _ : CharZero QField := qField_charZero
  have hc4 : qCurve.c₄ = qImage (substPow 2 e4) := by
    rw [qCurve, short_c4]; ring
  have hc6 : qCurve.c₆ = qImage (substPow 2 e6) := by
    rw [qCurve, short_c6]; ring
  have hΔps : substPow 2 delta = C (1 / 1728) * (substPow 2 e4 ^ 3 - substPow 2 e6 ^ 2) := by
    have hdef : delta = C (1 / 1728) * (e4 ^ 3 - e6 ^ 2) := rfl
    have h := congrArg (substPowHom (by norm_num : 0 < 2)) hdef
    rw [map_mul, map_sub, map_pow, map_pow] at h
    change substPow 2 delta = substPow 2 (C (1 / 1728)) *
      (substPow 2 e4 ^ 3 - substPow 2 e6 ^ 2) at h
    rwa [substPow_C (by norm_num)] at h
  have hΔ : qCurve.Δ = qImage (substPow 2 delta) := by
    have h := qCurve.c_relation
    rw [hc4, hc6] at h
    rw [hΔps, map_mul, map_sub, map_pow, map_pow, qImage_C_rat, ← h]
    push_cast; ring
  obtain ⟨hdne, hdiv⟩ := qImage_substPow_delta_eq (k := 2) (by norm_num)
  refine ⟨hΔ.symm ▸ hdne, ?_⟩
  rw [modelJ, hc4, hΔ, hdiv, jAtQ]

private lemma a3_mul_a4 : a3PS * a4PS = substPow 2 a4PS ^ 2 := by
  have hmul : theta3PS ^ 2 * theta4PS ^ 2 = substPow 2 a4PS := by
    rw [landen_theta3_sq, landen_theta4_sq]
    have h1 : (substPow 2 (theta3PS ^ 2) + X * substPow 2 (theta2FactorPS ^ 2)) *
        (substPow 2 (theta3PS ^ 2) - X * substPow 2 (theta2FactorPS ^ 2)) =
        substPow 2 (theta3PS ^ 2) ^ 2 - X ^ 2 * substPow 2 (theta2FactorPS ^ 2) ^ 2 := by ring
    rw [h1]
    have h3 : substPow 2 (theta3PS ^ 2) ^ 2 = substPow 2 a3PS := by
      rw [sq, ← substPow_mul (k := 2) (by norm_num), a3PS,
        show theta3PS ^ 2 * theta3PS ^ 2 = theta3PS ^ 4 by ring]
    have h2 : X ^ 2 * substPow 2 (theta2FactorPS ^ 2) ^ 2 = substPow 2 a2PS := by
      rw [← substPow_X (by norm_num : 0 < 2), sq, ← substPow_mul (k := 2) (by norm_num),
        ← substPow_mul (k := 2) (by norm_num), a2PS,
        show theta2FactorPS ^ 2 * theta2FactorPS ^ 2 = theta2FactorPS ^ 4 by ring]
    rw [h3, h2]
    have hsub : a4PS = a3PS - a2PS := by linear_combination -a3_eq_a2_add_a4
    rw [hsub]
    have hhom := (substPowHom (by norm_num : 0 < 2)).map_sub a3PS a2PS
    exact hhom.symm
  calc a3PS * a4PS = (theta3PS ^ 2 * theta4PS ^ 2) ^ 2 := by rw [a3PS, a4PS]; ring
    _ = substPow 2 a4PS ^ 2 := by rw [hmul]

private lemma a2_sq : a2PS ^ 2 = C 16 * substPow 2 a2PS * substPow 2 a3PS := by
  have h1 : theta3PS ^ 2 - theta4PS ^ 2 = C 2 * X * substPow 2 (theta2FactorPS ^ 2) := by
    conv_lhs => rw [landen_theta3_sq, landen_theta4_sq]
    rw [map_ofNat C 2]; ring
  have h2 : theta3PS ^ 2 + theta4PS ^ 2 = C 2 * substPow 2 (theta3PS ^ 2) := by
    conv_lhs => rw [landen_theta3_sq, landen_theta4_sq]
    rw [map_ofNat C 2]; ring
  have ha2 : a2PS = C 4 * X * substPow 2 (theta2FactorPS ^ 2 * theta3PS ^ 2) := by
    have hdiff : a2PS = (theta3PS ^ 2 - theta4PS ^ 2) * (theta3PS ^ 2 + theta4PS ^ 2) := by
      have : a2PS = a3PS - a4PS := by linear_combination -a3_eq_a2_add_a4
      rw [this, a3PS, a4PS]; ring
    rw [hdiff, h1, h2, substPow_mul (k := 2) (by norm_num), map_ofNat C 4, map_ofNat C 2]
    ring
  calc a2PS ^ 2
      = (C (4 : ℚ) * X * substPow 2 (theta2FactorPS ^ 2 * theta3PS ^ 2)) ^ 2 := by rw [ha2]
    _ = C 16 * (X ^ 2 * substPow 2 (theta2FactorPS ^ 2 * theta3PS ^ 2) ^ 2) := by
        rw [map_ofNat C 4, map_ofNat C 16]; ring
    _ = C 16 * (substPow 2 X * substPow 2 ((theta2FactorPS ^ 2 * theta3PS ^ 2) *
          (theta2FactorPS ^ 2 * theta3PS ^ 2))) := by
        rw [← substPow_X (by norm_num : 0 < 2), sq, ← substPow_mul (k := 2) (by norm_num)]
    _ = C 16 * substPow 2 (X * (theta2FactorPS ^ 4 * theta3PS ^ 4)) := by
        rw [← substPow_mul (k := 2) (by norm_num)]
        congr 2; ring
    _ = C 16 * substPow 2 (a2PS * a3PS) := by
        rw [a2PS, a3PS]; congr 2; ring
    _ = C 16 * substPow 2 a2PS * substPow 2 a3PS := by
        rw [substPow_mul (k := 2) (by norm_num), mul_assoc]

private lemma substPow_delta_eq :
    substPow 2 delta = C (1 / 256) * a2PS ^ 2 * a3PS ^ 2 * a4PS ^ 2 := by
  have hΔ : substPow 2 delta = C (1 / 1728) * (substPow 2 e4 ^ 3 - substPow 2 e6 ^ 2) := by
    have hdef : delta = C (1 / 1728) * (e4 ^ 3 - e6 ^ 2) := rfl
    have h := congrArg (substPowHom (by norm_num : 0 < 2)) hdef
    rw [map_mul, map_sub, map_pow, map_pow] at h
    change substPow 2 delta = substPow 2 (C (1 / 1728)) *
      (substPow 2 e4 ^ 3 - substPow 2 e6 ^ 2) at h
    rwa [substPow_C (by norm_num)] at h
  rw [hΔ, substPow_e4_eq, substPow_e6_eq, a3_eq_a2_add_a4]
  have hc1 : C (1 / 1728 : ℚ) * (C (1 / 2) : PowerSeries ℚ) ^ 3 = C (1 / 13824) := by
    rw [← map_pow, ← map_mul]; congr 1; norm_num
  have hc2 : C (1 / 1728 : ℚ) * (C (1 / 2) : PowerSeries ℚ) ^ 2 = C (1 / 6912) := by
    rw [← map_pow, ← map_mul]; congr 1; norm_num
  have hscale : C (1 / 256 : ℚ) = (54 : PowerSeries ℚ) * C (1 / 13824) := by
    rw [← map_ofNat C 54, ← map_mul]; congr 1; norm_num
  have hscale2 : C (1 / 6912 : ℚ) = (2 : PowerSeries ℚ) * C (1 / 13824) := by
    rw [← map_ofNat C 2, ← map_mul]; congr 1; norm_num
  calc C (1 / 1728) * ((C (1 / 2) * (a2PS ^ 2 + (a2PS + a4PS) ^ 2 + a4PS ^ 2)) ^ 3 -
          (C (1 / 2) * (a2PS + a4PS + a4PS) * (a2PS + a4PS + a2PS) * (a4PS - a2PS)) ^ 2)
      = (C (1 / 1728) * C (1 / 2) ^ 3) * (a2PS ^ 2 + (a2PS + a4PS) ^ 2 + a4PS ^ 2) ^ 3 -
        (C (1 / 1728) * C (1 / 2) ^ 2) *
          ((a2PS + a4PS + a4PS) * (a2PS + a4PS + a2PS) * (a4PS - a2PS)) ^ 2 := by ring
    _ = C (1 / 13824) * (a2PS ^ 2 + (a2PS + a4PS) ^ 2 + a4PS ^ 2) ^ 3 -
        (2 * C (1 / 13824)) *
          ((a2PS + a4PS + a4PS) * (a2PS + a4PS + a2PS) * (a4PS - a2PS)) ^ 2 := by
        rw [hc1, hc2, hscale2]
    _ = (54 * C (1 / 13824)) * a2PS ^ 2 * (a2PS + a4PS) ^ 2 * a4PS ^ 2 := by ring
    _ = C (1 / 256) * a2PS ^ 2 * (a2PS + a4PS) ^ 2 * a4PS ^ 2 := by rw [← hscale]

private lemma a_ne_zero : a2PS ≠ 0 ∧ a3PS ≠ 0 ∧ a4PS ≠ 0 := by
  have h30 : coeff 0 a3PS = 1 := by
    rw [a3PS, coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply]
    classical simp [theta3PS]
  have h40 : coeff 0 a4PS = 1 := by
    rw [a4PS, coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply,
      theta4PS, substNeg, coeff_rescale]
    classical simp [theta3PS]
  have h21 : coeff 1 a2PS = 16 := by
    rw [a2PS, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_pow,
      ← coeff_zero_eq_constantCoeff_apply]
    classical
    have h0 : coeff 0 theta2FactorPS = 2 := by simp [theta2FactorPS]
    rw [h0]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [h, map_zero] at h21; norm_num at h21
  · intro h; rw [h, map_zero] at h30; norm_num at h30
  · intro h; rw [h, map_zero] at h40; norm_num at h40

private lemma neighbour_r3_ps :
    (C 256 * a2PS * a3PS + C 16 * a4PS ^ 2) ^ 3 * delta =
      C 256 * a2PS * a3PS * a4PS ^ 4 * e4 ^ 3 := by
  apply substPow_injective (by norm_num : 0 < 2)
  change (substPowHom (by norm_num : 0 < 2)) _ = (substPowHom (by norm_num : 0 < 2)) _
  simp only [map_mul, map_add, map_pow]
  change (substPow 2 (C 256) * substPow 2 a2PS * substPow 2 a3PS +
      substPow 2 (C 16) * substPow 2 a4PS ^ 2) ^ 3 * substPow 2 delta =
    substPow 2 (C 256) * substPow 2 a2PS * substPow 2 a3PS *
      substPow 2 a4PS ^ 4 * substPow 2 e4 ^ 3
  rw [substPow_C (by norm_num), substPow_C (by norm_num), ← a3_mul_a4, substPow_delta_eq]
  have h16 : C (256 : ℚ) * substPow 2 a2PS * substPow 2 a3PS = C 16 * a2PS ^ 2 := by
    rw [a2_sq, show C (256 : ℚ) = C 16 * C 16 by rw [← map_mul]; norm_num]
    ring
  rw [h16]
  have he4 : a2PS ^ 2 + a3PS * a4PS = substPow 2 e4 := by
    rw [substPow_e4_eq, a3_eq_a2_add_a4]
    have h2 : (2 : PowerSeries ℚ) * C (1 / 2) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    calc a2PS ^ 2 + (a2PS + a4PS) * a4PS
        = (2 * C (1 / 2)) * (a2PS ^ 2 + (a2PS + a4PS) * a4PS) := by rw [h2, one_mul]
      _ = C (1 / 2) * (a2PS ^ 2 + (a2PS + a4PS) ^ 2 + a4PS ^ 2) := by ring
  have h16c : (C (16 : ℚ) * a2PS ^ 2 + C 16 * (a3PS * a4PS)) = C 16 * substPow 2 e4 := by
    rw [← mul_add, he4]
  rw [h16c]
  have hc : (C (16 : ℚ) : PowerSeries ℚ) ^ 3 * C (1 / 256) = C 16 := by
    rw [← map_pow, ← map_mul]; congr 1; norm_num
  calc (C 16 * substPow 2 e4) ^ 3 * (C (1 / 256) * a2PS ^ 2 * a3PS ^ 2 * a4PS ^ 2)
      = (C 16 ^ 3 * C (1 / 256)) * a2PS ^ 2 * a3PS ^ 2 * a4PS ^ 2 * substPow 2 e4 ^ 3 := by ring
    _ = C 16 * a2PS ^ 2 * (a3PS * a4PS) ^ 2 * substPow 2 e4 ^ 3 := by rw [hc]; ring
    _ = C 16 * a2PS ^ 2 * substPow 2 a4PS ^ 4 * substPow 2 e4 ^ 3 := by rw [a3_mul_a4]; ring

private lemma neighbour_r2_ps :
    (-C 256 * a2PS * a4PS + C 16 * a3PS ^ 2) ^ 3 * substNeg delta =
      (-C 256 * a2PS * a4PS) * a3PS ^ 4 * substNeg e4 ^ 3 := by
  have h := congrArg (PowerSeries.rescale (-1 : ℚ)) neighbour_r3_ps
  simp only [map_mul, map_add, map_pow] at h
  change (substNeg (C 256) * substNeg a2PS * substNeg a3PS +
      substNeg (C 16) * substNeg a4PS ^ 2) ^ 3 * substNeg delta =
    substNeg (C 256) * substNeg a2PS * substNeg a3PS *
      substNeg a4PS ^ 4 * substNeg e4 ^ 3 at h
  have h3 : substNeg a3PS = a4PS := by
    rw [a3PS, a4PS, theta4PS, substNeg, map_pow]; rfl
  have h4 : substNeg a4PS = a3PS := by
    rw [a4PS, a3PS, theta4PS, substNeg, map_pow]
    change (substNeg (substNeg theta3PS)) ^ 4 = theta3PS ^ 4
    rw [substNeg_substNeg]
  have h2 : substNeg a2PS = -a2PS := by
    have hd : a2PS = a3PS - a4PS := by linear_combination -a3_eq_a2_add_a4
    have hh := congrArg (PowerSeries.rescale (-1 : ℚ)) hd
    rw [map_sub] at hh
    change substNeg a2PS = substNeg a3PS - substNeg a4PS at hh
    rw [h3, h4] at hh
    linear_combination hh - a3_eq_a2_add_a4
  rw [substNeg_C, substNeg_C, h2, h3, h4] at h
  linear_combination h

private lemma qCurve_neighbours :
    ∃ r s t : QField,
      IsRootTriple (-qImage (substPow 2 e4) / 48) (-qImage (substPow 2 e6) / 864) r s t ∧
      neighbour (-qImage (substPow 2 e4) / 48) r = jAtQ2 ∧
      neighbour (-qImage (substPow 2 e4) / 48) s = jAtHalf ∧
      neighbour (-qImage (substPow 2 e4) / 48) t = jAtNegHalf := by
  let _ : CharZero QField := qField_charZero
  let A2 : QField := qImage a2PS
  let A3 : QField := qImage a3PS
  let A4 : QField := qImage a4PS
  let r₁ : QField := (A3 + A4) / 12
  let r₂ : QField := (A2 - A4) / 12
  let r₃ : QField := -(A3 + A2) / 12
  have hA3 : A3 = A2 + A4 := by
    change qImage a3PS = qImage a2PS + qImage a4PS
    rw [a3_eq_a2_add_a4, map_add]
  have he4 : qImage (substPow 2 e4) = (1 / 2 : QField) * (A2 ^ 2 + A3 ^ 2 + A4 ^ 2) := by
    rw [substPow_e4_eq, map_mul, map_add, map_add, map_pow, map_pow, map_pow, qImage_C_rat]
    push_cast; rfl
  have he6 : qImage (substPow 2 e6) =
      (1 / 2 : QField) * (A3 + A4) * (A3 + A2) * (A4 - A2) := by
    rw [substPow_e6_eq, map_mul, map_mul, map_mul, map_add, map_add, map_sub, qImage_C_rat]
    push_cast; rfl
  have htrip : IsRootTriple (-qImage (substPow 2 e4) / 48) (-qImage (substPow 2 e6) / 864)
      r₁ r₃ r₂ := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp [r₁, r₂, r₃]; rw [hA3]; ring
    · dsimp [r₁, r₂, r₃]; rw [he4, hA3]; ring
    · dsimp [r₁, r₂, r₃]; rw [he6, hA3]; ring
  have hΔ : (shortModel (-qImage (substPow 2 e4) / 48) (-qImage (substPow 2 e6) / 864)).Δ ≠ 0 :=
    qCurve_bridge.1
  obtain ⟨_, _, _, _, _, hN1⟩ := branch_parameters _ _ r₁ r₃ r₂ hΔ htrip
  obtain ⟨_, _, _, _, _, hN3⟩ := branch_parameters _ _ r₃ r₂ r₁ hΔ (rotate htrip)
  obtain ⟨_, _, _, _, _, hN2⟩ := branch_parameters _ _ r₂ r₁ r₃ hΔ (rotate (rotate htrip))
  have hinj : Function.Injective qImage := IsFractionRing.injective _ _
  have hA2ne : A2 ≠ 0 := fun h => a_ne_zero.1 (hinj (h.trans qImage.map_zero.symm))
  have hA3ne : A3 ≠ 0 := fun h => a_ne_zero.2.1 (hinj (h.trans qImage.map_zero.symm))
  have hA4ne : A4 ≠ 0 := fun h => a_ne_zero.2.2 (hinj (h.trans qImage.map_zero.symm))
  have hr13 : r₁ - r₃ = A3 / 4 := by dsimp [r₁, r₃]; rw [hA3]; ring
  have hr12 : r₁ - r₂ = A4 / 4 := by dsimp [r₁, r₂]; rw [hA3]; ring
  have hr32 : r₃ - r₂ = -A2 / 4 := by dsimp [r₃, r₂]; rw [hA3]; ring
  have hr31 : r₃ - r₁ = -A3 / 4 := by linear_combination -hr13
  have hr21 : r₂ - r₁ = -A4 / 4 := by linear_combination -hr12
  have hr23 : r₂ - r₃ = A2 / 4 := by linear_combination -hr32
  have hT1 : param r₁ r₃ r₂ = 256 * A3 * A4 / A2 ^ 2 := by
    rw [param, hr13, hr12, hr32]; field_simp [hA2ne]
  have hT3 : param r₃ r₂ r₁ = 256 * A2 * A3 / A4 ^ 2 := by
    rw [param, hr32, hr31, hr21]; field_simp [hA4ne]
  have hT2 : param r₂ r₁ r₃ = -256 * A2 * A4 / A3 ^ 2 := by
    rw [param, hr21, hr23, hr13]; field_simp [hA3ne]
  refine ⟨r₁, r₃, r₂, htrip, ?_, ?_, ?_⟩
  · -- neighbour r₁ = jAtQ2
    rw [hN1, hT1]
    let B2 : QField := qImage (substPow 2 a2PS)
    let B3 : QField := qImage (substPow 2 a3PS)
    let B4 : QField := qImage (substPow 2 a4PS)
    have hB34 : A3 * A4 = B4 ^ 2 := by
      change qImage a3PS * qImage a4PS = qImage (substPow 2 a4PS) ^ 2
      rw [← map_mul, a3_mul_a4, map_pow]
    have hB2 : A2 ^ 2 = 16 * B2 * B3 := by
      change qImage a2PS ^ 2 = 16 * qImage (substPow 2 a2PS) * qImage (substPow 2 a3PS)
      rw [← map_pow, a2_sq, map_mul, map_mul, qImage_C_rat]; push_cast; ring
    have hB2ne : B2 ≠ 0 := fun h => a_ne_zero.1 (substPow_injective (k := 2) (by norm_num)
      (by rw [substPow_zero]; exact hinj (h.trans qImage.map_zero.symm)))
    have hB3ne : B3 ≠ 0 := fun h => a_ne_zero.2.1 (substPow_injective (k := 2) (by norm_num)
      (by rw [substPow_zero]; exact hinj (h.trans qImage.map_zero.symm)))
    have hB4ne : B4 ≠ 0 := fun h => a_ne_zero.2.2 (substPow_injective (k := 2) (by norm_num)
      (by rw [substPow_zero]; exact hinj (h.trans qImage.map_zero.symm)))
    have hB3eq : B3 = B2 + B4 := by
      change qImage (substPow 2 a3PS) = qImage (substPow 2 a2PS) + qImage (substPow 2 a4PS)
      rw [a3_eq_a2_add_a4, substPow_add, map_add]
    have he4_4 : qImage (substPow 4 e4) = (1 / 2 : QField) * (B2 ^ 2 + B3 ^ 2 + B4 ^ 2) := by
      have h := congrArg (substPowHom (by norm_num : 0 < 2)) substPow_e4_eq
      simp only [map_mul, map_add, map_pow] at h
      change substPow 2 (substPow 2 e4) =
        substPow 2 (C (1 / 2)) * (substPow 2 a2PS ^ 2 + substPow 2 a3PS ^ 2 + substPow 2 a4PS ^ 2) at h
      rw [substPow_two_two, substPow_C (by norm_num)] at h
      rw [h, map_mul, map_add, map_add, map_pow, map_pow, map_pow, qImage_C_rat]
      push_cast; rfl
    have hΔ4 : qImage (substPow 4 delta) = (1 / 256 : QField) * B2 ^ 2 * B3 ^ 2 * B4 ^ 2 := by
      have h := congrArg (substPowHom (by norm_num : 0 < 2)) substPow_delta_eq
      simp only [map_mul, map_pow] at h
      change substPow 2 (substPow 2 delta) =
        substPow 2 (C (1 / 256)) * substPow 2 a2PS ^ 2 * substPow 2 a3PS ^ 2 *
          substPow 2 a4PS ^ 2 at h
      rw [substPow_two_two, substPow_C (by norm_num)] at h
      rw [h, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, qImage_C_rat]
      push_cast; rfl
    have hjQ2 : jAtQ2 = qImage (substPow 4 e4) ^ 3 / qImage (substPow 4 delta) :=
      (qImage_substPow_delta_eq (k := 4) (by norm_num)).2.symm
    rw [hjQ2, he4_4, hΔ4, mul_assoc (256 : QField) A3 A4, hB34, hB2, hB3eq]
    field_simp [hB2ne, hB3ne, hB4ne, show B2 + B4 ≠ 0 from hB3eq ▸ hB3ne]
    ring
  · -- neighbour r₃ = jAtHalf
    rw [hN3, hT3, ← qImage_delta_eq]
    have hΔne : qImage delta ≠ 0 := by
      have h := (qImage_substPow_delta_eq (k := 1) one_pos).1
      have h1 : substPow 1 delta = delta := by ext n; simp [coeff_substPow]
      rwa [h1] at h
    have hps := congrArg qImage neighbour_r3_ps
    simp only [map_mul, map_add, map_pow, qImage_C_rat] at hps
    push_cast at hps
    field_simp [hA2ne, hA3ne, hA4ne, hΔne]
    linear_combination hps
  · -- neighbour r₂ = jAtNegHalf
    rw [hN2, hT2, ← qImage_substNeg_delta_eq]
    have hΔne : qImage (substNeg delta) ≠ 0 := by
      intro h
      have h0 : substNeg delta = 0 := hinj (h.trans qImage.map_zero.symm)
      have h1 : delta = 0 := by rw [← substNeg_substNeg delta, h0, substNeg, map_zero]
      have h2 := congrArg (coeff 1) h1
      rw [delta_shift, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, delta_data.2.1,
        map_zero] at h2
      norm_num at h2
    have hps := congrArg qImage neighbour_r2_ps
    simp only [map_mul, map_add, map_neg, map_pow, qImage_C_rat] at hps
    push_cast at hps
    field_simp [hA2ne, hA3ne, hA4ne, hΔne]
    linear_combination -hps

/-! Part 8: Coefficient comparison uniquely forcing c₁ = -2a and c₀ = a² + 3a - 2b -/

private lemma coeff_comparison (f : PowerSeries ℚ) (c₁ c₀ : ℚ) (hf0 : constantCoeff f = 1)
    (heq : qImage (substPow 4 f) / qImage (X ^ 4) +
      qImage f / qImage X + qImage (substNeg f) / (-qImage X) =
      (qImage (substPow 2 f) / qImage (X ^ 2)) ^ 2 +
        (c₁ : QField) * (qImage (substPow 2 f) / qImage (X ^ 2)) + (c₀ : QField)) :
    c₁ = -2 * coeff 1 f ∧ c₀ = coeff 1 f ^ 2 + 3 * coeff 1 f - 2 * coeff 2 f := by
  have hx : qImage X ≠ 0 := qImage_X_ne_zero
  have hmul : qImage (substPow 4 f + X ^ 3 * f - X ^ 3 * substNeg f) =
      qImage (substPow 2 f ^ 2 + C c₁ * X ^ 2 * substPow 2 f + C c₀ * X ^ 4) := by
    simp only [map_add, map_sub, map_mul, map_pow, qImage_C_rat]
    have h2 : qImage (X ^ 2) = qImage X ^ 2 := map_pow _ _ _
    have h4 : qImage (X ^ 4) = qImage X ^ 4 := map_pow _ _ _
    rw [h2, h4] at heq
    have hclear := congrArg (fun z : QField => z * qImage X ^ 4) heq
    field_simp [hx] at hclear
    linear_combination hclear
  have hps : substPow 4 f + X ^ 3 * f - X ^ 3 * substNeg f =
      substPow 2 f ^ 2 + C c₁ * X ^ 2 * substPow 2 f + C c₀ * X ^ 4 :=
    (IsFractionRing.injective _ _) hmul
  have hsq : substPow 2 f ^ 2 = substPow 2 (f ^ 2) := by
    rw [sq, sq, substPow_mul (by norm_num)]
  have hc2 := congrArg (coeff 2) hps
  have hc4 := congrArg (coeff 4) hps
  rw [hsq] at hc2 hc4
  have hl2 : coeff 2 (substPow 4 f + X ^ 3 * f - X ^ 3 * substNeg f) = 0 := by
    simp only [map_add, map_sub, coeff_substPow, coeff_X_pow_mul']
    norm_num
  have hr2 : coeff 2 (substPow 2 (f ^ 2) + C c₁ * X ^ 2 * substPow 2 f + C c₀ * X ^ 4) =
      2 * coeff 1 f + c₁ := by
    simp only [map_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_substPow, coeff_X_pow]
    norm_num [sq, coeff_one_mul, hf0]
    ring
  have hc1 : c₁ = -2 * coeff 1 f := by
    rw [hl2, hr2] at hc2
    linarith
  have hl4 : coeff 4 (substPow 4 f + X ^ 3 * f - X ^ 3 * substNeg f) = 3 * coeff 1 f := by
    simp only [map_add, map_sub, coeff_substPow, coeff_X_pow_mul']
    norm_num [substNeg, coeff_rescale]
    ring
  have hr4 : coeff 4 (substPow 2 (f ^ 2) + C c₁ * X ^ 2 * substPow 2 f + C c₀ * X ^ 4) =
      2 * coeff 2 f + coeff 1 f ^ 2 + c₁ * coeff 1 f + c₀ := by
    simp only [map_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_substPow, coeff_X_pow]
    have h0 : coeff 0 f = 1 := by rwa [coeff_zero_eq_constantCoeff_apply]
    norm_num [sq, coeff_two_mul, h0]
    ring
  refine ⟨hc1, ?_⟩
  rw [hl4, hr4, hc1] at hc4
  linarith

/-! Part 9: Realizing J = 0 over ℂ and assembling the full theorem -/

private lemma zero_exists :
    ∃ r s t : ℂ, IsRootTriple 0 1 r s t ∧ (shortModel (0 : ℂ) 1).Δ ≠ 0 ∧
      modelJ (shortModel (0 : ℂ) 1) = 0 := by
  let f : Cubic ℂ := ⟨1, 0, 0, 1⟩
  have hf : f.a ≠ 0 := one_ne_zero
  obtain ⟨r, s, t, h⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id ℂ) hf).mp
    (IsAlgClosed.splits _)
  have hr := Cubic.b_eq_three_roots hf h
  have hs := Cubic.c_eq_three_roots hf h
  have ht := Cubic.d_eq_three_roots hf h
  simp only [f, RingHom.id_apply, one_mul] at hr hs ht
  refine ⟨r, s, t, ⟨?_, hs.symm, ht.symm⟩, ?_, ?_⟩
  · linear_combination hr
  · norm_num [short_delta]
  · norm_num [modelJ, short_c4]

private lemma prime_support (p : ℕ) (hp : p.Prime) :
    p ∣ (162000 : ℕ) ↔ p = 2 ∨ p = 3 ∨ p = 5 := by
  change p ∣ 2 ^ 4 * 3 ^ 4 * 5 ^ 3 ↔ _
  have hp4 (n : ℕ) : p ∣ n ^ 4 ↔ p ∣ n :=
    ⟨hp.dvd_of_dvd_pow, fun h => dvd_pow h (by decide)⟩
  have hp3 (n : ℕ) : p ∣ n ^ 3 ↔ p ∣ n :=
    ⟨hp.dvd_of_dvd_pow, fun h => dvd_pow h (by decide)⟩
  rw [hp.dvd_mul, hp.dvd_mul, hp4, hp4, hp3,
    Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)]
  tauto

theorem solve : type_of% @OMA.S_mo_412192_c3.main := by
  obtain ⟨j0, ja, jb⟩ := j_data
  obtain ⟨qΔ, qE⟩ := qCurve_bridge
  obtain ⟨r₀, s₀, t₀, htrip₀, hN1, hN2, hN3⟩ := qCurve_neighbours
  have htrace_q : jAtQ2 + jAtHalf + jAtNegHalf =
      jAtQ ^ 2 + ((-1488 : ℚ) : QField) * jAtQ + ((162000 : ℚ) : QField) := by
    let _ : CharZero QField := qField_charZero
    have hall := (all_branches (-qImage (substPow 2 e4) / 48) (-qImage (substPow 2 e6) / 864)
      r₀ s₀ t₀ qΔ htrip₀).2.2.2.1
    rw [levelTwoTrace, hN1, hN2, hN3] at hall
    change jAtQ2 + jAtHalf + jAtNegHalf =
      modelJ qCurve ^ 2 + ((-1488 : ℚ) : QField) * modelJ qCurve + ((162000 : ℚ) : QField) at hall
    rwa [qE] at hall
  have hc_vals : (-1488 : ℚ) = -2 * coeff 1 qJ ∧
      (162000 : ℚ) = coeff 1 qJ ^ 2 + 3 * coeff 1 qJ - 2 * coeff 2 qJ :=
    coeff_comparison qJ (-1488) 162000 j0 htrace_q
  have hfactor : (coeff 1 qJ) ^ 2 + 3 * coeff 1 qJ - 2 * coeff 2 qJ =
      3 * (16 * (16 - 1) ^ 3) := by
    obtain ⟨r, s, t, hr, hd, hj⟩ := zero_exists
    obtain ⟨_, _, _, htrace, hzero⟩ := all_branches 0 1 r s t hd hr
    obtain ⟨hR, hS, hT⟩ := hzero hj
    rw [levelTwoTrace, hR, hS, hT, hj] at htrace
    have h162 : (162000 : ℚ) = 3 * (16 * (16 - 1) ^ 3) := by
      exact_mod_cast (show ((162000 : ℚ) : ℂ) = 3 * (16 * (16 - 1) ^ 3) by
        linear_combination -htrace)
    rw [← hc_vals.2, h162]
  have hprime : ∀ p : ℕ, p.Prime →
      (p ∣ (coeff 1 qJ ^ 2 + 3 * coeff 1 qJ - 2 * coeff 2 qJ).num.natAbs ↔
        p = 2 ∨ p = 3 ∨ p = 5) := by
    intro p hp
    rw [← hc_vals.2]
    exact prime_support p hp
  refine ⟨delta_shift, delta_data.2.1, j0, ja, jb, ?_, ?_, ?_, qΔ, qE,
    ⟨r₀, s₀, t₀, htrip₀, hN1, hN2, hN3⟩, coeff_comparison, zero_exists, hfactor,
    hfactor.trans (by norm_num), hprime⟩
  · intro K _ W _
    exact modelJ_eq_j W
  · intro K _ _ u v hv hw
    exact quotient_properties u v hv hw
  · refine ⟨-1488, 162000, ?_, hc_vals.1, hc_vals.2⟩
    intro K _ _ A B r s t hΔ ht
    obtain ⟨hTne, hJ, hN, hTr, hZ⟩ := all_branches A B r s t hΔ ht
    refine ⟨?_, hTne, hJ, hN, hTr, ?_, hZ⟩
    · intro x
      linear_combination root_from_triple ht
    · rw [hTr, show (162000 : ℚ) = coeff 1 qJ ^ 2 + 3 * coeff 1 qJ - 2 * coeff 2 qJ from hc_vals.2,
        show (-1488 : ℚ) = -2 * coeff 1 qJ from hc_vals.1]
      push_cast
      ring

end OMA.P_mo_412192_c3

theorem OMA.solution : type_of% @OMA.S_mo_412192_c3.main := OMA.P_mo_412192_c3.solve
