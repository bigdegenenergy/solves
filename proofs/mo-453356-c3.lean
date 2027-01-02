import OMAStatements.S_mo_453356_c3

/-!
Proof of the explicit normal-form classification for `SL_2(C) x SL_2(C)` acting
on `C^2 ⊗ C[x_0, x_1]_d` (MathOverflow 453356).

The basic orbit algebra helpers (`mix`, `change_mul`, `refl_orbit`, `trans_orbit`,
`symm_orbit`, `same_orbit`, `isHomog_change`) are adapted from `mo-453356-c2`.
-/

namespace OMA.P_mo_453356_c3
open OMA.S_mo_453356_c3 MvPolynomial
noncomputable section

/-! Module 1: Orbit mechanics and basic linear algebra -/

lemma mkPair_zero (f g : MvPolynomial I ℂ) : mkPair f g 0 = f := rfl
lemma mkPair_one (f g : MvPolynomial I ℂ) : mkPair f g 1 = g := rfl

lemma fin2_eq (i : I) : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]

lemma pair_ext {v w : Pair} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  funext i; rcases fin2_eq i with rfl | rfl <;> assumption

def mix (A : Mat) (v : Pair) : Pair := fun i => ∑ j, C (A i j) * v j

lemma mix_mul (A B : Mat) (v : Pair) : mix A (mix B v) = mix (A * B) v := by
  funext i
  simp only [mix, Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc]
  rw [Finset.sum_comm]

lemma mix_one (v : Pair) : mix 1 v = v := by
  funext i
  simp [mix, Matrix.one_apply, ite_mul]

lemma subst_mix (B A : Mat) (v : Pair) (i : I) :
    aeval (mix B X) (mix A v i) = mix A (fun j => aeval (mix B X) (v j)) i := by
  simp [mix, algebraMap_eq]

lemma change_mul (A B D E : Mat) (v : Pair) :
    change A B (change D E v) = change (A * D) (E * B) v := by
  change mix A (fun i => aeval (mix B X) (mix D (fun j => aeval (mix E X) (v j)) i)) =
    mix (A * D) (fun j => aeval (mix (E * B) X) (v j))
  rw [← mix_mul, ← mix_mul E B]
  apply congrArg (mix A)
  funext i
  rw [subst_mix]
  apply congrArg (fun u => mix D u i)
  funext j
  rw [comp_aeval_apply]
  have e : (fun k => aeval (mix B X) (mix E X k)) = mix E (mix B X) := by
    funext k
    rw [subst_mix]
    simp
  rw [e]

lemma change_one (v : Pair) : change 1 1 v = v := by
  change mix 1 (fun i => aeval (mix 1 X) (v i)) = v
  rw [mix_one, mix_one]
  simp

lemma aeval_linSubst_one (p : MvPolynomial I ℂ) :
    aeval (fun k : I => ∑ l : I, C ((1 : Mat) k l) * X l) p = p := by
  have h : (fun k : I => ∑ l : I, C ((1 : Mat) k l) * X l) = X := by
    funext k; simp [Matrix.one_apply, ite_mul]
  rw [h]; exact aeval_X_left_apply p

lemma change_one_right (A : Mat) (v : Pair) :
    change A 1 v = fun i => ∑ j, C (A i j) * v j := by
  funext i; simp only [change, aeval_linSubst_one]

lemma refl_orbit (v : Pair) : v ∈ orbit v :=
  ⟨1, 1, Matrix.det_one, Matrix.det_one, change_one v⟩

lemma trans_orbit {v w : Pair} (h : w ∈ orbit v) : orbit w ⊆ orbit v := by
  obtain ⟨D, E, hd, he, rfl⟩ := h
  rintro _ ⟨A, B, ha, hb, rfl⟩
  exact ⟨A * D, E * B, by simp [ha, hd], by simp [he, hb], (change_mul _ _ _ _ _).symm⟩

lemma symm_orbit {v w : Pair} (h : w ∈ orbit v) : v ∈ orbit w := by
  obtain ⟨A, B, ha, hb, rfl⟩ := h
  refine ⟨A⁻¹, B⁻¹, by simp [Matrix.det_nonsing_inv, ha], by simp [Matrix.det_nonsing_inv, hb], ?_⟩
  rw [change_mul, Matrix.nonsing_inv_mul A (by simp [ha]), Matrix.mul_nonsing_inv B (by simp [hb]),
    change_one]

lemma same_orbit {v w : Pair} (h : w ∈ orbit v) : orbit w = orbit v :=
  Set.Subset.antisymm (trans_orbit h) (trans_orbit (symm_orbit h))

lemma isHomog_change {v : Pair} {d : ℕ} (hv : IsHomog d v) (A B : Mat) :
    IsHomog d (change A B v) := by
  intro i
  apply IsHomogeneous.sum
  intro j _
  apply IsHomogeneous.C_mul
  have hh := (hv j).aeval (fun k => ∑ l : I, C (B k l) * (X l : MvPolynomial I ℂ))
    (fun k => IsHomogeneous.sum _ _ 1 (fun l _ => isHomogeneous_C_mul_X _ _))
  rw [one_mul] at hh
  exact hh

lemma isHomog_of_mem_orbit {v w : Pair} {d : ℕ} (hv : IsHomog d v) (h : w ∈ orbit v) :
    IsHomog d w := by
  obtain ⟨A, B, _, _, rfl⟩ := h
  exact isHomog_change hv A B

lemma aeval_linSubst (B : Mat) (p : MvPolynomial I ℂ) (u : I → ℂ) :
    aeval u (aeval (fun k => ∑ l, C (B k l) * X l) p) = aeval (B.mulVec u) p := by
  rw [comp_aeval_apply]
  have h : (fun i : I => aeval u (∑ l, C (B i l) * X l)) = B.mulVec u := by
    funext k; simp [Matrix.mulVec, dotProduct]
  rw [h]

lemma evalPair_change (A B : Mat) (v : Pair) (u : I → ℂ) :
    evalPair (change A B v) u = A.mulVec (evalPair v (B.mulVec u)) := by
  funext i
  simp only [evalPair, change, map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply,
    aeval_linSubst, Matrix.mulVec, dotProduct]

lemma evalPair_eq_zero_iff {v : Pair} {u : I → ℂ} :
    evalPair v u = 0 ↔ aeval u (v 0) = 0 ∧ aeval u (v 1) = 0 := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h0, h1⟩; funext i; rcases fin2_eq i with rfl | rfl <;> assumption

lemma mulVec_eq_zero_iff {M : Mat} (hM : M.det = 1) {u : I → ℂ} :
    M.mulVec u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have h1 := congrArg (M⁻¹.mulVec) h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (by simp [hM]),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  · rintro rfl; simp

lemma coprime_change {v : Pair} (hv : CoprimePair v) {A B : Mat}
    (hA : A.det = 1) (hB : B.det = 1) : CoprimePair (change A B v) := by
  intro u hu h0
  rw [evalPair_change, mulVec_eq_zero_iff hA] at h0
  exact hv (B.mulVec u) (mt (mulVec_eq_zero_iff hB).mp hu) h0

lemma coprime_of_mem_orbit {v w : Pair} (hv : CoprimePair v) (h : w ∈ orbit v) :
    CoprimePair w := by
  obtain ⟨A, B, hA, hB, rfl⟩ := h
  exact coprime_change hv hA hB

lemma exists_sq_eq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
  exact ⟨w, hw⟩

lemma sl2_vec_to_e0 {u : I → ℂ} (hu : u ≠ 0) :
    ∃ A : Mat, A.det = 1 ∧ A.mulVec u = (![1, 0] : I → ℂ) := by
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hu; funext i; fin_cases i <;> [exact h.1; exact h.2]
  rcases hne with h0 | h1
  · refine ⟨!![(u 0)⁻¹, 0; -(u 1), u 0], ?_, ?_⟩
    · simp [Matrix.det_fin_two, mul_comm, mul_inv_cancel₀ h0]
    · funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]; ring
  · refine ⟨!![0, (u 1)⁻¹; -(u 1), u 0], ?_, ?_⟩
    · simp [Matrix.det_fin_two, inv_mul_cancel₀ h1]
    · funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1]; ring

lemma sl2_e0_to_vec {u : I → ℂ} (hu : u ≠ 0) :
    ∃ B : Mat, B.det = 1 ∧ B.mulVec (![1, 0] : I → ℂ) = u := by
  obtain ⟨A, hA, hAu⟩ := sl2_vec_to_e0 hu
  refine ⟨A⁻¹, by simp [Matrix.det_nonsing_inv, hA], ?_⟩
  rw [← hAu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (by simp [hA]), Matrix.one_mulVec]

lemma det2_mulVec (M : Mat) (u w : I → ℂ) :
    det2 (M.mulVec u) (M.mulVec w) = M.det * det2 u w := by
  simp only [det2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-! Module 2: Dehomogenization and Homogenization -/

def dehomog : MvPolynomial I ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval (![Polynomial.X, 1] : I → Polynomial ℂ)

lemma dehomog_x0 : dehomog x0 = Polynomial.X := by simp [dehomog, x0]
lemma dehomog_x1 : dehomog x1 = 1 := by simp [dehomog, x1]
lemma dehomog_C (c : ℂ) : dehomog (C c) = Polynomial.C c := by simp [dehomog]
lemma dehomog_X0 : dehomog (X (0 : I)) = Polynomial.X := dehomog_x0
lemma dehomog_X1 : dehomog (X (1 : I)) = 1 := dehomog_x1

lemma eval_dehomog (f : MvPolynomial I ℂ) (t : ℂ) :
    Polynomial.eval t (dehomog f) = aeval ![t, 1] f := by
  change Polynomial.aeval t (dehomog f) = aeval ![t, 1] f
  rw [dehomog, comp_aeval_apply]
  have h : (fun i : I => Polynomial.aeval t ((![Polynomial.X, 1] : I → Polynomial ℂ) i)) = ![t, 1] := by
    funext i; rcases fin2_eq i with rfl | rfl <;> simp
  rw [h]

def homog (d : ℕ) (p : Polynomial ℂ) : MvPolynomial I ℂ :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff k) * x0 ^ k * x1 ^ (d - k)

lemma homog_isHomogeneous (d : ℕ) (p : Polynomial ℂ) :
    (homog d p).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro k hk
  have hle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (C (p.coeff k) * x0 ^ k).IsHomogeneous k := by
    apply IsHomogeneous.C_mul
    simpa [x0] using (isHomogeneous_X ℂ (0 : I)).pow k
  have h2 : (x1 ^ (d - k)).IsHomogeneous (d - k) := by
    simpa [x1] using (isHomogeneous_X ℂ (1 : I)).pow (d - k)
  simpa [Nat.add_sub_of_le hle] using h1.mul h2

lemma dehomog_homog {d : ℕ} {p : Polynomial ℂ} (hp : ∀ k, d < k → p.coeff k = 0) :
    dehomog (homog d p) = p := by
  ext n
  simp only [homog, map_sum, map_mul, map_pow, dehomog_C, dehomog_x0, dehomog_x1, one_pow,
    mul_one, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n ≤ d
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [Ne.symm hkn]
    · intro hn'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hn'
  · rw [Finset.sum_eq_zero]
    · exact (hp n (Nat.lt_of_not_ge hn)).symm
    · intro k hk
      have hkn : n ≠ k := fun h => hn (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      simp [hkn]

lemma dehomog_coeff_of_isHomogeneous {d : ℕ} {f : MvPolynomial I ℂ} (hf : f.IsHomogeneous d) :
    ∀ k, d < k → (dehomog f).coeff k = 0 := by
  intro k hk
  rw [f.as_sum, map_sum, Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro m hm
  have hm_deg : m 0 + m 1 = d := by
    have hdeg := hf (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hdeg
    simpa [Fin.sum_univ_two] using hdeg
  rw [monomial_eq, map_mul, dehomog_C, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two, map_mul, map_pow, map_pow]
  rw [dehomog_X0, dehomog_X1]
  rw [one_pow, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hne : k ≠ m 0 := by omega
  simp [hne]

lemma dehomog_natDegree_le {d : ℕ} {f : MvPolynomial I ℂ} (hf : f.IsHomogeneous d) :
    (dehomog f).natDegree ≤ d := by
  by_contra h
  push_neg at h
  have hlc : (dehomog f).coeff (dehomog f).natDegree = 0 :=
    dehomog_coeff_of_isHomogeneous hf _ h
  have h0 : dehomog f = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc
  rw [h0, Polynomial.natDegree_zero] at h
  exact Nat.not_lt_zero d h

lemma homog_dehomog {d : ℕ} {f : MvPolynomial I ℂ} (hf : f.IsHomogeneous d) :
    homog d (dehomog f) = f := by
  apply MvPolynomial.ext
  intro m
  simp only [homog, map_sum, coeff_sum]
  by_cases hm : m 0 + m 1 = d
  · have hcoeff : (dehomog f).coeff (m 0) = coeff m f := by
      rw [f.as_sum, map_sum, Polynomial.finset_sum_coeff]
      have hterm : ∀ n ∈ f.support,
          (dehomog (monomial n (coeff n f))).coeff (m 0) =
            if n = m then coeff m f else 0 := by
        intro n hn
        have hn_deg : n 0 + n 1 = d := by
          have hdeg := hf (mem_support_iff.mp hn)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hdeg
          simpa [Fin.sum_univ_two] using hdeg
        rw [monomial_eq, map_mul, dehomog_C, Finsupp.prod_fintype _ _ (by simp),
          Fin.prod_univ_two, map_mul, map_pow, map_pow]
        rw [dehomog_X0, dehomog_X1]
        rw [one_pow, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hnm : n = m
        · subst hnm; simp
        · have h0ne : m 0 ≠ n 0 := by
            intro h0; apply hnm; ext i; rcases fin2_eq i with rfl | rfl
            · exact h0.symm
            · omega
          simp [hnm, h0ne]
      rw [Finset.sum_congr rfl hterm]
      by_cases hm' : m ∈ f.support
      · simp [hm']
      · rw [Finset.sum_ite_eq', if_neg hm']; exact (not_not.mp (mt mem_support_iff.mpr hm')).symm.trans (congrArg (coeff m) f.as_sum)
    have hm0 : m 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (m 0)]
    · have hmon : C ((dehomog f).coeff (m 0)) * x0 ^ (m 0) * x1 ^ (d - m 0) =
          monomial m (coeff m f) := by
        rw [hcoeff, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        have hm1 : d - m 0 = m 1 := by omega
        rw [hm1, mul_assoc]; rfl
      rw [hmon, coeff_monomial, if_pos rfl]
    · intro k hk hkm
      have hmon : C ((dehomog f).coeff k) * x0 ^ k * x1 ^ (d - k) =
          monomial (Finsupp.single 0 k + Finsupp.single 1 (d - k)) ((dehomog f).coeff k) := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp [Finsupp.single_apply, x0, x1, mul_assoc]
      rw [hmon, coeff_monomial, if_neg]
      intro hEq
      have := congrArg (fun g : I →₀ ℕ => g 0) hEq
      simp [Finsupp.single_apply] at this
      exact hkm this
    · intro hnot; exact absurd hm0 hnot
  · have hzf : coeff m f = 0 := by
      by_contra hne
      have hdeg := hf hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hdeg
      exact hm (by simpa [Fin.sum_univ_two] using hdeg)
    rw [hzf]
    apply Finset.sum_eq_zero
    intro k hk
    have hmon : C ((dehomog f).coeff k) * x0 ^ k * x1 ^ (d - k) =
        monomial (Finsupp.single 0 k + Finsupp.single 1 (d - k)) ((dehomog f).coeff k) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp [Finsupp.single_apply, x0, x1, mul_assoc]
    rw [hmon, coeff_monomial, if_neg]
    intro hEq
    have h0 := congrArg (fun g : I →₀ ℕ => g 0) hEq
    have h1 := congrArg (fun g : I →₀ ℕ => g 1) hEq
    simp [Finsupp.single_apply] at h0 h1
    have hle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    omega

lemma eq_of_dehomog_eq {d : ℕ} {f g : MvPolynomial I ℂ}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (h : dehomog f = dehomog g) : f = g := by
  rw [← homog_dehomog hf, ← homog_dehomog hg, h]

lemma dehomog_eq_zero_iff {d : ℕ} {f : MvPolynomial I ℂ} (hf : f.IsHomogeneous d) :
    dehomog f = 0 ↔ f = 0 := by
  constructor
  · intro h; exact eq_of_dehomog_eq hf (isHomogeneous_zero I ℂ d) (by simp [h])
  · rintro rfl; simp

lemma homog_mul {d₁ d₂ : ℕ} {p q : Polynomial ℂ}
    (hp : ∀ k, d₁ < k → p.coeff k = 0) (hq : ∀ k, d₂ < k → q.coeff k = 0) :
    homog (d₁ + d₂) (p * q) = homog d₁ p * homog d₂ q := by
  apply eq_of_dehomog_eq (homog_isHomogeneous _ _)
    ((homog_isHomogeneous _ _).mul (homog_isHomogeneous _ _))
  rw [map_mul, dehomog_homog hp, dehomog_homog hq, dehomog_homog]
  intro k hk
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h1 : d₁ < x.1
  · rw [hp x.1 h1, zero_mul]
  · rw [hq x.2 (by omega), mul_zero]

lemma dehomog_pderiv_zero (f : MvPolynomial I ℂ) :
    dehomog (pderiv 0 f) = (dehomog f).derivative := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [dehomog]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rcases fin2_eq i with rfl | rfl
    · simp only [map_mul, Derivation.leibniz, smul_eq_mul, pderiv_X_self, map_add, hp,
        dehomog_X0, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, one_mul]
      ring
    · have hne : (1 : I) ≠ 0 := by decide
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, pderiv_X_of_ne hne, map_add, hp,
        dehomog_X1, map_zero, mul_zero, zero_add, Polynomial.derivative_mul,
        Polynomial.derivative_one, add_zero, mul_one, one_mul]

lemma x0_pow_dvd_iff {d m : ℕ} {f : MvPolynomial I ℂ} (hf : f.IsHomogeneous d) (hm : m ≤ d) :
    x0 ^ m ∣ f ↔ Polynomial.X ^ m ∣ dehomog f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨dehomog g, by simp [map_mul, map_pow, dehomog_x0]⟩
  · rintro ⟨q, hq⟩
    have hq_deg : ∀ k, d - m < k → q.coeff k = 0 := by
      intro k hk
      have h1 := congrArg (fun p : Polynomial ℂ => p.coeff (m + k)) hq
      rw [add_comm m k, Polynomial.coeff_X_pow_mul] at h1
      rw [← h1]
      exact dehomog_coeff_of_isHomogeneous hf (k + m) (by omega)
    refine ⟨homog (d - m) q, ?_⟩
    have hxm : x0 ^ m = homog m (Polynomial.X ^ m) := by
      apply eq_of_dehomog_eq (by simpa [x0] using (isHomogeneous_X ℂ (0 : I)).pow m)
        (homog_isHomogeneous m _)
      rw [map_pow, dehomog_x0, dehomog_homog]
      intro k hk; simp [Polynomial.coeff_X_pow, Ne.symm (ne_of_lt hk)]
    rw [hxm, ← homog_mul (fun k hk => by simp [Polynomial.coeff_X_pow, Ne.symm (ne_of_lt hk)]) hq_deg,
      ← hq, Nat.add_sub_of_le hm, homog_dehomog hf]

lemma x0_sub_x1_pow_dvd_iff {d m : ℕ} {f : MvPolynomial I ℂ} (hf : f.IsHomogeneous d) (hm : m ≤ d) :
    (x0 - x1) ^ m ∣ f ↔ (Polynomial.X - 1) ^ m ∣ dehomog f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨dehomog g, by simp [map_mul, map_pow, map_sub, dehomog_x0, dehomog_x1]⟩
  · rintro ⟨q, hq⟩
    have hq_deg : ∀ k, d - m < k → q.coeff k = 0 := by
      by_contra h
      push_neg at h
      have hne : q ≠ 0 := by
        obtain ⟨k, _, hk⟩ := h; intro h0; simp [h0] at hk
      have hnd : d - m < q.natDegree := by
        obtain ⟨k, hk1, hk2⟩ := h
        exact lt_of_lt_of_le hk1 (Polynomial.le_natDegree_of_ne_zero hk2)
      have hmon : ((Polynomial.X - 1 : Polynomial ℂ) ^ m).Monic :=
        (Polynomial.monic_X_sub_C 1).pow m
      have hdeg1 : ((Polynomial.X - 1 : Polynomial ℂ) ^ m).natDegree = m := by
        rw [Polynomial.natDegree_pow, ← map_one Polynomial.C, Polynomial.natDegree_X_sub_C, mul_one]
      have hdeg_mul : ((Polynomial.X - 1 : Polynomial ℂ) ^ m * q).natDegree = m + q.natDegree := by
        rw [hmon.natDegree_mul' hne, hdeg1]
      have hle : (dehomog f).natDegree ≤ d := dehomog_natDegree_le hf
      rw [hq, hdeg_mul] at hle
      omega
    refine ⟨homog (d - m) q, ?_⟩
    have hpow : ((x0 - x1) ^ m).IsHomogeneous m := by
      have h1 : (x0 - x1).IsHomogeneous 1 :=
        (isHomogeneous_X ℂ (0 : I)).sub (isHomogeneous_X ℂ (1 : I))
      simpa using h1.pow m
    have hxm : (x0 - x1) ^ m = homog m ((Polynomial.X - 1) ^ m) := by
      apply eq_of_dehomog_eq hpow (homog_isHomogeneous m _)
      rw [map_pow, map_sub, dehomog_x0, dehomog_x1, dehomog_homog]
      intro k hk
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Polynomial.natDegree_pow, ← map_one Polynomial.C, Polynomial.natDegree_X_sub_C, mul_one]
      exact hk
    have hxm_deg : ∀ k, m < k → ((Polynomial.X - 1 : Polynomial ℂ) ^ m).coeff k = 0 := by
      intro k hk
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Polynomial.natDegree_pow, ← map_one Polynomial.C, Polynomial.natDegree_X_sub_C, mul_one]
      exact hk
    rw [hxm, ← homog_mul hxm_deg hq_deg, ← hq, Nat.add_sub_of_le hm, homog_dehomog hf]

lemma x1_pow_dvd_iff {d m : ℕ} {f : MvPolynomial I ℂ} (hf : f.IsHomogeneous d) (hm : m ≤ d) :
    x1 ^ m ∣ f ↔ ∀ k, d - m < k → (dehomog f).coeff k = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ k hk
    rw [(x1 ^ m * g).as_sum, map_sum, Polynomial.finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro n hn
    have hndeg : n 0 + n 1 = d := by
      have hdeg := hf (mem_support_iff.mp hn)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hdeg
      simpa [Fin.sum_univ_two] using hdeg
    have hge : m ≤ n 1 := by
      by_contra hlt
      push_neg at hlt
      have h0 : coeff n (x1 ^ m * g) = 0 := by
        have hx1 : x1 ^ m = monomial (Finsupp.single 1 m) (1 : ℂ) := by
          simp [x1, monomial_eq]
        rw [hx1, coeff_monomial_mul']
        split_ifs with hle
        · have := hle 1
          simp [Finsupp.single_apply] at this
          omega
        · rfl
      exact (mem_support_iff.mp hn) h0
    rw [monomial_eq, map_mul, dehomog_C, Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_two, map_mul, map_pow, map_pow]
    rw [dehomog_X0, dehomog_X1]
    rw [one_pow, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : k ≠ n 0 := by omega
    simp [hne]
  · intro hdeg
    refine ⟨homog (d - m) (dehomog f), ?_⟩
    have hxm : x1 ^ m = homog m 1 := by
      apply eq_of_dehomog_eq (by simpa [x1] using (isHomogeneous_X ℂ (1 : I)).pow m)
        (homog_isHomogeneous m 1)
      rw [map_pow, dehomog_x1, one_pow, dehomog_homog]
      intro k hk; simp [Polynomial.coeff_one, Ne.symm (ne_of_lt (lt_of_le_of_lt (Nat.zero_le m) hk))]
    rw [hxm, ← homog_mul (fun k hk => by
        simp [Polynomial.coeff_one, Ne.symm (ne_of_lt (lt_of_le_of_lt (Nat.zero_le m) hk))]) hdeg,
      one_mul, Nat.add_sub_of_le hm, homog_dehomog hf]

/-! Module 3: Wronskian identities -/

lemma euler_homog {d : ℕ} {f : MvPolynomial I ℂ} (hf : f.IsHomogeneous d) :
    x0 * pderiv 0 f + x1 * pderiv 1 f = C (d : ℂ) * f := by
  rw [← homog_dehomog hf]
  simp only [homog, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h0 : pderiv 0 (C ((dehomog f).coeff k) * x0 ^ k * x1 ^ (d - k)) =
      C ((dehomog f).coeff k * (k : ℂ)) * x0 ^ (k - 1) * x1 ^ (d - k) := by
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, pderiv_pow, pderiv_pow]
    have hne : (1 : I) ≠ 0 := by decide
    simp only [x0, x1, pderiv_X_self, pderiv_X_of_ne hne, mul_zero, zero_mul, smul_zero, add_zero,
      mul_one, nsmul_eq_mul, map_mul]; rw [← map_natCast C]
    ring
  have h1 : pderiv 1 (C ((dehomog f).coeff k) * x0 ^ k * x1 ^ (d - k)) =
      C ((dehomog f).coeff k * ((d - k : ℕ) : ℂ)) * x0 ^ k * x1 ^ (d - k - 1) := by
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, pderiv_pow, pderiv_pow]
    have hne : (0 : I) ≠ 1 := by decide
    simp only [x0, x1, pderiv_X_self, pderiv_X_of_ne hne, mul_zero, zero_mul, smul_zero, zero_add,
      mul_one, nsmul_eq_mul, map_mul]; rw [← map_natCast C]
    ring
  rw [h0, h1]
  have hx0 : x0 * (C ((dehomog f).coeff k * (k : ℂ)) * x0 ^ (k - 1) * x1 ^ (d - k)) =
      C ((k : ℂ)) * (C ((dehomog f).coeff k) * x0 ^ k * x1 ^ (d - k)) := by
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel, pow_succ, map_mul]
      ring
  have hx1 : x1 * (C ((dehomog f).coeff k * ((d - k : ℕ) : ℂ)) * x0 ^ k * x1 ^ (d - k - 1)) =
      C (((d - k : ℕ) : ℂ)) * (C ((dehomog f).coeff k) * x0 ^ k * x1 ^ (d - k)) := by
    cases hm : d - k with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_sub_cancel, pow_succ, map_mul]
      ring
  rw [hx0, hx1, ← add_mul, ← map_add, ← Nat.cast_add, Nat.add_sub_of_le hle]

lemma x1_mul_wronskian {d : ℕ} {v : Pair} (hv : IsHomog d v) :
    x1 * wronskian v = C (d : ℂ) * (pderiv 0 (v 0) * v 1 - v 0 * pderiv 0 (v 1)) := by
  have e0 := euler_homog (hv 0)
  have e1 := euler_homog (hv 1)
  have h1 : x1 * pderiv 1 (v 0) = C (d : ℂ) * v 0 - x0 * pderiv 0 (v 0) :=
    eq_sub_of_add_eq' e0
  have h2 : x1 * pderiv 1 (v 1) = C (d : ℂ) * v 1 - x0 * pderiv 0 (v 1) :=
    eq_sub_of_add_eq' e1
  unfold wronskian
  calc x1 * (pderiv 0 (v 0) * pderiv 1 (v 1) - pderiv 1 (v 0) * pderiv 0 (v 1))
      = pderiv 0 (v 0) * (x1 * pderiv 1 (v 1)) - (x1 * pderiv 1 (v 0)) * pderiv 0 (v 1) := by ring
    _ = pderiv 0 (v 0) * (C (d : ℂ) * v 1 - x0 * pderiv 0 (v 1)) -
        (C (d : ℂ) * v 0 - x0 * pderiv 0 (v 0)) * pderiv 0 (v 1) := by rw [h1, h2]
    _ = C (d : ℂ) * (pderiv 0 (v 0) * v 1 - v 0 * pderiv 0 (v 1)) := by ring

lemma dehomog_wronskian {d : ℕ} {v : Pair} (hv : IsHomog d v) :
    dehomog (wronskian v) =
      Polynomial.C (d : ℂ) *
        ((dehomog (v 0)).derivative * dehomog (v 1) -
          dehomog (v 0) * (dehomog (v 1)).derivative) := by
  have h := congrArg dehomog (x1_mul_wronskian hv)
  simp only [map_mul, map_sub, dehomog_x1, one_mul, dehomog_C, dehomog_pderiv_zero] at h
  exact h

lemma pderiv_linSubst (B : Mat) (p : MvPolynomial I ℂ) (l : I) :
    pderiv l (aeval (fun k => ∑ j, C (B k j) * X j) p) =
      ∑ k : I, C (B k l) * aeval (fun k' => ∑ j, C (B k' j) * X j) (pderiv k p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, Derivation.leibniz, aeval_X, hp, smul_eq_mul, map_add, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [map_sum]
      have h1 : ∀ k : I, pderiv l (C (B i k) * X k) = if k = l then C (B i l) else 0 := by
        intro k
        rw [pderiv_C_mul]
        by_cases hkl : k = l
        · subst hkl; simp
        · simp [pderiv_X_of_ne hkl, hkl]
      simp_rw [h1]
      rw [Finset.sum_ite_eq' Finset.univ l, if_pos (Finset.mem_univ l)]
      have h2 : ∀ k : I, C (B k l) * (aeval (fun k' => ∑ j, C (B k' j) * X j) p *
          aeval (fun k' => ∑ j, C (B k' j) * X j) (pderiv k (X i : MvPolynomial I ℂ))) =
          if k = i then C (B i l) * aeval (fun k' => ∑ j, C (B k' j) * X j) p else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; simp
        · simp [pderiv_X_of_ne (Ne.symm hki), hki]
      simp_rw [h2]
      rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
      ring
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

lemma wronskian_change (A B : Mat) (v : Pair) :
    wronskian (change A B v) =
      C (A.det * B.det) * aeval (fun k => ∑ l, C (B k l) * X l) (wronskian v) := by
  let S : MvPolynomial I ℂ →ₐ[ℂ] MvPolynomial I ℂ := aeval (fun k => ∑ l, C (B k l) * X l)
  have hp : ∀ i l, pderiv l (change A B v i) =
      ∑ j : I, C (A i j) * ∑ k : I, C (B k l) * S (pderiv k (v j)) := by
    intro i l
    simp only [change, map_sum, pderiv_C_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [pderiv_linSubst]
  unfold wronskian
  rw [hp 0 0, hp 1 1, hp 0 1, hp 1 0]
  simp only [Fin.sum_univ_two, Matrix.det_fin_two, map_sub, map_mul, S]
  ring

lemma wronskian_isHomogeneous {d : ℕ} {v : Pair} (hv : IsHomog d v) (hd : 1 ≤ d) :
    (wronskian v).IsHomogeneous (2 * d - 2) := by
  have hp : ∀ i j, (pderiv j (v i)).IsHomogeneous (d - 1) := by
    intro i j
    exact (hv i).pderiv
  have h1 : (pderiv 0 (v 0) * pderiv 1 (v 1)).IsHomogeneous ((d - 1) + (d - 1)) :=
    (hp 0 0).mul (hp 1 1)
  have h2 : (pderiv 1 (v 0) * pderiv 0 (v 1)).IsHomogeneous ((d - 1) + (d - 1)) :=
    (hp 0 1).mul (hp 1 0)
  have heq : (d - 1) + (d - 1) = 2 * d - 2 := by omega
  rw [heq] at h1 h2
  exact h1.sub h2

lemma wronskian_monomialForm {d : ℕ} (hd : 1 ≤ d) (c : ℂ) :
    wronskian (monomialForm d c) =
      C ((d : ℂ) ^ 2 * c) * x0 ^ (d - 1) * x1 ^ (d - 1) := by
  unfold wronskian monomialForm
  simp only [mkPair_zero, mkPair_one]
  have hne01 : (0 : I) ≠ 1 := by decide
  have hne10 : (1 : I) ≠ 0 := by decide
  have h00 : pderiv 0 (C c * x0 ^ d) = C (c * (d : ℂ)) * x0 ^ (d - 1) := by
    rw [pderiv_C_mul, pderiv_pow]
    simp only [x0, pderiv_X_self, mul_one, nsmul_eq_mul, map_mul]; rw [← map_natCast C]; ring
  have h10 : pderiv 1 (C c * x0 ^ d) = 0 := by
    rw [pderiv_C_mul, pderiv_pow]
    simp [x0, pderiv_X_of_ne hne01]
  have h01 : pderiv 0 (x1 ^ d) = 0 := by
    rw [pderiv_pow]
    simp [x1, pderiv_X_of_ne hne10]
  have h11 : pderiv 1 (x1 ^ d) = C (d : ℂ) * x1 ^ (d - 1) := by
    rw [pderiv_pow]
    simp only [x1, pderiv_X_self, mul_one, nsmul_eq_mul]; rw [← map_natCast C]
  rw [h00, h10, h01, h11]
  simp only [zero_mul, sub_zero, map_mul, map_pow]
  ring


/-! Module 4: Degrees 0, 1, 2 and helper lemmas -/

lemma eval_homog_scale {d : ℕ} {f : MvPolynomial I ℂ} (hf : f.IsHomogeneous d)
    (c : ℂ) (u : I → ℂ) : aeval (c • u) f = c ^ d * aeval u f := by
  rw [← homog_dehomog hf]
  simp only [homog, map_sum, map_mul, map_pow, aeval_C, Algebra.algebraMap_self_apply,
    x0, x1, aeval_X, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_pow, mul_pow]
  calc (dehomog f).coeff k * (c ^ k * u 0 ^ k) * (c ^ (d - k) * u 1 ^ (d - k))
      = c ^ (k + (d - k)) * ((dehomog f).coeff k * u 0 ^ k * u 1 ^ (d - k)) := by
        rw [pow_add]; ring
    _ = c ^ d * ((dehomog f).coeff k * u 0 ^ k * u 1 ^ (d - k)) := by
        rw [Nat.add_sub_of_le hle]

lemma evalPair_scale {d : ℕ} {v : Pair} (hv : IsHomog d v) (c : ℂ) (u : I → ℂ) :
    evalPair v (c • u) = c ^ d • evalPair v u := by
  funext i
  exact eval_homog_scale (hv i) c u

lemma exists_nonzero_root_of_isHomogeneous {d : ℕ} (hd : 1 ≤ d) {f : MvPolynomial I ℂ}
    (hf : f.IsHomogeneous d) : ∃ u : I → ℂ, u ≠ 0 ∧ aeval u f = 0 := by
  by_cases h10 : aeval (![1, 0] : I → ℂ) f = 0
  · refine ⟨(![1, 0] : I → ℂ), ?_, h10⟩
    intro h0; have := congrFun h0 0; simp at this
  · have hdeg : (dehomog f).natDegree = d := by
      have hle := dehomog_natDegree_le hf
      have hcoeff : (dehomog f).coeff d = aeval (![1, 0] : I → ℂ) f := by
        conv_rhs => rw [← homog_dehomog hf]
        simp only [homog, map_sum, map_mul, map_pow, aeval_C, Algebra.algebraMap_self_apply,
          x0, x1, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow,
          mul_one]
        rw [Finset.sum_eq_single d]
        · simp
        · intro k hk hkd
          have hlt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
          have hpos : d - k ≠ 0 := by omega
          simp [zero_pow hpos]
        · intro hnd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnd
      exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (hcoeff.symm ▸ h10))
    have hdeg_pos : 0 < (dehomog f).degree := by
      rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega), hdeg]
      exact_mod_cast (by omega : 0 < d)
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (dehomog f) (ne_of_gt hdeg_pos)
    refine ⟨![t, 1], ?_, ?_⟩
    · intro h0; have := congrFun h0 1; simp at this
    · rw [← eval_dehomog]; exact ht

lemma lin_indep_of_coprime {d : ℕ} (hd : 1 ≤ d) {v : Pair} (hv : IsHomog d v)
    (hc : CoprimePair v) {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) :
    C a * v 0 + C b * v 1 ≠ 0 := by
  intro h0
  have hh : (v 0).IsHomogeneous d := hv 0
  have hh1 : (v 1).IsHomogeneous d := hv 1
  rcases hab with ha | hb
  · obtain ⟨u, hu, hu1⟩ := exists_nonzero_root_of_isHomogeneous hd hh1
    have hval := congrArg (aeval u) h0
    simp only [map_add, map_mul, aeval_C, Algebra.algebraMap_self_apply, map_zero, hu1, mul_zero,
      add_zero] at hval
    have hu0 : aeval u (v 0) = 0 := (mul_eq_zero.mp hval).resolve_left ha
    apply hc u hu
    funext i; fin_cases i <;> [exact hu0; exact hu1]
  · obtain ⟨u, hu, hu0⟩ := exists_nonzero_root_of_isHomogeneous hd hh
    have hval := congrArg (aeval u) h0
    simp only [map_add, map_mul, aeval_C, Algebra.algebraMap_self_apply, map_zero, hu0, mul_zero,
      zero_add] at hval
    have hu1 : aeval u (v 1) = 0 := (mul_eq_zero.mp hval).resolve_left hb
    apply hc u hu
    funext i; fin_cases i <;> [exact hu0; exact hu1]

lemma poly_wronskian_zero_imp_dep {P Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (hW : P.derivative * Q - P * Q.derivative = 0) :
    ∃ c : ℂ, P = Polynomial.C c * Q := by
  have haux : ∀ n : ℕ, ∀ P : Polynomial ℂ, P.natDegree ≤ n →
      P.derivative * Q - P * Q.derivative = 0 → ∃ c : ℂ, P = Polynomial.C c * Q := by
    intro n
    induction n with
    | zero =>
      intro P hPn hPW
      by_cases hP : P = 0
      · exact ⟨0, by simp [hP]⟩
      · have hP0 : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hPn)
        have hP' : P.derivative = 0 := by rw [hP0, Polynomial.derivative_C]
        rw [hP', zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hPW
        have hQ' : Q.derivative = 0 := hPW.resolve_left hP
        have hQdeg : Q.natDegree = 0 := by
          by_contra hne
          have hlc : Q.derivative.coeff (Q.natDegree - 1) ≠ 0 := by
            rw [Polynomial.coeff_derivative]
            have h1 : Q.natDegree - 1 + 1 = Q.natDegree := Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)
            rw [← Nat.cast_add_one, h1]
            exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ) (Nat.cast_ne_zero.mpr hne)
          rw [hQ', Polynomial.coeff_zero] at hlc
          exact hlc rfl
        have hQ0 : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
        have hQc : Q.coeff 0 ≠ 0 := by
          intro hc; apply hQ; rw [hQ0, hc, map_zero]
        refine ⟨P.coeff 0 / Q.coeff 0, ?_⟩
        calc P = Polynomial.C (P.coeff 0) := hP0
          _ = Polynomial.C (P.coeff 0 / Q.coeff 0 * Q.coeff 0) := by rw [div_mul_cancel₀ _ hQc]
          _ = Polynomial.C (P.coeff 0 / Q.coeff 0) * Polynomial.C (Q.coeff 0) := map_mul _ _ _
          _ = Polynomial.C (P.coeff 0 / Q.coeff 0) * Q := by rw [← hQ0]
    | succ n ih =>
      intro P hPn hPW
      by_cases hP : P = 0
      · exact ⟨0, by simp [hP]⟩
      · by_cases hlt : P.natDegree ≤ n
        · exact ih P hlt hPW
        · have hPdeg : P.natDegree = n + 1 := by omega
          have hQdeg_eq : Q.natDegree = P.natDegree := by
            by_contra hne
            have hPQ : P.derivative * Q = P * Q.derivative := sub_eq_zero.mp hPW
            have hcoeff := congrArg (fun f : Polynomial ℂ => f.coeff (P.natDegree + Q.natDegree - 1)) hPQ
            have hPpos : 1 ≤ P.natDegree := by omega
            have hP'c : P.derivative.coeff (P.natDegree - 1) = P.leadingCoeff * (P.natDegree : ℂ) := by
              rw [Polynomial.coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hPpos]; rfl
            have hP'ne1 : P.derivative.coeff (P.natDegree - 1) ≠ 0 := by
              rw [hP'c]; exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP) (Nat.cast_ne_zero.mpr (by omega))
            have hP' : P.derivative.natDegree = P.natDegree - 1 :=
              le_antisymm (Polynomial.natDegree_derivative_le _) (Polynomial.le_natDegree_of_ne_zero hP'ne1)
            have hP'ne : P.derivative ≠ 0 := by intro h0; rw [h0, Polynomial.coeff_zero] at hP'ne1; exact hP'ne1 rfl
            have h1 : (P.derivative * Q).coeff (P.natDegree + Q.natDegree - 1) =
                (P.natDegree : ℂ) * P.leadingCoeff * Q.leadingCoeff := by
              have heq : P.natDegree + Q.natDegree - 1 = (P.derivative * Q).natDegree := by
                rw [Polynomial.natDegree_mul hP'ne hQ, hP']; omega
              rw [heq, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff,
                hP', hP'c]
              ring
            have h2 : (P * Q.derivative).coeff (P.natDegree + Q.natDegree - 1) =
                (Q.natDegree : ℂ) * P.leadingCoeff * Q.leadingCoeff := by
              by_cases hQ0 : Q.natDegree = 0
              · have hQd : Q.derivative = 0 := by
                  rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0, Polynomial.derivative_C]
                simp [hQd, hQ0]
              · have hQpos : 1 ≤ Q.natDegree := Nat.pos_of_ne_zero hQ0
                have hQ'c : Q.derivative.coeff (Q.natDegree - 1) = Q.leadingCoeff * (Q.natDegree : ℂ) := by
                  rw [Polynomial.coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hQpos]; rfl
                have hQ'ne1 : Q.derivative.coeff (Q.natDegree - 1) ≠ 0 := by
                  rw [hQ'c]; exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ) (Nat.cast_ne_zero.mpr hQ0)
                have hQ' : Q.derivative.natDegree = Q.natDegree - 1 :=
                  le_antisymm (Polynomial.natDegree_derivative_le _) (Polynomial.le_natDegree_of_ne_zero hQ'ne1)
                have hQ'ne : Q.derivative ≠ 0 := by intro h0; rw [h0, Polynomial.coeff_zero] at hQ'ne1; exact hQ'ne1 rfl
                have heq : P.natDegree + Q.natDegree - 1 = (P * Q.derivative).natDegree := by
                  rw [Polynomial.natDegree_mul hP hQ'ne, hQ']; omega
                rw [heq, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul]
                have hQ'lc : Q.derivative.leadingCoeff = Q.leadingCoeff * (Q.natDegree : ℂ) := by
                  rw [Polynomial.leadingCoeff, hQ', hQ'c]
                rw [hQ'lc]
                ring
            rw [h1, h2] at hcoeff
            have hmul : ((P.natDegree : ℂ) - (Q.natDegree : ℂ)) * (P.leadingCoeff * Q.leadingCoeff) = 0 := by
              linear_combination hcoeff
            have hsub : (P.natDegree : ℂ) - (Q.natDegree : ℂ) = 0 :=
              (mul_eq_zero.mp hmul).resolve_right
                (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP) (Polynomial.leadingCoeff_ne_zero.mpr hQ))
            have : (P.natDegree : ℂ) = (Q.natDegree : ℂ) := sub_eq_zero.mp hsub
            exact hne (Nat.cast_injective this).symm
          let c : ℂ := P.leadingCoeff / Q.leadingCoeff
          let R : Polynomial ℂ := P - Polynomial.C c * Q
          have hRW : R.derivative * Q - R * Q.derivative = 0 := by
            simp only [R, Polynomial.derivative_sub, Polynomial.derivative_mul,
              Polynomial.derivative_C, zero_mul, zero_add]
            linear_combination hPW
          have hRdeg : R.natDegree ≤ n := by
            by_cases hR0 : R = 0
            · simp [hR0]
            · have hRle : R.natDegree ≤ n + 1 := by
                refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by omega) ?_)
                exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by omega)
              have hcoeff0 : R.coeff (n + 1) = 0 := by
                simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
                have hP' : P.coeff (n + 1) = P.leadingCoeff := by rw [← hPdeg]; rfl
                have hQ' : Q.coeff (n + 1) = Q.leadingCoeff := by rw [← hPdeg, ← hQdeg_eq]; rfl
                rw [hP', hQ', div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hQ), sub_self]
              by_contra hgt
              have hReq : R.natDegree = n + 1 := by omega
              exact Polynomial.leadingCoeff_ne_zero.mpr hR0 (by rw [Polynomial.leadingCoeff, hReq]; exact hcoeff0)
          obtain ⟨c', hc'⟩ := ih R hRdeg hRW
          refine ⟨c + c', ?_⟩
          have hPeq : P = R + Polynomial.C c * Q := by simp [R]
          rw [hPeq, hc', map_add, add_mul, add_comm]
  exact haux P.natDegree P le_rfl hW

lemma wronskian_eq_zero_iff_dep {d : ℕ} (hd : 1 ≤ d) {v : Pair} (hv : IsHomog d v) :
    wronskian v = 0 ↔ ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ C a * v 0 + C b * v 1 = 0 := by
  constructor
  · intro hW
    by_cases hv1 : v 1 = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hv1]⟩
    · have hQ : dehomog (v 1) ≠ 0 := mt (dehomog_eq_zero_iff (hv 1)).mp hv1
      have hW' := congrArg dehomog hW
      rw [dehomog_wronskian hv, map_zero, mul_eq_zero] at hW'
      have hd0 : Polynomial.C (d : ℂ) ≠ 0 := by
        simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)]
      obtain ⟨c, hc⟩ := poly_wronskian_zero_imp_dep hQ (hW'.resolve_left hd0)
      refine ⟨1, -c, Or.inl one_ne_zero, ?_⟩
      apply eq_of_dehomog_eq
      · exact ((hv 0).C_mul 1).add ((hv 1).C_mul (-c))
      · exact isHomogeneous_zero I ℂ d
      · simp only [map_add, map_mul, dehomog_C, map_zero, map_neg, map_one, one_mul, hc]
        ring
  · rintro ⟨a, b, hab, h0⟩
    apply eq_of_dehomog_eq (wronskian_isHomogeneous hv hd) (isHomogeneous_zero I ℂ (2 * d - 2))
    rw [dehomog_wronskian hv, map_zero]
    have h0' := congrArg dehomog h0
    simp only [map_add, map_mul, dehomog_C, map_zero] at h0'
    rcases hab with ha | hb
    · have hP : dehomog (v 0) = Polynomial.C (-b / a) * dehomog (v 1) := by
        have h1 : Polynomial.C a * dehomog (v 0) = -(Polynomial.C b * dehomog (v 1)) :=
          eq_neg_of_add_eq_zero_left h0'
        have h2 := congrArg (Polynomial.C a⁻¹ * ·) h1
        simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul, mul_neg,
          ← map_neg] at h2
        rw [h2]; ring_nf; simp [div_eq_mul_inv, mul_comm, neg_mul]
      rw [hP, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
      ring
    · have hQ : dehomog (v 1) = Polynomial.C (-a / b) * dehomog (v 0) := by
        have h1 : Polynomial.C b * dehomog (v 1) = -(Polynomial.C a * dehomog (v 0)) :=
          eq_neg_of_add_eq_zero_right h0'
        have h2 := congrArg (Polynomial.C b⁻¹ * ·) h1
        simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb, map_one, one_mul, mul_neg,
          ← map_neg] at h2
        rw [h2]; ring_nf; simp [div_eq_mul_inv, mul_comm, neg_mul]
      rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
      ring

lemma wronskian_ne_zero_of_coprime {d : ℕ} (hd : 1 ≤ d) {v : Pair} (hv : IsHomog d v)
    (hc : CoprimePair v) : wronskian v ≠ 0 := by
  intro hW
  obtain ⟨a, b, hab, h0⟩ := (wronskian_eq_zero_iff_dep hd hv).mp hW
  exact lin_indep_of_coprime hd hv hc hab h0

/-! Module 5: Three-point normalization and NormalEquiv -/

lemma det2_self (u : I → ℂ) : det2 u u = 0 := by
  simp [det2]; ring

lemma det2_swap (u w : I → ℂ) : det2 u w = -det2 w u := by
  simp [det2]; ring

lemma det2_smul_left (c : ℂ) (u w : I → ℂ) : det2 (c • u) w = c * det2 u w := by
  simp [det2]; ring

lemma det2_smul_right (c : ℂ) (u w : I → ℂ) : det2 u (c • w) = c * det2 u w := by
  simp [det2]; ring

lemma rawMat_mulVec_e0 (u₁ u₂ u₃ : I → ℂ) :
    (rawMat u₁ u₂ u₃).mulVec (![1, 0] : I → ℂ) = det2 u₃ u₂ • u₁ := by
  funext i
  simp [rawMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma rawMat_mulVec_e1 (u₁ u₂ u₃ : I → ℂ) :
    (rawMat u₁ u₂ u₃).mulVec (![0, 1] : I → ℂ) = det2 u₁ u₃ • u₂ := by
  funext i
  simp [rawMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma rawMat_mulVec_e01 (u₁ u₂ u₃ : I → ℂ) :
    (rawMat u₁ u₂ u₃).mulVec (![1, 1] : I → ℂ) = det2 u₁ u₂ • u₃ := by
  funext i
  fin_cases i <;> simp [rawMat, det2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma rawMat_det (u₁ u₂ u₃ : I → ℂ) :
    (rawMat u₁ u₂ u₃).det = det2 u₃ u₂ * det2 u₁ u₃ * det2 u₁ u₂ := by
  simp only [rawMat, Matrix.det_fin_two, Matrix.of_apply, det2]
  simp only [↓reduceIte, show (1 : I) ≠ 0 by decide]
  ring

lemma rawMat_scale (s₁ s₂ s₃ : ℂ) (u₁ u₂ u₃ : I → ℂ) :
    rawMat (s₁ • u₁) (s₂ • u₂) (s₃ • u₃) = (s₁ * s₂ * s₃) • rawMat u₁ u₂ u₃ := by
  ext i j
  fin_cases j <;> simp [rawMat, det2] <;> ring

lemma rawMat_map (M : Mat) (u₁ u₂ u₃ : I → ℂ) :
    rawMat (M.mulVec u₁) (M.mulVec u₂) (M.mulVec u₃) = M.det • (M * rawMat u₁ u₂ u₃) := by
  ext i j
  rcases fin2_eq j with rfl | rfl
  · simp only [rawMat, det2_mulVec, Matrix.of_apply, ↓reduceIte, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]
    ring
  · have hne : (1 : I) ≠ 0 := by decide
    simp only [rawMat, det2_mulVec, Matrix.of_apply, hne, ↓reduceIte, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]
    ring

lemma det_smul_mat (c : ℂ) (M : Mat) : (c • M).det = c ^ 2 * M.det := by
  simp [Matrix.det_smul, Fintype.card_fin]

lemma adjugate_det_fin2 (M : Mat) : (Matrix.adjugate M).det = M.det := by
  rw [Matrix.det_adjugate, Fintype.card_fin]
  simp

lemma adjugate_smul_fin2 (c : ℂ) (M : Mat) :
    Matrix.adjugate (c • M) = c • Matrix.adjugate M := by
  rw [Matrix.adjugate_smul, Fintype.card_fin]
  simp

lemma adjugate_adjugate_fin2 (M : Mat) :
    Matrix.adjugate (Matrix.adjugate M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

lemma isNormalForm_of_eval_wronskian {d : ℕ} (hd : 2 ≤ d) {w : Pair}
    (hw : IsHomog d w) (hc : CoprimePair w)
    (hg10 : aeval (![1, 0] : I → ℂ) (w 1) = 0)
    (hf01 : aeval (![0, 1] : I → ℂ) (w 0) = 0)
    (h11 : aeval (![1, 1] : I → ℂ) (w 0) = aeval (![1, 1] : I → ℂ) (w 1))
    (hW10 : aeval (![1, 0] : I → ℂ) (wronskian w) = 0)
    (hW01 : aeval (![0, 1] : I → ℂ) (wronskian w) = 0)
    (hW11 : aeval (![1, 1] : I → ℂ) (wronskian w) = 0) :
    IsNormalForm d w := by
  refine ⟨hw, hc, ?_, ?_, ?_⟩
  · -- x0 ^ 2 ∣ w 0  <->  X ^ 2 ∣ dehomog (w 0)
    rw [x0_pow_dvd_iff (hw 0) hd]
    have hP0 : (dehomog (w 0)).eval 0 = 0 := by rw [eval_dehomog]; exact hf01
    have hQ0 : (dehomog (w 1)).eval 0 ≠ 0 := by
      intro h0
      apply hc (![0, 1] : I → ℂ) (by intro h; have := congrFun h 1; simp at this)
      exact evalPair_eq_zero_iff.mpr ⟨hf01, by rw [← eval_dehomog]; exact h0⟩
    have hW0 : (dehomog (wronskian w)).eval 0 = 0 := by rw [eval_dehomog]; exact hW01
    rw [dehomog_wronskian hw, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_mul, hP0, zero_mul, sub_zero] at hW0
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hP'0 : (dehomog (w 0)).derivative.eval 0 = 0 :=
      ((mul_eq_zero.mp hW0).resolve_left hd0 |> mul_eq_zero.mp).resolve_right hQ0
    have hc0 : (dehomog (w 0)).coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hP0
    have hc1 : (dehomog (w 0)).coeff 1 = 0 := by
      have h1 := Polynomial.coeff_zero_eq_eval_zero (p := (dehomog (w 0)).derivative)
      rw [hP'0, Polynomial.coeff_derivative] at h1
      simpa using h1
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    interval_cases k <;> assumption
  · -- x1 ^ 2 ∣ w 1
    rw [x1_pow_dvd_iff (hw 1) hd]
    -- Use swap (x0 <-> x1) or compute coeffs d and d - 1 directly!
    have hcoeff_d : (dehomog (w 1)).coeff d = 0 := by
      have h10 : aeval (![1, 0] : I → ℂ) (w 1) = (dehomog (w 1)).coeff d := by
        conv_lhs => rw [← homog_dehomog (hw 1)]
        simp only [homog, map_sum, map_mul, map_pow, aeval_C, Algebra.algebraMap_self_apply,
          x0, x1, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          one_pow, mul_one]
        rw [Finset.sum_eq_single d]
        · simp
        · intro k hk hkd
          have hlt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
          simp [zero_pow (by omega : d - k ≠ 0)]
        · intro hnd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnd
      exact h10.symm.trans hg10
    have hf10_ne : (dehomog (w 0)).coeff d ≠ 0 := by
      intro h0
      apply hc (![1, 0] : I → ℂ) (by intro h; have := congrFun h 0; simp at this)
      refine evalPair_eq_zero_iff.mpr ⟨?_, hg10⟩
      conv_lhs => rw [← homog_dehomog (hw 0)]
      simp only [homog, map_sum, map_mul, map_pow, aeval_C, Algebra.algebraMap_self_apply,
        x0, x1, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        one_pow, mul_one]
      rw [Finset.sum_eq_single d]
      · simp [h0]
      · intro k hk hkd
        have hlt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
        simp [zero_pow (by omega : d - k ≠ 0)]
      · intro hnd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnd
    have hcoeff_dm1 : (dehomog (w 1)).coeff (d - 1) = 0 := by
      -- aeval (![1, 0] : I → ℂ) (wronskian w) = (dehomog (wronskian w)).coeff (2 * d - 2)
      have hW_coeff : (dehomog (wronskian w)).coeff (2 * d - 2) = 0 := by
        have h10 : aeval (![1, 0] : I → ℂ) (wronskian w) = (dehomog (wronskian w)).coeff (2 * d - 2) := by
          conv_lhs => rw [← homog_dehomog (wronskian_isHomogeneous hw (by omega))]
          simp only [homog, map_sum, map_mul, map_pow, aeval_C, Algebra.algebraMap_self_apply,
            x0, x1, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            one_pow, mul_one]
          rw [Finset.sum_eq_single (2 * d - 2)]
          · simp
          · intro k hk hkd
            have hlt : k < 2 * d - 2 := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
            simp [zero_pow (by omega : 2 * d - 2 - k ≠ 0)]
          · intro hnd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnd
        exact h10.symm.trans hW10
      rw [dehomog_wronskian hw, Polynomial.coeff_C_mul, Polynomial.coeff_sub] at hW_coeff
      have h1 : ((dehomog (w 0)).derivative * dehomog (w 1)).coeff (2 * d - 2) =
          (d : ℂ) * (dehomog (w 0)).coeff d * (dehomog (w 1)).coeff (d - 1) := by
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (d - 1, d - 1)]
        · rw [Polynomial.coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d)]
          ring
        · intro x hx hne
          have hsum : x.1 + x.2 = 2 * d - 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          by_cases hgt : d - 1 < x.1
          · rw [Polynomial.coeff_derivative, dehomog_coeff_of_isHomogeneous (hw 0) (x.1 + 1) (by omega),
              zero_mul, zero_mul]
          · have hx2 : d - 1 < x.2 := by
              by_contra hle
              apply hne; ext <;> dsimp <;> omega
            by_cases hx2d : x.2 = d
            · rw [hx2d, hcoeff_d, mul_zero]
            · rw [dehomog_coeff_of_isHomogeneous (hw 1) x.2 (by omega), mul_zero]
        · intro hnm; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnm
      have h2 : (dehomog (w 0) * (dehomog (w 1)).derivative).coeff (2 * d - 2) =
          ((d - 1 : ℕ) : ℂ) * (dehomog (w 0)).coeff d * (dehomog (w 1)).coeff (d - 1) := by
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (d, d - 2)]
        · rw [Polynomial.coeff_derivative, ← Nat.cast_add_one, show d - 2 + 1 = d - 1 by omega]
          ring
        · intro x hx hne
          have hsum : x.1 + x.2 = 2 * d - 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          by_cases hgt : d < x.1
          · rw [dehomog_coeff_of_isHomogeneous (hw 0) x.1 hgt, zero_mul]
          · have hx2 : d - 2 < x.2 := by
              by_contra hle
              apply hne; ext <;> dsimp <;> omega
            by_cases hx2d : x.2 + 1 = d
            · rw [Polynomial.coeff_derivative, hx2d, hcoeff_d, zero_mul, mul_zero]
            · rw [Polynomial.coeff_derivative, dehomog_coeff_of_isHomogeneous (hw 1) (x.2 + 1) (by omega),
                zero_mul, mul_zero]
        · intro hnm; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnm
      rw [h1, h2] at hW_coeff
      have hdiff : ((d : ℂ) - ((d - 1 : ℕ) : ℂ)) = 1 := by
        have h1 : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := (by simpa using (Nat.cast_sub (by omega : 1 ≤ d) : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - (1 : ℕ)))
        rw [h1]; ring
      have hsimp : (d : ℂ) * ((d : ℂ) * (dehomog (w 0)).coeff d * (dehomog (w 1)).coeff (d - 1) -
          ((d - 1 : ℕ) : ℂ) * (dehomog (w 0)).coeff d * (dehomog (w 1)).coeff (d - 1)) =
          (d : ℂ) * (dehomog (w 0)).coeff d * (dehomog (w 1)).coeff (d - 1) := by
        calc _ = (d : ℂ) * (((d : ℂ) - ((d - 1 : ℕ) : ℂ)) * (dehomog (w 0)).coeff d * (dehomog (w 1)).coeff (d - 1)) := by ring
          _ = (d : ℂ) * (dehomog (w 0)).coeff d * (dehomog (w 1)).coeff (d - 1) := by rw [hdiff, one_mul]; ring
      rw [hsimp] at hW_coeff
      exact (mul_eq_zero.mp hW_coeff).resolve_left
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hf10_ne)
    intro k hk
    by_cases hkd : d < k
    · exact dehomog_coeff_of_isHomogeneous (hw 1) k hkd
    · by_cases hkeq : k = d
      · exact hkeq ▸ hcoeff_d
      · have : k = d - 1 := by omega
        exact this ▸ hcoeff_dm1
  · -- (x0 - x1) ^ 2 ∣ (w 0 - w 1)
    rw [x0_sub_x1_pow_dvd_iff ((hw 0).sub (hw 1)) hd]
    have hD1 : (dehomog (w 0 - w 1)).eval 1 = 0 := by
      rw [eval_dehomog, map_sub, sub_eq_zero]; exact h11
    have hP1_ne : (dehomog (w 0)).eval 1 ≠ 0 := by
      intro h0
      apply hc (![1, 1] : I → ℂ) (by intro h; have := congrFun h 0; simp at this)
      exact evalPair_eq_zero_iff.mpr ⟨by rw [← eval_dehomog]; exact h0,
        by rw [← h11, ← eval_dehomog]; exact h0⟩
    have hW1 : (dehomog (wronskian w)).eval 1 = 0 := by rw [eval_dehomog]; exact hW11
    rw [dehomog_wronskian hw, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_mul] at hW1
    have hPQ1 : (dehomog (w 1)).eval 1 = (dehomog (w 0)).eval 1 := by
      rw [eval_dehomog, eval_dehomog]; exact h11.symm
    rw [hPQ1] at hW1
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hD'1 : (dehomog (w 0 - w 1)).derivative.eval 1 = 0 := by
      rw [map_sub, Polynomial.derivative_sub, Polynomial.eval_sub]
      have hfac : (dehomog (w 0)).derivative.eval 1 * (dehomog (w 0)).eval 1 -
          (dehomog (w 0)).eval 1 * (dehomog (w 1)).derivative.eval 1 =
          (dehomog (w 0)).eval 1 * ((dehomog (w 0)).derivative.eval 1 - (dehomog (w 1)).derivative.eval 1) := by ring
      have hinner := (mul_eq_zero.mp hW1).resolve_left hd0
      rw [hfac] at hinner
      exact (mul_eq_zero.mp hinner).resolve_left hP1_ne
    -- (X - 1)^2 ∣ D iff D.eval 1 = 0 ∧ D.derivative.eval 1 = 0
    have hdvd1 : (Polynomial.X - Polynomial.C (1 : ℂ)) ∣ dehomog (w 0 - w 1) :=
      Polynomial.dvd_iff_isRoot.mpr hD1
    obtain ⟨q, hq⟩ := hdvd1
    have hq1 : q.eval 1 = 0 := by
      have hdq := congrArg Polynomial.derivative hq
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul] at hdq
      have hev := congrArg (Polynomial.eval 1) hdq
      simp only [hD'1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
      exact hev.symm
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq1
    refine ⟨r, ?_⟩
    rw [hq, hr]; simp only [map_one]; ring

lemma isNormalForm_of_ramTriple {d : ℕ} (hd : 2 ≤ d) {v : Pair}
    (hv : IsHomog d v) (hc : CoprimePair v)
    {u₁ u₂ u₃ : I → ℂ} (ht : IsRamTriple v u₁ u₂ u₃)
    {cB cA : ℂ}
    (hcB : cB ^ 2 * (rawMat u₁ u₂ u₃).det = 1)
    (hcA : cA ^ 2 * (rawMat (evalPair v u₁) (evalPair v u₂) (evalPair v u₃)).det = 1) :
    IsNormalForm d
      (change (cA • Matrix.adjugate (rawMat (evalPair v u₁) (evalPair v u₂) (evalPair v u₃)))
              (cB • rawMat u₁ u₂ u₃) v) := by
  let B : Mat := cB • rawMat u₁ u₂ u₃
  let My : Mat := rawMat (evalPair v u₁) (evalPair v u₂) (evalPair v u₃)
  let A : Mat := cA • Matrix.adjugate My
  have hBdet : B.det = 1 := by dsimp only [B]; rw [det_smul_mat, hcB]
  have hAdet : A.det = 1 := by dsimp only [A]; rw [det_smul_mat, adjugate_det_fin2, hcA]
  have hMy_det : My.det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hcA; exact zero_ne_one hcA
  have hA_My : A * My = (cA * My.det) • (1 : Mat) := by
    simp only [A, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
  have hBe0 : B.mulVec (![1, 0] : I → ℂ) = (cB * det2 u₃ u₂) • u₁ := by
    dsimp only [B]; rw [Matrix.smul_mulVec, rawMat_mulVec_e0, smul_smul]
  have hBe1 : B.mulVec (![0, 1] : I → ℂ) = (cB * det2 u₁ u₃) • u₂ := by
    dsimp only [B]; rw [Matrix.smul_mulVec, rawMat_mulVec_e1, smul_smul]
  have hBe01 : B.mulVec (![1, 1] : I → ℂ) = (cB * det2 u₁ u₂) • u₃ := by
    dsimp only [B]; rw [Matrix.smul_mulVec, rawMat_mulVec_e01, smul_smul]
  have hAy : ∀ (s : ℂ) (y z : I → ℂ), s ≠ 0 → My.mulVec z = s • y →
      A.mulVec y = (cA * My.det / s) • z := by
    intro s y z hs hMz
    have h1 := congrArg A.mulVec hMz
    rw [Matrix.mulVec_mulVec, hA_My, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h1
    have h2 := congrArg (s⁻¹ • ·) h1
    simp only [smul_smul, inv_mul_cancel₀ hs, one_smul] at h2
    rw [← h2]; ring_nf
  have hy1 : det2 (evalPair v u₃) (evalPair v u₂) ≠ 0 := by
    rw [det2_swap]; exact neg_ne_zero.mpr ht.2.2.2.2.2.2.2.1
  have hy2 : det2 (evalPair v u₁) (evalPair v u₃) ≠ 0 := by
    rw [det2_swap]; exact neg_ne_zero.mpr ht.2.2.2.2.2.2.2.2
  have hy3 : det2 (evalPair v u₁) (evalPair v u₂) ≠ 0 := ht.2.2.2.2.2.2.1
  have hAe0 : A.mulVec (evalPair v u₁) = (cA * My.det / det2 (evalPair v u₃) (evalPair v u₂)) • (![1, 0] : I → ℂ) :=
    hAy _ _ _ hy1 (rawMat_mulVec_e0 _ _ _)
  have hAe1 : A.mulVec (evalPair v u₂) = (cA * My.det / det2 (evalPair v u₁) (evalPair v u₃)) • (![0, 1] : I → ℂ) :=
    hAy _ _ _ hy2 (rawMat_mulVec_e1 _ _ _)
  have hAe01 : A.mulVec (evalPair v u₃) = (cA * My.det / det2 (evalPair v u₁) (evalPair v u₂)) • (![1, 1] : I → ℂ) :=
    hAy _ _ _ hy3 (rawMat_mulVec_e01 _ _ _)
  apply isNormalForm_of_eval_wronskian hd (isHomog_change hv A B) (coprime_change hc hAdet hBdet)
  · change evalPair (change A B v) (![1, 0] : I → ℂ) 1 = 0
    rw [evalPair_change, hBe0, evalPair_scale hv, Matrix.mulVec_smul, hAe0]
    simp
  · change evalPair (change A B v) (![0, 1] : I → ℂ) 0 = 0
    rw [evalPair_change, hBe1, evalPair_scale hv, Matrix.mulVec_smul, hAe1]
    simp
  · change evalPair (change A B v) (![1, 1] : I → ℂ) 0 = evalPair (change A B v) (![1, 1] : I → ℂ) 1
    rw [evalPair_change, hBe01, evalPair_scale hv, Matrix.mulVec_smul, hAe01]
    simp
  · rw [wronskian_change, hAdet, hBdet, mul_one, map_one, one_mul, aeval_linSubst, hBe0,
      eval_homog_scale (wronskian_isHomogeneous hv (by omega)), ht.1, mul_zero]
  · rw [wronskian_change, hAdet, hBdet, mul_one, map_one, one_mul, aeval_linSubst, hBe1,
      eval_homog_scale (wronskian_isHomogeneous hv (by omega)), ht.2.1, mul_zero]
  · rw [wronskian_change, hAdet, hBdet, mul_one, map_one, one_mul, aeval_linSubst, hBe01,
      eval_homog_scale (wronskian_isHomogeneous hv (by omega)), ht.2.2.1, mul_zero]

lemma isNormalForm_evals {d : ℕ} (hd : 2 ≤ d) {w : Pair} (hw : IsNormalForm d w) :
    aeval (![1, 0] : I → ℂ) (w 1) = 0 ∧ aeval (![1, 0] : I → ℂ) (w 0) ≠ 0 ∧
    aeval (![0, 1] : I → ℂ) (w 0) = 0 ∧ aeval (![0, 1] : I → ℂ) (w 1) ≠ 0 ∧
    aeval (![1, 1] : I → ℂ) (w 0) = aeval (![1, 1] : I → ℂ) (w 1) ∧ aeval (![1, 1] : I → ℂ) (w 0) ≠ 0 ∧
    aeval (![1, 0] : I → ℂ) (wronskian w) = 0 ∧ aeval (![0, 1] : I → ℂ) (wronskian w) = 0 ∧
    aeval (![1, 1] : I → ℂ) (wronskian w) = 0 := by
  rcases hw with ⟨hh, hc, hx0, hx1, hx01⟩
  have hg10 : aeval (![1, 0] : I → ℂ) (w 1) = 0 := by
    obtain ⟨q, hq⟩ := hx1; rw [hq]; simp [x1]
  have hf10 : aeval (![1, 0] : I → ℂ) (w 0) ≠ 0 := by
    intro h0
    apply hc (![1, 0] : I → ℂ) (by intro h; have := congrFun h 0; simp at this)
    exact evalPair_eq_zero_iff.mpr ⟨h0, hg10⟩
  have hf01 : aeval (![0, 1] : I → ℂ) (w 0) = 0 := by
    obtain ⟨q, hq⟩ := hx0; rw [hq]; simp [x0]
  have hg01 : aeval (![0, 1] : I → ℂ) (w 1) ≠ 0 := by
    intro h0
    apply hc (![0, 1] : I → ℂ) (by intro h; have := congrFun h 1; simp at this)
    exact evalPair_eq_zero_iff.mpr ⟨hf01, h0⟩
  have h11 : aeval (![1, 1] : I → ℂ) (w 0) = aeval (![1, 1] : I → ℂ) (w 1) := by
    obtain ⟨q, hq⟩ := hx01
    have := congrArg (aeval (![1, 1] : I → ℂ)) hq
    simp [x0, x1] at this
    exact sub_eq_zero.mp this
  have hf11 : aeval (![1, 1] : I → ℂ) (w 0) ≠ 0 := by
    intro h0
    apply hc (![1, 1] : I → ℂ) (by intro h; have := congrFun h 0; simp at this)
    exact evalPair_eq_zero_iff.mpr ⟨h0, h11.symm.trans h0⟩
  have hW10 : aeval (![1, 0] : I → ℂ) (wronskian w) = 0 := by
    obtain ⟨q, hq⟩ := hx1
    have h0 : pderiv 0 (w 1) = x1 ^ 2 * pderiv 0 q := by
      rw [hq, Derivation.leibniz, pderiv_pow]
      have hne : (1 : I) ≠ 0 := by decide
      simp [x1, pderiv_X_of_ne hne]
    have h1 : pderiv 1 (w 1) = C (2 : ℂ) * x1 * q + x1 ^ 2 * pderiv 1 q := by
      rw [hq, Derivation.leibniz, pderiv_pow]
      simp only [x1, pderiv_X_self, mul_one, nsmul_eq_mul]; rw [← map_natCast C]; ring
    unfold wronskian
    rw [h0, h1]
    simp [x1]
  have hW01 : aeval (![0, 1] : I → ℂ) (wronskian w) = 0 := by
    obtain ⟨q, hq⟩ := hx0
    have h0 : pderiv 0 (w 0) = C (2 : ℂ) * x0 * q + x0 ^ 2 * pderiv 0 q := by
      rw [hq, Derivation.leibniz, pderiv_pow]
      simp only [x0, pderiv_X_self, mul_one, nsmul_eq_mul, map_mul]; rw [← map_natCast C]; ring
    have h1 : pderiv 1 (w 0) = x0 ^ 2 * pderiv 1 q := by
      rw [hq, Derivation.leibniz, pderiv_pow]
      have hne : (0 : I) ≠ 1 := by decide
      simp [x0, pderiv_X_of_ne hne]
    unfold wronskian
    rw [h0, h1]
    simp [x0]
  have hW11 : aeval (![1, 1] : I → ℂ) (wronskian w) = 0 := by
    obtain ⟨q, hq⟩ := hx01
    have hsub : w 0 = w 1 + (x0 - x1) ^ 2 * q := eq_add_of_sub_eq' hq
    have h0 : aeval (![1, 1] : I → ℂ) (pderiv 0 (w 0)) = aeval (![1, 1] : I → ℂ) (pderiv 0 (w 1)) := by
      rw [hsub, map_add, Derivation.leibniz, pderiv_pow]
      have hne : (1 : I) ≠ 0 := by decide
      simp [x0, x1, pderiv_X_of_ne hne]
    have h1 : aeval (![1, 1] : I → ℂ) (pderiv 1 (w 0)) = aeval (![1, 1] : I → ℂ) (pderiv 1 (w 1)) := by
      rw [hsub, map_add, Derivation.leibniz, pderiv_pow]
      have hne : (0 : I) ≠ 1 := by decide
      simp [x0, x1, pderiv_X_of_ne hne]
    unfold wronskian
    simp only [map_sub, map_mul, h0, h1]; ring
  exact ⟨hg10, hf10, hf01, hg01, h11, hf11, hW10, hW01, hW11⟩

lemma normalEquiv_iff {d : ℕ} (hd : 2 ≤ d) {v w : Pair}
    (hv : IsNormalForm d v) (hw : IsNormalForm d w) :
    w ∈ orbit v ↔ NormalEquiv v w := by
  constructor
  · rintro ⟨A, B, hA, hB, rfl⟩
    let u₁ := B.mulVec (![1, 0] : I → ℂ)
    let u₂ := B.mulVec (![0, 1] : I → ℂ)
    let u₃ := B.mulVec (![1, 1] : I → ℂ)
    obtain ⟨hg10, hf10, hf01, hg01, h11, hf11, hW10, hW01, hW11⟩ := isNormalForm_evals hd hw
    have hW_rel : ∀ e : I → ℂ, aeval (B.mulVec e) (wronskian v) = aeval e (wronskian (change A B v)) := by
      intro e
      rw [wronskian_change, hA, hB, mul_one, map_one, one_mul, aeval_linSubst]
    have hdet12 : det2 u₁ u₂ = 1 := by
      dsimp only [u₁, u₂]; rw [det2_mulVec, hB]; simp [det2]
    have hdet23 : det2 u₂ u₃ = -1 := by
      dsimp only [u₂, u₃]; rw [det2_mulVec, hB]; simp [det2]
    have hdet31 : det2 u₃ u₁ = -1 := by
      dsimp only [u₃, u₁]; rw [det2_mulVec, hB]; simp [det2]
    have hrawB : rawMat u₁ u₂ u₃ = B := by
      have h1 : det2 u₃ u₂ = 1 := by rw [det2_swap, hdet23]; ring
      have h2 : det2 u₁ u₃ = 1 := by rw [det2_swap, hdet31]; ring
      ext i j
      rcases fin2_eq j with rfl | rfl <;> rcases fin2_eq i with rfl | rfl
      · simp [rawMat, h1, u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [rawMat, h1, u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · have hne : (1 : I) ≠ 0 := by decide
        simp [rawMat, h2, hne, u₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · have hne : (1 : I) ≠ 0 := by decide
        simp [rawMat, h2, hne, u₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    let z₁ := evalPair (change A B v) (![1, 0] : I → ℂ)
    let z₂ := evalPair (change A B v) (![0, 1] : I → ℂ)
    let z₃ := evalPair (change A B v) (![1, 1] : I → ℂ)
    have hz1 : z₁ = ![aeval (![1, 0] : I → ℂ) (change A B v 0), 0] := by
      funext i; fin_cases i <;> [rfl; exact hg10]
    have hz2 : z₂ = ![0, aeval (![0, 1] : I → ℂ) (change A B v 1)] := by
      funext i; fin_cases i <;> [exact hf01; rfl]
    have hz3 : z₃ = ![aeval (![1, 1] : I → ℂ) (change A B v 0), aeval (![1, 1] : I → ℂ) (change A B v 0)] := by
      funext i; fin_cases i <;> [rfl; exact h11.symm]
    have hy_eq : ∀ e : I → ℂ, evalPair v (B.mulVec e) = A⁻¹.mulVec (evalPair (change A B v) e) := by
      intro e
      rw [evalPair_change, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (by simp [hA]),
        Matrix.one_mulVec]
    have hAinv_det : A⁻¹.det = 1 := by simp [Matrix.det_nonsing_inv, hA]
    have hdz12 : det2 z₁ z₂ = aeval (![1, 0] : I → ℂ) (change A B v 0) * aeval (![0, 1] : I → ℂ) (change A B v 1) := by
      rw [hz1, hz2]; simp [det2]
    have hdz23 : det2 z₂ z₃ = -(aeval (![0, 1] : I → ℂ) (change A B v 1) * aeval (![1, 1] : I → ℂ) (change A B v 0)) := by
      rw [hz2, hz3]; simp [det2]
    have hdz31 : det2 z₃ z₁ = -(aeval (![1, 1] : I → ℂ) (change A B v 0) * aeval (![1, 0] : I → ℂ) (change A B v 0)) := by
      rw [hz3, hz1]; simp [det2]
    have hrawZ : rawMat z₁ z₂ z₃ =
        (aeval (![1, 0] : I → ℂ) (change A B v 0) * aeval (![0, 1] : I → ℂ) (change A B v 1) * aeval (![1, 1] : I → ℂ) (change A B v 0)) • (1 : Mat) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rawMat, hz1, hz2, hz3, det2] <;> ring
    let α : ℂ := aeval (![1, 0] : I → ℂ) (change A B v 0) * aeval (![0, 1] : I → ℂ) (change A B v 1) * aeval (![1, 1] : I → ℂ) (change A B v 0)
    have hα : α ≠ 0 := mul_ne_zero (mul_ne_zero hf10 hg01) hf11
    have hrawY : rawMat (evalPair v u₁) (evalPair v u₂) (evalPair v u₃) = α • A⁻¹ := by
      change rawMat (evalPair v (B.mulVec (![1, 0] : I → ℂ))) (evalPair v (B.mulVec (![0, 1] : I → ℂ))) (evalPair v (B.mulVec (![1, 1] : I → ℂ))) = _
      rw [hy_eq, hy_eq, hy_eq, rawMat_map, hAinv_det, one_smul, hrawZ, Matrix.mul_smul, Matrix.mul_one]
    have hAinv_adj : A⁻¹ = Matrix.adjugate A := by
      rw [Matrix.inv_def, hA, Ring.inverse_one, one_smul]
    have hadjY : Matrix.adjugate (rawMat (evalPair v u₁) (evalPair v u₂) (evalPair v u₃)) = α • A := by
      rw [hrawY, adjugate_smul_fin2, hAinv_adj, adjugate_adjugate_fin2]
    refine ⟨u₁, u₂, u₃, ?_, 1, α⁻¹, ?_, ?_, ?_⟩
    · refine ⟨(hW_rel (![1, 0] : I → ℂ)).trans hW10, (hW_rel (![0, 1] : I → ℂ)).trans hW01, (hW_rel (![1, 1] : I → ℂ)).trans hW11,
        by simp [hdet12], by simp [hdet23], by simp [hdet31], ?_, ?_, ?_⟩
      · change det2 (evalPair v (B.mulVec (![1, 0] : I → ℂ))) (evalPair v (B.mulVec (![0, 1] : I → ℂ))) ≠ 0
        rw [hy_eq, hy_eq, det2_mulVec, hAinv_det, one_mul, hdz12]
        exact mul_ne_zero hf10 hg01
      · change det2 (evalPair v (B.mulVec (![0, 1] : I → ℂ))) (evalPair v (B.mulVec (![1, 1] : I → ℂ))) ≠ 0
        rw [hy_eq, hy_eq, det2_mulVec, hAinv_det, one_mul, hdz23]
        exact neg_ne_zero.mpr (mul_ne_zero hg01 hf11)
      · change det2 (evalPair v (B.mulVec (![1, 1] : I → ℂ))) (evalPair v (B.mulVec (![1, 0] : I → ℂ))) ≠ 0
        rw [hy_eq, hy_eq, det2_mulVec, hAinv_det, one_mul, hdz31]
        exact neg_ne_zero.mpr (mul_ne_zero hf11 hf10)
    · rw [hrawB, hB]; ring
    · rw [hrawY, det_smul_mat, hAinv_det, mul_one]; field_simp [hα]
    · rw [hadjY, smul_smul, inv_mul_cancel₀ hα, one_smul, hrawB, one_smul]
  · rintro ⟨u₁, u₂, u₃, _, cB, cA, hcB, hcA, rfl⟩
    exact ⟨_, _, by rw [det_smul_mat, adjugate_det_fin2, hcA], by rw [det_smul_mat, hcB], rfl⟩

/-! Module 5b: Finiteness and cardinality bound on IsNormalForm equivalence classes -/

lemma eval_homog_e0 {d : ℕ} {f : MvPolynomial I ℂ} (hf : f.IsHomogeneous d) :
    aeval (![1, 0] : I → ℂ) f = (dehomog f).coeff d := by
  conv_lhs => rw [← homog_dehomog hf]
  simp only [homog, map_sum, map_mul, map_pow, aeval_C, Algebra.algebraMap_self_apply,
    x0, x1, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    one_pow, mul_one]
  rw [Finset.sum_eq_single d]
  · simp
  · intro k hk hkd
    have hlt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
    simp [zero_pow (by omega : d - k ≠ 0)]
  · intro hnd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnd

lemma change_neg_left (A B : Mat) (v : Pair) :
    change (-A) B v = fun i => -(change A B v i) := by
  funext i
  simp [change, Finset.sum_neg_distrib]

lemma aeval_neg_of_isHomogeneous {d : ℕ} {f : MvPolynomial I ℂ} (hf : f.IsHomogeneous d)
    (y : I → MvPolynomial I ℂ) :
    aeval (fun k => -y k) f = C ((-1 : ℂ) ^ d) * aeval y f := by
  rw [← homog_dehomog hf]
  unfold homog
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [map_mul, map_pow, aeval_C, algebraMap_eq, x0, x1, aeval_X]
  rw [neg_pow (y 0), neg_pow (y 1)]
  have hpow : (-1 : MvPolynomial I ℂ) ^ k * (-1 : MvPolynomial I ℂ) ^ (d - k) = C (-1 : ℂ) ^ d := by
    rw [← pow_add, Nat.add_sub_of_le hle, map_neg, map_one]
  rw [← hpow]
  ring

lemma change_neg_right {d : ℕ} {v : Pair} (hv : IsHomog d v) (A B : Mat) :
    change A (-B) v = fun i => C ((-1 : ℂ) ^ d) * change A B v i := by
  funext i
  simp only [change, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hscale : (fun k : I => ∑ l, C ((-B) k l) * X l) = fun k => -(∑ l, C (B k l) * X l) := by
    funext k; simp [Matrix.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
  rw [hscale, aeval_neg_of_isHomogeneous (hv j)]
  ring

lemma card_distinct_triples {α : Type*} [DecidableEq α] (R : Finset α) :
    ((R ×ˢ (R ×ˢ R)).filter (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1)).card ≤
      R.card * (R.card - 1) * (R.card - 2) := by
  let T := (R ×ˢ (R ×ˢ R)).filter (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1)
  have hsub : T ⊆ R.biUnion (fun a => (R.erase a).biUnion (fun b =>
      ((R.erase a).erase b).image (fun c => (a, b, c)))) := by
    intro ⟨a, b, c⟩ ht
    simp only [T, Finset.mem_filter, Finset.mem_product] at ht
    rcases ht with ⟨⟨ha, hb, hc⟩, hab, hbc, hca⟩
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
    exact ⟨a, ha, b, ⟨hab.symm, hb⟩, c, ⟨hbc.symm, hca, hc⟩, rfl, rfl, rfl⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans Finset.card_biUnion_le ?_
  calc ∑ a ∈ R, ((R.erase a).biUnion (fun b => ((R.erase a).erase b).image (fun c => (a, b, c)))).card
      ≤ ∑ a ∈ R, ((R.card - 1) * (R.card - 2)) := by
        apply Finset.sum_le_sum
        intro a ha
        refine le_trans Finset.card_biUnion_le ?_
        have hcard1 : (R.erase a).card = R.card - 1 := Finset.card_erase_of_mem ha
        calc ∑ b ∈ R.erase a, (((R.erase a).erase b).image (fun c => (a, b, c))).card
            ≤ ∑ b ∈ R.erase a, (R.card - 2) := by
              apply Finset.sum_le_sum
              intro b hb
              refine le_trans Finset.card_image_le ?_
              rw [Finset.card_erase_of_mem hb, hcard1]; omega
          _ = (R.card - 1) * (R.card - 2) := by rw [Finset.sum_const, smul_eq_mul, hcard1]
    _ = R.card * (R.card - 1) * (R.card - 2) := by
        rw [Finset.sum_const, smul_eq_mul, mul_assoc]

lemma normalForm_orbit_finite {d : ℕ} (hd : 3 ≤ d) {v : Pair} (hv : IsNormalForm d v) :
    ∃ S : Finset Pair,
      (∀ w : Pair, (IsNormalForm d w ∧ w ∈ orbit v) ↔ w ∈ S) ∧
      S.card ≤ 2 * (2 * d - 2) * (2 * d - 3) * (2 * d - 4) := by
  classical
  have hWhom : (wronskian v).IsHomogeneous (2 * d - 2) := wronskian_isHomogeneous hv.1 (by omega)
  have hWne : wronskian v ≠ 0 := wronskian_ne_zero_of_coprime (by omega) hv.1 hv.2.1
  have hdw_ne : dehomog (wronskian v) ≠ 0 := mt (dehomog_eq_zero_iff hWhom).mp hWne
  let R0 : Finset (I → ℂ) :=
    ((dehomog (wronskian v)).roots.toFinset.image (fun t : ℂ => ![t, 1])) ∪
      (if aeval (![1, 0] : I → ℂ) (wronskian v) = 0 then {(![1, 0] : I → ℂ)} else ∅)
  have hR0_card : R0.card ≤ 2 * d - 2 := by
    by_cases h10 : aeval (![1, 0] : I → ℂ) (wronskian v) = 0
    · have hcoeff : (dehomog (wronskian v)).coeff (2 * d - 2) = 0 := by
        rw [← eval_homog_e0 hWhom]; exact h10
      have hdeg : (dehomog (wronskian v)).natDegree ≤ 2 * d - 3 := by
        have hle := dehomog_natDegree_le hWhom
        by_contra hgt
        have heq : (dehomog (wronskian v)).natDegree = 2 * d - 2 := by omega
        exact Polynomial.leadingCoeff_ne_zero.mpr hdw_ne (by rw [Polynomial.leadingCoeff, heq]; exact hcoeff)
      have h1 : ((dehomog (wronskian v)).roots.toFinset.image (fun t : ℂ => ![t, 1])).card ≤ 2 * d - 3 :=
        le_trans Finset.card_image_le
          (le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hdeg))
      have h2 : R0.card ≤ ((dehomog (wronskian v)).roots.toFinset.image (fun t : ℂ => ![t, 1])).card + 1 := by
        simp only [R0, h10, ↓reduceIte]
        exact le_trans (Finset.card_union_le _ _) (by simp)
      omega
    · simp only [R0, h10, ↓reduceIte, Finset.union_empty]
      exact le_trans Finset.card_image_le
        (le_trans (Multiset.toFinset_card_le _)
          (le_trans (Polynomial.card_roots' _) (dehomog_natDegree_le hWhom)))
  have hR0_cover : ∀ u : I → ℂ, u ≠ 0 → aeval u (wronskian v) = 0 →
      ∃ r ∈ R0, ∃ s : ℂ, s ≠ 0 ∧ u = s • r := by
    intro u hu hWu
    by_cases hu1 : u 1 = 0
    · have hu0 : u 0 ≠ 0 := by
        intro h0; apply hu; funext i; fin_cases i <;> assumption
      have hu_eq : u = (u 0) • (![1, 0] : I → ℂ) := by
        funext i; fin_cases i <;> simp [hu1]
      have h10 : aeval (![1, 0] : I → ℂ) (wronskian v) = 0 := by
        rw [hu_eq, eval_homog_scale hWhom] at hWu
        exact (mul_eq_zero.mp hWu).resolve_left (pow_ne_zero _ hu0)
      refine ⟨(![1, 0] : I → ℂ), ?_, u 0, hu0, hu_eq⟩
      simp [R0, h10]
    · let t : ℂ := u 0 / u 1
      have hu_eq : u = (u 1) • ![t, 1] := by
        funext i; fin_cases i
        · simp [t, mul_div_cancel₀ _ hu1]
        · simp
      have ht : Polynomial.eval t (dehomog (wronskian v)) = 0 := by
        rw [eval_dehomog]
        rw [hu_eq, eval_homog_scale hWhom] at hWu
        exact (mul_eq_zero.mp hWu).resolve_left (pow_ne_zero _ hu1)
      refine ⟨![t, 1], ?_, u 1, hu1, hu_eq⟩
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      exact ⟨t, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdw_ne).mpr ht), rfl⟩
  let T := (R0 ×ˢ (R0 ×ˢ R0)).filter (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1)
  have hT_card : T.card ≤ (2 * d - 2) * (2 * d - 3) * (2 * d - 4) := by
    refine le_trans (card_distinct_triples R0) ?_
    have h1 : R0.card ≤ 2 * d - 2 := hR0_card
    have h2 : R0.card - 1 ≤ 2 * d - 3 := by omega
    have h3 : R0.card - 2 ≤ 2 * d - 4 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  let pickPair (t : (I → ℂ) × (I → ℂ) × (I → ℂ)) : Pair :=
    if h : ∃ cB cA : ℂ,
        cB ^ 2 * (rawMat t.1 t.2.1 t.2.2).det = 1 ∧
        cA ^ 2 * (rawMat (evalPair v t.1) (evalPair v t.2.1) (evalPair v t.2.2)).det = 1 then
      let cB := Classical.choose h
      let cA := Classical.choose (Classical.choose_spec h)
      change (cA • Matrix.adjugate (rawMat (evalPair v t.1) (evalPair v t.2.1) (evalPair v t.2.2)))
             (cB • rawMat t.1 t.2.1 t.2.2) v
    else v
  let negPair (p : Pair) : Pair := fun i => -(p i)
  let Sall : Finset Pair := T.biUnion (fun t => {pickPair t, negPair (pickPair t)})
  have hSall_card : Sall.card ≤ 2 * (2 * d - 2) * (2 * d - 3) * (2 * d - 4) := by
    refine le_trans Finset.card_biUnion_le ?_
    calc ∑ t ∈ T, ({pickPair t, negPair (pickPair t)} : Finset Pair).card
        ≤ ∑ _t ∈ T, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * ((2 * d - 2) * (2 * d - 3) * (2 * d - 4)) := Nat.mul_le_mul_left 2 hT_card
      _ = 2 * (2 * d - 2) * (2 * d - 3) * (2 * d - 4) := by ring
  let S : Finset Pair := Sall.filter (fun w => IsNormalForm d w ∧ w ∈ orbit v)
  refine ⟨S, ?_, le_trans (Finset.card_filter_le _ _) hSall_card⟩
  intro w
  constructor
  · rintro ⟨hw, horb⟩
    rw [Finset.mem_filter]
    refine ⟨?_, hw, horb⟩
    obtain ⟨u₁, u₂, u₃, ht, cB, cA, hcB, hcA, rfl⟩ := (normalEquiv_iff (by omega) hv hw).mp horb
    have hu1 : u₁ ≠ 0 := by intro h0; apply ht.2.2.2.1; simp [det2, h0]
    have hu2 : u₂ ≠ 0 := by intro h0; apply ht.2.2.2.1; simp [det2, h0]
    have hu3 : u₃ ≠ 0 := by intro h0; apply ht.2.2.2.2.1; simp [det2, h0]
    obtain ⟨r₁, hr₁, s₁, hs₁, hu1_eq⟩ := hR0_cover u₁ hu1 ht.1
    obtain ⟨r₂, hr₂, s₂, hs₂, hu2_eq⟩ := hR0_cover u₂ hu2 ht.2.1
    obtain ⟨r₃, hr₃, s₃, hs₃, hu3_eq⟩ := hR0_cover u₃ hu3 ht.2.2.1
    have hr12 : r₁ ≠ r₂ := by
      intro h; apply ht.2.2.2.1; rw [hu1_eq, hu2_eq, h, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
    have hr23 : r₂ ≠ r₃ := by
      intro h; apply ht.2.2.2.2.1; rw [hu2_eq, hu3_eq, h, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
    have hr31 : r₃ ≠ r₁ := by
      intro h; apply ht.2.2.2.2.2.1; rw [hu3_eq, hu1_eq, h, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
    have ht_mem : (r₁, r₂, r₃) ∈ T := by
      simp [T, hr₁, hr₂, hr₃, hr12, hr23, hr31]
    have hMB_scale : rawMat u₁ u₂ u₃ = (s₁ * s₂ * s₃) • rawMat r₁ r₂ r₃ := by
      rw [hu1_eq, hu2_eq, hu3_eq, rawMat_scale]
    have hMY_scale : rawMat (evalPair v u₁) (evalPair v u₂) (evalPair v u₃) =
        ((s₁ * s₂ * s₃) ^ d) • rawMat (evalPair v r₁) (evalPair v r₂) (evalPair v r₃) := by
      rw [hu1_eq, hu2_eq, hu3_eq, evalPair_scale hv.1, evalPair_scale hv.1, evalPair_scale hv.1,
        rawMat_scale, mul_pow, mul_pow]
    have hex : ∃ cB' cA' : ℂ,
        cB' ^ 2 * (rawMat r₁ r₂ r₃).det = 1 ∧
        cA' ^ 2 * (rawMat (evalPair v r₁) (evalPair v r₂) (evalPair v r₃)).det = 1 := by
      refine ⟨cB * (s₁ * s₂ * s₃), cA * (s₁ * s₂ * s₃) ^ d, ?_, ?_⟩
      · rw [hMB_scale, det_smul_mat] at hcB; linear_combination hcB
      · rw [hMY_scale, det_smul_mat] at hcA; linear_combination hcA
    let cB' := Classical.choose hex
    let cA' := Classical.choose (Classical.choose_spec hex)
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have hpick : pickPair (r₁, r₂, r₃) =
        change (cA' • Matrix.adjugate (rawMat (evalPair v r₁) (evalPair v r₂) (evalPair v r₃)))
               (cB' • rawMat r₁ r₂ r₃) v := by
      simp only [pickPair, dif_pos hex, cB', cA']
    have hB_sq : (cB * (s₁ * s₂ * s₃)) ^ 2 = cB' ^ 2 := by
      have h1 : (cB * (s₁ * s₂ * s₃)) ^ 2 * (rawMat r₁ r₂ r₃).det = 1 := by
        rw [hMB_scale, det_smul_mat] at hcB; linear_combination hcB
      have hdet_ne : (rawMat r₁ r₂ r₃).det ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
      exact mul_right_cancel₀ hdet_ne (h1.trans hspec.1.symm)
    have hA_sq : (cA * (s₁ * s₂ * s₃) ^ d) ^ 2 = cA' ^ 2 := by
      have h1 : (cA * (s₁ * s₂ * s₃) ^ d) ^ 2 *
          (rawMat (evalPair v r₁) (evalPair v r₂) (evalPair v r₃)).det = 1 := by
        rw [hMY_scale, det_smul_mat] at hcA; linear_combination hcA
      have hdet_ne : (rawMat (evalPair v r₁) (evalPair v r₂) (evalPair v r₃)).det ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
      exact mul_right_cancel₀ hdet_ne (h1.trans hspec.2.symm)
    have hB_pm : cB * (s₁ * s₂ * s₃) = cB' ∨ cB * (s₁ * s₂ * s₃) = -cB' := sq_eq_sq_iff_eq_or_eq_neg.mp hB_sq
    have hA_pm : cA * (s₁ * s₂ * s₃) ^ d = cA' ∨ cA * (s₁ * s₂ * s₃) ^ d = -cA' := sq_eq_sq_iff_eq_or_eq_neg.mp hA_sq
    have hmatB : cB • rawMat u₁ u₂ u₃ = (cB * (s₁ * s₂ * s₃)) • rawMat r₁ r₂ r₃ := by
      rw [hMB_scale, smul_smul]
    have hmatA : cA • Matrix.adjugate (rawMat (evalPair v u₁) (evalPair v u₂) (evalPair v u₃)) =
        (cA * (s₁ * s₂ * s₃) ^ d) • Matrix.adjugate (rawMat (evalPair v r₁) (evalPair v r₂) (evalPair v r₃)) := by
      rw [hMY_scale, adjugate_smul_fin2, smul_smul]
    rw [Finset.mem_biUnion]
    refine ⟨(r₁, r₂, r₃), ht_mem, ?_⟩
    rw [hmatA, hmatB, Finset.mem_insert, Finset.mem_singleton, hpick]
    rcases hA_pm with hA1 | hA1 <;> rcases hB_pm with hB1 | hB1
    · left; rw [hA1, hB1]
    · rw [hA1, hB1, neg_smul, change_neg_right hv.1]
      rcases neg_one_pow_eq_or ℂ d with hpow | hpow
      · left; funext i; simp [hpow]
      · right; funext i; simp [hpow, negPair]
    · right; rw [hA1, hB1, neg_smul, change_neg_left]
    · rw [hA1, hB1, neg_smul, neg_smul, change_neg_left, change_neg_right hv.1]
      rcases neg_one_pow_eq_or ℂ d with hpow | hpow
      · right; funext i; simp [hpow, negPair]
      · left; funext i; simp [hpow]
  · intro hw; exact (Finset.mem_filter.mp hw).2

/-! Module 6: Ramification counting and coprime exhaustiveness (d ≥ 2) -/

lemma exists_aeval_ne_zero {m : ℕ} {h : MvPolynomial I ℂ}
    (hh : h.IsHomogeneous m) (hne : h ≠ 0) :
    ∃ u : I → ℂ, u ≠ 0 ∧ aeval u h ≠ 0 := by
  have hdh : dehomog h ≠ 0 := mt (dehomog_eq_zero_iff hh).mp hne
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (dehomog h).roots.toFinset
  refine ⟨![t, 1], by intro h0; have := congrFun h0 1; simp at this, ?_⟩
  rw [← eval_dehomog]
  intro h0
  exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdh).mpr h0))

lemma poly_rootMultiplicity_wronskian {d : ℕ} (hd : 2 ≤ d) {v : Pair}
    (hv : IsHomog d v) (hc : CoprimePair v) (r : ℂ) :
    let P := dehomog (v 0)
    let Q := dehomog (v 1)
    let w := dehomog (wronskian v)
    let H := Polynomial.C (Q.eval r) * P - Polynomial.C (P.eval r) * Q
    H ≠ 0 ∧ H.natDegree ≤ d ∧ 1 ≤ H.rootMultiplicity r ∧
    w.rootMultiplicity r = H.rootMultiplicity r - 1 := by
  intro P Q w H
  have hWne : wronskian v ≠ 0 := wronskian_ne_zero_of_coprime (by omega) hv hc
  have hw_ne : w ≠ 0 := mt (dehomog_eq_zero_iff (wronskian_isHomogeneous hv (by omega))).mp hWne
  have hPQr : P.eval r ≠ 0 ∨ Q.eval r ≠ 0 := by
    by_contra h
    push_neg at h
    apply hc ![r, 1] (by intro h0; have := congrFun h0 1; simp at this)
    exact evalPair_eq_zero_iff.mpr ⟨by rw [← eval_dehomog]; exact h.1,
      by rw [← eval_dehomog]; exact h.2⟩
  have hHne : H ≠ 0 := by
    intro h0
    have hlin := lin_indep_of_coprime (by omega) hv hc (a := Q.eval r) (b := -P.eval r)
      (by rcases hPQr with hp | hq
          · exact Or.inr (neg_ne_zero.mpr hp)
          · exact Or.inl hq)
    apply hlin
    apply eq_of_dehomog_eq (((hv 0).C_mul _).add ((hv 1).C_mul _)) (isHomogeneous_zero I ℂ d)
    simp only [map_add, map_mul, dehomog_C, map_neg, map_zero]
    simpa [H, P, Q, sub_eq_add_neg] using h0
  have hHdeg : H.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (dehomog_natDegree_le (hv 0))
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (dehomog_natDegree_le (hv 1))
  have hHr0 : H.eval r = 0 := by
    simp only [H, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring
  have he_pos : 1 ≤ H.rootMultiplicity r := by
    rw [← (Polynomial.le_rootMultiplicity_iff hHne).symm, pow_one]
    exact Polynomial.dvd_iff_isRoot.mpr hHr0
  refine ⟨hHne, hHdeg, he_pos, ?_⟩
  let e := H.rootMultiplicity r
  obtain ⟨K, hK⟩ := Polynomial.pow_rootMultiplicity_dvd H r
  have hKr : K.eval r ≠ 0 := by
    intro h0
    obtain ⟨K', hK'⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have hdvd : (Polynomial.X - Polynomial.C r) ^ (e + 1) ∣ H := by
      refine ⟨K', ?_⟩
      rw [hK, hK', pow_succ]; ring
    have hle := ((Polynomial.le_rootMultiplicity_iff hHne).symm).mp hdvd
    omega
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_eq : w = Polynomial.C (d : ℂ) * (P.derivative * Q - P * Q.derivative) :=
    dehomog_wronskian hv
  obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hH_eq : H = (Polynomial.X - Polynomial.C r) ^ (e' + 1) * K := by rw [← he']; exact hK
  have hH_deriv : H.derivative =
      Polynomial.C ((e' + 1 : ℕ) : ℂ) * (Polynomial.X - Polynomial.C r) ^ e' * K +
      (Polynomial.X - Polynomial.C r) ^ (e' + 1) * K.derivative := by
    rw [hH_eq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Nat.add_sub_cancel]
  have haux : ∀ (c : ℂ) (L : Polynomial ℂ), c ≠ 0 → L.eval r ≠ 0 →
      Polynomial.C c * w = (Polynomial.X - Polynomial.C r) ^ e' * L →
      w.rootMultiplicity r = e' := by
    intro c L hc0 hLr hEq
    have hw_fac : w = (Polynomial.X - Polynomial.C r) ^ e' * (Polynomial.C c⁻¹ * L) := by
      have h1 := congrArg (Polynomial.C c⁻¹ * ·) hEq
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul] at h1
      rw [h1]; ring
    apply le_antisymm
    · by_contra hgt
      push_neg at hgt
      have hdvd : (Polynomial.X - Polynomial.C r) ^ (e' + 1) ∣ w :=
        ((Polynomial.le_rootMultiplicity_iff hw_ne).symm).mpr hgt
      obtain ⟨M, hM⟩ := hdvd
      rw [hw_fac, pow_succ] at hM
      have hpow_ne : (Polynomial.X - Polynomial.C r) ^ e' ≠ 0 :=
        pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r)
      have hcancel : Polynomial.C c⁻¹ * L = (Polynomial.X - Polynomial.C r) * M :=
        mul_left_cancel₀ hpow_ne (by linear_combination hM)
      have hev := congrArg (Polynomial.eval r) hcancel
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, sub_self, zero_mul] at hev
      exact mul_ne_zero (inv_ne_zero hc0) hLr hev
    · exact ((Polynomial.le_rootMultiplicity_iff hw_ne).symm).mp ⟨Polynomial.C c⁻¹ * L, hw_fac⟩
  have hres : e - 1 = e' := by omega
  rw [hres]
  rcases hPQr with hPr | hQr
  · have hid : Polynomial.C (P.eval r) * (P.derivative * Q - P * Q.derivative) =
        P * H.derivative - P.derivative * H := by
      simp only [H, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add]
      ring
    let L := Polynomial.C ((e' + 1 : ℕ) : ℂ) * P * K +
      (Polynomial.X - Polynomial.C r) * (P * K.derivative - P.derivative * K)
    have hEq : Polynomial.C (P.eval r / (d : ℂ)) * w = (Polynomial.X - Polynomial.C r) ^ e' * L := by
      rw [hw_eq, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hd0, hid, hH_deriv, hH_eq]
      simp only [L, pow_succ]
      ring
    have hLr : L.eval r ≠ 0 := by
      simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, add_zero]
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero e')) hPr) hKr
    exact haux (P.eval r / (d : ℂ)) L (div_ne_zero hPr hd0) hLr hEq
  · have hid : Polynomial.C (Q.eval r) * (P.derivative * Q - P * Q.derivative) =
        H.derivative * Q - H * Q.derivative := by
      simp only [H, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add]
      ring
    let L := Polynomial.C ((e' + 1 : ℕ) : ℂ) * K * Q +
      (Polynomial.X - Polynomial.C r) * (K.derivative * Q - K * Q.derivative)
    have hEq : Polynomial.C (Q.eval r / (d : ℂ)) * w = (Polynomial.X - Polynomial.C r) ^ e' * L := by
      rw [hw_eq, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hd0, hid, hH_deriv, hH_eq]
      simp only [L, pow_succ]
      ring
    have hLr : L.eval r ≠ 0 := by
      simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, add_zero]
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero e')) hKr) hQr
    exact haux (Q.eval r / (d : ℂ)) L (div_ne_zero hQr hd0) hLr hEq

lemma sum_rootMultiplicity_le_natDegree (H : Polynomial ℂ) (hH : H ≠ 0) (S : Finset ℂ) :
    ∑ r ∈ S, H.rootMultiplicity r ≤ H.natDegree := by
  classical
  calc ∑ r ∈ S, H.rootMultiplicity r
      = ∑ r ∈ S, H.roots.count r := by
        apply Finset.sum_congr rfl; intro r _; exact (Polynomial.count_roots H).symm
    _ ≤ ∑ r ∈ S ∪ H.roots.toFinset, H.roots.count r :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ r ∈ H.roots.toFinset, H.roots.count r := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro r _ hr
        exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hr)
    _ = H.roots.card := Multiset.toFinset_sum_count_eq H.roots
    _ ≤ H.natDegree := Polynomial.card_roots' H

lemma coprime_orbit_classification {d : ℕ} (hd : 2 ≤ d) {v : Pair}
    (hv : IsHomog d v) (hc : CoprimePair v) :
    (∃ c : ℂ, c ≠ 0 ∧ monomialForm d c ∈ orbit v) ∨
    (∃ w : Pair, IsNormalForm d w ∧ w ∈ orbit v) := by
  classical
  have hWhom : (wronskian v).IsHomogeneous (2 * d - 2) := wronskian_isHomogeneous hv (by omega)
  have hWne : wronskian v ≠ 0 := wronskian_ne_zero_of_coprime (by omega) hv hc
  obtain ⟨u₀, hu₀, hWu₀⟩ := exists_aeval_ne_zero hWhom hWne
  obtain ⟨B₀, hB₀det, hB₀e0⟩ := sl2_e0_to_vec hu₀
  let v' := change 1 B₀ v
  have hv'_orb : v' ∈ orbit v := ⟨1, B₀, Matrix.det_one, hB₀det, rfl⟩
  have hv' : IsHomog d v' := isHomog_change hv 1 B₀
  have hc' : CoprimePair v' := coprime_change hc Matrix.det_one hB₀det
  have hWv'10 : aeval (![1, 0] : I → ℂ) (wronskian v') ≠ 0 := by
    rw [wronskian_change, Matrix.det_one, hB₀det, mul_one, map_one, one_mul, aeval_linSubst, hB₀e0]
    exact hWu₀
  let P := dehomog (v' 0)
  let Q := dehomog (v' 1)
  let w := dehomog (wronskian v')
  have hWhom' : (wronskian v').IsHomogeneous (2 * d - 2) := wronskian_isHomogeneous hv' (by omega)
  have hw_deg : w.natDegree = 2 * d - 2 := by
    have hcoeff : w.coeff (2 * d - 2) = aeval (![1, 0] : I → ℂ) (wronskian v') := (eval_homog_e0 hWhom').symm
    exact le_antisymm (dehomog_natDegree_le hWhom')
      (Polynomial.le_natDegree_of_ne_zero (hcoeff.symm ▸ hWv'10))
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hw_deg; omega
  let R : Finset ℂ := w.roots.toFinset
  have hsum_R : ∑ r ∈ R, w.rootMultiplicity r = 2 * d - 2 := by
    have h1 : ∑ r ∈ R, w.rootMultiplicity r = w.roots.card := by
      calc ∑ r ∈ R, w.rootMultiplicity r
          = ∑ r ∈ R, w.roots.count r := by
            apply Finset.sum_congr rfl; intro r _; exact (Polynomial.count_roots w).symm
        _ = w.roots.card := Multiset.toFinset_sum_count_eq w.roots
    rw [h1, ← hw_deg]
    exact IsAlgClosed.card_roots_eq_natDegree
  let y : ℂ → (I → ℂ) := fun r => evalPair v' ![r, 1]
  have hy_eval : ∀ r : ℂ, y r 0 = P.eval r ∧ y r 1 = Q.eval r := fun r =>
    ⟨(eval_dehomog (v' 0) r).symm, (eval_dehomog (v' 1) r).symm⟩
  have hy_ne : ∀ r : ℂ, y r ≠ 0 := fun r =>
    hc' ![r, 1] (by intro h0; have := congrFun h0 1; simp at this)
  by_cases h3 : ∃ r₁ ∈ R, ∃ r₂ ∈ R, ∃ r₃ ∈ R,
      det2 (y r₁) (y r₂) ≠ 0 ∧ det2 (y r₂) (y r₃) ≠ 0 ∧ det2 (y r₃) (y r₁) ≠ 0
  · right
    obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h12, h23, h31⟩ := h3
    have hne12 : r₁ ≠ r₂ := by rintro rfl; exact h12 (det2_self _)
    have hne23 : r₂ ≠ r₃ := by rintro rfl; exact h23 (det2_self _)
    have hne31 : r₃ ≠ r₁ := by rintro rfl; exact h31 (det2_self _)
    have hWroot : ∀ r ∈ R, aeval ![r, 1] (wronskian v') = 0 := by
      intro r hr
      rw [← eval_dehomog]
      exact (Polynomial.mem_roots hw_ne).mp (Multiset.mem_toFinset.mp hr)
    have hram : IsRamTriple v' ![r₁, 1] ![r₂, 1] ![r₃, 1] := by
      refine ⟨hWroot r₁ hr₁, hWroot r₂ hr₂, hWroot r₃ hr₃, ?_, ?_, ?_, h12, h23, h31⟩
      · simp [det2, sub_ne_zero, hne12]
      · simp [det2, sub_ne_zero, hne23]
      · simp [det2, sub_ne_zero, hne31]
    have hdetB_ne : (rawMat ![r₁, 1] ![r₂, 1] ![r₃, 1]).det ≠ 0 := by
      rw [rawMat_det]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · rw [det2_swap]; exact neg_ne_zero.mpr hram.2.2.2.2.1
      · rw [det2_swap]; exact neg_ne_zero.mpr hram.2.2.2.2.2.1
      · exact hram.2.2.2.1
    have hdetA_ne : (rawMat (y r₁) (y r₂) (y r₃)).det ≠ 0 := by
      rw [rawMat_det]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) h12
      · rw [det2_swap]; exact neg_ne_zero.mpr h23
      · rw [det2_swap]; exact neg_ne_zero.mpr h31
    obtain ⟨cB, hcB⟩ := exists_sq_eq (rawMat ![r₁, 1] ![r₂, 1] ![r₃, 1]).det⁻¹
    obtain ⟨cA, hcA⟩ := exists_sq_eq (rawMat (y r₁) (y r₂) (y r₃)).det⁻¹
    have hcB' : cB ^ 2 * (rawMat ![r₁, 1] ![r₂, 1] ![r₃, 1]).det = 1 := by
      rw [hcB, inv_mul_cancel₀ hdetB_ne]
    have hcA' : cA ^ 2 * (rawMat (y r₁) (y r₂) (y r₃)).det = 1 := by
      rw [hcA, inv_mul_cancel₀ hdetA_ne]
    let w' := change
      (cA • Matrix.adjugate (rawMat (y r₁) (y r₂) (y r₃)))
      (cB • rawMat ![r₁, 1] ![r₂, 1] ![r₃, 1]) v'
    have hw'_nf : IsNormalForm d w' := isNormalForm_of_ramTriple hd hv' hc' hram hcB' hcA'
    have hw'_orb' : w' ∈ orbit v' :=
      ⟨_, _, by simp [det_smul_mat, adjugate_det_fin2, hcA'], by simp [det_smul_mat, hcB'], rfl⟩
    exact ⟨w', hw'_nf, trans_orbit hv'_orb hw'_orb'⟩
  · left
    -- Helper: fiber sum bound for any r0 ∈ R
    have hfiber : ∀ r₀ ∈ R,
        let F := R.filter (fun r => det2 (y r₀) (y r) = 0)
        let H₀ := Polynomial.C (Q.eval r₀) * P - Polynomial.C (P.eval r₀) * Q
        r₀ ∈ F ∧ H₀ ≠ 0 ∧ H₀.natDegree ≤ d ∧
        (∑ r ∈ F, w.rootMultiplicity r) + F.card ≤ d ∧
        (∀ r ∈ F, w.rootMultiplicity r + 1 = H₀.rootMultiplicity r) := by
      intro r₀ hr₀ F H₀
      have hr₀_mem : r₀ ∈ F := by simp [F, hr₀, det2_self]
      obtain ⟨hH₀ne, hH₀deg, _, _⟩ := poly_rootMultiplicity_wronskian hd hv' hc' r₀
      have hmult : ∀ r ∈ F, w.rootMultiplicity r + 1 = H₀.rootMultiplicity r := by
        intro r hr
        have hrR : r ∈ R := (Finset.mem_filter.mp hr).1
        have hdet0 : det2 (y r₀) (y r) = 0 := (Finset.mem_filter.mp hr).2
        obtain ⟨hHrne, _, hepos, hweq⟩ := poly_rootMultiplicity_wronskian hd hv' hc' r
        let Hr := Polynomial.C (Q.eval r) * P - Polynomial.C (P.eval r) * Q
        have hprop : ∃ c : ℂ, c ≠ 0 ∧ H₀ = Polynomial.C c * Hr := by
          have hyr_ne : P.eval r ≠ 0 ∨ Q.eval r ≠ 0 := by
            by_contra h; push_neg at h; apply hy_ne r
            funext i; fin_cases i <;> [exact (hy_eval r).1.trans h.1; exact (hy_eval r).2.trans h.2]
          have hdet_eq : P.eval r₀ * Q.eval r = Q.eval r₀ * P.eval r := by
            have := hdet0
            simp only [det2, (hy_eval r₀).1, (hy_eval r₀).2, (hy_eval r).1, (hy_eval r).2] at this
            linear_combination this
          rcases hyr_ne with hPr | hQr
          · have hP0 : P.eval r₀ ≠ 0 := by
              intro h0
              have hQ0 : Q.eval r₀ = 0 := by
                have h1 : Q.eval r₀ * P.eval r = 0 := by linear_combination -hdet_eq + h0 * Q.eval r
                exact (mul_eq_zero.mp h1).resolve_right hPr
              apply hy_ne r₀
              funext i; fin_cases i <;> [exact (hy_eval r₀).1.trans h0; exact (hy_eval r₀).2.trans hQ0]
            refine ⟨P.eval r₀ / P.eval r, div_ne_zero hP0 hPr, ?_⟩
            have hQ0 : Q.eval r₀ = (P.eval r₀ / P.eval r) * Q.eval r := by
              field_simp [hPr]; linear_combination -hdet_eq
            simp only [H₀, Hr, hQ0, mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hPr]
          · have hQ0 : Q.eval r₀ ≠ 0 := by
              intro h0
              have hP0 : P.eval r₀ = 0 := by
                have h1 : P.eval r₀ * Q.eval r = 0 := by linear_combination hdet_eq + h0 * P.eval r
                exact (mul_eq_zero.mp h1).resolve_right hQr
              apply hy_ne r₀
              funext i; fin_cases i <;> [exact (hy_eval r₀).1.trans hP0; exact (hy_eval r₀).2.trans h0]
            refine ⟨Q.eval r₀ / Q.eval r, div_ne_zero hQ0 hQr, ?_⟩
            have hP0 : P.eval r₀ = (Q.eval r₀ / Q.eval r) * P.eval r := by
              field_simp [hQr]; linear_combination hdet_eq
            simp only [H₀, Hr, hP0, mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hQr]
        obtain ⟨c, hc0, hEq⟩ := hprop
        have hrm_eq : H₀.rootMultiplicity r = Hr.rootMultiplicity r := by
          rw [hEq, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) hHrne),
            Polynomial.rootMultiplicity_C, zero_add]
        rw [hrm_eq, hweq, Nat.sub_add_cancel hepos]
      have hsum_le : (∑ r ∈ F, w.rootMultiplicity r) + F.card ≤ d := by
        calc (∑ r ∈ F, w.rootMultiplicity r) + F.card
            = ∑ r ∈ F, (w.rootMultiplicity r + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ = ∑ r ∈ F, H₀.rootMultiplicity r := Finset.sum_congr rfl hmult
          _ ≤ H₀.natDegree := sum_rootMultiplicity_le_natDegree H₀ hH₀ne F
          _ ≤ d := hH₀deg
      exact ⟨hr₀_mem, hH₀ne, hH₀deg, hsum_le, hmult⟩
    have hR_nonempty : R.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hsum_R
      omega
    obtain ⟨r₁, hr₁⟩ := hR_nonempty
    let F₁ := R.filter (fun r => det2 (y r₁) (y r) = 0)
    let H₁ := Polynomial.C (Q.eval r₁) * P - Polynomial.C (P.eval r₁) * Q
    obtain ⟨hr₁F₁, hH₁ne, hH₁deg, hsum₁, hmult₁⟩ := hfiber r₁ hr₁
    change r₁ ∈ F₁ at hr₁F₁
    change (∑ r ∈ F₁, w.rootMultiplicity r) + F₁.card ≤ d at hsum₁
    change ∀ r ∈ F₁, w.rootMultiplicity r + 1 = H₁.rootMultiplicity r at hmult₁
    have hF₁_card_pos : 1 ≤ F₁.card := Finset.card_pos.mpr ⟨r₁, hr₁F₁⟩
    have hR_diff_nonempty : (R \ F₁).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      have hF₁_eq : F₁ = R := Finset.Subset.antisymm (Finset.filter_subset _ _) h
      rw [hF₁_eq] at hsum₁ hF₁_card_pos
      rw [hsum_R] at hsum₁
      omega
    obtain ⟨r₂, hr₂s⟩ := hR_diff_nonempty
    have hr₂ : r₂ ∈ R := (Finset.mem_sdiff.mp hr₂s).1
    have h12_ne : det2 (y r₁) (y r₂) ≠ 0 := by
      intro h0
      exact (Finset.mem_sdiff.mp hr₂s).2 (Finset.mem_filter.mpr ⟨hr₂, h0⟩)
    let F₂ := R.filter (fun r => det2 (y r₂) (y r) = 0)
    let H₂ := Polynomial.C (Q.eval r₂) * P - Polynomial.C (P.eval r₂) * Q
    obtain ⟨hr₂F₂, hH₂ne, hH₂deg, hsum₂, hmult₂⟩ := hfiber r₂ hr₂
    change r₂ ∈ F₂ at hr₂F₂
    change (∑ r ∈ F₂, w.rootMultiplicity r) + F₂.card ≤ d at hsum₂
    change ∀ r ∈ F₂, w.rootMultiplicity r + 1 = H₂.rootMultiplicity r at hmult₂
    have hF₂_card_pos : 1 ≤ F₂.card := Finset.card_pos.mpr ⟨r₂, hr₂F₂⟩
    have hdisj : Disjoint F₁ F₂ := by
      rw [Finset.disjoint_left]
      intro r hrF₁ hrF₂
      have hd1 : det2 (y r₁) (y r) = 0 := (Finset.mem_filter.mp hrF₁).2
      have hd2 : det2 (y r₂) (y r) = 0 := (Finset.mem_filter.mp hrF₂).2
      apply h12_ne
      have hyr_ne : y r 0 ≠ 0 ∨ y r 1 ≠ 0 := by
        by_contra h; push_neg at h; apply hy_ne r
        funext i; fin_cases i <;> [exact h.1; exact h.2]
      rcases hyr_ne with h0 | h1
      · have hEq : y r 0 * det2 (y r₁) (y r₂) = y r₂ 0 * det2 (y r₁) (y r) - y r₁ 0 * det2 (y r₂) (y r) := by
          simp [det2]; ring
        rw [hd1, hd2, mul_zero, mul_zero, sub_self] at hEq
        exact (mul_eq_zero.mp hEq).resolve_left h0
      · have hEq : y r 1 * det2 (y r₁) (y r₂) = y r₂ 1 * det2 (y r₁) (y r) - y r₁ 1 * det2 (y r₂) (y r) := by
          simp [det2]; ring
        rw [hd1, hd2, mul_zero, mul_zero, sub_self] at hEq
        exact (mul_eq_zero.mp hEq).resolve_left h1
    have hcover : R = F₁ ∪ F₂ := by
      apply Finset.Subset.antisymm
      · intro r hr
        rw [Finset.mem_union]
        by_contra hnot
        push_neg at hnot
        have h1r : det2 (y r₁) (y r) ≠ 0 := fun h0 => hnot.1 (Finset.mem_filter.mpr ⟨hr, h0⟩)
        have h2r : det2 (y r₂) (y r) ≠ 0 := fun h0 => hnot.2 (Finset.mem_filter.mpr ⟨hr, h0⟩)
        have hr1 : det2 (y r) (y r₁) ≠ 0 := by rw [det2_swap]; exact neg_ne_zero.mpr h1r
        exact h3 ⟨r₁, hr₁, r₂, hr₂, r, hr, h12_ne, h2r, hr1⟩
      · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_split : (∑ r ∈ F₁, w.rootMultiplicity r) + (∑ r ∈ F₂, w.rootMultiplicity r) = 2 * d - 2 := by
      rw [← Finset.sum_union hdisj, ← hcover, hsum_R]
    have hF₁_card : F₁.card = 1 := by omega
    have hF₂_card : F₂.card = 1 := by omega
    have hF₁_eq : F₁ = {r₁} := (Finset.card_eq_one.mp hF₁_card).elim fun a ha => by
      have : r₁ = a := Finset.mem_singleton.mp (ha ▸ hr₁F₁)
      rw [ha, this]
    have hF₂_eq : F₂ = {r₂} := (Finset.card_eq_one.mp hF₂_card).elim fun a ha => by
      have : r₂ = a := Finset.mem_singleton.mp (ha ▸ hr₂F₂)
      rw [ha, this]
    have hw1 : w.rootMultiplicity r₁ = d - 1 := by
      rw [hF₁_eq, Finset.sum_singleton, Finset.card_singleton] at hsum₁
      rw [hF₁_eq, Finset.sum_singleton] at hsum_split
      rw [hF₂_eq, Finset.sum_singleton, Finset.card_singleton] at hsum₂
      rw [hF₂_eq, Finset.sum_singleton] at hsum_split
      omega
    have hw2 : w.rootMultiplicity r₂ = d - 1 := by
      rw [hF₁_eq, Finset.sum_singleton, Finset.card_singleton] at hsum₁
      rw [hF₁_eq, Finset.sum_singleton] at hsum_split
      rw [hF₂_eq, Finset.sum_singleton, Finset.card_singleton] at hsum₂
      rw [hF₂_eq, Finset.sum_singleton] at hsum_split
      omega
    have hrm1 : H₁.rootMultiplicity r₁ = d := by
      have := hmult₁ r₁ hr₁F₁; omega
    have hrm2 : H₂.rootMultiplicity r₂ = d := by
      have := hmult₂ r₂ hr₂F₂; omega
    -- Deduce H_i = C c_i * (X - C r_i)^d
    have hpow_form : ∀ (H : Polynomial ℂ) (r : ℂ), H ≠ 0 → H.natDegree ≤ d →
        H.rootMultiplicity r = d → ∃ c : ℂ, c ≠ 0 ∧ H = Polynomial.C c * (Polynomial.X - Polynomial.C r) ^ d := by
      intro H r hHne hHdeg hrm
      obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd H r
      rw [hrm] at hq
      have hqne : q ≠ 0 := by intro h0; apply hHne; rw [hq, h0, mul_zero]
      have hmon : ((Polynomial.X - Polynomial.C r) ^ d).Monic := (Polynomial.monic_X_sub_C r).pow d
      have hdeg_mul : H.natDegree = d + q.natDegree := by
        rw [hq, hmon.natDegree_mul' hqne, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hqdeg : q.natDegree = 0 := by omega
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
      have hqc : q.coeff 0 ≠ 0 := by intro h0; apply hqne; rw [hqC, h0, map_zero]
      exact ⟨q.coeff 0, hqc, by
        calc H = (Polynomial.X - Polynomial.C r) ^ d * q := hq
          _ = (Polynomial.X - Polynomial.C r) ^ d * Polynomial.C (q.coeff 0) := congrArg _ hqC
          _ = Polynomial.C (q.coeff 0) * (Polynomial.X - Polynomial.C r) ^ d := mul_comm _ _⟩
    obtain ⟨c₁, hc₁, hH₁_eq⟩ := hpow_form H₁ r₁ hH₁ne hH₁deg hrm1
    obtain ⟨c₂, hc₂, hH₂_eq⟩ := hpow_form H₂ r₂ hH₂ne hH₂deg hrm2
    have hlin1 : C (Q.eval r₁) * v' 0 - C (P.eval r₁) * v' 1 = C c₁ * (x0 - C r₁ * x1) ^ d := by
      apply eq_of_dehomog_eq
      · exact ((hv' 0).C_mul _).sub ((hv' 1).C_mul _)
      · apply IsHomogeneous.C_mul
        simpa [x0, x1] using ((isHomogeneous_X ℂ (0 : I)).sub ((isHomogeneous_X ℂ (1 : I)).C_mul r₁)).pow d
      · simp only [map_sub, map_mul, map_pow, dehomog_C, dehomog_x0, dehomog_x1, mul_one]
        exact hH₁_eq
    have hlin2 : C (Q.eval r₂) * v' 0 - C (P.eval r₂) * v' 1 = C c₂ * (x0 - C r₂ * x1) ^ d := by
      apply eq_of_dehomog_eq
      · exact ((hv' 0).C_mul _).sub ((hv' 1).C_mul _)
      · apply IsHomogeneous.C_mul
        simpa [x0, x1] using ((isHomogeneous_X ℂ (0 : I)).sub ((isHomogeneous_X ℂ (1 : I)).C_mul r₂)).pow d
      · simp only [map_sub, map_mul, map_pow, dehomog_C, dehomog_x0, dehomog_x1, mul_one]
        exact hH₂_eq
    have hr12_ne : r₁ ≠ r₂ := by rintro rfl; exact h12_ne (det2_self _)
    have hA₀det : (!![Q.eval r₁, -P.eval r₁; Q.eval r₂, -P.eval r₂] : Mat).det = det2 (y r₁) (y r₂) := by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const, det2,
        (hy_eval r₁).1, (hy_eval r₁).2, (hy_eval r₂).1, (hy_eval r₂).2]
      ring
    let A₀ : Mat := !![Q.eval r₁, -P.eval r₁; Q.eval r₂, -P.eval r₂]
    let B₁ : Mat := !![r₂, -r₁; 1, -1]
    have hB₁det : B₁.det = r₁ - r₂ := by
      simp only [B₁, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
      ring
    obtain ⟨tB, htB⟩ := exists_sq_eq (r₁ - r₂)⁻¹
    have htB_ne : tB ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at htB
      exact inv_ne_zero (sub_ne_zero.mpr hr12_ne) htB.symm
    let B : Mat := tB • B₁
    have hBdet : B.det = 1 := by
      rw [det_smul_mat, hB₁det, htB, inv_mul_cancel₀ (sub_ne_zero.mpr hr12_ne)]
    have hsub1 : aeval (fun k => ∑ l, C (B k l) * X l) (x0 - C r₁ * x1) = C (tB * (r₂ - r₁)) * x0 := by
      simp only [B, B₁, x0, x1, map_sub, map_mul, aeval_C, algebraMap_eq, aeval_X,
        Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const,
        map_neg, map_one, mul_one, mul_neg]
      ring
    have hsub2 : aeval (fun k => ∑ l, C (B k l) * X l) (x0 - C r₂ * x1) = C (tB * (r₂ - r₁)) * x1 := by
      simp only [B, B₁, x0, x1, map_sub, map_mul, aeval_C, algebraMap_eq, aeval_X,
        Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const,
        map_neg, map_one, mul_one, mul_neg]
      ring
    let α : ℂ := c₁ * (tB * (r₂ - r₁)) ^ d
    let β : ℂ := c₂ * (tB * (r₂ - r₁)) ^ d
    have hα : α ≠ 0 := mul_ne_zero hc₁ (pow_ne_zero d (mul_ne_zero htB_ne (sub_ne_zero.mpr hr12_ne.symm)))
    have hβ : β ≠ 0 := mul_ne_zero hc₂ (pow_ne_zero d (mul_ne_zero htB_ne (sub_ne_zero.mpr hr12_ne.symm)))
    let D : Mat := !![A₀.det⁻¹ * β, 0; 0, β⁻¹]
    let A : Mat := D * A₀
    have hAdet : A.det = 1 := by
      rw [Matrix.det_mul]
      have hDdet : D.det = A₀.det⁻¹ := by
        simp only [D, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const, mul_zero, sub_zero]
        rw [mul_assoc, mul_inv_cancel₀ hβ, mul_one]
      rw [hDdet, inv_mul_cancel₀ (hA₀det.symm ▸ h12_ne)]
    have hchgA0 : change A₀ B v' = mkPair (C α * x0 ^ d) (C β * x1 ^ d) := by
      apply pair_ext
      · rw [change, Fin.sum_univ_two]
        simp only [A₀, mkPair_zero, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
        have hlin1' : C (Q.eval r₁) * aeval (fun k => ∑ l, C (B k l) * X l) (v' 0) +
            C (-P.eval r₁) * aeval (fun k => ∑ l, C (B k l) * X l) (v' 1) =
            aeval (fun k => ∑ l, C (B k l) * X l) (C (Q.eval r₁) * v' 0 - C (P.eval r₁) * v' 1) := by
          simp [map_sub, map_mul, map_neg]; ring
        rw [hlin1', hlin1, map_mul, map_pow, aeval_C, algebraMap_eq, hsub1,
          mul_pow, ← mul_assoc, ← map_pow, ← map_mul]
      · rw [change, Fin.sum_univ_two]
        simp only [A₀, mkPair_one, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
        have hlin2' : C (Q.eval r₂) * aeval (fun k => ∑ l, C (B k l) * X l) (v' 0) +
            C (-P.eval r₂) * aeval (fun k => ∑ l, C (B k l) * X l) (v' 1) =
            aeval (fun k => ∑ l, C (B k l) * X l) (C (Q.eval r₂) * v' 0 - C (P.eval r₂) * v' 1) := by
          simp [map_sub, map_mul, map_neg]; ring
        rw [hlin2', hlin2, map_mul, map_pow, aeval_C, algebraMap_eq, hsub2,
          mul_pow, ← mul_assoc, ← map_pow, ← map_mul]
    have hchgA : change A B v' = monomialForm d (A₀.det⁻¹ * β * α) := by
      have h1 : change A B v' = change D 1 (change A₀ B v') :=
        ((change_mul D 1 A₀ B v').trans (by rw [Matrix.mul_one])).symm
      rw [h1, hchgA0]
      apply pair_ext
      · rw [change_one_right]
        simp only [D, monomialForm, mkPair_zero, mkPair_one, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.head_fin_const, map_zero, zero_mul, add_zero]
        rw [← mul_assoc, ← map_mul]
      · rw [change_one_right]
        simp only [D, monomialForm, mkPair_zero, mkPair_one, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.head_fin_const, map_zero, zero_mul, zero_add]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hβ, map_one, one_mul]
    refine ⟨A₀.det⁻¹ * β * α, mul_ne_zero (mul_ne_zero (inv_ne_zero (hA₀det.symm ▸ h12_ne)) hβ) hα, ?_⟩
    exact trans_orbit hv'_orb ⟨A, B, hAdet, hBdet, hchgA⟩

/-! Module 7: normalParam bijection, monomial equivalence, degrees 0, 1, 2, and main -/

lemma poly_X_sub_one_sq_dvd_iff (p : Polynomial ℂ) :
    (Polynomial.X - 1 : Polynomial ℂ) ^ 2 ∣ p ↔ p.eval 1 = 0 ∧ p.derivative.eval 1 = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    constructor
    · simp
    · rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_one, sub_zero, mul_one]
      simp
  · rintro ⟨h1, h1'⟩
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h1
    have hq1 : q.eval 1 = 0 := by
      have hdq := congrArg Polynomial.derivative hq
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul] at hdq
      have hev := congrArg (Polynomial.eval 1) hdq
      simp only [h1', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
      exact hev.symm
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq1
    refine ⟨r, ?_⟩
    rw [hq, hr]; simp only [map_one]; ring

lemma exists_normalForm {d : ℕ} (hd : 3 ≤ d) : ∃ v : Pair, IsNormalForm d v := by
  let v : Pair := mkPair (C (1 - (d : ℂ)) * x0 ^ d + C (d : ℂ) * x0 ^ (d - 1) * x1) (x1 ^ d)
  have hhd : IsHomog d v := by
    intro i; fin_cases i
    · have h1 : (C (1 - (d : ℂ)) * x0 ^ d).IsHomogeneous d :=
        IsHomogeneous.C_mul (by simpa [x0] using (isHomogeneous_X ℂ (0 : I)).pow d) _
      have h2 : (C (d : ℂ) * x0 ^ (d - 1) * x1).IsHomogeneous d := by
        have ha : (C (d : ℂ) * x0 ^ (d - 1)).IsHomogeneous (d - 1) :=
          IsHomogeneous.C_mul (by simpa [x0] using (isHomogeneous_X ℂ (0 : I)).pow (d - 1)) _
        have hb : x1.IsHomogeneous 1 := isHomogeneous_X ℂ (1 : I)
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ d)] using ha.mul hb
      exact h1.add h2
    · simpa [v, mkPair_one, x1] using (isHomogeneous_X ℂ (1 : I)).pow d
  have hcop : CoprimePair v := by
    intro u hu h0
    have h1 : (u 1) ^ d = 0 := by
      have := congrFun h0 1
      simpa [evalPair, v, mkPair_one, x1] using this
    have hu1 : u 1 = 0 := eq_zero_of_pow_eq_zero h1
    have h0' : (1 - (d : ℂ)) * (u 0) ^ d = 0 := by
      have := congrFun h0 0
      simpa [evalPair, v, mkPair_zero, x0, x1, hu1] using this
    have h1d : (1 : ℂ) - (d : ℂ) ≠ 0 := by
      intro h; have : (d : ℂ) = 1 := by linear_combination -h
      have : d = 1 := Nat.cast_injective (by simpa using this : (d : ℂ) = (1 : ℕ))
      omega
    have hu0 : u 0 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0').resolve_left h1d)
    apply hu; funext i; fin_cases i <;> assumption
  have hx0 : x0 ^ 2 ∣ v 0 := by
    refine ⟨C (1 - (d : ℂ)) * x0 ^ (d - 2) + C (d : ℂ) * x0 ^ (d - 3) * x1, ?_⟩
    simp only [v, mkPair_zero]
    have e1 : x0 ^ 2 * x0 ^ (d - 2) = x0 ^ d := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have e2 : x0 ^ 2 * x0 ^ (d - 3) = x0 ^ (d - 1) := by rw [← pow_add]; congr 1; omega
    calc C (1 - (d : ℂ)) * x0 ^ d + C (d : ℂ) * x0 ^ (d - 1) * x1
        = C (1 - (d : ℂ)) * (x0 ^ 2 * x0 ^ (d - 2)) + C (d : ℂ) * (x0 ^ 2 * x0 ^ (d - 3)) * x1 := by
          rw [e1, e2]
      _ = x0 ^ 2 * (C (1 - (d : ℂ)) * x0 ^ (d - 2) + C (d : ℂ) * x0 ^ (d - 3) * x1) := by ring
  have hx1 : x1 ^ 2 ∣ v 1 := by
    refine ⟨x1 ^ (d - 2), ?_⟩
    simp only [v, mkPair_one, ← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ d)]
  have hx01 : (x0 - x1) ^ 2 ∣ (v 0 - v 1) := by
    rw [x0_sub_x1_pow_dvd_iff ((hhd 0).sub (hhd 1)) (by omega), poly_X_sub_one_sq_dvd_iff]
    have hdh : dehomog (v 0 - v 1) =
        Polynomial.C (1 - (d : ℂ)) * Polynomial.X ^ d +
        Polynomial.C (d : ℂ) * Polynomial.X ^ (d - 1) - 1 := by
      simp [v, mkPair_zero, mkPair_one, map_sub, map_add, map_mul, map_pow, dehomog_C, dehomog_x0,
        dehomog_x1]
    rw [hdh]
    constructor
    · simp
    · rw [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_one,
        Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C_mul_X_pow]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, Polynomial.eval_zero, sub_zero]
      have hdm1 : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := (by simpa using (Nat.cast_sub (by omega : 1 ≤ d) : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - (1 : ℕ)))
      rw [hdm1]; ring
  exact ⟨v, hhd, hcop, hx0, hx1, hx01⟩

lemma dehomog_normalParam {d : ℕ} (hd : 3 ≤ d)
    (a : Fin (d - 3) → ℂ) (b : Fin (d - 1) → ℂ) :
    let a1 : ℂ := (∑ j : Fin (d - 1), ((j.1 + 2 : ℕ) : ℂ) * b j) -
                  (∑ j : Fin (d - 3), ((j.1 + 2 : ℕ) : ℂ) * a j)
    let a0 : ℂ := (∑ j : Fin (d - 1), (1 - ((j.1 + 2 : ℕ) : ℂ)) * b j) -
                  (∑ j : Fin (d - 3), (1 - ((j.1 + 2 : ℕ) : ℂ)) * a j)
    dehomog (normalParam d a b 0) =
      Polynomial.C a0 * Polynomial.X ^ d + Polynomial.C a1 * Polynomial.X ^ (d - 1) +
        ∑ j : Fin (d - 3), Polynomial.C (a j) * Polynomial.X ^ (d - (j.1 + 2)) ∧
    dehomog (normalParam d a b 1) =
      ∑ j : Fin (d - 1), Polynomial.C (b j) * Polynomial.X ^ (d - (j.1 + 2)) := by
  intro a1 a0
  constructor
  · simp [normalParam, mkPair_zero, map_add, map_mul, map_pow, map_sum, dehomog_C, dehomog_x0,
      dehomog_x1, a0, a1]
  · simp [normalParam, mkPair_one, map_sum, map_mul, map_pow, dehomog_C, dehomog_x0, dehomog_x1]

lemma isHomog_C_mul_x0_pow_x1_pow {d k : ℕ} (hk : k ≤ d) (c : ℂ) :
    (C c * x0 ^ (d - k) * x1 ^ k).IsHomogeneous d := by
  have h1 : (C c * x0 ^ (d - k)).IsHomogeneous (d - k) :=
    IsHomogeneous.C_mul (by simpa [x0] using (isHomogeneous_X ℂ (0 : I)).pow (d - k)) c
  have h2 : (x1 ^ k).IsHomogeneous k := by simpa [x1] using (isHomogeneous_X ℂ (1 : I)).pow k
  simpa [Nat.sub_add_cancel hk] using h1.mul h2

lemma normalParam_isHomog {d : ℕ} (hd : 3 ≤ d)
    (a : Fin (d - 3) → ℂ) (b : Fin (d - 1) → ℂ) :
    IsHomog d (normalParam d a b) := by
  intro i; rcases fin2_eq i with rfl | rfl
  · dsimp only [normalParam, mkPair_zero]
    refine ((IsHomogeneous.C_mul (by simpa [x0] using (isHomogeneous_X ℂ (0 : I)).pow d) _).add ?_).add ?_
    · simpa [pow_one] using isHomog_C_mul_x0_pow_x1_pow (by omega : 1 ≤ d)
        ((∑ j : Fin (d - 1), ((j.1 + 2 : ℕ) : ℂ) * b j) -
         (∑ j : Fin (d - 3), ((j.1 + 2 : ℕ) : ℂ) * a j))
    · exact IsHomogeneous.sum _ _ _ (fun j _ => isHomog_C_mul_x0_pow_x1_pow (by omega) (a j))
  · dsimp only [normalParam, mkPair_one]
    exact IsHomogeneous.sum _ _ _ (fun j _ => isHomog_C_mul_x0_pow_x1_pow (by omega) (b j))

lemma coeff_normal_sum {d m : ℕ} (f : Fin m → ℂ) (hm : m + 1 ≤ d) (k : ℕ) :
    (∑ j : Fin m, Polynomial.C (f j) * Polynomial.X ^ (d - (j.1 + 2))).coeff k =
      if h : d - k ≥ 2 ∧ d - k - 2 < m ∧ k ≤ d then f ⟨d - k - 2, h.2.1⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨d - k - 2, h.2.1⟩]
    · have heq : d - (d - k - 2 + 2) = k := by omega
      simp [heq]
    · intro j _ hj
      have hne : k ≠ d - (j.1 + 2) := by
        intro heq; apply hj; ext; dsimp; omega
      simp [hne]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · apply Finset.sum_eq_zero
    intro j _
    have hne : k ≠ d - (j.1 + 2) := by
      intro heq; apply h; exact ⟨by omega, by omega, by omega⟩
    simp [hne]

lemma normalParam_mem {d : ℕ} (hd : 3 ≤ d)
    (a : Fin (d - 3) → ℂ) (b : Fin (d - 1) → ℂ) :
    IsHomog d (normalParam d a b) ∧
    x0 ^ 2 ∣ normalParam d a b 0 ∧
    x1 ^ 2 ∣ normalParam d a b 1 ∧
    (x0 - x1) ^ 2 ∣ (normalParam d a b 0 - normalParam d a b 1) := by
  have hnorm_hom : IsHomog d (normalParam d a b) := normalParam_isHomog hd a b
  refine ⟨hnorm_hom, ?_, ?_, ?_⟩
  · rw [x0_pow_dvd_iff (hnorm_hom 0) (by omega : 2 ≤ d), Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [(dehomog_normalParam hd a b).1]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [coeff_normal_sum a (by omega) k]
    have hne1 : k ≠ d := by omega
    have hne2 : k ≠ d - 1 := by omega
    have hnot : ¬ (d - k ≥ 2 ∧ d - k - 2 < d - 3 ∧ k ≤ d) := by omega
    rw [dif_neg hnot]; simp [hne1, hne2]
  · rw [x1_pow_dvd_iff (hnorm_hom 1) (by omega : 2 ≤ d)]
    intro k hk
    rw [(dehomog_normalParam hd a b).2, coeff_normal_sum b (by omega) k]
    have hnot : ¬ (d - k ≥ 2 ∧ d - k - 2 < d - 1 ∧ k ≤ d) := by omega
    rw [dif_neg hnot]
  · rw [x0_sub_x1_pow_dvd_iff ((hnorm_hom 0).sub (hnorm_hom 1)) (by omega : 2 ≤ d),
      poly_X_sub_one_sq_dvd_iff]
    simp only [map_sub, Polynomial.eval_sub, Polynomial.derivative_sub, sub_eq_zero]
    rw [(dehomog_normalParam hd a b).1, (dehomog_normalParam hd a b).2]
    have h1a : ∑ j : Fin (d - 3), (1 - ((j.1 + 2 : ℕ) : ℂ)) * a j =
        (∑ j : Fin (d - 3), a j) - ∑ j : Fin (d - 3), ((j.1 + 2 : ℕ) : ℂ) * a j := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    have h1b : ∑ j : Fin (d - 1), (1 - ((j.1 + 2 : ℕ) : ℂ)) * b j =
        (∑ j : Fin (d - 1), b j) - ∑ j : Fin (d - 1), ((j.1 + 2 : ℕ) : ℂ) * b j := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    constructor
    · simp only [Polynomial.eval_add, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
      rw [h1a, h1b]; ring
    · simp only [Polynomial.derivative_add, map_sum, Polynomial.derivative_C_mul_X_pow,
        Polynomial.eval_add, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
      have hca : ∑ j : Fin (d - 3), a j * ((d - (j.1 + 2) : ℕ) : ℂ) =
          (d : ℂ) * (∑ j : Fin (d - 3), a j) - ∑ j : Fin (d - 3), ((j.1 + 2 : ℕ) : ℂ) * a j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _
        rw [Nat.cast_sub (by omega : j.1 + 2 ≤ d)]; ring
      have hcb : ∑ j : Fin (d - 1), b j * ((d - (j.1 + 2) : ℕ) : ℂ) =
          (d : ℂ) * (∑ j : Fin (d - 1), b j) - ∑ j : Fin (d - 1), ((j.1 + 2 : ℕ) : ℂ) * b j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _
        rw [Nat.cast_sub (by omega : j.1 + 2 ≤ d)]; ring
      have hdm1 : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 :=
        by simpa using (Nat.cast_sub (by omega : 1 ≤ d) : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - (1 : ℕ))
      rw [hca, hcb, hdm1, h1a, h1b]; ring

lemma normalParam_injective {d : ℕ} (hd : 3 ≤ d)
    {a a' : Fin (d - 3) → ℂ} {b b' : Fin (d - 1) → ℂ}
    (h : normalParam d a b = normalParam d a' b') : a = a' ∧ b = b' := by
  have heq_dh0 : dehomog (normalParam d a b 0) = dehomog (normalParam d a' b' 0) := by rw [h]
  have heq_dh1 : dehomog (normalParam d a b 1) = dehomog (normalParam d a' b' 1) := by rw [h]
  constructor
  · funext j
    have h1 := congrArg (fun p : Polynomial ℂ => p.coeff (d - (j.1 + 2))) heq_dh0
    rw [(dehomog_normalParam hd a b).1, (dehomog_normalParam hd a' b').1] at h1
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h1
    rw [coeff_normal_sum a (by omega) (d - (j.1 + 2)),
        coeff_normal_sum a' (by omega) (d - (j.1 + 2))] at h1
    have hne1 : d - (j.1 + 2) ≠ d := by omega
    have hne2 : d - (j.1 + 2) ≠ d - 1 := by omega
    have hcond : d - (d - (j.1 + 2)) ≥ 2 ∧ d - (d - (j.1 + 2)) - 2 < d - 3 ∧ d - (j.1 + 2) ≤ d := by omega
    rw [dif_pos hcond, dif_pos hcond] at h1
    simp only [hne1, hne2, ↓reduceIte, mul_zero, add_zero, zero_add] at h1
    have hj_eq : (⟨d - (d - (j.1 + 2)) - 2, hcond.2.1⟩ : Fin (d - 3)) = j := by ext; dsimp; omega
    rw [hj_eq] at h1
    exact h1
  · funext j
    have h1 := congrArg (fun p : Polynomial ℂ => p.coeff (d - (j.1 + 2))) heq_dh1
    rw [(dehomog_normalParam hd a b).2, (dehomog_normalParam hd a' b').2,
        coeff_normal_sum b (by omega) (d - (j.1 + 2)),
        coeff_normal_sum b' (by omega) (d - (j.1 + 2))] at h1
    have hcond : d - (d - (j.1 + 2)) ≥ 2 ∧ d - (d - (j.1 + 2)) - 2 < d - 1 ∧ d - (j.1 + 2) ≤ d := by omega
    rw [dif_pos hcond, dif_pos hcond] at h1
    have hj_eq : (⟨d - (d - (j.1 + 2)) - 2, hcond.2.1⟩ : Fin (d - 1)) = j := by ext; dsimp; omega
    rw [hj_eq] at h1
    exact h1

lemma normalParam_exists {d : ℕ} (hd : 3 ≤ d) {v : Pair}
    (hh : IsHomog d v) (hx0 : x0 ^ 2 ∣ v 0) (hx1 : x1 ^ 2 ∣ v 1)
    (hx01 : (x0 - x1) ^ 2 ∣ (v 0 - v 1)) :
    ∃ (a : Fin (d - 3) → ℂ) (b : Fin (d - 1) → ℂ), v = normalParam d a b := by
  let a : Fin (d - 3) → ℂ := fun j => (dehomog (v 0)).coeff (d - (j.1 + 2))
  let b : Fin (d - 1) → ℂ := fun j => (dehomog (v 1)).coeff (d - (j.1 + 2))
  have hP0 : (dehomog (v 0)).coeff 0 = 0 :=
    (Polynomial.X_pow_dvd_iff.mp ((x0_pow_dvd_iff (hh 0) (by omega : 2 ≤ d)).mp hx0)) 0 (by omega)
  have hP1 : (dehomog (v 0)).coeff 1 = 0 :=
    (Polynomial.X_pow_dvd_iff.mp ((x0_pow_dvd_iff (hh 0) (by omega : 2 ≤ d)).mp hx0)) 1 (by omega)
  have hQd : (dehomog (v 1)).coeff d = 0 :=
    (x1_pow_dvd_iff (hh 1) (by omega : 2 ≤ d)).mp hx1 d (by omega)
  have hQdm1 : (dehomog (v 1)).coeff (d - 1) = 0 :=
    (x1_pow_dvd_iff (hh 1) (by omega : 2 ≤ d)).mp hx1 (d - 1) (by omega)
  have hPQ_sub := (poly_X_sub_one_sq_dvd_iff _).mp
    ((x0_sub_x1_pow_dvd_iff ((hh 0).sub (hh 1)) (by omega : 2 ≤ d)).mp hx01)
  have hPQ_eval : (dehomog (v 0)).eval 1 = (dehomog (v 1)).eval 1 := by
    have h1 := hPQ_sub.1
    simp only [map_sub, Polynomial.eval_sub, sub_eq_zero] at h1
    exact h1
  have hPQ_deriv : (dehomog (v 0)).derivative.eval 1 = (dehomog (v 1)).derivative.eval 1 := by
    have h2 := hPQ_sub.2
    simp only [map_sub, Polynomial.derivative_sub, Polynomial.eval_sub, sub_eq_zero] at h2
    exact h2
  have hQ_eq : dehomog (v 1) = dehomog (normalParam d a b 1) := by
    rw [(dehomog_normalParam hd a b).2]
    ext k
    rw [coeff_normal_sum b (by omega) k]
    split_ifs with h
    · simp only [b]; congr 1; omega
    · by_cases hkd : d < k
      · exact dehomog_coeff_of_isHomogeneous (hh 1) k hkd
      · by_cases hk1 : k = d
        · exact hk1 ▸ hQd
        · have hk2 : k = d - 1 := by omega
          exact hk2 ▸ hQdm1
  have hP_sum_eq : dehomog (v 0) =
      Polynomial.C ((dehomog (v 0)).coeff d) * Polynomial.X ^ d +
      Polynomial.C ((dehomog (v 0)).coeff (d - 1)) * Polynomial.X ^ (d - 1) +
      ∑ j : Fin (d - 3), Polynomial.C (a j) * Polynomial.X ^ (d - (j.1 + 2)) := by
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [coeff_normal_sum a (by omega) k]
    by_cases hkd : k = d
    · subst k
      have hne1 : d ≠ d - 1 := by omega
      have hnot : ¬ (d - d ≥ 2 ∧ d - d - 2 < d - 3 ∧ d ≤ d) := by omega
      rw [dif_neg hnot]; simp [hne1]
    · by_cases hkdm1 : k = d - 1
      · subst k
        have hne1 : d - 1 ≠ d := by omega
        have hnot : ¬ (d - (d - 1) ≥ 2 ∧ d - (d - 1) - 2 < d - 3 ∧ d - 1 ≤ d) := by omega
        rw [dif_neg hnot]; simp [hne1]
      · by_cases hklt : k < d - 1
        · by_cases hk2 : 2 ≤ k
          · have hcond : d - k ≥ 2 ∧ d - k - 2 < d - 3 ∧ k ≤ d := by omega
            rw [dif_pos hcond]
            simp only [hkd, hkdm1, ↓reduceIte, mul_zero, add_zero, zero_add, a]
            congr 1; omega
          · have hnot : ¬ (d - k ≥ 2 ∧ d - k - 2 < d - 3 ∧ k ≤ d) := by omega
            rw [dif_neg hnot]
            simp only [hkd, hkdm1, ↓reduceIte, mul_zero, add_zero]
            interval_cases k <;> [exact hP0; exact hP1]
        · have hnot : ¬ (d - k ≥ 2 ∧ d - k - 2 < d - 3 ∧ k ≤ d) := by omega
          rw [dif_neg hnot]
          simp only [hkd, hkdm1, ↓reduceIte, mul_zero, add_zero]
          exact dehomog_coeff_of_isHomogeneous (hh 0) k (by omega)
  have hPe1 : (dehomog (v 0)).eval 1 =
      (dehomog (v 0)).coeff d + (dehomog (v 0)).coeff (d - 1) + ∑ j : Fin (d - 3), a j := by
    conv_lhs => rw [hP_sum_eq]
    simp [Polynomial.eval_finset_sum]
  have hQe1 : (dehomog (v 1)).eval 1 = ∑ j : Fin (d - 1), b j := by
    conv_lhs => rw [hQ_eq, (dehomog_normalParam hd a b).2]
    simp [Polynomial.eval_finset_sum]
  have hPd1 : (dehomog (v 0)).derivative.eval 1 =
      (d : ℂ) * (dehomog (v 0)).coeff d + ((d - 1 : ℕ) : ℂ) * (dehomog (v 0)).coeff (d - 1) +
        ∑ j : Fin (d - 3), ((d - (j.1 + 2) : ℕ) : ℂ) * a j := by
    conv_lhs => rw [hP_sum_eq]
    simp only [Polynomial.derivative_add, map_sum, Polynomial.derivative_C_mul_X_pow,
      Polynomial.eval_add, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro j _; ring
  have hQd1 : (dehomog (v 1)).derivative.eval 1 =
      ∑ j : Fin (d - 1), ((d - (j.1 + 2) : ℕ) : ℂ) * b j := by
    conv_lhs => rw [hQ_eq, (dehomog_normalParam hd a b).2]
    simp only [map_sum, Polynomial.derivative_C_mul_X_pow, Polynomial.eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, mul_one]
    apply Finset.sum_congr rfl; intro j _; ring
  have hcast_a : ∑ j : Fin (d - 3), ((d - (j.1 + 2) : ℕ) : ℂ) * a j =
      (d : ℂ) * (∑ j : Fin (d - 3), a j) - ∑ j : Fin (d - 3), ((j.1 + 2 : ℕ) : ℂ) * a j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [Nat.cast_sub (by omega : j.1 + 2 ≤ d)]; ring
  have hcast_b : ∑ j : Fin (d - 1), ((d - (j.1 + 2) : ℕ) : ℂ) * b j =
      (d : ℂ) * (∑ j : Fin (d - 1), b j) - ∑ j : Fin (d - 1), ((j.1 + 2 : ℕ) : ℂ) * b j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [Nat.cast_sub (by omega : j.1 + 2 ≤ d)]; ring
  have hdm1 : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 :=
    by simpa using (Nat.cast_sub (by omega : 1 ≤ d) : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - (1 : ℕ))
  have hc1_eq : (dehomog (v 0)).coeff (d - 1) =
      (∑ j : Fin (d - 1), ((j.1 + 2 : ℕ) : ℂ) * b j) -
      (∑ j : Fin (d - 3), ((j.1 + 2 : ℕ) : ℂ) * a j) := by
    have he1 : (dehomog (v 0)).coeff d + (dehomog (v 0)).coeff (d - 1) + ∑ j : Fin (d - 3), a j =
        ∑ j : Fin (d - 1), b j := hPe1.symm.trans (hPQ_eval.trans hQe1)
    have he2 : (d : ℂ) * (dehomog (v 0)).coeff d + ((d : ℂ) - 1) * (dehomog (v 0)).coeff (d - 1) +
        ((d : ℂ) * (∑ j : Fin (d - 3), a j) - ∑ j : Fin (d - 3), ((j.1 + 2 : ℕ) : ℂ) * a j) =
        (d : ℂ) * (∑ j : Fin (d - 1), b j) - ∑ j : Fin (d - 1), ((j.1 + 2 : ℕ) : ℂ) * b j := by
      rw [← hdm1, ← hcast_a, ← hcast_b]
      exact hPd1.symm.trans (hPQ_deriv.trans hQd1)
    linear_combination (d : ℂ) * he1 - he2
  have hc0_eq : (dehomog (v 0)).coeff d =
      (∑ j : Fin (d - 1), (1 - ((j.1 + 2 : ℕ) : ℂ)) * b j) -
      (∑ j : Fin (d - 3), (1 - ((j.1 + 2 : ℕ) : ℂ)) * a j) := by
    have he1 : (dehomog (v 0)).coeff d + (dehomog (v 0)).coeff (d - 1) + ∑ j : Fin (d - 3), a j =
        ∑ j : Fin (d - 1), b j := hPe1.symm.trans (hPQ_eval.trans hQe1)
    have h1a : ∑ j : Fin (d - 3), (1 - ((j.1 + 2 : ℕ) : ℂ)) * a j =
        (∑ j : Fin (d - 3), a j) - ∑ j : Fin (d - 3), ((j.1 + 2 : ℕ) : ℂ) * a j := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    have h1b : ∑ j : Fin (d - 1), (1 - ((j.1 + 2 : ℕ) : ℂ)) * b j =
        (∑ j : Fin (d - 1), b j) - ∑ j : Fin (d - 1), ((j.1 + 2 : ℕ) : ℂ) * b j := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    rw [h1a, h1b]
    linear_combination he1 - hc1_eq
  refine ⟨a, b, ?_⟩
  have hnorm_hom : IsHomog d (normalParam d a b) := normalParam_isHomog hd a b
  apply pair_ext
  · apply eq_of_dehomog_eq (hh 0) (hnorm_hom 0)
    rw [hP_sum_eq, hc0_eq, hc1_eq, (dehomog_normalParam hd a b).1]
  · exact eq_of_dehomog_eq (hh 1) (hnorm_hom 1) hQ_eq

lemma normalParam_bijection {d : ℕ} (hd : 3 ≤ d) (v : Pair) :
    (IsHomog d v ∧ x0 ^ 2 ∣ v 0 ∧ x1 ^ 2 ∣ v 1 ∧ (x0 - x1) ^ 2 ∣ (v 0 - v 1)) ↔
    ∃! p : (Fin (d - 3) → ℂ) × (Fin (d - 1) → ℂ), v = normalParam d p.1 p.2 := by
  constructor
  · rintro ⟨hh, hx0, hx1, hx01⟩
    obtain ⟨a, b, hab⟩ := normalParam_exists hd hh hx0 hx1 hx01
    refine ⟨(a, b), hab, ?_⟩
    rintro ⟨a', b'⟩ h'
    have ⟨ha, hb⟩ := normalParam_injective hd (hab.symm.trans h')
    exact Prod.ext ha.symm hb.symm
  · rintro ⟨⟨a, b⟩, rfl, _⟩
    exact normalParam_mem hd a b

lemma monomial_disjoint_normal {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hc : c ≠ 0)
    {w : Pair} (hw : IsNormalForm d w) : w ∉ orbit (monomialForm d c) := by
  rintro ⟨A, B, hA, hB, rfl⟩
  obtain ⟨_, _, _, _, _, _, hW10, hW01, hW11⟩ := isNormalForm_evals hd hw
  have hroot : ∀ e : I → ℂ, aeval e (wronskian (change A B (monomialForm d c))) = 0 →
      (B.mulVec e) 0 = 0 ∨ (B.mulVec e) 1 = 0 := by
    intro e he
    rw [wronskian_change, hA, hB, mul_one, map_one, one_mul, aeval_linSubst,
      wronskian_monomialForm (by omega)] at he
    simp only [map_mul, map_pow, aeval_C, Algebra.algebraMap_self_apply, x0, x1, aeval_X] at he
    have hdc : (d : ℂ) ^ 2 * c ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) hc
    have hprod : (B.mulVec e 0) ^ (d - 1) * (B.mulVec e 1) ^ (d - 1) = 0 := by
      rw [mul_assoc] at he
      exact (mul_eq_zero.mp he).resolve_left hdc
    rcases mul_eq_zero.mp hprod with h0 | h1
    · exact Or.inl (eq_zero_of_pow_eq_zero h0)
    · exact Or.inr (eq_zero_of_pow_eq_zero h1)
  have h1 := hroot (![1, 0] : I → ℂ) hW10
  have h2 := hroot (![0, 1] : I → ℂ) hW01
  have h3 := hroot (![1, 1] : I → ℂ) hW11
  have hd12 : det2 (B.mulVec (![1, 0] : I → ℂ)) (B.mulVec (![0, 1] : I → ℂ)) = 1 := by
    rw [det2_mulVec, hB]; simp [det2]
  have hd23 : det2 (B.mulVec (![0, 1] : I → ℂ)) (B.mulVec (![1, 1] : I → ℂ)) = -1 := by
    rw [det2_mulVec, hB]; simp [det2]
  have hd31 : det2 (B.mulVec (![1, 1] : I → ℂ)) (B.mulVec (![1, 0] : I → ℂ)) = -1 := by
    rw [det2_mulVec, hB]; simp [det2]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · simp [det2, h1, h2] at hd12
  · simp [det2, h1, h2] at hd12
  · simp [det2, h1, h3] at hd31
  · simp [det2, h2, h3] at hd23
  · simp [det2, h2, h3] at hd23
  · simp [det2, h1, h3] at hd31
  · simp [det2, h1, h2] at hd12
  · simp [det2, h1, h2] at hd12

lemma monomial_equiv {d : ℕ} (hd : 2 ≤ d) {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    monomialForm d c₂ ∈ orbit (monomialForm d c₁) ↔ c₂ = c₁ ∨ (Even d ∧ c₂ = -c₁) := by
  constructor
  · rintro ⟨A, B, hA, hB, hEq⟩
    have hW : wronskian (monomialForm d c₂) =
        aeval (fun k => ∑ l, C (B k l) * X l) (wronskian (monomialForm d c₁)) := by
      rw [← hEq, wronskian_change, hA, hB, mul_one, map_one, one_mul]
    have hBroot : ∀ e : I → ℂ, aeval e (wronskian (monomialForm d c₂)) = 0 →
        (B.mulVec e) 0 = 0 ∨ (B.mulVec e) 1 = 0 := by
      intro e he
      rw [hW, aeval_linSubst, wronskian_monomialForm (by omega)] at he
      simp only [map_mul, map_pow, aeval_C, Algebra.algebraMap_self_apply, x0, x1, aeval_X] at he
      have hdc : (d : ℂ) ^ 2 * c₁ ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) hc₁
      rw [mul_assoc] at he
      rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hdc) with h0 | h1
      · exact Or.inl (eq_zero_of_pow_eq_zero h0)
      · exact Or.inr (eq_zero_of_pow_eq_zero h1)
    have hW10 : aeval (![1, 0] : I → ℂ) (wronskian (monomialForm d c₂)) = 0 := by
      rw [wronskian_monomialForm (by omega)]; simp [x0, x1, zero_pow (by omega : d - 1 ≠ 0)]
    have hW01 : aeval (![0, 1] : I → ℂ) (wronskian (monomialForm d c₂)) = 0 := by
      rw [wronskian_monomialForm (by omega)]; simp [x0, x1, zero_pow (by omega : d - 1 ≠ 0)]
    have hb1 : B 0 0 = 0 ∨ B 1 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hBroot (![1, 0] : I → ℂ) hW10
    have hb2 : B 0 1 = 0 ∨ B 1 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hBroot (![0, 1] : I → ℂ) hW01
    have hdetB : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by simpa [Matrix.det_fin_two] using hB
    have hdetA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hA
    have hev10 := congrArg (fun p : Pair => evalPair p (![1, 0] : I → ℂ)) hEq
    have hev01 := congrArg (fun p : Pair => evalPair p (![0, 1] : I → ℂ)) hEq
    rw [evalPair_change] at hev10 hev01
    rcases hb1 with h00 | h10 <;> rcases hb2 with h01 | h11
    · exfalso; rw [h00, h01] at hdetB; norm_num at hdetB
    · -- B is anti-diagonal: B 0 0 = 0, B 1 1 = 0, - B 0 1 * B 1 0 = 1
      have h00' : B 0 0 = 0 := h00
      have h11' : B 1 1 = 0 := h11
      have hprodB : B 0 1 * B 1 0 = -1 := by rw [h00', h11'] at hdetB; linear_combination -hdetB
      have hev10_0 := congrFun hev10 0
      have hev10_1 := congrFun hev10 1
      have hev01_0 := congrFun hev01 0
      have hev01_1 := congrFun hev01 1
      simp only [evalPair_change, evalPair, monomialForm, mkPair_zero, mkPair_one, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, map_mul, map_pow, aeval_C, Algebra.algebraMap_self_apply,
        x0, x1, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        h00', h11', mul_zero, zero_mul, add_zero, zero_add, mul_one, one_pow,
        zero_pow (by omega : d ≠ 0)] at hev10_0 hev10_1 hev01_0 hev01_1
      have hB10_ne : B 1 0 ^ d ≠ 0 := by
        intro h0; have : B 1 0 = 0 := eq_zero_of_pow_eq_zero h0; rw [this, mul_zero] at hprodB; norm_num at hprodB
      have hB01_ne : c₁ * B 0 1 ^ d ≠ 0 := by
        apply mul_ne_zero hc₁
        intro h0; have : B 0 1 = 0 := eq_zero_of_pow_eq_zero h0; rw [this, zero_mul] at hprodB; norm_num at hprodB
      have hA11 : A 1 1 = 0 := (mul_eq_zero.mp hev10_1).resolve_right hB10_ne
      have hA00 : A 0 0 = 0 := (mul_eq_zero.mp hev01_0).resolve_right hB01_ne
      have hprodA : A 0 1 * A 1 0 = -1 := by rw [hA00, hA11] at hdetA; linear_combination -hdetA
      have hmul : c₂ = (A 0 1 * A 1 0) * c₁ * (B 0 1 * B 1 0) ^ d := by
        rw [← hev10_0, mul_pow]
        have h1 : A 1 0 * (c₁ * B 0 1 ^ d) = 1 := hev01_1
        linear_combination (A 0 1 * B 1 0 ^ d) * (1 - h1)
      rw [hprodA, hprodB] at hmul
      rcases Nat.even_or_odd d with hev | hodd
      · right; refine ⟨hev, ?_⟩
        rw [hev.neg_one_pow] at hmul; linear_combination hmul
      · left
        rw [hodd.neg_one_pow] at hmul; linear_combination hmul
    · -- B is diagonal: B 1 0 = 0, B 0 1 = 0, B 0 0 * B 1 1 = 1
      have hprodB : B 0 0 * B 1 1 = 1 := by rw [h10, h01] at hdetB; linear_combination hdetB
      have hev10_0 := congrFun hev10 0
      have hev10_1 := congrFun hev10 1
      have hev01_0 := congrFun hev01 0
      have hev01_1 := congrFun hev01 1
      simp only [evalPair_change, evalPair, monomialForm, mkPair_zero, mkPair_one, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, map_mul, map_pow, aeval_C, Algebra.algebraMap_self_apply,
        x0, x1, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        h10, h01, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_pow,
        zero_pow (by omega : d ≠ 0)] at hev10_0 hev10_1 hev01_0 hev01_1
      have hB00_ne : c₁ * B 0 0 ^ d ≠ 0 := by
        apply mul_ne_zero hc₁
        intro h0; have : B 0 0 = 0 := eq_zero_of_pow_eq_zero h0; rw [this, zero_mul] at hprodB; norm_num at hprodB
      have hB11_ne : B 1 1 ^ d ≠ 0 := by
        intro h0; have : B 1 1 = 0 := eq_zero_of_pow_eq_zero h0; rw [this, mul_zero] at hprodB; norm_num at hprodB
      have hA10 : A 1 0 = 0 := (mul_eq_zero.mp hev10_1).resolve_right hB00_ne
      have hA01 : A 0 1 = 0 := (mul_eq_zero.mp hev01_0).resolve_right hB11_ne
      have hprodA : A 0 0 * A 1 1 = 1 := by rw [hA10, hA01] at hdetA; linear_combination hdetA
      have hmul : c₂ = (A 0 0 * A 1 1) * c₁ * (B 0 0 * B 1 1) ^ d := by
        rw [← hev10_0, mul_pow]
        have h1 : A 1 1 * B 1 1 ^ d = 1 := hev01_1
        linear_combination (A 0 0 * (c₁ * B 0 0 ^ d)) * (1 - h1)
      rw [hprodA, hprodB, one_pow] at hmul
      left; linear_combination hmul
    · exfalso; rw [h10, h11] at hdetB; norm_num at hdetB
  · rintro (rfl | ⟨hev, rfl⟩)
    · exact refl_orbit _
    · let A : Mat := !![0, -c₁; c₁⁻¹, 0]
      let B : Mat := !![0, 1; -1, 0]
      refine ⟨A, B, ?_, ?_, ?_⟩
      · simp [A, Matrix.det_fin_two, mul_inv_cancel₀ hc₁]
      · simp [B, Matrix.det_fin_two]
      · apply pair_ext
        · simp only [change, A, B, monomialForm, mkPair_zero, mkPair_one, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.head_fin_const, map_zero, zero_mul, zero_add, map_mul,
            map_pow, aeval_C, Algebra.algebraMap_self_apply, x0, x1, aeval_X, map_one, one_mul,
            map_neg, neg_mul, add_zero]
          rw [neg_pow, hev.neg_one_pow, one_mul]
        · simp only [change, A, B, monomialForm, mkPair_zero, mkPair_one, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.head_fin_const, map_zero, zero_mul, add_zero, map_mul,
            map_pow, aeval_C, algebraMap_eq, x0, x1, aeval_X, map_one, one_mul,
            map_neg, neg_mul, zero_add]
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₁, map_one, one_mul]

lemma not_isNormalForm_two (w : Pair) : ¬ IsNormalForm 2 w := by
  rintro ⟨hh, hc, hx0, hx1, hx01⟩
  have hP0 := (Polynomial.X_pow_dvd_iff.mp ((x0_pow_dvd_iff (hh 0) le_rfl).mp hx0)) 0 (by omega)
  have hP1 := (Polynomial.X_pow_dvd_iff.mp ((x0_pow_dvd_iff (hh 0) le_rfl).mp hx0)) 1 (by omega)
  have hQ2 := (x1_pow_dvd_iff (hh 1) le_rfl).mp hx1 2 (by omega)
  have hQ1 := (x1_pow_dvd_iff (hh 1) le_rfl).mp hx1 1 (by omega)
  have hPeq : dehomog (w 0) = Polynomial.C ((dehomog (w 0)).coeff 2) * Polynomial.X ^ 2 := by
    ext k
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k = 2
    · subst hk; simp
    · simp only [hk, ↓reduceIte, mul_zero]
      by_cases hlt : 2 < k
      · exact dehomog_coeff_of_isHomogeneous (hh 0) k hlt
      · interval_cases k <;> first | contradiction | assumption
  have hQeq : dehomog (w 1) = Polynomial.C ((dehomog (w 1)).coeff 0) := by
    ext k
    simp only [Polynomial.coeff_C]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      by_cases hlt : 2 < k
      · exact dehomog_coeff_of_isHomogeneous (hh 1) k hlt
      · interval_cases k <;> first | contradiction | assumption
  have h1 := (poly_X_sub_one_sq_dvd_iff _).mp
    ((x0_sub_x1_pow_dvd_iff ((hh 0).sub (hh 1)) le_rfl).mp hx01)
  have hd0 := h1.2
  rw [map_sub, hPeq, hQeq, Polynomial.derivative_sub, Polynomial.derivative_C_mul_X_pow,
    Polynomial.derivative_C, sub_zero] at hd0
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one] at hd0
  have ha0 : (dehomog (w 0)).coeff 2 = 0 := by
    have : (2 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp (by linear_combination hd0)).resolve_right this
  have hw0 : w 0 = 0 := (dehomog_eq_zero_iff (hh 0)).mp (by rw [hPeq, ha0, map_zero, zero_mul])
  have hev := h1.1
  rw [map_sub, hPeq, hQeq, ha0, map_zero, zero_mul, zero_sub] at hev
  simp only [Polynomial.eval_neg, Polynomial.eval_C, neg_eq_zero] at hev
  have hw1 : w 1 = 0 := (dehomog_eq_zero_iff (hh 1)).mp (by rw [hQeq, hev, map_zero])
  apply hc (![1, 0] : I → ℂ) (by intro h; have := congrFun h 0; simp at this)
  funext i; fin_cases i <;> simp [evalPair, hw0, hw1]

/-! Degrees 0, 1, 2 complete classifications -/

lemma degree0_main :
    (∀ v : Pair, IsHomog 0 v → mkPair 0 0 ∈ orbit v ∨ mkPair 1 0 ∈ orbit v) ∧
    mkPair 0 0 ∉ orbit (mkPair 1 0) := by
  constructor
  · intro v hv
    have hvC : ∀ i, v i = C ((dehomog (v i)).coeff 0) := by
      intro i
      conv_lhs => rw [← homog_dehomog (hv i)]
      simp [homog]
    let u : I → ℂ := fun i => (dehomog (v i)).coeff 0
    by_cases hu : u = 0
    · left
      have hv0 : v = mkPair 0 0 := by
        have h0 : (dehomog (v 0)).coeff 0 = 0 := congrFun hu 0
        have h1 : (dehomog (v 1)).coeff 0 = 0 := congrFun hu 1
        apply pair_ext
        · rw [hvC 0, h0, map_zero]; rfl
        · rw [hvC 1, h1, map_zero]; rfl
      rw [hv0]; exact refl_orbit _
    · right
      obtain ⟨A, hA, hAu⟩ := sl2_vec_to_e0 hu
      refine ⟨A, 1, hA, Matrix.det_one, ?_⟩
      apply pair_ext
      · have h0 := congrFun hAu 0
        rw [change_one_right]
        dsimp only [mkPair_zero]
        rw [Fin.sum_univ_two]
        nth_rw 1 [hvC 0]; nth_rw 1 [hvC 1]
        rw [← map_mul, ← map_mul, ← map_add]
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, u] using congrArg C h0
      · have h1 := congrFun hAu 1
        rw [change_one_right]
        dsimp only [mkPair_one]
        rw [Fin.sum_univ_two]
        nth_rw 1 [hvC 0]; nth_rw 1 [hvC 1]
        rw [← map_mul, ← map_mul, ← map_add]
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, u] using congrArg C h1
  · rintro ⟨A, B, hA, _, hEq⟩
    have h0 := congrArg (fun p : Pair => evalPair p (![0, 0] : I → ℂ)) hEq
    rw [evalPair_change] at h0
    have h1 : A.mulVec (![1, 0] : I → ℂ) = 0 := by
      convert h0 using 1
      · congr 1; funext i; fin_cases i <;> simp [evalPair, mkPair_zero, mkPair_one]
      · funext i; fin_cases i <;> simp [evalPair, mkPair_zero, mkPair_one]
    have h2 := (mulVec_eq_zero_iff hA).mp h1
    have := congrFun h2 0; simp at this

lemma isHomog_one_eq {f : MvPolynomial I ℂ} (hf : f.IsHomogeneous 1) :
    f = C ((dehomog f).coeff 1) * x0 + C ((dehomog f).coeff 0) * x1 := by
  conv_lhs => rw [← homog_dehomog hf]
  simp [homog, Finset.sum_range_succ, add_comm]

lemma wronskian_deg1 (a b c e : ℂ) :
    wronskian (mkPair (C a * x0 + C b * x1) (C c * x0 + C e * x1)) = C (a * e - b * c) := by
  unfold wronskian
  have hne01 : (0 : I) ≠ 1 := by decide
  have hne10 : (1 : I) ≠ 0 := by decide
  simp [mkPair_zero, mkPair_one, x0, x1, pderiv_X_of_ne hne01, pderiv_X_of_ne hne10, map_sub,
    map_mul]

lemma degree1_main :
    (∀ v : Pair, IsHomog 1 v →
        mkPair 0 0 ∈ orbit v ∨
        mkPair x0 0 ∈ orbit v ∨
        ∃ c : ℂ, c ≠ 0 ∧ monomialForm 1 c ∈ orbit v) ∧
      mkPair 0 0 ∉ orbit (mkPair x0 0) ∧
      (∀ c : ℂ, c ≠ 0 →
        mkPair 0 0 ∉ orbit (monomialForm 1 c) ∧
        mkPair x0 0 ∉ orbit (monomialForm 1 c)) ∧
      (∀ c₁ c₂ : ℂ, c₁ ≠ 0 → c₂ ≠ 0 →
        (monomialForm 1 c₂ ∈ orbit (monomialForm 1 c₁) ↔ c₂ = c₁)) := by
  have hpair_zero_not : ∀ {v : Pair}, v ≠ mkPair 0 0 → mkPair 0 0 ∉ orbit v := by
    rintro v hv ⟨A, B, hA, hB, hEq⟩
    apply hv
    have h1 := symm_orbit ⟨A, B, hA, hB, hEq⟩
    rcases h1 with ⟨A', B', _, _, hEq'⟩
    rw [← hEq']
    apply pair_ext <;> simp [change, mkPair_zero, mkPair_one]
  have hW_inv_deg1 : ∀ {v w : Pair} {c : ℂ}, wronskian v = C c → w ∈ orbit v → wronskian w = C c := by
    rintro v w c hW ⟨A, B, hA, hB, rfl⟩
    rw [wronskian_change, hA, hB, mul_one, map_one, one_mul, hW, aeval_C, algebraMap_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    let a := (dehomog (v 0)).coeff 1
    let b := (dehomog (v 0)).coeff 0
    let c := (dehomog (v 1)).coeff 1
    let e := (dehomog (v 1)).coeff 0
    have hv0 : v 0 = C a * x0 + C b * x1 := isHomog_one_eq (hv 0)
    have hv1 : v 1 = C c * x0 + C e * x1 := isHomog_one_eq (hv 1)
    by_cases hzero : a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0
    · left
      rcases hzero with ⟨ha, hb, hc, he⟩
      have : v = mkPair 0 0 := by apply pair_ext <;> simp [hv0, hv1, ha, hb, hc, he, mkPair_zero, mkPair_one]
      rw [this]; exact refl_orbit _
    · by_cases hdet : a * e - b * c = 0
      · right; left
        -- Rank 1: pick a nonzero row / linear combination
        have hlin : ∃ u w : I → ℂ, u ≠ 0 ∧ w ≠ 0 ∧
            a = u 0 * w 0 ∧ b = u 0 * w 1 ∧ c = u 1 * w 0 ∧ e = u 1 * w 1 := by
          by_cases hab : a ≠ 0 ∨ b ≠ 0
          · rcases hab with ha | hb
            · refine ⟨![1, c / a], ![a, b], by intro h; have := congrFun h 0; simp at this,
                by intro h; have := congrFun h 0; simp [ha] at this, by simp, by simp,
                by simp [div_mul_cancel₀ _ ha], ?_⟩
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
              field_simp [ha]; linear_combination hdet
            · refine ⟨![1, e / b], ![a, b], by intro h; have := congrFun h 0; simp at this,
                by intro h; have := congrFun h 1; simp [hb] at this, by simp, by simp, ?_,
                by simp [div_mul_cancel₀ _ hb]⟩
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
              field_simp [hb]; linear_combination -hdet
          · push_neg at hab
            have hce : c ≠ 0 ∨ e ≠ 0 := by tauto
            refine ⟨(![0, 1] : I → ℂ), ![c, e], by intro h; have := congrFun h 1; simp at this,
              by intro h; rcases hce with hc' | he'
                 · have := congrFun h 0; simp [hc'] at this
                 · have := congrFun h 1; simp [he'] at this,
              by simp [hab.1], by simp [hab.2], by simp, by simp⟩
        obtain ⟨u, w, hu, hw, ha, hb, hc', he⟩ := hlin
        obtain ⟨A, hA, hAu⟩ := sl2_vec_to_e0 hu
        obtain ⟨B', hB', hBw⟩ := sl2_vec_to_e0 hw
        let B : Mat := B'.transpose
        have hB : B.det = 1 := by simp [B, Matrix.det_transpose, hB']
        refine ⟨A, B, hA, hB, ?_⟩
        have hL : aeval (fun k => ∑ l, C (B k l) * X l) (C (w 0) * x0 + C (w 1) * x1) = x0 := by
          have h0 := congrFun hBw 0
          have h1 := congrFun hBw 1
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons] at h0 h1
          simp only [B, map_add, map_mul, aeval_C, algebraMap_eq, x0, x1, aeval_X,
            Fin.sum_univ_two, Matrix.transpose_apply]
          have : C (w 0) * (C (B' 0 0) * (X (0 : I) : MvPolynomial I ℂ) + C (B' 1 0) * X (1 : I)) +
              C (w 1) * (C (B' 0 1) * X (0 : I) + C (B' 1 1) * X (1 : I)) =
              C (B' 0 0 * w 0 + B' 0 1 * w 1) * X (0 : I) + C (B' 1 0 * w 0 + B' 1 1 * w 1) * X (1 : I) := by
            simp only [map_add, map_mul]; ring
          rw [this, h0, h1, map_one, map_zero, one_mul, zero_mul, add_zero]
        have hv0' : v 0 = C (u 0) * (C (w 0) * x0 + C (w 1) * x1) := by
          rw [hv0, ha, hb]; simp [map_mul]; ring
        have hv1' : v 1 = C (u 1) * (C (w 0) * x0 + C (w 1) * x1) := by
          rw [hv1, hc', he]; simp [map_mul]; ring
        apply pair_ext
        · have h0 := congrFun hAu 0
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero] at h0
          rw [change, Fin.sum_univ_two]
          simp only [hv0', hv1', map_mul, aeval_C, algebraMap_eq, hL, mkPair_zero]
          have : C (A 0 0) * (C (u 0) * x0) + C (A 0 1) * (C (u 1) * x0) =
              C (A 0 0 * u 0 + A 0 1 * u 1) * x0 := by simp [map_add, map_mul]; ring
          rw [this, h0, map_one, one_mul]
        · have h1 := congrFun hAu 1
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_one,
            Matrix.cons_val_zero, Matrix.head_cons] at h1
          rw [change, Fin.sum_univ_two]
          simp only [hv0', hv1', map_mul, aeval_C, algebraMap_eq, hL, mkPair_one]
          have : C (A 1 0) * (C (u 0) * x0) + C (A 1 1) * (C (u 1) * x0) =
              C (A 1 0 * u 0 + A 1 1 * u 1) * x0 := by simp [map_add, map_mul]; ring
          rw [this, h1, map_zero, zero_mul]
      · right; right
        let D : ℂ := a * e - b * c
        refine ⟨D, hdet, !![e, -b; -c / D, a / D], 1, ?_, Matrix.det_one, ?_⟩
        · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
          have hDne : D ≠ 0 := hdet; field_simp [hDne]; dsimp only [D]; ring
        · apply pair_ext
          · rw [change_one_right]
            simp only [hv0, hv1, Fin.sum_univ_two, monomialForm, pow_one, mkPair_zero,
              Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Matrix.head_fin_const]
            simp only [D, map_sub, map_mul, map_neg]; ring
          · rw [change_one_right]
            simp only [hv0, hv1, Fin.sum_univ_two, monomialForm, pow_one, mkPair_one,
              Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Matrix.head_fin_const]
            have h1 : C (-c / D) * (C a * x0 + C b * x1) + C (a / D) * (C c * x0 + C e * x1) =
                C ((-c / D) * a + (a / D) * c) * x0 + C ((-c / D) * b + (a / D) * e) * x1 := by
              simp [map_add, map_mul]; ring
            have hcoeff0 : (-c / D) * a + (a / D) * c = 0 := by field_simp [hdet]; ring
            have hcoeff1 : (-c / D) * b + (a / D) * e = 1 := by have hDne : D ≠ 0 := hdet; field_simp [hDne]; dsimp only [D]; ring
            rw [h1, hcoeff0, hcoeff1, map_zero, map_one, zero_mul, one_mul, zero_add]
  · apply hpair_zero_not
    intro h; have := congrArg (aeval (![1, 0] : I → ℂ)) (congrFun h 0); simp [mkPair_zero, x0] at this
  · intro c hc
    constructor
    · apply hpair_zero_not
      intro h; have := congrArg (aeval (![0, 1] : I → ℂ)) (congrFun h 1); simp [monomialForm, mkPair_one, x1] at this
    · intro horb
      have hW1 : wronskian (monomialForm 1 c) = C c := by
        simpa [wronskian_monomialForm (by omega : 1 ≤ 1)] using wronskian_monomialForm (by omega : 1 ≤ 1) c
      have hW2 : wronskian (mkPair x0 0) = C 0 := by
        have := wronskian_deg1 1 0 0 0
        simpa using this
      have hEq := hW_inv_deg1 hW1 horb
      rw [hW2] at hEq
      exact hc (C_injective I ℂ hEq).symm
  · intro c₁ c₂ hc₁ hc₂
    constructor
    · intro horb
      have hW1 : wronskian (monomialForm 1 c₁) = C c₁ := by
        simpa using wronskian_monomialForm (by omega : 1 ≤ 1) c₁
      have hW2 : wronskian (monomialForm 1 c₂) = C c₂ := by
        simpa using wronskian_monomialForm (by omega : 1 ≤ 1) c₂
      have hEq := hW_inv_deg1 hW1 horb
      rw [hW2] at hEq
      exact C_injective I ℂ hEq
    · rintro rfl; exact refl_orbit _

lemma degree2_main :
    (∀ v : Pair, IsHomog 2 v →
        mkPair 0 0 ∈ orbit v ∨
        mkPair (x0 ^ 2) 0 ∈ orbit v ∨
        mkPair (x0 * x1) 0 ∈ orbit v ∨
        mkPair (x0 ^ 2) (x0 * x1) ∈ orbit v ∨
        ∃ c : ℂ, c ≠ 0 ∧ monomialForm 2 c ∈ orbit v) ∧
      mkPair 0 0 ∉ orbit (mkPair (x0 ^ 2) 0) ∧
      mkPair 0 0 ∉ orbit (mkPair (x0 * x1) 0) ∧
      mkPair 0 0 ∉ orbit (mkPair (x0 ^ 2) (x0 * x1)) ∧
      mkPair (x0 ^ 2) 0 ∉ orbit (mkPair (x0 * x1) 0) ∧
      mkPair (x0 ^ 2) 0 ∉ orbit (mkPair (x0 ^ 2) (x0 * x1)) ∧
      mkPair (x0 * x1) 0 ∉ orbit (mkPair (x0 ^ 2) (x0 * x1)) ∧
      (∀ c : ℂ, c ≠ 0 →
        mkPair 0 0 ∉ orbit (monomialForm 2 c) ∧
        mkPair (x0 ^ 2) 0 ∉ orbit (monomialForm 2 c) ∧
        mkPair (x0 * x1) 0 ∉ orbit (monomialForm 2 c) ∧
        mkPair (x0 ^ 2) (x0 * x1) ∉ orbit (monomialForm 2 c)) ∧
      (∀ c₁ c₂ : ℂ, c₁ ≠ 0 → c₂ ≠ 0 →
        (monomialForm 2 c₂ ∈ orbit (monomialForm 2 c₁) ↔ c₂ ^ 2 = c₁ ^ 2)) := by
  have hpair_zero_not : ∀ {v : Pair}, v ≠ mkPair 0 0 → mkPair 0 0 ∉ orbit v := by
    rintro v hv ⟨A, B, hA, hB, hEq⟩
    apply hv
    rcases symm_orbit ⟨A, B, hA, hB, hEq⟩ with ⟨A', B', _, _, hEq'⟩
    rw [← hEq']
    apply pair_ext <;> simp [change, mkPair_zero, mkPair_one]
  have hW_zero_pres : ∀ {v w : Pair}, wronskian v = 0 → w ∈ orbit v → wronskian w = 0 := by
    rintro v w hW ⟨A, B, hA, hB, rfl⟩
    rw [wronskian_change, hW, map_zero, mul_zero]
  have hW_x02_0 : wronskian (mkPair (x0 ^ 2) 0) = 0 := by
    simp [wronskian, mkPair_zero, mkPair_one]
  have hW_x0x1_0 : wronskian (mkPair (x0 * x1) 0) = 0 := by
    simp [wronskian, mkPair_zero, mkPair_one]
  have hW_x02_x0x1 : wronskian (mkPair (x0 ^ 2) (x0 * x1)) ≠ 0 := by
    intro h0
    have h1 := congrArg (aeval (![1, 0] : I → ℂ)) h0
    have hne01 : (0 : I) ≠ 1 := by decide
    have hne10 : (1 : I) ≠ 0 := by decide
    simp [wronskian, mkPair_zero, mkPair_one, x0, x1, pderiv_pow, Derivation.leibniz,
      pderiv_X_of_ne hne01, pderiv_X_of_ne hne10] at h1
  have hcop_mon2 : ∀ c : ℂ, c ≠ 0 → CoprimePair (monomialForm 2 c) := by
    intro c hc u hu h0
    have h1 : (u 1) ^ 2 = 0 := by simpa [evalPair, monomialForm, mkPair_one, x1] using congrFun h0 1
    have h2 : c * (u 0) ^ 2 = 0 := by simpa [evalPair, monomialForm, mkPair_zero, x0] using congrFun h0 0
    apply hu; funext i; fin_cases i
    · exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_left hc)
    · exact eq_zero_of_pow_eq_zero h1
  have hnot_cop_x02_0 : ¬ CoprimePair (mkPair (x0 ^ 2) 0) := by
    intro hc; apply hc (![0, 1] : I → ℂ) (by intro h; have := congrFun h 1; simp at this)
    funext i; fin_cases i <;> simp [evalPair, mkPair_zero, mkPair_one, x0]
  have hnot_cop_x0x1_0 : ¬ CoprimePair (mkPair (x0 * x1) 0) := by
    intro hc; apply hc (![0, 1] : I → ℂ) (by intro h; have := congrFun h 1; simp at this)
    funext i; fin_cases i <;> simp [evalPair, mkPair_zero, mkPair_one, x0, x1]
  have hnot_cop_x02_x0x1 : ¬ CoprimePair (mkPair (x0 ^ 2) (x0 * x1)) := by
    intro hc; apply hc (![0, 1] : I → ℂ) (by intro h; have := congrFun h 1; simp at this)
    funext i; fin_cases i <;> simp [evalPair, mkPair_zero, mkPair_one, x0, x1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    by_cases hcop : CoprimePair v
    · right; right; right; right
      rcases coprime_orbit_classification le_rfl hv hcop with hmon | ⟨w, hw, _⟩
      · exact hmon
      · exact (not_isNormalForm_two w hw).elim
    · by_cases hv0 : v = mkPair 0 0
      · left; rw [hv0]; exact refl_orbit _
      · by_cases hW : wronskian v = 0
        · -- Linearly dependent, nonzero
          obtain ⟨α, β, hαβ, hdep⟩ := (wronskian_eq_zero_iff_dep (by omega) hv).mp hW
          -- Find A with A.det = 1 killing second component: row 1 is (α, β)
          have hu_ne : ![α, β] ≠ (0 : I → ℂ) := by
            intro h0; rcases hαβ with h | h
            · have := congrFun h0 0; simp [h] at this
            · have := congrFun h0 1; simp [h] at this
          obtain ⟨A₁, hA₁det, hA₁e0⟩ := sl2_e0_to_vec hu_ne
          -- Take A = !![A₁ 1 1, -A₁ 0 1; A₁ 0 0, A₁ 1 0]? Wait: we want row 1 of A to be (α, β)!
          -- Even simpler: let A = !![-A₁ 1 1, A₁ 0 1; α, β] -> det = -A₁ 1 1 * β - A₁ 0 1 * α...
          -- From A₁ * (![1, 0] : I → ℂ) = ![α, β], we have A₁ 0 0 = α and A₁ 1 0 = β, so A₁.det = α * A₁ 1 1 - A₁ 0 1 * β = 1!
          -- Take A = !![A₁ 1 1, -A₁ 0 1; -β, α]? No, row 1 * (v0, v1) = α v0 + β v1!
          -- So take A = !![A₁ 0 1, A₁ 1 1; α, β]? Wait: det = A₁ 0 1 * β - A₁ 1 1 * α = -1!
          -- So take A = !![-A₁ 0 1, -A₁ 1 1; α, β] -> det = -A₁ 0 1 * β + A₁ 1 1 * α = 1!!
          have hA100 : A₁ 0 0 = α := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hA₁e0 0
          have hA110 : A₁ 1 0 = β := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hA₁e0 1
          let A : Mat := !![-A₁ 0 1, -A₁ 1 1; α, β]
          have hAdet : A.det = 1 := by
            have hdet1 : α * A₁ 1 1 - A₁ 0 1 * β = 1 := by
              rw [← hA100, ← hA110]; simpa [Matrix.det_fin_two] using hA₁det
            simp only [A, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
            linear_combination hdet1
          let v₁ := change A 1 v
          have hv₁_orb : v₁ ∈ orbit v := ⟨A, 1, hAdet, Matrix.det_one, rfl⟩
          have hv₁_1 : v₁ 1 = 0 := by
            dsimp only [v₁]
            rw [change_one_right]
            simp only [A, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
            exact hdep
          have hv₁_0_ne : v₁ 0 ≠ 0 := by
            intro h0
            apply hpair_zero_not hv0
            have : v₁ = mkPair 0 0 := pair_ext h0 hv₁_1
            rw [← this]; exact hv₁_orb
          have hv₁_hom : IsHomog 2 v₁ := isHomog_change hv A 1
          -- Find a nonzero root u of v₁ 0, send (![0, 1] : I → ℂ) to u so x0 ∣ v₂ 0
          obtain ⟨u, hu, hu0⟩ := exists_nonzero_root_of_isHomogeneous (by omega : 1 ≤ 2) (hv₁_hom 0)
          obtain ⟨B₁, hB₁det, hB₁e0⟩ := sl2_e0_to_vec hu
          let B₂ : Mat := B₁ * (!![0, 1; -1, 0] : Mat)
          have hB₂det : B₂.det = 1 := by simp [B₂, Matrix.det_mul, hB₁det, Matrix.det_fin_two]
          have hB₂e1 : B₂.mulVec (![0, 1] : I → ℂ) = u := by
            dsimp only [B₂]; rw [← hB₁e0, ← Matrix.mulVec_mulVec]
            congr 1; funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          let v₂ := change 1 B₂ v₁
          have hv₂_orb : v₂ ∈ orbit v := trans_orbit hv₁_orb ⟨1, B₂, Matrix.det_one, hB₂det, rfl⟩
          have hv₂_hom : IsHomog 2 v₂ := isHomog_change hv₁_hom 1 B₂
          have hv₂_1 : v₂ 1 = 0 := by simp [v₂, change, hv₁_1]
          have hv₂_0_ne : v₂ 0 ≠ 0 := by
            intro h0; apply hpair_zero_not hv0
            have hEq0 : v₂ = mkPair 0 0 := pair_ext h0 hv₂_1; rw [← hEq0]; exact hv₂_orb
          have h01 : aeval (![0, 1] : I → ℂ) (v₂ 0) = 0 := by
            change evalPair v₂ (![0, 1] : I → ℂ) 0 = 0
            rw [evalPair_change, Matrix.one_mulVec, hB₂e1]; exact hu0
          have hc0 : (dehomog (v₂ 0)).coeff 0 = 0 := by
            rw [Polynomial.coeff_zero_eq_eval_zero, eval_dehomog]; exact h01
          let a := (dehomog (v₂ 0)).coeff 2
          let b := (dehomog (v₂ 0)).coeff 1
          have hv₂_0_eq : v₂ 0 = C a * x0 ^ 2 + C b * x0 * x1 := by
            apply eq_of_dehomog_eq (hv₂_hom 0)
              ((IsHomogeneous.C_mul (by simpa [x0] using (isHomogeneous_X ℂ (0 : I)).pow 2) a).add
                (by have h1 : (C b * x0).IsHomogeneous 1 := (isHomogeneous_X ℂ (0 : I)).C_mul b
                    exact h1.mul (isHomogeneous_X ℂ (1 : I))))
            ext k
            simp only [map_add, map_mul, map_pow, dehomog_C, dehomog_x0, dehomog_x1, mul_one,
              Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
            by_cases hk : 2 < k
            · rw [dehomog_coeff_of_isHomogeneous (hv₂_hom 0) k hk]
              have h1 : k ≠ 2 := by omega
              have h2 : k ≠ 1 := by omega
              simp [h1, h2, Ne.symm h1, Ne.symm h2]
            · interval_cases k <;> simp [a, b, hc0]
          by_cases hb : b = 0
          · right; left
            have ha : a ≠ 0 := by
              intro ha0; apply hv₂_0_ne; rw [hv₂_0_eq, ha0, hb]; simp
            let A' : Mat := !![a⁻¹, 0; 0, a]
            have hA'det : A'.det = 1 := by simp [A', Matrix.det_fin_two, inv_mul_cancel₀ ha]
            have hEq : change A' 1 v₂ = mkPair (x0 ^ 2) 0 := by
              apply pair_ext
              · rw [change_one_right]
                simp only [A', hv₂_0_eq, hv₂_1, hb, map_zero, zero_mul, add_zero,
                  Fin.sum_univ_two, mkPair_zero, Matrix.of_apply, Matrix.cons_val',
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
                rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
              · simp [change, A', hv₂_1, mkPair_one]
            exact trans_orbit hv₂_orb ⟨A', 1, hA'det, Matrix.det_one, hEq⟩
          · right; right; left
            let A' : Mat := !![b⁻¹, 0; 0, b]
            let B' : Mat := !![1, 0; -a / b, 1]
            have hA'det : A'.det = 1 := by simp [A', Matrix.det_fin_two, inv_mul_cancel₀ hb]
            have hB'det : B'.det = 1 := by simp [B', Matrix.det_fin_two]
            have hEq : change A' B' v₂ = mkPair (x0 * x1) 0 := by
              apply pair_ext
              · simp only [change, A', B', hv₂_0_eq, hv₂_1, Fin.sum_univ_two, map_add, map_mul,
                  map_pow, aeval_C, algebraMap_eq, x0, x1, aeval_X, map_zero,
                  zero_mul, add_zero, map_one, one_mul, mkPair_zero, Matrix.of_apply,
                  Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
                  Matrix.head_fin_const]
                have hinner : C a * (X (0 : I) : MvPolynomial I ℂ) ^ 2 + C b * X (0 : I) * (C (-a / b) * X (0 : I) + X (1 : I)) = C b * (X (0 : I) * X (1 : I)) := by
                  have : (C b : MvPolynomial I ℂ) * C (-a / b) = -C a := by
                    rw [← map_mul, mul_div_cancel₀ _ hb, map_neg]
                  calc C a * (X (0 : I) : MvPolynomial I ℂ) ^ 2 + C b * X (0 : I) * (C (-a / b) * X (0 : I) + X (1 : I))
                      = (C a + C b * C (-a / b)) * X (0 : I) ^ 2 + C b * (X (0 : I) * X (1 : I)) := by ring
                    _ = C b * (X (0 : I) * X (1 : I)) := by rw [this, add_neg_cancel, zero_mul, zero_add]
                rw [hinner, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hb, map_one, one_mul]
              · simp [change, A', hv₂_1, mkPair_one]
            exact trans_orbit hv₂_orb ⟨A', B', hA'det, hB'det, hEq⟩
        · -- Linearly independent (wronskian ≠ 0), not coprime!
          right; right; right; left
          unfold CoprimePair at hcop
          push_neg at hcop
          obtain ⟨u, hu, hu0⟩ := hcop
          obtain ⟨B₁, hB₁det, hB₁e0⟩ := sl2_e0_to_vec hu
          let B₂ : Mat := B₁ * (!![0, 1; -1, 0] : Mat)
          have hB₂det : B₂.det = 1 := by simp [B₂, Matrix.det_mul, hB₁det, Matrix.det_fin_two]
          have hB₂e1 : B₂.mulVec (![0, 1] : I → ℂ) = u := by
            dsimp only [B₂]; rw [← hB₁e0, ← Matrix.mulVec_mulVec]
            congr 1; funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          let v₁ := change 1 B₂ v
          have hv₁_orb : v₁ ∈ orbit v := ⟨1, B₂, Matrix.det_one, hB₂det, rfl⟩
          have hv₁_hom : IsHomog 2 v₁ := isHomog_change hv 1 B₂
          have hv₁_01 : evalPair v₁ (![0, 1] : I → ℂ) = 0 := by
            rw [evalPair_change, Matrix.one_mulVec, hB₂e1]; exact hu0
          have hc0_0 : (dehomog (v₁ 0)).coeff 0 = 0 := by
            rw [Polynomial.coeff_zero_eq_eval_zero, eval_dehomog]; exact congrFun hv₁_01 0
          have hc0_1 : (dehomog (v₁ 1)).coeff 0 = 0 := by
            rw [Polynomial.coeff_zero_eq_eval_zero, eval_dehomog]; exact congrFun hv₁_01 1
          let a := (dehomog (v₁ 0)).coeff 2
          let b := (dehomog (v₁ 0)).coeff 1
          let c := (dehomog (v₁ 1)).coeff 2
          let e := (dehomog (v₁ 1)).coeff 1
          have hv₁_0_eq : v₁ 0 = x0 * (C a * x0 + C b * x1) := by
            apply eq_of_dehomog_eq (hv₁_hom 0)
              ((isHomogeneous_X ℂ (0 : I)).mul
                (((isHomogeneous_X ℂ (0 : I)).C_mul a).add ((isHomogeneous_X ℂ (1 : I)).C_mul b)))
            ext k
            simp only [map_mul, map_add, dehomog_C, dehomog_x0, dehomog_x1, dehomog_X0, dehomog_X1, mul_one, mul_add,
              Polynomial.coeff_add, Polynomial.coeff_C_mul]
            by_cases hk : 2 < k
            · rw [dehomog_coeff_of_isHomogeneous (hv₁_hom 0) k hk]
              have h1 : k ≠ 2 := by omega
              have h2 : k ≠ 1 := by omega
              have : Polynomial.X * (Polynomial.C a * Polynomial.X) = Polynomial.C a * Polynomial.X ^ 2 := by ring
              rw [this, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_mul_C,
                Polynomial.coeff_X]
              simp [h1, h2, Ne.symm h1, Ne.symm h2]
            · have : Polynomial.X * (Polynomial.C a * Polynomial.X) = Polynomial.C a * Polynomial.X ^ 2 := by ring
              rw [this, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_mul_C,
                Polynomial.coeff_X]
              interval_cases k <;> simp [a, b, hc0_0]
          have hv₁_1_eq : v₁ 1 = x0 * (C c * x0 + C e * x1) := by
            apply eq_of_dehomog_eq (hv₁_hom 1)
              ((isHomogeneous_X ℂ (0 : I)).mul
                (((isHomogeneous_X ℂ (0 : I)).C_mul c).add ((isHomogeneous_X ℂ (1 : I)).C_mul e)))
            ext k
            simp only [map_mul, map_add, dehomog_C, dehomog_x0, dehomog_x1, dehomog_X0, dehomog_X1, mul_one, mul_add,
              Polynomial.coeff_add, Polynomial.coeff_C_mul]
            have : Polynomial.X * (Polynomial.C c * Polynomial.X) = Polynomial.C c * Polynomial.X ^ 2 := by ring
            rw [this, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_mul_C,
              Polynomial.coeff_X]
            by_cases hk : 2 < k
            · rw [dehomog_coeff_of_isHomogeneous (hv₁_hom 1) k hk]
              have h1 : k ≠ 2 := by omega
              have h2 : k ≠ 1 := by omega
              simp [h1, h2, Ne.symm h1, Ne.symm h2]
            · interval_cases k <;> simp [c, e, hc0_1]
          let D : ℂ := a * e - b * c
          have hD : D ≠ 0 := by
            intro hD0
            apply hW
            apply hW_zero_pres (v := v₁) _ (symm_orbit hv₁_orb)
            rw [wronskian_eq_zero_iff_dep (by omega) hv₁_hom]
            by_cases hab : a ≠ 0 ∨ b ≠ 0
            · rcases hab with ha | hb
              · refine ⟨c, -a, Or.inr (neg_ne_zero.mpr ha), ?_⟩
                rw [hv₁_0_eq, hv₁_1_eq]
                have hbc : c * b - a * e = 0 := by linear_combination -hD0
                calc C c * (x0 * (C a * x0 + C b * x1)) + C (-a) * (x0 * (C c * x0 + C e * x1))
                    = C (c * b - a * e) * (x0 * x1) := by simp [map_sub, map_mul, map_neg]; ring
                  _ = 0 := by rw [hbc, map_zero, zero_mul]
              · refine ⟨e, -b, Or.inr (neg_ne_zero.mpr hb), ?_⟩
                rw [hv₁_0_eq, hv₁_1_eq]
                calc C e * (x0 * (C a * x0 + C b * x1)) + C (-b) * (x0 * (C c * x0 + C e * x1))
                    = C (a * e - b * c) * x0 ^ 2 := by simp [map_sub, map_mul, map_neg]; ring
                  _ = 0 := by rw [show a * e - b * c = 0 from hD0, map_zero, zero_mul]
            · push_neg at hab
              refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
              simp [hv₁_0_eq, hab.1, hab.2]
          obtain ⟨t, ht⟩ := exists_sq_eq D⁻¹
          have ht_ne : t ≠ 0 := by
            intro h0; rw [h0, zero_pow (by norm_num)] at ht; exact inv_ne_zero hD ht.symm
          let A' : Mat := !![e, -b; -c / D, a / D]
          let B' : Mat := !![t, 0; 0, t⁻¹]
          have hA'det : A'.det = 1 := by
            simp only [A', Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
            field_simp [hD]; dsimp only [D]; ring
          have hB'det : B'.det = 1 := by simp [B', Matrix.det_fin_two, mul_inv_cancel₀ ht_ne]
          have hEq : change A' B' v₁ = mkPair (x0 ^ 2) (x0 * x1) := by
            have hA1 : change A' 1 v₁ = mkPair (C D * x0 ^ 2) (x0 * x1) := by
              apply pair_ext
              · rw [change_one_right]
                simp only [A', hv₁_0_eq, hv₁_1_eq, Fin.sum_univ_two, mkPair_zero,
                  Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.head_cons, Matrix.head_fin_const]
                simp only [D, map_sub, map_mul, map_neg]; ring
              · rw [change_one_right]
                simp only [A', hv₁_0_eq, hv₁_1_eq, Fin.sum_univ_two, mkPair_one,
                  Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.head_cons, Matrix.head_fin_const]
                have h1 : C (-c / D) * (x0 * (C a * x0 + C b * x1)) +
                    C (a / D) * (x0 * (C c * x0 + C e * x1)) =
                    C ((-c / D) * a + (a / D) * c) * x0 ^ 2 +
                    C ((-c / D) * b + (a / D) * e) * (x0 * x1) := by
                  simp [map_add, map_mul]; ring
                have hc0 : (-c / D) * a + (a / D) * c = 0 := by field_simp [hD]; ring
                have hc1 : (-c / D) * b + (a / D) * e = 1 := by field_simp [hD]; dsimp only [D]; ring
                rw [h1, hc0, hc1, map_zero, map_one, zero_mul, one_mul, zero_add]
            have hstep : change A' B' v₁ = change 1 B' (change A' 1 v₁) :=
              ((change_mul 1 B' A' 1 v₁).trans (by rw [Matrix.one_mul, Matrix.one_mul])).symm
            rw [hstep, hA1]
            apply pair_ext
            · simp only [change, B', mkPair_zero, mkPair_one, Fin.sum_univ_two, Matrix.one_apply,
                ↓reduceIte, show (0 : I) ≠ 1 by decide, map_one, one_mul, map_zero, zero_mul,
                add_zero, map_mul, map_pow, aeval_C, algebraMap_eq, x0, x1, aeval_X,
                Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.head_cons, Matrix.head_fin_const]
              rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul, ht, mul_inv_cancel₀ hD, map_one, one_mul]
            · simp only [change, B', mkPair_zero, mkPair_one, Fin.sum_univ_two, Matrix.one_apply,
                ↓reduceIte, show (1 : I) ≠ 0 by decide, map_one, one_mul, map_zero, zero_mul,
                zero_add, add_zero, map_mul, aeval_X, x0, x1, Matrix.of_apply, Matrix.cons_val',
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
              calc (C t * (X (0 : I) : MvPolynomial I ℂ)) * (C t⁻¹ * X (1 : I)) = C (t * t⁻¹) * (X (0 : I) * X (1 : I)) := by simp [map_mul]; ring
                _ = X (0 : I) * X (1 : I) := by rw [mul_inv_cancel₀ ht_ne, map_one, one_mul]
          exact trans_orbit hv₁_orb ⟨A', B', hA'det, hB'det, hEq⟩
  · apply hpair_zero_not; intro h
    have := congrArg (aeval (![1, 0] : I → ℂ)) (congrFun h 0); simp [mkPair_zero, x0] at this
  · apply hpair_zero_not; intro h
    have := congrArg (aeval (![1, 1] : I → ℂ)) (congrFun h 0); simp [mkPair_zero, x0, x1] at this
  · apply hpair_zero_not; intro h
    have := congrArg (aeval (![1, 0] : I → ℂ)) (congrFun h 0); simp [mkPair_zero, x0] at this
  · -- mkPair (x0 ^ 2) 0 ∉ orbit (mkPair (x0 * x1) 0)
    rintro ⟨A, B, hA, hB, hEq⟩
    -- mkPair (x0 * x1) 0 vanishes at two linearly independent vectors (![1, 0] : I → ℂ) and (![0, 1] : I → ℂ)
    -- so mkPair (x0 ^ 2) 0 must vanish at B⁻¹ *ᵥ (![1, 0] : I → ℂ) and B⁻¹ *ᵥ (![0, 1] : I → ℂ)
    have hzero : ∀ u : I → ℂ, evalPair (mkPair (x0 * x1) 0) u = 0 →
        evalPair (mkPair (x0 ^ 2) 0) (B⁻¹.mulVec u) = 0 := by
      intro u hu
      rw [← hEq, evalPair_change, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv B (by simp [hB]), Matrix.one_mulVec, hu, Matrix.mulVec_zero]
    have hz1 := congrFun (hzero (![1, 0] : I → ℂ) (by funext i; fin_cases i <;> simp [evalPair, mkPair_zero, mkPair_one, x0, x1])) 0
    have hz2 := congrFun (hzero (![0, 1] : I → ℂ) (by funext i; fin_cases i <;> simp [evalPair, mkPair_zero, mkPair_one, x0, x1])) 0
    simp only [evalPair, mkPair_zero, map_pow, x0, aeval_X, Pi.zero_apply] at hz1 hz2
    have h01 : (B⁻¹.mulVec (![1, 0] : I → ℂ)) 0 = 0 := eq_zero_of_pow_eq_zero hz1
    have h02 : (B⁻¹.mulVec (![0, 1] : I → ℂ)) 0 = 0 := eq_zero_of_pow_eq_zero hz2
    have hdet : det2 (B⁻¹.mulVec (![1, 0] : I → ℂ)) (B⁻¹.mulVec (![0, 1] : I → ℂ)) = 1 := by
      rw [det2_mulVec, Matrix.det_nonsing_inv, hB]; simp [det2]
    simp [det2, h01, h02] at hdet
  · intro horb; exact hW_x02_x0x1 (hW_zero_pres hW_x02_0 (symm_orbit horb))
  · intro horb; exact hW_x02_x0x1 (hW_zero_pres hW_x0x1_0 (symm_orbit horb))
  · intro c hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply hpair_zero_not; intro h
      have := congrArg (aeval (![0, 1] : I → ℂ)) (congrFun h 1); simp [monomialForm, mkPair_one, x1] at this
    · intro horb; exact hnot_cop_x02_0 (coprime_of_mem_orbit (hcop_mon2 c hc) horb)
    · intro horb; exact hnot_cop_x0x1_0 (coprime_of_mem_orbit (hcop_mon2 c hc) horb)
    · intro horb; exact hnot_cop_x02_x0x1 (coprime_of_mem_orbit (hcop_mon2 c hc) horb)
  · intro c₁ c₂ hc₁ hc₂
    rw [monomial_equiv le_rfl hc₁ hc₂]
    have hev : Even (2 : ℕ) := ⟨1, rfl⟩
    simp [hev, sq_eq_sq_iff_eq_or_eq_neg]

end
end OMA.P_mo_453356_c3

open OMA.S_mo_453356_c3 OMA.P_mo_453356_c3

theorem OMA.solution : type_of% @OMA.S_mo_453356_c3.main := by
  refine ⟨degree0_main, degree1_main, degree2_main, ?_⟩
  intro d hd
  refine ⟨exists_normalForm hd, normalParam_bijection hd, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv hc
    exact coprime_orbit_classification (by omega) hv hc
  · intro c hc w hw
    exact monomial_disjoint_normal (by omega) hc hw
  · intro c₁ c₂ hc₁ hc₂
    exact monomial_equiv (by omega) hc₁ hc₂
  · intro v w hv hw
    exact normalEquiv_iff (by omega) hv hw
  · intro v hv
    exact normalForm_orbit_finite hd hv
