import OMAStatements.S_mo_265382_c3

/-!
Proof of `OMA.S_mo_265382_c3.main`.
Uses the basis-determinant spanning argument (also used in `mo-265382-c2`) together with
Vandermonde and resultant identities for Part 1, Galois/CM automorphism counting for Part 2,
and the explicit non-Galois quartic CM field `ℚ[X]/(X^4 + 2X^2 + 5X + 11)` for Part 3.
-/

namespace OMA.P_mo_265382_c3

open Polynomial OMA.S_mo_265382_c3

-- ==================== PART 1 ====================

private lemma double_prod_symm {n : ℕ} {R : Type*} [CommRing R] (F : Fin n → Fin n → R)
    (hF : ∀ i j, F i j = F j i) :
    (∏ i : Fin n, ∏ j : Fin n, F i j) =
    (∏ i : Fin n, F i i) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, F i j) ^ 2 := by
  have hpart : ∀ i : Fin n,
      (∏ j : Fin n, F i j) = F i i * (∏ j ∈ Finset.Ioi i, F i j) * (∏ j ∈ Finset.Iio i, F i j) := by
    intro i
    have huniv : (Finset.univ : Finset (Fin n)) =
        insert i (Finset.Ioi i ∪ Finset.Iio i) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio, true_iff]
      rcases lt_trichotomy j i with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have hdisj1 : i ∉ Finset.Ioi i ∪ Finset.Iio i := by simp
    have hdisj2 : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj1 hj2
      exact lt_asymm hj1 hj2
    rw [huniv, Finset.prod_insert hdisj1, Finset.prod_union hdisj2, mul_assoc]
  simp_rw [hpart, Finset.prod_mul_distrib]
  have hswap : (∏ i : Fin n, ∏ j ∈ Finset.Iio i, F i j) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, F i j := by
    have h1 : (∏ i : Fin n, ∏ j ∈ Finset.Iio i, F i j) =
        ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1), F p.1 p.2 := by
      rw [Finset.prod_sigma']
      refine Finset.prod_bij (fun (p : Σ _ : Fin n, Fin n) _ => (p.1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hp
        simp [hp]
      · intro a _ b _ h; cases a; cases b; cases h; rfl
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩
      · intro _ _; rfl
    have h2 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, F i j) =
        ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), F p.1 p.2 := by
      rw [Finset.prod_sigma']
      refine Finset.prod_bij (fun (p : Σ _ : Fin n, Fin n) _ => (p.1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
        simp [hp]
      · intro a _ b _ h; cases a; cases b; cases h; rfl
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩
      · intro _ _; rfl
    rw [h1, h2]
    refine Finset.prod_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro a _ b _ h; cases a; cases b; cases h; rfl
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(p.2, p.1), by simp [hp], rfl⟩
    · intro p _; exact hF p.1 p.2
  rw [hswap, sq, mul_assoc]

private lemma eval_root_of_poly_rel {K L : Type*} [Field K] [CharZero K] [Field L]
    {p : K} (hp : IsIntegral ℤ p) (b : ℤ) {n : ℕ} (j : ℕ) (c : Fin n → ℤ)
    (hrel : (p ^ 2 + ((b - 1 : ℤ) : K) * p) ^ j = ∑ i : Fin n, (c i : K) * p ^ (i : ℕ))
    {x : L} (hx : ((minpoly ℤ p).map (Int.castRingHom L)).eval x = 0) :
    (x ^ 2 + ((b - 1 : ℤ) : L) * x) ^ j = ∑ i : Fin n, x ^ (i : ℕ) * (c i : L) := by
  let Q : ℤ[X] := (X ^ 2 + C (b - 1) * X) ^ j - ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
  have hQp : aeval p Q = 0 := by
    simp only [Q, map_sub, map_pow, map_add, map_mul, map_sum, Polynomial.aeval_X,
      map_intCast, eq_intCast]
    push_cast at hrel ⊢
    rw [sub_eq_zero]
    exact hrel
  have hdvd : minpoly ℤ p ∣ Q := minpoly.isIntegrallyClosed_dvd hp hQp
  have hdvdL : (minpoly ℤ p).map (Int.castRingHom L) ∣ Q.map (Int.castRingHom L) :=
    Polynomial.map_dvd (Int.castRingHom L) hdvd
  have hQL : (Q.map (Int.castRingHom L)).eval x = 0 := by
    rcases hdvdL with ⟨q', hq'⟩
    rw [hq', Polynomial.eval_mul, hx, zero_mul]
  have hQL_exp : (Q.map (Int.castRingHom L)).eval x =
      (x ^ 2 + ((b - 1 : ℤ) : L) * x) ^ j - ∑ i : Fin n, (c i : L) * x ^ (i : ℕ) := by
    simp [Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_sum, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_finsetSum]
  rw [hQL_exp, sub_eq_zero] at hQL
  rw [hQL]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma mem_adjoin_quad_of_resultant {K : Type} [Field K] [CharZero K]
    {p : K} (hp : IsIntegral ℤ p) (b : ℤ)
    (hres : ResultantUnitCond (minpoly ℤ p) b) :
    p ∈ Algebra.adjoin ℤ ({p ^ 2 + ((b - 1 : ℤ) : K) * p} : Set K) := by
  set g : ℤ[X] := minpoly ℤ p with hg_def
  set r : K := p ^ 2 + ((b - 1 : ℤ) : K) * p with hr_def
  set A := Algebra.adjoin ℤ ({p} : Set K)
  let pb := Algebra.adjoin.powerBasis' hp
  have hdim : pb.dim = g.natDegree := Algebra.adjoin.powerBasis'_dim hp
  have hp_mem : p ∈ A := Algebra.subset_adjoin (Set.mem_singleton p)
  have hr_mem : r ∈ A := by
    rw [hr_def]
    exact A.add_mem (A.pow_mem hp_mem 2) (A.mul_mem (A.algebraMap_mem (b - 1)) hp_mem)
  let rA : A := ⟨r, hr_mem⟩
  let M : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := fun i j => pb.basis.repr (rA ^ (j : ℕ)) i
  let d : ℤ := pb.basis.det (fun j : Fin pb.dim => rA ^ (j : ℕ))
  have hd_eq : d = M.det := rfl
  let L := AlgebraicClosure ℚ
  let φ : ℤ →+* L := Int.castRingHom L
  have hφ_inj : Function.Injective φ := Int.cast_injective
  let gQ : ℚ[X] := g.map (algebraMap ℤ ℚ)
  have hgQ_eq : gQ = minpoly ℚ p :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) hp).symm
  have hg_monic : g.Monic := minpoly.monic hp
  let gL : L[X] := g.map φ
  have hgL_monic : gL.Monic := hg_monic.map φ
  have hgL_deg : gL.natDegree = g.natDegree := hg_monic.natDegree_map φ
  have hgL_splits : gL.Splits := IsAlgClosed.splits gL
  have hgL_sep : gL.Separable := by
    have hsepQ : gQ.Separable := by
      rw [hgQ_eq]
      exact (minpoly.irreducible (hp.tower_top (A := ℚ))).separable
    have hcomp : gL = gQ.map (algebraMap ℚ L) := by
      simp only [gL, gQ, Polynomial.map_map]
      congr 1
    rw [hcomp]
    exact hsepQ.map
  have hroots_card : gL.roots.card = pb.dim := by
    rw [hdim, ← hgL_deg, ← hgL_splits.natDegree_eq_card_roots]
  have hlist_len : gL.roots.toList.length = pb.dim := by
    rw [Multiset.length_toList, hroots_card]
  let v : Fin pb.dim → L := fun i => gL.roots.toList[i.1]'(by omega)
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hnodup : gL.roots.toList.Nodup :=
      Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact Polynomial.nodup_roots hgL_sep)
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hij
    exact Fin.ext hidx
  have hv_roots : gL.roots = (Finset.univ : Finset (Fin pb.dim)).val.map v := by
    have h1 : gL.roots = (gL.roots.toList : Multiset L) := (Multiset.coe_toList gL.roots).symm
    have h2 : gL.roots.toList = List.ofFn v := by
      apply List.ext_getElem
      · simp [hlist_len]
      · intro i hi1 hi2
        simp [v]
    rw [h1, h2, List.ofFn_eq_map]
    rfl
  have hv_eval : ∀ k : Fin pb.dim, gL.eval (v k) = 0 := by
    intro k
    have hmem : v k ∈ gL.roots := by
      rw [hv_roots]
      exact Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
    exact (Polynomial.mem_roots hgL_monic.ne_zero).mp hmem
  let w : Fin pb.dim → L := fun k => (v k) ^ 2 + φ (b - 1) * v k
  have hmat : Matrix.vandermonde w = Matrix.vandermonde v * M.map φ := by
    ext k j
    simp only [Matrix.vandermonde_apply, Matrix.mul_apply, Matrix.map_apply]
    have hrel : (p ^ 2 + ((b - 1 : ℤ) : K) * p) ^ (j : ℕ) =
        ∑ i : Fin pb.dim, (M i j : K) * p ^ (i : ℕ) := by
      have hrepr : rA ^ (j : ℕ) = ∑ i : Fin pb.dim, M i j • pb.basis i := by
        simpa [M] using (pb.basis.sum_repr (rA ^ (j : ℕ))).symm
      calc (p ^ 2 + ((b - 1 : ℤ) : K) * p) ^ (j : ℕ)
          = ((rA ^ (j : ℕ) : A) : K) := by simp [rA, r]
        _ = ((∑ i : Fin pb.dim, M i j • pb.basis i : A) : K) := by rw [hrepr]
        _ = ∑ i : Fin pb.dim, ((M i j • pb.basis i : A) : K) := AddSubmonoidClass.coe_finsetSum _ _
        _ = ∑ i : Fin pb.dim, (M i j : K) * p ^ (i : ℕ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [SetLike.val_smul, zsmul_eq_mul, pb.basis_eq_pow, Subalgebra.coe_pow,
            Algebra.adjoin.powerBasis'_gen hp]
    exact eval_root_of_poly_rel hp b (j : ℕ) (fun i => M i j) hrel (hv_eval k)
  have hdet_mat := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_vandermonde, Matrix.det_vandermonde,
    show (M.map ⇑φ).det = φ M.det from (RingHom.map_det φ M).symm] at hdet_mat
  have hdet_w :
      (∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, (w j - w i)) =
      (∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, (v j - v i)) *
      (∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, (v j + v i + φ (b - 1))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [w]
    ring
  rw [hdet_w] at hdet_mat
  have hdet_v_ne : (∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, (v j - v i)) ≠ 0 := by
    rw [← Matrix.det_vandermonde]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hd_prod : φ d = ∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, (v j + v i + φ (b - 1)) := by
    rw [hd_eq]
    exact (mul_left_cancel₀ hdet_v_ne hdet_mat).symm
  set h : ℤ[X] := C ((-1 : ℤ) ^ g.natDegree) * g.comp (-X - C (b - 1))
  set l : ℤ[X] := C 2 * X + C (b - 1)
  have hl_deg : l.natDegree = 1 := by
    dsimp [l]; compute_degree!
  have hlL_deg : (l.map φ).natDegree ≤ 1 := by
    calc (l.map φ).natDegree ≤ l.natDegree := Polynomial.natDegree_map_le
    _ = 1 := hl_deg
  have hres_l : φ (g.resultant l) = ∏ i : Fin pb.dim, (2 * v i + φ (b - 1)) := by
    have h1 : φ (g.resultant l) = gL.resultant (l.map φ) gL.natDegree 1 := by
      rw [hgL_deg]
      change φ (g.resultant l g.natDegree l.natDegree) = _
      rw [hl_deg]
      exact (Polynomial.resultant_map_map g l g.natDegree 1 φ).symm
    rw [h1, Polynomial.resultant_eq_prod_eval gL (l.map φ) 1 hlL_deg hgL_splits,
      hgL_monic.leadingCoeff, one_pow, one_mul, hv_roots, Multiset.map_map]
    change (Finset.univ.val.map (fun i => (l.map φ).eval (v i))).prod = _
    rw [Finset.prod_eq_multiset_prod]
    congr 1
    refine Multiset.map_congr rfl fun i _ => ?_
    simp [l, φ]
  have hh_deg : h.natDegree = g.natDegree := by
    have hneg_eq : (-X - C (b - 1) : ℤ[X]) = C (-1 : ℤ) * X + C (-(b - 1)) := by
      simp [sub_eq_add_neg]
    have hneg : (-X - C (b - 1) : ℤ[X]).natDegree = 1 := by
      rw [hneg_eq]; compute_degree!
    have hcomp_lead : (g.comp (-X - C (b - 1))).leadingCoeff = (-1 : ℤ) ^ g.natDegree := by
      have hlin_lead : (-X - C (b - 1) : ℤ[X]).leadingCoeff = -1 := by
        rw [Polynomial.leadingCoeff, hneg, hneg_eq]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C]
        norm_num
      rw [Polynomial.leadingCoeff_comp (by rw [hneg]; omega), hg_monic.leadingCoeff, one_mul,
        hlin_lead]
    have hcomp_deg : (g.comp (-X - C (b - 1))).natDegree = g.natDegree := by
      rw [Polynomial.natDegree_comp, hneg, mul_one]
    have hmul_ne : ((-1 : ℤ) ^ g.natDegree) * (g.comp (-X - C (b - 1))).leadingCoeff ≠ 0 := by
      rw [hcomp_lead, ← sq, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [show h = C ((-1 : ℤ) ^ g.natDegree) * g.comp (-X - C (b - 1)) from rfl,
      Polynomial.natDegree_C_mul_of_mul_ne_zero hmul_ne, hcomp_deg]
  have hhL_deg : (h.map φ).natDegree ≤ gL.natDegree := by
    rw [hgL_deg, ← hh_deg]
    exact Polynomial.natDegree_map_le
  have hres_h : φ (g.resultant h) =
      ∏ i : Fin pb.dim, ∏ j : Fin pb.dim, (v i + v j + φ (b - 1)) := by
    have h1 : φ (g.resultant h) = gL.resultant (h.map φ) gL.natDegree gL.natDegree := by
      rw [hgL_deg]
      change φ (g.resultant h g.natDegree h.natDegree) = _
      rw [hh_deg]
      exact (Polynomial.resultant_map_map g h g.natDegree g.natDegree φ).symm
    rw [h1, Polynomial.resultant_eq_prod_eval gL (h.map φ) gL.natDegree hhL_deg hgL_splits,
      hgL_monic.leadingCoeff, one_pow, one_mul, hv_roots, Multiset.map_map]
    change (Finset.univ.val.map (fun i => (h.map φ).eval (v i))).prod = _
    rw [Finset.prod_eq_multiset_prod]
    congr 1
    refine Multiset.map_congr rfl fun i _ => ?_
    have hev : (h.map φ).eval (v i) =
        (-1 : L) ^ g.natDegree * gL.eval (-v i - φ (b - 1)) := by
      simp [h, gL, Polynomial.map_mul, Polynomial.map_comp, Polynomial.eval_mul,
        Polynomial.eval_comp, Polynomial.map_sub, Polynomial.map_neg]
    rw [hev, hgL_splits.eval_eq_prod_roots_of_monic hgL_monic, hv_roots, Multiset.map_map]
    change (-1 : L) ^ g.natDegree * (Finset.univ.val.map (fun j => -v i - φ (b - 1) - v j)).prod = _
    rw [← Finset.prod_eq_multiset_prod, ← hdim]
    have hneg_prod : (∏ j : Fin pb.dim, (-v i - φ (b - 1) - v j)) =
        (-1 : L) ^ pb.dim * ∏ j : Fin pb.dim, (v i + v j + φ (b - 1)) := by
      have : ∀ j : Fin pb.dim, (-v i - φ (b - 1) - v j) = (-1 : L) * (v i + v j + φ (b - 1)) := by
        intro j; ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hneg_prod, ← mul_assoc, ← pow_add, show pb.dim + pb.dim = 2 * pb.dim by ring,
      pow_mul, neg_one_sq, one_pow, one_mul]
  have hrel : φ (g.resultant h) = φ (g.resultant l) * (φ d) ^ 2 := by
    rw [hres_h, hres_l, hd_prod]
    have hsym := double_prod_symm (fun i j : Fin pb.dim => v i + v j + φ (b - 1)) (fun i j => by ring)
    rw [hsym]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => by ring
    · congr 1
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
  rcases hres with ⟨hreq, hrne⟩
  rw [hreq] at hrel
  have hl_ne : φ (g.resultant l) ≠ 0 := by
    intro h0
    exact hrne (hφ_inj (by rw [h0, map_zero]))
  have hd_sq_L : (φ d) ^ 2 = 1 := by
    have : φ (g.resultant l) * (φ d) ^ 2 = φ (g.resultant l) * 1 := by rw [mul_one]; exact hrel.symm
    exact mul_left_cancel₀ hl_ne this
  have hd_sq : d * d = 1 := hφ_inj (by simpa [sq, map_mul] using hd_sq_L)
  have hd_unit : IsUnit d := isUnit_iff_exists_inv.mpr ⟨d, hd_sq⟩
  have hspan := (pb.basis.is_basis_iff_det.mpr hd_unit).2
  have hsub : (⊤ : Submodule ℤ A) ≤
      (Algebra.adjoin ℤ ({r} : Set K)).toSubmodule.comap A.val.toLinearMap := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change ((rA ^ (j : ℕ) : A) : K) ∈ Algebra.adjoin ℤ ({r} : Set K)
    rw [Subalgebra.coe_pow]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton r)) _
  exact hsub (show (⟨p, hp_mem⟩ : A) ∈ (⊤ : Submodule ℤ A) from trivial)

theorem part1 (K : Type) [Field K] [NumberField K] [NumberField.IsCMField K]
    (_hng : ¬ IsGalois ℚ K)
    (α β : K) (hα : IsIntegral ℤ α) (hconj : IsConjRoot ℚ α β)
    (b : ℤ) (hsum : α + β = 2 * (α * β) + (b : K))
    (hres : ResultantUnitCond (minpoly ℤ (α * β)) b) :
    Algebra.adjoin ℤ ({α, β} : Set K) = Algebra.adjoin ℤ ({α - α * β} : Set K) := by
  have hβ : IsIntegral ℤ β := by
    have h1 : minpoly ℚ β = (minpoly ℤ α).map (algebraMap ℤ ℚ) := by
      rw [← hconj, minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) hα]
    have h2 : aeval β (minpoly ℤ α) = 0 := by
      have h3 := minpoly.aeval ℚ β
      rw [h1, Polynomial.aeval_map_algebraMap] at h3
      exact h3
    exact ⟨minpoly ℤ α, minpoly.monic hα, h2⟩
  have hp : IsIntegral ℤ (α * β) := hα.mul hβ
  set p : K := α * β
  set γ : K := α - p
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro x hx
    have hquad : α ^ 2 - (2 * p + (b : K)) * α + p = 0 := by
      have : α ^ 2 - (α + β) * α + α * β = 0 := by ring
      rw [hsum] at this
      simpa [p] using this
    have hr_eq : γ ^ 2 - (b : K) * γ = p ^ 2 + ((b - 1 : ℤ) : K) * p := by
      dsimp only [γ]
      push_cast
      linear_combination hquad
    have hr_mem : p ^ 2 + ((b - 1 : ℤ) : K) * p ∈ Algebra.adjoin ℤ ({γ} : Set K) := by
      rw [← hr_eq]
      exact Subalgebra.sub_mem _
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton γ)) 2)
        (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ b)
          (Algebra.subset_adjoin (Set.mem_singleton γ)))
    have hp_mem_r : p ∈ Algebra.adjoin ℤ ({p ^ 2 + ((b - 1 : ℤ) : K) * p} : Set K) :=
      mem_adjoin_quad_of_resultant hp b hres
    have hp_mem : p ∈ Algebra.adjoin ℤ ({γ} : Set K) :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hr_mem) hp_mem_r
    have hα_mem : α ∈ Algebra.adjoin ℤ ({γ} : Set K) := by
      have : α = γ + p := by dsimp only [γ]; ring
      rw [this]
      exact Subalgebra.add_mem _ (Algebra.subset_adjoin (Set.mem_singleton γ)) hp_mem
    have hβ_mem : β ∈ Algebra.adjoin ℤ ({γ} : Set K) := by
      have : β = 2 * p + (b : K) - α := by linear_combination hsum
      rw [this]
      have h2m : (2 : K) ∈ Algebra.adjoin ℤ ({γ} : Set K) := by simp
      exact Subalgebra.sub_mem _
        (Subalgebra.add_mem _
          (Subalgebra.mul_mem _ h2m hp_mem)
          (Subalgebra.algebraMap_mem _ b))
        hα_mem
    rcases hx with rfl | rfl
    · exact hα_mem
    · exact hβ_mem
  · apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    exact Subalgebra.sub_mem _
      (Algebra.subset_adjoin (by simp))
      (Subalgebra.mul_mem _ (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp)))

-- ==================== PART 2 ====================

private lemma aut_eq_one_or_complexConj (K : Type) [Field K] [NumberField K] [NumberField.IsCMField K]
    (hng : ¬ IsGalois ℚ K) (q : ℕ) (hq : Nat.Prime q) (hfin : Module.finrank ℚ K = 2 * q)
    (τ : K ≃ₐ[ℚ] K) :
    τ = 1 ∨ τ = (NumberField.IsCMField.complexConj K).restrictScalars ℚ := by
  classical
  let σ : K ≃ₐ[ℚ] K := (NumberField.IsCMField.complexConj K).restrictScalars ℚ
  have hσ_ne : σ ≠ 1 := by
    intro h1
    apply NumberField.IsCMField.complexConj_ne_one (K := K)
    ext x
    exact congrArg (fun f : K ≃ₐ[ℚ] K => f x) h1
  have hσ_sq : σ ^ 2 = 1 := by
    ext x
    change NumberField.IsCMField.complexConj K (NumberField.IsCMField.complexConj K x) = x
    exact NumberField.IsCMField.complexConj_apply_apply K x
  have hord : orderOf σ = 2 := orderOf_eq_prime hσ_sq hσ_ne
  let H : Subgroup (K ≃ₐ[ℚ] K) := ⊤
  have hcard_eq : Nat.card H = Nat.card (K ≃ₐ[ℚ] K) := Nat.card_congr Subgroup.topEquiv.toEquiv
  have hfix : Module.finrank (IntermediateField.fixedField H) K = Nat.card (K ≃ₐ[ℚ] K) := by
    rw [← hcard_eq]
    exact IntermediateField.finrank_fixedField_eq_card H
  have hmul := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField H) K
  rw [hfix, hfin] at hmul
  have hdvd : Nat.card (K ≃ₐ[ℚ] K) ∣ 2 * q :=
    ⟨Module.finrank ℚ (IntermediateField.fixedField H), by linarith⟩
  have hne_full : Nat.card (K ≃ₐ[ℚ] K) ≠ 2 * q := by
    intro heq
    rw [heq] at hmul
    have hqpos : 0 < 2 * q := by have := hq.two_le; omega
    have hfin1 : Module.finrank ℚ (IntermediateField.fixedField H) = 1 := by nlinarith
    have hbot : IntermediateField.fixedField H = ⊥ :=
      IntermediateField.finrank_eq_one_iff.mp hfin1
    exact hng (IsGalois.of_fixedField_eq_bot ℚ K hbot)
  have h2dvd : 2 ∣ Nat.card (K ≃ₐ[ℚ] K) := by
    rw [← hord]
    exact orderOf_dvd_natCard σ
  have hcard2 : Nat.card (K ≃ₐ[ℚ] K) = 2 := by
    rcases h2dvd with ⟨m, hm⟩
    rw [hm] at hdvd hne_full
    have hmq : m ∣ q := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hdvd
    rcases hq.eq_one_or_self_of_dvd m hmq with rfl | rfl
    · omega
    · exact absurd rfl hne_full
  have : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite (K ≃ₐ[ℚ] K)
  have hfcard : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [← Nat.card_eq_fintype_card, hcard2]
  have hsub : ({1, σ} : Finset (K ≃ₐ[ℚ] K)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hσ_ne.symm, hfcard]
  have hmem : τ ∈ ({1, σ} : Finset (K ≃ₐ[ℚ] K)) := by
    rw [hsub]; exact Finset.mem_univ τ
  simpa using hmem

private lemma exists_aut_of_isConjRoot (K : Type) [Field K] [NumberField K]
    {α β : K} (hα : IsIntegral ℤ α) (hgen : IntermediateField.adjoin ℚ ({α} : Set K) = ⊤)
    (hconj : IsConjRoot ℚ α β) :
    ∃ τ : K ≃ₐ[ℚ] K, τ α = β := by
  have hαQ : IsIntegral ℚ α := hα.tower_top
  let e : IntermediateField.adjoin ℚ ({α} : Set K) ≃ₐ[ℚ] K :=
    (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  let pb : PowerBasis ℚ K := (IntermediateField.adjoin.powerBasis hαQ).map e
  have hpb_gen : pb.gen = α := by
    change e (IntermediateField.adjoin.powerBasis hαQ).gen = α
    rw [IntermediateField.adjoin.powerBasis_gen hαQ]
    rfl
  have hmin : aeval β (minpoly ℚ pb.gen) = 0 := by
    rw [hpb_gen, hconj]
    exact minpoly.aeval ℚ β
  let f : K →ₐ[ℚ] K := pb.lift β hmin
  have hbij : Function.Bijective f := by
    refine ⟨f.toRingHom.injective, ?_⟩
    exact LinearMap.surjective_of_injective (f := f.toLinearMap) f.toRingHom.injective
  refine ⟨AlgEquiv.ofBijective f hbij, ?_⟩
  change pb.lift β hmin α = β
  rw [← hpb_gen]
  exact pb.lift_gen β hmin

private lemma aeval_liftedPoly {K : Type*} [Field K] (g : ℤ[X]) (b : ℤ) (q : ℕ)
    (hgdeg : g.natDegree ≤ q) {α : K} (h2 : 2 * α - 1 ≠ 0) :
    aeval α (liftedPoly g b q) =
    (2 * α - 1) ^ q * aeval ((α ^ 2 - (b : K) * α) / (2 * α - 1)) g := by
  unfold liftedPoly
  rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hgdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, Polynomial.aeval_X,
    map_intCast, eq_intCast, zsmul_eq_mul]
  have h2j : (2 * α - 1) ^ j ≠ 0 := pow_ne_zero j h2
  rw [div_pow, show (2 * α - 1) ^ q = (2 * α - 1) ^ j * (2 * α - 1) ^ (q - j) by
      rw [← pow_add, Nat.add_sub_of_le hjle]]
  calc (g.coeff j : K) * (α ^ 2 - (b : K) * α) ^ j * (2 * α - 1) ^ (q - j)
      = (g.coeff j : K) * (α ^ 2 - (b : K) * α) ^ j * (2 * α - 1) ^ (q - j) *
          ((2 * α - 1) ^ j / (2 * α - 1) ^ j) := by rw [div_self h2j, mul_one]
    _ = (2 * α - 1) ^ j * (2 * α - 1) ^ (q - j) *
          ((g.coeff j : K) * ((α ^ 2 - (b : K) * α) ^ j / (2 * α - 1) ^ j)) := by ring

theorem part2 (K : Type) [Field K] [NumberField K] [NumberField.IsCMField K]
    (hng : ¬ IsGalois ℚ K)
    (q : ℕ) (hq : Nat.Prime q) (hfin : Module.finrank ℚ K = 2 * q)
    (α : K) (hα : IsIntegral ℤ α) (hgen : IntermediateField.adjoin ℚ ({α} : Set K) = ⊤)
    (b : ℤ) (g : ℤ[X]) (hg_mon : g.Monic) (hg_deg : g.natDegree = q)
    (hmin : minpoly ℤ α = liftedPoly g b q)
    (hreal : ∀ z : ℂ, aeval z g = 0 → z.im = 0)
    (hres : ResultantUnitCond g b)
    (β : K) (hconj : IsConjRoot ℚ α β) :
    ∃ γ : K, Algebra.adjoin ℤ ({α, β} : Set K) = Algebra.adjoin ℤ ({γ} : Set K) := by
  by_cases hba : β = α
  · subst hba
    exact ⟨β, by simp⟩
  obtain ⟨τ, hτ⟩ := exists_aut_of_isConjRoot K hα hgen hconj
  have hβ_cc : β = NumberField.IsCMField.complexConj K α := by
    rcases aut_eq_one_or_complexConj K hng q hq hfin τ with rfl | rfl
    · exact absurd hτ.symm hba
    · exact hτ.symm
  have h2α : 2 * α - 1 ≠ 0 := by
    intro h0
    have hα_eq : α = (1 / 2 : ℚ) := by
      have : (2 : K) * α = 1 := sub_eq_zero.mp h0
      calc α = (2 : K)⁻¹ := eq_inv_of_mul_eq_one_right this
      _ = ((1 / 2 : ℚ) : K) := by push_cast; ring
    have hbot : IntermediateField.adjoin ℚ ({α} : Set K) = ⊥ := by
      rw [hα_eq]
      apply bot_unique
      apply IntermediateField.adjoin_le_iff.mpr
      simp
    rw [hgen] at hbot
    have hfin1 : Module.finrank ℚ K = 1 := by
      have h1 : Module.finrank ℚ (⊤ : IntermediateField ℚ K) =
          Module.finrank ℚ (⊥ : IntermediateField ℚ K) := by rw [hbot]
      rw [IntermediateField.topEquiv.toLinearEquiv.finrank_eq, IntermediateField.finrank_bot] at h1
      exact h1
    have := hq.two_le
    omega
  set y : K := (α ^ 2 - (b : K) * α) / (2 * α - 1) with hy_def
  have hgy : aeval y g = 0 := by
    have h0 : aeval α (liftedPoly g b q) = 0 := by
      rw [← hmin]
      exact minpoly.aeval ℤ α
    rw [aeval_liftedPoly g b q (le_of_eq hg_deg) h2α] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero q h2α)
  have hy_fixed : NumberField.IsCMField.complexConj K y = y := by
    let φ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := K)).toRingHom
    have hφy : aeval (φ y) g = 0 := by
      have : aeval (φ y) g = φ (aeval y g) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
        exact RingHom.ext_int _ _
      rw [this, hgy, map_zero]
    have him : (φ y).im = 0 := hreal (φ y) hφy
    have hstar : star (φ y) = φ y := Complex.conj_eq_iff_im.mpr him
    have hcc := NumberField.IsCMField.isConj_complexConj (K := K) φ
    have hφeq : φ (NumberField.IsCMField.complexConj K y) = φ y := by
      rw [hcc.eq y, hstar]
    exact φ.injective hφeq
  have hquad_α : α ^ 2 - (2 * y + (b : K)) * α + y = 0 := by
    have hclear : y * (2 * α - 1) = α ^ 2 - (b : K) * α := div_mul_cancel₀ _ h2α
    linear_combination -hclear
  have hquad_β : β ^ 2 - (2 * y + (b : K)) * β + y = 0 := by
    have hmap := congrArg (NumberField.IsCMField.complexConj K) hquad_α
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_intCast, map_zero,
      hy_fixed, ← hβ_cc] at hmap
    exact hmap
  have hsum_y : α + β = 2 * y + (b : K) := by
    have hdiff : (α - β) * (α + β - (2 * y + (b : K))) = 0 := by
      linear_combination hquad_α - hquad_β
    have hne' : α - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hba)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne')
  have hy_eq : y = α * β := by
    linear_combination hquad_α - α * hsum_y
  have hmin_ab : minpoly ℤ (α * β) = g := by
    rw [← hy_eq]
    have hy_int : IsIntegral ℤ y := ⟨g, hg_mon, hgy⟩
    have hyQ : IsIntegral ℚ y := hy_int.tower_top
    let Ky := IntermediateField.adjoin ℚ ({y} : Set K)
    have hα_over_Ky : Module.finrank Ky K ≤ 2 := by
      have hy_mem : y ∈ Ky := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton y)
      have h2_mem : (2 : K) ∈ Ky := by simp
      have hb_mem : (b : K) ∈ Ky := by simp
      have hcoef_mem : 2 * y + (b : K) ∈ Ky := Ky.add_mem (Ky.mul_mem h2_mem hy_mem) hb_mem
      let Qy : Ky[X] := X ^ 2 - C ⟨2 * y + (b : K), hcoef_mem⟩ * X + C ⟨y, hy_mem⟩
      have hQy_mon : Qy.Monic := by
        have : Qy = X ^ 2 + (-(C ⟨2 * y + (b : K), hcoef_mem⟩ * X) + C ⟨y, hy_mem⟩) := by ring
        rw [this]
        apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
        refine (Polynomial.degree_add_le _ _).trans_lt ?_
        simp only [Polynomial.degree_X_pow, Polynomial.degree_neg]
        apply max_lt
        · exact (Polynomial.degree_mul_le _ _).trans_lt (by
            calc Polynomial.degree (C _) + Polynomial.degree (X : Ky[X]) ≤ 0 + 1 :=
                  add_le_add Polynomial.degree_C_le (by simp)
              _ < 2 := by norm_num)
        · exact Polynomial.degree_C_le.trans_lt (by norm_num)
      have hQy_eval : aeval α Qy = 0 := by
        simp only [Qy, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        exact hquad_α
      have hα_int_Ky : IsIntegral Ky α := ⟨Qy, hQy_mon, hQy_eval⟩
      have hdeg_le : (minpoly Ky α).natDegree ≤ 2 := by
        have hdvd := minpoly.dvd Ky α hQy_eval
        have hle := Polynomial.natDegree_le_of_dvd hdvd hQy_mon.ne_zero
        have hQy_deg : Qy.natDegree ≤ 2 := by
          dsimp only [Qy]
          compute_degree!
        omega
      have htop_Ky : IntermediateField.adjoin Ky ({α} : Set K) = ⊤ := by
        apply top_unique
        intro x _
        have hx : x ∈ IntermediateField.adjoin ℚ ({α} : Set K) := by rw [hgen]; trivial
        have hsub : IntermediateField.adjoin ℚ ({α} : Set K) ≤
            (IntermediateField.adjoin Ky ({α} : Set K)).restrictScalars ℚ := by
          apply IntermediateField.adjoin_le_iff.mpr
          rw [Set.singleton_subset_iff]
          exact IntermediateField.subset_adjoin Ky _ (Set.mem_singleton α)
        exact hsub hx
      have hfin_eq : Module.finrank Ky K = (minpoly Ky α).natDegree := by
        rw [← IntermediateField.adjoin.finrank hα_int_Ky, htop_Ky]
        exact (IntermediateField.topEquiv (F := Ky) (E := K)).toLinearEquiv.finrank_eq.symm
      omega
    have hmul_y := Module.finrank_mul_finrank ℚ Ky K
    rw [hfin] at hmul_y
    have hfin_y_ge : q ≤ Module.finrank ℚ Ky := by nlinarith
    have hfin_y_eq : Module.finrank ℚ Ky = (minpoly ℚ y).natDegree :=
      IntermediateField.adjoin.finrank hyQ
    have hdvdQ : minpoly ℚ y ∣ g.map (algebraMap ℤ ℚ) := by
      apply minpoly.dvd ℚ y
      rw [Polynomial.aeval_map_algebraMap]
      exact hgy
    have hgQ_mon : (g.map (algebraMap ℤ ℚ)).Monic := hg_mon.map _
    have hdeg_le_q : (minpoly ℚ y).natDegree ≤ q := by
      calc (minpoly ℚ y).natDegree ≤ (g.map (algebraMap ℤ ℚ)).natDegree :=
            Polynomial.natDegree_le_of_dvd hdvdQ hgQ_mon.ne_zero
        _ = q := by rw [hg_mon.natDegree_map, hg_deg]
    have hdeg_eq_q : (minpoly ℚ y).natDegree = q := by omega
    have hminQ_eq : minpoly ℚ y = g.map (algebraMap ℤ ℚ) :=
      (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyQ) hgQ_mon hdvdQ
        (by rw [hg_mon.natDegree_map, hg_deg, hdeg_eq_q])).symm
    have hminZ_map : (minpoly ℤ y).map (algebraMap ℤ ℚ) = g.map (algebraMap ℤ ℚ) := by
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) hy_int, hminQ_eq]
    exact Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective hminZ_map
  refine ⟨α - α * β, part1 K hng α β hα hconj b (by rw [← hy_eq]; exact hsum_y) ?_⟩
  rw [hmin_ab]
  exact hres

-- ==================== PART 3 ====================

private lemma rat_sq_ne_of_prime_dvd {p m : ℕ} (hp : Nat.Prime p) (hd1 : p ∣ m)
    (hd2 : ¬ p ^ 2 ∣ m) (q : ℚ) : q ^ 2 ≠ (m : ℚ) := by
  intro hq
  have hnum : (q.num : ℚ) ^ 2 = (m : ℚ) * (q.den : ℚ) ^ 2 := by
    have hqdef : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hqdef, div_pow] at hq
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    field_simp [hden] at hq
    linarith
  have hint : q.num ^ 2 = (m : ℤ) * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum
  have hnat : q.num.natAbs ^ 2 = m * q.den ^ 2 := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  rcases hd1 with ⟨m', hm'⟩
  have hnot_m' : ¬ p ∣ m' := by
    intro hpm'
    apply hd2
    rcases hpm' with ⟨k, hk⟩
    exact ⟨k, by rw [hm', hk]; ring⟩
  have hpa : p ∣ q.num.natAbs := by
    apply hp.dvd_of_dvd_pow (n := 2)
    rw [hnat, hm']
    exact ⟨m' * q.den ^ 2, by ring⟩
  rcases hpa with ⟨k, hk⟩
  have hpb2 : p ∣ m' * q.den ^ 2 := by
    have h1 : p * (p * k ^ 2) = p * (m' * q.den ^ 2) := by
      have : (p * k) ^ 2 = p * m' * q.den ^ 2 := by rw [← hk, ← hm', hnat]
      linarith
    have h2 : p * k ^ 2 = m' * q.den ^ 2 := mul_left_cancel₀ hp.ne_zero h1
    exact ⟨k ^ 2, h2.symm⟩
  have hpb : p ∣ q.den := by
    rcases (hp.dvd_mul.mp hpb2) with h1 | h2
    · exact absurd h1 hnot_m'
    · exact hp.dvd_of_dvd_pow h2
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hp1 : p ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd (by rw [hk]; exact dvd_mul_right p k) hpb
  exact hp.not_dvd_one hp1

private noncomputable def fZ : ℤ[X] := X ^ 4 + C 2 * X ^ 2 + C 5 * X + C 11
private noncomputable def gZ : ℤ[X] := X ^ 2 - C 7 * X + C 11
private noncomputable def fQ : ℚ[X] := fZ.map (algebraMap ℤ ℚ)

private lemma fZ_monic : fZ.Monic := by unfold fZ; monicity!
private lemma fZ_deg : fZ.natDegree = 4 := by unfold fZ; compute_degree!
private lemma gZ_monic : gZ.Monic := by unfold gZ; monicity!
private lemma gZ_deg : gZ.natDegree = 2 := by unfold gZ; compute_degree!
private lemma fQ_monic : fQ.Monic := fZ_monic.map _
private lemma fQ_deg : fQ.natDegree = 4 := by rw [fQ, fZ_monic.natDegree_map, fZ_deg]

private lemma fZ_eq_lifted : fZ = liftedPoly gZ (-7) 2 := by
  unfold liftedPoly fZ gZ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc0 : (X ^ 2 - C (7 : ℤ) * X + C 11).coeff 0 = 11 := by
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hc1 : (X ^ 2 - C (7 : ℤ) * X + C 11).coeff 1 = -7 := by
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hc2 : (X ^ 2 - C (7 : ℤ) * X + C 11).coeff 2 = 1 := by
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  rw [hc0, hc1, hc2]
  simp only [map_neg, map_ofNat, map_one, pow_zero, pow_one, mul_one]
  ring

private lemma f2_irred : Irreducible ((X ^ 4 + X + 1 : (ZMod 2)[X])) := by
  set p : (ZMod 2)[X] := X ^ 4 + X + 1
  have hp_mon : p.Monic := by dsimp [p]; monicity!
  have hp_deg : p.natDegree = 4 := by dsimp [p]; compute_degree!
  have hp_ne1 : p ≠ 1 := by
    intro h
    have := congrArg Polynomial.natDegree h
    rw [hp_deg, Polynomial.natDegree_one] at this
    omega
  rw [Polynomial.irreducible_of_monic hp_mon hp_ne1]
  intro a b ha hb hab
  have hdeg : a.natDegree + b.natDegree = 4 := by
    rw [← Polynomial.natDegree_mul ha.ne_zero hb.ne_zero, hab, hp_deg]
  have hno_root : ∀ r : ZMod 2, p.eval r ≠ 0 := by
    intro r
    simp only [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    fin_cases r <;> decide
  have hno_deg1 : ∀ u : (ZMod 2)[X], u.Monic → u.natDegree = 1 → u ∣ p → False := by
    intro u hu hu1 hdvd
    set c : ZMod 2 := u.coeff 0 with hc_def
    have heq : u = X + C c := by
      ext n
      rcases n with _ | _ | n
      · simp [hc_def]
      · rw [show u.coeff 1 = u.leadingCoeff by rw [Polynomial.leadingCoeff, hu1], hu.leadingCoeff]
        simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [Polynomial.coeff_X]
    rcases hdvd with ⟨v, hv⟩
    have hval := congrArg (Polynomial.eval (-c)) hv
    rw [heq] at hval
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hval
    rw [neg_add_cancel, zero_mul] at hval
    exact hno_root (-c) hval
  by_cases ha0 : a.natDegree = 0
  · left; exact Polynomial.eq_one_of_monic_natDegree_zero ha ha0
  by_cases hb0 : b.natDegree = 0
  · right; exact Polynomial.eq_one_of_monic_natDegree_zero hb hb0
  by_cases ha1 : a.natDegree = 1
  · exfalso; exact hno_deg1 a ha ha1 ⟨b, hab.symm⟩
  by_cases hb1 : b.natDegree = 1
  · exfalso; exact hno_deg1 b hb hb1 ⟨a, by rw [mul_comm, hab]⟩
  have ha2 : a.natDegree = 2 := by omega
  have hb2 : b.natDegree = 2 := by omega
  have ha_eq : a = X ^ 2 + C (a.coeff 1) * X + C (a.coeff 0) := by
    ext n
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · rw [show a.coeff 2 = a.leadingCoeff by rw [Polynomial.leadingCoeff, ha2], ha.leadingCoeff]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [Polynomial.coeff_X_pow]
  have hb_eq : b = X ^ 2 + C (b.coeff 1) * X + C (b.coeff 0) := by
    ext n
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · rw [show b.coeff 2 = b.leadingCoeff by rw [Polynomial.leadingCoeff, hb2], hb.leadingCoeff]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [Polynomial.coeff_X_pow]
  exfalso
  set a1 := a.coeff 1; set a0 := a.coeff 0; set b1 := b.coeff 1; set b0 := b.coeff 0
  rw [ha_eq, hb_eq] at hab
  have h0 := congrArg (fun q => q.coeff 0) hab
  have h1 := congrArg (fun q => q.coeff 1) hab
  have h2 := congrArg (fun q => q.coeff 2) hab
  have h3 := congrArg (fun q => q.coeff 3) hab
  have hexp : (X ^ 2 + C a1 * X + C a0) * (X ^ 2 + C b1 * X + C b0) =
      X ^ 4 + C (a1 + b1) * X ^ 3 + C (a0 + b0 + a1 * b1) * X ^ 2 +
      C (a1 * b0 + a0 * b1) * X + C (a0 * b0) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp] at h0 h1 h2 h3
  simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_one] at h0 h1 h2 h3
  have hsys : ∀ x0 x1 y0 y1 : ZMod 2,
      x0 * y0 = 1 → x1 * y0 + x0 * y1 = 1 → x0 + y0 + x1 * y1 = 0 → x1 + y1 = 0 → False := by
    decide
  exact hsys a0 a1 b0 b1 (by simpa using h0) (by simpa using h1)
    (by simpa using h2) (by simpa using h3)

private lemma fZ_irred : Irreducible fZ := by
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) fZ fZ_monic
  have hmap : fZ.map (Int.castRingHom (ZMod 2)) = (X ^ 4 + X + 1 : (ZMod 2)[X]) := by
    unfold fZ
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    have h2 : Int.castRingHom (ZMod 2) 2 = 0 := by decide
    have h5 : Int.castRingHom (ZMod 2) 5 = 1 := by decide
    have h11 : Int.castRingHom (ZMod 2) 11 = 1 := by decide
    rw [h2, h5, h11]
    simp
  rw [hmap]
  exact f2_irred

private lemma fQ_irred : Irreducible fQ := by
  unfold fQ
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map fZ_monic).mp fZ_irred

private lemma gZ_roots_real : ∀ z : ℂ, aeval z gZ = 0 → z.im = 0 := by
  intro z hz
  have h : z ^ 2 - 7 * z + 11 = 0 := by
    simpa [gZ, map_ofNat] using hz
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp [pow_two] at him hre
  by_contra hne
  have hre_eq : z.re = 7 / 2 := by
    have : (2 * z.re - 7) * z.im = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_right hne]
  nlinarith

private lemma gZ_resultant_cond : ResultantUnitCond gZ (-7) := by
  unfold ResultantUnitCond
  have hh : C ((-1 : ℤ) ^ gZ.natDegree) * gZ.comp (-X - C ((-7 : ℤ) - 1)) =
      gZ + C (-2 : ℤ) * (X - C 4) := by
    rw [gZ_deg]
    unfold gZ
    simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    simp only [map_pow, map_neg, map_sub, map_one, map_ofNat]
    ring
  have hl : C (2 : ℤ) * X + C ((-7 : ℤ) - 1) = C 2 * (X - C 4) := by
    simp only [map_sub, map_neg, map_one, map_ofNat]
    ring
  have hg_deg : gZ.natDegree = 2 := gZ_deg
  have hl_deg : (C (2 : ℤ) * X + C ((-7 : ℤ) - 1)).natDegree = 1 := by
    compute_degree!
  have hh_deg : (C ((-1 : ℤ) ^ gZ.natDegree) * gZ.comp (-X - C ((-7 : ℤ) - 1))).natDegree = 2 := by
    rw [hh]
    unfold gZ
    compute_degree!
  have hres_l : gZ.resultant (C 2 * X + C ((-7 : ℤ) - 1)) = -4 := by
    change gZ.resultant (C 2 * X + C ((-7 : ℤ) - 1)) gZ.natDegree
      (C 2 * X + C ((-7 : ℤ) - 1)).natDegree = -4
    rw [hl_deg, hg_deg, hl, Polynomial.resultant_C_mul_right,
      Polynomial.resultant_X_sub_C_right (f := gZ) (m := 2) 4 (le_of_eq hg_deg)]
    norm_num [gZ]
  have hres_h : gZ.resultant (C ((-1 : ℤ) ^ gZ.natDegree) * gZ.comp (-X - C ((-7 : ℤ) - 1))) = -4 := by
    change gZ.resultant (C ((-1 : ℤ) ^ gZ.natDegree) * gZ.comp (-X - C ((-7 : ℤ) - 1))) gZ.natDegree
      (C ((-1 : ℤ) ^ gZ.natDegree) * gZ.comp (-X - C ((-7 : ℤ) - 1))).natDegree = -4
    rw [hh_deg, hh, hg_deg]
    have hadd : gZ.resultant (gZ + C (-2 : ℤ) * (X - C 4)) 2 2 =
        gZ.resultant (C (-2 : ℤ) * (X - C 4)) 2 2 := by
      have h1 := Polynomial.resultant_add_mul_right (f := gZ) (g := C (-2 : ℤ) * (X - C 4))
        (p := 1) (m := 2) (n := 2) (by simp) (le_of_eq hg_deg)
      rw [mul_one, add_comm] at h1
      exact h1
    rw [hadd, Polynomial.resultant_C_mul_right]
    have h2 : gZ.resultant (X - C (4 : ℤ)) 2 2 = -1 := by
      let L := AlgebraicClosure ℚ
      let φ : ℤ →+* L := Int.castRingHom L
      let gL : L[X] := gZ.map φ
      let x4 : ℤ[X] := X - C 4
      let x4L : L[X] := x4.map φ
      apply Int.cast_injective (α := L)
      have hm : φ (gZ.resultant x4 2 2) = gL.resultant x4L 2 2 :=
        (Polynomial.resultant_map_map gZ x4 2 2 φ).symm
      change φ (gZ.resultant x4 2 2) = φ (-1)
      rw [hm]
      have hgL_deg : gL.natDegree = 2 := by rw [gZ_monic.natDegree_map, hg_deg]
      have hgL_splits : gL.Splits := IsAlgClosed.splits gL
      have hX_deg : x4L.natDegree ≤ 2 := by
        dsimp only [x4L, x4]
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        compute_degree!
      have hrew : gL.resultant x4L 2 2 = gL.resultant x4L gL.natDegree 2 := by rw [hgL_deg]
      rw [hrew, Polynomial.resultant_eq_prod_eval gL x4L 2 hX_deg hgL_splits]
      rw [(gZ_monic.map φ).leadingCoeff, one_pow, one_mul]
      have hev : ∀ r : L, x4L.eval r = r - 4 := by
        intro r; simp [x4L, x4, φ]
      simp_rw [hev]
      have hneg : ∀ s : Multiset L, (s.map (fun r => (4 : L) - r)).prod =
          (-1 : L) ^ s.card * (s.map (fun r => r - 4)).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]
          ring
      have hprod : (gL.roots.map (fun r => r - 4)).prod = (-1 : L) ^ 2 * gL.eval 4 := by
        rw [hgL_splits.eval_eq_prod_roots_of_monic (gZ_monic.map φ)]
        have hcard : gL.roots.card = 2 := by rw [← hgL_splits.natDegree_eq_card_roots, hgL_deg]
        rw [hneg gL.roots, hcard, ← mul_assoc]
        norm_num
      rw [hprod]
      norm_num [gL, gZ, φ]
    rw [h2]
    norm_num
  exact ⟨by rw [hres_h, hres_l], by rw [hres_l]; norm_num⟩

private lemma cubic_poly_coeffs_zero {a0 a1 a2 a3 : ℤ}
    (h0 : (C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 : ℤ[X]) = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  have hc0 : a0 = 0 := by
    have h := congrArg (fun p => p.coeff 0) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at h
    norm_num at h
    exact h
  have hc1 : a1 = 0 := by
    have h := congrArg (fun p => p.coeff 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at h
    norm_num at h
    exact h
  have hc2 : a2 = 0 := by
    have h := congrArg (fun p => p.coeff 2) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at h
    norm_num at h
    exact h
  have hc3 : a3 = 0 := by
    have h := congrArg (fun p => p.coeff 3) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at h
    norm_num at h
    exact h
  exact ⟨hc0, hc1, hc2, hc3⟩

private lemma y_not_mem_adjoin_fZ (K : Type) [Field K] [CharZero K] (x y : K)
    (hminx : minpoly ℤ x = fZ) (hx_int : IsIntegral ℤ x)
    (hxy : (2 * x - 1) * y = x ^ 2 + 7 * x) :
    y ∉ Algebra.adjoin ℤ ({x} : Set K) := by
  intro hymem
  let pbx := Algebra.adjoin.powerBasis' hx_int
  have hdimx : pbx.dim = 4 := by
    rw [Algebra.adjoin.powerBasis'_dim hx_int, hminx, fZ_deg]
  let yx : Algebra.adjoin ℤ ({x} : Set K) := ⟨y, hymem⟩
  let c0 : ℤ := pbx.basis.repr yx ⟨0, by omega⟩
  let c1 : ℤ := pbx.basis.repr yx ⟨1, by omega⟩
  let c2 : ℤ := pbx.basis.repr yx ⟨2, by omega⟩
  let c3 : ℤ := pbx.basis.repr yx ⟨3, by omega⟩
  have hy_exp : y = (c0 : K) + (c1 : K) * x + (c2 : K) * x ^ 2 + (c3 : K) * x ^ 3 := by
    have hrepr := pbx.basis.sum_repr yx
    have hsum4 : ∑ i : Fin pbx.dim, pbx.basis.repr yx i • pbx.basis i =
        c0 • pbx.basis ⟨0, by omega⟩ + c1 • pbx.basis ⟨1, by omega⟩ +
        c2 • pbx.basis ⟨2, by omega⟩ + c3 • pbx.basis ⟨3, by omega⟩ := by
      rw [Fintype.sum_equiv (finCongr hdimx)
        (fun i => pbx.basis.repr yx i • pbx.basis i)
        (fun j => pbx.basis.repr yx (j.cast hdimx.symm) • pbx.basis (j.cast hdimx.symm))
        (fun i => by simp), Fin.sum_univ_four]
      rfl
    rw [hsum4] at hrepr
    have hval := congrArg (Algebra.adjoin ℤ ({x} : Set K)).val hrepr
    simp only [map_add, zsmul_eq_mul, map_mul, map_intCast] at hval
    have hbi : ∀ (k : ℕ) (hk : k < pbx.dim),
        (Algebra.adjoin ℤ ({x} : Set K)).val (pbx.basis ⟨k, hk⟩) = x ^ k := by
      intro k hk
      rw [pbx.basis_eq_pow, map_pow, Algebra.adjoin.powerBasis'_gen hx_int]
      rfl
    rw [hbi 0 _, hbi 1 _, hbi 2 _, hbi 3 _, pow_zero, mul_one, pow_one] at hval
    exact hval.symm
  have hx4 : x ^ 4 + 2 * x ^ 2 + 5 * x + 11 = 0 := by
    have h0 : aeval x fZ = 0 := by rw [← hminx]; exact minpoly.aeval ℤ x
    simpa [fZ, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_ofNat] using h0
  let R : ℤ[X] := C (-c0 - 22 * c3) + C (2 * c0 - c1 - 10 * c3 - 7) * X +
      C (2 * c1 - c2 - 4 * c3 - 1) * X ^ 2 + C (2 * c2 - c3) * X ^ 3
  have hRx : aeval x R = 0 := by
    simp only [R, map_add, map_sub, map_mul, map_pow, map_neg, Polynomial.aeval_X,
      map_intCast, eq_intCast]
    push_cast
    linear_combination (2 * x - 1) * hy_exp.symm + hxy - 2 * (c3 : K) * hx4
  have hR0 : R = 0 := by
    have hdvd : fZ ∣ R := by rw [← hminx]; exact minpoly.isIntegrallyClosed_dvd hx_int hRx
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hRdeg : R.natDegree ≤ 3 := by dsimp [R]; compute_degree!
    rw [fZ_deg] at hle
    omega
  obtain ⟨he0, he1, he2, he3⟩ := cubic_poly_coeffs_zero hR0
  omega

private lemma not_isGalois_of_fQ (K : Type) [Field K] [NumberField K]
    (α y : K) (hminQ : minpoly ℚ α = fQ)
    (hy_eq : y ^ 2 - 7 * y + 11 = 0)
    (hclear_y : (2 * α - 1) * y = α ^ 2 + 7 * α)
    (hy_mem : y ∈ NumberField.maximalRealSubfield K)
    (hy_not_rat : ∀ q : ℚ, y ≠ (q : K))
    (Kp : IntermediateField ℚ K)
    (hKp_mem : ∀ z : K, z ∈ Kp ↔ z ∈ NumberField.maximalRealSubfield K)
    (hfin_Ky : Module.finrank ℚ (IntermediateField.adjoin ℚ ({y} : Set K)) = 2)
    (hfin_Kp : Module.finrank ℚ Kp = 2)
    (hy_intQ : IsIntegral ℚ y) :
    ¬ IsGalois ℚ K := by
  intro hgal
  have hsplits : (fQ.map (algebraMap ℚ K)).Splits := by
    rw [← hminQ]
    exact Normal.splits hgal.to_normal α
  let y' : K := 7 - y
  let q1 : K[X] := X ^ 2 - C (2 * y - 7) * X + C y
  let q2 : K[X] := X ^ 2 - C (2 * y' - 7) * X + C y'
  have hfac : fQ.map (algebraMap ℚ K) = q1 * q2 := by
    have h1 : fQ.map (algebraMap ℚ K) = X ^ 4 + C (2 : K) * X ^ 2 + C 5 * X + C 11 := by
      simp only [fQ, fZ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, map_ofNat]
      norm_num
    rw [h1]
    dsimp only [q1, q2, y']
    have hexp : (X ^ 2 - C (2 * y - 7) * X + C y) * (X ^ 2 - C (2 * (7 - y) - 7) * X + C (7 - y)) =
        X ^ 4 + C (7 + (2 * y - 7) * (2 * (7 - y) - 7)) * X ^ 2 +
        C (-(2 * y - 7) * (7 - y) - (2 * (7 - y) - 7) * y) * X + C (y * (7 - y)) := by
      simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
      ring
    rw [hexp]
    have hc2 : 7 + (2 * y - 7) * (2 * (7 - y) - 7) = 2 := by linear_combination -4 * hy_eq
    have hc1 : -(2 * y - 7) * (7 - y) - (2 * (7 - y) - 7) * y = 5 := by linear_combination 4 * hy_eq
    have hc0 : y * (7 - y) = 11 := by linear_combination -hy_eq
    rw [hc2, hc1, hc0]
  have hq2_splits : q2.Splits :=
    hsplits.of_dvd (fQ_monic.map _).ne_zero ⟨q1, by rw [mul_comm, hfac]⟩
  have hq2_deg : q2.natDegree = 2 := by dsimp [q2]; compute_degree!
  have hq2_roots_ne : q2.roots ≠ 0 := by
    intro h0
    have := hq2_splits.natDegree_eq_card_roots
    rw [h0, Multiset.card_zero, hq2_deg] at this
    omega
  obtain ⟨α', hα'⟩ := Multiset.exists_mem_of_ne_zero hq2_roots_ne
  have hα'_eval : α' ^ 2 - (2 * y' - 7) * α' + y' = 0 := by
    have h0 := (Polynomial.mem_roots (by intro h; rw [h] at hq2_deg; simp at hq2_deg)).mp hα'
    simpa [q2, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using h0
  have hα_quad : α ^ 2 - (2 * y - 7) * α + y = 0 := by
    linear_combination -hclear_y
  let u : K := 2 * α - (2 * y - 7)
  let v : K := 2 * α' - (2 * y' - 7)
  have hu2 : u ^ 2 = 5 - 4 * y := by
    dsimp only [u]; linear_combination 4 * hα_quad + 4 * hy_eq
  have hv2 : v ^ 2 = 4 * y - 23 := by
    dsimp only [v, y']; linear_combination 4 * hα'_eval + 4 * hy_eq
  let w : K := u * v
  have hw2 : w ^ 2 = 61 := by
    have : w ^ 2 = u ^ 2 * v ^ 2 := by dsimp [w]; ring
    rw [this, hu2, hv2]
    linear_combination -16 * hy_eq
  have hw_Kp : w ∈ Kp := by
    rw [hKp_mem, NumberField.mem_maximalRealSubfield_iff]
    intro φ
    have h := congrArg φ hw2
    simp only [map_pow, map_ofNat] at h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp [pow_two] at him hre
    apply Complex.conj_eq_iff_im.mpr
    by_contra hne
    have hre0 : (φ w).re = 0 := by
      have : 2 * (φ w).re * (φ w).im = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right hne]
    nlinarith
  have hKy_le_Kp : IntermediateField.adjoin ℚ ({y} : Set K) ≤ Kp := by
    apply IntermediateField.adjoin_le_iff.mpr
    rw [Set.singleton_subset_iff]
    exact (hKp_mem y).mpr hy_mem
  have hKy_eq_Kp : IntermediateField.adjoin ℚ ({y} : Set K) = Kp := by
    have hsub : (IntermediateField.adjoin ℚ ({y} : Set K)).toSubmodule = Kp.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hKy_le_Kp (by
        change Module.finrank ℚ (IntermediateField.adjoin ℚ ({y} : Set K)) = Module.finrank ℚ Kp
        rw [hfin_Ky, hfin_Kp])
    ext x
    change x ∈ (IntermediateField.adjoin ℚ ({y} : Set K)).toSubmodule ↔ x ∈ Kp.toSubmodule
    rw [hsub]
  have hw_Ky : w ∈ IntermediateField.adjoin ℚ ({y} : Set K) := by
    rw [hKy_eq_Kp]; exact hw_Kp
  let pby := IntermediateField.adjoin.powerBasis hy_intQ
  have hpby_dim : pby.dim = 2 := by
    rw [← pby.finrank, hfin_Ky]
  let wKy : IntermediateField.adjoin ℚ ({y} : Set K) := ⟨w, hw_Ky⟩
  have hw_repr := pby.basis.sum_repr wKy
  let c0 : ℚ := pby.basis.repr wKy ⟨0, by omega⟩
  let c1 : ℚ := pby.basis.repr wKy ⟨1, by omega⟩
  have hw_lin : w = (c0 : K) + (c1 : K) * y := by
    have hsum : ∑ i : Fin pby.dim, pby.basis.repr wKy i • pby.basis i =
        c0 • pby.basis ⟨0, by omega⟩ + c1 • pby.basis ⟨1, by omega⟩ := by
      rw [Fintype.sum_equiv (finCongr hpby_dim)
        (fun i => pby.basis.repr wKy i • pby.basis i)
        (fun j => pby.basis.repr wKy (j.cast hpby_dim.symm) • pby.basis (j.cast hpby_dim.symm))
        (fun i => by simp), Fin.sum_univ_two]
      rfl
    rw [hsum] at hw_repr
    have hval := congrArg (IntermediateField.adjoin ℚ ({y} : Set K)).val hw_repr
    simp only [map_add, Algebra.smul_def, eq_ratCast, map_mul, map_ratCast] at hval
    have hb0 : (IntermediateField.adjoin ℚ ({y} : Set K)).val (pby.basis ⟨0, by omega⟩) = 1 := by
      rw [pby.basis_eq_pow]; simp
    have hb1 : (IntermediateField.adjoin ℚ ({y} : Set K)).val (pby.basis ⟨1, by omega⟩) = y := by
      rw [pby.basis_eq_pow]; simp [pby, IntermediateField.adjoin.powerBasis_gen]
    rw [hb0, hb1, mul_one] at hval
    exact hval.symm
  have hw_eq2 : ((c0 ^ 2 - 11 * c1 ^ 2 - 61 : ℚ) : K) + ((2 * c0 * c1 + 7 * c1 ^ 2 : ℚ) : K) * y = 0 := by
    push_cast
    have hsq : w ^ 2 = (c0 : K) ^ 2 + 2 * (c0 : K) * (c1 : K) * y + (c1 : K) ^ 2 * y ^ 2 := by
      rw [hw_lin]; ring
    linear_combination hsq.symm + hw2 - (c1 : K) ^ 2 * hy_eq
  have hcoeff1 : 2 * c0 * c1 + 7 * c1 ^ 2 = 0 := by
    by_contra hne
    have hneK : ((2 * c0 * c1 + 7 * c1 ^ 2 : ℚ) : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hy_rat : y = ((-(c0 ^ 2 - 11 * c1 ^ 2 - 61) / (2 * c0 * c1 + 7 * c1 ^ 2) : ℚ) : K) := by
      rw [Rat.cast_div, Rat.cast_neg]
      apply eq_div_of_mul_eq hneK
      linear_combination hw_eq2
    exact hy_not_rat _ hy_rat
  have hcoeff0 : c0 ^ 2 - 11 * c1 ^ 2 - 61 = 0 := by
    rw [hcoeff1, Rat.cast_zero, zero_mul, add_zero] at hw_eq2
    exact Rat.cast_injective (α := K) (by simpa using hw_eq2)
  by_cases hc1 : c1 = 0
  · rw [hc1] at hcoeff0
    have : c0 ^ 2 = (61 : ℚ) := by linarith
    exact rat_sq_ne_of_prime_dvd (by decide : Nat.Prime 61) (dvd_refl 61) (by decide) c0 this
  · have hrel : 2 * c0 = -7 * c1 := by
      have : c1 * (2 * c0 + 7 * c1) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hc1]
    have hsq1220 : (5 * c1) ^ 2 = (1220 : ℚ) := by
      have hsum0 : 2 * c0 + 7 * c1 = 0 := by linarith
      linear_combination 20 * hcoeff0 - 5 * (2 * c0 - 7 * c1) * hsum0
    exact rat_sq_ne_of_prime_dvd (by decide : Nat.Prime 61) (by decide) (by decide) (5 * c1) hsq1220

theorem part3 :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : NumberField.IsCMField K),
      ¬ IsGalois ℚ K ∧
      Module.finrank ℚ K = 4 ∧
      ∃ (α β : K) (b : ℤ) (g : ℤ[X]),
        IsIntegral ℤ α ∧ IsConjRoot ℚ α β ∧
        IntermediateField.adjoin ℚ ({α} : Set K) = ⊤ ∧
        g.Monic ∧ g.natDegree = 2 ∧
        minpoly ℤ α = liftedPoly g b 2 ∧
        (∀ z : ℂ, aeval z g = 0 → z.im = 0) ∧
        ResultantUnitCond g b ∧
        Algebra.adjoin ℤ ({α, β} : Set K) ≠ Algebra.adjoin ℤ ({α} : Set K) ∧
        Algebra.adjoin ℤ ({α, β} : Set K) ≠ Algebra.adjoin ℤ ({β} : Set K) := by
  have : Fact (Irreducible fQ) := ⟨fQ_irred⟩
  let K : Type := AdjoinRoot fQ
  let pbK : PowerBasis ℚ K := AdjoinRoot.powerBasis fQ_irred.ne_zero
  have : FiniteDimensional ℚ K := Module.Finite.of_basis pbK.basis
  have : NumberField K := ⟨⟩
  have hfinK : Module.finrank ℚ K = 4 := by
    rw [pbK.finrank, AdjoinRoot.powerBasis_dim, fQ_deg]
  let α : K := AdjoinRoot.root fQ
  have hα_eval : aeval α fQ = 0 := by
    rw [aeval_def]
    exact AdjoinRoot.eval₂_root fQ
  have hα_eq4 : α ^ 4 + 2 * α ^ 2 + 5 * α + 11 = 0 := by
    have h1 : fQ = X ^ 4 + 2 * X ^ 2 + 5 * X + 11 := by
      simp [fQ, fZ]
    have h2 := congrArg (aeval α) h1
    rw [hα_eval] at h2
    simpa [map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat] using h2.symm
  have hminQ : minpoly ℚ α = fQ :=
    (minpoly.eq_of_irreducible_of_monic fQ_irred hα_eval fQ_monic).symm
  have hα_int : IsIntegral ℤ α := by
    refine ⟨fZ, fZ_monic, ?_⟩
    simpa [fZ, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_ofNat] using hα_eq4
  have hminZ : minpoly ℤ α = fZ := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) hα_int, hminQ]
    rfl
  have hgen : IntermediateField.adjoin ℚ ({α} : Set K) = ⊤ := by
    have hsub : (IntermediateField.adjoin ℚ ({α} : Set K)).toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        change Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set K)) = Module.finrank ℚ K
        rw [IntermediateField.adjoin.finrank hα_int.tower_top, hminQ, fQ_deg, hfinK])
    ext x
    simp only [IntermediateField.mem_top, iff_true]
    change x ∈ (IntermediateField.adjoin ℚ ({α} : Set K)).toSubmodule
    rw [hsub]
    trivial
  have hno_real_root : ∀ r : ℝ, r ^ 4 + 2 * r ^ 2 + 5 * r + 11 ≠ 0 := by
    intro r hr
    nlinarith [sq_nonneg (r ^ 2), sq_nonneg (r + 5 / 4)]
  have htc : NumberField.IsTotallyComplex K := by
    rw [NumberField.isTotallyComplex_iff]
    intro v
    rcases v.isReal_or_isComplex with hr | hc
    · exfalso
      have hφr : NumberField.ComplexEmbedding.IsReal v.embedding :=
        NumberField.InfinitePlace.isReal_iff.mp hr
      let ψ : K →+* ℝ := hφr.embedding
      have hψ := congrArg ψ hα_eq4
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at hψ
      exact hno_real_root (ψ α) hψ
    · exact hc
  have h2α : 2 * α - 1 ≠ 0 := by
    intro h0
    have hα_half : α = (1 / 2 : K) := by
      have : (2 : K) * α = 1 := sub_eq_zero.mp h0
      calc α = (2 : K)⁻¹ := eq_inv_of_mul_eq_one_right this
      _ = 1 / 2 := by ring
    rw [hα_half] at hα_eq4
    norm_num at hα_eq4
  let y : K := (α ^ 2 + 7 * α) / (2 * α - 1)
  have hclear_y : (2 * α - 1) * y = α ^ 2 + 7 * α := mul_div_cancel₀ _ h2α
  have hy_eq : y ^ 2 - 7 * y + 11 = 0 := by
    have hmul0 : (2 * α - 1) ^ 2 * (y ^ 2 - 7 * y + 11) = 0 := by
      linear_combination ((2 * α - 1) * y + α ^ 2 + 7 * α - 7 * (2 * α - 1)) * hclear_y + hα_eq4
    exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 2 h2α)
  have hy_real : ∀ φ : K →+* ℂ, star (φ y) = φ y := by
    intro φ
    have h := congrArg φ hy_eq
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp [pow_two] at him hre
    apply Complex.conj_eq_iff_im.mpr
    by_contra hne
    have hre_eq : (φ y).re = 7 / 2 := by
      have : (2 * (φ y).re - 7) * (φ y).im = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right hne]
    nlinarith
  have hy_mem : y ∈ NumberField.maximalRealSubfield K :=
    (NumberField.mem_maximalRealSubfield_iff y).mpr hy_real
  have hy_not_rat : ∀ q : ℚ, y ≠ (q : K) := by
    intro q hq
    rw [hq] at hy_eq
    have hq_eq : q ^ 2 - 7 * q + 11 = 0 := by exact_mod_cast hy_eq
    have hsq : (2 * q - 7) ^ 2 = (5 : ℚ) := by linear_combination 4 * hq_eq
    exact rat_sq_ne_of_prime_dvd (by decide : Nat.Prime 5) (dvd_refl 5) (by decide) (2 * q - 7) hsq
  have hα_not_real : α ∉ NumberField.maximalRealSubfield K := by
    intro hmem
    let φ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := K)).toRingHom
    have hstar : star (φ α) = φ α := (NumberField.mem_maximalRealSubfield_iff α).mp hmem φ
    have him : (φ α).im = 0 := Complex.conj_eq_iff_im.mp hstar
    set r : ℝ := (φ α).re
    have hre_eq : φ α = (r : ℂ) := Complex.ext rfl (by simp [him])
    have h := congrArg φ hα_eq4
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at h
    rw [hre_eq] at h
    have hreal : r ^ 4 + 2 * r ^ 2 + 5 * r + 11 = 0 := by exact_mod_cast h
    exact hno_real_root r hreal
  let Kp : IntermediateField ℚ K := (NumberField.maximalRealSubfield K).toIntermediateField
    (fun q => by
      change (algebraMap ℚ K q) ∈ NumberField.maximalRealSubfield K
      rw [NumberField.mem_maximalRealSubfield_iff]
      intro φ
      have hqφ : φ (algebraMap ℚ K q) = (q : ℂ) := by simp
      rw [hqφ]
      exact Complex.conj_ofReal (q : ℝ))
  have hKy_le_Kp : IntermediateField.adjoin ℚ ({y} : Set K) ≤ Kp := by
    apply IntermediateField.adjoin_le_iff.mpr
    rw [Set.singleton_subset_iff]
    exact hy_mem
  have hy_intQ : IsIntegral ℚ y := by
    refine ⟨X ^ 2 - C 7 * X + C 11, by monicity!, ?_⟩
    simpa [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X] using hy_eq
  have hfin_Ky_eq : Module.finrank ℚ (IntermediateField.adjoin ℚ ({y} : Set K)) =
      (minpoly ℚ y).natDegree := IntermediateField.adjoin.finrank hy_intQ
  have hfin_Ky : Module.finrank ℚ (IntermediateField.adjoin ℚ ({y} : Set K)) = 2 := by
    rw [hfin_Ky_eq]
    have hle : (minpoly ℚ y).natDegree ≤ 2 := by
      have hdvd : minpoly ℚ y ∣ (X ^ 2 - C (7 : ℚ) * X + C 11) := by
        apply minpoly.dvd ℚ y
        simpa [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X] using hy_eq
      have hne : (X ^ 2 - C (7 : ℚ) * X + C 11) ≠ 0 := by
        intro h0
        have := congrArg (Polynomial.eval 0) h0
        norm_num at this
      have hdeg2 : (X ^ 2 - C (7 : ℚ) * X + C 11).natDegree = 2 := by compute_degree!
      exact (Polynomial.natDegree_le_of_dvd hdvd hne).trans_eq hdeg2
    have hge : 2 ≤ (minpoly ℚ y).natDegree := by
      by_contra hlt
      have hpos : 0 < (minpoly ℚ y).natDegree := minpoly.natDegree_pos hy_intQ
      have h1 : (minpoly ℚ y).natDegree = 1 := by omega
      have hbot : IntermediateField.adjoin ℚ ({y} : Set K) = ⊥ :=
        IntermediateField.finrank_eq_one_iff.mp (hfin_Ky_eq.trans h1)
      have hy_bot : y ∈ (⊥ : IntermediateField ℚ K) := by
        rw [← hbot]
        exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton y)
      rcases IntermediateField.mem_bot.mp hy_bot with ⟨q, hq⟩
      exact hy_not_rat q hq.symm
    omega
  have hKp_ne_top : Kp ≠ ⊤ := by
    intro htop
    apply hα_not_real
    have : α ∈ Kp := by rw [htop]; trivial
    exact this
  have hfin_Kp : Module.finrank ℚ Kp = 2 := by
    have hmul := Module.finrank_mul_finrank ℚ Kp K
    rw [hfinK] at hmul
    have hge : 2 ≤ Module.finrank ℚ Kp := by
      rw [← hfin_Ky]
      exact Submodule.finrank_mono (show (IntermediateField.adjoin ℚ ({y} : Set K)).toSubmodule ≤
        Kp.toSubmodule from hKy_le_Kp)
    have hlt : Module.finrank ℚ Kp < 4 := by
      by_contra hge4
      have heq4 : Module.finrank ℚ Kp = 4 := by
        have hle4 : Module.finrank ℚ Kp ≤ 4 := by
          rw [← hfinK]
          exact Submodule.finrank_le Kp.toSubmodule
        omega
      have hsub : Kp.toSubmodule = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          change Module.finrank ℚ Kp = Module.finrank ℚ K; rw [heq4, hfinK])
      apply hKp_ne_top
      ext x
      simp only [IntermediateField.mem_top, iff_true]
      change x ∈ Kp.toSubmodule
      rw [hsub]
      trivial
    have hdvd : Module.finrank ℚ Kp ∣ 4 := ⟨Module.finrank Kp K, by linarith⟩
    have h23 : Module.finrank ℚ Kp = 2 ∨ Module.finrank ℚ Kp = 3 := by omega
    rcases h23 with h | h
    · exact h
    · rw [h] at hdvd; norm_num at hdvd
  have hfin_K_Kp : Module.finrank (NumberField.maximalRealSubfield K) K = 2 := by
    have hmul := Module.finrank_mul_finrank ℚ Kp K
    have h2 : 2 * Module.finrank Kp K = 4 := by
      simpa only [hfin_Kp, hfinK] using hmul
    have hKp2 : Module.finrank Kp K = 2 := by omega
    exact hKp2
  have : NumberField.IsTotallyComplex K := htc
  have : Algebra.IsQuadraticExtension (NumberField.maximalRealSubfield K) K :=
    { toFree := inferInstance, finrank_eq_two' := hfin_K_Kp }
  have hCM : NumberField.IsCMField K := ⟨⟩
  have hng : ¬ IsGalois ℚ K :=
    not_isGalois_of_fQ K α y hminQ hy_eq hclear_y hy_mem hy_not_rat Kp
      (fun _ => Iff.rfl) hfin_Ky hfin_Kp hy_intQ
  obtain ⟨β, hβ_def⟩ : ∃ β : K, β = NumberField.IsCMField.complexConj K α := ⟨_, rfl⟩
  have hconj : IsConjRoot ℚ α β := by
    rw [isConjRoot_def, hβ_def]
    let σ : K ≃ₐ[ℚ] K := (NumberField.IsCMField.complexConj K).restrictScalars ℚ
    exact (minpoly.algEquiv_eq σ α).symm
  have hβ_ne : β ≠ α := by
    intro heq
    apply hα_not_real
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    have hcc := (NumberField.IsCMField.isConj_complexConj (K := K) φ).eq α
    rw [← hβ_def, heq] at hcc
    exact hcc.symm
  have hy_fixed : NumberField.IsCMField.complexConj K y = y :=
    (NumberField.IsCMField.complexConj K).commutes ⟨y, hy_mem⟩
  have hquad_α : α ^ 2 - (2 * y - 7) * α + y = 0 := by
    linear_combination -hclear_y
  have hquad_β : β ^ 2 - (2 * y - 7) * β + y = 0 := by
    have hmap := congrArg (NumberField.IsCMField.complexConj K) hquad_α
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, hy_fixed, ← hβ_def] at hmap
    exact hmap
  have hsum_y : α + β = 2 * y - 7 := by
    have hdiff : (α - β) * (α + β - (2 * y - 7)) = 0 := by linear_combination hquad_α - hquad_β
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hβ_ne.symm))
  have hy_mul : y = α * β := by linear_combination hquad_α - α * hsum_y
  have hβ_int : IsIntegral ℤ β := by
    refine ⟨fZ, fZ_monic, ?_⟩
    have h0 := congrArg (NumberField.IsCMField.complexConj K) hα_eq4
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, ← hβ_def] at h0
    simpa [fZ, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_ofNat] using h0
  have hminZ_β : minpoly ℤ β = fZ := by
    have hminQ_β : minpoly ℚ β = fQ := by rw [← hconj, hminQ]
    have hmap : minpoly ℚ β = (minpoly ℤ β).map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) hβ_int
    have hmap2 : (minpoly ℤ β).map (algebraMap ℤ ℚ) = fZ.map (algebraMap ℤ ℚ) := by
      rw [← hmap, hminQ_β]; rfl
    exact Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective hmap2
  have hαy : (2 * α - 1) * y = α ^ 2 + 7 * α := by linear_combination -hquad_α
  have hβy : (2 * β - 1) * y = β ^ 2 + 7 * β := by linear_combination -hquad_β
  have hy_in_ab : y ∈ Algebra.adjoin ℤ ({α, β} : Set K) := by
    rw [hy_mul]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
  refine ⟨K, inferInstance, inferInstance, hCM, hng, hfinK, α, β, -7, gZ,
    hα_int, hconj, hgen, gZ_monic, gZ_deg, hminZ.trans fZ_eq_lifted,
    gZ_roots_real, gZ_resultant_cond, ?_, ?_⟩
  · intro heq
    exact y_not_mem_adjoin_fZ K α y hminZ hα_int hαy (heq ▸ hy_in_ab)
  · intro heq
    exact y_not_mem_adjoin_fZ K β y hminZ_β hβ_int hβy (heq ▸ hy_in_ab)

end OMA.P_mo_265382_c3

theorem OMA.solution : type_of% @OMA.S_mo_265382_c3.main :=
  ⟨OMA.P_mo_265382_c3.part1, OMA.P_mo_265382_c3.part2, OMA.P_mo_265382_c3.part3⟩
