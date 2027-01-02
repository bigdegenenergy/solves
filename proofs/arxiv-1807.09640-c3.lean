import OMAStatements.S_arxiv_1807_09640_c3
import Mathlib

/-!
Proof of Caradot's conjecture for all remaining inhomogeneous types B_r (r >= 1) and C_r (r >= 1).
Reuses and generalizes the B_r quotient and root-system decomposition lemmas from
arxiv-1807.09640-c2.
-/

namespace OMA.P_arxiv_1807_09640_c3

open MvPolynomial OMA.S_arxiv_1807_09640_c3

/-! Basic algebra and polynomial helpers. -/

lemma sqrt_ex (x : ℂ) : ∃ w : ℂ, x = w ^ 2 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq x (n := 2) (by norm_num)
  exact ⟨w, hw.symm⟩

lemma sg (r : ℕ) : ((-1 : ℂ) ^ r) * (-1) ^ r = 1 := by
  rw [← mul_pow]; norm_num

lemma sg_ne (r : ℕ) : ((-1 : ℂ) ^ r) ≠ 0 := by
  have h := sg r
  intro h0
  rw [h0] at h
  simp at h

lemma unit_cases (s : ℤˣ) : s = 1 ∨ s = -1 := Int.units_eq_one_or s

lemma ev_aeval (p : Fin 3 → ℂ) (P : Polynomial ℂ) :
    eval p (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) ℂ) P) = P.eval (p 2) := by
  have h := Polynomial.hom_eval₂ P (algebraMap ℂ (MvPolynomial (Fin 3) ℂ)) (eval p) (X 2)
  rw [Polynomial.aeval_def, h]
  have : (eval p).comp (algebraMap ℂ (MvPolynomial (Fin 3) ℂ)) = RingHom.id ℂ := by
    ext x; simp [MvPolynomial.algebraMap_eq]
  rw [this, MvPolynomial.eval_X]; rfl

lemma d_aeval (p : Fin 3 → ℂ) (P : Polynomial ℂ) (i : Fin 3) :
    eval p (pderiv i (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) ℂ) P)) =
      P.derivative.eval (p 2) * eval p (pderiv i (X 2 : MvPolynomial (Fin 3) ℂ)) := by
  rw [Derivation.map_aeval]; simp [ev_aeval]

lemma bind₁_aeval (φ : Fin 3 → MvPolynomial (Fin 3) ℂ) (P : Polynomial ℂ) :
    bind₁ φ (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) ℂ) P) =
      Polynomial.aeval (φ 2) P := by
  have h := Polynomial.hom_eval₂ P (algebraMap ℂ (MvPolynomial (Fin 3) ℂ))
    (bind₁ φ).toRingHom (X 2)
  rw [Polynomial.aeval_def, Polynomial.aeval_def]
  change (bind₁ φ).toRingHom (Polynomial.eval₂ (algebraMap ℂ (MvPolynomial (Fin 3) ℂ)) (X 2) P) = _
  rw [h]
  have : (bind₁ φ).toRingHom.comp (algebraMap ℂ (MvPolynomial (Fin 3) ℂ)) =
      algebraMap ℂ (MvPolynomial (Fin 3) ℂ) := by
    ext x; simp [MvPolynomial.algebraMap_eq]
  rw [this]
  exact congrArg (fun x => Polynomial.eval₂ (algebraMap ℂ (MvPolynomial (Fin 3) ℂ)) x P)
    (bind₁_X_right φ 2)

lemma divX_identity (P : Polynomial ℂ) :
    Polynomial.X * P.divX + Polynomial.C (P.eval 0) = P := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact Polynomial.X_mul_divX_add P

lemma divX_X_mul_add_C (q : Polynomial ℂ) (c : ℂ) :
    (Polynomial.X * q + Polynomial.C c).divX = q := by
  ext n
  simp [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

lemma divX_monic_and_deg {N : ℕ} (hN : 1 ≤ N) {Q : Polynomial ℂ}
    (hM : Q.Monic) (hd : Q.natDegree = N) :
    Q.divX.Monic ∧ Q.divX.natDegree = N - 1 := by
  have hdeg : Q.divX.natDegree = N - 1 := by
    rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, hd]
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_divX]
  have h1 : N - 1 + 1 = N := by omega
  rw [h1, ← hd]
  exact hM

lemma prod_X_sub_sq_monic_deg {N : ℕ} (h : Fin N → ℂ) :
    (∏ i : Fin N, (Polynomial.X - Polynomial.C (h i ^ 2))).Monic ∧
    (∏ i : Fin N, (Polynomial.X - Polynomial.C (h i ^ 2))).natDegree = N := by
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      (Polynomial.X - Polynomial.C (h i ^ 2)).Monic :=
    fun i _ => Polynomial.monic_X_sub_C _
  refine ⟨Polynomial.monic_prod_of_monic _ _ hm, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ hm]
  simp_rw [Polynomial.natDegree_X_sub_C]
  simp

lemma exists_sq_roots {r : ℕ} {P : Polynomial ℂ} (hM : P.Monic) (hd : P.natDegree = r) :
    ∃ h : Fin r → ℂ, P = ∏ i, (Polynomial.X - Polynomial.C (h i ^ 2)) := by
  have hsp := IsAlgClosed.splits P
  have hc : P.roots.card = r := by rw [← hd]; exact (Polynomial.splits_iff_card_roots.mp hsp)
  obtain ⟨l, hl⟩ := Quot.exists_rep P.roots
  have hl' : (l : Multiset ℂ) = P.roots := hl
  have hlen : l.length = r := by rw [← hc, ← hl']; simp
  subst hlen
  choose g hg using fun i : Fin l.length => sqrt_ex (l.get i)
  refine ⟨g, ?_⟩
  have := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hM (by rw [hc, hd])
  conv_lhs => rw [← this, ← hl']
  simp_rw [← hg]
  rw [Multiset.map_coe, Multiset.prod_coe]
  conv_lhs => rw [← List.ofFn_get l, List.map_ofFn, List.prod_ofFn]
  rfl

lemma split_at {r : ℕ} (h : Fin r → ℂ) (z : ℂ) :
    ∃ Q : Polynomial ℂ, Q.eval z ≠ 0 ∧
      ∏ i, (Polynomial.X - Polynomial.C (h i ^ 2)) =
        (Polynomial.X - Polynomial.C z) ^ (Finset.univ.filter fun i => h i ^ 2 = z).card * Q := by
  classical
  refine ⟨∏ i ∈ Finset.univ.filter (fun i => ¬ h i ^ 2 = z),
    (Polynomial.X - Polynomial.C (h i ^ 2)), ?_, ?_⟩
  · rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro i hi
    simp only [Finset.mem_filter] at hi
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact fun h0 => hi.2 (sub_eq_zero.mp h0).symm
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => h i ^ 2 = z)]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => Polynomial.X - Polynomial.C z), Finset.prod_const]
    intro i hi
    simp only [Finset.mem_filter] at hi
    rw [hi.2]

/-! Part 1: Simple roots of D_N, Weyl group, and Chevalley quotient piD. -/

lemma e_apply {N : ℕ} (i : Fin N) (s : ℤˣ) (l : Fin N) :
    e i s l = if l = i then (s : ℤ) else 0 := by
  simp [e, Pi.single_apply]

lemma e_neg {N : ℕ} (i : Fin N) (t : ℤˣ) : e i (-t) = - e i t := by
  ext l; simp only [e_apply, Pi.neg_apply]; split_ifs <;> simp

lemma root_apply {N : ℕ} {i j : Fin N} (s t : ℤˣ) (l : Fin N) :
    (e i s + e j t) l = (if l = i then (s : ℤ) else 0) + (if l = j then (t : ℤ) else 0) := by
  simp [e, Pi.single_apply]

lemma root_sum {N : ℕ} {i j : Fin N} (s t : ℤˣ) (H : Fin N → ℂ) :
    ∑ l, (((e i s + e j t) l : ℤ) : ℂ) * H l = (s : ℤ) * H i + (t : ℤ) * H j := by
  simp_rw [root_apply]
  push_cast
  simp [add_mul, Finset.sum_add_distrib]

lemma simpleRootD_mem_rootsD {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    simpleRootD hN k ∈ rootsD N := by
  unfold simpleRootD
  split_ifs with hk
  · refine ⟨k, ⟨k.1 + 1, hk⟩, 1, -1, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · rw [e_neg, sub_eq_add_neg]
  · refine ⟨⟨N - 2, by omega⟩, ⟨N - 1, by omega⟩, 1, 1, ?_, rfl⟩
    intro h; have := congrArg Fin.val h; dsimp at this; omega

lemma range_piD {N : ℕ} (hN : 2 ≤ N) : Set.range (piD N) = BaseD N := by
  ext ⟨q, p⟩
  simp only [Set.mem_range, BaseD, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h', hEq⟩
    have h1 := congrArg Prod.fst hEq
    dsimp [piD] at h1
    rw [← h1]
    obtain ⟨hm, hd⟩ := prod_X_sub_sq_monic_deg h'
    exact divX_monic_and_deg (by omega) hm hd
  · rintro ⟨hqM, hqd⟩
    let Q : Polynomial ℂ := Polynomial.X * q + Polynomial.C ((-1 : ℂ) ^ N * p ^ 2)
    have hXqM : (Polynomial.X * q).Monic := (Polynomial.monic_X).mul hqM
    have hXqd : (Polynomial.X * q).natDegree = N := by
      rw [Polynomial.natDegree_X_mul hqM.ne_zero, hqd]; omega
    have hQM : Q.Monic := by
      apply Polynomial.Monic.add_of_left hXqM
      rw [Polynomial.degree_eq_natDegree hXqM.ne_zero, hXqd]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (show 0 < N by omega))
    have hQd : Q.natDegree = N := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hXqd
      · rw [Polynomial.natDegree_C, hXqd]; omega
    obtain ⟨h, hQ⟩ := exists_sq_roots hQM hQd
    have h0 : Q.eval 0 = (-1 : ℂ) ^ N * p ^ 2 := by simp [Q]
    have h0' : Q.eval 0 = (-1 : ℂ) ^ N * (∏ i, h i) ^ 2 := by
      rw [hQ, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
      rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, ← Finset.prod_pow]
    have hsq : (∏ i, h i) ^ 2 = p ^ 2 := by
      apply mul_left_cancel₀ (sg_ne N)
      rw [← h0', h0]
    have hdiv : Q.divX = q := divX_X_mul_add_C q _
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hp
    · refine ⟨h, ?_⟩
      simp only [piD, ← hQ, hdiv, hp]
    · let i0 : Fin N := ⟨0, by omega⟩
      let h' : Fin N → ℂ := fun i => if i = i0 then -h i else h i
      refine ⟨h', ?_⟩
      have hsq' : ∀ i, h' i ^ 2 = h i ^ 2 := by
        intro i; dsimp [h']; split_ifs <;> ring
      have hprod : ∏ i, h' i = p := by
        have hsplit := Finset.mul_prod_erase Finset.univ h' (Finset.mem_univ i0)
        have hsplit2 := Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i0)
        have herase : ∏ i ∈ Finset.univ.erase i0, h' i = ∏ i ∈ Finset.univ.erase i0, h i := by
          apply Finset.prod_congr rfl
          intro i hi
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          simp [h', hne]
        rw [← hsplit, herase]
        have hi0 : h' i0 = -h i0 := by simp [h']
        rw [hi0, neg_mul, hsplit2, hp, neg_neg]
      simp only [piD, hsq', ← hQ, hdiv, hprod]

lemma exists_perm_of_multiset_eq {N : ℕ} {α : Type*} (f g : Fin N → α)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, g i = f (σ i) := by
  classical
  have hcard : ∀ y : α,
      Fintype.card {i : Fin N // g i = y} = Fintype.card {i : Fin N // f i = y} := by
    intro y
    have hcnt : ∀ u : Fin N → α,
        Fintype.card {i : Fin N // u i = y} = Multiset.count y (Finset.univ.val.map u) := by
      intro u
      rw [Fintype.card_subtype, Multiset.count_map]
      change (Finset.univ.val.filter (fun i => u i = y)).card =
        (Finset.univ.val.filter (fun i => y = u i)).card
      simp_rw [eq_comm]
    rw [hcnt g, hcnt f, h]
  let eFib : ∀ y : α, {i : Fin N // g i = y} ≃ {i : Fin N // f i = y} :=
    fun y => Fintype.equivOfCardEq (hcard y)
  let σ : Equiv.Perm (Fin N) :=
    (Equiv.sigmaFiberEquiv g).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv f))
  refine ⟨σ, fun i => ?_⟩
  have h1 : σ i = (eFib (g i) ⟨i, rfl⟩).1 := rfl
  rw [h1, (eFib (g i) ⟨i, rfl⟩).2]

lemma piD_eq_iff_weyl {N : ℕ} (hN : 2 ≤ N) (h₁ h₂ : Fin N → ℂ) :
    piD N h₁ = piD N h₂ ↔ WeylEquivD h₁ h₂ := by
  classical
  constructor
  · intro hEq
    have hdiv : (∏ i : Fin N, (Polynomial.X - Polynomial.C (h₁ i ^ 2))).divX =
        (∏ i : Fin N, (Polynomial.X - Polynomial.C (h₂ i ^ 2))).divX := congrArg Prod.fst hEq
    have hpf : ∏ i : Fin N, h₁ i = ∏ i : Fin N, h₂ i := congrArg Prod.snd hEq
    let Q₁ := ∏ i : Fin N, (Polynomial.X - Polynomial.C (h₁ i ^ 2))
    let Q₂ := ∏ i : Fin N, (Polynomial.X - Polynomial.C (h₂ i ^ 2))
    have hev0 : Q₁.eval 0 = Q₂.eval 0 := by
      simp only [Q₁, Q₂, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, zero_sub, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_pow, Finset.prod_pow, hpf]
    have hQ : Q₁ = Q₂ := by
      rw [← divX_identity Q₁, ← divX_identity Q₂, hdiv, hev0]
    have hroots : Finset.univ.val.map (fun i => h₁ i ^ 2) =
        Finset.univ.val.map (fun i => h₂ i ^ 2) := by
      have hr : ∀ h : Fin N → ℂ,
          (∏ i : Fin N, (Polynomial.X - Polynomial.C (h i ^ 2))).roots =
            Finset.univ.val.map (fun i => h i ^ 2) := by
        intro h
        have hne : (∏ i : Fin N, (Polynomial.X - Polynomial.C (h i ^ 2))) ≠ 0 :=
          (prod_X_sub_sq_monic_deg h).1.ne_zero
        rw [Polynomial.roots_prod _ _ hne]
        simp_rw [Polynomial.roots_X_sub_C]
        simp
      rw [← hr h₁, ← hr h₂]
      exact congrArg Polynomial.roots hQ
    obtain ⟨σ, hσ⟩ := exists_perm_of_multiset_eq _ _ hroots
    have hex : ∀ i : Fin N, ∃ ε : ℤˣ, h₂ i = ((ε : ℤ) : ℂ) * h₁ (σ i) := by
      intro i
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hσ i) with h1 | h1
      · exact ⟨1, by simpa using h1⟩
      · exact ⟨-1, by simpa using h1⟩
    choose ε hε using hex
    have hεprod : ∏ i : Fin N, ((ε i : ℤ) : ℂ) = (((∏ i : Fin N, ε i : ℤˣ) : ℤ) : ℂ) := by
      rw [← Int.cast_prod]
      congr 1
      exact (map_prod (Units.coeHom ℤ) ε Finset.univ).symm
    rcases unit_cases (∏ i, ε i) with hprod | hprod
    · exact ⟨σ, ε, hprod, hε⟩
    · have hzero : ∃ i₀ : Fin N, h₁ (σ i₀) = 0 := by
        by_contra hall
        push Not at hall
        have hp2 : ∏ i, h₂ i = - ∏ i, h₁ i := by
          calc ∏ i, h₂ i = ∏ i, (((ε i : ℤ) : ℂ) * h₁ (σ i)) :=
                Finset.prod_congr rfl fun i _ => hε i
            _ = (∏ i, ((ε i : ℤ) : ℂ)) * (∏ i, h₁ (σ i)) := Finset.prod_mul_distrib
            _ = ((↑(∏ i, ε i) : ℤ) : ℂ) * (∏ i, h₁ i) := by
                rw [Equiv.prod_comp σ h₁, hεprod]
            _ = - ∏ i, h₁ i := by rw [hprod]; simp
        have hp1 : ∏ i, h₁ i ≠ 0 := by
          rw [← Equiv.prod_comp σ h₁, Finset.prod_ne_zero_iff]
          exact fun i _ => hall i
        rw [← hpf] at hp2
        exact hp1 (by linear_combination hp2 / 2)
      obtain ⟨i₀, hi₀⟩ := hzero
      let ε' : Fin N → ℤˣ := fun i => if i = i₀ then -ε i else ε i
      refine ⟨σ, ε', ?_, ?_⟩
      · have hsplit := Finset.mul_prod_erase Finset.univ ε' (Finset.mem_univ i₀)
        have hsplit2 := Finset.mul_prod_erase Finset.univ ε (Finset.mem_univ i₀)
        have herase : ∏ i ∈ Finset.univ.erase i₀, ε' i = ∏ i ∈ Finset.univ.erase i₀, ε i := by
          apply Finset.prod_congr rfl
          intro i hi
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [ε', hne]
        rw [← hsplit, herase]
        have hi0 : ε' i₀ = -ε i₀ := by simp [ε']
        rw [hi0, neg_mul, hsplit2, hprod, neg_neg]
      · intro i
        by_cases hi : i = i₀
        · subst hi
          have h20 : h₂ i = 0 := by rw [hε i, hi₀, mul_zero]
          rw [h20, hi₀, mul_zero]
        · simp [ε', hi, hε i]
  · rintro ⟨σ, ε, hprod, hε⟩
    ext1
    · dsimp [piD]
      congr 1
      have hsq : ∀ i, h₂ i ^ 2 = h₁ (σ i) ^ 2 := by
        intro i
        rw [hε i, mul_pow]
        rcases unit_cases (ε i) with h1 | h1 <;> simp [h1]
      simp_rw [hsq]
      exact (Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (h₁ i ^ 2))).symm
    · dsimp [piD]
      have hεprod : ∏ i : Fin N, ((ε i : ℤ) : ℂ) = (((∏ i : Fin N, ε i : ℤˣ) : ℤ) : ℂ) := by
        rw [← Int.cast_prod]
        congr 1
        exact (map_prod (Units.coeHom ℤ) ε Finset.univ).symm
      symm
      calc ∏ i, h₂ i = ∏ i, (((ε i : ℤ) : ℂ) * h₁ (σ i)) :=
            Finset.prod_congr rfl fun i _ => hε i
        _ = (∏ i, ((ε i : ℤ) : ℂ)) * (∏ i, h₁ (σ i)) := Finset.prod_mul_distrib
        _ = ((↑(∏ i, ε i) : ℤ) : ℂ) * (∏ i, h₁ i) := by
            rw [Equiv.prod_comp σ h₁, hεprod]
        _ = ∏ i, h₁ i := by rw [hprod]; simp

/-! Unified root-system decomposition lemmas for D_N. -/

def clsD {N : ℕ} (h' : Fin N → ℂ) (z : ℂ) : Set (Fin N → ℤ) :=
  {α ∈ vanishingD h' | ∀ i, α i ≠ 0 → h' i ^ 2 = z}

lemma mem_clsD {N : ℕ} (h' : Fin N → ℂ) (z : ℂ) (α : Fin N → ℤ) :
    α ∈ clsD h' z ↔ ∃ i j s t, i ≠ j ∧ α = e i s + e j t ∧
      h' i ^ 2 = z ∧ h' j ^ 2 = z ∧
      ((s : ℤ) : ℂ) * h' i + ((t : ℤ) : ℂ) * h' j = 0 := by
  constructor
  · rintro ⟨⟨⟨i, j, s, t, hij, rfl⟩, h0⟩, h1⟩
    refine ⟨i, j, s, t, hij, rfl, h1 i ?_, h1 j ?_, ?_⟩
    · simp [e_apply, hij]
    · simp [e_apply, hij.symm]
    · rw [← root_sum]; exact h0
  · rintro ⟨i, j, s, t, hij, rfl, hi, hj, h0⟩
    refine ⟨⟨⟨i, j, s, t, hij, rfl⟩, ?_⟩, ?_⟩
    · change ∑ l, (((e i s + e j t) l : ℤ) : ℂ) * h' l = 0
      rw [root_sum]; exact h0
    · intro l hl
      by_cases h1 : l = i
      · rw [h1]; exact hi
      · by_cases h2 : l = j
        · rw [h2]; exact hj
        · simp [e_apply, h1, h2] at hl

lemma clsD_rootA {N : ℕ} (h' : Fin N → ℂ) (z : ℂ) (hz : z ≠ 0) (k : ℕ)
    (hk : Fintype.card {i : Fin N // h' i ^ 2 = z} = k + 1) :
    RootA k (clsD h' z) := by
  classical
  obtain ⟨w, hw⟩ := sqrt_ex z
  have hw0 : w ≠ 0 := by rintro rfl; exact hz (by rw [hw]; ring)
  have hs : ∀ i : {i : Fin N // h' i ^ 2 = z},
      ∃ s : ℤˣ, h' i.1 = ((s : ℤ) : ℂ) * w := by
    rintro ⟨i, hi⟩
    rw [hw] at hi
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with h1 | h1
    · exact ⟨1, by simpa using h1⟩
    · exact ⟨-1, by simpa using h1⟩
  choose s hs using hs
  let E := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨E.toEmbedding.trans (Function.Embedding.subtype _), fun a => s (E a), ?_⟩
  ext α
  rw [mem_clsD]
  simp only [Set.mem_ofPred_eq, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨i, j, σ, τ, hij, rfl, hi, hj, h0⟩
    have hi' := hs ⟨i, hi⟩
    have hj' := hs ⟨j, hj⟩
    obtain ⟨a, ha⟩ := E.surjective ⟨i, hi⟩
    obtain ⟨b, hb⟩ := E.surjective ⟨j, hj⟩
    have hab : a ≠ b := by
      rintro rfl; rw [ha] at hb; exact hij (congrArg Subtype.val hb)
    simp only at hi' hj'
    rw [hi', hj'] at h0
    have h1 : ((σ * s ⟨i, hi⟩ + τ * s ⟨j, hj⟩ : ℤ) : ℂ) = 0 := by
      apply mul_right_cancel₀ hw0; push_cast; linear_combination h0
    have h2 : (σ * s ⟨i, hi⟩ + τ * s ⟨j, hj⟩ : ℤ) = 0 := by exact_mod_cast h1
    rcases unit_cases (s ⟨i, hi⟩) with h3 | h3 <;> rcases unit_cases (s ⟨j, hj⟩) with h4 | h4 <;>
      rcases unit_cases σ with h5 | h5 <;> rcases unit_cases τ with h6 | h6 <;>
      simp [h3, h4, h5, h6] at h2
    all_goals first
      | (refine ⟨a, b, hab, ?_⟩; rw [ha, hb, h3, h4, h5, h6]; simp [e_neg, sub_eq_add_neg]; done)
      | (refine ⟨b, a, hab.symm, ?_⟩; rw [ha, hb, h3, h4, h5, h6]
         simp [e_neg, sub_eq_add_neg, add_comm]; done)
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨(E a).1, (E b).1, s (E a), -s (E b), ?_, ?_, (E a).2, (E b).2, ?_⟩
    · intro h1; exact hab (E.injective (Subtype.ext h1))
    · rw [e_neg, sub_eq_add_neg]
    · rw [hs (E a), hs (E b)]
      rcases unit_cases (s (E a)) with h3 | h3 <;> rcases unit_cases (s (E b)) with h4 | h4 <;>
        simp [h3, h4]

lemma clsD_rootD {N : ℕ} (h' : Fin N → ℂ) (m : ℕ)
    (hm : Fintype.card {i : Fin N // h' i ^ 2 = 0} = m) :
    RootD m (clsD h' 0) := by
  classical
  let E := (Fintype.equivFinOfCardEq hm).symm
  refine ⟨E.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  ext α
  rw [mem_clsD]
  simp only [Set.mem_ofPred_eq, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨i, j, σ, τ, hij, rfl, hi, hj, -⟩
    obtain ⟨a, ha⟩ := E.surjective ⟨i, hi⟩
    obtain ⟨b, hb⟩ := E.surjective ⟨j, hj⟩
    refine ⟨a, b, σ, τ, ?_, by rw [ha, hb]⟩
    rintro rfl; rw [ha] at hb; exact hij (congrArg Subtype.val hb)
  · rintro ⟨a, b, σ, τ, hab, rfl⟩
    refine ⟨(E a).1, (E b).1, σ, τ, ?_, rfl, (E a).2, (E b).2, ?_⟩
    · intro h1; exact hab (E.injective (Subtype.ext h1))
    · have h1 := (E a).2
      have h2 := (E b).2
      rw [pow_eq_zero_iff two_ne_zero] at h1 h2
      rw [h1, h2]; ring

lemma clsD_pair_zero {N : ℕ} (h' : Fin N → ℂ) (i₀ i₁ : Fin N) (hne : i₀ ≠ i₁)
    (h0 : ∀ i, h' i = 0 ↔ i = i₀ ∨ i = i₁) (α : Fin N → ℤ) :
    α ∈ clsD h' 0 ↔ ∃ s t : ℤˣ, α = e i₀ s + e i₁ t := by
  rw [mem_clsD]
  constructor
  · rintro ⟨i, j, σ, τ, hij, rfl, hi, hj, -⟩
    have hi' : i = i₀ ∨ i = i₁ := (h0 i).mp (by simpa using hi)
    have hj' : j = i₀ ∨ j = i₁ := (h0 j).mp (by simpa using hj)
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact absurd rfl hij
    · exact ⟨σ, τ, rfl⟩
    · exact ⟨τ, σ, add_comm _ _⟩
    · exact absurd rfl hij
  · rintro ⟨s, t, rfl⟩
    have hi0 : h' i₀ = 0 := (h0 i₀).mpr (Or.inl rfl)
    have hi1 : h' i₁ = 0 := (h0 i₁).mpr (Or.inr rfl)
    exact ⟨i₀, i₁, s, t, hne, rfl, by simp [hi0], by simp [hi1], by simp [hi0, hi1]⟩

lemma pair_val0 {N : ℕ} {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁) (s t : ℤˣ) :
    (e i₀ s + e i₁ t : Fin N → ℤ) i₀ = s := by
  simp [e_apply, hne]

lemma pair_val1 {N : ℕ} {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁) (s t : ℤˣ) :
    (e i₀ s + e i₁ t : Fin N → ℤ) i₁ = t := by
  simp [e_apply, hne.symm]

lemma pair_rootA {N : ℕ} (h' : Fin N → ℂ) (i₀ i₁ : Fin N) (hne : i₀ ≠ i₁)
    (h0 : ∀ i, h' i = 0 ↔ i = i₀ ∨ i = i₁) (u : ℤˣ) :
    RootA 1 {α ∈ clsD h' 0 | α i₀ * α i₁ = (u : ℤ)} := by
  let em : Fin 2 ↪ Fin N := ⟨![i₀, i₁], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [hne, hne.symm] at hab ⊢⟩
  refine ⟨em, ![1, -u], ?_⟩
  ext α
  simp only [Set.mem_ofPred_eq, clsD_pair_zero h' i₀ i₁ hne h0]
  constructor
  · rintro ⟨⟨s, t, rfl⟩, h1⟩
    rw [pair_val0 hne, pair_val1 hne] at h1
    have h3 : s * t = u := by exact_mod_cast h1
    subst h3
    rcases unit_cases s with rfl | rfl
    · refine ⟨0, 1, by simp, ?_⟩
      show _ = e i₀ 1 - e i₁ (-(1 * t))
      rw [e_neg, one_mul]; abel
    · refine ⟨1, 0, by simp, ?_⟩
      show _ = e i₁ (-(-1 * t)) - e i₀ 1
      rw [e_neg, neg_one_mul, neg_neg]; abel
  · rintro ⟨a, b, hab, rfl⟩
    have key1 : e i₀ 1 - e i₁ (-u) = e i₀ 1 + e i₁ u := by rw [e_neg]; abel
    have key2 : e i₁ (-u) - e i₀ 1 = e i₀ (-1) + e i₁ (-u) := by rw [e_neg _ 1]; abel
    fin_cases a <;> fin_cases b
    · simp at hab
    · show (∃ s t, e i₀ 1 - e i₁ (-u) = _) ∧
        (e i₀ 1 - e i₁ (-u) : Fin N → ℤ) i₀ * (e i₀ 1 - e i₁ (-u) : Fin N → ℤ) i₁ = (u : ℤ)
      rw [key1, pair_val0 hne, pair_val1 hne]
      exact ⟨⟨1, u, rfl⟩, by simp⟩
    · show (∃ s t, e i₁ (-u) - e i₀ 1 = _) ∧
        (e i₁ (-u) - e i₀ 1 : Fin N → ℤ) i₀ * (e i₁ (-u) - e i₀ 1 : Fin N → ℤ) i₁ = (u : ℤ)
      rw [key2, pair_val0 hne, pair_val1 hne]
      exact ⟨⟨-1, -u, rfl⟩, by simp⟩
    · simp at hab

lemma pair_orth {N : ℕ} {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁) {s t s' t' u : ℤˣ}
    (h1 : (s : ℤ) * t = u) (h2 : (s' : ℤ) * t' = (-u : ℤˣ)) :
    ∑ i : Fin N, (e i₀ s + e i₁ t : Fin N → ℤ) i * (e i₀ s' + e i₁ t' : Fin N → ℤ) i = 0 := by
  have hsum : ∑ i : Fin N,
      (e i₀ s + e i₁ t : Fin N → ℤ) i * (e i₀ s' + e i₁ t' : Fin N → ℤ) i =
      (s : ℤ) * s' + t * t' := by
    have hsupp : ∀ i : Fin N, i ∉ ({i₀, i₁} : Finset (Fin N)) →
        (e i₀ s + e i₁ t : Fin N → ℤ) i * (e i₀ s' + e i₁ t' : Fin N → ℤ) i = 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [e_apply, hi.1, hi.2]
    rw [← Finset.sum_subset (Finset.subset_univ {i₀, i₁}) (fun i _ hi => hsupp i hi)]
    rw [Finset.sum_pair hne, pair_val0 hne, pair_val1 hne, pair_val0 hne, pair_val1 hne]
  rw [hsum]
  rw [Units.val_neg] at h2
  rcases unit_cases s with rfl | rfl <;> rcases unit_cases t with rfl | rfl <;>
    rcases unit_cases s' with rfl | rfl <;> rcases unit_cases t' with rfl | rfl <;>
    rcases unit_cases u with rfl | rfl <;> simp at h1 h2 ⊢

/-! Unified local singularity normal form lemma for X 1 ^ 2 + X 2 * G. -/

lemma localA_of_product (F G : MvPolynomial (Fin 3) ℂ) (p : Fin 3 → ℂ)
    (hF : F = X 1 ^ 2 + X 2 * G) (h1 : p 1 = 0) (h2 : p 2 = 0)
    (hg0 : eval p G = 0) (hd0 : eval p (pderiv 0 G) ≠ 0) (hd1 : eval p (pderiv 1 G) = 0) :
    LocalA 1 F p := by
  have hhalf : (C (1 / 2 : ℂ) : MvPolynomial (Fin 3) ℂ) * C (1 / 2) * 4 = 1 := by
    rw [show (4 : MvPolynomial (Fin 3) ℂ) = C 4 from (map_ofNat C 4).symm, ← C_mul, ← C_mul]
    norm_num
  refine ⟨C (1 / 2) * (X 2 + G), C (1 / 2) * (X 2 - G), X 1, 1, 1, 1, -1,
    ⟨by simp [hg0, h2], by simp [hg0, h2], by simp [h1], ?_⟩,
    by simp, by simp, by simp, by simp, ?_⟩
  · simp [Matrix.det_fin_three, pderiv_X, Pi.single_apply, hd1, Derivation.leibniz]
    intro h
    apply hd0
    linear_combination -2 * h
  · rw [hF]
    linear_combination (-X 2 * G) * hhalf

/-! Part 2: Type B_r (A_{2r-1} - B_r - D_{r+2}). -/

lemma mem_subspaceOf_thetaB (r : ℕ) (h' : Fin (r + 2) → ℂ) :
    h' ∈ subspaceOf (thetaB r) ↔ h' ⟨r, by omega⟩ = 0 ∧ h' ⟨r + 1, by omega⟩ = 0 := by
  simp only [subspaceOf, thetaB, Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff,
    hyperplane, Set.mem_ofPred_eq]
  have hα1 : simpleRootD (by omega : 2 ≤ r + 2) ⟨r, by omega⟩ =
      e ⟨r, by omega⟩ 1 + e ⟨r + 1, by omega⟩ (-1) := by
    unfold simpleRootD
    rw [dif_pos (by omega : r + 1 < r + 2), e_neg, sub_eq_add_neg]
  have hα2 : simpleRootD (by omega : 2 ≤ r + 2) ⟨r + 1, by omega⟩ =
      e ⟨r, by omega⟩ 1 + e ⟨r + 1, by omega⟩ 1 := by
    unfold simpleRootD
    rw [dif_neg (by omega : ¬ (r + 1 + 1 < r + 2))]
    congr 1
  constructor
  · intro H
    have h1 := H _ (Or.inl rfl)
    have h2 := H _ (Or.inr rfl)
    rw [hα1, root_sum] at h1
    rw [hα2, root_sum] at h2
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul] at h1 h2
    exact ⟨by linear_combination (h1 + h2) / 2, by linear_combination (h2 - h1) / 2⟩
  · rintro ⟨hr0, hr1⟩ α (rfl | rfl)
    · rw [hα1, root_sum, hr0, hr1]; ring
    · rw [hα2, root_sum, hr0, hr1]; ring

lemma piD_subspaceOf_thetaB (r : ℕ) {h' : Fin (r + 2) → ℂ} (hh : h' ∈ subspaceOf (thetaB r)) :
    piD (r + 2) h' =
      baseChangeB (∏ i : Fin r, (Polynomial.X - Polynomial.C (h' ⟨i.1, by omega⟩ ^ 2))) := by
  obtain ⟨hr0, hr1⟩ := (mem_subspaceOf_thetaB r h').mp hh
  have hQ : ∏ i : Fin (r + 2), (Polynomial.X - Polynomial.C (h' i ^ 2)) =
      Polynomial.X * (Polynomial.X *
        ∏ i : Fin r, (Polynomial.X - Polynomial.C (h' ⟨i.1, by omega⟩ ^ 2))) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hlast1 : h' (Fin.last (r + 1)) = 0 := hr1
    have hlast0 : h' (Fin.castSucc (Fin.last r)) = 0 := hr0
    rw [hlast1, hlast0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero, sub_zero]
    have heq : ∏ i : Fin r, (Polynomial.X - Polynomial.C (h' (Fin.castSucc (Fin.castSucc i)) ^ 2)) =
        ∏ i : Fin r, (Polynomial.X - Polynomial.C (h' ⟨i.1, by omega⟩ ^ 2)) :=
      Finset.prod_congr rfl fun i _ => rfl
    rw [heq]
    ring
  have hpf : ∏ i : Fin (r + 2), h' i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨r, by omega⟩) hr0
  have hdiv : (Polynomial.X * (Polynomial.X *
      ∏ i : Fin r, (Polynomial.X - Polynomial.C (h' ⟨i.1, by omega⟩ ^ 2)))).divX =
      Polynomial.X * ∏ i : Fin r, (Polynomial.X - Polynomial.C (h' ⟨i.1, by omega⟩ ^ 2)) := by
    have h0 := divX_X_mul_add_C
      (Polynomial.X * ∏ i : Fin r, (Polynomial.X - Polynomial.C (h' ⟨i.1, by omega⟩ ^ 2))) 0
    rwa [map_zero, add_zero] at h0
  simp only [piD, baseChangeB, hQ, hpf, hdiv]

lemma baseChangeB_part (r : ℕ) :
    Set.image baseChangeB (BaseMonic r) = Set.image (piD (r + 2)) (subspaceOf (thetaB r)) ∧
    (∀ P ∈ BaseMonic r, invBaseChangeB (baseChangeB P) = P) ∧
    ∀ qp ∈ Set.image (piD (r + 2)) (subspaceOf (thetaB r)),
      invBaseChangeB qp ∈ BaseMonic r ∧ baseChangeB (invBaseChangeB qp) = qp := by
  have hinv : ∀ P : Polynomial ℂ, invBaseChangeB (baseChangeB P) = P := by
    intro P; simpa [invBaseChangeB, baseChangeB] using divX_X_mul_add_C P 0
  have himg : Set.image baseChangeB (BaseMonic r) =
      Set.image (piD (r + 2)) (subspaceOf (thetaB r)) := by
    ext qp
    simp only [Set.mem_image]
    constructor
    · rintro ⟨P, ⟨hM, hd⟩, rfl⟩
      obtain ⟨h, hP⟩ := exists_sq_roots hM hd
      let h' : Fin (r + 2) → ℂ := fun i =>
        if hi : i.1 < r then h ⟨i.1, hi⟩ else 0
      have hh : h' ∈ subspaceOf (thetaB r) := by
        rw [mem_subspaceOf_thetaB]
        exact ⟨by simp [h'], by simp [h']⟩
      refine ⟨h', hh, ?_⟩
      rw [piD_subspaceOf_thetaB r hh]
      congr 1
      rw [hP]
      apply Finset.prod_congr rfl
      intro i _
      simp [h', i.2]
    · rintro ⟨h', hh, rfl⟩
      let P := ∏ i : Fin r, (Polynomial.X - Polynomial.C (h' ⟨i.1, by omega⟩ ^ 2))
      refine ⟨P, prod_X_sub_sq_monic_deg _, (piD_subspaceOf_thetaB r hh).symm⟩
  refine ⟨himg, fun P _ => hinv P, ?_⟩
  intro qp hqp
  rw [← himg] at hqp
  obtain ⟨P, hP, rfl⟩ := hqp
  rw [hinv P]
  exact ⟨hP, rfl⟩

lemma ev_surfaceB (r : ℕ) (P : Polynomial ℂ) (p : Fin 3 → ℂ) :
    eval p (surfaceB r P) = p 1 ^ 2 + p 2 * (p 0 ^ 2 - 4 * (-1) ^ r * P.eval (p 2)) := by
  simp [surfaceB, ev_aeval]

lemma singB_iff (r : ℕ) (P : Polynomial ℂ) (p : Fin 3 → ℂ) :
    p ∈ singular (surfaceB r P) ↔ p 1 = 0 ∧ p 2 * p 0 = 0 ∧
      p 2 * (p 0 ^ 2 - 4 * (-1) ^ r * P.eval (p 2)) = 0 ∧
      p 0 ^ 2 = 4 * (-1) ^ r * (P.eval (p 2) + p 2 * P.derivative.eval (p 2)) := by
  have h0 : eval p (pderiv 0 (surfaceB r P)) = 2 * (p 2 * p 0) := by
    simp [surfaceB, Derivation.leibniz, Derivation.leibniz_pow, d_aeval, pderiv_X, Pi.single_apply]
    ring
  have h1 : eval p (pderiv 1 (surfaceB r P)) = 2 * p 1 := by
    simp [surfaceB, Derivation.leibniz, Derivation.leibniz_pow, d_aeval, pderiv_X, Pi.single_apply]
  have h2 : eval p (pderiv 2 (surfaceB r P)) =
      p 0 ^ 2 - 4 * (-1) ^ r * (P.eval (p 2) + p 2 * P.derivative.eval (p 2)) := by
    simp [surfaceB, Derivation.leibniz, Derivation.leibniz_pow, d_aeval, ev_aeval, pderiv_X,
      Pi.single_apply]
    ring
  simp only [singular, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff,
    and_true, ev_surfaceB]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h0, h1, h2]
  constructor
  · rintro ⟨a, b, c, d⟩
    have c' : p 1 = 0 := by simpa using c
    refine ⟨c', by simpa using b, by simpa [c'] using a, by linear_combination d⟩
  · rintro ⟨a, b, c, d⟩
    refine ⟨by rw [a, c]; ring, by rw [b]; ring, by rw [a]; ring, by linear_combination d⟩

lemma quotientB_part (r : ℕ) (P : Polynomial ℂ) :
    Set.image (quotB r) (fibreB P) = {q | eval q (surfaceB r P) = 0} ∧
      ∀ p ∈ fibreB P, symB r p ∈ fibreB P ∧
        ∀ p' ∈ fibreB P, quotB r p = quotB r p' ↔ p' = p ∨ p' = symB r p := by
  have hs := sg r
  constructor
  · ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq, ev_surfaceB]
    constructor
    · rintro ⟨⟨x, y, z⟩, hp, rfl⟩
      simp only [fibreB, Set.mem_ofPred_eq] at hp
      simp only [quotB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← hp]
      linear_combination (z ^ 2 * (x - (-1) ^ r * y) ^ 2) * Complex.I_sq
    · intro hq
      obtain ⟨z, hz⟩ := sqrt_ex (q 2)
      obtain ⟨d, hd1, hd2⟩ : ∃ d : ℂ, Complex.I * (z * d) = q 1 ∧
          d ^ 2 = q 0 ^ 2 - 4 * (-1) ^ r * P.eval (q 2) := by
        by_cases h0 : z = 0
        · obtain ⟨d, hd⟩ := sqrt_ex (q 0 ^ 2 - 4 * (-1) ^ r * P.eval (q 2))
          refine ⟨d, ?_, hd.symm⟩
          have : q 2 = 0 := by rw [hz, h0]; ring
          rw [this] at hq
          have h1 : q 1 = 0 := by simpa using hq
          rw [h0, h1]; ring
        · refine ⟨-Complex.I * q 1 / z, ?_, ?_⟩
          · field_simp
            linear_combination (-q 1) * Complex.I_sq
          · have hz2 : z ^ 2 ≠ 0 := pow_ne_zero _ h0
            apply mul_left_cancel₀ hz2
            have : z ^ 2 * (-Complex.I * q 1 / z) ^ 2 = Complex.I ^ 2 * q 1 ^ 2 := by
              field_simp
            rw [this, Complex.I_sq, ← hz]
            linear_combination -hq
      refine ⟨((q 0 + d) / 2, (-1) ^ r * (q 0 - d) / 2, z), ?_, ?_⟩
      · simp only [fibreB, Set.mem_ofPred_eq]
        rw [← hz]
        linear_combination (-(-1 : ℂ) ^ r / 4) * hd2 + P.eval (q 2) * hs
      · have e1 : (q 0 + d) / 2 + (-1) ^ r * ((-1) ^ r * (q 0 - d) / 2) = q 0 := by
          linear_combination ((q 0 - d) / 2) * hs
        have e2 : (q 0 + d) / 2 - (-1) ^ r * ((-1) ^ r * (q 0 - d) / 2) = d := by
          linear_combination (-(q 0 - d) / 2) * hs
        funext i
        fin_cases i
        · simpa [quotB] using e1
        · simp only [quotB]; simp only [e2]; simpa using hd1
        · simpa [quotB] using hz.symm
  · rintro ⟨x, y, z⟩ hp
    simp only [fibreB, Set.mem_ofPred_eq] at hp
    refine ⟨?_, ?_⟩
    · simp only [fibreB, symB, Set.mem_ofPred_eq]
      rw [neg_sq, ← hp]; linear_combination (x * y) * hs
    · rintro ⟨x', y', z'⟩ hp'
      simp only [fibreB, Set.mem_ofPred_eq] at hp'
      have hs0 := sg_ne r
      constructor
      · intro h
        have a0 : x + (-1) ^ r * y = x' + (-1) ^ r * y' := by simpa [quotB] using congrFun h 0
        have a1 : z * (x - (-1) ^ r * y) = z' * (x' - (-1) ^ r * y') := by
          simpa [quotB] using congrFun h 1
        have a2 : z ^ 2 = z' ^ 2 := by simpa [quotB] using congrFun h 2
        rw [← a2, ← hp] at hp'
        have key : ∀ t : ℂ, t * t = 1 → z' = t * z →
            x' - (-1) ^ r * y' = t * (x - (-1) ^ r * y) →
            ((x', y', z') : ℂ × ℂ × ℂ) = (x, y, z) ∨ (x', y', z') = symB r (x, y, z) := by
          intro t ht h1 h2
          rcases mul_self_eq_one_iff.mp ht with rfl | rfl
          · left
            have hx : x' = x := by linear_combination (-a0 + h2) / 2
            have hy : y' = y := by
              apply mul_left_cancel₀ hs0; linear_combination (-a0 - h2) / 2
            rw [hx, hy, h1, one_mul]
          · right
            have hx : x' = (-1) ^ r * y := by linear_combination (-a0 + h2) / 2
            have hy : y' = (-1) ^ r * x := by
              apply mul_left_cancel₀ hs0; linear_combination (-a0 - h2) / 2 - x * hs
            simp only [symB]
            rw [hx, hy, h1, neg_one_mul]
        by_cases hz : z = 0
        · have hz' : z' = 0 := by
            have : z' ^ 2 = 0 := by rw [← a2, hz]; ring
            simpa using this
          have : (x' - (-1) ^ r * y') ^ 2 = (x - (-1) ^ r * y) ^ 2 := by
            linear_combination (-(x + (-1) ^ r * y + x' + (-1) ^ r * y')) * a0 -
              4 * (-1) ^ r * hp'
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h3 | h3
          · exact key 1 (by ring) (by rw [hz, hz']; ring) (by rw [h3]; ring)
          · exact key (-1) (by ring) (by rw [hz, hz']; ring) (by rw [h3]; ring)
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp a2.symm with h3 | h3
          · refine key 1 (by ring) (by rw [h3]; ring) ?_
            apply mul_left_cancel₀ hz; rw [h3] at a1; linear_combination -a1
          · refine key (-1) (by ring) (by rw [h3]; ring) ?_
            apply mul_left_cancel₀ hz; rw [h3] at a1; linear_combination a1
      · rintro (h | h)
        · rw [h]
        · rw [h]
          funext i
          fin_cases i
          · simp [quotB, symB]; linear_combination -x * hs
          · simp [quotB, symB]; linear_combination (-Complex.I * z * x) * hs
          · simp [quotB, symB]

lemma pullbackB (r : ℕ) (P : Polynomial ℂ) :
    ∃ φ ψ, PolyAuto φ ψ ∧
      bind₁ φ (surfaceB r P) = C 4 * semiunivD (r + 2) (baseChangeB P) := by
  let φ : Fin 3 → MvPolynomial (Fin 3) ℂ := ![C 2 * X 0, C 2 * X 1, X 2]
  let ψ : Fin 3 → MvPolynomial (Fin 3) ℂ := ![C (1 / 2) * X 0, C (1 / 2) * X 1, X 2]
  refine ⟨φ, ψ, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [φ, ψ, bind₁_X_right, ← mul_assoc, ← C_mul]
  · intro i; fin_cases i <;> simp [φ, ψ, bind₁_X_right, ← mul_assoc, ← C_mul]
  · have h4 : (C (4 * (-1 : ℂ) ^ r) : MvPolynomial (Fin 3) ℂ) = C 4 * C ((-1 : ℂ) ^ r) := by
      rw [C_mul]
    have hsign : (C ((-1 : ℂ) ^ (r + 2 + 1)) : MvPolynomial (Fin 3) ℂ) = - C ((-1 : ℂ) ^ r) := by
      have : (-1 : ℂ) ^ (r + 2 + 1) = -((-1 : ℂ) ^ r) := by ring
      rw [this, map_neg]
    have h2sq : (C (2 : ℂ) : MvPolynomial (Fin 3) ℂ) ^ 2 = C 4 := by
      rw [← map_pow]; norm_num
    rw [surfaceB, semiunivD, baseChangeB, h4, hsign]
    simp only [map_add, map_mul, map_sub, map_pow, map_neg, bind₁_X_right, bind₁_C_right,
      bind₁_aeval, Polynomial.aeval_X, mul_zero, map_zero, zero_mul, add_zero,
      φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (X 1 ^ 2 + X 2 * X 0 ^ 2) * h2sq

lemma localA_B_ne (r : ℕ) (Q : Polynomial ℂ) (k : ℕ) (p : Fin 3 → ℂ) (h0 : p 0 = 0) (h1 : p 1 = 0)
    (h2 : p 2 ≠ 0) (hQ : Q.eval (p 2) ≠ 0) :
    LocalA k (surfaceB r ((Polynomial.X - Polynomial.C (p 2)) ^ (k + 1) * Q)) p := by
  refine ⟨X 0, X 2 - C (p 2), X 1, 1, 1, X 2, -C (4 * (-1) ^ r) * X 2 * Polynomial.aeval (X 2) Q,
    ⟨by simp [h0], by simp, by simp [h1], ?_⟩, by simp, by simp, by simpa using h2, ?_, ?_⟩
  · simp [Matrix.det_fin_three, pderiv_X, Pi.single_apply]
  · simp [ev_aeval, h2, hQ]
  · simp only [surfaceB, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
    ring

lemma localD_B_zero (r : ℕ) (Q : Polynomial ℂ) (k : ℕ) (p : Fin 3 → ℂ) (h0 : p 0 = 0) (h1 : p 1 = 0)
    (h2 : p 2 = 0) (hQ : Q.eval 0 ≠ 0) :
    LocalD (k + 2) (surfaceB r ((Polynomial.X - Polynomial.C 0) ^ k * Q)) p := by
  refine ⟨X 0, X 2, X 1, 1, 1, 1, -C (4 * (-1) ^ r) * Polynomial.aeval (X 2) Q,
    ⟨by simp [h0], by simp [h2], by simp [h1], ?_⟩, by simp, by simp, by simp, ?_, ?_⟩
  · simp [Matrix.det_fin_three, pderiv_X, Pi.single_apply]
  · simp [ev_aeval, h2, hQ]
  · simp only [surfaceB, map_mul, map_pow, map_sub, Polynomial.aeval_X,
      Polynomial.C_0, sub_zero, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from rfl]
    ring

lemma localA_B_zero (r : ℕ) (P : Polynomial ℂ) (p : Fin 3 → ℂ) (h0 : p 0 ≠ 0) (h1 : p 1 = 0)
    (h2 : p 2 = 0) (hP : p 0 ^ 2 = 4 * (-1) ^ r * P.eval 0) :
    LocalA 1 (surfaceB r P) p := by
  let R := P.divX
  have hP' : Polynomial.C (P.eval 0) + Polynomial.X * R = P := by
    rw [add_comm]; exact divX_identity P
  let G : MvPolynomial (Fin 3) ℂ :=
    X 0 ^ 2 - C (p 0 ^ 2) - C (4 * (-1) ^ r) * (X 2 * Polynomial.aeval (X 2) R)
  have hGs : surfaceB r P = X 1 ^ 2 + X 2 * G := by
    have : Polynomial.aeval (X 2 : MvPolynomial (Fin 3) ℂ) P =
        C (P.eval 0) + X 2 * Polynomial.aeval (X 2) R := by
      conv_lhs => rw [← hP']
      simp [MvPolynomial.algebraMap_eq]
    have h5 : (C (p 0 ^ 2) : MvPolynomial (Fin 3) ℂ) = C (4 * (-1) ^ r) * C (P.eval 0) := by
      rw [hP, C_mul]
    rw [surfaceB, this]
    dsimp [G]
    rw [h5]
    ring
  refine localA_of_product (surfaceB r P) G p hGs h1 h2 (by simp [G, h2]) ?_ ?_
  · simp only [G, map_sub, map_mul, Derivation.leibniz, Derivation.leibniz_pow, d_aeval,
      pderiv_X, pderiv_C, Pi.single_apply]
    simpa using h0
  · simp [G, Derivation.leibniz, Derivation.leibniz_pow, d_aeval, pderiv_X, Pi.single_apply]

lemma card_clsB {r : ℕ} (h' : Fin (r + 2) → ℂ) (hr0 : h' ⟨r, by omega⟩ = 0)
    (hr1 : h' ⟨r + 1, by omega⟩ = 0) (z : ℂ) :
    Fintype.card {i : Fin (r + 2) // h' i ^ 2 = z} =
      (Finset.univ.filter fun i : Fin r => h' ⟨i.1, by omega⟩ ^ 2 = z).card +
        if z = 0 then 2 else 0 := by
  classical
  have hcard : Fintype.card {i : Fin (r + 2) // h' i ^ 2 = z} =
      Fintype.card {x : Fin r ⊕ Fin 2 // h' (finSumFinEquiv x) ^ 2 = z} :=
    Fintype.card_congr (Equiv.subtypeEquiv finSumFinEquiv.symm fun i => by simp)
  rw [hcard, Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum, Fintype.card_subtype]
  have h1 : (Finset.univ.filter fun i : Fin r => h' (finSumFinEquiv (Sum.inl i)) ^ 2 = z) =
      (Finset.univ.filter fun i : Fin r => h' ⟨i.1, by omega⟩ ^ 2 = z) := by
    apply Finset.filter_congr
    intro i _
    rw [finSumFinEquiv_apply_left]
    rfl
  rw [h1]
  congr 1
  have h2 : ∀ j : Fin 2, h' (Fin.natAdd r j) = 0 := by
    intro j; fin_cases j
    · convert hr0 using 2; exact Fin.ext (by simp)
    · convert hr1 using 2; exact Fin.ext (by simp)
  simp only [finSumFinEquiv_apply_right, h2]
  by_cases hz : z = 0
  · simp [hz]
  · simp [hz, Ne.symm hz]

lemma singular_corresp_B (r : ℕ) (h' : Fin (r + 2) → ℂ) (hh : h' ∈ subspaceOf (thetaB r)) :
    let P := invBaseChangeB (piD (r + 2) h')
    thetaB r ⊆ vanishingD h' ∧
    ∃ piece : (Fin 3 → ℂ) → Set (Fin (r + 2) → ℤ),
      (∀ p ∈ singular (surfaceB r P),
        (∃ k, 1 ≤ k ∧ LocalA k (surfaceB r P) p ∧ RootA k (piece p)) ∨
        (∃ m, 3 ≤ m ∧ LocalD m (surfaceB r P) p ∧ RootD m (piece p))) ∧
      (⋃ p ∈ singular (surfaceB r P), piece p) = vanishingD h' ∧
      ∀ p ∈ singular (surfaceB r P), ∀ q ∈ singular (surfaceB r P), p ≠ q →
        ∀ α ∈ piece p, ∀ β ∈ piece q, ∑ i, α i * β i = 0 := by
  classical
  dsimp only
  have hsub : thetaB r ⊆ vanishingD h' := by
    intro α hα
    refine ⟨?_, ?_⟩
    · rcases hα with rfl | rfl <;> exact simpleRootD_mem_rootsD _ _
    · exact Set.mem_iInter₂.mp hh α hα
  refine ⟨hsub, ?_⟩
  obtain ⟨hr0, hr1⟩ := (mem_subspaceOf_thetaB r h').mp hh
  let h : Fin r → ℂ := fun i => h' ⟨i.1, by omega⟩
  set P := invBaseChangeB (piD (r + 2) h')
  have hP : P = ∏ i : Fin r, (Polynomial.X - Polynomial.C (h i ^ 2)) := by
    dsimp [P]
    rw [piD_subspaceOf_thetaB r hh]
    exact (baseChangeB_part r).2.1 _ (prod_X_sub_sq_monic_deg h)
  have hs0 := sg_ne r
  obtain ⟨x0, hx0⟩ := sqrt_ex (4 * (-1) ^ r * P.eval 0)
  have hP0 : P.eval 0 ≠ 0 → ∀ i : Fin (r + 2),
      h' i = 0 ↔ i = ⟨r, by omega⟩ ∨ i = ⟨r + 1, by omega⟩ := by
    intro hne i
    constructor
    · intro hi
      by_cases hir : i.1 < r
      · exfalso; apply hne
        rw [hP, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨i.1, hir⟩ : Fin r)) (by simp [h, hi])
      · have : i.1 = r ∨ i.1 = r + 1 := by omega
        rcases this with h1 | h1
        · left; exact Fin.ext h1
        · right; exact Fin.ext h1
    · rintro (rfl | rfl)
      · exact hr0
      · exact hr1
  have hx00 : P.eval 0 ≠ 0 → x0 ≠ 0 := by
    rintro h1 rfl; simp [h1] at hx0
  let i₀ : Fin (r + 2) := ⟨r, by omega⟩
  let i₁ : Fin (r + 2) := ⟨r + 1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  let sgn : (Fin 3 → ℂ) → ℤˣ := fun p => if p 0 = x0 then 1 else -1
  let piece : (Fin 3 → ℂ) → Set (Fin (r + 2) → ℤ) := fun p =>
    {α ∈ clsD h' (p 2) | p 2 = 0 → P.eval 0 ≠ 0 → α i₀ * α i₁ = (sgn p : ℤ)}
  have piece_ne : ∀ p, ¬ (p 2 = 0 ∧ P.eval 0 ≠ 0) → piece p = clsD h' (p 2) := by
    intro p hp; ext α
    simp only [piece, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _ h1 h2; exact absurd ⟨h1, h2⟩ hp
  have piece_eq : ∀ p, p 2 = 0 → P.eval 0 ≠ 0 →
      piece p = {α ∈ clsD h' 0 | α i₀ * α i₁ = (sgn p : ℤ)} := by
    intro p h1 h2; ext α; simp [piece, h1, h2]
  have mult : ∀ z : ℂ, z ≠ 0 →
      ((P.eval z = 0 ∧ P.derivative.eval z = 0) ↔
        2 ≤ (Finset.univ.filter fun i : Fin r => h i ^ 2 = z).card) := by
    intro z _
    obtain ⟨Q, hQ, hPQ⟩ := split_at h z
    rw [← hP] at hPQ
    generalize (Finset.univ.filter fun i : Fin r => h i ^ 2 = z).card = k at hPQ ⊢
    rw [hPQ]
    rcases k with _ | _ | k
    · simp [hQ]
    · simp [hQ]
    · simp [pow_succ]
  refine ⟨piece, ?_, ?_, ?_⟩
  · intro p hp
    rw [singB_iff] at hp
    obtain ⟨a1, a2, a3, a4⟩ := hp
    by_cases hz : p 2 = 0
    · by_cases h0 : P.eval 0 = 0
      · right
        have hp0 : p 0 = 0 := by rw [hz, h0] at a4; simpa using a4
        obtain ⟨Q, hQ, hPQ⟩ := split_at h 0
        have hc := card_clsB h' hr0 hr1 0
        rw [← hP] at hPQ
        change Fintype.card {i : Fin (r + 2) // h' i ^ 2 = 0} =
          (Finset.univ.filter fun i : Fin r => h i ^ 2 = 0).card + if (0 : ℂ) = 0 then 2 else 0 at hc
        generalize (Finset.univ.filter fun i : Fin r => h i ^ 2 = 0).card = k at hPQ hc
        have hk : 1 ≤ k := by
          rcases k with _ | k
          · rw [hPQ] at h0; simp [hQ] at h0
          · omega
        rw [piece_ne p (by simp [h0]), hz]
        refine ⟨k + 2, by omega, ?_, clsD_rootD h' _ (by simpa using hc)⟩
        rw [hPQ]
        exact localD_B_zero r Q k p hp0 a1 hz hQ
      · left
        have h4 : p 0 ^ 2 = 4 * (-1) ^ r * P.eval 0 := by rw [a4, hz]; ring
        refine ⟨1, le_rfl, localA_B_zero r P p ?_ a1 hz h4, ?_⟩
        · intro h5; rw [h5] at h4; simp [h0] at h4
        · rw [piece_eq p hz h0]; exact pair_rootA h' i₀ i₁ hi01 (hP0 h0) _
    · left
      have hp0 : p 0 = 0 := by simpa [hz] using a2
      have e1 : P.eval (p 2) = 0 := by rw [hp0] at a3; simpa [hz, hs0] using a3
      have e2 : P.derivative.eval (p 2) = 0 := by rw [hp0, e1] at a4; simpa [hz, hs0] using a4.symm
      have hk := (mult _ hz).mp ⟨e1, e2⟩
      obtain ⟨Q, hQ, hPQ⟩ := split_at h (p 2)
      have hc := card_clsB h' hr0 hr1 (p 2)
      rw [← hP] at hPQ
      change Fintype.card {i : Fin (r + 2) // h' i ^ 2 = p 2} =
        (Finset.univ.filter fun i : Fin r => h i ^ 2 = p 2).card + if p 2 = 0 then 2 else 0 at hc
      generalize (Finset.univ.filter fun i : Fin r => h i ^ 2 = p 2).card = k at hPQ hc hk
      obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      rw [piece_ne p (by simp [hz])]
      refine ⟨k, by omega, ?_, clsD_rootA h' _ hz k (by simpa [hz] using hc)⟩
      have := localA_B_ne r Q k p hp0 a1 hz hQ
      rwa [← hPQ] at this
  · apply Set.Subset.antisymm
    · intro α hα
      simp only [Set.mem_iUnion] at hα
      obtain ⟨p, _, hα⟩ := hα
      exact hα.1.1
    · intro α hα
      obtain ⟨⟨i, j, s, t, hij, rfl⟩, h0⟩ := hα
      change ∑ l, (((e i s + e j t) l : ℤ) : ℂ) * h' l = 0 at h0
      rw [root_sum] at h0
      have hsq : h' i ^ 2 = h' j ^ 2 := by
        rcases unit_cases s with rfl | rfl <;> rcases unit_cases t with rfl | rfl <;>
          simp at h0
        · rw [eq_neg_of_add_eq_zero_left h0]; ring
        · rw [show h' i = h' j by linear_combination h0]
        · rw [show h' i = h' j by linear_combination -h0]
        · rw [show h' i = -h' j by linear_combination -h0]; ring
      generalize hz : h' i ^ 2 = z at hsq
      have hmem : e i s + e j t ∈ clsD h' z :=
        (mem_clsD h' z _).mpr ⟨i, j, s, t, hij, rfl, hz, hsq.symm, h0⟩
      simp only [Set.mem_iUnion]
      by_cases hz0 : z = 0
      · subst hz0
        by_cases hp0 : P.eval 0 = 0
        · refine ⟨![0, 0, 0], ?_, ?_⟩
          · rw [singB_iff]; simp [hp0]
          · rw [piece_ne _ (by simp [hp0])]; simpa using hmem
        · obtain ⟨s', t', hst⟩ := (clsD_pair_zero h' i₀ i₁ hi01 (hP0 hp0) _).mp hmem
          rcases unit_cases (s' * t') with hu | hu
          · refine ⟨![x0, 0, 0], ?_, ?_⟩
            · rw [singB_iff]; simp [hx0]
            · rw [piece_eq _ (by simp) hp0]
              refine ⟨hmem, ?_⟩
              have : (s' : ℤ) * t' = 1 := by rw [← Units.val_mul, hu]; rfl
              rw [hst, pair_val0 hi01, pair_val1 hi01, this]; simp [sgn]
          · refine ⟨![-x0, 0, 0], ?_, ?_⟩
            · rw [singB_iff]; simp [hx0]
            · rw [piece_eq _ (by simp) hp0]
              refine ⟨hmem, ?_⟩
              have : (s' : ℤ) * t' = -1 := by rw [← Units.val_mul, hu]; rfl
              have hne : -x0 ≠ x0 := by
                intro h5; exact hx00 hp0 (by linear_combination (-1 / 2 : ℂ) * h5)
              rw [hst, pair_val0 hi01, pair_val1 hi01, this]; simp [sgn, hne]
      · refine ⟨![0, 0, z], ?_, ?_⟩
        · have hk : 2 ≤ (Finset.univ.filter fun i : Fin r => h i ^ 2 = z).card := by
            have hc := card_clsB h' hr0 hr1 z
            simp only [hz0, if_false, add_zero] at hc
            change Fintype.card {i : Fin (r + 2) // h' i ^ 2 = z} =
              (Finset.univ.filter fun i : Fin r => h i ^ 2 = z).card at hc
            rw [← hc]
            have : Nontrivial {i : Fin (r + 2) // h' i ^ 2 = z} :=
              ⟨⟨i, hz⟩, ⟨j, hsq.symm⟩, fun h6 => hij (congrArg Subtype.val h6)⟩
            exact Fintype.one_lt_card
          obtain ⟨b1, b2⟩ := (mult z hz0).mpr hk
          rw [singB_iff]; simp [b1, b2]
        · rw [piece_ne _ (by simp [hz0])]; simpa using hmem
  · intro p hp q hq hpq α hα β hβ
    rw [singB_iff] at hp hq
    obtain ⟨a1, a2, a3, a4⟩ := hp
    obtain ⟨b1, b2, b3, b4⟩ := hq
    by_cases h2 : p 2 = q 2
    · have h00 : p 0 ≠ q 0 := by
        intro h0; apply hpq; funext i; fin_cases i
        · exact h0
        · exact a1.trans b1.symm
        · exact h2
      by_cases hz : p 2 = 0
      · have hz' : q 2 = 0 := h2 ▸ hz
        rw [hz] at a4; rw [hz'] at b4
        have a5 : p 0 ^ 2 = x0 ^ 2 := by rw [a4, ← hx0]; ring
        have b5 : q 0 ^ 2 = x0 ^ 2 := by rw [b4, ← hx0]; ring
        have hp0 : P.eval 0 ≠ 0 := by
          intro h7
          rw [h7] at hx0
          rw [← hx0] at a5 b5
          apply h00
          rw [show p 0 = 0 by simpa using a5, show q 0 = 0 by simpa using b5]
        rw [piece_eq p hz hp0] at hα
        rw [piece_eq q hz' hp0] at hβ
        obtain ⟨α1, α2⟩ := hα
        obtain ⟨β1, β2⟩ := hβ
        obtain ⟨s, t, rfl⟩ := (clsD_pair_zero h' i₀ i₁ hi01 (hP0 hp0) _).mp α1
        obtain ⟨s', t', rfl⟩ := (clsD_pair_zero h' i₀ i₁ hi01 (hP0 hp0) _).mp β1
        have hσ : sgn q = - sgn p := by
          simp only [sgn]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp a5 with c1 | c1 <;>
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp b5 with c2 | c2
          · exact absurd (c1.trans c2.symm) h00
          · rw [if_pos c1, if_neg (fun c3 => h00 (c1.trans c3.symm))]
          · rw [if_pos c2, if_neg (fun c3 => h00 (c3.trans c2.symm))]; simp
          · exact absurd (c1.trans c2.symm) h00
        have α3 : (s : ℤ) * t = sgn p := by rw [← α2, pair_val0 hi01, pair_val1 hi01]
        have β3 : (s' : ℤ) * t' = (- sgn p : ℤˣ) := by
          rw [← hσ, ← β2, pair_val0 hi01, pair_val1 hi01]
        exact pair_orth hi01 α3 β3
      · have hz' : q 2 ≠ 0 := h2 ▸ hz
        exact absurd ((show p 0 = 0 by simpa [hz] using a2).trans
          (show q 0 = 0 by simpa [hz'] using b2).symm) h00
    · apply Finset.sum_eq_zero
      intro i _
      by_contra h9
      have h10 := mul_ne_zero_iff.mp h9
      exact h2 ((hα.1.2 i h10.1).symm.trans (hβ.1.2 i h10.2))

/-! Part 3: Type C_r (D_{r+1} - C_r - D_{2r}). -/

lemma mem_subspaceOf_thetaC (r : ℕ) (hr : 1 ≤ r) (h' : Fin (2 * r) → ℂ) :
    h' ∈ subspaceOf (thetaC r hr) ↔
      ∀ i : Fin r, h' ⟨2 * i.1, by omega⟩ = h' ⟨2 * i.1 + 1, by omega⟩ := by
  simp only [subspaceOf, thetaC, Set.mem_iInter, Set.mem_range, hyperplane, Set.mem_ofPred_eq]
  have hα : ∀ i : Fin r, simpleRootD (by omega : 2 ≤ 2 * r) ⟨2 * i.1, by omega⟩ =
      e ⟨2 * i.1, by omega⟩ 1 + e ⟨2 * i.1 + 1, by omega⟩ (-1) := by
    intro i
    unfold simpleRootD
    rw [dif_pos (by omega : 2 * i.1 + 1 < 2 * r), e_neg, sub_eq_add_neg]
  constructor
  · intro H i
    have hi := H _ ⟨i, rfl⟩
    rw [hα i, root_sum] at hi
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul] at hi
    linear_combination hi
  · rintro H _ ⟨i, rfl⟩
    rw [hα i, root_sum, H i]
    simp

def pairEquiv (r : ℕ) : Fin r × Fin 2 ≃ Fin (2 * r) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun j := (⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, by omega⟩)
  left_inv := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨j, hj⟩
    ext; dsimp; omega

lemma piD_subspaceOf_thetaC (r : ℕ) (hr : 1 ≤ r) {h' : Fin (2 * r) → ℂ}
    (hh : h' ∈ subspaceOf (thetaC r hr)) :
    piD (2 * r) h' =
      baseChangeC r (∏ i : Fin r, (Polynomial.X - Polynomial.C (h' ⟨2 * i.1, by omega⟩ ^ 2))) := by
  have heq := (mem_subspaceOf_thetaC r hr h').mp hh
  let h : Fin r → ℂ := fun i => h' ⟨2 * i.1, by omega⟩
  have hpair : ∀ (i : Fin r) (b : Fin 2), h' (pairEquiv r (i, b)) = h i := by
    intro i b
    fin_cases b
    · rfl
    · exact (heq i).symm
  have hQ : ∏ j : Fin (2 * r), (Polynomial.X - Polynomial.C (h' j ^ 2)) =
      (∏ i : Fin r, (Polynomial.X - Polynomial.C (h i ^ 2))) ^ 2 := by
    rw [← Equiv.prod_comp (pairEquiv r), Fintype.prod_prod_type]
    simp_rw [hpair, Fin.prod_univ_two, ← sq, Finset.prod_pow]
  have hpf : ∏ j : Fin (2 * r), h' j =
      (-1 : ℂ) ^ r * (∏ i : Fin r, (Polynomial.X - Polynomial.C (h i ^ 2))).eval 0 := by
    rw [← Equiv.prod_comp (pairEquiv r), Fintype.prod_prod_type]
    simp_rw [hpair, Fin.prod_univ_two, ← sq]
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
      Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    have hs := sg r
    linear_combination -(∏ i : Fin r, h i ^ 2) * hs
  simp only [piD, baseChangeC, hQ, hpf]
  rfl

lemma coeffSqrt_eq {r : ℕ} (hr : 1 ≤ r) {P : Polynomial ℂ} (hM : P.Monic) (hd : P.natDegree = r) :
    ∀ k ≤ r, coeffSqrt r (P ^ 2).divX k = P.coeff (r - k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkr
    cases k with
    | zero =>
      rw [coeffSqrt, Nat.sub_zero, ← hd]
      exact hM.symm
    | succ k =>
      rw [coeffSqrt]
      have hq : ((P ^ 2).divX).coeff (2 * r - k - 2) = (P ^ 2).coeff (2 * r - k - 1) := by
        rw [Polynomial.coeff_divX]
        congr 1; omega
      rw [hq]
      have hPsum : P = ∑ i ∈ Finset.range (r + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i :=
        Polynomial.as_sum_range_C_mul_X_pow' P (n := r + 1) (by rw [hd]; omega)
      have hmul : (P ^ 2).coeff (2 * r - k - 1) =
          ∑ i ∈ (Finset.range (r + 1)).filter (fun i => 2 * r - k - 1 - i < r + 1),
            P.coeff i * P.coeff (2 * r - k - 1 - i) := by
        rw [sq]
        conv_lhs => rw [hPsum]
        rw [Finset.sum_mul, Polynomial.finset_sum_coeff]
        have hstep : ∀ i ∈ Finset.range (r + 1),
            (Polynomial.C (P.coeff i) * Polynomial.X ^ i *
              ∑ j ∈ Finset.range (r + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j).coeff
              (2 * r - k - 1) =
            if 2 * r - k - 1 - i < r + 1 then P.coeff i * P.coeff (2 * r - k - 1 - i) else 0 := by
          intro i hi
          rw [Finset.mem_range] at hi
          rw [Finset.mul_sum, Polynomial.finset_sum_coeff]
          have hterm : ∀ j ∈ Finset.range (r + 1),
              (Polynomial.C (P.coeff i) * Polynomial.X ^ i *
                (Polynomial.C (P.coeff j) * Polynomial.X ^ j)).coeff (2 * r - k - 1) =
              if 2 * r - k - 1 - i = j then P.coeff i * P.coeff j else 0 := by
            intro j _
            have hrw : Polynomial.C (P.coeff i) * Polynomial.X ^ i *
                (Polynomial.C (P.coeff j) * Polynomial.X ^ j) =
                Polynomial.C (P.coeff i * P.coeff j) * Polynomial.X ^ (i + j) := by
              rw [map_mul, pow_add]; ring
            rw [hrw, Polynomial.coeff_C_mul_X_pow]
            have hiff : 2 * r - k - 1 = i + j ↔ 2 * r - k - 1 - i = j := by omega
            simp only [hiff]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
          simp only [Finset.mem_range]
        rw [Finset.sum_congr rfl hstep, Finset.sum_filter]
      rw [hmul]
      let S := (Finset.range (r + 1)).filter (fun i => 2 * r - k - 1 - i < r + 1)
      have hbij : ∑ i ∈ S, P.coeff i * P.coeff (2 * r - k - 1 - i) =
          ∑ j ∈ Finset.range (k + 2), P.coeff (r - j) * P.coeff (r - (k + 1 - j)) := by
        refine Finset.sum_bij'
          (fun i _ => r - i)
          (fun j _ => r - j)
          ?_ ?_ ?_ ?_ ?_
        · intro i hi
          simp only [S, Finset.mem_filter, Finset.mem_range] at hi
          rw [Finset.mem_range]; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          simp only [S, Finset.mem_filter, Finset.mem_range]
          omega
        · intro i hi
          simp only [S, Finset.mem_filter, Finset.mem_range] at hi
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          omega
        · intro i hi
          simp only [S, Finset.mem_filter, Finset.mem_range] at hi
          congr 1 <;> congr 1 <;> omega
      rw [hbij, Finset.sum_range_succ, Finset.sum_range_succ']
      have hlead : P.coeff r = 1 := by rw [← hd]; exact hM
      have hsub1 : ∑ j ∈ (Finset.Ioo 0 (k + 1)).attach,
            coeffSqrt r (P ^ 2).divX j.1 * coeffSqrt r (P ^ 2).divX (k + 1 - j.1) =
          ∑ j ∈ Finset.Ioo 0 (k + 1), P.coeff (r - j) * P.coeff (r - (k + 1 - j)) := by
        have hcongr : ∑ j ∈ (Finset.Ioo 0 (k + 1)).attach,
            coeffSqrt r (P ^ 2).divX j.1 * coeffSqrt r (P ^ 2).divX (k + 1 - j.1) =
            ∑ j ∈ (Finset.Ioo 0 (k + 1)).attach, P.coeff (r - j.1) * P.coeff (r - (k + 1 - j.1)) := by
          apply Finset.sum_congr rfl
          intro j _
          have hj := Finset.mem_Ioo.mp j.2
          rw [ih j.1 (by omega) (by omega), ih (k + 1 - j.1) (by omega) (by omega)]
        rw [hcongr]
        exact Finset.sum_attach (Finset.Ioo 0 (k + 1)) (fun j => P.coeff (r - j) * P.coeff (r - (k + 1 - j)))
      have hsub2 : ∑ j ∈ Finset.range k, P.coeff (r - (j + 1)) * P.coeff (r - (k + 1 - (j + 1))) =
          ∑ j ∈ Finset.Ioo 0 (k + 1), P.coeff (r - j) * P.coeff (r - (k + 1 - j)) := by
        refine Finset.sum_bij' (fun j _ => j + 1) (fun j _ => j - 1) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ioo]; omega
        · intro j hj; rw [Finset.mem_Ioo] at hj; rw [Finset.mem_range]; omega
        · intro j _; omega
        · intro j hj; rw [Finset.mem_Ioo] at hj; omega
        · intro j _; rfl
      rw [hsub1, ← hsub2]
      have hz1 : r - 0 = r := by omega
      have hz2 : k + 1 - 0 = k + 1 := by omega
      have hz3 : k + 1 - (k + 1) = 0 := by omega
      rw [hz1, hz2, hz3, Nat.sub_zero, hlead]
      ring

lemma invBaseChangeC_baseChangeC {r : ℕ} (hr : 1 ≤ r) {P : Polynomial ℂ} (hP : P ∈ BaseMonic r) :
    invBaseChangeC r (baseChangeC r P) = P := by
  obtain ⟨hM, hd⟩ := hP
  dsimp [invBaseChangeC, baseChangeC]
  have hcongr : ∑ i ∈ Finset.range (r + 1),
      Polynomial.C (coeffSqrt r (P ^ 2).divX i) * Polynomial.X ^ (r - i) =
      ∑ i ∈ Finset.range (r + 1), Polynomial.C (P.coeff (r - i)) * Polynomial.X ^ (r - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [coeffSqrt_eq hr hM hd i (by omega)]
  rw [hcongr]
  have hrev : ∑ i ∈ Finset.range (r + 1), Polynomial.C (P.coeff (r - i)) * Polynomial.X ^ (r - i) =
      ∑ j ∈ Finset.range (r + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    refine Finset.sum_bij' (fun i _ => r - i) (fun j _ => r - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro i hi; rw [Finset.mem_range] at hi; omega
    · intro j hj; rw [Finset.mem_range] at hj; omega
    · intro i _; rfl
  rw [hrev]
  exact (Polynomial.as_sum_range_C_mul_X_pow' P (n := r + 1) (by rw [hd]; omega)).symm

lemma baseChangeC_part (r : ℕ) (hr : 1 ≤ r) :
    Set.image (baseChangeC r) (BaseMonic r) = Set.image (piD (2 * r)) (subspaceOf (thetaC r hr)) ∧
    (∀ P ∈ BaseMonic r, invBaseChangeC r (baseChangeC r P) = P) ∧
    ∀ qp ∈ Set.image (piD (2 * r)) (subspaceOf (thetaC r hr)),
      invBaseChangeC r qp ∈ BaseMonic r ∧ baseChangeC r (invBaseChangeC r qp) = qp := by
  have himg : Set.image (baseChangeC r) (BaseMonic r) =
      Set.image (piD (2 * r)) (subspaceOf (thetaC r hr)) := by
    ext qp
    simp only [Set.mem_image]
    constructor
    · rintro ⟨P, ⟨hM, hd⟩, rfl⟩
      obtain ⟨h, hP⟩ := exists_sq_roots hM hd
      let h' : Fin (2 * r) → ℂ := fun j => h ⟨j.1 / 2, by omega⟩
      have hh : h' ∈ subspaceOf (thetaC r hr) := by
        rw [mem_subspaceOf_thetaC]
        intro i
        dsimp [h']
        congr 1; ext; dsimp; omega
      refine ⟨h', hh, ?_⟩
      rw [piD_subspaceOf_thetaC r hr hh]
      congr 1
      rw [hP]
      apply Finset.prod_congr rfl
      intro i _
      dsimp [h']
      have hi : (⟨2 * i.1 / 2, by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
      rw [hi]
    · rintro ⟨h', hh, rfl⟩
      let P := ∏ i : Fin r, (Polynomial.X - Polynomial.C (h' ⟨2 * i.1, by omega⟩ ^ 2))
      refine ⟨P, prod_X_sub_sq_monic_deg _, (piD_subspaceOf_thetaC r hr hh).symm⟩
  refine ⟨himg, fun P hP => invBaseChangeC_baseChangeC hr hP, ?_⟩
  intro qp hqp
  rw [← himg] at hqp
  obtain ⟨P, hP, rfl⟩ := hqp
  rw [invBaseChangeC_baseChangeC hr hP]
  exact ⟨hP, rfl⟩

lemma ev_surfaceC (P : Polynomial ℂ) (p : Fin 3 → ℂ) :
    eval p (surfaceC P) = p 1 ^ 2 + p 2 * p 0 ^ 2 + p 0 * P.eval (p 2) := by
  simp [surfaceC, ev_aeval]

lemma singC_iff (P : Polynomial ℂ) (p : Fin 3 → ℂ) :
    p ∈ singular (surfaceC P) ↔ p 1 = 0 ∧ p 0 * (p 2 * p 0 + P.eval (p 2)) = 0 ∧
      2 * p 2 * p 0 + P.eval (p 2) = 0 ∧ p 0 * (p 0 + P.derivative.eval (p 2)) = 0 := by
  have h0 : eval p (pderiv 0 (surfaceC P)) = 2 * p 2 * p 0 + P.eval (p 2) := by
    simp [surfaceC, Derivation.leibniz, Derivation.leibniz_pow, d_aeval, ev_aeval,
      pderiv_X, Pi.single_apply]
    ring
  have h1 : eval p (pderiv 1 (surfaceC P)) = 2 * p 1 := by
    simp [surfaceC, Derivation.leibniz, Derivation.leibniz_pow, d_aeval, pderiv_X, Pi.single_apply]
  have h2 : eval p (pderiv 2 (surfaceC P)) = p 0 * (p 0 + P.derivative.eval (p 2)) := by
    simp [surfaceC, Derivation.leibniz, Derivation.leibniz_pow, d_aeval, ev_aeval,
      pderiv_X, Pi.single_apply]
    ring
  simp only [singular, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff,
    and_true, ev_surfaceC]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h0, h1, h2]
  constructor
  · rintro ⟨a, b, c, d⟩
    have c' : p 1 = 0 := by simpa using c
    refine ⟨c', ?_, b, d⟩
    rw [c'] at a
    linear_combination a
  · rintro ⟨a, b, c, d⟩
    refine ⟨by rw [a]; linear_combination b, c, by rw [a]; ring, d⟩

lemma quotientC_part (P : Polynomial ℂ) :
    Set.image quotC (fibreC P) = {q | eval q (surfaceC P) = 0} ∧
      ∀ p ∈ fibreC P, symC p ∈ fibreC P ∧
        ∀ p' ∈ fibreC P, quotC p = quotC p' ↔ p' = p ∨ p' = symC p := by
  constructor
  · ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq, ev_surfaceC]
    constructor
    · rintro ⟨⟨x, y, z⟩, hp, rfl⟩
      simp only [fibreC, Set.mem_ofPred_eq] at hp
      simp only [quotC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination y ^ 2 * hp
    · intro hq
      by_cases h0 : q 0 = 0
      · obtain ⟨z, hz⟩ := sqrt_ex (-P.eval (q 2))
        refine ⟨(q 2, 0, z), ?_, ?_⟩
        · simp only [fibreC, Set.mem_ofPred_eq]
          linear_combination -hz
        · have h1 : q 1 = 0 := by
            rw [h0] at hq
            have : q 1 ^ 2 = 0 := by linear_combination hq
            simpa using this
          funext i; fin_cases i
          · simp [quotC, h0]
          · simp [quotC, h1]
          · simp [quotC]
      · obtain ⟨y, hy⟩ := sqrt_ex (q 0)
        have hy0 : y ≠ 0 := by rintro rfl; exact h0 (by rw [hy]; ring)
        refine ⟨(q 2, y, q 1 / y), ?_, ?_⟩
        · simp only [fibreC, Set.mem_ofPred_eq]
          have hy2 : y ^ 2 ≠ 0 := pow_ne_zero _ hy0
          apply mul_left_cancel₀ hy2
          have hdiv : y ^ 2 * (q 1 / y) ^ 2 = q 1 ^ 2 := by field_simp
          calc y ^ 2 * ((q 1 / y) ^ 2 + q 2 * y ^ 2 + P.eval (q 2))
              = y ^ 2 * (q 1 / y) ^ 2 + q 2 * (y ^ 2) ^ 2 + y ^ 2 * P.eval (q 2) := by ring
            _ = q 1 ^ 2 + q 2 * q 0 ^ 2 + q 0 * P.eval (q 2) := by rw [hdiv, ← hy]
            _ = 0 := hq
            _ = y ^ 2 * 0 := by ring
        · funext i; fin_cases i
          · simp [quotC, hy]
          · simp only [quotC, Matrix.cons_val_one, Matrix.head_cons]
            exact mul_div_cancel₀ _ hy0
          · simp [quotC]
  · rintro ⟨x, y, z⟩ hp
    simp only [fibreC, Set.mem_ofPred_eq] at hp
    refine ⟨?_, ?_⟩
    · simp only [fibreC, symC, Set.mem_ofPred_eq]
      linear_combination hp
    · rintro ⟨x', y', z'⟩ hp'
      simp only [fibreC, Set.mem_ofPred_eq] at hp'
      constructor
      · intro h
        have a0 : y ^ 2 = y' ^ 2 := by simpa [quotC] using congrFun h 0
        have a1 : y * z = y' * z' := by simpa [quotC] using congrFun h 1
        have a2 : x = x' := by simpa [quotC] using congrFun h 2
        by_cases hy : y = 0
        · have hy' : y' = 0 := by
            have : y' ^ 2 = 0 := by rw [← a0, hy]; ring
            simpa using this
          have hsq : z' ^ 2 = z ^ 2 := by
            rw [← a2, hy'] at hp'; rw [hy] at hp
            linear_combination hp' - hp
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hz | hz
          · left; simp [a2, hy, hy', hz]
          · right; simp [symC, a2, hy, hy', hz]
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp a0.symm with h3 | h3
          · left
            have hz : z' = z := by
              apply mul_left_cancel₀ hy; rw [h3] at a1; linear_combination -a1
            simp [a2, h3, hz]
          · right
            have hz : z' = -z := by
              apply mul_left_cancel₀ hy; rw [h3] at a1; linear_combination a1
            simp [symC, a2, h3, hz]
      · rintro (h | h)
        · rw [h]
        · rw [h]; funext i; fin_cases i <;> simp [quotC, symC]

lemma pullbackC (r : ℕ) (P : Polynomial ℂ) :
    ∃ φ ψ, PolyAuto φ ψ ∧
      bind₁ φ (semiunivD (2 * r) (baseChangeC r P)) = C 4 * surfaceC P := by
  let R := P.divX
  let c0 : ℂ := P.eval 0
  let s : ℂ := (-1 : ℂ) ^ r
  have hs : s * s = 1 := sg r
  let Rp : MvPolynomial (Fin 3) ℂ := Polynomial.aeval (X 2) R
  let φ : Fin 3 → MvPolynomial (Fin 3) ℂ := ![C s * (C 2 * X 0 + Rp), C 2 * X 1, X 2]
  let ψ : Fin 3 → MvPolynomial (Fin 3) ℂ :=
    ![C (s / 2) * X 0 - C (1 / 2) * Rp, C (1 / 2) * X 1, X 2]
  have hP : Polynomial.X * R + Polynomial.C c0 = P := divX_identity P
  have hP2div : (P ^ 2).divX = Polynomial.C (2 * c0) * R + Polynomial.X * R ^ 2 := by
    have hsq : P ^ 2 = Polynomial.X * (Polynomial.C (2 * c0) * R + Polynomial.X * R ^ 2) +
        Polynomial.C (c0 ^ 2) := by
      conv_lhs => rw [← hP]
      simp only [map_mul, map_ofNat, map_pow]
      ring
    rw [hsq]
    exact divX_X_mul_add_C _ _
  have hPa : Polynomial.aeval (X 2 : MvPolynomial (Fin 3) ℂ) P = X 2 * Rp + C c0 := by
    conv_lhs => rw [← hP]
    simp [Rp, MvPolynomial.algebraMap_eq]
  have hP2a : Polynomial.aeval (X 2 : MvPolynomial (Fin 3) ℂ) (P ^ 2).divX =
      C (2 * c0) * Rp + X 2 * Rp ^ 2 := by
    rw [hP2div]
    simp [Rp, MvPolynomial.algebraMap_eq]
  have hRp_φ : bind₁ φ Rp = Rp := by simp [Rp, bind₁_aeval, φ]
  have hRp_ψ : bind₁ ψ Rp = Rp := by simp [Rp, bind₁_aeval, ψ]
  have h2 : (C (1 / 2 : ℂ) : MvPolynomial (Fin 3) ℂ) * C 2 = 1 := by rw [← C_mul]; norm_num
  have h2' : (C (2 : ℂ) : MvPolynomial (Fin 3) ℂ) * C (1 / 2) = 1 := by rw [← C_mul]; norm_num
  have hss : (C s : MvPolynomial (Fin 3) ℂ) * C s = 1 := by rw [← C_mul, hs, map_one]
  have hs2 : (C s : MvPolynomial (Fin 3) ℂ) * C (s / 2) = C (1 / 2) := by
    rw [← C_mul]; congr 1; linear_combination (1 / 2 : ℂ) * hs
  have hs2' : (C (s / 2) : MvPolynomial (Fin 3) ℂ) * C s = C (1 / 2) := by
    rw [mul_comm, hs2]
  refine ⟨φ, ψ, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i
    · change bind₁ ψ (φ 0) = X 0
      simp only [φ, Matrix.cons_val_zero, map_mul, map_add, bind₁_C_right, bind₁_X_right, hRp_ψ]
      change C s * (C 2 * (C (s / 2) * X 0 - C (1 / 2) * Rp) + Rp) = X 0
      linear_combination (C 2 * X 0) * hs2 + X 0 * h2' - (C s * Rp) * h2'
    · change bind₁ ψ (φ 1) = X 1
      simp [φ, ψ, bind₁_X_right, ← mul_assoc, ← C_mul]
    · change bind₁ ψ (φ 2) = X 2
      simp [φ, ψ, bind₁_X_right]
  · intro i; fin_cases i
    · change bind₁ φ (ψ 0) = X 0
      simp only [ψ, Matrix.cons_val_zero, map_sub, map_mul, bind₁_C_right, bind₁_X_right, hRp_φ]
      change C (s / 2) * (C s * (C 2 * X 0 + Rp)) - C (1 / 2) * Rp = X 0
      linear_combination (C 2 * X 0 + Rp) * hs2' + X 0 * h2
    · change bind₁ φ (ψ 1) = X 1
      simp [φ, ψ, bind₁_X_right, ← mul_assoc, ← C_mul]
    · change bind₁ φ (ψ 2) = X 2
      simp [φ, ψ, bind₁_X_right]
  · have hsign : (C ((-1 : ℂ) ^ (2 * r + 1)) : MvPolynomial (Fin 3) ℂ) = -1 := by
      have : (-1 : ℂ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [this, map_neg, map_one]
    have hc2s : (C (2 * ((-1 : ℂ) ^ r * P.eval 0)) : MvPolynomial (Fin 3) ℂ) =
        C 2 * C s * C c0 := by
      rw [← C_mul, ← C_mul]; congr 1; dsimp [s, c0]; ring
    have hc20 : (C (2 * c0) : MvPolynomial (Fin 3) ℂ) = C 2 * C c0 := by rw [C_mul]
    have hC2 : (C (2 : ℂ) : MvPolynomial (Fin 3) ℂ) = 2 := map_ofNat C 2
    have hC4 : (C (4 : ℂ) : MvPolynomial (Fin 3) ℂ) = 4 := map_ofNat C 4
    rw [semiunivD, baseChangeC, surfaceC, hsign, hc2s, hP2a, hPa, hc20]
    simp only [map_add, map_mul, map_pow, map_neg, map_one, bind₁_X_right, bind₁_C_right, hRp_φ]
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hC2, hC4]
    linear_combination
      (X 2 * (2 * X 0 + Rp) ^ 2 + 2 * C c0 * (2 * X 0 + Rp)) * hss

lemma localA_C_ne (Q : Polynomial ℂ) (k : ℕ) (hk : 1 ≤ k) (p : Fin 3 → ℂ)
    (h0 : p 0 = 0) (h1 : p 1 = 0) (h2 : p 2 ≠ 0) (hQ : Q.eval (p 2) ≠ 0) :
    LocalA (2 * k - 1) (surfaceC ((Polynomial.X - Polynomial.C (p 2)) ^ k * Q)) p := by
  let a : MvPolynomial (Fin 3) ℂ :=
    C 2 * X 2 * X 0 + (X 2 - C (p 2)) ^ k * Polynomial.aeval (X 2) Q
  let b : MvPolynomial (Fin 3) ℂ := X 2 - C (p 2)
  let c : MvPolynomial (Fin 3) ℂ := X 1
  have ha0 : eval p a = 0 := by
    simp [a, h0, zero_pow (by omega : k ≠ 0)]
  have hda0 : eval p (pderiv 0 a) = 2 * p 2 := by
    simp [a, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  have hda1 : eval p (pderiv 1 a) = 0 := by
    simp [a, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  refine ⟨a, b, c, C 4 * X 2, C 4 * X 2, 1, -(Polynomial.aeval (X 2) Q) ^ 2,
    ⟨ha0, by simp [b], by simp [c, h1], ?_⟩,
    by simp [h2], by simp [h2], by simp, by simp [ev_aeval, hQ], ?_⟩
  · simp [b, c, Matrix.det_fin_three, pderiv_X, hda0, hda1]
    exact h2
  · have hexp : 2 * k - 1 + 1 = 2 * k := by omega
    have hC2 : (C (2 : ℂ) : MvPolynomial (Fin 3) ℂ) = 2 := map_ofNat C 2
    have hC4 : (C (4 : ℂ) : MvPolynomial (Fin 3) ℂ) = 4 := map_ofNat C 4
    have hpow : (X 2 - C (p 2) : MvPolynomial (Fin 3) ℂ) ^ (2 * k) =
        ((X 2 - C (p 2)) ^ k) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [hexp]
    simp only [surfaceC, a, b, c, hC2, hC4, map_mul, map_pow, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [hpow]
    ring

lemma localD_C_zero (Q : Polynomial ℂ) (k : ℕ) (hk : 2 ≤ k) (p : Fin 3 → ℂ)
    (h0 : p 0 = 0) (h1 : p 1 = 0) (h2 : p 2 = 0) (hQ : Q.eval 0 ≠ 0) :
    LocalD (2 * k) (surfaceC ((Polynomial.X - Polynomial.C 0) ^ k * Q)) p := by
  let a : MvPolynomial (Fin 3) ℂ :=
    X 0 + C (1 / 2) * X 2 ^ (k - 1) * Polynomial.aeval (X 2) Q
  let b : MvPolynomial (Fin 3) ℂ := X 2
  let c : MvPolynomial (Fin 3) ℂ := X 1
  have ha0 : eval p a = 0 := by
    simp [a, h0, h2, zero_pow (by omega : k - 1 ≠ 0)]
  have hda0 : eval p (pderiv 0 a) = 1 := by
    simp [a, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  have hda1 : eval p (pderiv 1 a) = 0 := by
    simp [a, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  refine ⟨a, b, c, 1, 1, 1, -C (1 / 4) * (Polynomial.aeval (X 2) Q) ^ 2,
    ⟨ha0, by simp [b, h2], by simp [c, h1], ?_⟩,
    by simp, by simp, by simp, by simp [ev_aeval, h2, hQ], ?_⟩
  · simp [b, c, Matrix.det_fin_three, pderiv_X, hda0, hda1]
  · have hq4 : (C (1 / 4 : ℂ) : MvPolynomial (Fin 3) ℂ) = C (1 / 2) * C (1 / 2) := by
      rw [← C_mul]; norm_num
    have h2h : (C (1 / 2 : ℂ) : MvPolynomial (Fin 3) ℂ) * 2 = 1 := by
      rw [show (2 : MvPolynomial (Fin 3) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
    have hk1 : X 2 * X 2 ^ (k - 1) = (X 2 : MvPolynomial (Fin 3) ℂ) ^ k := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hk2 : X 2 * (X 2 ^ (k - 1)) ^ 2 = (X 2 : MvPolynomial (Fin 3) ℂ) ^ (2 * k - 1) := by
      rw [← pow_mul, ← pow_succ', show (k - 1) * 2 + 1 = 2 * k - 1 by omega]
    simp only [surfaceC, a, b, c, hq4, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.C_0, sub_zero]
    linear_combination
      -(X 0 * Polynomial.aeval (X 2) Q) * hk1 -
      (X 0 * X 2 * X 2 ^ (k - 1) * Polynomial.aeval (X 2) Q) * h2h -
      (C (1 / 2) ^ 2 * Polynomial.aeval (X 2) Q ^ 2) * hk2

lemma localA_C_zero (Q : Polynomial ℂ) (p : Fin 3 → ℂ)
    (h1 : p 1 = 0) (h2 : p 2 = 0) (hQ : Q.eval 0 ≠ 0)
    (hp0 : p 0 = 0 ∨ p 0 = -Q.eval 0) :
    LocalA 1 (surfaceC ((Polynomial.X - Polynomial.C 0) ^ 1 * Q)) p := by
  let G : MvPolynomial (Fin 3) ℂ := X 0 * (X 0 + Polynomial.aeval (X 2) Q)
  have hF : surfaceC ((Polynomial.X - Polynomial.C 0) ^ 1 * Q) = X 1 ^ 2 + X 2 * G := by
    simp only [surfaceC, G, pow_one, Polynomial.C_0, sub_zero, map_mul, Polynomial.aeval_X]
    ring
  have hg0 : eval p G = 0 := by
    simp only [G, map_mul, map_add, eval_X, ev_aeval, h2]
    rcases hp0 with h0 | h0 <;> simp [h0]
  have hd0 : eval p (pderiv 0 G) ≠ 0 := by
    have h : eval p (pderiv 0 G) = 2 * p 0 + Q.eval 0 := by
      simp [G, Derivation.leibniz, ev_aeval, pderiv_X, h2]; ring
    rw [h]
    rcases hp0 with h0 | h0
    · rw [h0]; simpa using hQ
    · rw [h0]; intro h'; exact hQ (by linear_combination -h')
  have hd1 : eval p (pderiv 1 G) = 0 := by
    simp [G, Derivation.leibniz, pderiv_X]
  exact localA_of_product _ G p hF h1 h2 hg0 hd0 hd1

lemma card_clsC {r : ℕ} (hr : 1 ≤ r) (h' : Fin (2 * r) → ℂ)
    (hh : h' ∈ subspaceOf (thetaC r hr)) (z : ℂ) :
    Fintype.card {j : Fin (2 * r) // h' j ^ 2 = z} =
      2 * (Finset.univ.filter fun i : Fin r => h' ⟨2 * i.1, by omega⟩ ^ 2 = z).card := by
  classical
  have heq := (mem_subspaceOf_thetaC r hr h').mp hh
  have hpair : ∀ (i : Fin r) (b : Fin 2),
      h' (pairEquiv r (i, b)) = h' ⟨2 * i.1, by omega⟩ := by
    intro i b; fin_cases b
    · rfl
    · exact (heq i).symm
  have hcard : Fintype.card {j : Fin (2 * r) // h' j ^ 2 = z} =
      Fintype.card {p : Fin r × Fin 2 // h' (pairEquiv r p) ^ 2 = z} :=
    Fintype.card_congr (Equiv.subtypeEquiv (pairEquiv r).symm fun j => by simp)
  rw [hcard]
  let eProd : {p : Fin r × Fin 2 // h' (pairEquiv r p) ^ 2 = z} ≃
      {i : Fin r // h' ⟨2 * i.1, by omega⟩ ^ 2 = z} × Fin 2 :=
    { toFun := fun ⟨⟨i, b⟩, h⟩ => (⟨i, by rwa [hpair i b] at h⟩, b)
      invFun := fun ⟨⟨i, h⟩, b⟩ => ⟨(i, b), by rwa [hpair i b]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [Fintype.card_congr eProd, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, mul_comm]

lemma singular_corresp_C (r : ℕ) (hr : 1 ≤ r) (h' : Fin (2 * r) → ℂ)
    (hh : h' ∈ subspaceOf (thetaC r hr)) :
    let P := invBaseChangeC r (piD (2 * r) h')
    thetaC r hr ⊆ vanishingD h' ∧
    ∃ piece : (Fin 3 → ℂ) → Set (Fin (2 * r) → ℤ),
      (∀ p ∈ singular (surfaceC P),
        (∃ k, 1 ≤ k ∧ LocalA k (surfaceC P) p ∧ RootA k (piece p)) ∨
        (∃ m, 4 ≤ m ∧ LocalD m (surfaceC P) p ∧ RootD m (piece p))) ∧
      (⋃ p ∈ singular (surfaceC P), piece p) = vanishingD h' ∧
      ∀ p ∈ singular (surfaceC P), ∀ q ∈ singular (surfaceC P), p ≠ q →
        ∀ α ∈ piece p, ∀ β ∈ piece q, ∑ i, α i * β i = 0 := by
  classical
  dsimp only
  have hsub : thetaC r hr ⊆ vanishingD h' := by
    intro α hα
    refine ⟨?_, Set.mem_iInter₂.mp hh α hα⟩
    obtain ⟨i, rfl⟩ := hα
    exact simpleRootD_mem_rootsD _ _
  refine ⟨hsub, ?_⟩
  have heq := (mem_subspaceOf_thetaC r hr h').mp hh
  let h : Fin r → ℂ := fun i => h' ⟨2 * i.1, by omega⟩
  set P := invBaseChangeC r (piD (2 * r) h')
  have hP : P = ∏ i : Fin r, (Polynomial.X - Polynomial.C (h i ^ 2)) := by
    dsimp [P]
    rw [piD_subspaceOf_thetaC r hr hh]
    exact invBaseChangeC_baseChangeC hr (prod_X_sub_sq_monic_deg h)
  have hroot_iff : ∀ z : ℂ, P.eval z = 0 ↔
      1 ≤ (Finset.univ.filter fun i : Fin r => h i ^ 2 = z).card := by
    intro z
    obtain ⟨Q, hQ, hPQ⟩ := split_at h z
    rw [← hP] at hPQ
    generalize (Finset.univ.filter fun i : Fin r => h i ^ 2 = z).card = k at hPQ ⊢
    rw [hPQ]
    rcases k with _ | k
    · simp [hQ]
    · simp [pow_succ]
  have hdouble_iff : ∀ z : ℂ, (P.eval z = 0 ∧ P.derivative.eval z = 0) ↔
      2 ≤ (Finset.univ.filter fun i : Fin r => h i ^ 2 = z).card := by
    intro z
    obtain ⟨Q, hQ, hPQ⟩ := split_at h z
    rw [← hP] at hPQ
    generalize (Finset.univ.filter fun i : Fin r => h i ^ 2 = z).card = k at hPQ ⊢
    rw [hPQ]
    rcases k with _ | _ | k
    · simp [hQ]
    · simp [hQ]
    · simp [pow_succ]
  have hsimple0 : P.eval 0 = 0 → P.derivative.eval 0 ≠ 0 →
      ∃ j₀ : Fin r, ∀ i : Fin r, h i = 0 ↔ i = j₀ := by
    intro h0 h0'
    have hge1 := (hroot_iff 0).mp h0
    have hlt2 : ¬ 2 ≤ (Finset.univ.filter fun i : Fin r => h i ^ 2 = 0).card := by
      intro h2; exact h0' ((hdouble_iff 0).mpr h2).2
    have hcard1 : (Finset.univ.filter fun i : Fin r => h i ^ 2 = 0).card = 1 := by omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨j₀, fun i => ?_⟩
    have hmem : i ∈ Finset.univ.filter (fun i : Fin r => h i ^ 2 = 0) ↔ i = j₀ := by
      rw [hj₀, Finset.mem_singleton]
    simpa using hmem
  let j0 : Fin r := if hcond : P.eval 0 = 0 ∧ P.derivative.eval 0 ≠ 0 then
    Classical.choose (hsimple0 hcond.1 hcond.2) else ⟨0, by omega⟩
  have hj0_spec : P.eval 0 = 0 → P.derivative.eval 0 ≠ 0 →
      ∀ i : Fin r, h i = 0 ↔ i = j0 := by
    intro h0 h0'
    have hcond : P.eval 0 = 0 ∧ P.derivative.eval 0 ≠ 0 := ⟨h0, h0'⟩
    simp only [j0, dif_pos hcond]
    exact Classical.choose_spec (hsimple0 h0 h0')
  let i₀ : Fin (2 * r) := ⟨2 * j0.1, by omega⟩
  let i₁ : Fin (2 * r) := ⟨2 * j0.1 + 1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hpair0 : P.eval 0 = 0 → P.derivative.eval 0 ≠ 0 →
      ∀ l : Fin (2 * r), h' l = 0 ↔ l = i₀ ∨ l = i₁ := by
    intro h0 h0' l
    have hjs := hj0_spec h0 h0'
    obtain ⟨⟨i, b⟩, rfl⟩ := (pairEquiv r).surjective l
    have hp : h' (pairEquiv r (i, b)) = h i := by
      fin_cases b
      · rfl
      · exact (heq i).symm
    rw [hp, hjs i]
    fin_cases b
    · constructor
      · rintro rfl; left; rfl
      · rintro (h1 | h1)
        · exact Fin.ext (by have := congrArg Fin.val h1; dsimp [pairEquiv, i₀] at this; omega)
        · exfalso; have := congrArg Fin.val h1; dsimp [pairEquiv, i₁] at this; omega
    · constructor
      · rintro rfl; right; rfl
      · rintro (h1 | h1)
        · exfalso; have := congrArg Fin.val h1; dsimp [pairEquiv, i₀] at this; omega
        · exact Fin.ext (by have := congrArg Fin.val h1; dsimp [pairEquiv, i₁] at this; omega)
  let sgn : (Fin 3 → ℂ) → ℤˣ := fun p => if p 0 = 0 then 1 else -1
  let piece : (Fin 3 → ℂ) → Set (Fin (2 * r) → ℤ) := fun p =>
    {α ∈ clsD h' (p 2) |
      p 2 = 0 → P.eval 0 = 0 → P.derivative.eval 0 ≠ 0 → α i₀ * α i₁ = (sgn p : ℤ)}
  have piece_ne : ∀ p, ¬ (p 2 = 0 ∧ P.eval 0 = 0 ∧ P.derivative.eval 0 ≠ 0) →
      piece p = clsD h' (p 2) := by
    intro p hp; ext α
    simp only [piece, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _ h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ hp
  have piece_eq : ∀ p, p 2 = 0 → P.eval 0 = 0 → P.derivative.eval 0 ≠ 0 →
      piece p = {α ∈ clsD h' 0 | α i₀ * α i₁ = (sgn p : ℤ)} := by
    intro p h1 h2 h3; ext α; simp [piece, h1, h2, h3]
  refine ⟨piece, ?_, ?_, ?_⟩
  · intro p hp
    rw [singC_iff] at hp
    obtain ⟨a1, a2, a3, a4⟩ := hp
    by_cases hz : p 2 = 0
    · have hP0 : P.eval 0 = 0 := by rw [hz] at a3; simpa using a3
      by_cases hP0' : P.derivative.eval 0 = 0
      · right
        have hp0 : p 0 = 0 := by
          rw [hz, hP0'] at a4; simpa using a4
        obtain ⟨Q, hQ, hPQ⟩ := split_at h 0
        have hc := card_clsC hr h' hh 0
        rw [← hP] at hPQ
        change Fintype.card {j : Fin (2 * r) // h' j ^ 2 = 0} =
          2 * (Finset.univ.filter fun i : Fin r => h i ^ 2 = 0).card at hc
        have hk : 2 ≤ (Finset.univ.filter fun i : Fin r => h i ^ 2 = 0).card :=
          (hdouble_iff 0).mp ⟨hP0, hP0'⟩
        generalize (Finset.univ.filter fun i : Fin r => h i ^ 2 = 0).card = k at hPQ hc hk
        rw [piece_ne p (by simp [hP0']), hz]
        refine ⟨2 * k, by omega, ?_, clsD_rootD h' _ hc⟩
        rw [hPQ]
        exact localD_C_zero Q k hk p hp0 a1 hz hQ
      · left
        obtain ⟨Q, hQ, hPQ⟩ := split_at h 0
        have hk1 : (Finset.univ.filter fun i : Fin r => h i ^ 2 = 0).card = 1 := by
          have h1 := (hroot_iff 0).mp hP0
          have h2 : ¬ 2 ≤ (Finset.univ.filter fun i : Fin r => h i ^ 2 = 0).card := by
            intro h2; exact hP0' ((hdouble_iff 0).mpr h2).2
          omega
        rw [← hP, hk1] at hPQ
        have hderiv : P.derivative.eval 0 = Q.eval 0 := by
          rw [hPQ]; simp [pow_one]
        have hp0 : p 0 = 0 ∨ p 0 = -Q.eval 0 := by
          rw [hz, hderiv] at a4
          rcases mul_eq_zero.mp a4 with h0 | h0
          · left; exact h0
          · right; linear_combination h0
        rw [piece_eq p hz hP0 hP0']
        refine ⟨1, le_rfl, ?_, pair_rootA h' i₀ i₁ hi01 (hpair0 hP0 hP0') _⟩
        rw [hPQ]
        exact localA_C_zero Q p a1 hz hQ hp0
    · left
      have hp0 : p 0 = 0 := by
        rcases mul_eq_zero.mp a2 with h0 | h0
        · exact h0
        · have : p 2 * p 0 = 0 := by linear_combination a3 - h0
          exact (mul_eq_zero.mp this).resolve_left hz
      have hPz : P.eval (p 2) = 0 := by rw [hp0] at a3; simpa using a3
      have hk1 : 1 ≤ (Finset.univ.filter fun i : Fin r => h i ^ 2 = p 2).card :=
        (hroot_iff (p 2)).mp hPz
      obtain ⟨Q, hQ, hPQ⟩ := split_at h (p 2)
      have hc := card_clsC hr h' hh (p 2)
      rw [← hP] at hPQ
      change Fintype.card {j : Fin (2 * r) // h' j ^ 2 = p 2} =
        2 * (Finset.univ.filter fun i : Fin r => h i ^ 2 = p 2).card at hc
      generalize (Finset.univ.filter fun i : Fin r => h i ^ 2 = p 2).card = k at hPQ hc hk1
      rw [piece_ne p (by simp [hz])]
      refine ⟨2 * k - 1, by omega, ?_, clsD_rootA h' _ hz (2 * k - 1) (by omega)⟩
      rw [hPQ]
      exact localA_C_ne Q k hk1 p hp0 a1 hz hQ
  · apply Set.Subset.antisymm
    · intro α hα
      simp only [Set.mem_iUnion] at hα
      obtain ⟨p, _, hα⟩ := hα
      exact hα.1.1
    · intro α hα
      obtain ⟨⟨i, j, s, t, hij, rfl⟩, h0⟩ := hα
      change ∑ l, (((e i s + e j t) l : ℤ) : ℂ) * h' l = 0 at h0
      rw [root_sum] at h0
      have hsq : h' i ^ 2 = h' j ^ 2 := by
        rcases unit_cases s with rfl | rfl <;> rcases unit_cases t with rfl | rfl <;>
          simp at h0
        · rw [eq_neg_of_add_eq_zero_left h0]; ring
        · rw [show h' i = h' j by linear_combination h0]
        · rw [show h' i = h' j by linear_combination -h0]
        · rw [show h' i = -h' j by linear_combination -h0]; ring
      generalize hz : h' i ^ 2 = z at hsq
      have hmem : e i s + e j t ∈ clsD h' z :=
        (mem_clsD h' z _).mpr ⟨i, j, s, t, hij, rfl, hz, hsq.symm, h0⟩
      have hge1 : 1 ≤ (Finset.univ.filter fun l : Fin r => h l ^ 2 = z).card := by
        have hc := card_clsC hr h' hh z
        change Fintype.card {l : Fin (2 * r) // h' l ^ 2 = z} =
          2 * (Finset.univ.filter fun l : Fin r => h l ^ 2 = z).card at hc
        have hpos : 0 < Fintype.card {l : Fin (2 * r) // h' l ^ 2 = z} :=
          Fintype.card_pos_iff.mpr ⟨⟨i, hz⟩⟩
        omega
      have hPz : P.eval z = 0 := (hroot_iff z).mpr hge1
      simp only [Set.mem_iUnion]
      by_cases hz0 : z = 0
      · subst hz0
        by_cases hP0' : P.derivative.eval 0 = 0
        · refine ⟨![0, 0, 0], ?_, ?_⟩
          · rw [singC_iff]; simp [hPz]
          · rw [piece_ne _ (by simp [hP0'])]; simpa using hmem
        · obtain ⟨s', t', hst⟩ := (clsD_pair_zero h' i₀ i₁ hi01 (hpair0 hPz hP0') _).mp hmem
          rcases unit_cases (s' * t') with hu | hu
          · refine ⟨![0, 0, 0], ?_, ?_⟩
            · rw [singC_iff]; simp [hPz]
            · rw [piece_eq _ (by simp) hPz hP0']
              refine ⟨hmem, ?_⟩
              have : (s' : ℤ) * t' = 1 := by rw [← Units.val_mul, hu]; rfl
              rw [hst, pair_val0 hi01, pair_val1 hi01, this]; simp [sgn]
          · refine ⟨![-P.derivative.eval 0, 0, 0], ?_, ?_⟩
            · rw [singC_iff]; simp [hPz]
            · rw [piece_eq _ (by simp) hPz hP0']
              refine ⟨hmem, ?_⟩
              have : (s' : ℤ) * t' = -1 := by rw [← Units.val_mul, hu]; rfl
              have hne : -P.derivative.eval 0 ≠ 0 := neg_ne_zero.mpr hP0'
              rw [hst, pair_val0 hi01, pair_val1 hi01, this]; simp [sgn, hne]
      · refine ⟨![0, 0, z], ?_, ?_⟩
        · rw [singC_iff]; simp [hPz]
        · rw [piece_ne _ (by simp [hz0])]; simpa using hmem
  · intro p hp q hq hpq α hα β hβ
    rw [singC_iff] at hp hq
    obtain ⟨a1, a2, a3, a4⟩ := hp
    obtain ⟨b1, b2, b3, b4⟩ := hq
    by_cases h2 : p 2 = q 2
    · have h00 : p 0 ≠ q 0 := by
        intro h0; apply hpq; funext i; fin_cases i
        · exact h0
        · exact a1.trans b1.symm
        · exact h2
      by_cases hz : p 2 = 0
      · have hz' : q 2 = 0 := h2 ▸ hz
        rw [hz] at a3 a4; rw [hz'] at b3 b4
        have hP0 : P.eval 0 = 0 := by simpa using a3
        have hP0' : P.derivative.eval 0 ≠ 0 := by
          intro h7
          rw [h7] at a4 b4
          apply h00
          rw [show p 0 = 0 by simpa using a4, show q 0 = 0 by simpa using b4]
        have ha0 : p 0 = 0 ∨ p 0 = -P.derivative.eval 0 := by
          rcases mul_eq_zero.mp a4 with h0 | h0
          · left; exact h0
          · right; linear_combination h0
        have hb0 : q 0 = 0 ∨ q 0 = -P.derivative.eval 0 := by
          rcases mul_eq_zero.mp b4 with h0 | h0
          · left; exact h0
          · right; linear_combination h0
        rw [piece_eq p hz hP0 hP0'] at hα
        rw [piece_eq q hz' hP0 hP0'] at hβ
        obtain ⟨α1, α2⟩ := hα
        obtain ⟨β1, β2⟩ := hβ
        obtain ⟨s, t, rfl⟩ := (clsD_pair_zero h' i₀ i₁ hi01 (hpair0 hP0 hP0') _).mp α1
        obtain ⟨s', t', rfl⟩ := (clsD_pair_zero h' i₀ i₁ hi01 (hpair0 hP0 hP0') _).mp β1
        have hσ : sgn q = - sgn p := by
          simp only [sgn]
          rcases ha0 with c1 | c1 <;> rcases hb0 with c2 | c2
          · exact absurd (c1.trans c2.symm) h00
          · rw [if_pos c1, if_neg (by rw [c2]; exact neg_ne_zero.mpr hP0')]
          · rw [if_pos c2, if_neg (by rw [c1]; exact neg_ne_zero.mpr hP0')]; simp
          · exact absurd (c1.trans c2.symm) h00
        have α3 : (s : ℤ) * t = sgn p := by rw [← α2, pair_val0 hi01, pair_val1 hi01]
        have β3 : (s' : ℤ) * t' = (- sgn p : ℤˣ) := by
          rw [← hσ, ← β2, pair_val0 hi01, pair_val1 hi01]
        exact pair_orth hi01 α3 β3
      · have hz' : q 2 ≠ 0 := h2 ▸ hz
        have hp0 : p 0 = 0 := by
          rcases mul_eq_zero.mp a2 with h0 | h0
          · exact h0
          · have : p 2 * p 0 = 0 := by linear_combination a3 - h0
            exact (mul_eq_zero.mp this).resolve_left hz
        have hq0 : q 0 = 0 := by
          rcases mul_eq_zero.mp b2 with h0 | h0
          · exact h0
          · have : q 2 * q 0 = 0 := by linear_combination b3 - h0
            exact (mul_eq_zero.mp this).resolve_left hz'
        exact absurd (hp0.trans hq0.symm) h00
    · apply Finset.sum_eq_zero
      intro i _
      by_contra h9
      have h10 := mul_ne_zero_iff.mp h9
      exact h2 ((hα.1.2 i h10.1).symm.trans (hβ.1.2 i h10.2))

end OMA.P_arxiv_1807_09640_c3

open OMA.P_arxiv_1807_09640_c3 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_09640_c3.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN
    exact ⟨simpleRootD_mem_rootsD hN, range_piD hN, piD_eq_iff_weyl hN⟩
  · intro r hr
    refine ⟨baseChangeB_part r, ?_, fun h' hh => singular_corresp_B r h' hh⟩
    intro P _
    exact ⟨(quotientB_part r P).1, (quotientB_part r P).2, pullbackB r P⟩
  · intro r hr
    refine ⟨baseChangeC_part r hr, ?_, fun h' hh => singular_corresp_C r hr h' hh⟩
    intro P _
    exact ⟨(quotientC_part P).1, (quotientC_part P).2, pullbackC r P⟩
