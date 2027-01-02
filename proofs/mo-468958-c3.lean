import OMAStatements.S_mo_468958_c3

/-!
Proof of `OMA.S_mo_468958_c3.main`.

Structure:
- Section 1: Equivalence between `Fin.snoc` and `Option` for algebraic independence,
  scalar-pencil uniqueness (subsuming `mo-468958-c2`), existence of a transcendental variable,
  and sum-splitting universality.
- Section 2: Multivariate chain rule for `MvPolynomial.pderiv`, linearity of `jacobianDet`,
  and Jacobian sufficiency in every characteristic (using `AlgebraicClosure` for characteristic `p`).
- Section 3: Jacobian necessity in characteristic `0`.
- Section 4: Combinatorial cardinality `Fintype.card (ExpTuple n D) = Nat.choose (D + n) n`,
  the binomial inequality, and matrix rank characterization.
- Section 5: Effective Perron-type degree bound via base change to `RatFunc F` and Gauss's lemma,
  completing the finite matrix-rank characterization in all characteristics.
-/

open MvPolynomial

namespace OMA.P_mo_468958_c3

open OMA.S_mo_468958_c3

-- Section 1: Fin.snoc algebraic independence, pencil uniqueness, and sum-splitting

def snocEquivOption (m : ℕ) : Option (Fin m) ≃ Fin (m + 1) where
  toFun o := Option.elim o (Fin.last m) Fin.castSucc
  invFun := Fin.lastCases none some
  left_inv o := by cases o <;> simp
  right_inv i := by refine Fin.lastCases ?_ ?_ i <;> simp

lemma snoc_comp_snocEquivOption {α : Type*} {m : ℕ} (f : Fin m → α) (a : α) :
    Fin.snoc f a ∘ snocEquivOption m = fun o => o.elim a f := by
  ext o
  cases o <;> simp [snocEquivOption]

lemma algIndep_snoc_iff_option {F : Type*} [Field F] {A : Type*} [CommRing A] [Algebra F A]
    {m : ℕ} (f : Fin m → A) (a : A) :
    AlgebraicIndependent F (Fin.snoc f a) ↔
      AlgebraicIndependent F (fun o : Option (Fin m) => o.elim a f) := by
  constructor
  · intro h
    rw [← snoc_comp_snocEquivOption]
    exact h.comp (snocEquivOption m) (snocEquivOption m).injective
  · intro h
    have h' : Fin.snoc f a = (fun o : Option (Fin m) => o.elim a f) ∘ (snocEquivOption m).symm := by
      ext i
      rw [← snoc_comp_snocEquivOption]
      simp
    rw [h']
    exact h.comp (snocEquivOption m).symm (snocEquivOption m).symm.injective

lemma algIndep_snoc_iff {F : Type*} [Field F] {A : Type*} [CommRing A] [Algebra F A]
    [IsDomain A] {m : ℕ} (f : Fin m → A) (a : A) :
    AlgebraicIndependent F (Fin.snoc f a) ↔
      AlgebraicIndependent F f ∧ Transcendental (Algebra.adjoin F (Set.range f)) a := by
  rw [algIndep_snoc_iff_option, AlgebraicIndependent.option_iff]

lemma algIndep_of_snoc {F : Type*} [Field F] {A : Type*} [CommRing A] [Algebra F A]
    {m : ℕ} {f : Fin m → A} {a : A} (h : AlgebraicIndependent F (Fin.snoc f a)) :
    AlgebraicIndependent F f := by
  have hcomp : f = Fin.snoc f a ∘ Fin.castSucc := by
    ext i
    simp
  rw [hcomp]
  exact h.comp Fin.castSucc (Fin.castSucc_injective m)

lemma bad_scalars_subsingleton {F : Type*} [Field F] {m : ℕ}
    (f : Fin m → MvPolynomial (Fin (m + 1)) F)
    (g h : MvPolynomial (Fin (m + 1)) F)
    (hg : AlgebraicIndependent F (Fin.snoc f g))
    (hh : AlgebraicIndependent F (Fin.snoc f h)) :
    {c : F | ¬ AlgebraicIndependent F (Fin.snoc f (g + c • h))}.Subsingleton := by
  have hf : AlgebraicIndependent F f := algIndep_of_snoc hg
  intro c₁ hc₁ c₂ hc₂
  by_contra hne
  have h1 : IsAlgebraic (Algebra.adjoin F (Set.range f)) (g + c₁ • h) := by
    by_contra htr
    exact hc₁ ((algIndep_snoc_iff f _).2 ⟨hf, htr⟩)
  have h2 : IsAlgebraic (Algebra.adjoin F (Set.range f)) (g + c₂ • h) := by
    by_contra htr
    exact hc₂ ((algIndep_snoc_iff f _).2 ⟨hf, htr⟩)
  have hsub : IsAlgebraic (Algebra.adjoin F (Set.range f)) ((c₁ - c₂) • h) := by
    have heq : (g + c₁ • h) - (g + c₂ • h) = (c₁ - c₂) • h := by
      rw [sub_smul]
      abel
    rw [← heq]
    exact h1.sub h2
  have hinv_mem : MvPolynomial.C (c₁ - c₂)⁻¹ ∈ Algebra.adjoin F (Set.range f) :=
    Subalgebra.algebraMap_mem _ _
  have hmul : IsAlgebraic (Algebra.adjoin F (Set.range f)) h := by
    have hsmul := hsub.smul (⟨MvPolynomial.C (c₁ - c₂)⁻¹, hinv_mem⟩ :
      Algebra.adjoin F (Set.range f))
    have heq : (⟨MvPolynomial.C (c₁ - c₂)⁻¹, hinv_mem⟩ :
        Algebra.adjoin F (Set.range f)) • ((c₁ - c₂) • h) = h := by
      change MvPolynomial.C (c₁ - c₂)⁻¹ * ((c₁ - c₂) • h) = h
      rw [← smul_eq_C_mul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul]
    rwa [heq] at hsmul
  exact ((algIndep_snoc_iff f h).1 hh).2 hmul

lemma isAlgebraic_of_adjoin_eq_top {F : Type*} [Field F] {n : ℕ}
    (A : Subalgebra F (MvPolynomial (Fin n) F))
    (hX : ∀ k : Fin n, IsAlgebraic A (X k : MvPolynomial (Fin n) F)) :
    Algebra.IsAlgebraic A (MvPolynomial (Fin n) F) := by
  constructor
  intro p
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hmem : MvPolynomial.C c ∈ A := Subalgebra.algebraMap_mem A c
    exact isAlgebraic_algebraMap (⟨MvPolynomial.C c, hmem⟩ : A)
  | add p q hp hq => exact hp.add hq
  | mul_X p k hp => exact hp.mul (hX k)

lemma exists_var_snoc_algIndep {F : Type} [Field F] {m : ℕ}
    (f : Fin m → MvPolynomial (Fin (m + 1)) F)
    (hf : AlgebraicIndependent F f) :
    ∃ k : Fin (m + 1), AlgebraicIndependent F (Fin.snoc f (X k)) := by
  by_contra hall
  push Not at hall
  have hX : ∀ k : Fin (m + 1), IsAlgebraic (Algebra.adjoin F (Set.range f))
      (X k : MvPolynomial (Fin (m + 1)) F) := by
    intro k
    by_contra htr
    exact hall k ((algIndep_snoc_iff f (X k)).2 ⟨hf, htr⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range f))
      (MvPolynomial (Fin (m + 1)) F) :=
    isAlgebraic_of_adjoin_eq_top (Algebra.adjoin F (Set.range f)) hX
  have hle := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := F) (A := MvPolynomial (Fin (m + 1)) F)
    (s := Set.range f)
  rw [MvPolynomial.trdeg_of_isDomain] at hle
  have hcard : Cardinal.mk (Set.range f) ≤ m := by
    calc Cardinal.mk (Set.range f) ≤ Cardinal.mk (Fin m) := Cardinal.mk_range_le
      _ = m := by simp
  have hlt : (m : Cardinal.{0}) < (m + 1 : ℕ) := by
    exact_mod_cast Nat.lt_succ_self m
  have hle' : ((m + 1 : ℕ) : Cardinal.{0}) ≤ m := by
    simpa using le_trans hle hcard
  exact not_lt_of_ge hle' hlt

lemma isAlgebraic_of_sub_sq {F : Type*} [Field F] {A : Type*} [CommRing A] [IsDomain A]
    [Algebra F A] (S : Subalgebra F A) {x : A}
    (h : IsAlgebraic S (x ^ 2 - x)) : IsAlgebraic S x := by
  rcases h with ⟨P, hP0, hPeval⟩
  let Q : Polynomial S := P.comp (Polynomial.X ^ 2 - Polynomial.X)
  refine ⟨Q, ?_, ?_⟩
  · have hdegP : P.natDegree ≠ 0 := by
      intro h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hP0 hPeval
      simp only [Polynomial.aeval_C] at hPeval
      have h0' : P.coeff 0 = 0 := Subtype.ext hPeval
      rw [h0', map_zero] at hP0
      exact hP0 rfl
    have hmonic : (Polynomial.X ^ 2 - Polynomial.X : Polynomial S).Monic := by
      have h1 : (Polynomial.X ^ 2 : Polynomial S).Monic := Polynomial.monic_X_pow 2
      have hlt : (Polynomial.X : Polynomial S).degree < (Polynomial.X ^ 2 : Polynomial S).degree := by
        simp
      exact h1.sub_of_left hlt
    have hdeg_inner : (Polynomial.X ^ 2 - Polynomial.X : Polynomial S).natDegree = 2 := by
      have hlt : (Polynomial.X : Polynomial S).natDegree < (Polynomial.X ^ 2 : Polynomial S).natDegree := by
        simp
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hdegQ : Q.natDegree = P.natDegree * 2 := by
      dsimp only [Q]
      rw [Polynomial.natDegree_comp, hdeg_inner]
    intro hQ0
    rw [hQ0, Polynomial.natDegree_zero] at hdegQ
    omega
  · dsimp only [Q]
    rw [Polynomial.aeval_comp]
    simpa [map_sub, map_pow, Polynomial.aeval_X] using hPeval

lemma exists_sum_split {F : Type} [Field F] {m : ℕ}
    (f : Fin m → MvPolynomial (Fin (m + 1)) F)
    (p : MvPolynomial (Fin (m + 1)) F)
    (hf : AlgebraicIndependent F f) :
    ∃ g h : MvPolynomial (Fin (m + 1)) F,
      p = g + h ∧
      AlgebraicIndependent F (Fin.snoc f g) ∧
      AlgebraicIndependent F (Fin.snoc f h) := by
  obtain ⟨k, hk⟩ := exists_var_snoc_algIndep f hf
  by_cases h1 : AlgebraicIndependent F (Fin.snoc f (p - X k))
  · exact ⟨X k, p - X k, by ring, hk, h1⟩
  · have hxk_tr : Transcendental (Algebra.adjoin F (Set.range f))
        (X k : MvPolynomial (Fin (m + 1)) F) :=
      ((algIndep_snoc_iff f (X k)).1 hk).2
    have hxk2_tr : Transcendental (Algebra.adjoin F (Set.range f))
        (X k ^ 2 : MvPolynomial (Fin (m + 1)) F) := by
      intro halg
      exact hxk_tr (halg.of_pow (by decide : 0 < 2))
    have hxk2 : AlgebraicIndependent F (Fin.snoc f (X k ^ 2)) :=
      (algIndep_snoc_iff f (X k ^ 2)).2 ⟨hf, hxk2_tr⟩
    have hsub1 : IsAlgebraic (Algebra.adjoin F (Set.range f)) (p - X k) := by
      by_contra htr
      exact h1 ((algIndep_snoc_iff f (p - X k)).2 ⟨hf, htr⟩)
    have h2 : AlgebraicIndependent F (Fin.snoc f (p - X k ^ 2)) := by
      rw [algIndep_snoc_iff]
      refine ⟨hf, ?_⟩
      intro hsub2
      have hdiff : IsAlgebraic (Algebra.adjoin F (Set.range f))
          ((X k : MvPolynomial (Fin (m + 1)) F) ^ 2 - X k) := by
        have heq : (p - X k) - (p - X k ^ 2) = X k ^ 2 - X k := by ring
        rw [← heq]
        exact hsub1.sub hsub2
      exact hxk_tr (isAlgebraic_of_sub_sq (Algebra.adjoin F (Set.range f)) hdiff)
    exact ⟨X k ^ 2, p - X k ^ 2, by ring, hxk2, h2⟩

-- Section 2: Chain rule for pderiv, Jacobian linearity, and sufficiency

lemma pderiv_aeval_chain {R : Type*} [CommRing R] {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    [DecidableEq τ] (p : σ → MvPolynomial τ R) (P : MvPolynomial σ R) (j : τ) :
    pderiv j (aeval p P) = ∑ i : σ, aeval p (pderiv i P) * pderiv j (p i) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp
  | add P₁ P₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂, add_mul, Finset.sum_add_distrib]
  | mul_X P k hP =>
    rw [map_mul, aeval_X, pderiv_mul, hP, Finset.sum_mul]
    have hX : ∑ i : σ, aeval p P * aeval p (pderiv i (X k : MvPolynomial σ R)) * pderiv j (p i) =
        aeval p P * pderiv j (p k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [pderiv_X_of_ne hik.symm]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    rw [← hX, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_mul, map_add, map_mul, map_mul, aeval_X]
    ring

lemma jacobianDet_snoc_add {F : Type*} [Field F] {m : ℕ}
    (f : Fin m → MvPolynomial (Fin (m + 1)) F)
    (g h : MvPolynomial (Fin (m + 1)) F) :
    jacobianDet (Fin.snoc f (g + h)) =
      jacobianDet (Fin.snoc f g) + jacobianDet (Fin.snoc f h) := by
  unfold jacobianDet
  let p0 : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F := Fin.snoc f 0
  let pgh : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F := Fin.snoc f (g + h)
  let pg : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F := Fin.snoc f g
  let ph : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F := Fin.snoc f h
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin (m + 1)) F) :=
    Matrix.of (fun i j => pderiv j (p0 i))
  let ug : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F := fun j => pderiv j g
  let uh : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F := fun j => pderiv j h
  have hMgh : Matrix.of (fun i j => pderiv j (pgh i)) =
      M.updateRow (Fin.last m) (ug + uh) := by
    refine Matrix.ext fun i j => ?_
    refine Fin.lastCases ?_ ?_ i
    · simp [M, pgh, ug, uh, map_add]
    · intro k
      simp [M, p0, pgh, Fin.castSucc_ne_last]
  have hMg : Matrix.of (fun i j => pderiv j (pg i)) =
      M.updateRow (Fin.last m) ug := by
    refine Matrix.ext fun i j => ?_
    refine Fin.lastCases ?_ ?_ i
    · simp [M, pg, ug]
    · intro k
      simp [M, p0, pg, Fin.castSucc_ne_last]
  have hMh : Matrix.of (fun i j => pderiv j (ph i)) =
      M.updateRow (Fin.last m) uh := by
    refine Matrix.ext fun i j => ?_
    refine Fin.lastCases ?_ ?_ i
    · simp [M, ph, uh]
    · intro k
      simp [M, p0, ph, Fin.castSucc_ne_last]
  change (Matrix.of (fun i j => pderiv j (pgh i))).det =
    (Matrix.of (fun i j => pderiv j (pg i))).det +
    (Matrix.of (fun i j => pderiv j (ph i))).det
  rw [hMgh, hMg, hMh, Matrix.det_updateRow_add]

lemma pderiv_map {R S : Type*} [CommRing R] [CommRing S] {σ : Type*} [DecidableEq σ]
    (φ : R →+* S) (i : σ) (p : MvPolynomial σ R) :
    pderiv i (MvPolynomial.map φ p) = MvPolynomial.map φ (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a k ha =>
    by_cases h : k = i
    · subst h
      simp [map_mul, ha]
    · simp [map_mul, pderiv_X_of_ne h, ha]

lemma exists_pderiv_ne_zero_of_isAlgClosed_min {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {p : Fin n → MvPolynomial (Fin n) K} {Q : MvPolynomial (Fin n) K}
    (hQ0 : Q ≠ 0) (hQeval : aeval p Q = 0)
    (hmin : ∀ R : MvPolynomial (Fin n) K, R ≠ 0 → aeval p R = 0 → Q.totalDegree ≤ R.totalDegree) :
    ∃ i : Fin n, pderiv i Q ≠ 0 := by
  have hdeg_pos : 0 < Q.totalDegree := by
    by_contra h0
    have h0' : Q.totalDegree = 0 := Nat.eq_zero_of_not_pos h0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0'
    rw [h0'] at hQ0 hQeval
    simp only [aeval_C, algebraMap_eq] at hQeval
    exact hQ0 hQeval
  by_contra hall
  push Not at hall
  rcases CharP.exists K with ⟨q, hchar⟩
  have : CharP K q := hchar
  by_cases hq0 : q = 0
  · subst hq0
    have : CharZero K := CharP.charP_to_charZero K
    obtain ⟨s, hs, hsum⟩ := Finset.exists_mem_eq_sup Q.support
      (MvPolynomial.support_nonempty.2 hQ0) (fun d => d.sum fun _ e => e)
    have hsum_pos : 0 < s.sum (fun _ e => e) := by
      rw [← hsum]
      exact hdeg_pos
    have hex : ∃ i : Fin n, 0 < s i := by
      by_contra hno
      push Not at hno
      have hzero : s.sum (fun _ e => e) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact Nat.eq_zero_of_le_zero (hno i)
      omega
    obtain ⟨i, hi⟩ := hex
    let d : Fin n →₀ ℕ := s - Finsupp.single i 1
    have hds : d + Finsupp.single i 1 = s := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp only [d, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [d, Finsupp.single_eq_of_ne hji]
    have hcoeff : coeff d (pderiv i Q) = coeff s Q * ((d i + 1 : ℕ) : K) := by
      rw [coeff_pderiv, hds, Nat.cast_add, Nat.cast_one]
    rw [hall i, coeff_zero] at hcoeff
    have hnz1 : coeff s Q ≠ 0 := MvPolynomial.mem_support_iff.1 hs
    have hnz2 : ((d i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    exact mul_ne_zero hnz1 hnz2 hcoeff.symm
  · have : NeZero q := ⟨hq0⟩
    have hfact : Fact (Nat.Prime q) := CharP.char_is_prime_of_pos K q
    have hprime : Nat.Prime q := hfact.out
    have hdvd : ∀ s ∈ Q.support, ∀ i : Fin n, q ∣ s i := by
      intro s hs i
      by_cases hsi : s i = 0
      · rw [hsi]; exact dvd_zero q
      · let d : Fin n →₀ ℕ := s - Finsupp.single i 1
        have hds : d + Finsupp.single i 1 = s := by
          ext j
          by_cases hji : j = i
          · subst hji
            simp only [d, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp [d, Finsupp.single_eq_of_ne hji]
        have hcoeff : coeff d (pderiv i Q) = coeff s Q * ((d i + 1 : ℕ) : K) := by
          rw [coeff_pderiv, hds, Nat.cast_add, Nat.cast_one]
        rw [hall i, coeff_zero] at hcoeff
        have hnz1 : coeff s Q ≠ 0 := MvPolynomial.mem_support_iff.1 hs
        have hcz : ((d i + 1 : ℕ) : K) = 0 := by
          rcases mul_eq_zero.1 hcoeff.symm with h | h
          · exact (hnz1 h).elim
          · exact h
        have hdi : d i + 1 = s i := by
          have := congrArg (fun f : Fin n →₀ ℕ => f i) hds
          simpa using this
        rw [hdi] at hcz
        exact (CharP.cast_eq_zero_iff K q (s i)).1 hcz
    let rt : K → K := fun c => Classical.choose (IsAlgClosed.exists_pow_nat_eq c hprime.pos)
    have hrt : ∀ c : K, (rt c) ^ q = c := fun c =>
      Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq c hprime.pos)
    let Q' : MvPolynomial (Fin n) K :=
      ∑ s ∈ Q.support, monomial (s.mapRange (· / q) (Nat.zero_div q)) (rt (coeff s Q))
    have hpow : Q' ^ q = Q := by
      dsimp only [Q']
      rw [sum_pow_char]
      calc ∑ s ∈ Q.support, (monomial (s.mapRange (· / q) (Nat.zero_div q)) (rt (coeff s Q))) ^ q
          = ∑ s ∈ Q.support, monomial s (coeff s Q) := by
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [monomial_pow, hrt]
            refine congrArg (fun d => monomial d (coeff s Q)) ?_
            ext i
            change q * (s i / q) = s i
            exact Nat.mul_div_cancel' (hdvd s hs i)
        _ = Q := Q.as_sum.symm
    have hQ'0 : Q' ≠ 0 := by
      intro h0
      rw [h0, zero_pow hprime.ne_zero] at hpow
      exact hQ0 hpow.symm
    have hQ'eval : aeval p Q' = 0 := by
      have : (aeval p Q') ^ q = 0 := by
        rw [← map_pow, hpow, hQeval]
      exact eq_zero_of_pow_eq_zero this
    have hdeg_le : q * Q'.totalDegree ≤ Q.totalDegree := by
      have hsub : Q'.totalDegree ≤ Q.support.sup
          (fun s => (monomial (s.mapRange (· / q) (Nat.zero_div q)) (rt (coeff s Q))).totalDegree) :=
        MvPolynomial.totalDegree_finsetSum _ _
      calc q * Q'.totalDegree
          ≤ q * Q.support.sup (fun s =>
              (monomial (s.mapRange (· / q) (Nat.zero_div q)) (rt (coeff s Q))).totalDegree) :=
            Nat.mul_le_mul_left q hsub
        _ ≤ Q.totalDegree := by
            rw [MvPolynomial.totalDegree]
            rcases Q.support.eq_empty_or_nonempty with hemp | hne
            · simp [hemp]
            · obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup Q.support hne
                (fun s => (monomial (s.mapRange (· / q) (Nat.zero_div q))
                  (rt (coeff s Q))).totalDegree)
              rw [hsup]
              have hmono : (monomial (s.mapRange (· / q) (Nat.zero_div q))
                  (rt (coeff s Q))).totalDegree ≤
                  (s.mapRange (· / q) (Nat.zero_div q)).sum (fun _ e => e) :=
                MvPolynomial.totalDegree_monomial_le _ _
              calc q * (monomial (s.mapRange (· / q) (Nat.zero_div q))
                      (rt (coeff s Q))).totalDegree
                  ≤ q * (s.mapRange (· / q) (Nat.zero_div q)).sum (fun _ e => e) :=
                    Nat.mul_le_mul_left q hmono
                _ = s.sum (fun _ e => e) := by
                    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),
                        Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => ?_
                    simp only [Finsupp.mapRange_apply]
                    exact Nat.mul_div_cancel' (hdvd s hs i)
                _ ≤ Q.support.sup (fun d => d.sum fun _ e => e) :=
                    Finset.le_sup (f := fun d : Fin n →₀ ℕ => d.sum fun _ e => e) hs
    have hlt : Q'.totalDegree < Q.totalDegree := by
      have h2 : 2 ≤ q := hprime.two_le
      nlinarith [hmin Q' hQ'0 hQ'eval]
    exact not_lt_of_ge (hmin Q' hQ'0 hQ'eval) hlt

lemma algIndep_of_jacobianDet_ne_zero {F : Type*} [Field F] {n : ℕ}
    (p : Fin n → MvPolynomial (Fin n) F)
    (hdet : jacobianDet p ≠ 0) :
    AlgebraicIndependent F p := by
  by_contra hdep
  let K := AlgebraicClosure F
  let φ : F →+* K := algebraMap F K
  have hφ : Function.Injective φ := φ.injective
  let pK : Fin n → MvPolynomial (Fin n) K := fun i => MvPolynomial.map φ (p i)
  have hdetK : jacobianDet pK ≠ 0 := by
    have hmap : jacobianDet pK = MvPolynomial.map φ (jacobianDet p) := by
      unfold jacobianDet
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [pK, pderiv_map]
    rw [hmap]
    intro h0
    apply hdet
    exact MvPolynomial.map_injective φ hφ (by simpa using h0)
  have hex : ∃ R : MvPolynomial (Fin n) K, R ≠ 0 ∧ aeval pK R = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hdep
    have hker : ∃ R : MvPolynomial (Fin n) F, R ≠ 0 ∧ aeval p R = 0 := by
      by_contra hno
      push Not at hno
      apply hdep
      intro a b hab
      have h0 : aeval p (a - b) = 0 := by rw [map_sub, hab, sub_self]
      by_contra hne
      exact hno (a - b) (sub_ne_zero.2 hne) h0
    obtain ⟨R, hR0, hReval⟩ := hker
    have hcomm : ∀ T : MvPolynomial (Fin n) F,
        aeval pK (MvPolynomial.map φ T) = MvPolynomial.map φ (aeval p T) := by
      intro T
      induction T using MvPolynomial.induction_on with
      | C c => simp [φ]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a k ha => rw [map_mul, map_mul, map_mul, map_mul, ha, map_X, aeval_X, aeval_X]
    refine ⟨MvPolynomial.map φ R, ?_, ?_⟩
    · intro h0
      exact hR0 (MvPolynomial.map_injective φ hφ (by simpa using h0))
    · rw [hcomm R, hReval, map_zero]
  classical
  let Pdeg : ℕ → Prop := fun d =>
    ∃ R : MvPolynomial (Fin n) K, R ≠ 0 ∧ aeval pK R = 0 ∧ R.totalDegree = d
  have hexD : ∃ d, Pdeg d := by
    obtain ⟨R, hR0, hReval⟩ := hex
    exact ⟨R.totalDegree, R, hR0, hReval, rfl⟩
  let d₀ := Nat.find hexD
  obtain ⟨Q, hQ0, hQeval, hQdeg⟩ := Nat.find_spec hexD
  have hmin : ∀ R : MvPolynomial (Fin n) K, R ≠ 0 → aeval pK R = 0 →
      Q.totalDegree ≤ R.totalDegree := by
    intro R hR0 hReval
    rw [hQdeg]
    exact Nat.find_min' hexD ⟨R, hR0, hReval, rfl⟩
  obtain ⟨i₀, hi₀⟩ := exists_pderiv_ne_zero_of_isAlgClosed_min hQ0 hQeval hmin
  have hdeg_lt : (pderiv i₀ Q).totalDegree < Q.totalDegree := by
    have hle : (pderiv i₀ Q).totalDegree ≤ Q.totalDegree - 1 := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun d hd => ?_
      have hcd : coeff d (pderiv i₀ Q) ≠ 0 := MvPolynomial.mem_support_iff.1 hd
      rw [coeff_pderiv] at hcd
      have hs : d + Finsupp.single i₀ 1 ∈ Q.support :=
        MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hcd)
      have hle' : (d + Finsupp.single i₀ 1).sum (fun _ e => e) ≤ Q.totalDegree :=
        Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e)) hs
      have hsum : (d + Finsupp.single i₀ 1).sum (fun _ e => e) = d.sum (fun _ e => e) + 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      omega
    have hQpos : 0 < Q.totalDegree := by
      by_contra h0
      have h0' : Q.totalDegree = 0 := Nat.eq_zero_of_not_pos h0
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0'
      rw [h0', pderiv_C] at hi₀
      exact hi₀ rfl
    omega
  have hvi₀ : aeval pK (pderiv i₀ Q) ≠ 0 := by
    intro h0
    exact not_lt_of_ge (hmin (pderiv i₀ Q) hi₀ h0) hdeg_lt
  let J : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) :=
    Matrix.of (fun i j => pderiv j (pK i))
  let v : Fin n → MvPolynomial (Fin n) K := fun i => aeval pK (pderiv i Q)
  have hvJ : Matrix.vecMul v J = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, J, Matrix.of_apply, v, Pi.zero_apply]
    rw [← pderiv_aeval_chain pK Q j, hQeval, map_zero]
  have hmul : Matrix.vecMul v (J * J.adjugate) = 0 := by
    rw [← Matrix.vecMul_vecMul, hvJ, Matrix.zero_vecMul]
  rw [Matrix.mul_adjugate] at hmul
  have hcomp := congrFun hmul i₀
  simp only [Matrix.vecMul_smul, Matrix.vecMul_one, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at hcomp
  rcases mul_eq_zero.1 hcomp with hJ0 | hv0
  · exact hdetK hJ0
  · exact hvi₀ hv0

-- Section 3: Jacobian necessity in characteristic 0

lemma jacobianDet_ne_zero_of_algIndep_charZero {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (p : Fin n → MvPolynomial (Fin n) F)
    (hp : AlgebraicIndependent F p) :
    jacobianDet p ≠ 0 := by
  have htr : IsTranscendenceBasis F p := by
    apply hp.isTranscendenceBasis_of_lift_trdeg_le
    · rw [MvPolynomial.trdeg_of_isDomain]
      simp
    · rw [MvPolynomial.trdeg_of_isDomain]
      simp
  have : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range p)) (MvPolynomial (Fin n) F) :=
    htr.isAlgebraic
  have hexQ : ∀ k : Fin n, ∃ Q : MvPolynomial (Option (Fin n)) F,
      aeval (fun o => Option.elim o (X k) p) Q = 0 ∧
      aeval (fun o => Option.elim o (X k) p) (pderiv none Q) ≠ 0 := by
    intro k
    classical
    have halg : IsAlgebraic (Algebra.adjoin F (Set.range p)) (X k : MvPolynomial (Fin n) F) :=
      Algebra.IsAlgebraic.isAlgebraic (X k)
    let Pdeg : ℕ → Prop := fun d =>
      ∃ q : Polynomial (Algebra.adjoin F (Set.range p)),
        q ≠ 0 ∧ Polynomial.aeval (X k : MvPolynomial (Fin n) F) q = 0 ∧ q.natDegree = d
    have hexD : ∃ d, Pdeg d := by
      rcases halg with ⟨q, hq0, hqeval⟩
      exact ⟨q.natDegree, q, hq0, hqeval, rfl⟩
    obtain ⟨q, hq0, hqeval, hqdeg⟩ := Nat.find_spec hexD
    have hqmin : ∀ r : Polynomial (Algebra.adjoin F (Set.range p)),
        r ≠ 0 → Polynomial.aeval (X k : MvPolynomial (Fin n) F) r = 0 →
        q.natDegree ≤ r.natDegree := by
      intro r hr0 hreval
      rw [hqdeg]
      exact Nat.find_min' hexD ⟨r, hr0, hreval, rfl⟩
    have hdeg_pos : q.natDegree ≠ 0 := by
      intro h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hq0 hqeval
      simp only [Polynomial.aeval_C] at hqeval
      have hc0 : q.coeff 0 = 0 := Subtype.ext hqeval
      rw [hc0, map_zero] at hq0
      exact hq0 rfl
    have : CharZero (Algebra.adjoin F (Set.range p)) :=
      charZero_of_injective_algebraMap (algebraMap F (Algebra.adjoin F (Set.range p))).injective
    have hderiv0 : q.derivative ≠ 0 := by
      intro hd0
      exact hdeg_pos (Polynomial.derivative_eq_zero.1 hd0)
    have hderiv_eval : Polynomial.aeval (X k : MvPolynomial (Fin n) F) q.derivative ≠ 0 := by
      intro hev
      have hlt : q.derivative.natDegree < q.natDegree := Polynomial.natDegree_derivative_lt hdeg_pos
      exact not_lt_of_ge (hqmin q.derivative hderiv0 hev) hlt
    let e : MvPolynomial (Option (Fin n)) F ≃+* Polynomial (Algebra.adjoin F (Set.range p)) :=
      hp.mvPolynomialOptionEquivPolynomialAdjoin
    let Q : MvPolynomial (Option (Fin n)) F := e.symm q
    have heval_comm : ∀ R : MvPolynomial (Option (Fin n)) F,
        aeval (fun o => Option.elim o (X k) p) R =
          Polynomial.aeval (X k : MvPolynomial (Fin n) F) (e R) := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c =>
        simp [e, AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin]
      | add a b ha hb =>
        rw [map_add, map_add, map_add, ha, hb]
      | mul_X a o ha =>
        cases o with
        | none =>
          rw [map_mul, map_mul, map_mul, ha]
          have hXn : e (X none) = Polynomial.X := by
            simp [e, AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin]
          rw [hXn, aeval_X, Polynomial.aeval_X]
          rfl
        | some i =>
          have hi : e (X (some i)) = Polynomial.C ⟨p i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := by
            simp only [e, AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_X_some]
            congr 1
            apply Subtype.ext
            have h := hp.algebraMap_aevalEquiv (X i)
            simp only [aeval_X] at h
            exact h
          rw [map_mul, map_mul, map_mul, ha, hi, aeval_X, Polynomial.aeval_C]
          rfl
    have hderiv_comm : ∀ R : MvPolynomial (Option (Fin n)) F,
        e (pderiv none R) = (e R).derivative := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c =>
        simp [e, AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin]
      | add a b ha hb =>
        rw [map_add, map_add, map_add, Polynomial.derivative_add, ha, hb]
      | mul_X a o ha =>
        cases o with
        | none =>
          have hXn : e (X none) = Polynomial.X := by
            simp [e, AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin]
          rw [pderiv_mul, pderiv_X_self, mul_one, map_add, map_mul, map_mul, ha, hXn,
            Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
        | some i =>
          have hi : e (X (some i)) = Polynomial.C ⟨p i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := by
            simp only [e, AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_X_some]
            congr 1
            apply Subtype.ext
            have h := hp.algebraMap_aevalEquiv (X i)
            simp only [aeval_X] at h
            exact h
          rw [pderiv_mul, pderiv_X_of_ne (Option.some_ne_none i), mul_zero, add_zero,
            map_mul, map_mul, ha, hi, Polynomial.derivative_mul, Polynomial.derivative_C,
            mul_zero, add_zero]
    refine ⟨Q, ?_, ?_⟩
    · rw [heval_comm]
      simpa [Q] using hqeval
    · rw [heval_comm, hderiv_comm]
      simpa [Q] using hderiv_eval
  choose Q hQeval hQderiv using hexQ
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F) :=
    Matrix.of (fun k i => aeval (fun o => Option.elim o (X k) p) (pderiv (some i) (Q k)))
  let J : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F) :=
    Matrix.of (fun i j => pderiv j (p i))
  let d : Fin n → MvPolynomial (Fin n) F :=
    fun k => aeval (fun o => Option.elim o (X k) p) (pderiv none (Q k))
  have hAJ : A * J = - Matrix.diagonal d := by
    refine Matrix.ext fun k j => ?_
    simp only [Matrix.mul_apply, A, J, Matrix.of_apply, Matrix.neg_apply, Matrix.diagonal_apply]
    have hch := pderiv_aeval_chain (fun o => Option.elim o (X k) p) (Q k) j
    rw [hQeval k, map_zero, Fintype.sum_option] at hch
    simp only [Option.elim_none, Option.elim_some] at hch
    have hXkj : pderiv j (X k : MvPolynomial (Fin n) F) = if k = j then 1 else 0 := by
      by_cases h : k = j
      · subst h; simp
      · simp [h, pderiv_X_of_ne h]
    rw [hXkj] at hch
    by_cases h : k = j
    · subst h
      simp only [↓reduceIte, mul_one] at hch ⊢
      exact eq_neg_of_add_eq_zero_right hch.symm
    · simp only [h, ↓reduceIte, mul_zero, zero_add, neg_zero] at hch ⊢
      exact hch.symm
  have hdet_eq : A.det * J.det = (-1 : MvPolynomial (Fin n) F) ^ n * ∏ k : Fin n, d k := by
    rw [← Matrix.det_mul, hAJ, Matrix.det_neg, Matrix.det_diagonal, Fintype.card_fin]
  have hrhs_ne : (-1 : MvPolynomial (Fin n) F) ^ n * ∏ k : Fin n, d k ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero n (neg_ne_zero.2 one_ne_zero)
    · exact Finset.prod_ne_zero_iff.2 fun k _ => hQderiv k
  intro hJ0
  change J.det = 0 at hJ0
  rw [hJ0, mul_zero] at hdet_eq
  exact hrhs_ne hdet_eq.symm

-- Section 4: Cardinality of ExpTuple, binomial bound, and matrix rank

def expTupleZeroEquiv (D : ℕ) : ExpTuple 0 D ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, by simp⟩
  left_inv x := by
    ext i
    exact Fin.elim0 i
  right_inv _ := rfl

def expTupleDegZeroEquiv (n : ℕ) : ExpTuple n 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, by simp⟩
  left_inv x := by
    ext i
    have hle := x.2
    have hi : (x.1 i).val ≤ 0 :=
      le_trans (Finset.single_le_sum (f := fun j => (x.1 j).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hle
    exact (Nat.eq_zero_of_le_zero hi).symm
  right_inv _ := rfl

def expTupleSuccEquiv (n D : ℕ) :
    ExpTuple (n + 1) (D + 1) ≃ ExpTuple n (D + 1) ⊕ ExpTuple (n + 1) D where
  toFun x :=
    if h0 : (x.1 0).val = 0 then
      Sum.inl ⟨fun i => x.1 i.succ, by
        have hsum := x.2
        rw [Fin.sum_univ_succ, h0, zero_add] at hsum
        exact hsum⟩
    else
      Sum.inr ⟨fun i =>
        if hi : i = 0 then
          ⟨(x.1 0).val - 1, by
            have hle : (x.1 0).val ≤ D + 1 :=
              le_trans (Finset.single_le_sum (f := fun j => (x.1 j).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)) x.2
            omega⟩
        else
          ⟨(x.1 i).val, by
            have hsum := x.2
            rw [Fin.sum_univ_succ] at hsum
            have hi' : (x.1 i).val ≤ ∑ j : Fin n, (x.1 j.succ).val := by
              obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
              exact Finset.single_le_sum (f := fun k => (x.1 k.succ).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega⟩, by
        have hsum := x.2
        rw [Fin.sum_univ_succ] at hsum ⊢
        simp only [↓reduceDIte, Fin.succ_ne_zero]
        omega⟩
  invFun s :=
    match s with
    | Sum.inl y =>
      ⟨Fin.cons ⟨0, Nat.zero_lt_succ _⟩ y.1, by
        rw [Fin.sum_univ_succ]
        simpa using y.2⟩
    | Sum.inr z =>
      ⟨fun i =>
        if hi : i = 0 then
          ⟨(z.1 0).val + 1, Nat.succ_lt_succ (z.1 0).isLt⟩
        else
          ⟨(z.1 i).val, Nat.lt_succ_of_lt (z.1 i).isLt⟩, by
        have hsum := z.2
        rw [Fin.sum_univ_succ] at hsum ⊢
        simp only [↓reduceDIte, Fin.succ_ne_zero]
        omega⟩
  left_inv x := by
    by_cases h0 : (x.1 0).val = 0
    · simp only [h0, ↓reduceDIte]
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [h0]
      · intro j; simp
    · simp only [h0, ↓reduceDIte]
      ext i
      refine Fin.cases ?_ ?_ i
      · simp only [↓reduceDIte]
        omega
      · intro j
        simp [Fin.succ_ne_zero]
  right_inv s := by
    cases s with
    | inl y =>
      simp only [Fin.cons_zero, ↓reduceDIte, Sum.inl.injEq]
      ext i
      simp
    | inr z =>
      simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Sum.inr.injEq]
      ext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        simp [Fin.succ_ne_zero]

lemma card_expTuple (n D : ℕ) : Fintype.card (ExpTuple n D) = Nat.choose (D + n) n := by
  induction n generalizing D with
  | zero =>
    rw [Fintype.card_congr (expTupleZeroEquiv D)]
    simp
  | succ n ihn =>
    induction D with
    | zero =>
      rw [Fintype.card_congr (expTupleDegZeroEquiv (n + 1))]
      simp
    | succ D ihD =>
      rw [Fintype.card_congr (expTupleSuccEquiv n D), Fintype.card_sum, ihn (D + 1), ihD]
      have h1 : D + 1 + n = D + n + 1 := by omega
      have h2 : D + 1 + (n + 1) = (D + n + 1) + 1 := by omega
      have h3 : D + (n + 1) = D + n + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (D + n + 1) n]

lemma binomial_strict_lt {m d : ℕ} (hd : 1 ≤ d) :
    Nat.choose (d * ((m + 1) * d ^ m) + m) m <
      Nat.choose ((m + 1) * d ^ m + (m + 1)) (m + 1) := by
  set D := (m + 1) * d ^ m
  have hfac : 0 < (m + 1).factorial := Nat.factorial_pos (m + 1)
  suffices h : (d * D + m).choose m * (m + 1).factorial <
      (D + (m + 1)).choose (m + 1) * (m + 1).factorial by
    exact Nat.lt_of_mul_lt_mul_right h
  have hlhs : (d * D + m).choose m * (m + 1).factorial =
      (m + 1) * ∏ j ∈ Finset.range m, (d * D + j + 1) := by
    rw [Nat.factorial_succ, ← mul_assoc, mul_comm ((d * D + m).choose m) (m + 1), mul_assoc,
      mul_comm ((d * D + m).choose m) m.factorial, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range]
    congr 1
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    omega
  have hrhs : (D + (m + 1)).choose (m + 1) * (m + 1).factorial =
      (D + m + 1) * ∏ j ∈ Finset.range m, (D + j + 1) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      Finset.prod_range_succ']
    have h0 : D + (m + 1) - 0 = D + m + 1 := by omega
    rw [h0, mul_comm]
    congr 1
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    omega
  rw [hlhs, hrhs]
  have hprod : ∏ j ∈ Finset.range m, (d * D + j + 1) ≤
      d ^ m * ∏ j ∈ Finset.range m, (D + j + 1) := by
    calc ∏ j ∈ Finset.range m, (d * D + j + 1)
        ≤ ∏ j ∈ Finset.range m, (d * (D + j + 1)) := by
          refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun j _ => ?_
          nlinarith
      _ = (∏ _j ∈ Finset.range m, d) * ∏ j ∈ Finset.range m, (D + j + 1) :=
          Finset.prod_mul_distrib
      _ = d ^ m * ∏ j ∈ Finset.range m, (D + j + 1) := by simp
  have hpos : 0 < ∏ j ∈ Finset.range m, (D + j + 1) :=
    Finset.prod_pos fun j _ => Nat.succ_pos _
  calc (m + 1) * ∏ j ∈ Finset.range m, (d * D + j + 1)
      ≤ (m + 1) * (d ^ m * ∏ j ∈ Finset.range m, (D + j + 1)) := Nat.mul_le_mul_left _ hprod
    _ = D * ∏ j ∈ Finset.range m, (D + j + 1) := by ring
    _ < (D + m + 1) * ∏ j ∈ Finset.range m, (D + j + 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpos

lemma matrix_rank_eq_card_iff_ker_eq_bot {F : Type*} [Field F] {r c : Type*}
    [Fintype r] [Fintype c] [DecidableEq c] (A : Matrix r c F) :
    A.rank = Fintype.card c ↔ ∀ v : c → F, A.mulVec v = 0 → v = 0 := by
  have hrank : A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.range_mulVecLin]
  have hnull := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] at hnull
  rw [hrank]
  constructor
  · intro heq v hv
    have hker0 : Module.finrank F (LinearMap.ker A.mulVecLin) = 0 := by omega
    have hbot : LinearMap.ker A.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.1 hker0
    have hmem : v ∈ LinearMap.ker A.mulVecLin := by
      change A.mulVec v = 0
      exact hv
    rw [hbot] at hmem
    exact hmem
  · intro hinj
    have hbot : LinearMap.ker A.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      exact hinj v hv
    have hker0 : Module.finrank F (LinearMap.ker A.mulVecLin) = 0 := by
      rw [hbot, finrank_bot]
    omega

lemma totalDegree_prod_pow_le {F : Type*} [Field F] {n : ℕ}
    {p : Fin n → MvPolynomial (Fin n) F} {d D : ℕ}
    (hd : ∀ i, (p i).totalDegree ≤ d) (α : ExpTuple n D) :
    (∏ i : Fin n, p i ^ (α.1 i).val).totalDegree ≤ d * D := by
  calc (∏ i : Fin n, p i ^ (α.1 i).val).totalDegree
      ≤ ∑ i : Fin n, (p i ^ (α.1 i).val).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i : Fin n, (α.1 i).val * d := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact le_trans (MvPolynomial.totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hd i))
    _ = (∑ i : Fin n, (α.1 i).val) * d := (Finset.sum_mul _ _ _).symm
    _ ≤ D * d := Nat.mul_le_mul_right d α.2
    _ = d * D := mul_comm D d

lemma monomialMatrix_mulVec_eq_zero_iff {F : Type*} [Field F] {m : ℕ}
    (p : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F)
    (v : ExpTuple (m + 1) (relationDegBound p) → F) :
    (monomialMatrix p).mulVec v = 0 ↔
      ∑ α : ExpTuple (m + 1) (relationDegBound p),
        v α • (∏ i : Fin (m + 1), p i ^ (α.1 i).val) = 0 := by
  let d := degBound p
  let D := relationDegBound p
  have hd : ∀ i, (p i).totalDegree ≤ d := fun i =>
    le_trans (Finset.le_sup (f := fun j => (p j).totalDegree) (Finset.mem_univ i))
      (le_max_right _ _)
  let S : MvPolynomial (Fin (m + 1)) F :=
    ∑ α : ExpTuple (m + 1) D, v α • (∏ i : Fin (m + 1), p i ^ (α.1 i).val)
  have hSdeg : S.totalDegree ≤ d * D := by
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun α _ => ?_)
    exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (totalDegree_prod_pow_le hd α)
  have hcoeff : ∀ β : ExpTuple (m + 1) (d * D),
      (monomialMatrix p).mulVec v β =
        S.coeff (Finsupp.equivFunOnFinite.symm (fun j => (β.1 j).val)) := by
    intro β
    simp only [Matrix.mulVec, dotProduct, monomialMatrix, S, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun α _ => mul_comm _ _
  constructor
  · intro h0
    change S = 0
    ext s
    rw [MvPolynomial.coeff_zero]
    by_cases hs : ∑ j : Fin (m + 1), s j ≤ d * D
    · let β : ExpTuple (m + 1) (d * D) :=
        ⟨fun j => ⟨s j, Nat.lt_succ_of_le (le_trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hs)⟩, hs⟩
      have hβ : Finsupp.equivFunOnFinite.symm (fun j => (β.1 j).val) = s := by
        ext j; simp [β]
      have h0β : (monomialMatrix p).mulVec v β = 0 := congrFun h0 β
      rw [hcoeff β, hβ] at h0β
      exact h0β
    · apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      have hsum : ∑ j ∈ s.support, s j = ∑ j : Fin (m + 1), s j := by
        rw [← Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)]
        rfl
      rw [hsum]
      omega
  · intro hS0
    change S = 0 at hS0
    ext β
    rw [hcoeff β, hS0, MvPolynomial.coeff_zero, Pi.zero_apply]

lemma eval_poly_eq_sum_expTuple {F : Type*} [Field F] {n D : ℕ}
    (p : Fin n → MvPolynomial (Fin n) F)
    (P : MvPolynomial (Fin n) F) (hdeg : P.totalDegree ≤ D) :
    aeval p P = ∑ α : ExpTuple n D,
      (P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (α.1 i).val))) •
        (∏ i : Fin n, p i ^ (α.1 i).val) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  let emb : ExpTuple n D ↪ (Fin n →₀ ℕ) :=
    ⟨fun α => Finsupp.equivFunOnFinite.symm (fun i => (α.1 i).val), by
      intro α₁ α₂ h
      ext i
      have := congrArg (fun f : Fin n →₀ ℕ => f i) h
      simpa using this⟩
  have hemb : ∀ α : ExpTuple n D,
      emb α = Finsupp.equivFunOnFinite.symm (fun i => (α.1 i).val) := fun _ => rfl
  have hsub : P.support ⊆ Finset.univ.map emb := by
    intro s hs
    rw [Finset.mem_map]
    have hle : ∑ i : Fin n, s i ≤ D := by
      have h1 : s.sum (fun _ e => e) ≤ P.totalDegree :=
        Finset.le_sup (f := fun d : Fin n →₀ ℕ => d.sum (fun _ e => e)) hs
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
      exact le_trans h1 hdeg
    refine ⟨⟨fun i => ⟨s i, Nat.lt_succ_of_le (le_trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hle)⟩, hle⟩,
      Finset.mem_univ _, ?_⟩
    rw [hemb]
    ext i
    simp
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [aeval_monomial, Algebra.smul_def, algebraMap_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hemb]
    simp
  · intro s _ hs
    rw [MvPolynomial.notMem_support_iff.1 hs, map_zero, map_zero]

lemma poly_of_vec_eval {F : Type*} [Field F] {n D : ℕ}
    (v : ExpTuple n D → F) :
    let P : MvPolynomial (Fin n) F :=
      ∑ α : ExpTuple n D,
        monomial (Finsupp.equivFunOnFinite.symm (fun i => (α.1 i).val)) (v α)
    P.totalDegree ≤ D ∧
    (∀ α : ExpTuple n D, P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (α.1 i).val)) = v α) ∧
    (∀ p : Fin n → MvPolynomial (Fin n) F,
      aeval p P = ∑ α : ExpTuple n D, v α • ∏ i : Fin n, p i ^ (α.1 i).val) := by
  intro P
  have hcoeff : ∀ α : ExpTuple n D,
      P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (α.1 i).val)) = v α := by
    intro α
    dsimp only [P]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      rw [coeff_monomial, if_neg]
      intro h
      apply hβα
      ext i
      have := congrArg (fun f : Fin n →₀ ℕ => f i) h
      simpa using this
    · intro h; exact (h (Finset.mem_univ α)).elim
  have hdeg : P.totalDegree ≤ D := by
    dsimp only [P]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun α _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simpa using α.2
  refine ⟨hdeg, hcoeff, fun p => ?_⟩
  rw [eval_poly_eq_sum_expTuple p P hdeg]
  refine Finset.sum_congr rfl fun α _ => by rw [hcoeff α]

-- Section 5: Effective Perron-type degree bound via RatFunc F and Gauss lemma

lemma exists_nonzero_annihilator_le_bound_ratFunc {E : Type*} [Field E] {m d : ℕ}
    (hd : 1 ≤ d) (p' : Fin (m + 1) → MvPolynomial (Fin m) E)
    (hdeg : ∀ i, (p' i).totalDegree ≤ d) :
    ∃ Q : MvPolynomial (Fin (m + 1)) E,
      Q ≠ 0 ∧ Q.totalDegree ≤ (m + 1) * d ^ m ∧ aeval p' Q = 0 := by
  set D := (m + 1) * d ^ m
  let M : Matrix (ExpTuple m (d * D)) (ExpTuple (m + 1) D) E :=
    fun β α => (∏ i : Fin (m + 1), p' i ^ (α.1 i).val).coeff
      (Finsupp.equivFunOnFinite.symm (fun j => (β.1 j).val))
  have hlt : Module.finrank E (ExpTuple m (d * D) → E) <
      Module.finrank E (ExpTuple (m + 1) D → E) := by
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, card_expTuple]
    exact binomial_strict_lt hd
  have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.1 hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    exact not_lt_of_ge hle hlt
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let Q : MvPolynomial (Fin (m + 1)) E :=
    ∑ α : ExpTuple (m + 1) D,
      monomial (Finsupp.equivFunOnFinite.symm (fun i => (α.1 i).val)) (v α)
  have hQdeg : Q.totalDegree ≤ D := by
    dsimp only [Q]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun α _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simpa using α.2
  have hQcoeff : ∀ α : ExpTuple (m + 1) D,
      Q.coeff (Finsupp.equivFunOnFinite.symm (fun i => (α.1 i).val)) = v α := by
    intro α
    dsimp only [Q]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      rw [coeff_monomial, if_neg]
      intro h
      apply hβα
      ext i
      have := congrArg (fun f : Fin (m + 1) →₀ ℕ => f i) h
      simpa using this
    · intro h; exact (h (Finset.mem_univ α)).elim
  have hQ0 : Q ≠ 0 := by
    intro h0
    apply hv0
    ext α
    have := hQcoeff α
    rw [h0, MvPolynomial.coeff_zero] at this
    exact this.symm
  have hQeval : aeval p' Q = 0 := by
    have hS : aeval p' Q =
        ∑ α : ExpTuple (m + 1) D, v α • ∏ i : Fin (m + 1), p' i ^ (α.1 i).val := by
      dsimp only [Q]
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [aeval_monomial, Algebra.smul_def, algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      refine Finset.prod_congr rfl fun i _ => by simp
    rw [hS]
    have hSdeg : (∑ α : ExpTuple (m + 1) D,
        v α • ∏ i : Fin (m + 1), p' i ^ (α.1 i).val).totalDegree ≤ d * D := by
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun α _ => ?_)
      refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
      calc (∏ i : Fin (m + 1), p' i ^ (α.1 i).val).totalDegree
          ≤ ∑ i : Fin (m + 1), (p' i ^ (α.1 i).val).totalDegree :=
            MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ i : Fin (m + 1), (α.1 i).val * d :=
            Finset.sum_le_sum fun i _ =>
              le_trans (MvPolynomial.totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hdeg i))
        _ = (∑ i : Fin (m + 1), (α.1 i).val) * d := (Finset.sum_mul _ _ _).symm
        _ ≤ D * d := Nat.mul_le_mul_right d α.2
        _ = d * D := mul_comm D d
    ext s
    rw [MvPolynomial.coeff_zero]
    by_cases hs : ∑ j : Fin m, s j ≤ d * D
    · let β : ExpTuple m (d * D) :=
        ⟨fun j => ⟨s j, Nat.lt_succ_of_le (le_trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hs)⟩, hs⟩
      have hβ : Finsupp.equivFunOnFinite.symm (fun j => (β.1 j).val) = s := by
        ext j; simp [β]
      have hmv : M.mulVec v β = 0 := congrFun hv_mem β
      simp only [Matrix.mulVec, dotProduct, M] at hmv
      rw [MvPolynomial.coeff_sum]
      simpa [hβ, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm] using hmv
    · apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      have hsum : ∑ j ∈ s.support, s j = ∑ j : Fin m, s j := by
        rw [← Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)]
        rfl
      rw [hsum]
      omega
  exact ⟨Q, hQ0, hQdeg, hQeval⟩

lemma totalDegree_map_le' {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : Type*}
    (f : R →+* S) (p : MvPolynomial σ R) : (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le fun d hd => ?_
  have hd' : d ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    intro h0
    apply hd
    rw [MvPolynomial.coeff_map, h0, map_zero]
  exact Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) hd'

lemma totalDegree_map_of_injective' {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : Type*}
    (f : R →+* S) (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree = p.totalDegree := by
  simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective p hf]

lemma irreducible_map_ratFunc {F : Type*} [Field F] {n : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : Irreducible P) :
    Irreducible (MvPolynomial.map (algebraMap F (RatFunc F)) P) := by
  have hPprime : Prime P := (UniqueFactorizationMonoid.irreducible_iff_prime).1 hP
  let e : MvPolynomial (Fin n) (Polynomial F) ≃+* Polynomial (MvPolynomial (Fin n) F) :=
    ((MvPolynomial.optionEquivRight F (Fin n)).symm.trans
      (MvPolynomial.optionEquivLeft F (Fin n))).toRingEquiv
  have hC : e (MvPolynomial.map Polynomial.C P) = Polynomial.C P := by
    have h1 : ∀ Q : MvPolynomial (Fin n) F,
        (MvPolynomial.optionEquivRight F (Fin n)).symm (MvPolynomial.map Polynomial.C Q) =
          MvPolynomial.rename Option.some Q := by
      intro Q
      apply (MvPolynomial.optionEquivRight F (Fin n)).injective
      rw [AlgEquiv.apply_symm_apply]
      induction Q using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a k ha => rw [map_mul, map_mul, map_mul, ha, map_X, rename_X, optionEquivRight_X_some]
    have h2 : ∀ Q : MvPolynomial (Fin n) F,
        MvPolynomial.optionEquivLeft F (Fin n) (MvPolynomial.rename Option.some Q) =
          Polynomial.C Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a k ha =>
        rw [map_mul, map_mul, map_mul, ha, rename_X]
        simp
    change MvPolynomial.optionEquivLeft F (Fin n)
      ((MvPolynomial.optionEquivRight F (Fin n)).symm (MvPolynomial.map Polynomial.C P)) =
      Polynomial.C P
    rw [h1 P, h2 P]
  have hPpoly_prime : Prime (MvPolynomial.map Polynomial.C P) := by
    have hCp : Prime (Polynomial.C P) := Polynomial.prime_C_iff.2 hPprime
    rw [← hC] at hCp
    exact (MulEquiv.prime_iff e.toMulEquiv).1 hCp
  let φ : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  have hφ : Function.Injective φ := RatFunc.algebraMap_injective F
  have hcomp : MvPolynomial.map (algebraMap F (RatFunc F)) P =
      MvPolynomial.map φ (MvPolynomial.map Polynomial.C P) := by
    rw [MvPolynomial.map_map]
    congr 1
  rw [hcomp]
  set P₀ := MvPolynomial.map Polynomial.C P
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg0 : (MvPolynomial.map φ P₀).totalDegree = 0 := by
      rcases MvPolynomial.isUnit_iff.1 hu with ⟨_, hnil⟩
      rw [MvPolynomial.totalDegree]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs => ?_)
      by_cases hs0 : s = 0
      · subst hs0; simp
      · exfalso
        exact MvPolynomial.mem_support_iff.1 hs (isNilpotent_iff_eq_zero.1 (hnil s hs0))
    have hPdeg0 : P.totalDegree = 0 := by
      rw [← hcomp, totalDegree_map_of_injective' _ (algebraMap F (RatFunc F)).injective] at hdeg0
      exact hdeg0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hPdeg0
    have hc0 : P.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hPdeg0
      exact hP.ne_zero hPdeg0
    apply hP.not_isUnit
    rw [hPdeg0]
    exact (IsUnit.mk0 (P.coeff 0) hc0).map MvPolynomial.C
  · intro A B hAB
    classical
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finset
      (M := nonZeroDivisors (Polynomial F)) (R := Polynomial F) (S := RatFunc F)
      (A.support.image A.coeff ∪ B.support.image B.coeff)
    have hAint : ∀ d ∈ A.support, ∃ r : Polynomial F, φ r = φ s.1 * A.coeff d := by
      intro d hd
      have hmem : A.coeff d ∈ A.support.image A.coeff ∪ B.support.image B.coeff :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)
      rcases hs (A.coeff d) hmem with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      simpa [Algebra.smul_def, φ] using hr
    have hBint : ∀ d ∈ B.support, ∃ r : Polynomial F, φ r = φ s.1 * B.coeff d := by
      intro d hd
      have hmem : B.coeff d ∈ A.support.image A.coeff ∪ B.support.image B.coeff :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)
      rcases hs (B.coeff d) hmem with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      simpa [Algebra.smul_def, φ] using hr
    let A' : MvPolynomial (Fin n) (Polynomial F) :=
      ∑ d ∈ A.support, monomial d (if h : d ∈ A.support then Classical.choose (hAint d h) else 0)
    let B' : MvPolynomial (Fin n) (Polynomial F) :=
      ∑ d ∈ B.support, monomial d (if h : d ∈ B.support then Classical.choose (hBint d h) else 0)
    have hA' : MvPolynomial.map φ A' = MvPolynomial.C (φ s.1) * A := by
      dsimp only [A']
      rw [map_sum]
      conv_rhs => rw [A.as_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [MvPolynomial.map_monomial, dif_pos hd, Classical.choose_spec (hAint d hd),
        C_mul_monomial]
    have hB' : MvPolynomial.map φ B' = MvPolynomial.C (φ s.1) * B := by
      dsimp only [B']
      rw [map_sum]
      conv_rhs => rw [B.as_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [MvPolynomial.map_monomial, dif_pos hd, Classical.choose_spec (hBint d hd),
        C_mul_monomial]
    have hmul' : MvPolynomial.C (s.1 * s.1) * P₀ = A' * B' := by
      apply MvPolynomial.map_injective φ hφ
      simp only [map_mul, hA', hB', MvPolynomial.map_C, hAB]
      ring
    have hdvd : P₀ ∣ A' * B' := ⟨MvPolynomial.C (s.1 * s.1), by rw [← hmul', mul_comm]⟩
    have hsne : φ s.1 ≠ 0 := by
      intro h0
      have hs0 : s.1 = 0 := hφ (by simpa using h0)
      exact nonZeroDivisors.ne_zero s.2 hs0
    rcases hPpoly_prime.dvd_or_dvd hdvd with ⟨C', hC'⟩ | ⟨C', hC'⟩
    · right
      have hA_dvd : MvPolynomial.map φ P₀ ∣ A := by
        refine ⟨MvPolynomial.C (φ s.1)⁻¹ * MvPolynomial.map φ C', ?_⟩
        have h1 : MvPolynomial.C (φ s.1) * A = MvPolynomial.map φ P₀ * MvPolynomial.map φ C' := by
          rw [← hA', hC', map_mul]
        calc A = MvPolynomial.C (φ s.1)⁻¹ * (MvPolynomial.C (φ s.1) * A) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsne, map_one, one_mul]
          _ = MvPolynomial.C (φ s.1)⁻¹ * (MvPolynomial.map φ P₀ * MvPolynomial.map φ C') := by
              rw [h1]
          _ = MvPolynomial.map φ P₀ * (MvPolynomial.C (φ s.1)⁻¹ * MvPolynomial.map φ C') := by
              ring
      rcases hA_dvd with ⟨D', hD'⟩
      have h1 : MvPolynomial.map φ P₀ * (D' * B) = MvPolynomial.map φ P₀ * 1 := by
        rw [← mul_assoc, ← hD', ← hAB, mul_one]
      have hP0ne : MvPolynomial.map φ P₀ ≠ 0 := by
        rw [← hcomp]
        intro h0
        exact hP.ne_zero (MvPolynomial.map_injective _ (algebraMap F (RatFunc F)).injective
          (by simpa using h0))
      have hDB : D' * B = 1 := mul_left_cancel₀ hP0ne h1
      exact IsUnit.of_mul_eq_one_right D' hDB
    · left
      have hB_dvd : MvPolynomial.map φ P₀ ∣ B := by
        refine ⟨MvPolynomial.C (φ s.1)⁻¹ * MvPolynomial.map φ C', ?_⟩
        have h1 : MvPolynomial.C (φ s.1) * B = MvPolynomial.map φ P₀ * MvPolynomial.map φ C' := by
          rw [← hB', hC', map_mul]
        calc B = MvPolynomial.C (φ s.1)⁻¹ * (MvPolynomial.C (φ s.1) * B) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsne, map_one, one_mul]
          _ = MvPolynomial.C (φ s.1)⁻¹ * (MvPolynomial.map φ P₀ * MvPolynomial.map φ C') := by
              rw [h1]
          _ = MvPolynomial.map φ P₀ * (MvPolynomial.C (φ s.1)⁻¹ * MvPolynomial.map φ C') := by
              ring
      rcases hB_dvd with ⟨D', hD'⟩
      have h1 : MvPolynomial.map φ P₀ * (A * D') = MvPolynomial.map φ P₀ * 1 := by
        calc MvPolynomial.map φ P₀ * (A * D') = A * (MvPolynomial.map φ P₀ * D') := by ring
          _ = A * B := by rw [← hD']
          _ = MvPolynomial.map φ P₀ * 1 := by rw [← hAB, mul_one]
      have hP0ne : MvPolynomial.map φ P₀ ≠ 0 := by
        rw [← hcomp]
        intro h0
        exact hP.ne_zero (MvPolynomial.map_injective _ (algebraMap F (RatFunc F)).injective
          (by simpa using h0))
      have hAD : A * D' = 1 := mul_left_cancel₀ hP0ne h1
      exact IsUnit.of_mul_eq_one D' hAD

noncomputable def ratFuncEmbed (F : Type) [Field F] {m : ℕ} (k : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) F →+* MvPolynomial (Fin m) (RatFunc F) :=
  let ek : Option (Fin m) ≃ Fin (m + 1) :=
    (snocEquivOption m).trans (Equiv.swap (Fin.last m) k)
  let e1 : MvPolynomial (Fin (m + 1)) F ≃ₐ[F] MvPolynomial (Option (Fin m)) F :=
    MvPolynomial.renameEquiv F ek.symm
  let e2 : MvPolynomial (Option (Fin m)) F ≃ₐ[F] MvPolynomial (Fin m) (Polynomial F) :=
    MvPolynomial.optionEquivRight F (Fin m)
  let φ : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  (MvPolynomial.map φ).comp (e2.toRingHom.comp e1.toRingHom)

lemma ratFuncEmbed_C {F : Type} [Field F] {m : ℕ} (k : Fin (m + 1)) (c : F) :
    ratFuncEmbed F k (MvPolynomial.C c) = MvPolynomial.C (algebraMap F (RatFunc F) c) := by
  simp [ratFuncEmbed, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

lemma ratFuncEmbed_X_self {F : Type} [Field F] {m : ℕ} (k : Fin (m + 1)) :
    ratFuncEmbed F k (X k) = MvPolynomial.C RatFunc.X := by
  let ek : Option (Fin m) ≃ Fin (m + 1) :=
    (snocEquivOption m).trans (Equiv.swap (Fin.last m) k)
  have hek_none : ek none = k := by simp [ek, snocEquivOption]
  change MvPolynomial.map (algebraMap (Polynomial F) (RatFunc F))
    (MvPolynomial.optionEquivRight F (Fin m) (MvPolynomial.renameEquiv F ek.symm (X k))) =
    MvPolynomial.C RatFunc.X
  have h1 : MvPolynomial.renameEquiv F ek.symm (X k : MvPolynomial (Fin (m + 1)) F) = X none := by
    simp [← hek_none]
  rw [h1]
  simp [RatFunc.algebraMap_X]

lemma ratFuncEmbed_injective {F : Type} [Field F] {m : ℕ} (k : Fin (m + 1)) :
    Function.Injective (ratFuncEmbed F k) := by
  let ek : Option (Fin m) ≃ Fin (m + 1) :=
    (snocEquivOption m).trans (Equiv.swap (Fin.last m) k)
  exact (MvPolynomial.map_injective _ (RatFunc.algebraMap_injective F)).comp
    ((MvPolynomial.optionEquivRight F (Fin m)).injective.comp
      (MvPolynomial.renameEquiv F ek.symm).injective)

lemma ratFuncEmbed_totalDegree_le {F : Type} [Field F] {m : ℕ} (k : Fin (m + 1))
    (q : MvPolynomial (Fin (m + 1)) F) :
    (ratFuncEmbed F k q).totalDegree ≤ q.totalDegree := by
  let ek : Option (Fin m) ≃ Fin (m + 1) :=
    (snocEquivOption m).trans (Equiv.swap (Fin.last m) k)
  let e1 : MvPolynomial (Fin (m + 1)) F ≃ₐ[F] MvPolynomial (Option (Fin m)) F :=
    MvPolynomial.renameEquiv F ek.symm
  let e2 : MvPolynomial (Option (Fin m)) F ≃ₐ[F] MvPolynomial (Fin m) (Polynomial F) :=
    MvPolynomial.optionEquivRight F (Fin m)
  let φ : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  have h1 : (e1 q).totalDegree ≤ q.totalDegree := by
    simpa [e1] using MvPolynomial.totalDegree_rename_le ek.symm q
  have h2 : (e2 (e1 q)).totalDegree ≤ (e1 q).totalDegree := by
    have hsub : ∀ r : MvPolynomial (Option (Fin m)) F, (e2 r).totalDegree ≤ r.totalDegree := by
      intro r
      conv_lhs => rw [r.as_sum]
      rw [map_sum]
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun s hs => ?_)
      have hmon : e2 (monomial s (r.coeff s)) =
          monomial (s.comapDomain some (Function.Injective.injOn (Option.some_injective _)))
            (Polynomial.C (r.coeff s) * Polynomial.X ^ s none) := by
        rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
        have hC' : e2 (MvPolynomial.C (r.coeff s)) =
            MvPolynomial.C (Polynomial.C (r.coeff s)) := by simp [e2]
        rw [hC', Fintype.prod_option]
        have hnone : e2 (X none) = MvPolynomial.C Polynomial.X := by simp [e2]
        have hsome : ∀ j : Fin m, e2 (X (some j)) = X j := fun j => by simp [e2]
        rw [map_pow, hnone, ← map_pow, ← mul_assoc, ← map_mul, monomial_eq]
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        refine Finset.prod_congr rfl fun j _ => by rw [map_pow, hsome]; simp
      rw [hmon]
      refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
      have hle : (s.comapDomain some (Function.Injective.injOn (Option.some_injective _))).sum
          (fun _ e => e) ≤ s.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
          Fintype.sum_option]
        simp
      exact le_trans hle (Finset.le_sup (f := fun d : Option (Fin m) →₀ ℕ =>
        d.sum (fun _ e => e)) hs)
    exact hsub (e1 q)
  have h3 : (MvPolynomial.map φ (e2 (e1 q))).totalDegree ≤ (e2 (e1 q)).totalDegree :=
    totalDegree_map_le' _ _
  exact le_trans h3 (le_trans h2 h1)

lemma ratFuncEmbed_algIndep {F : Type} [Field F] {m : ℕ}
    (f : Fin m → MvPolynomial (Fin (m + 1)) F) (k : Fin (m + 1))
    (hk : AlgebraicIndependent F (Fin.snoc f (X k))) :
    AlgebraicIndependent (RatFunc F) (fun i : Fin m => ratFuncEmbed F k (f i)) := by
  let e2 : MvPolynomial (Option (Fin m)) F ≃ₐ[F] MvPolynomial (Fin m) (Polynomial F) :=
    MvPolynomial.optionEquivRight F (Fin m)
  let φ : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  let ι := ratFuncEmbed F k
  rw [algebraicIndependent_iff_injective_aeval]
  intro R₁ R₂ hR
  suffices hker : ∀ R : MvPolynomial (Fin m) (RatFunc F),
      aeval (fun i => ι (f i)) R = 0 → R = 0 by
    have h0 : aeval (fun i => ι (f i)) (R₁ - R₂) = 0 := by rw [map_sub, hR, sub_self]
    exact sub_eq_zero.1 (hker (R₁ - R₂) h0)
  intro R hR0
  classical
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finset
    (M := nonZeroDivisors (Polynomial F)) (R := Polynomial F) (S := RatFunc F)
    (R.support.image R.coeff)
  have hRint : ∀ u ∈ R.support, ∃ r : Polynomial F, φ r = φ s.1 * R.coeff u := by
    intro u hu
    rcases hs (R.coeff u) (Finset.mem_image_of_mem _ hu) with ⟨r, hr⟩
    exact ⟨r, by simpa [Algebra.smul_def, φ] using hr⟩
  let R' : MvPolynomial (Fin m) (Polynomial F) :=
    ∑ u ∈ R.support, monomial u (if h : u ∈ R.support then Classical.choose (hRint u h) else 0)
  have hR'map : MvPolynomial.map φ R' = MvPolynomial.C (φ s.1) * R := by
    dsimp only [R']
    rw [map_sum]
    conv_rhs => rw [R.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [MvPolynomial.map_monomial, dif_pos hu, Classical.choose_spec (hRint u hu),
      C_mul_monomial]
  let R'' : MvPolynomial (Option (Fin m)) F := e2.symm R'
  have hR''eval : aeval (fun o : Option (Fin m) => o.elim (X k) f) R'' = 0 := by
    apply ratFuncEmbed_injective k
    change ι (aeval (fun o : Option (Fin m) => o.elim (X k) f) R'') = ι 0
    rw [map_zero]
    have hcomm : ∀ T : MvPolynomial (Option (Fin m)) F,
        ι (aeval (fun o : Option (Fin m) => o.elim (X k) f) T) =
          aeval (fun i => ι (f i)) (MvPolynomial.map φ (e2 T)) := by
      intro T
      induction T using MvPolynomial.induction_on with
      | C c =>
        simp only [aeval_C, algebraMap_eq, ι, ratFuncEmbed_C]
        have : e2 (MvPolynomial.C c) = MvPolynomial.C (Polynomial.C c) := by simp [e2]
        rw [this, MvPolynomial.map_C, aeval_C, algebraMap_eq]
        simp [φ, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
      | mul_X a o ha =>
        cases o with
        | none =>
          have hXk : ι (X k) = MvPolynomial.C RatFunc.X := ratFuncEmbed_X_self k
          have he2n : e2 (X none) = MvPolynomial.C Polynomial.X := by simp [e2]
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, ha, aeval_X, Option.elim_none,
            hXk, he2n, MvPolynomial.map_C, aeval_C, algebraMap_eq]
          simp [φ, RatFunc.algebraMap_X]
        | some i =>
          have he2s : e2 (X (some i)) = X i := by simp [e2]
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, ha, aeval_X, Option.elim_some,
            he2s, map_X, aeval_X]
    rw [hcomm R'']
    simp only [R'', AlgEquiv.apply_symm_apply, hR'map, map_mul, aeval_C, hR0, mul_zero]
  have hR''0 : R'' = 0 := by
    have hkopt : AlgebraicIndependent F (fun o : Option (Fin m) => o.elim (X k) f) :=
      (algIndep_snoc_iff_option f (X k)).1 hk
    rw [algebraicIndependent_iff_injective_aeval] at hkopt
    exact hkopt (by simpa using hR''eval)
  have hR'0 : R' = 0 := by
    have := congrArg e2 hR''0
    simpa [R''] using this
  rw [hR'0, map_zero] at hR'map
  have hsne : MvPolynomial.C (φ s.1) ≠ (0 : MvPolynomial (Fin m) (RatFunc F)) := by
    intro h0
    have h1 : φ s.1 = 0 := MvPolynomial.C_injective (Fin m) (RatFunc F) (by simpa using h0)
    have h2 : s.1 = 0 := RatFunc.algebraMap_injective F (by rw [map_zero]; exact h1)
    exact nonZeroDivisors.ne_zero s.2 h2
  exact (mul_eq_zero.1 hR'map.symm).resolve_left hsne

lemma dvd_of_irreducible_eval₂_zero_field {K : Type*} [Field K]
    (ψ : K →+* K) (b : K) {g1 g2 : Polynomial K}
    (hg1_irr : Irreducible g1)
    (hg1_root : Polynomial.eval₂ ψ b g1 = 0)
    (hg2_root : Polynomial.eval₂ ψ b g2 = 0) :
    g1 ∣ g2 := by
  let I : Ideal (Polynomial K) := RingHom.ker (Polynomial.eval₂RingHom ψ b)
  let d : Polynomial K := Submodule.IsPrincipal.generator I
  have hd_mem : d ∈ I := Submodule.IsPrincipal.generator_mem I
  have hd_dvd_g1 : d ∣ g1 := (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 hg1_root
  have hd_dvd_g2 : d ∣ g2 := (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 hg2_root
  rcases hd_dvd_g1 with ⟨u, hu⟩
  rcases hg1_irr.isUnit_or_isUnit hu with hd_unit | hu_unit
  · exfalso
    have h1 : IsUnit (Polynomial.eval₂ ψ b d) :=
      hd_unit.map (Polynomial.eval₂RingHom ψ b)
    have hd0 : Polynomial.eval₂ ψ b d = 0 := hd_mem
    rw [hd0] at h1
    exact not_isUnit_zero h1
  · rcases hu_unit with ⟨u', rfl⟩
    have hg1_dvd : g1 ∣ d := by
      refine ⟨(u'⁻¹ : (Polynomial K)ˣ).1, ?_⟩
      rw [hu, mul_assoc, Units.mul_inv, mul_one]
    exact dvd_trans hg1_dvd hd_dvd_g2

lemma dvd_of_irreducible_eval₂_zero_ufd {R K : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    (φ : R →+* R) (hφ : Function.Injective φ) (a : R)
    {p q : Polynomial R} (hp_irr : Irreducible p) (hp_deg : p.natDegree ≠ 0)
    (hp_eval : Polynomial.eval₂ φ a p = 0) (hq_eval : Polynomial.eval₂ φ a q = 0) :
    p ∣ q := by
  have hp_prim : p.IsPrimitive := hp_irr.isPrimitive hp_deg
  have hp_irr_K : Irreducible (p.map (algebraMap R K)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hp_prim).1 hp_irr
  have hψ_inj : Function.Injective ((algebraMap R K).comp φ) :=
    (IsFractionRing.injective R K).comp hφ
  let ψ : K →+* K := IsFractionRing.lift hψ_inj
  have hψ_comp : ψ.comp (algebraMap R K) = (algebraMap R K).comp φ :=
    RingHom.ext fun x => IsFractionRing.lift_algebraMap hψ_inj x
  have hψ_eval : ∀ r : Polynomial R,
      Polynomial.eval₂ ψ (algebraMap R K a) (r.map (algebraMap R K)) =
        algebraMap R K (Polynomial.eval₂ φ a r) := by
    intro r
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, hψ_comp]
  have hp_root : Polynomial.eval₂ ψ (algebraMap R K a) (p.map (algebraMap R K)) = 0 := by
    rw [hψ_eval, hp_eval, map_zero]
  have hq_root : Polynomial.eval₂ ψ (algebraMap R K a) (q.map (algebraMap R K)) = 0 := by
    rw [hψ_eval, hq_eval, map_zero]
  have hdvd_K : p.map (algebraMap R K) ∣ q.map (algebraMap R K) :=
    dvd_of_irreducible_eval₂_zero_field ψ (algebraMap R K a) hp_irr_K hp_root hq_root
  exact Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map hp_prim hdvd_K

lemma dvd_of_irreducible_eval_zero_ratFunc {E : Type} [Field E] {m : ℕ}
    (f' : Fin m → MvPolynomial (Fin m) E) (a' : MvPolynomial (Fin m) E)
    (hf' : AlgebraicIndependent E f')
    {P Q : MvPolynomial (Fin (m + 1)) E}
    (hPirr : Irreducible P)
    (hPeval : aeval (Fin.snoc f' a') P = 0)
    (hQeval : aeval (Fin.snoc f' a') Q = 0) :
    P ∣ Q := by
  let p' : Fin (m + 1) → MvPolynomial (Fin m) E := Fin.snoc f' a'
  let eY : MvPolynomial (Fin (m + 1)) E ≃ₐ[E] Polynomial (MvPolynomial (Fin m) E) :=
    (MvPolynomial.renameEquiv E (snocEquivOption m).symm).trans
      (MvPolynomial.optionEquivLeft E (Fin m))
  have heY_eval : ∀ T : MvPolynomial (Fin (m + 1)) E,
      aeval p' T = Polynomial.eval₂ (aeval f').toRingHom a' (eY T) := by
    intro T
    induction T using MvPolynomial.induction_on with
    | C c =>
      have h1 : eY (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by simp [eY]
      rw [h1, Polynomial.eval₂_C]
      simp
    | add x y hx hy => rw [map_add, map_add, Polynomial.eval₂_add, hx, hy]
    | mul_X x j hx =>
      rw [map_mul, map_mul, Polynomial.eval₂_mul, hx]
      congr 1
      refine Fin.lastCases ?_ ?_ j
      · have h1 : eY (X (Fin.last m)) = Polynomial.X := by simp [eY, snocEquivOption]
        rw [h1, Polynomial.eval₂_X]
        simp [p']
      · intro i
        have h1 : eY (X i.castSucc) = Polynomial.C (X i) := by simp [eY, snocEquivOption]
        rw [h1, Polynomial.eval₂_C]
        simp [p']
  have hP_deg_pos : (eY P).natDegree ≠ 0 := by
    intro h0
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hcoeff0 : (eY P).coeff 0 ≠ 0 := by
      intro hc
      rw [hc, map_zero] at hconst
      exact hPirr.ne_zero (eY.injective (by simpa using hconst))
    have hev := heY_eval P
    rw [hPeval, hconst, Polynomial.eval₂_C] at hev
    rw [algebraicIndependent_iff_injective_aeval] at hf'
    exact hcoeff0 (hf' (by simpa using hev.symm))
  have hP_irr_poly : Irreducible (eY P) :=
    (MulEquiv.irreducible_iff eY.toRingEquiv.toMulEquiv).2 hPirr
  have hinj_f : Function.Injective ((aeval f' :
      MvPolynomial (Fin m) E →ₐ[E] MvPolynomial (Fin m) E).toRingHom) :=
    algebraicIndependent_iff_injective_aeval.1 hf'
  have hdvd_RE : eY P ∣ eY Q :=
    dvd_of_irreducible_eval₂_zero_ufd (K := FractionRing (MvPolynomial (Fin m) E))
      (aeval f').toRingHom hinj_f a' hP_irr_poly hP_deg_pos
      (by rw [← heY_eval, hPeval]) (by rw [← heY_eval, hQeval])
  rcases hdvd_RE with ⟨H, hH⟩
  refine ⟨eY.symm H, ?_⟩
  apply eY.injective
  rw [map_mul, AlgEquiv.apply_symm_apply, hH]

lemma exists_bounded_annihilator_of_dep {F : Type} [Field F] {m : ℕ}
    (f : Fin m → MvPolynomial (Fin (m + 1)) F)
    (a : MvPolynomial (Fin (m + 1)) F)
    (hf : AlgebraicIndependent F f)
    (hdep : ¬ AlgebraicIndependent F (Fin.snoc f a)) :
    ∃ P : MvPolynomial (Fin (m + 1)) F,
      P ≠ 0 ∧ P.totalDegree ≤ relationDegBound (Fin.snoc f a) ∧
      aeval (Fin.snoc f a) P = 0 := by
  set p : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F := Fin.snoc f a
  set d := degBound p
  have hd1 : 1 ≤ d := le_max_left _ _
  have hdeg : ∀ i, (p i).totalDegree ≤ d := fun i =>
    le_trans (Finset.le_sup (f := fun j => (p j).totalDegree) (Finset.mem_univ i))
      (le_max_right _ _)
  obtain ⟨k, hk⟩ := exists_var_snoc_algIndep f hf
  let ι := ratFuncEmbed F k
  have hιf_indep : AlgebraicIndependent (RatFunc F) (fun i : Fin m => ι (f i)) :=
    ratFuncEmbed_algIndep f k hk
  have hp_eq : (fun i => ι (p i)) = Fin.snoc (fun i : Fin m => ι (f i)) (ι a) := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp [p]
  obtain ⟨Q, hQ0, hQdeg, hQeval⟩ :=
    exists_nonzero_annihilator_le_bound_ratFunc hd1 (fun i => ι (p i))
      (fun i => le_trans (ratFuncEmbed_totalDegree_le k (p i)) (hdeg i))
  have hexR0 : ∃ R₀ : MvPolynomial (Fin (m + 1)) F, R₀ ≠ 0 ∧ aeval p R₀ = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hdep
    by_contra hno
    push Not at hno
    apply hdep
    intro x y hxy
    by_contra hne
    exact hno (x - y) (sub_ne_zero.2 hne) (by rw [map_sub, hxy, sub_self])
  obtain ⟨R₀, hR₀0, hR₀eval⟩ := hexR0
  obtain ⟨facs, hfacs_irr, hfacs_assoc⟩ := WfDvdMonoid.exists_factors R₀ hR₀0
  have hfacs_eval : aeval p facs.prod = 0 := by
    rcases hfacs_assoc with ⟨u, hu⟩
    have h1 : aeval p facs.prod * aeval p u.1 = 0 := by
      rw [← map_mul, hu, hR₀eval]
    have hu_unit : IsUnit (aeval p u.1) := u.isUnit.map (aeval p)
    exact (mul_eq_zero.1 h1).resolve_right hu_unit.ne_zero
  have hexP₀ : ∃ P₀ ∈ facs, aeval p P₀ = 0 := by
    clear hR₀0 hR₀eval hfacs_irr hfacs_assoc
    induction facs using Multiset.induction_on with
    | empty => simp at hfacs_eval
    | cons b s ih =>
      rw [Multiset.prod_cons, map_mul] at hfacs_eval
      rcases mul_eq_zero.1 hfacs_eval with hb | hs
      · exact ⟨b, Multiset.mem_cons_self b s, hb⟩
      · obtain ⟨P₀, hmem, hev⟩ := ih hs
        exact ⟨P₀, Multiset.mem_cons_of_mem hmem, hev⟩
  obtain ⟨P₀, hP₀mem, hP₀eval⟩ := hexP₀
  have hP₀irr : Irreducible P₀ := hfacs_irr P₀ hP₀mem
  let P₀E : MvPolynomial (Fin (m + 1)) (RatFunc F) :=
    MvPolynomial.map (algebraMap F (RatFunc F)) P₀
  have hP₀E_irr : Irreducible P₀E := irreducible_map_ratFunc hP₀irr
  have hP₀E_eval : aeval (fun i => ι (p i)) P₀E = 0 := by
    have hcomm : ∀ T : MvPolynomial (Fin (m + 1)) F,
        aeval (fun i => ι (p i)) (MvPolynomial.map (algebraMap F (RatFunc F)) T) =
          ι (aeval p T) := by
      intro T
      induction T using MvPolynomial.induction_on with
      | C c => simp [ι, ratFuncEmbed_C]
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      | mul_X x i hx => rw [map_mul, map_mul, map_mul, map_mul, hx, map_X, aeval_X, aeval_X]
    rw [hcomm, hP₀eval, map_zero]
  rw [hp_eq] at hP₀E_eval hQeval
  have hdvd_E : P₀E ∣ Q :=
    dvd_of_irreducible_eval_zero_ratFunc (fun i => ι (f i)) (ι a) hιf_indep hP₀E_irr
      hP₀E_eval hQeval
  rcases hdvd_E with ⟨H, hH⟩
  have hP₀E_ne : P₀E ≠ 0 := hP₀E_irr.ne_zero
  have hH_ne : H ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hH
    exact hQ0 hH
  have hdeg_P₀E : P₀E.totalDegree ≤ relationDegBound p := by
    have hadd := MvPolynomial.totalDegree_mul_of_isDomain hP₀E_ne hH_ne
    rw [← hH] at hadd
    change P₀E.totalDegree ≤ (m + 1) * d ^ m
    omega
  have hdeg_P₀ : P₀.totalDegree ≤ relationDegBound p := by
    have heq := totalDegree_map_of_injective' (algebraMap F (RatFunc F))
      (algebraMap F (RatFunc F)).injective P₀
    exact heq ▸ hdeg_P₀E
  exact ⟨P₀, hP₀irr.ne_zero, hdeg_P₀, hP₀eval⟩

lemma algIndep_iff_monomialMatrix_rank {F : Type} [Field F] {m : ℕ}
    (f : Fin m → MvPolynomial (Fin (m + 1)) F)
    (a : MvPolynomial (Fin (m + 1)) F)
    (hf : AlgebraicIndependent F f) :
    AlgebraicIndependent F (Fin.snoc f a) ↔
      (monomialMatrix (Fin.snoc f a)).rank =
        Fintype.card (ExpTuple (m + 1) (relationDegBound (Fin.snoc f a))) := by
  set p : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F := Fin.snoc f a
  rw [matrix_rank_eq_card_iff_ker_eq_bot]
  constructor
  · intro hind v hv
    rw [monomialMatrix_mulVec_eq_zero_iff] at hv
    obtain ⟨_, hcoeff, heval⟩ := poly_of_vec_eval v
    set P : MvPolynomial (Fin (m + 1)) F :=
      ∑ α : ExpTuple (m + 1) (relationDegBound p),
        monomial (Finsupp.equivFunOnFinite.symm (fun i => (α.1 i).val)) (v α)
    have hPeval : aeval p P = 0 := by
      rw [heval p]
      exact hv
    rw [algebraicIndependent_iff_injective_aeval] at hind
    have hP0 : P = 0 := hind (by simpa using hPeval)
    ext α
    have := hcoeff α
    rw [hP0, MvPolynomial.coeff_zero] at this
    exact this.symm
  · intro hinj
    by_contra hdep
    obtain ⟨P, hP0, hPdeg, hPeval⟩ := exists_bounded_annihilator_of_dep f a hf hdep
    change P.totalDegree ≤ relationDegBound p at hPdeg
    let v : ExpTuple (m + 1) (relationDegBound p) → F :=
      fun α => P.coeff (Finsupp.equivFunOnFinite.symm (fun i => (α.1 i).val))
    have hv_zero : (monomialMatrix p).mulVec v = 0 := by
      rw [monomialMatrix_mulVec_eq_zero_iff]
      rw [← eval_poly_eq_sum_expTuple p P hPdeg]
      exact hPeval
    have hv0 : v = 0 := hinj v hv_zero
    apply hP0
    ext s
    rw [MvPolynomial.coeff_zero]
    by_cases hs : ∑ i : Fin (m + 1), s i ≤ relationDegBound p
    · let α : ExpTuple (m + 1) (relationDegBound p) :=
        ⟨fun i => ⟨s i, Nat.lt_succ_of_le (le_trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hs)⟩, hs⟩
      have hα : Finsupp.equivFunOnFinite.symm (fun i => (α.1 i).val) = s := by
        ext i; simp [α]
      have h0α := congrFun hv0 α
      simpa [v, hα] using h0α
    · apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      have hsum : ∑ i ∈ s.support, s i = ∑ i : Fin (m + 1), s i := by
        rw [← Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)]
        rfl
      rw [hsum]
      omega

end OMA.P_mo_468958_c3

theorem OMA.solution : type_of% @OMA.S_mo_468958_c3.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ m f g h hg hh
    have hf : AlgebraicIndependent F f := OMA.P_mo_468958_c3.algIndep_of_snoc hg
    refine ⟨?_, ?_, ?_⟩
    · exact OMA.P_mo_468958_c3.algIndep_iff_monomialMatrix_rank f (g + h) hf
    · intro hdet
      rw [← OMA.P_mo_468958_c3.jacobianDet_snoc_add] at hdet
      exact OMA.P_mo_468958_c3.algIndep_of_jacobianDet_ne_zero _ hdet
    · exact OMA.P_mo_468958_c3.bad_scalars_subsingleton f g h hg hh
  · intro F _ _ m f g h _ _
    rw [← OMA.P_mo_468958_c3.jacobianDet_snoc_add]
    exact ⟨OMA.P_mo_468958_c3.jacobianDet_ne_zero_of_algIndep_charZero _,
      OMA.P_mo_468958_c3.algIndep_of_jacobianDet_ne_zero _⟩
  · intro F _ m f p hf
    exact OMA.P_mo_468958_c3.exists_sum_split f p hf
