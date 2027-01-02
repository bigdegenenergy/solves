import OMAStatements.S_mo_180010_c3

/-!
The quadrics and the torus rank bound come from `mo-180010-c2`.
An integral map bounds the dimension of the full affine zero locus
and the dimension of its torus part for the same three quadrics.
-/

namespace OMA.P_mo_180010_c3

open OMA.S_mo_180010_c3 MvPolynomial
noncomputable section

abbrev R := MvPolynomial (Fin 6) ℂ
abbrev Pt := Fin 6 → ℂ

def eqs : Fin 3 → R :=
  ![X 0 * X 2 - X 1 * X 1, X 5 * X 3 - X 4 * X 4,
    X 0 * X 5 + X 2 * X 3 - (X 1 * X 4 + X 1 * X 4)]

def J : Ideal R := Ideal.span (Set.range eqs)

def curve : R →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun i : Fin 6 => Polynomial.X ^ (i.val + 1))

lemma linear_ne {f : R} (h : f.totalDegree = 1) : curve f ≠ 0 := by
  have hs : f.support.Nonempty := by
    by_contra! he
    simp [totalDegree, he] at h
  obtain ⟨d, hd, e⟩ := Finset.exists_mem_eq_sup _ hs (fun s => s.sum fun _ n => n)
  change f.totalDegree = _ at e
  obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).mp (e.symm.trans h)
  intro hz
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff (i.val + 1)) hz
  change (curve f).coeff _ = (0 : Polynomial ℂ).coeff _ at hc
  conv_lhs at hc => rw [f.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem _ hd] at hc
  · simp [← C_mul_X_eq_monomial, curve, Polynomial.algebraMap_eq,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
    exact mem_support_iff.mp hd hc
  · intro b hb hbi
    have hb' := (le_totalDegree hb).trans h.le
    rcases (show (b.sum fun _ n => n) = 0 ∨ (b.sum fun _ n => n) = 1 by omega) with he | he
    · have bz : b = 0 := by
        rw [Finsupp.sum_fintype _ _ (by simp)] at he
        ext j
        exact (Finset.sum_eq_zero_iff_of_nonneg (by intros; omega)).mp he j (Finset.mem_univ j)
      subst b
      simp [← C_apply, curve, Polynomial.algebraMap_eq]
    · obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff b).mp he
      have hij : i.val ≠ j.val := fun a => hbi (by rw [Fin.ext a])
      simp [← C_mul_X_eq_monomial, curve, Polynomial.algebraMap_eq,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hij]

lemma noProd : noLinearProducts J := by
  have hk : J ≤ RingHom.ker curve := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    fin_cases i <;> norm_num [curve, eqs] <;> ring
  intro k L hd hm
  have he := RingHom.mem_ker.mp (hk hm)
  rw [map_prod] at he
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => linear_ne (hd i)) he

lemma hom (i : Fin 3) : (eqs i).IsHomogeneous 2 := by
  have h (a b : Fin 6) : IsHomogeneous (X a * X b : R) 2 :=
    (isHomogeneous_X ℂ a).mul (isHomogeneous_X ℂ b)
  fin_cases i
  · exact (h 0 2).sub (h 1 1)
  · exact (h 5 3).sub (h 4 4)
  · exact ((h 0 5).add (h 2 3)).sub ((h 1 4).add (h 1 4))

lemma irred (i : Fin 3) : Irreducible (eqs i) := by
  have hn : eqs i ≠ 0 := by
    intro he
    have ha := congrArg (aeval (fun j => if j = 1 ∨ j = 4 then 0 else 1 : Pt)) he
    fin_cases i <;> norm_num [eqs, Fin.ext_iff] at ha
  have hd := (hom i).totalDegree hn
  have unit0 (g : R) (hg : g ≠ 0) (h : g.totalDegree = 0) : IsUnit g := by
    rw [totalDegree_eq_zero_iff_eq_C.mp h]
    exact (isUnit_iff_ne_zero.mpr (show coeff 0 g ≠ 0 from fun e =>
      hg ((totalDegree_eq_zero_iff_eq_C.mp h).trans (by rw [e, map_zero])))).map C
  refine ⟨fun hu => by have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2; omega, ?_⟩
  intro a b hab
  rw [hab] at hn hd
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  rw [totalDegree_mul_of_isDomain ha hb] at hd
  by_cases h : a.totalDegree = 0
  · exact Or.inl (unit0 a ha h)
  by_cases k : b.totalDegree = 0
  · exact Or.inr (unit0 b hb k)
  exfalso
  apply noProd 2 ![a,b]
  · intro j
    fin_cases j <;> simp <;> omega
  · rw [Fin.prod_univ_two]
    change a * b ∈ J
    rw [← hab]
    exact Ideal.subset_span (Set.mem_range_self i)

lemma locus (p : Pt) (hp : p ∈ zeroLocus ℂ J) :
    p 0 * p 2 = p 1 * p 1 ∧ p 5 * p 3 = p 4 * p 4 ∧
    p 0 * p 5 = p 1 * p 4 ∧ p 2 * p 3 = p 1 * p 4 := by
  have he (i : Fin 3) := mem_zeroLocus_iff.mp hp (eqs i)
    (Ideal.subset_span (Set.mem_range_self i))
  have h := he 0
  have k := he 1
  have l := he 2
  simp [eqs, sub_eq_zero] at h k l
  have m : (p 0 * p 5) * (p 2 * p 3) = (p 1 * p 4) * (p 1 * p 4) := by
    linear_combination p 5 * p 3 * h + p 1 * p 1 * k
  have a : p 0 * p 5 = p 1 * p 4 := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination p 0 * p 5 * l - m
  have b : p 2 * p 3 = p 1 * p 4 := by
    linear_combination l - a
  exact ⟨h, k, a, b⟩

lemma ones : (fun _ : Fin 6 => (1 : ℂ)) ∈ torusPart J := by
  refine ⟨?_, fun _ => one_ne_zero⟩
  change _ ∈ zeroLocus ℂ (Ideal.span (Set.range eqs))
  rw [zeroLocus_span]
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> norm_num [eqs]

set_option maxHeartbeats 1200000 in
lemma deficient (p : Pt) (hp : p ∈ torusPart (J)) :
    (jacobian (eqs) p).rank < 3 := by
  let M := jacobian (eqs) p
  have le : M.rank ≤ 3 := by simpa using M.rank_le_card_height
  refine lt_of_le_of_ne le ?_
  intro he
  have li : LinearIndependent ℂ M.row := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank, ← Matrix.rank_eq_finrank_span_row]
    simpa using he.symm
  have hn := hp.2
  obtain ⟨h, k, a, b⟩ := locus p hp.1
  let g : Fin 3 → ℂ := ![-(p 4 * p 4), -(p 1 * p 1), p 1 * p 4]
  have rel : ∑ i, g i • M.row i = 0 := by
    ext j
    fin_cases j <;>
      simp [g, M, Fin.sum_univ_three, Matrix.row_apply, jacobian, eqs, pderiv_X,
        Fin.ext_iff]
    · linear_combination p 2 * k - p 5 * b
    · ring
    · linear_combination p 0 * k - p 3 * a
    · linear_combination p 5 * h - p 2 * a
    · ring
    · linear_combination p 3 * h - p 0 * b
  exact mul_ne_zero (hn 1) (hn 4) (Fintype.linearIndependent_iff.mp li g rel 2)


lemma dimension_bound (S : Set Pt) (hS : S ⊆ zeroLocus ℂ J) :
    ringKrullDim (R ⧸ vanishingIdeal ℂ S) ≤ 3 := by
  let A := R ⧸ vanishingIdeal ℂ S
  let B := MvPolynomial (Fin 3) ℂ
  let q : R →+* A := Ideal.Quotient.mk _
  let x (i : Fin 6) : A := q (X i)
  let y : Fin 3 → A := ![x 0 - x 5, x 2, x 3]
  let f : B →ₐ[ℂ] A := aeval y
  let : Algebra B A := f.toRingHom.toAlgebra
  have hy (i : Fin 3) : algebraMap B A (X i) = y i := aeval_X y i
  have relation (g : R) (hg : ∀ p ∈ S, aeval p g = 0) : q g = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hg
  have h1 : x 0 * x 2 = x 1 ^ 2 := by
    have h := relation (X 0 * X 2 - X 1 ^ 2) fun p hp => by
      simp [pow_two, (locus p (hS hp)).1]
    rw [q.map_sub, q.map_mul, q.map_pow] at h
    exact sub_eq_zero.mp h
  have h4 : x 5 * x 3 = x 4 ^ 2 := by
    have h := relation (X 5 * X 3 - X 4 ^ 2) fun p hp => by
      simp [pow_two, (locus p (hS hp)).2.1]
    rw [q.map_sub, q.map_mul, q.map_pow] at h
    exact sub_eq_zero.mp h
  have h05 : x 0 * x 5 = x 2 * x 3 := by
    have h := relation (X 0 * X 5 - X 2 * X 3) fun p hp => by
      obtain ⟨_, _, a, b⟩ := locus p (hS hp)
      simp [a, b]
    rw [q.map_sub, q.map_mul, q.map_mul] at h
    exact sub_eq_zero.mp h
  have integ (i : Fin 3) : IsIntegral B (y i) := hy i ▸ isIntegral_algebraMap
  have hx0 : IsIntegral B (x 0) := by
    refine ⟨Polynomial.X ^ 2 -
      (Polynomial.C (X 0) * Polynomial.X + Polynomial.C (X 1 * X 2)), ?_, ?_⟩
    · apply Polynomial.monic_X_pow_sub
      apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      apply max_lt
      · exact (Polynomial.degree_C_mul_X_le _).trans_lt (by norm_num)
      · exact (Polynomial.degree_C_le).trans_lt (by norm_num)
    · change Polynomial.eval₂ (algebraMap B A) (x 0) _ = 0
      simp [hy, y]
      linear_combination h05
  have hx2 : IsIntegral B (x 2) := integ 1
  have hx3 : IsIntegral B (x 3) := integ 2
  have hx5 : IsIntegral B (x 5) := by
    have h : x 0 - y 0 = x 5 := by
      change x 0 - (x 0 - x 5) = x 5
      abel
    exact h ▸ hx0.sub (integ 0)
  have hx (i : Fin 6) : IsIntegral B (x i) := by
    fin_cases i
    · exact hx0
    · exact IsIntegral.of_pow (by decide : 0 < (2 : ℕ)) (h1 ▸ hx0.mul hx2)
    · exact hx2
    · exact hx3
    · exact IsIntegral.of_pow (by decide : 0 < (2 : ℕ)) (h4 ▸ hx5.mul hx3)
    · exact hx5
  let : Algebra.IsIntegral B A := ⟨fun a => by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    change IsIntegral B (q g)
    induction g using MvPolynomial.induction_on with
    | C c =>
      have hc : algebraMap B A (C c) = q (C c) := by
        change f (C c) = q (C c)
        rw [show f (C c) = algebraMap ℂ A c from aeval_C y c]
        exact (Ideal.Quotient.mk_algebraMap ℂ (vanishingIdeal ℂ S) c).symm
      exact hc ▸ isIntegral_algebraMap
    | add g h hg hh =>
      rw [map_add]
      exact hg.add hh
    | mul_X g i hg =>
      rw [map_mul]
      exact hg.mul (hx i)⟩
  have strict : StrictMono (PrimeSpectrum.comap (algebraMap B A)) := by
    intro P Q h
    let : P.asIdeal.IsPrime := P.isPrime
    exact Ideal.IsIntegral.comap_lt_comap h
  calc
    ringKrullDim A ≤ ringKrullDim B := Order.krullDim_le_of_strictMono _ strict
    _ = 3 := by
      simp [B, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]

lemma goodPoint {S : Set Pt} (hS : S ⊆ zeroLocus ℂ J) (h : jacobianFormula eqs S)
    (hs : S ∩ torusPart J ≠ ∅) :
    ∃ p ∈ torusPart J, ringKrullDim (R ⧸ vanishingIdeal ℂ S) =
      ((6 - (jacobian eqs p).rank : ℕ) : WithBot ℕ∞) := by
  obtain ⟨U, hUS, hd, _, hf⟩ := h
  by_contra! hn
  let coordProduct : R := ∏ i : Fin 6, X i
  have hu : coordProduct ∈ vanishingIdeal ℂ U := by
    apply mem_vanishingIdeal_iff.mpr
    intro p hp
    by_contra he
    have hall : ∀ i, p i ≠ 0 := by
      simpa [coordProduct, map_prod, Finset.prod_ne_zero_iff] using he
    exact hn p ⟨hS (hUS hp), hall⟩ (hf p hp)
  rw [hd] at hu
  obtain ⟨p, hp, ht⟩ := Set.nonempty_iff_ne_empty.mpr hs
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => ht.2 i))
    (by simpa [coordProduct, map_prod] using mem_vanishingIdeal_iff.mp hu p hp)

lemma fails {S : Set Pt} (hS : S ⊆ zeroLocus ℂ J)
    (hs : S ∩ torusPart J ≠ ∅) : ¬ jacobianFormula eqs S := by
  intro h
  obtain ⟨p, hp, he⟩ := goodPoint hS h hs
  have hd := dimension_bound S hS
  rw [he] at hd
  have hnat : 6 - (jacobian eqs p).rank ≤ 3 := by exact_mod_cast hd
  have hr := deficient p hp
  omega

end
end OMA.P_mo_180010_c3

open OMA.S_mo_180010_c3 OMA.P_mo_180010_c3 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_180010_c3.main := by
  have hits : ∀ S : Set Pt, (fun _ => 1) ∈ S → S ∩ torusPart J ≠ ∅ :=
    fun _ h => Set.nonempty_iff_ne_empty.mp ⟨_, h, ones⟩
  constructor
  · intro claim
    exact fails (fun _ h => h) (hits _ ones.1)
      (claim 3 6 eqs J rfl irred ⟨2, hom⟩ noProd ⟨_, ones.1⟩)
  · intro claim
    exact fails (fun _ h => h.1) (hits _ ones)
      (claim 3 6 eqs J rfl irred ⟨2, hom⟩ noProd ⟨_, ones⟩)
