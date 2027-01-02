import OMAStatements.S_arxiv_1907_09722_c2

open OMA.S_arxiv_1907_09722_c2

namespace OMA.P_arxiv_1907_09722_c2

open MvPolynomial

lemma partsMonomial (s : Multiset ℕ) :
    (s.map (X (R := ℚ))).prod = monomial s.toFinsupp 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.toFinsupp_zero, ← C_apply]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, X, monomial_mul, mul_one,
      ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

lemma qConstant {n : ℕ} (hn : 0 < n) : (q n).coeff 0 = 0 := by
  classical
  rw [q, coeff_sum]
  apply Finset.sum_eq_zero
  intro p _
  have hp : p.parts.toFinsupp ≠ 0 := by
    intro h
    have h' := Multiset.toFinsupp.injective (h.trans Multiset.toFinsupp_zero.symm)
    have := p.parts_sum
    rw [h'] at this
    simp at this
    omega
  simp [powerSum, partsMonomial, hp]

lemma qLinear {n : ℕ} (hn : Odd n) :
    (q n).coeff (Finsupp.single n 1) = 2 / (n : ℚ) := by
  classical
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  let p := Nat.Partition.indiscrete n
  have hp : p.parts = {n} := Nat.Partition.indiscrete_parts hn0
  rw [q, coeff_sum, Finset.sum_eq_single p]
  · simp [powerSum, zee, hp]
  · intro r _ hr
    have hne : r.parts.toFinsupp ≠ Finsupp.single n 1 := by
      intro h
      apply hr
      apply Nat.Partition.ext
      apply Multiset.toFinsupp.injective
      simpa [hp] using h
    simp [powerSum, partsMonomial, hne]
  · intro h
    exact (h (by simpa [Nat.Partition.odds, Nat.Partition.restricted, hp] using hn)).elim

lemma linearMul (i : ℕ) (p r : MvPolynomial ℕ ℚ)
    (hp : p.coeff 0 = 0) (hr : r.coeff 0 = 0) :
    (p * r).coeff (Finsupp.single i 1) = 0 := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  have h : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  simp [h, hp, hr]

lemma signedCoeff (i k : ℕ) (p : MvPolynomial ℕ ℚ) :
    (((-1 : MvPolynomial ℕ ℚ) ^ k) * p).coeff (Finsupp.single i 1) =
      (-1 : ℚ) ^ k * p.coeff (Finsupp.single i 1) := by
  rw [← coeff_C_mul, map_pow, map_neg, map_one]

lemma auxHead (l : List ℕ) (a : ℕ) (ha : 0 < a)
    (hl : ∀ b ∈ l, 0 < b) (g : List ℕ) (hg : g ∈ coarsenAux a l) :
    ∃ b t, g = b :: t ∧ 0 < b := by
  induction l generalizing a g with
  | nil => simp [coarsenAux] at hg; exact ⟨a, [], hg, ha⟩
  | cons b l ih =>
    simp only [coarsenAux, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨t, _, rfl⟩ | hg
    · exact ⟨a, t, rfl, ha⟩
    · exact ih (a + b) (by omega) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) g hg

lemma cutCoeff (i k a b : ℕ) (t : List ℕ) (ha : 0 < a) (hb : 0 < b) :
    (((-1 : MvPolynomial ℕ ℚ) ^ k) * ((a :: b :: t).map q).prod).coeff
      (Finsupp.single i 1) = 0 := by
  rw [signedCoeff, List.map_cons, List.prod_cons, linearMul, mul_zero]
  · exact qConstant ha
  · rw [List.map_cons, List.prod_cons, ← constantCoeff_eq, map_mul, constantCoeff_eq, qConstant hb,
      zero_mul]

lemma auxCoeff (i k : ℕ) (l : List ℕ) (a : ℕ) (ha : 0 < a)
    (hl : ∀ b ∈ l, 0 < b) :
    (((coarsenAux a l).map
        (fun g => (-1 : MvPolynomial ℕ ℚ) ^ (k + g.length) * (g.map q).prod)).sum).coeff
        (Finsupp.single i 1) =
      (-1 : ℚ) ^ (k + 1) * (q (a + l.sum)).coeff (Finsupp.single i 1) := by
  induction l generalizing a with
  | nil => simp [coarsenAux, signedCoeff]
  | cons b l ih =>
    have hb := hl b (by simp)
    have ht : ∀ x ∈ l, 0 < x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [coarsenAux, List.map_append, List.sum_append, coeff_add]
    rw [ih (a + b) (by omega) ht, List.sum_cons, ← Nat.add_assoc]
    suffices hcut :
        (((coarsenAux b l).map (fun g => a :: g)).map
          (fun g => (-1 : MvPolynomial ℕ ℚ) ^ (k + g.length) * (g.map q).prod)).sum.coeff
            (Finsupp.single i 1) = 0 by rw [hcut, zero_add]
    change (coeffAddMonoidHom (Finsupp.single i 1)) _ = _
    rw [map_list_sum, List.map_map, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c, t, rfl, hc⟩ := auxHead l b hb ht g hg
    exact cutCoeff i _ a c t ha hc

end OMA.P_arxiv_1907_09722_c2

open OMA.P_arxiv_1907_09722_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09722_c2.main := by
  intro al hpos hodd
  cases al with
  | nil => simp at hodd
  | cons a l =>
    have hc : (ribbonQ (a :: l)).coeff (Finsupp.single (a :: l).sum 1) =
        (-1 : ℚ) ^ ((a :: l).length + 1) * 2 / ((a :: l).sum : ℚ) := by
      unfold ribbonQ coarsenings
      rw [auxCoeff _ _ _ _ (hpos a (by simp))
        (fun x hx => hpos x (List.mem_cons_of_mem _ hx))]
      rw [← List.sum_cons, qLinear hodd, mul_div_assoc]
    refine ⟨hc, fun he hp => ?_⟩
    have hh := hp (Finsupp.single (a :: l).sum 1)
    rw [hc, pow_succ, he.neg_one_pow] at hh
    have hsum : 0 < (a :: l).sum := by
      have := hpos a (by simp)
      simp only [List.sum_cons]
      omega
    exact (not_le.mpr (div_neg_of_neg_of_pos (by norm_num) (by exact_mod_cast hsum))) hh
