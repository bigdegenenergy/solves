import OMAStatements.S_mo_64159_c2

open OMA.S_mo_64159_c2
open MvPolynomial


namespace OMA
private abbrev P := MvPolynomial (Fin 2) ℂ

private lemma weight (m : Fin 2 →₀ ℕ) : m.sum (fun _ n => n) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype]
  · simp [Fin.sum_univ_two]
  · simp

private lemma bound (f : P) (m : Fin 2 →₀ ℕ) (h : m ∈ f.support) :
    m 0 + m 1 ≤ f.totalDegree := by
  rw [← weight]
  exact Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum (fun _ n => n)) h

private lemma root (f : P) (hf : 2 ≤ f.totalDegree) : ∃ p, eval p f = 0 := by
  classical
  let D := f.totalDegree + 1
  let e (m : Fin 2 →₀ ℕ) := m 0 + D * m 1
  let q : Polynomial ℂ := ∑ m ∈ f.support, Polynomial.C (coeff m f) * Polynomial.X ^ e m
  have hi (m n : Fin 2 →₀ ℕ) (hm : m ∈ f.support) (hn : n ∈ f.support)
      (h : e m = e n) : m = n := by
    have hm' : m 0 < D := by have := bound f m hm; dsimp [D]; omega
    have hn' : n 0 < D := by have := bound f n hn; dsimp [D]; omega
    have h0 : m 0 = n 0 := by simpa [e, Nat.add_mod, Nat.mod_eq_of_lt hm', Nat.mod_eq_of_lt hn'] using congrArg (· % D) h
    have h1 : m 1 = n 1 := by
      have hd : 0 < D := by simp [D]
      dsimp [e] at h
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
    ext i
    fin_cases i <;> assumption
  have hc (m : Fin 2 →₀ ℕ) (hm : m ∈ f.support) : q.coeff (e m) = coeff m f := by
    simp only [q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m]
    · simp
    · intro n hn hne
      have h : e n ≠ e m := fun hh => hne (hi n m hn hm hh)
      simp [h, Ne.symm h]
    · simp [hm]
  have hex : ∃ m ∈ f.support, 0 < e m := by
    by_contra! h
    have : f.totalDegree ≤ 0 := by
      apply Finset.sup_le
      intro m hm
      have hh := h m hm
      have hd : 0 < D := by simp [D]
      rw [weight]
      dsimp [e] at hh
      nlinarith
    omega
  obtain ⟨m, hm, he⟩ := hex
  have hn : q.natDegree ≠ 0 := by
    intro h
    have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (n := e m) (by omega)
    exact (mem_support_iff.mp hm) ((hc m hm).symm.trans hz)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root q (Polynomial.degree_ne_of_natDegree_ne hn)
  refine ⟨![z, z ^ D], ?_⟩
  rw [f.as_sum, eval_sum]
  simpa [eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc,
    q, e, Polynomial.IsRoot, Polynomial.eval_finsetSum, pow_add, pow_mul] using hz

private lemma form (f : P) (hf : f.totalDegree ≤ 2) :
    ∃ a b c d e k : ℂ, f =
      C a * X 0 ^ 2 + C b * (X 0 * X 1) + C c * X 1 ^ 2 +
      C d * X 0 + C e * X 1 + C k := by
  let s (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
  have hs (m : Fin 2 →₀ ℕ) : m = s (m 0) (m 1) := by
    ext i
    fin_cases i <;> simp [s, Finsupp.single_apply]
  refine ⟨coeff (s 2 0) f, coeff (s 1 1) f, coeff (s 0 2) f,
    coeff (s 1 0) f, coeff (s 0 1) f, coeff (s 0 0) f, ?_⟩
  simp only [C_apply, X, pow_two, monomial_mul, coeff_add, mul_one, zero_add, add_assoc]
  ext m
  simp only [coeff_add, coeff_monomial]
  by_cases hm : m 0 + m 1 ≤ 2
  · have h0 : m 0 ≤ 2 := by omega
    have h1 : m 1 ≤ 2 := by omega
    rw [hs m]
    rcases (show m 0 = 0 ∨ m 0 = 1 ∨ m 0 = 2 by omega) with h₀ | h₀ | h₀ <;>
      rcases (show m 1 = 0 ∨ m 1 = 1 ∨ m 1 = 2 by omega) with h₁ | h₁ | h₁ <;>
      simp [h₀, h₁, s, Finsupp.ext_iff, Fin.forall_fin_two, Finsupp.single_apply] at hm ⊢
  · have hz : coeff m f = 0 := by
      by_contra hn
      exact hm ((bound f m (mem_support_iff.mpr hn)).trans hf)
    rw [hz]
    have hne (n : Fin 2 →₀ ℕ) (hn : n 0 + n 1 ≤ 2) : n ≠ m := fun h => hm (h ▸ hn)
    simp [hne, Finsupp.single_apply]

private noncomputable def line (a b k : ℂ) : P := C a * X 0 + C b * X 1 + C k

private lemma lineDeg (a b k : ℂ) (h : a ≠ 0 ∨ b ≠ 0) :
    (line a b k).totalDegree = 1 := by
  apply le_antisymm
  · unfold line
    exact (totalDegree_add _ _).trans (max_le ( (totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans (by simp)) ((totalDegree_mul _ _).trans (by simp)))) (by simp))
  · rcases h with ha | hb
    · have hh : Finsupp.single (0 : Fin 2) 1 ∈ (line a b k).support := by
        rw [mem_support_iff]
        simpa [line, coeff_add, coeff_C_mul, coeff_X, coeff_C,
          Finsupp.single_eq_single_iff, Finsupp.single_apply, eq_comm (a := (0 : Fin 2 →₀ ℕ)), Finsupp.single_eq_zero] using ha
      simpa [Finsupp.single_apply] using bound _ _ hh
    · have hh : Finsupp.single (1 : Fin 2) 1 ∈ (line a b k).support := by
        rw [mem_support_iff]
        simpa [line, coeff_add, coeff_C_mul, coeff_X, coeff_C,
          Finsupp.single_eq_single_iff, Finsupp.single_apply, eq_comm (a := (0 : Fin 2 →₀ ℕ)), Finsupp.single_eq_zero] using hb
      simpa [Finsupp.single_apply] using bound _ _ hh

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_64159_c2.main := by
  constructor
  · intro f hf
    obtain ⟨p, hp⟩ := root f hf
    by_cases h : f.totalDegree = 2
    · obtain ⟨a,b,c,d,e,k,rfl⟩ := form f h.le
      let F (x y : ℂ) := a*x^2+b*(x*y)+c*y^2+d*x+e*y+k
      let U (x y : ℂ) := a*(x+x)+b*y+d
      let V (x y : ℂ) := b*x+c*(y+y)+e
      have hq : F (p 0) (p 1) = 0 := by simpa [F] using hp
      obtain ⟨u,v,huv,ht⟩ : ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧
          U (p 0) (p 1)*u+V (p 0) (p 1)*v=0 := by
        by_cases hv : V (p 0) (p 1) = 0
        · exact ⟨0,1,Or.inr one_ne_zero,by simp [hv]⟩
        · exact ⟨V (p 0) (p 1), -U (p 0) (p 1), Or.inl hv, by ring⟩
      refine ⟨line (-v) u (v*p 0-u*p 1), ?_, ⟨p, hp, ?_⟩, ?_⟩
      · rw [lineDeg, h]
        rcases huv with hu | hv
        · exact Or.inr hu
        · exact Or.inl (neg_ne_zero.mpr hv)
      · simp [line]
      · intro q hqf hql
        have hF : F (q 0) (q 1) = 0 := by simpa [F] using hqf
        have hL : -v*q 0+u*q 1+(v*p 0-u*p 1)=0 := by simpa [line] using hql
        obtain ⟨t, hx, hy⟩ : ∃ t : ℂ, q 0 = p 0 + t*u ∧ q 1 = p 1+t*v := by
          by_cases hu : u = 0
          · have hv := huv.resolve_left (not_not_intro hu)
            refine ⟨(q 1-p 1)/v, ?_, ?_⟩
            · have hh : v*(p 0-q 0)=0 := by linear_combination hL - hu*(q 1-p 1)
              simp [hu, sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hv)]
            · (field_simp; ring)
          · refine ⟨(q 0-p 0)/u, ?_, ?_⟩
            · (field_simp; ring)
            · field_simp
              linear_combination hL
        have hw : t*t*(a*u^2+b*u*v+c*v^2)=0 := by
          rw [hx,hy] at hF
          dsimp [F] at hF hq
          dsimp [U,V] at ht
          linear_combination hF - hq - t*ht
        have hw' : t*(a*u^2+b*u*v+c*v^2)=0 := by
          rcases mul_eq_zero.mp hw with hh | hh
          · have := mul_self_eq_zero.mp hh
            simp [this]
          · simp [hh]
        have hd : U (q 0) (q 1)*u+V (q 0) (q 1)*v=0 := by
          rw [hx,hy]
          dsimp [U,V] at ht ⊢
          linear_combination ht + 2*hw'
        simp [line, pderiv_X]
        dsimp [U,V] at hd
        linear_combination hd
    · let n := f.totalDegree - 1
      let l := line 1 0 (-p 0)
      have hn : 1 < n := by dsimp [n]; omega
      refine ⟨l^n, ?_, ⟨p,hp,?_⟩, ?_⟩
      · have hl : l.totalDegree = 1 := lineDeg _ _ _ (Or.inl one_ne_zero)
        have hl0 : l ≠ 0 := by
          intro hz
          simp [hz] at hl
        have hdeg (j : ℕ) : (l^j).totalDegree = j := by
          induction j with
          | zero => simp
          | succ j ih =>
            rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hl0) hl0, ih, hl]
        rw [hdeg]
        dsimp [n]
        omega
      · simp [l, line, zero_pow (by omega : n ≠ 0)]
      · intro q _ hq
        have hz : eval q l = 0 := by simpa [show n ≠ 0 by omega] using hq
        simp [hz, zero_pow (by omega : n - 1 ≠ 0)]
  · refine ⟨(X 0 : P)^2 - 1, ?_, ?_⟩
    · apply le_antisymm
      · exact (totalDegree_sub _ _).trans (by simp)
      · have h : Finsupp.single (0 : Fin 2) 2 ∈ ((X 0 : P)^2 - 1).support := by
          rw [mem_support_iff]
          norm_num [coeff_sub, coeff_X_pow, coeff_one, Finsupp.single_apply, eq_comm (a := (0 : Fin 2 →₀ ℕ)), Finsupp.single_eq_zero]
        simpa [Finsupp.single_apply] using bound _ _ h
    · rintro ⟨g,_,⟨p,hp,hg⟩,hh⟩
      obtain ⟨h0,h1,h⟩ := hh p hp hg
      have hp' : p 0 ^ 2 = 1 := by simpa [sub_eq_zero] using hp
      have hp0 : p 0 ≠ 0 := by intro hz; simp [hz] at hp'
      simp [map_sub, pderiv_X, div_eq_zero_iff, h0, hp0] at h

