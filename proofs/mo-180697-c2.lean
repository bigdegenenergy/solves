import OMAStatements.S_mo_180697_c2

open OMA.S_mo_180697_c2
open Polynomial Finset

namespace OMA.P_mo_180697_c2

lemma clique_bound {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hodd : p % 4 = 1)
    (s : Finset (ZMod p))
    (hs : ∀ a ∈ s, ∀ b ∈ s, IsSquare (a - b)) :
    2 * s.card ^ 2 + 1 ≤ p + 2 * s.card := by
  classical
  let m := (p - 1) / 2
  let d := s.card - 1
  let e := m + d
  have hp2 := hp.two_le
  have hm : 0 < m := by dsimp [m]; omega
  have hpm : 2 * m = p - 1 := by dsimp [m]; omega
  by_cases hsmall : s.card ≤ 1
  · interval_cases hn : s.card <;> simp [hn] <;> omega
  have hd : 0 < d := by dsimp [d]; omega
  have hpow (a : ZMod p) (ha : a ∈ s) (b : ZMod p) (hb : b ∈ s) (hab : a ≠ b) :
      (a - b) ^ m = 1 := by
    obtain ⟨z, hz⟩ := hs a ha b hb
    have hz0 : z ≠ 0 := by
      intro h
      exact (sub_ne_zero.mpr hab) (by simp [hz, h])
    rw [hz, ← sq, ← pow_mul, hpm, ZMod.pow_card_sub_one_eq_one hz0]
  have hdm : d ≤ m := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    let q : (ZMod p)[X] := (X + C (-b)) ^ m - 1
    have hq : q ≠ 0 := by
      intro h
      have hc := congrArg (fun f : (ZMod p)[X] => f.coeff m) h
      simp only [q, coeff_sub, coeff_X_add_C_pow, coeff_one, Nat.ne_of_gt hm,
        if_false, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
        mul_one, sub_zero, coeff_zero, one_ne_zero] at hc
    have hsub : (s.erase b).val ⊆ q.roots := by
      intro a ha
      have h := Finset.mem_erase.mp (show a ∈ s.erase b from ha)
      apply (mem_roots hq).2
      simp only [IsRoot, q, eval_sub, eval_pow, eval_add, eval_X, eval_C, eval_one, sub_eq_zero]
      simpa only [sub_eq_add_neg] using hpow a h.2 b hb h.1
    have hqdeg : q.natDegree ≤ m :=
      (natDegree_sub_le _ _).trans (by simp only [natDegree_pow_X_add_C, natDegree_one, max_eq_left (Nat.zero_le _), le_refl])
    simpa [d, card_erase_of_mem hb] using
      (card_le_degree_of_subset_roots hsub).trans hqdeg
  let w (a : ZMod p) := ∏ b ∈ s.erase a, (a - b)
  have moment (b : ZMod p) (k : ℕ) (hk : k ≤ d) :
      ∑ a ∈ s, (a - b) ^ k / w a = if k = d then 1 else 0 := by
    let Q : (ZMod p)[X] := (X + C (-b)) ^ k
    have hQ : Q.degree < (s.card : WithBot ℕ) := by
      refine (degree_le_natDegree (p := Q)).trans_lt ?_
      rw [show Q.natDegree = k by exact natDegree_pow_X_add_C k (-b)]
      exact_mod_cast (show k < s.card by dsimp [d] at hk; omega)
    rw [← show Q.coeff d = ∑ a ∈ s, (a - b) ^ k / w a by
      simpa [Q, d, w, sub_eq_add_neg] using
        (Lagrange.coeff_eq_sum (s := s) (v := id) Function.injective_id.injOn hQ)]
    rw [show Q = (X + C (-b)) ^ k from rfl, coeff_X_add_C_pow]
    by_cases h : k = d
    · simp [h]
    · simp [h, Nat.choose_eq_zero_of_lt (lt_of_le_of_ne hk h)]
  let P : (ZMod p)[X] := (∑ a ∈ s, C ((w a)⁻¹) * (X + C a) ^ e) - 1
  have hcoeff (b : ZMod p) (k : ℕ) :
      (taylor (-b) P).coeff k =
        ((∑ a ∈ s, (a - b) ^ (e - k) / w a) * (e.choose k : ZMod p)) -
          (1 : (ZMod p)[X]).coeff k := by
    have hshift (a : ZMod p) :
        taylor (-b) (X + C a : (ZMod p)[X]) = X + C (a - b) := by
      simp only [map_add, taylor_X, taylor_C, sub_eq_add_neg, map_add]
      ac_rfl
    simp only [P, map_sub, map_sum, taylor_mul, taylor_C, taylor_pow,
      taylor_one, C_1, coeff_sub, finsetSum_coeff, coeff_C_mul]
    simp only [hshift, coeff_X_add_C_pow, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [div_eq_mul_inv]
    ac_rfl
  have hdeg : P.natDegree ≤ m := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    have hc := hcoeff 0 k
    rw [neg_zero, taylor_zero] at hc
    rw [hc, moment 0 (e - k) (by dsimp [e]; omega)]
    simp [show e - k ≠ d by dsimp [e]; omega, coeff_one, Nat.ne_of_gt (hm.trans hk)]
  have hchoose : (e.choose m : ZMod p) ≠ 0 := by
    intro hz
    have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ e by dsimp [e]; omega)
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hfac
    have hzero : (e.factorial : ZMod p) = 0 := by simpa [hz] using hcast.symm
    have hpe := hp.dvd_factorial.mp ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
    dsimp [e] at hpe
    omega
  have hP : P ≠ 0 := by
    intro h
    have hc := hcoeff 0 m
    rw [h, map_zero, coeff_zero, show e - m = d by dsimp [e]; omega,
      moment 0 d le_rfl] at hc
    exact hchoose (by simpa [coeff_one, Nat.ne_of_gt hm, eq_comm] using hc)
  have hdiv (b : ZMod p) (hb : b ∈ s) : (X - C (-b)) ^ d ∣ P := by
    have hv : (X : (ZMod p)[X]) ^ d ∣ taylor (-b) P := by
      apply X_pow_dvd_iff.mpr
      intro k hk
      rw [hcoeff]
      have hs' : (∑ a ∈ s, (a - b) ^ (e - k) / w a) =
          ∑ a ∈ s, (a - b) ^ (d - k) / w a := by
        refine sum_congr rfl fun a ha => ?_
        by_cases hab : a = b
        · subst a
          simp [Nat.ne_of_gt (show 0 < d - k by omega),
            Nat.ne_of_gt (show 0 < e - k by dsimp [e]; omega)]
        · rw [show e - k = m + (d - k) by dsimp [e]; omega, pow_add,
            hpow a ha b hb hab, one_mul]
      rw [hs', moment b (d - k) (by omega)]
      cases k with
      | zero => simp
      | succ k => simp [coeff_one, show d - (k + 1) ≠ d by omega]
    have h := map_dvd (taylorAlgHom b) hv
    simpa [taylor_taylor, sub_eq_add_neg] using h
  have hprod : (∏ b ∈ s, (X - C (-b)) ^ d) ∣ P := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) hdiv
    exact (pairwise_coprime_X_sub_C (s := fun x : ZMod p => -x) neg_injective hab).pow
  have hdegprod : (∏ b ∈ s, ((X : (ZMod p)[X]) - C (-b)) ^ d).natDegree =
      s.card * d := by
    rw [natDegree_prod_of_monic s _ (fun b _ => (monic_X_sub_C (-b)).pow d)]
    simp only [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one,
      Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hbound := (natDegree_le_of_dvd hprod hP).trans hdeg
  rw [hdegprod] at hbound
  have hsd : s.card = d + 1 := by dsimp [d]; omega
  have hp' : p = 2 * m + 1 := by omega
  nlinarith only [hbound, hsd, hp', congrArg (fun x : ℕ => s.card * x) hsd]

end OMA.P_mo_180697_c2

theorem OMA.solution : type_of% @OMA.S_mo_180697_c2.main := by
  intro p hp hodd H hH
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fintype H := Fintype.ofFinite H
  let f (a : H) : ZMod p := (a.val : ZMod p)
  let s := Finset.univ.image f
  have hc : s.card = Nat.card H := by
    dsimp only [s]
    have hf : Function.Injective f := Units.val_injective.comp Subtype.val_injective
    rw [Finset.card_image_of_injective _ hf,
      Finset.card_univ, Nat.card_eq_fintype_card]
  rw [← hc]
  apply OMA.P_mo_180697_c2.clique_bound hp hodd s
  intro a ha b hb
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hb
  exact hH u.val u.property v.val v.property
