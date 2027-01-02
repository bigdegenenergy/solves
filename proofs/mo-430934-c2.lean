import OMAStatements.S_mo_430934_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_430934_c2
open MvPolynomial
open Finset.HasAntidiagonal

namespace OMA.P_mo_430934_c2

variable {n : ℕ}

private lemma eq_zero_of_eval_eq_zero {g : Forms n} (h : ∀ x : Vec n, eval x g = 0) : g = 0 :=
  MvPolynomial.funext fun x => by simpa using h x

private lemma eval_finSucc (x : Vec n) (f : Forms n) :
    eval x f = Polynomial.eval (x 0)
      (Polynomial.map (eval (fun i : Fin n => x i.succ)) (finSuccEquiv ℂ n f)) := by
  have hx : x = Fin.cons (x 0) (fun i : Fin n => x i.succ) := by
    ext i; exact Fin.cases rfl (fun _ => rfl) i
  conv_lhs => rw [hx]
  exact eval_eq_eval_mv_eval' _ _ _

private lemma weight_one_eq_sum {m : ℕ} (s : Fin m →₀ ℕ) :
    Finsupp.weight (1 : Fin m → ℕ) s = s.sum (fun _ k => k) := by
  rw [Finsupp.weight_apply]; simp [Finsupp.sum]

private lemma degree_eq_sum {m : ℕ} (s : Fin m →₀ ℕ) :
    Finsupp.degree s = s.sum (fun _ k => k) := by
  simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum]

private lemma isHomogeneous_sum_eq {m d : ℕ} {f : MvPolynomial (Fin m) ℂ}
    (hf : f.IsHomogeneous d) {s : Fin m →₀ ℕ} (hs : coeff s f ≠ 0) :
    s.sum (fun _ k => k) = d := by
  have := hf hs
  rwa [weight_one_eq_sum] at this

private lemma isHomogeneous_eval_smul {m d : ℕ} {f : MvPolynomial (Fin m) ℂ}
    (hf : f.IsHomogeneous d) (t : ℂ) (x : Fin m → ℂ) :
    eval (t • x) f = t ^ d * eval x f := by
  rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsd : s.sum (fun _ k => k) = d := isHomogeneous_sum_eq hf (mem_support_iff.mp hs)
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul, Finsupp.prod]
  have hprod : ∏ i ∈ s.support, (t * x i) ^ s i =
      t ^ (∑ i ∈ s.support, s i) * ∏ i ∈ s.support, x i ^ s i := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, show ∑ i ∈ s.support, s i = d from hsd]
  ring

private lemma eq_C_of_homog_zero {m : ℕ} {f : MvPolynomial (Fin m) ℂ}
    (hf : f.IsHomogeneous 0) : f = C (coeff 0 f) := by
  ext s
  by_cases hs : s = 0
  · subst hs; simp
  · rw [coeff_C, if_neg (Ne.symm hs)]
    by_contra hne
    have hdeg := isHomogeneous_sum_eq hf hne
    apply hs; ext i
    have hle : s i ≤ s.sum (fun _ k => k) := by
      by_cases hi : i ∈ s.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      · simp [Finsupp.notMem_support_iff.mp hi]
    change s i = 0
    omega

private lemma eval_zero_of_homog_pos {m d : ℕ} {f : MvPolynomial (Fin m) ℂ}
    (hf : f.IsHomogeneous d) (hd : 0 < d) : eval 0 f = 0 := by
  have h := isHomogeneous_eval_smul hf (0 : ℂ) 0
  rw [zero_pow (Nat.ne_of_gt hd), zero_mul, zero_smul] at h
  exact h

private lemma lin_natDegree_le (a b : ℂ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact (Polynomial.natDegree_C_mul_le b Polynomial.X).trans Polynomial.natDegree_X_le

private noncomputable def linePoly (f : Forms n) (u v : Vec n) : Polynomial ℂ :=
  aeval (fun i => Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X) f

private lemma linePoly_eval (f : Forms n) (u v : Vec n) (t : ℂ) :
    (linePoly f u v).eval t = eval (u + t • v) f := by
  unfold linePoly
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, aeval_X, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma linePoly_coeff_zero (f : Forms n) (u v : Vec n) :
    (linePoly f u v).coeff 0 = eval u f := by
  rw [Polynomial.coeff_zero_eq_eval_zero, linePoly_eval]
  simp

private lemma linePoly_derivative (f : Forms n) (u v : Vec n) :
    (linePoly f u v).derivative = ∑ i, Polynomial.C (v i) * linePoly (pderiv i f) u v := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp [linePoly]
  | add p q hp hq =>
    rw [show linePoly (p + q) u v = linePoly p u v + linePoly q u v by simp [linePoly, map_add],
      Polynomial.derivative_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [linePoly, map_add, mul_add]
  | mul_X p i hp =>
    have hX : linePoly (X i) u v = Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X := by
      simp [linePoly]
    have hm : linePoly (p * X i) u v = linePoly p u v * linePoly (X i) u v := by
      simp [linePoly, map_mul]
    rw [hm, Polynomial.derivative_mul, hp, hX]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_mul, zero_mul, mul_one, Polynomial.derivative_X,
      pderiv_mul, pderiv_X, Pi.single_apply, Finset.sum_mul]
    have hsplit : ∑ j : Fin (n + 1),
        Polynomial.C (v j) * linePoly (pderiv j p * X i + p * (if i = j then (1 : Forms n) else 0)) u v =
        (∑ j : Fin (n + 1), Polynomial.C (v j) * linePoly (pderiv j p) u v * linePoly (X i) u v) +
        Polynomial.C (v i) * linePoly p u v := by
      have hterm : ∀ j : Fin (n + 1),
          Polynomial.C (v j) * linePoly (pderiv j p * X i + p * (if i = j then (1 : Forms n) else 0)) u v =
          Polynomial.C (v j) * linePoly (pderiv j p) u v * linePoly (X i) u v +
          Polynomial.C (v j) * (linePoly p u v * (if i = j then 1 else 0)) := by
        intro j
        split_ifs with hji
        · subst hji; simp only [linePoly, map_add, map_mul, mul_one]; ring
        · simp only [linePoly, map_mul, mul_zero, add_zero]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsplit]
    have hsm : ∀ j : Fin (n + 1),
        Polynomial.C (v j) * linePoly (pderiv j p) u v *
          (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X) =
        Polynomial.C (v j) * linePoly (pderiv j p) u v * linePoly (X i) u v := by
      intro j; rw [hX]
    simp_rw [hsm]
    ring

private lemma linePoly_coeff_one (f : Forms n) (u v : Vec n) :
    (linePoly f u v).coeff 1 = ∑ i, v i * eval u (pderiv i f) := by
  have h := congr_arg (fun p => p.eval 0) (linePoly_derivative f u v)
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at h
  simp only [zero_add, Nat.cast_zero, mul_one, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, linePoly_eval, zero_smul, add_zero] at h
  exact h

private lemma linePoly_natDegree_le {d : ℕ} {f : Forms n} (hf : f.IsHomogeneous d)
    (u v : Vec n) : (linePoly f u v).natDegree ≤ d := by
  rw [f.as_sum, linePoly, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun m hm => ?_⟩
  change ((aeval (fun i => Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X))
    (monomial m (coeff m f))).natDegree ≤ d
  have hdeg : m.sum (fun _ k => k) = d := isHomogeneous_sum_eq hf (mem_support_iff.mp hm)
  rw [monomial_eq, map_mul, aeval_C, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod, map_prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hle : ∑ i ∈ m.support,
        (aeval (fun j : Fin (n + 1) => Polynomial.C (u j) + Polynomial.C (v j) * Polynomial.X)
          (X i ^ m i : Forms n)).natDegree
      ≤ ∑ i ∈ m.support, m i := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_pow, aeval_X]
    exact Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul_left (m i) (lin_natDegree_le (u i) (v i))).trans (by simp))
  exact hle.trans (le_of_eq hdeg)

private lemma linePoly_coeff_lead {d : ℕ} {f : Forms n} (hf : f.IsHomogeneous d)
    (u v : Vec n) : (linePoly f v u).coeff d = eval u f := by
  rw [f.as_sum, linePoly, map_sum, Polynomial.finset_sum_coeff, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmd : m.sum (fun _ k => k) = d := isHomogeneous_sum_eq hf (mem_support_iff.mp hm)
  rw [monomial_eq, map_mul, aeval_C, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, eval_mul, eval_C]
  congr 1
  have hprod : ∀ (s : Finset (Fin (n + 1))),
      (∏ i ∈ s, (Polynomial.C (v i) + Polynomial.C (u i) * Polynomial.X) ^ m i).coeff
        (∑ i ∈ s, m i) = ∏ i ∈ s, u i ^ m i := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, Finset.prod_cons]
      have hdeg1 : ((Polynomial.C (v a) + Polynomial.C (u a) * Polynomial.X) ^ m a).natDegree ≤ m a :=
        Polynomial.natDegree_pow_le.trans
          ((Nat.mul_le_mul_left (m a) (lin_natDegree_le (v a) (u a))).trans (by simp))
      have hdeg2 : (∏ i ∈ s, (Polynomial.C (v i) + Polynomial.C (u i) * Polynomial.X) ^ m i).natDegree ≤
          ∑ i ∈ s, m i := by
        refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact Polynomial.natDegree_pow_le.trans
          ((Nat.mul_le_mul_left (m i) (lin_natDegree_le (v i) (u i))).trans (by simp))
      have hpow_lead : ∀ (k : ℕ),
          ((Polynomial.C (v a) + Polynomial.C (u a) * Polynomial.X) ^ k).coeff k = u a ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, pow_succ, Polynomial.coeff_mul]
          have hd_k : ((Polynomial.C (v a) + Polynomial.C (u a) * Polynomial.X) ^ k).natDegree ≤ k :=
            Polynomial.natDegree_pow_le.trans
              ((Nat.mul_le_mul_left k (lin_natDegree_le (v a) (u a))).trans (by simp))
          have hd_1 : (Polynomial.C (v a) + Polynomial.C (u a) * Polynomial.X).natDegree ≤ 1 :=
            lin_natDegree_le (v a) (u a)
          rw [Finset.sum_eq_single (k, 1)]
          · rw [ihk]; simp
          · intro x hx hne
            rw [mem_antidiagonal] at hx
            by_cases h1 : k < x.1
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd_k h1), zero_mul]
            · have h2 : 1 < x.2 := by
                rcases x with ⟨x1, x2⟩
                simp only at hx h1 hne ⊢
                by_contra hle2
                exact hne (Prod.ext (by omega) (by omega))
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd_1 h2), mul_zero]
          · intro hnot
            exact False.elim (hnot (mem_antidiagonal.mpr rfl))
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (m a, ∑ i ∈ s, m i)]
      · rw [hpow_lead (m a), ih]
      · intro x hx hne
        rw [mem_antidiagonal] at hx
        by_cases h1 : m a < x.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg1 h1), zero_mul]
        · have h2 : ∑ i ∈ s, m i < x.2 := by
            rcases x with ⟨x1, x2⟩
            simp only at hx h1 hne ⊢
            by_contra hle2
            exact hne (Prod.ext (by omega) (by omega))
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg2 h2), mul_zero]
      · intro hnot
        exact False.elim (hnot (mem_antidiagonal.mpr rfl))
  rw [Finsupp.prod, map_prod]
  simp only [map_pow, aeval_X, eval_prod, eval_pow, eval_X]
  have hsum_eq : ∑ i ∈ m.support, m i = d := hmd
  rw [← hsum_eq]
  exact hprod m.support

private lemma linePoly_coeff_symm {d : ℕ} {f : Forms n} (hf : f.IsHomogeneous d)
    (u v : Vec n) {k : ℕ} (hk : k ≤ d) :
    (linePoly f u v).coeff k = (linePoly f v u).coeff (d - k) := by
  let P : Polynomial ℂ := linePoly f u v
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (d + 1),
    Polynomial.C ((linePoly f v u).coeff (d - j)) * Polynomial.X ^ j
  have hPQ : P = Q := by
    apply Polynomial.funext
    intro t
    by_cases ht : t = 0
    · subst ht
      simp only [P, Q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, linePoly_eval, zero_smul, add_zero]
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.sub_zero, pow_zero, mul_one]
        exact (linePoly_coeff_lead hf u v).symm
      · intro j _ hj; simp [zero_pow hj]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h0
    · simp only [P, Q, linePoly_eval, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hQeval : ∑ j ∈ Finset.range (d + 1), (linePoly f v u).coeff (d - j) * t ^ j =
          t ^ d * (linePoly f v u).eval t⁻¹ := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (linePoly_natDegree_le hf v u)),
          Finset.mul_sum]
        conv_rhs => rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow : t ^ d * (t⁻¹) ^ (d - j) = t ^ j := by
          have : t ^ d = t ^ j * t ^ (d - j) := by rw [← pow_add]; congr 1; omega
          rw [this, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        calc (linePoly f v u).coeff (d - j) * t ^ j
            = (linePoly f v u).coeff (d - j) * (t ^ d * (t⁻¹) ^ (d - j)) := by rw [hpow]
          _ = t ^ d * ((linePoly f v u).coeff (d - j) * (t⁻¹) ^ (d - j)) := by ring
      rw [hQeval, linePoly_eval]
      have hsmul : u + t • v = t • (v + t⁻¹ • u) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, add_comm]
      rw [hsmul, isHomogeneous_eval_smul hf t (v + t⁻¹ • u)]
  have hcoeff := congr_arg (fun p => p.coeff k) hPQ
  simp only [P, Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simpa using hcoeff
  · intro j _ hjk; simp [Ne.symm hjk]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

private lemma eval_add_of_homog1 {f : Forms n} (hf : f.IsHomogeneous 1) (u v : Vec n) :
    eval (u + v) f = eval u f + eval v f := by
  have h1 : (linePoly f u v).eval 1 = eval (u + v) f := by simp [linePoly_eval]
  rw [← h1, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (linePoly_natDegree_le hf u v))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    one_pow, mul_one]
  rw [linePoly_coeff_zero, linePoly_coeff_symm hf u v (by omega)]
  simp [linePoly_coeff_zero]

private lemma eval_add_of_homog2 {f : Forms n} (hf : f.IsHomogeneous 2) (u v : Vec n) :
    eval (u + v) f = eval u f + (∑ i, v i * eval u (pderiv i f)) + eval v f := by
  have h1 : (linePoly f u v).eval 1 = eval (u + v) f := by simp [linePoly_eval]
  rw [← h1, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (linePoly_natDegree_le hf u v))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    one_pow, mul_one]
  rw [linePoly_coeff_zero, linePoly_coeff_one, linePoly_coeff_symm hf u v (by omega)]
  simp [linePoly_coeff_zero]

private lemma eval_add_of_homog3 {f : Forms n} (hf : f.IsHomogeneous 3) (u v : Vec n) :
    eval (u + v) f = eval u f + (∑ i, v i * eval u (pderiv i f)) +
      (∑ i, u i * eval v (pderiv i f)) + eval v f := by
  have h1 : (linePoly f u v).eval 1 = eval (u + v) f := by simp [linePoly_eval]
  rw [← h1, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (linePoly_natDegree_le hf u v))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    one_pow, mul_one]
  rw [linePoly_coeff_zero, linePoly_coeff_one,
    linePoly_coeff_symm hf u v (k := 2) (by omega),
    linePoly_coeff_symm hf u v (k := 3) (by omega)]
  simp [linePoly_coeff_zero, linePoly_coeff_one]

private lemma linePoly_homog3_eval {f : Forms n} (hf : f.IsHomogeneous 3)
    (u v : Vec n) (t : ℂ) :
    eval (u + t • v) f = eval u f + t * (∑ i, v i * eval u (pderiv i f)) +
      t ^ 2 * (∑ i, u i * eval v (pderiv i f)) + t ^ 3 * eval v f := by
  rw [← linePoly_eval,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (linePoly_natDegree_le hf u v))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, mul_one, pow_one]
  rw [linePoly_coeff_zero, linePoly_coeff_one,
    linePoly_coeff_symm hf u v (k := 2) (by omega),
    linePoly_coeff_symm hf u v (k := 3) (by omega)]
  simp only [Nat.reduceSub, linePoly_coeff_one, linePoly_coeff_zero]
  ring

private lemma euler_eval {d : ℕ} {f : Forms n} (hf : f.IsHomogeneous d) (u : Vec n) :
    ∑ i, u i * eval u (pderiv i f) = (d : ℂ) * eval u f := by
  have hpoly : linePoly f u u = (1 + Polynomial.X) ^ d * Polynomial.C (eval u f) := by
    apply Polynomial.funext
    intro t
    simp only [linePoly_eval, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
    have hsm : u + t • u = (1 + t) • u := by rw [add_smul, one_smul]
    rw [hsm, isHomogeneous_eval_smul hf (1 + t) u]
  have h1 := congr_arg (fun p => p.coeff 1) hpoly
  rw [linePoly_coeff_one] at h1
  rw [h1, mul_comm, Polynomial.coeff_C_mul, add_comm (1 : Polynomial ℂ) Polynomial.X, add_pow]
  simp only [one_pow, mul_one, Polynomial.finset_sum_coeff, Polynomial.coeff_mul_C,
    Polynomial.coeff_X_pow]
  rw [mul_comm]
  congr 1
  by_cases h0 : d = 0
  · subst h0; simp
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma isHomogeneous_pderiv {m d : ℕ} {f : MvPolynomial (Fin m) ℂ}
    (hf : f.IsHomogeneous (d + 1)) (i : Fin m) : (pderiv i f).IsHomogeneous d := by
  intro s hs
  rw [coeff_pderiv] at hs
  have hne : coeff (s + Finsupp.single i 1) f ≠ 0 := by
    intro h0; simp [h0] at hs
  have hdeg := isHomogeneous_sum_eq hf hne
  have hsum : (s + Finsupp.single i 1).sum (fun _ k => k) = s.sum (fun _ k => k) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  rw [weight_one_eq_sum]
  omega

private noncomputable def dirDeriv (p : Vec n) (f : Forms n) : Forms n :=
  ∑ j : Fin (n + 1), C (p j) * pderiv j f

private lemma isHomogeneous_dirDeriv {d : ℕ} {f : Forms n} (hf : f.IsHomogeneous (d + 1))
    (p : Vec n) : (dirDeriv p f).IsHomogeneous d := by
  unfold dirDeriv
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  have hC : (C (p j) : Forms n).IsHomogeneous 0 := isHomogeneous_C _ _
  simpa using hC.mul (isHomogeneous_pderiv hf j)

private lemma eval_dirDeriv (p : Vec n) (f : Forms n) (x : Vec n) :
    eval x (dirDeriv p f) = ∑ j, p j * eval x (pderiv j f) := by
  simp [dirDeriv, map_sum, map_mul]

private lemma zero_mem_of_cone {S : Set (Vec n)} (hS : ProjectiveCone S) : (0 : Vec n) ∈ S := by
  rcases hS.1 with ⟨x, hx, _⟩
  simpa using hS.2.1 x hx 0

private lemma vanishesOn_of_secant {S : Set (Vec n)} (hS : ProjectiveCone S)
    {g : Forms n} (hg : SecantEquation S g) : VanishesOn S g := by
  intro u hu
  have := hg u hu 0 (zero_mem_of_cone hS)
  simpa using this

private lemma homogeneousComponent_eq_zero_of_ne {d k : ℕ} {f : Forms n}
    (hf : f.IsHomogeneous d) (hne : k ≠ d) : homogeneousComponent k f = 0 := by
  apply MvPolynomial.ext; intro s
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with h
  · by_contra h0; exact hne (by rw [← h, degree_eq_sum, isHomogeneous_sum_eq hf h0])
  · rfl

private lemma homogeneousComponent_mul_of_isHomogeneous {d m : ℕ} {f h : Forms n}
    (hf : f.IsHomogeneous d) :
    homogeneousComponent (d + m) (f * h) = f * homogeneousComponent m h := by
  apply MvPolynomial.ext; intro s
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  simp_rw [coeff_homogeneousComponent]
  by_cases hs : s.sum (fun _ r => r) = d + m
  · rw [degree_eq_sum, if_pos hs]
    refine Finset.sum_congr rfl fun uv huv => ?_
    by_cases h1 : coeff uv.1 f = 0
    · simp [h1]
    · have hu : uv.1.sum (fun _ r => r) = d := isHomogeneous_sum_eq hf h1
      have hv : uv.2.sum (fun _ r => r) = m := by
        have hadd : uv.1 + uv.2 = s := mem_antidiagonal.mp huv
        rw [← hadd, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hu] at hs
        omega
      rw [degree_eq_sum, if_pos hv]
  · rw [degree_eq_sum, if_neg hs]
    symm
    refine Finset.sum_eq_zero fun uv huv => ?_
    by_cases h1 : coeff uv.1 f = 0
    · simp [h1]
    · have hu : uv.1.sum (fun _ r => r) = d := isHomogeneous_sum_eq hf h1
      have hne : uv.2.sum (fun _ r => r) ≠ m := by
        intro hv; apply hs
        have hadd : uv.1 + uv.2 = s := mem_antidiagonal.mp huv
        rw [← hadd, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hu, hv]
      rw [degree_eq_sum, if_neg hne, mul_zero]

private lemma homogeneousComponent_mul_eq (k : ℕ) (a b : Forms n) :
    homogeneousComponent k (a * b) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, homogeneousComponent x.1 a * homogeneousComponent x.2 b := by
  apply MvPolynomial.ext; intro s
  rw [coeff_homogeneousComponent, coeff_sum]
  simp_rw [coeff_mul, coeff_homogeneousComponent]
  by_cases hs : s.sum (fun _ r => r) = k
  · rw [degree_eq_sum, if_pos hs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun uv huv => ?_
    have huv_sum : uv.1.sum (fun _ r => r) + uv.2.sum (fun _ r => r) = k := by
      have hadd : uv.1 + uv.2 = s := mem_antidiagonal.mp huv
      rw [← hadd, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hs
      exact hs
    rw [Finset.sum_eq_single (uv.1.sum (fun _ r => r), uv.2.sum (fun _ r => r))]
    · simp [degree_eq_sum]
    · intro x _ hne
      simp only [degree_eq_sum]
      by_cases ha1 : uv.1.sum (fun _ r => r) = x.1
      · have ha2 : uv.2.sum (fun _ r => r) ≠ x.2 := fun ha2 => hne (Prod.ext ha1.symm ha2.symm)
        simp [ha1, ha2]
      · simp [ha1]
    · intro hnot; exact absurd (mem_antidiagonal.mpr huv_sum) hnot
  · rw [degree_eq_sum, if_neg hs]
    symm
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun uv huv => ?_
    have hxsum : x.1 + x.2 = k := mem_antidiagonal.mp hx
    have huv_eq : uv.1 + uv.2 = s := mem_antidiagonal.mp huv
    simp only [degree_eq_sum]
    by_cases ha1 : uv.1.sum (fun _ r => r) = x.1
    · have ha2 : uv.2.sum (fun _ r => r) ≠ x.2 := by
        intro ha2; apply hs
        rw [← huv_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ha1, ha2, hxsum]
      simp [ha1, ha2]
    · simp [ha1]

private lemma homogComponent_top_ne_zero {h : Forms n} (hh : h ≠ 0) :
    homogeneousComponent h.totalDegree h ≠ 0 := by
  intro h0
  have hsup : h.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro he; exact hh (support_eq_empty.mp he))
  obtain ⟨s, hs, hdeg⟩ := Finset.exists_mem_eq_sup' hsup (fun s => s.sum fun _ k => k)
  have hseq : s.sum (fun _ k => k) = h.totalDegree := by
    rw [← hdeg]
    simp [totalDegree, Finset.sup'_eq_sup]
  have hcs : coeff s (homogeneousComponent h.totalDegree h) = coeff s h := by
    rw [coeff_homogeneousComponent, degree_eq_sum, if_pos hseq]
  rw [h0, coeff_zero] at hcs
  exact (mem_support_iff.mp hs) hcs.symm

private lemma homog_le_totalDegree_of_dvd {d : ℕ} {f g : Forms n}
    (hf : f.IsHomogeneous d) (hne : f ≠ 0) (hdvd : f ∣ g) (hg : g ≠ 0) : d ≤ g.totalDegree := by
  rcases hdvd with ⟨h, rfl⟩
  have hh : h ≠ 0 := by rintro rfl; exact hg (by simp)
  let m := h.totalDegree
  have hcomp_ne : homogeneousComponent m h ≠ 0 := homogComponent_top_ne_zero hh
  have hprod_ne : f * homogeneousComponent m h ≠ 0 := mul_ne_zero hne hcomp_ne
  have hprod_eq : homogeneousComponent (d + m) (f * h) = f * homogeneousComponent m h :=
    homogeneousComponent_mul_of_isHomogeneous hf
  have hle : d + m ≤ (f * h).totalDegree := by
    by_contra hlt
    push_neg at hlt
    have h0 := homogeneousComponent_eq_zero (d + m) (f * h) hlt
    rw [hprod_eq] at h0
    exact hprod_ne h0
  omega

private lemma homogeneousComponent_mul_max {i j : ℕ} {a b : Forms n}
    (ha_gt : ∀ k, i < k → homogeneousComponent k a = 0)
    (hb_gt : ∀ k, j < k → homogeneousComponent k b = 0) :
    homogeneousComponent (i + j) (a * b) = homogeneousComponent i a * homogeneousComponent j b := by
  rw [homogeneousComponent_mul_eq]
  refine Finset.sum_eq_single (i, j) ?_ ?_
  · intro x hx hne
    have hx' : x.1 + x.2 = i + j := mem_antidiagonal.mp hx
    by_cases h1 : i < x.1
    · rw [ha_gt x.1 h1, zero_mul]
    · have h2 : j < x.2 := by
        rcases x with ⟨x1, x2⟩
        simp only at hx' h1 hne ⊢
        by_contra hle2
        exact hne (Prod.ext (by omega) (by omega))
      rw [hb_gt x.2 h2, mul_zero]
  · intro h; exact False.elim (h (mem_antidiagonal.mpr rfl))

private lemma homogeneousComponent_mul_min {i j : ℕ} {a b : Forms n}
    (ha_lt : ∀ k, k < i → homogeneousComponent k a = 0)
    (hb_lt : ∀ k, k < j → homogeneousComponent k b = 0) :
    homogeneousComponent (i + j) (a * b) = homogeneousComponent i a * homogeneousComponent j b := by
  rw [homogeneousComponent_mul_eq]
  refine Finset.sum_eq_single (i, j) ?_ ?_
  · intro x hx hne
    have hx' : x.1 + x.2 = i + j := mem_antidiagonal.mp hx
    by_cases h1 : x.1 < i
    · rw [ha_lt x.1 h1, zero_mul]
    · have h2 : x.2 < j := by
        rcases x with ⟨x1, x2⟩
        simp only at hx' h1 hne ⊢
        by_contra hge2
        exact hne (Prod.ext (by omega) (by omega))
      rw [hb_lt x.2 h2, mul_zero]
  · intro h; exact False.elim (h (mem_antidiagonal.mpr rfl))

private lemma isHomogeneous_of_mul_homog {d : ℕ} {f a b : Forms n}
    (hf : f.IsHomogeneous d) (hne : f ≠ 0) (hmul : f = a * b) :
    ∃ i j, i + j = d ∧ a.IsHomogeneous i ∧ b.IsHomogeneous j := by
  have ha : a ≠ 0 := by rintro rfl; exact hne (by simp [hmul])
  have hb : b ≠ 0 := by rintro rfl; exact hne (by simp [hmul])
  let Sa := (Finset.range (a.totalDegree + 1)).filter (fun i => homogeneousComponent i a ≠ 0)
  let Sb := (Finset.range (b.totalDegree + 1)).filter (fun j => homogeneousComponent j b ≠ 0)
  have hSa_ne : Sa.Nonempty := ⟨a.totalDegree,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), homogComponent_top_ne_zero ha⟩⟩
  have hSb_ne : Sb.Nonempty := ⟨b.totalDegree,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), homogComponent_top_ne_zero hb⟩⟩
  let imax := Sa.max' hSa_ne
  let imin := Sa.min' hSa_ne
  let jmax := Sb.max' hSb_ne
  let jmin := Sb.min' hSb_ne
  have ha_max : homogeneousComponent imax a ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem Sa hSa_ne)).2
  have ha_min : homogeneousComponent imin a ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem Sa hSa_ne)).2
  have hb_max : homogeneousComponent jmax b ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem Sb hSb_ne)).2
  have hb_min : homogeneousComponent jmin b ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem Sb hSb_ne)).2
  have ha_zero_gt : ∀ i, imax < i → homogeneousComponent i a = 0 := by
    intro i hi
    by_cases hle : i ≤ a.totalDegree
    · by_contra hne0
      have hmem : i ∈ Sa := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne0⟩
      exact absurd (Finset.le_max' Sa i hmem) (by omega)
    · exact homogeneousComponent_eq_zero i a (by omega)
  have hb_zero_gt : ∀ j, jmax < j → homogeneousComponent j b = 0 := by
    intro j hj
    by_cases hle : j ≤ b.totalDegree
    · by_contra hne0
      have hmem : j ∈ Sb := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne0⟩
      exact absurd (Finset.le_max' Sb j hmem) (by omega)
    · exact homogeneousComponent_eq_zero j b (by omega)
  have ha_zero_lt : ∀ i, i < imin → homogeneousComponent i a = 0 := by
    intro i hi
    by_contra hne0
    have himin_le : imin ≤ a.totalDegree :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem Sa hSa_ne)).1)
    have hmem : i ∈ Sa := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne0⟩
    exact absurd (Finset.min'_le Sa i hmem) (by omega)
  have hb_zero_lt : ∀ j, j < jmin → homogeneousComponent j b = 0 := by
    intro j hj
    by_contra hne0
    have hjmin_le : jmin ≤ b.totalDegree :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem Sb hSb_ne)).1)
    have hmem : j ∈ Sb := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne0⟩
    exact absurd (Finset.min'_le Sb j hmem) (by omega)
  have hmax_eq : imax + jmax = d := by
    have hcomp : homogeneousComponent (imax + jmax) f =
        homogeneousComponent imax a * homogeneousComponent jmax b := by
      rw [hmul]; exact homogeneousComponent_mul_max ha_zero_gt hb_zero_gt
    by_contra hne_d
    have h0 : homogeneousComponent (imax + jmax) f = 0 := homogeneousComponent_eq_zero_of_ne hf hne_d
    rw [hcomp] at h0
    exact (mul_ne_zero ha_max hb_max) h0
  have hmin_eq : imin + jmin = d := by
    have hcomp : homogeneousComponent (imin + jmin) f =
        homogeneousComponent imin a * homogeneousComponent jmin b := by
      rw [hmul]; exact homogeneousComponent_mul_min ha_zero_lt hb_zero_lt
    by_contra hne_d
    have h0 : homogeneousComponent (imin + jmin) f = 0 := homogeneousComponent_eq_zero_of_ne hf hne_d
    rw [hcomp] at h0
    exact (mul_ne_zero ha_min hb_min) h0
  have hle_a : imin ≤ imax := Finset.min'_le Sa imax (Finset.max'_mem Sa hSa_ne)
  have hle_b : jmin ≤ jmax := Finset.min'_le Sb jmax (Finset.max'_mem Sb hSb_ne)
  have ha_eq : a = homogeneousComponent imax a := by
    conv_lhs => rw [← sum_homogeneousComponent a]
    refine Finset.sum_eq_single imax ?_ ?_
    · intro i _ hne_i
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · exact ha_zero_lt i (by omega)
      · exact ha_zero_gt i hgt
    · intro hnot
      have himax_le : imax ≤ a.totalDegree :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem Sa hSa_ne)).1)
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hb_eq : b = homogeneousComponent jmax b := by
    conv_lhs => rw [← sum_homogeneousComponent b]
    refine Finset.sum_eq_single jmax ?_ ?_
    · intro j _ hne_j
      rcases lt_or_gt_of_ne hne_j with hlt | hgt
      · exact hb_zero_lt j (by omega)
      · exact hb_zero_gt j hgt
    · intro hnot
      have hjmax_le : jmax ≤ b.totalDegree :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem Sb hSb_ne)).1)
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  exact ⟨imax, jmax, hmax_eq, ha_eq ▸ homogeneousComponent_isHomogeneous imax a,
    hb_eq ▸ homogeneousComponent_isHomogeneous jmax b⟩

private noncomputable def shift (w : Vec n) (f : Forms n) : Forms n :=
  aeval (fun i => C (w i) + X i) f

private lemma eval_shift (w x : Vec n) (f : Forms n) :
    eval x (shift w f) = eval (x + w) f := by
  unfold shift
  induction f using MvPolynomial.induction_on with
  | C c => simp [aeval_C]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, aeval_X, map_add, eval_C, eval_X, map_mul, eval_X]
    simp [Pi.add_apply, add_comm]

private lemma secant_mul {S : Set (Vec n)} (hS : ProjectiveCone S) {a b : Forms n}
    (h : SecantEquation S (a * b)) : SecantEquation S a ∨ SecantEquation S b := by
  by_contra hnot
  unfold SecantEquation at hnot
  push Not at hnot
  rcases hnot with ⟨⟨u1, hu1, v1, hv1, ha1⟩, ⟨u2, hu2, v2, hv2, hb2⟩⟩
  have hprod : VanishesOn S (shift u1 a * shift u2 b) := by
    intro v hv
    simp only [map_mul, eval_shift]
    have hv' : VanishesOn S (shift v a * shift v b) := by
      intro u hu
      simp only [map_mul, eval_shift]
      have := h u hu v hv
      simpa [map_mul] using this
    rcases hS.2.2.2 _ _ hv' with hva | hvb
    · have h0 := hva u1 hu1
      simp only [eval_shift] at h0
      rw [add_comm v u1, h0, zero_mul]
    · have h0 := hvb u2 hu2
      simp only [eval_shift] at h0
      rw [add_comm v u2, h0, mul_zero]
  rcases hS.2.2.2 _ _ hprod with ha0 | hb0
  · have := ha0 v1 hv1
    simp only [eval_shift] at this
    rw [add_comm v1 u1] at this
    exact ha1 this
  · have := hb0 v2 hv2
    simp only [eval_shift] at this
    rw [add_comm v2 u2] at this
    exact hb2 this

private lemma linear_vanishes_zero {S : Set (Vec n)} (hS : ProjectiveCone S)
    {f : Forms n} (hf : f.IsHomogeneous 3) (hirr : Irreducible f)
    (hsec : ∀ g : Forms n, SecantEquation S g ↔ f ∣ g)
    (c : Fin (n + 1) → ℂ) (hc : VanishesOn S (∑ i, C (c i) * X i)) :
    ∀ i, c i = 0 := by
  let L : Forms n := ∑ i, C (c i) * X i
  have hLhom : L.IsHomogeneous 1 := by
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa using (isHomogeneous_C (Fin (n + 1)) (c i)).mul (isHomogeneous_X ℂ i)
  have hLsec : SecantEquation S L := by
    intro u hu v hv
    rw [eval_add_of_homog1 hLhom u v, hc u hu, hc v hv, add_zero]
  have hdvd : f ∣ L := (hsec L).mp hLsec
  have hLzero : L = 0 := by
    by_contra hne
    have hle : 3 ≤ L.totalDegree := homog_le_totalDegree_of_dvd hf hirr.ne_zero hdvd hne
    have hLdeg : L.totalDegree ≤ 1 := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      simp [totalDegree_C, totalDegree_X]
    omega
  intro i
  have := congr_arg (fun p => eval (Pi.single i 1) p) hLzero
  simp [L, map_sum, Pi.single_apply] at this
  exact this

private lemma forward {S : Set (Vec n)} (hS : ProjectiveCone S) (hC : CubicSecant S) :
    SingularCubic S ∧ ∃ p ∈ S, p ≠ 0 ∧ FullInnerProjection S p := by
  rcases hC with ⟨f, hf, hirr, hsec⟩
  have hf_ne : f ≠ 0 := hirr.ne_zero
  have hf_sec : SecantEquation S f := (hsec f).mpr dvd_rfl
  have hf_van : VanishesOn S f := vanishesOn_of_secant hS hf_sec
  have hsing : ∀ i, VanishesOn S (pderiv i f) := by
    intro i u hu
    have hlin : VanishesOn S (∑ j, C (eval u (pderiv j f)) * X j) := by
      intro v hv
      have hzero : linePoly f u v = 0 := Polynomial.funext fun t => by
        rw [linePoly_eval, Polynomial.eval_zero]
        exact hf_sec u hu (t • v) (hS.2.1 v hv t)
      have hcoeff1 := congr_arg (fun p => p.coeff 1) hzero
      rw [linePoly_coeff_one, Polynomial.coeff_zero] at hcoeff1
      simpa [map_sum, map_mul, mul_comm] using hcoeff1
    exact linear_vanishes_zero hS hf hirr hsec (fun j => eval u (pderiv j f)) hlin i
  have hex_p : ∃ p ∈ S, dirDeriv p f ≠ 0 := by
    by_contra hnot
    push_neg at hnot
    have hp_zero : ∀ j, pderiv j f = 0 := by
      intro j
      apply eq_zero_of_eval_eq_zero
      intro w
      have hlin : VanishesOn S (∑ k, C (eval w (pderiv k f)) * X k) := by
        intro p hp
        have := congr_arg (eval w) (hnot p hp)
        rw [eval_dirDeriv, map_zero] at this
        simpa [map_sum, map_mul, mul_comm] using this
      exact linear_vanishes_zero hS hf hirr hsec (fun k => eval w (pderiv k f)) hlin j
    have hf0 : f = 0 := by
      apply eq_zero_of_eval_eq_zero
      intro u
      have he := euler_eval hf u
      simp [hp_zero] at he
      exact he
    exact hf_ne hf0
  rcases hex_p with ⟨p, hpS, hDp_ne⟩
  have hp_ne : p ≠ 0 := by
    rintro rfl
    apply hDp_ne
    simp [dirDeriv]
  have hDp_hom : (dirDeriv p f).IsHomogeneous 2 := isHomogeneous_dirDeriv hf p
  have hDp_van : VanishesOn S (dirDeriv p f) := by
    intro u hu
    rw [eval_dirDeriv]
    simp [hsing _ u hu]
  have hex_i : ∃ i, pderiv i (dirDeriv p f) ≠ 0 := by
    by_contra hnot
    push_neg at hnot
    apply hDp_ne
    apply eq_zero_of_eval_eq_zero
    intro u
    have he := euler_eval hDp_hom u
    simp [hnot] at he
    exact he
  rcases hex_i with ⟨i0, hi0_ne⟩
  let ℓ : Forms n := pderiv i0 (dirDeriv p f)
  have hℓ_hom : ℓ.IsHomogeneous 1 := isHomogeneous_pderiv hDp_hom i0
  have hℓ_not_van : ¬ VanishesOn S ℓ := by
    intro hvan
    have hℓ_sec : SecantEquation S ℓ := by
      intro u hu v hv
      rw [eval_add_of_homog1 hℓ_hom u v, hvan u hu, hvan v hv, add_zero]
    have hdvd : f ∣ ℓ := (hsec ℓ).mp hℓ_sec
    have hle : 3 ≤ ℓ.totalDegree := homog_le_totalDegree_of_dvd hf hf_ne hdvd hi0_ne
    have hℓdeg : ℓ.totalDegree = 1 := hℓ_hom.totalDegree hi0_ne
    omega
  have hfull : FullInnerProjection S p := by
    suffices hrec : ∀ (k : ℕ) (g : Forms n), g.totalDegree ≤ k →
        (∀ u ∈ S, ∀ v ∈ S, ∀ t : ℂ, eval (u + v + t • p) g = 0) → g = 0 by
      intro g hg
      exact hrec g.totalDegree g le_rfl hg
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro g hgdeg hg
      by_cases hg0 : g = 0
      · exact hg0
      have hg_sec : SecantEquation S g := fun u hu v hv => by
        simpa using hg u hu v hv 0
      rcases (hsec g).mp hg_sec with ⟨h, rfl⟩
      have hh_ne : h ≠ 0 := by rintro rfl; exact hg0 (by simp)
      have hh_lt : h.totalDegree < k := by
        have hcomp_ne : homogeneousComponent h.totalDegree h ≠ 0 := homogComponent_top_ne_zero hh_ne
        have hprod_eq : homogeneousComponent (3 + h.totalDegree) (f * h) =
            f * homogeneousComponent h.totalDegree h :=
          homogeneousComponent_mul_of_isHomogeneous hf
        have hle : 3 + h.totalDegree ≤ (f * h).totalDegree := by
          by_contra hlt
          push_neg at hlt
          have h0 := homogeneousComponent_eq_zero (3 + h.totalDegree) (f * h) hlt
          rw [hprod_eq] at h0
          exact (mul_ne_zero hf_ne hcomp_ne) h0
        omega
      have hf_shift_eval : ∀ u ∈ S, ∀ v ∈ S, ∀ t : ℂ,
          eval (u + v + t • p) f = t * eval (u + v) (dirDeriv p f) := by
        intro u hu v hv t
        rw [linePoly_homog3_eval hf (u + v) p t, hf_sec u hu v hv, zero_add]
        simp [hsing _ p hpS, hf_van p hpS, eval_dirDeriv]
      have hDp_h_zero : ∀ u ∈ S, ∀ v ∈ S, ∀ t : ℂ,
          eval (u + v) (dirDeriv p f) * eval (u + v + t • p) h = 0 := by
        intro u hu v hv t
        by_cases hc : eval (u + v) (dirDeriv p f) = 0
        · rw [hc, zero_mul]
        · have hpt : ∀ s : ℂ, s ≠ 0 → eval (u + v + s • p) h = 0 := by
            intro s hs
            have h0 := hg u hu v hv s
            rw [map_mul, hf_shift_eval u hu v hv s, mul_assoc] at h0
            exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hs)).resolve_left hc
          have hpoly : linePoly h (u + v) p = 0 := by
            have hxp : Polynomial.X * linePoly h (u + v) p = 0 := by
              apply Polynomial.funext
              intro s
              rw [Polynomial.eval_mul, Polynomial.eval_X, linePoly_eval, Polynomial.eval_zero]
              by_cases hs : s = 0
              · rw [hs, zero_mul]
              · rw [hpt s hs, mul_zero]
            exact (mul_eq_zero.mp hxp).resolve_left Polynomial.X_ne_zero
          have he := congr_arg (fun q => q.eval t) hpoly
          rw [linePoly_eval, Polynomial.eval_zero] at he
          rw [he, mul_zero]
      have hℓ_h_zero : ∀ u ∈ S, ∀ v ∈ S, ∀ t : ℂ,
          eval u ℓ * eval (u + v + t • p) h = 0 := by
        intro u hu v hv t
        have hvan_v : VanishesOn S (shift u (dirDeriv p f) * shift (u + t • p) h) := by
          intro w hw
          simp only [map_mul, eval_shift]
          have he1 : w + u = u + w := add_comm w u
          have he2 : w + (u + t • p) = u + w + t • p := by abel
          rw [he1, he2]
          exact hDp_h_zero u hu w hw t
        rcases hS.2.2.2 _ _ hvan_v with h1 | h2
        · have hlin : VanishesOn S (∑ j, C (eval u (pderiv j (dirDeriv p f))) * X j) := by
            intro w hw
            have h0 := h1 w hw
            simp only [eval_shift, add_comm w u] at h0
            rw [eval_add_of_homog2 hDp_hom u w, hDp_van u hu, hDp_van w hw, zero_add, add_zero] at h0
            simpa [map_sum, map_mul, mul_comm] using h0
          have hi0 := linear_vanishes_zero hS hf hirr hsec
            (fun j => eval u (pderiv j (dirDeriv p f))) hlin i0
          change eval u ℓ * _ = 0
          rw [hi0, zero_mul]
        · have h0 := h2 v hv
          simp only [eval_shift] at h0
          have he2 : v + (u + t • p) = u + v + t • p := by abel
          rw [he2] at h0
          rw [h0, mul_zero]
      have hh_zero_all : ∀ u ∈ S, ∀ v ∈ S, ∀ t : ℂ, eval (u + v + t • p) h = 0 := by
        intro u hu v hv t
        have hvan_u : VanishesOn S (ℓ * shift (v + t • p) h) := by
          intro w hw
          simp only [map_mul, eval_shift]
          have he : w + (v + t • p) = w + v + t • p := by abel
          rw [he]
          exact hℓ_h_zero w hw v hv t
        rcases hS.2.2.2 _ _ hvan_u with h1 | h2
        · exact absurd h1 hℓ_not_van
        · have h0 := h2 u hu
          simp only [eval_shift] at h0
          have he : u + (v + t • p) = u + v + t • p := by abel
          rwa [he] at h0
      exact False.elim (hh_ne (ih h.totalDegree hh_lt h le_rfl hh_zero_all))
  exact ⟨⟨f, hf, hf_ne, hsing⟩, p, hpS, hp_ne, hfull⟩

private lemma pseudo_div_linear {R : Type*} [CommRing R] (Q C₀ : R) (G : Polynomial R) :
    ∃ (d : ℕ) (H : Polynomial R) (r : R),
      Polynomial.C (Q ^ d) * G = (Polynomial.C Q * Polynomial.X + Polynomial.C C₀) * H +
        Polynomial.C r := by
  suffices h : ∀ (m : ℕ) (G : Polynomial R), G.natDegree ≤ m →
      ∃ (d : ℕ) (H : Polynomial R) (r : R),
        Polynomial.C (Q ^ d) * G = (Polynomial.C Q * Polynomial.X + Polynomial.C C₀) * H +
          Polynomial.C r by
    exact h G.natDegree G le_rfl
  intro m
  induction m with
  | zero =>
    intro G hG
    refine ⟨0, 0, G.coeff 0, ?_⟩
    simp only [pow_zero, map_one, one_mul, mul_zero, zero_add]
    exact Polynomial.eq_C_of_natDegree_le_zero hG
  | succ m ih =>
    intro G hG
    by_cases hle : G.natDegree ≤ m
    · exact ih G hle
    have hdeg : G.natDegree = m + 1 := by omega
    let a := G.coeff (m + 1)
    let G' := G - Polynomial.C a * Polynomial.X ^ (m + 1)
    have hG'_deg : G'.natDegree ≤ m := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [G', Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
      by_cases hkm : k = m + 1
      · subst hkm; simp [a]
      · simp only [if_neg hkm, sub_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    let G'' := Polynomial.C Q * G' - Polynomial.C (a * C₀) * Polynomial.X ^ m
    have hG''_deg : G''.natDegree ≤ m := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le Q G').trans hG'_deg
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le m)
    rcases ih G'' hG''_deg with ⟨d', H', r, hstep⟩
    refine ⟨d' + 1, Polynomial.C (Q ^ d' * a) * Polynomial.X ^ m + H', r, ?_⟩
    have hdecomp : Polynomial.C Q * G =
        (Polynomial.C Q * Polynomial.X + Polynomial.C C₀) *
          (Polynomial.C a * Polynomial.X ^ m) + G'' := by
      have hGeq : G = Polynomial.C a * Polynomial.X ^ (m + 1) + G' := by simp [G']
      rw [hGeq]
      simp only [G'', map_mul, pow_succ]
      ring
    calc Polynomial.C (Q ^ (d' + 1)) * G
        = Polynomial.C (Q ^ d') * (Polynomial.C Q * G) := by
          rw [pow_succ, map_mul, mul_assoc]
      _ = Polynomial.C (Q ^ d') * ((Polynomial.C Q * Polynomial.X + Polynomial.C C₀) *
            (Polynomial.C a * Polynomial.X ^ m) + G'') := by rw [hdecomp]
      _ = (Polynomial.C Q * Polynomial.X + Polynomial.C C₀) *
            (Polynomial.C (Q ^ d' * a) * Polynomial.X ^ m) +
            Polynomial.C (Q ^ d') * G'' := by simp only [map_mul]; ring
      _ = (Polynomial.C Q * Polynomial.X + Polynomial.C C₀) *
            (Polynomial.C (Q ^ d' * a) * Polynomial.X ^ m) +
            ((Polynomial.C Q * Polynomial.X + Polynomial.C C₀) * H' + Polynomial.C r) := by
          rw [hstep]
      _ = (Polynomial.C Q * Polynomial.X + Polynomial.C C₀) *
            (Polynomial.C (Q ^ d' * a) * Polynomial.X ^ m + H') + Polynomial.C r := by ring

private lemma change_coords_equiv (p : Vec n) (hp : p ≠ 0) :
    ∃ (L : Vec n ≃ₗ[ℂ] Vec n), L (Pi.single 0 1) = p := by
  have hex : ∃ i0 : Fin (n + 1), p i0 ≠ 0 := by
    by_contra h; push_neg at h; exact hp (funext h)
  rcases hex with ⟨i0, hi0⟩
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i0
  let toFun : Vec n → Vec n := fun x =>
    x 0 • p + ∑ i : Fin n, x i.succ • Pi.single (σ i.succ) (1 : ℂ)
  let invFun : Vec n → Vec n := fun y =>
    Fin.cases (y i0 / p i0) (fun i => y (σ i.succ) - (y i0 / p i0) * p (σ i.succ))
  have hσ_succ_ne : ∀ i : Fin n, σ i.succ ≠ i0 := by
    intro i h
    exact Fin.succ_ne_zero i (σ.injective (h.trans (Equiv.swap_apply_left 0 i0).symm))
  have htoFun_i0 : ∀ x : Vec n, toFun x i0 = x 0 * p i0 := by
    intro x
    simp only [toFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hsum0 : ∑ i : Fin n, x i.succ * (Pi.single (σ i.succ) (1 : ℂ) : Vec n) i0 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [Pi.single_eq_of_ne (Ne.symm (hσ_succ_ne i)), mul_zero]
    rw [hsum0, add_zero]
  have htoFun_succ : ∀ (x : Vec n) (i : Fin n),
      toFun x (σ i.succ) = x 0 * p (σ i.succ) + x i.succ := by
    intro x i
    simp only [toFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : σ i.succ ≠ σ j.succ := fun h => hji (Fin.succ_injective n (σ.injective h)).symm
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let L : Vec n ≃ₗ[ℂ] Vec n :=
    { toFun := toFun
      invFun := invFun
      map_add' := fun x y => by
        ext j
        simp only [toFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c x => by
        ext j
        simp only [toFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          RingHom.id_apply, mul_add, Finset.mul_sum, mul_assoc]
      left_inv := fun x => by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp only [invFun, Fin.cases_zero, htoFun_i0]; field_simp [hi0]
        · intro i; simp only [invFun, Fin.cases_succ, htoFun_i0, htoFun_succ]; field_simp [hi0]; ring
      right_inv := fun y => by
        ext j
        have hcase : j = i0 ∨ ∃ i : Fin n, j = σ i.succ := by
          obtain ⟨k, hk⟩ := σ.surjective j
          revert hk
          refine Fin.cases ?_ ?_ k
          · intro hk; left; rw [← hk]; exact Equiv.swap_apply_left 0 i0
          · intro i hk; right; exact ⟨i, hk.symm⟩
        rcases hcase with rfl | ⟨i, rfl⟩
        · rw [htoFun_i0]; simp only [invFun, Fin.cases_zero]; field_simp [hi0]
        · rw [htoFun_succ]; simp only [invFun, Fin.cases_zero, Fin.cases_succ]; ring }
  refine ⟨L, ?_⟩
  change toFun (Pi.single 0 1) = p
  simp [toFun]

private noncomputable def polyOfLinear (L : Vec n →ₗ[ℂ] Vec n) : Forms n →ₐ[ℂ] Forms n :=
  aeval (fun j => ∑ k : Fin (n + 1), C (L (Pi.single k 1) j) * X k)

private lemma eval_polyOfLinear (L : Vec n →ₗ[ℂ] Vec n) (x : Vec n) (f : Forms n) :
    eval x (polyOfLinear L f) = eval (L x) f := by
  unfold polyOfLinear
  induction f using MvPolynomial.induction_on with
  | C c => simp [aeval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, aeval_X, map_sum, map_mul, eval_X]
    congr 1
    have hx : x = ∑ k : Fin (n + 1), x k • Pi.single k (1 : ℂ) := by
      ext m; simp [Pi.single_apply]
    conv_rhs => rw [hx]
    rw [map_sum]
    simp [Finset.sum_apply, mul_comm]

private lemma polyOfLinear_comp_eq (L1 L2 : Vec n →ₗ[ℂ] Vec n) (f : Forms n) :
    polyOfLinear L1 (polyOfLinear L2 f) = polyOfLinear (L2.comp L1) f := by
  have h0 : polyOfLinear L1 (polyOfLinear L2 f) - polyOfLinear (L2.comp L1) f = 0 :=
    eq_zero_of_eval_eq_zero fun x => by simp [map_sub, eval_polyOfLinear]
  exact sub_eq_zero.mp h0

private lemma polyOfLinear_id (f : Forms n) :
    polyOfLinear (LinearMap.id : Vec n →ₗ[ℂ] Vec n) f = f := by
  have h0 : polyOfLinear (LinearMap.id : Vec n →ₗ[ℂ] Vec n) f - f = 0 :=
    eq_zero_of_eval_eq_zero fun x => by simp [map_sub, eval_polyOfLinear]
  exact sub_eq_zero.mp h0

private noncomputable def algEquivOfLinear (L : Vec n ≃ₗ[ℂ] Vec n) : Forms n ≃ₐ[ℂ] Forms n :=
  AlgEquiv.ofAlgHom (polyOfLinear L.toLinearMap) (polyOfLinear L.symm.toLinearMap)
    (by ext f; simp [polyOfLinear_comp_eq, polyOfLinear_id])
    (by ext f; simp [polyOfLinear_comp_eq, polyOfLinear_id])

private lemma isHomogeneous_polyOfLinear (L : Vec n →ₗ[ℂ] Vec n) {d : ℕ} {f : Forms n}
    (hf : f.IsHomogeneous d) : (polyOfLinear L f).IsHomogeneous d := by
  have hg : ∀ j : Fin (n + 1), (∑ k : Fin (n + 1), C (L (Pi.single k 1) j) * X k).IsHomogeneous 1 := by
    intro j
    refine IsHomogeneous.sum _ _ _ fun k _ => ?_
    simpa using (isHomogeneous_C (Fin (n + 1)) (L (Pi.single k 1) j)).mul (isHomogeneous_X ℂ k)
  simpa [polyOfLinear] using hf.aeval (g := fun j => ∑ k, C (L (Pi.single k 1) j) * X k) hg

private lemma finSuccEquiv_coeff_isHomogeneous {d : ℕ} {f : Forms n}
    (hf : f.IsHomogeneous d) {k : ℕ} (hk : k ≤ d) :
    ((finSuccEquiv ℂ n f).coeff k).IsHomogeneous (d - k) := by
  intro m hm
  rw [finSuccEquiv_coeff_coeff] at hm
  have hdeg := isHomogeneous_sum_eq hf hm
  have hsum : (m.cons k).sum (fun _ r => r) = k + m.sum (fun _ r => r) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fin.sum_univ_succ]
    simp
  rw [weight_one_eq_sum]
  omega

private lemma finSuccEquiv_coeff_eq_zero_of_gt {d : ℕ} {f : Forms n}
    (hf : f.IsHomogeneous d) {k : ℕ} (hk : d < k) :
    (finSuccEquiv ℂ n f).coeff k = 0 := by
  ext m
  rw [finSuccEquiv_coeff_coeff, coeff_zero]
  by_contra hne
  have hdeg := isHomogeneous_sum_eq hf hne
  have hsum : (m.cons k).sum (fun _ r => r) = k + m.sum (fun _ r => r) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fin.sum_univ_succ]
    simp
  omega

private lemma finSuccEquiv_C (r : ℂ) :
    finSuccEquiv ℂ n (C r) = Polynomial.C (C r) := by
  simp [finSuccEquiv_apply]

private lemma coeff_finSuccEquiv_pderiv_succ (f : Forms n) (j : Fin n) (k : ℕ) :
    (finSuccEquiv ℂ n (pderiv j.succ f)).coeff k = pderiv j ((finSuccEquiv ℂ n f).coeff k) := by
  apply MvPolynomial.ext; intro m
  rw [finSuccEquiv_coeff_coeff, coeff_pderiv, coeff_pderiv, finSuccEquiv_coeff_coeff]
  have hcons : m.cons k + Finsupp.single j.succ 1 = (m + Finsupp.single j 1).cons k := by
    ext r
    refine Fin.cases ?_ ?_ r
    · simp [Finsupp.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero j))]
    · intro i
      simp [Finsupp.single_apply, Fin.succ_inj]
  rw [hcons]
  have hval : (m.cons k) j.succ = m j := by simp
  rw [hval]

private lemma backward {S : Set (Vec n)} (hS : ProjectiveCone S)
    (hSing : SingularCubic S) (hProj : ∃ p ∈ S, p ≠ 0 ∧ FullInnerProjection S p) :
    CubicSecant S := by
  rcases hSing with ⟨f, hf, hf_ne, hsing⟩
  rcases hProj with ⟨p, hpS, hp_ne, hfull⟩
  have hf_van : VanishesOn S f := by
    intro u hu
    have he := euler_eval hf u
    simp [hsing _ u hu] at he
    exact he
  have hf_sec : SecantEquation S f := by
    intro u hu v hv
    rw [eval_add_of_homog3 hf u v, hf_van u hu, hf_van v hv]
    simp [hsing _ u hu, hsing _ v hv]
  have hf_irr : Irreducible f := by
    refine ⟨?_, ?_⟩
    · intro hunit
      rcases hunit with ⟨u, hu⟩
      have hdeg := homog_le_totalDegree_of_dvd hf hf_ne
        ⟨u.inv, by rw [← hu]; exact u.val_inv.symm⟩ one_ne_zero
      simp at hdeg
    · intro a b hab
      rcases isHomogeneous_of_mul_homog hf hf_ne hab with ⟨i, j, hij, ha_hom, hb_hom⟩
      have ha_ne : a ≠ 0 := by rintro rfl; exact hf_ne (by simp [hab])
      have hb_ne : b ≠ 0 := by rintro rfl; exact hf_ne (by simp [hab])
      have hno_sec : ∀ {q : Forms n} {d : ℕ}, q.IsHomogeneous d → 1 ≤ d → d ≤ 2 →
          SecantEquation S q → q = 0 := by
        intro q d hq hd1 hd2 hqsec
        have hqvan : VanishesOn S q := vanishesOn_of_secant hS hqsec
        apply hfull q
        intro u hu v hv t
        have hd_cases : d = 1 ∨ d = 2 := by omega
        rcases hd_cases with rfl | rfl
        · rw [eval_add_of_homog1 hq (u + v) (t • p), hqsec u hu v hv, zero_add,
            isHomogeneous_eval_smul hq t p, hqvan p hpS, mul_zero]
        · rw [eval_add_of_homog2 hq (u + v) (t • p), hqsec u hu v hv, zero_add]
          have hcross : ∀ w ∈ S, ∑ k, p k * eval w (pderiv k q) = 0 := by
            intro w hw
            have h0 := hqsec w hw p hpS
            rw [eval_add_of_homog2 hq w p, hqvan w hw, hqvan p hpS, zero_add, add_zero] at h0
            exact h0
          have hlin_sum : ∑ k, (t • p) k * eval (u + v) (pderiv k q) = 0 := by
            have he : ∀ k, eval (u + v) (pderiv k q) = eval u (pderiv k q) + eval v (pderiv k q) :=
              fun k => eval_add_of_homog1 (isHomogeneous_pderiv hq k) u v
            simp_rw [Pi.smul_apply, smul_eq_mul, he, mul_add, Finset.sum_add_distrib, mul_assoc,
              ← Finset.mul_sum, hcross u hu, hcross v hv, mul_zero, add_zero]
          rw [hlin_sum, zero_add, isHomogeneous_eval_smul hq t p, hqvan p hpS, mul_zero]
      by_cases hi0 : i = 0
      · left
        subst hi0
        have hc : a = C (coeff 0 a) := eq_C_of_homog_zero ha_hom
        rw [hc] at ha_ne ⊢
        have hc0 : coeff 0 a ≠ 0 := by intro h0; apply ha_ne; simp [h0]
        exact (isUnit_iff_ne_zero.mpr hc0).map C
      by_cases hj0 : j = 0
      · right
        subst hj0
        have hc : b = C (coeff 0 b) := eq_C_of_homog_zero hb_hom
        rw [hc] at hb_ne ⊢
        have hc0 : coeff 0 b ≠ 0 := by intro h0; apply hb_ne; simp [h0]
        exact (isUnit_iff_ne_zero.mpr hc0).map C
      have hsec_ab : SecantEquation S (a * b) := hab ▸ hf_sec
      rcases secant_mul hS hsec_ab with hasec | hbsec
      · exact False.elim (ha_ne (hno_sec ha_hom (by omega) (by omega) hasec))
      · exact False.elim (hb_ne (hno_sec hb_hom (by omega) (by omega) hbsec))
  refine ⟨f, hf, hf_irr, ?_⟩
  intro g
  refine ⟨?_, fun ⟨h, hh⟩ u hu v hv => by rw [hh, map_mul, hf_sec u hu v hv, zero_mul]⟩
  intro hg_sec
  rcases change_coords_equiv p hp_ne with ⟨L, hLp⟩
  let Φ : Forms n ≃ₐ[ℂ] Forms n := algEquivOfLinear L
  let S' : Set (Vec n) := L ⁻¹' S
  let f' : Forms n := Φ f
  let g' : Forms n := Φ g
  let e0 : Vec n := Pi.single 0 1
  have hf'_hom : f'.IsHomogeneous 3 := isHomogeneous_polyOfLinear L.toLinearMap hf
  have hf'_ne : f' ≠ 0 := fun h0 => hf_ne (Φ.injective (by simpa [f'] using h0))
  have hf'_irr : Irreducible f' := hf_irr.map Φ.toMulEquiv
  have hf'_sec : SecantEquation S' f' := by
    intro u hu v hv
    change eval (u + v) (polyOfLinear L.toLinearMap f) = 0
    rw [eval_polyOfLinear, map_add]
    exact hf_sec (L u) hu (L v) hv
  have hg'_sec : SecantEquation S' g' := by
    intro u hu v hv
    change eval (u + v) (polyOfLinear L.toLinearMap g) = 0
    rw [eval_polyOfLinear, map_add]
    exact hg_sec (L u) hu (L v) hv
  have hfull' : FullInnerProjection S' e0 := by
    intro r hr
    have h0 : Φ.symm r = 0 := by
      apply hfull
      intro u hu v hv t
      have hu' : L.symm u ∈ S' := by change L (L.symm u) ∈ S; simpa using hu
      have hv' : L.symm v ∈ S' := by change L (L.symm v) ∈ S; simpa using hv
      have hres := hr (L.symm u) hu' (L.symm v) hv' t
      change eval (u + v + t • p) (polyOfLinear L.symm.toLinearMap r) = 0
      rw [eval_polyOfLinear, map_add, map_add, map_smul]
      have hsymp : L.symm p = e0 := L.injective (by simp [hLp, e0])
      simpa [hsymp] using hres
    exact Φ.symm.injective (by simpa using h0)
  have hf'_e0 : eval e0 f' = 0 := by
    change eval e0 (polyOfLinear L.toLinearMap f) = 0
    rw [eval_polyOfLinear]
    rw [show (L.toLinearMap e0 : Vec n) = p from hLp]
    exact hf_van p hpS
  have hf'_pderiv_e0 : ∀ i : Fin (n + 1), eval e0 (pderiv i f') = 0 := by
    intro i
    have hpoly : ∀ t : ℂ, eval (e0 + t • Pi.single i 1) f' =
        eval (p + t • L (Pi.single i 1)) f := by
      intro t
      change eval (e0 + t • Pi.single i 1) (polyOfLinear L.toLinearMap f) = _
      rw [eval_polyOfLinear, map_add, map_smul]
      congr 2
      rw [show (L.toLinearMap e0 : Vec n) = p from hLp]
      rfl
    have hpeq : linePoly f' e0 (Pi.single i 1) = linePoly f p (L (Pi.single i 1)) :=
      Polynomial.funext fun t => by rw [linePoly_eval, linePoly_eval, hpoly t]
    have h1 := congr_arg (fun q => q.coeff 1) hpeq
    simp only [linePoly_coeff_one] at h1
    have hLhs : ∑ j, (Pi.single i (1 : ℂ) : Vec n) j * eval e0 (pderiv j f') =
        eval e0 (pderiv i f') := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hRhs : ∑ j, (L (Pi.single i 1)) j * eval p (pderiv j f) = 0 := by
      simp [hsing _ p hpS]
    rw [hLhs, hRhs] at h1
    exact h1
  let F := finSuccEquiv ℂ n f'
  have hF_c3 : F.coeff 3 = 0 := by
    have hh3 : (F.coeff 3).IsHomogeneous 0 := by
      simpa using finSuccEquiv_coeff_isHomogeneous hf'_hom (k := 3) le_rfl
    have hc3 : F.coeff 3 = C (coeff 0 (F.coeff 3)) := eq_C_of_homog_zero hh3
    have hval : eval e0 f' = coeff 0 (F.coeff 3) := by
      rw [eval_finSucc]
      have he0_tail : (fun i : Fin n => e0 i.succ) = 0 := by ext i; simp [e0]
      have he0_0 : e0 0 = 1 := by simp [e0]
      rw [he0_tail, he0_0]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rw [Polynomial.coeff_map, finSuccEquiv_coeff_eq_zero_of_gt hf'_hom (by omega), map_zero]))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        one_pow, mul_one, Polynomial.coeff_map]
      have h0_van : ∀ k < 3, eval 0 (F.coeff k) = 0 := fun k hk =>
        eval_zero_of_homog_pos (finSuccEquiv_coeff_isHomogeneous hf'_hom (k := k) (by omega)) (by omega)
      rw [h0_van 0 (by omega), h0_van 1 (by omega), h0_van 2 (by omega)]
      simp only [zero_add]
      change eval 0 (F.coeff 3) = coeff 0 (F.coeff 3)
      conv_lhs => rw [hc3, eval_C]
    rw [hc3, ← hval, hf'_e0, map_zero]
  have hF_c2 : F.coeff 2 = 0 := by
    have hh2 : (F.coeff 2).IsHomogeneous 1 := by
      simpa using finSuccEquiv_coeff_isHomogeneous hf'_hom (k := 2) (by omega)
    rw [(F.coeff 2).as_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmd : m.sum (fun _ k => k) = 1 := isHomogeneous_sum_eq hh2 (mem_support_iff.mp hm)
    have hex_j : ∃ j : Fin n, m = Finsupp.single j 1 := by
      have hne : m ≠ 0 := by intro h0; simp [h0] at hmd
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hjpos : 1 ≤ m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      refine ⟨j, ?_⟩
      ext i
      by_cases hij : i = j
      · subst hij
        have hle : m i ≤ m.sum (fun _ k => k) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
        simp only [Finsupp.single_eq_same]; omega
      · simp only [Finsupp.single_eq_of_ne hij]
        by_contra hpos
        have hi : i ∈ m.support := Finsupp.mem_support_iff.mpr hpos
        have hsum_ge : m i + m j ≤ m.sum (fun _ k => k) := by
          have hsub : ({i, j} : Finset (Fin n)) ⊆ m.support := fun r hr => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl <;> assumption
          have hpair := Finset.sum_le_sum_of_subset (f := fun r => m r) hsub
          rw [Finset.sum_pair hij] at hpair
          exact hpair
        omega
    rcases hex_j with ⟨j, rfl⟩
    have hval : eval e0 (pderiv j.succ f') = coeff (Finsupp.single j 1) (F.coeff 2) := by
      rw [eval_finSucc]
      have he0_tail : (fun i : Fin n => e0 i.succ) = 0 := by ext i; simp [e0]
      have he0_0 : e0 0 = 1 := by simp [e0]
      rw [he0_tail, he0_0]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rw [Polynomial.coeff_map, coeff_finSuccEquiv_pderiv_succ]
        by_cases hk3 : k = 3
        · subst hk3; rw [hF_c3, map_zero, map_zero]
        · rw [finSuccEquiv_coeff_eq_zero_of_gt hf'_hom (by omega), map_zero, map_zero]))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        one_pow, mul_one, Polynomial.coeff_map, coeff_finSuccEquiv_pderiv_succ]
      rw [show (finSuccEquiv ℂ n f').coeff 3 = 0 from hF_c3, map_zero, map_zero, add_zero]
      have h0_van : ∀ k < 2, eval 0 (pderiv j (F.coeff k)) = 0 := by
        intro k hk
        have hhk : (F.coeff k).IsHomogeneous (2 - k + 1) := by
          have := finSuccEquiv_coeff_isHomogeneous hf'_hom (k := k) (by omega)
          have heq : 3 - k = 2 - k + 1 := by omega
          rwa [heq] at this
        exact eval_zero_of_homog_pos (isHomogeneous_pderiv hhk j) (by omega)
      rw [h0_van 0 (by omega), h0_van 1 (by omega)]
      simp only [zero_add, add_zero]
      have hdp0 : (pderiv j (F.coeff 2)).IsHomogeneous 0 := isHomogeneous_pderiv hh2 j
      have hdpC : pderiv j (F.coeff 2) = C (coeff 0 (pderiv j (F.coeff 2))) :=
        eq_C_of_homog_zero hdp0
      rw [hdpC, eval_C, coeff_pderiv]
      simp
    rw [← hval, hf'_pderiv_e0 j.succ, map_zero]
  let Q : MvPolynomial (Fin n) ℂ := F.coeff 1
  let C₀ : MvPolynomial (Fin n) ℂ := F.coeff 0
  have hF_eq : F = Polynomial.C Q * Polynomial.X + Polynomial.C C₀ := by
    ext k m
    by_cases hk0 : k = 0
    · subst hk0; simp [C₀]
    by_cases hk1 : k = 1
    · subst hk1; simp [Q]
    by_cases hk2 : k = 2
    · subst hk2; simp [hF_c2, Polynomial.coeff_C_of_ne_zero hk0]
    by_cases hk3 : k = 3
    · subst hk3; simp [hF_c3, Polynomial.coeff_C_of_ne_zero hk0]
    have hgt : F.coeff k = 0 := finSuccEquiv_coeff_eq_zero_of_gt hf'_hom (k := k) (by omega)
    simp [hgt, Polynomial.coeff_X_of_ne_one hk1, Polynomial.coeff_C_of_ne_zero hk0]
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    apply hf'_ne
    apply hfull'
    intro u hu v hv t
    have hsame : eval (u + v + t • e0) f' = eval (u + v) f' := by
      rw [eval_finSucc (u + v + t • e0) f', eval_finSucc (u + v) f']
      have htail : (fun i : Fin n => (u + v + t • e0) i.succ) =
          (fun i : Fin n => (u + v) i.succ) := by ext i; simp [e0]
      rw [htail]
      change Polynomial.eval _ (Polynomial.map _ F) = Polynomial.eval _ (Polynomial.map _ F)
      rw [hF_eq, hQ0]
      simp
    rw [hsame, hf'_sec u hu v hv]
  let G := finSuccEquiv ℂ n g'
  rcases pseudo_div_linear Q C₀ G with ⟨d, H, r, hpdiv⟩
  let q : Forms n := (finSuccEquiv ℂ n).symm (Polynomial.C Q)
  let h : Forms n := (finSuccEquiv ℂ n).symm H
  let Rpoly : Forms n := (finSuccEquiv ℂ n).symm (Polynomial.C r)
  have hrel : q ^ d * g' = f' * h + Rpoly := by
    apply (finSuccEquiv ℂ n).injective
    simp only [map_mul, map_pow, map_add, q, h, Rpoly, AlgEquiv.apply_symm_apply]
    rw [← Polynomial.C_pow]
    change Polynomial.C (Q ^ d) * G = F * H + Polynomial.C r
    rw [hF_eq]
    exact hpdiv
  have hR_zero : Rpoly = 0 := by
    apply hfull'
    intro u hu v hv t
    have hR_indep : eval (u + v + t • e0) Rpoly = eval (u + v) Rpoly := by
      rw [eval_finSucc (u + v + t • e0) Rpoly, eval_finSucc (u + v) Rpoly]
      have htail : (fun i : Fin n => (u + v + t • e0) i.succ) =
          (fun i : Fin n => (u + v) i.succ) := by ext i; simp [e0]
      rw [htail]
      simp [Rpoly]
    rw [hR_indep]
    have he := congr_arg (eval (u + v)) hrel
    simp only [map_mul, map_add, hf'_sec u hu v hv, hg'_sec u hu v hv, mul_zero, zero_mul,
      zero_add] at he
    exact he.symm
  rw [hR_zero, add_zero] at hrel
  have hf'_dvd : f' ∣ q ^ d * g' := ⟨h, hrel⟩
  have hf'_prime : Prime f' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf'_irr
  have hq_hom : q.IsHomogeneous 2 := by
    have hQhom : Q.IsHomogeneous 2 := by
      simpa [Q] using finSuccEquiv_coeff_isHomogeneous hf'_hom (k := 1) (by omega)
    have hq_eq : q = rename Fin.succ Q := by
      apply (finSuccEquiv ℂ n).injective
      simp only [q, AlgEquiv.apply_symm_apply]
      rw [Q.as_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [monomial_eq, map_mul, map_prod, map_pow, finSuccEquiv_X_succ, finSuccEquiv_C]
    rw [hq_eq]
    exact (IsHomogeneous.rename_isHomogeneous_iff (Fin.succ_injective n)).mpr hQhom
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hQ_ne
    have := congr_arg (fun p => (finSuccEquiv ℂ n p).coeff 0) hq0
    simpa [q] using this
  have hnot_dvd_q : ¬ (f' ∣ q) := by
    intro hdvd
    have hle : 3 ≤ q.totalDegree := homog_le_totalDegree_of_dvd hf'_hom hf'_ne hdvd hq_ne
    have hqdeg : q.totalDegree = 2 := hq_hom.totalDegree hq_ne
    omega
  have hf'_dvd_g' : f' ∣ g' := by
    rcases hf'_prime.dvd_or_dvd hf'_dvd with hpow | hg'
    · exact False.elim (hnot_dvd_q (hf'_prime.dvd_of_dvd_pow hpow))
    · exact hg'
  rcases hf'_dvd_g' with ⟨k, hk⟩
  refine ⟨Φ.symm k, ?_⟩
  apply Φ.injective
  simpa [f', g', map_mul] using hk

private theorem main_proof : type_of% @OMA.S_mo_430934_c2.main :=
  fun _ _ hS => ⟨forward hS, fun ⟨h1, h2⟩ => backward hS h1 h2⟩

end OMA.P_mo_430934_c2

theorem OMA.solution : type_of% @OMA.S_mo_430934_c2.main :=
  OMA.P_mo_430934_c2.main_proof
