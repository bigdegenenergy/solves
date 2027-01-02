import OMAStatements.S_mo_396878_c3

/-!
Proof of `OMA.S_mo_396878_c3.main` for https://mathoverflow.net/questions/396878.

Reuses the `Poly`, `Poly.eval`, `System`, and `Solvable` encoding and the solvable
monomial system construction from `mo-396878-c2`. Proves:
1. Homogeneity and evaluation identity for `Poly.toQuatPoly`, plus surjectivity onto
   all four-tuples of real homogeneous degree-`d` polynomials in `2n + 2` variables.
2. Existence of solvable systems, density of unsolvable systems (via zero Lebesgue
   measure of lower-dimensional polynomial images), and openness of unsolvable systems.
3. Exact algebraic solvability criterion via Putinar's Positivstellensatz on the unit
   sphere (proved from Hahn-Banach and Krein-Milman) followed by exact homogenization.
-/

open Filter Topology MeasureTheory
open OMA.S_mo_396878_c3

namespace OMA.P_mo_396878_c3
noncomputable section

variable {n d : ℕ}

/-! Part 1: Real coordinate decomposition and universality -/

private lemma toQuatPoly_homog (p : Poly n d) (c : Fin 4) :
    (comp p.toQuatPoly c).IsHomogeneous d := by
  induction p generalizing c with
  | C a =>
    fin_cases c <;> exact MvPolynomial.isHomogeneous_C _ _
  | X i =>
    fin_cases c
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  | add p q hp hq =>
    fin_cases c
    · exact (hp 0).add (hq 0)
    · exact (hp 1).add (hq 1)
    · exact (hp 2).add (hq 2)
    · exact (hp 3).add (hq 3)
  | mul p q hp hq =>
    have h00 := (hp 0).mul (hq 0)
    have h01 := (hp 0).mul (hq 1)
    have h02 := (hp 0).mul (hq 2)
    have h03 := (hp 0).mul (hq 3)
    have h10 := (hp 1).mul (hq 0)
    have h11 := (hp 1).mul (hq 1)
    have h12 := (hp 1).mul (hq 2)
    have h13 := (hp 1).mul (hq 3)
    have h20 := (hp 2).mul (hq 0)
    have h21 := (hp 2).mul (hq 1)
    have h22 := (hp 2).mul (hq 2)
    have h23 := (hp 2).mul (hq 3)
    have h30 := (hp 3).mul (hq 0)
    have h31 := (hp 3).mul (hq 1)
    have h32 := (hp 3).mul (hq 2)
    have h33 := (hp 3).mul (hq 3)
    fin_cases c
    · simpa [comp, Poly.toQuatPoly, Quaternion.re_mul] using ((h00.sub h11).sub h22).sub h33
    · simpa [comp, Poly.toQuatPoly, Quaternion.imI_mul] using ((h01.add h10).add h23).sub h32
    · simpa [comp, Poly.toQuatPoly, Quaternion.imJ_mul] using ((h02.sub h13).add h20).add h31
    · simpa [comp, Poly.toQuatPoly, Quaternion.imK_mul] using ((h03.add h12).sub h21).add h30

private lemma quat_mul_eq {R : Type*} [CommRing R] (a b : Quaternion R)
    {ar ai aj ak br bi bj bk : R}
    (ha : a = ⟨ar, ai, aj, ak⟩) (hb : b = ⟨br, bi, bj, bk⟩) :
    a * b = ⟨ar * br - ai * bi - aj * bj - ak * bk,
             ar * bi + ai * br + aj * bk - ak * bj,
             ar * bj - ai * bk + aj * br + ak * bi,
             ar * bk + ai * bj - aj * bi + ak * br⟩ := by
  apply QuaternionAlgebra.ext
  · rw [Quaternion.re_mul, ha, hb]
  · rw [Quaternion.imI_mul, ha, hb]
  · rw [Quaternion.imJ_mul, ha, hb]
  · rw [Quaternion.imK_mul, ha, hb]

private lemma quat_add_eq {R : Type*} [CommRing R] (a b : Quaternion R)
    {ar ai aj ak br bi bj bk : R}
    (ha : a = ⟨ar, ai, aj, ak⟩) (hb : b = ⟨br, bi, bj, bk⟩) :
    a + b = ⟨ar + br, ai + bi, aj + bj, ak + bk⟩ := by
  subst ha hb; rfl

private lemma eval_eq_toQuatPoly (p : Poly n d) (x : Point n) :
    p.eval x =
      ⟨MvPolynomial.eval (coords x) p.toQuatPoly.re,
       MvPolynomial.eval (coords x) p.toQuatPoly.imI,
       MvPolynomial.eval (coords x) p.toQuatPoly.imJ,
       MvPolynomial.eval (coords x) p.toQuatPoly.imK⟩ := by
  induction p with
  | C a =>
    apply QuaternionAlgebra.ext <;> simp [Poly.eval, Poly.toQuatPoly]
  | X i =>
    apply QuaternionAlgebra.ext
    · change (x i).re = MvPolynomial.eval (coords x) (MvPolynomial.X (i, 0))
      simp [coords]
    · change (x i).im = MvPolynomial.eval (coords x) (MvPolynomial.X (i, 1))
      simp [coords]
    · change (0 : ℝ) = MvPolynomial.eval (coords x) 0
      simp
    · change (0 : ℝ) = MvPolynomial.eval (coords x) 0
      simp
  | add p q hp hq =>
    rw [Poly.eval, quat_add_eq (p.eval x) (q.eval x) hp hq]
    apply QuaternionAlgebra.ext <;> simp [Poly.toQuatPoly]
  | mul p q hp hq =>
    rw [Poly.eval, quat_mul_eq (p.eval x) (q.eval x) hp hq]
    apply QuaternionAlgebra.ext
    · simp [Poly.toQuatPoly, Quaternion.re_mul]
    · simp [Poly.toQuatPoly, Quaternion.imI_mul]
    · simp [Poly.toQuatPoly, Quaternion.imJ_mul]
    · simp [Poly.toQuatPoly, Quaternion.imK_mul]

private def qJ : H := ⟨0, 0, 1, 0⟩

private def negQJ : H := ⟨0, 0, -1, 0⟩

private def reX (i : Fin (n + 1)) : Poly n 1 :=
  .mul (.add (.X i) (.mul (.mul (.C negQJ) (.X i)) (.C qJ))) (.C ⟨1 / 2, 0, 0, 0⟩)

private def imX (i : Fin (n + 1)) : Poly n 1 :=
  .mul (.add (.X i) (.mul (.mul (.C qJ) (.X i)) (.C qJ))) (.C ⟨0, -1 / 2, 0, 0⟩)

private lemma toQuatPoly_reX (i : Fin (n + 1)) :
    (reX i).toQuatPoly = ⟨MvPolynomial.X (i, 0), 0, 0, 0⟩ := by
  have h1 : (Poly.mul (n := n) (.C negQJ) (.X i)).toQuatPoly =
      ⟨0, 0, -MvPolynomial.X (i, 0), MvPolynomial.X (i, 1)⟩ := by
    rw [Poly.toQuatPoly, quat_mul_eq _ _ (by rfl) (by rfl)]
    apply QuaternionAlgebra.ext <;> simp [negQJ]
  have h2 : (Poly.mul (n := n) (.mul (.C negQJ) (.X i)) (.C qJ)).toQuatPoly =
      ⟨MvPolynomial.X (i, 0), -MvPolynomial.X (i, 1), 0, 0⟩ := by
    rw [Poly.toQuatPoly, quat_mul_eq _ _ h1 (by rfl)]
    apply QuaternionAlgebra.ext <;> simp [qJ]
  have h3 : (Poly.add (n := n) (.X i) (.mul (.mul (.C negQJ) (.X i)) (.C qJ))).toQuatPoly =
      ⟨MvPolynomial.X (i, 0) + MvPolynomial.X (i, 0), 0, 0, 0⟩ := by
    rw [Poly.toQuatPoly, quat_add_eq _ _ (by rfl) h2]
    apply QuaternionAlgebra.ext <;> simp
  rw [reX, Poly.toQuatPoly, quat_mul_eq _ _ h3 (by rfl)]
  apply QuaternionAlgebra.ext <;> simp
  have h2c : (2 : RPoly n) * MvPolynomial.C (2⁻¹ : ℝ) = 1 := by
    rw [← map_ofNat (MvPolynomial.C : ℝ →+* RPoly n) 2, ← map_mul]
    norm_num
  rw [← two_mul, mul_comm (2 : RPoly n), mul_assoc, h2c, mul_one]

private lemma toQuatPoly_imX (i : Fin (n + 1)) :
    (imX i).toQuatPoly = ⟨MvPolynomial.X (i, 1), 0, 0, 0⟩ := by
  have h1 : (Poly.mul (n := n) (.C qJ) (.X i)).toQuatPoly =
      ⟨0, 0, MvPolynomial.X (i, 0), -MvPolynomial.X (i, 1)⟩ := by
    rw [Poly.toQuatPoly, quat_mul_eq _ _ (by rfl) (by rfl)]
    apply QuaternionAlgebra.ext <;> simp [qJ]
  have h2 : (Poly.mul (n := n) (.mul (.C qJ) (.X i)) (.C qJ)).toQuatPoly =
      ⟨-MvPolynomial.X (i, 0), MvPolynomial.X (i, 1), 0, 0⟩ := by
    rw [Poly.toQuatPoly, quat_mul_eq _ _ h1 (by rfl)]
    apply QuaternionAlgebra.ext <;> simp [qJ]
  have h3 : (Poly.add (n := n) (.X i) (.mul (.mul (.C qJ) (.X i)) (.C qJ))).toQuatPoly =
      ⟨0, MvPolynomial.X (i, 1) + MvPolynomial.X (i, 1), 0, 0⟩ := by
    rw [Poly.toQuatPoly, quat_add_eq _ _ (by rfl) h2]
    apply QuaternionAlgebra.ext <;> simp
  rw [imX, Poly.toQuatPoly, quat_mul_eq _ _ h3 (by rfl)]
  apply QuaternionAlgebra.ext <;> simp
  have hc : (MvPolynomial.C (-1 / 2 : ℝ) : RPoly n) = -MvPolynomial.C (1 / 2 : ℝ) := by
    rw [← map_neg]; ring_nf
  have h2c : (2 : RPoly n) * MvPolynomial.C (1 / 2 : ℝ) = 1 := by
    rw [← map_ofNat (MvPolynomial.C : ℝ →+* RPoly n) 2, ← map_mul]
    norm_num
  rw [hc, mul_neg, neg_neg, ← two_mul, mul_comm (2 : RPoly n), mul_assoc, h2c, mul_one]

private def varPoly (v : Var n) : Poly n 1 :=
  if v.2 = 0 then reX v.1 else imX v.1

private lemma toQuatPoly_varPoly (v : Var n) :
    (varPoly v).toQuatPoly = ⟨MvPolynomial.X v, 0, 0, 0⟩ := by
  rcases v with ⟨i, b⟩
  fin_cases b
  · simpa [varPoly] using toQuatPoly_reX i
  · simpa [varPoly] using toQuatPoly_imX i

private def zeroPoly (n : ℕ) : (d : ℕ) → Poly n d
  | 0 => .C 0
  | d + 1 => .mul (zeroPoly n d) (.X 0)

private lemma toQuatPoly_zeroPoly (n d : ℕ) :
    (zeroPoly n d).toQuatPoly = 0 := by
  induction d with
  | zero =>
    apply QuaternionAlgebra.ext <;> (change MvPolynomial.C (0 : ℝ) = 0; simp)
  | succ d ih =>
    rw [zeroPoly, Poly.toQuatPoly, ih, zero_mul]

private def varPow (v : Var n) : (k : ℕ) → Poly n k
  | 0 => .C 1
  | k + 1 => .mul (varPow v k) (varPoly v)

private lemma toQuatPoly_varPow (v : Var n) (k : ℕ) :
    (varPow v k).toQuatPoly = ⟨(MvPolynomial.X v) ^ k, 0, 0, 0⟩ := by
  induction k with
  | zero =>
    apply QuaternionAlgebra.ext
    · change MvPolynomial.C (1 : ℝ) = (MvPolynomial.X v) ^ 0; simp
    · change MvPolynomial.C (0 : ℝ) = 0; simp
    · change MvPolynomial.C (0 : ℝ) = 0; simp
    · change MvPolynomial.C (0 : ℝ) = 0; simp
  | succ k ih =>
    rw [varPow, Poly.toQuatPoly, quat_mul_eq _ _ ih (toQuatPoly_varPoly v)]
    apply QuaternionAlgebra.ext <;> simp [pow_succ]

private lemma toQuatPoly_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (p : Poly n d₁) :
    (h ▸ p : Poly n d₂).toQuatPoly = p.toQuatPoly := by
  subst h; rfl

private lemma exists_monomialPoly (m : Var n →₀ ℕ) :
    ∃ p : Poly n (m.sum fun _ k => k),
      p.toQuatPoly = ⟨MvPolynomial.monomial m 1, 0, 0, 0⟩ := by
  induction m using Finsupp.induction with
  | zero =>
    refine ⟨.C 1, ?_⟩
    apply QuaternionAlgebra.ext
    · change MvPolynomial.C (1 : ℝ) = MvPolynomial.monomial 0 1
      simp [MvPolynomial.monomial_zero']
    · change MvPolynomial.C (0 : ℝ) = 0; simp
    · change MvPolynomial.C (0 : ℝ) = 0; simp
    · change MvPolynomial.C (0 : ℝ) = 0; simp
  | single_add v k m hv hk ih =>
    rcases ih with ⟨p, hp⟩
    have hsum : (m.sum fun _ j => j) + k = (Finsupp.single v k + m).sum (fun _ j => j) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, add_comm]
    refine ⟨hsum ▸ Poly.mul p (varPow v k), ?_⟩
    rw [toQuatPoly_cast hsum, Poly.toQuatPoly, quat_mul_eq _ _ hp (toQuatPoly_varPow v k)]
    have hmon : MvPolynomial.monomial (Finsupp.single v k + m) (1 : ℝ) =
        MvPolynomial.monomial m (1 : ℝ) * (MvPolynomial.X v) ^ k := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one, add_comm]
    apply QuaternionAlgebra.ext <;> simp [hmon]

private lemma exists_poly_finset_sum {ι : Type*} (s : Finset ι) (g : ι → Quaternion (RPoly n))
    (h : ∀ i ∈ s, ∃ p : Poly n d, p.toQuatPoly = g i) :
    ∃ p : Poly n d, p.toQuatPoly = ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨zeroPoly n d, by simp [toQuatPoly_zeroPoly]⟩
  | insert a s ha ih =>
    obtain ⟨pa, hpa⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨ps, hps⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨.add pa ps, ?_⟩
    rw [Poly.toQuatPoly, hpa, hps, Finset.sum_insert ha]

private lemma toQuatPoly_surjective (n d : ℕ) (f : Fin 4 → RPoly n)
    (hf : ∀ c : Fin 4, (f c).IsHomogeneous d) :
    ∃ p : Poly n d, ∀ c : Fin 4, comp p.toQuatPoly c = f c := by
  let S : Finset (Var n →₀ ℕ) :=
    (f 0).support ∪ (f 1).support ∪ (f 2).support ∪ (f 3).support
  let term (m : Var n →₀ ℕ) : Quaternion (RPoly n) :=
    ⟨MvPolynomial.monomial m (MvPolynomial.coeff m (f 0)),
     MvPolynomial.monomial m (MvPolynomial.coeff m (f 1)),
     MvPolynomial.monomial m (MvPolynomial.coeff m (f 2)),
     MvPolynomial.monomial m (MvPolynomial.coeff m (f 3))⟩
  have hterm : ∀ m ∈ S, ∃ p : Poly n d, p.toQuatPoly = term m := by
    intro m hm
    have hdeg : (m.sum fun _ k => k) = d := by
      have hm' : m ∈ (f 0).support ∨ m ∈ (f 1).support ∨ m ∈ (f 2).support ∨ m ∈ (f 3).support := by
        simpa [S, Finset.mem_union, or_assoc] using hm
      rcases hm' with h0 | h1 | h2 | h3
      · simpa [Finsupp.weight_apply] using hf 0 (MvPolynomial.mem_support_iff.mp h0)
      · simpa [Finsupp.weight_apply] using hf 1 (MvPolynomial.mem_support_iff.mp h1)
      · simpa [Finsupp.weight_apply] using hf 2 (MvPolynomial.mem_support_iff.mp h2)
      · simpa [Finsupp.weight_apply] using hf 3 (MvPolynomial.mem_support_iff.mp h3)
    obtain ⟨pm, hpm⟩ := exists_monomialPoly (n := n) m
    let pm' : Poly n d := hdeg ▸ pm
    have hpm' : pm'.toQuatPoly = ⟨MvPolynomial.monomial m 1, 0, 0, 0⟩ := by
      rw [toQuatPoly_cast hdeg, hpm]
    let a : H := ⟨MvPolynomial.coeff m (f 0), MvPolynomial.coeff m (f 1),
      MvPolynomial.coeff m (f 2), MvPolynomial.coeff m (f 3)⟩
    refine ⟨.mul pm' (.C a), ?_⟩
    rw [Poly.toQuatPoly, quat_mul_eq _ _ hpm' (by rfl)]
    have hmul : ∀ c : ℝ, MvPolynomial.monomial m (1 : ℝ) * MvPolynomial.C c =
        MvPolynomial.monomial m c := fun c => by
      rw [mul_comm, MvPolynomial.C_mul_monomial, mul_one]
    apply QuaternionAlgebra.ext <;> simp [a, term, hmul]
  obtain ⟨p, hp⟩ := exists_poly_finset_sum (n := n) (d := d) S term hterm
  refine ⟨p, fun c => ?_⟩
  have hsum_c : ∀ c : Fin 4, f c = ∑ m ∈ S, MvPolynomial.monomial m (MvPolynomial.coeff m (f c)) := by
    intro c
    conv_lhs => rw [(f c).as_sum]
    apply Finset.sum_subset
    · intro m hm
      fin_cases c
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
      · exact Finset.mem_union_right _ hm
    · intro m _ hm
      simp [MvPolynomial.notMem_support_iff.mp hm]
  have hcomp_sum : ∀ (T : Finset (Var n →₀ ℕ)) (c : Fin 4),
      comp (∑ m ∈ T, term m) c = ∑ m ∈ T, comp (term m) c := by
    intro T c
    induction T using Finset.induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      fin_cases c <;> rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      fin_cases c <;> rfl
  rw [hp, hcomp_sum, hsum_c c]
  fin_cases c <;> rfl

/-! Part 2: Refutation of Bezout (existence, density, openness) -/

private lemma eval_scaled (p : Poly n d) (r : ℝ) (x : Point n) :
    p.eval (r • x) = (r ^ d) • p.eval x := by
  induction p with
  | C => simp [Poly.eval]
  | X => simp [Poly.eval]
  | add p q hp hq => simp only [Poly.eval, hp, hq, smul_add]
  | mul p q hp hq =>
    simp only [Poly.eval, hp, hq, pow_add, mul_smul, smul_mul_assoc, mul_smul_comm]
    exact smul_comm _ _ _

private lemma eval_continuous (p : Poly n d) : Continuous p.eval := by
  induction p with
  | C => exact continuous_const
  | X i =>
    exact Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_apply i)
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

private def power (i : Fin (n + 1)) : (k : ℕ) → Poly n k
  | 0 => .C 1
  | k + 1 => .mul (power i k) (.X i)

private lemma eval_power (i : Fin (n + 1)) (k : ℕ) (x : Point n) :
    (power i k).eval x = Quaternion.ofComplex (x i ^ k) := by
  induction k with
  | zero => simp [power, Poly.eval]
  | succ k ih => rw [power, Poly.eval, ih, Poly.eval, pow_succ, map_mul]

private lemma exists_solvable (D : Fin n → ℕ) (hd : ∀ i, 0 < D i) :
    ∃ P : System D, Solvable P := by
  let P : System D := fun i => power i.succ (D i)
  let x : Point n := Fin.cases 1 (fun _ => 0)
  refine ⟨P, x, ?_, fun i => ?_⟩
  · intro h
    have hh := congrFun h 0
    simp [x] at hh
  · simp [P, eval_power, x, zero_pow (hd i).ne']

private lemma open_unsolvable (D : Fin n → ℕ) (P : System D) (hP : ¬ Solvable P) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ R : System D,
        (∀ i x, ‖x‖ = 1 → ‖(R i).eval x‖ < ε) →
        ¬ Solvable (fun i => .add (P i) (R i)) := by
  let g : Point n → ℝ := fun x => ‖fun i : Fin n => (P i).eval x‖
  have hg_cont : Continuous g :=
    (continuous_pi fun i => eval_continuous (P i)).norm
  have hS_comp : IsCompact (Metric.sphere (0 : Point n) 1) := isCompact_sphere 0 1
  have hS_ne : (Metric.sphere (0 : Point n) 1).Nonempty := by
    refine ⟨fun _ => (1 : ℂ), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => by simp)
    · calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ ≤ ‖(fun _ : Fin (n + 1) => (1 : ℂ))‖ :=
          norm_le_pi_norm (fun _ : Fin (n + 1) => (1 : ℂ)) 0
  obtain ⟨x₀, hx₀S, hx₀min⟩ := hS_comp.exists_isMinOn hS_ne hg_cont.continuousOn
  have hx₀_norm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx₀S
  have hx₀_ne : x₀ ≠ 0 := fun h => by simp [h] at hx₀_norm
  have hε_pos : 0 < g x₀ := by
    rcases lt_or_eq_of_le (norm_nonneg (fun i => (P i).eval x₀)) with hlt | heq
    · exact hlt
    · exfalso
      apply hP
      refine ⟨x₀, hx₀_ne, fun i => ?_⟩
      have h0 : (fun j : Fin n => (P j).eval x₀) = 0 := norm_eq_zero.mp heq.symm
      exact congrFun h0 i
  refine ⟨g x₀, hε_pos, fun R hR hsol => ?_⟩
  rcases hsol with ⟨x, hx, hPR⟩
  let u : Point n := (‖x‖⁻¹ : ℝ) • x
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have huS : u ∈ Metric.sphere (0 : Point n) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hu_norm
  have hmin : g x₀ ≤ g u := hx₀min huS
  have hlt : g u < g x₀ := by
    change ‖fun i : Fin n => (P i).eval u‖ < g x₀
    rw [pi_norm_lt_iff hε_pos]
    intro i
    have hzi : (Poly.add (P i) (R i)).eval u = 0 := by
      simp only [u, eval_scaled, hPR i, smul_zero]
    have hpi : (P i).eval u = -((R i).eval u) := eq_neg_of_add_eq_zero_left hzi
    rw [hpi, norm_neg]
    exact hR i u hu_norm
  linarith

private lemma differentiable_mvPoly_eval {E σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : MvPolynomial σ ℝ) {g : E → σ → ℝ} (hg : ∀ s, Differentiable ℝ (fun w => g w s)) :
    Differentiable ℝ (fun w => MvPolynomial.eval (g w) f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [differentiable_const]
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p s hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.fun_mul (hg s)

private lemma quat_norm_le_sum_abs (q : H) :
    ‖q‖ ≤ |q.re| + |q.imI| + |q.imJ| + |q.imK| := by
  have hsq : ‖q‖ * ‖q‖ = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have hle : ‖q‖ * ‖q‖ ≤ (|q.re| + |q.imI| + |q.imJ| + |q.imK|) *
      (|q.re| + |q.imI| + |q.imJ| + |q.imK|) := by
    rw [hsq]
    have ha := abs_nonneg q.re
    have hb := abs_nonneg q.imI
    have hc := abs_nonneg q.imJ
    have hd := abs_nonneg q.imK
    have h1 : q.re ^ 2 = |q.re| ^ 2 := (sq_abs _).symm
    have h2 : q.imI ^ 2 = |q.imI| ^ 2 := (sq_abs _).symm
    have h3 : q.imJ ^ 2 = |q.imJ| ^ 2 := (sq_abs _).symm
    have h4 : q.imK ^ 2 = |q.imK| ^ 2 := (sq_abs _).symm
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg ha hd,
      mul_nonneg hb hc, mul_nonneg hb hd, mul_nonneg hc hd]
  nlinarith [norm_nonneg q, abs_nonneg q.re, abs_nonneg q.imI, abs_nonneg q.imJ, abs_nonneg q.imK]

private def pointOfCoords (y : Var n → ℝ) : Point n :=
  fun i => ⟨y (i, 0), y (i, 1)⟩

private lemma coords_pointOfCoords (y : Var n → ℝ) :
    coords (pointOfCoords y) = y := by
  funext ⟨i, b⟩
  fin_cases b <;> simp [coords, pointOfCoords]

private lemma pointOfCoords_coords (x : Point n) :
    pointOfCoords (coords x) = x := by
  funext i
  exact Complex.ext (by simp [pointOfCoords, coords]) (by simp [pointOfCoords, coords])

private lemma coords_ne_zero_iff (x : Point n) :
    coords x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h hx
    apply h
    funext ⟨i, b⟩
    fin_cases b <;> simp [coords, hx]
  · intro h hx
    apply h
    rw [← pointOfCoords_coords x, hx]
    funext i
    exact Complex.ext rfl rfl

private lemma mvPoly_homog_eval_smul {σ : Type*} {p : MvPolynomial σ ℝ} {k : ℕ}
    (hp : p.IsHomogeneous k) (r : ℝ) (y : σ → ℝ) :
    MvPolynomial.eval (r • y) p = r ^ k * MvPolynomial.eval y p := by
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (m.sum fun _ j => j) = k := by
    have h := hp (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply] using h
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod : m.prod (fun s e => (r * y s) ^ e) = r ^ k * m.prod (fun s e => y s ^ e) := by
    simp_rw [mul_pow, Finsupp.prod_mul]
    congr 1
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
    rw [← hdeg]
    rfl
  change MvPolynomial.coeff m p * m.prod (fun s e => (r * y s) ^ e) =
    r ^ k * (MvPolynomial.coeff m p * m.prod (fun s e => y s ^ e))
  rw [hprod]
  ring

private lemma dense_unsolvable (hn : 0 < n) (D : Fin n → ℕ)
    (P : System D) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : System D,
      (∀ i x, ‖x‖ = 1 → ‖(R i).eval x‖ < ε) ∧
      ¬ Solvable (fun i => .add (P i) (R i)) := by
  classical
  let Idx := Fin n × Var n × Fin 4
  let Bad (v₀ : Var n) : Set (Idx → ℝ) :=
    {c | ∃ y : Var n → ℝ, y v₀ = 1 ∧
      ∀ (i : Fin n) (a : Fin 4),
        MvPolynomial.eval y (comp (P i).toQuatPoly a) =
          ∑ v : Var n, c (i, v, a) * (y v) ^ (D i)}
  have hBad_zero : ∀ v₀ : Var n, (volume : Measure (Idx → ℝ)) (Bad v₀) = 0 := by
    intro v₀
    have hcard : Fintype.card {v : Var n // v ≠ v₀} < Fintype.card (Fin n × Fin 4) := by
      have h1 : Fintype.card {v : Var n // v ≠ v₀} = 2 * n + 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        simp [Var]
        omega
      have h2 : Fintype.card (Fin n × Fin 4) = 4 * n := by
        simp [mul_comm]
      omega
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (le_of_lt hcard)
    have hnot_surj : ¬ Function.Surjective ι := by
      intro hsurj
      have hle := Fintype.card_le_of_surjective ι hsurj
      omega
    have hstar_ex : ∃ p : Fin n × Fin 4, ¬ ∃ u, ι u = p := by
      by_contra h
      push Not at h
      exact hnot_surj h
    obtain ⟨⟨i_star, a_star⟩, hstar⟩ := hstar_ex
    let yOf (w : Idx → ℝ) (v : Var n) : ℝ :=
      if h : v = v₀ then 1 else w ((ι ⟨v, h⟩).1, v₀, (ι ⟨v, h⟩).2)
    let Ψ : (Idx → ℝ) → (Idx → ℝ) := fun w idx =>
      match idx with
      | (i, v, a) =>
        if v = v₀ then
          MvPolynomial.eval (yOf w) (comp (P i).toQuatPoly a) -
            ∑ v' ∈ Finset.univ.erase v₀, w (i, v', a) * (yOf w v') ^ (D i)
        else w (i, v, a)
    have hsub : Bad v₀ ⊆ Set.range Ψ := by
      rintro c ⟨y, hy0, hcy⟩
      let w : Idx → ℝ := fun idx =>
        match idx with
        | (i, v, a) =>
          if v = v₀ then
            if h : ∃ u : {v' : Var n // v' ≠ v₀}, ι u = (i, a) then y h.choose.1 else 0
          else c (i, v, a)
      refine ⟨w, ?_⟩
      have hyOf : yOf w = y := by
        funext v
        by_cases hv : v = v₀
        · subst hv; simp [yOf, hy0]
        · simp only [yOf, dif_neg hv, w, ite_true]
          have hex : ∃ u : {v' : Var n // v' ≠ v₀}, ι u = ι ⟨v, hv⟩ := ⟨⟨v, hv⟩, rfl⟩
          rw [dif_pos hex]
          have hchoose : hex.choose = ⟨v, hv⟩ := ι.injective hex.choose_spec
          rw [hchoose]
      funext ⟨i, v, a⟩
      by_cases hv : v = v₀
      · rw [hv]
        simp only [Ψ, ite_true, hyOf]
        have hsum := hcy i a
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), hy0, one_pow, mul_one] at hsum
        have htail : ∑ v' ∈ Finset.univ.erase v₀, w (i, v', a) * (y v') ^ (D i) =
            ∑ v' ∈ Finset.univ.erase v₀, c (i, v', a) * (y v') ^ (D i) := by
          refine Finset.sum_congr rfl fun v' hv' => ?_
          have hne : v' ≠ v₀ := Finset.ne_of_mem_erase hv'
          simp [w, hne]
        rw [htail]
        linarith
      · simp [Ψ, w, hv]
    have hΨ_diff : Differentiable ℝ Ψ := by
      apply differentiable_pi.mpr
      rintro ⟨i, v, a⟩
      by_cases hv : v = v₀
      · simp only [Ψ, hv, ite_true]
        have hy_diff : ∀ v' : Var n, Differentiable ℝ (fun w => yOf w v') := by
          intro v'
          by_cases hv' : v' = v₀
          · simp only [yOf, dif_pos hv']; exact differentiable_const 1
          · simp only [yOf, dif_neg hv']; exact differentiable_apply _
        refine (differentiable_mvPoly_eval (comp (P i).toQuatPoly a) hy_diff).sub ?_
        apply Differentiable.fun_sum
        intro v' _
        exact (differentiable_apply (i, v', a)).mul ((hy_diff v').pow (D i))
      · simp only [Ψ, hv, ite_false]
        exact differentiable_apply (i, v, a)
    let e : Idx → ℝ := Pi.single (i_star, v₀, a_star) 1
    have hΨ_const : ∀ (w : Idx → ℝ) (t : ℝ), Ψ (w + t • e) = Ψ w := by
      intro w t
      have hy_eq : yOf (w + t • e) = yOf w := by
        funext v
        by_cases hv : v = v₀
        · simp [yOf, hv]
        · simp only [yOf, dif_neg hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hne : ((ι ⟨v, hv⟩).1, v₀, (ι ⟨v, hv⟩).2) ≠ (i_star, v₀, a_star) := by
            intro heq
            apply hstar
            rcases Prod.mk.inj heq with ⟨h1, h2⟩
            exact ⟨⟨v, hv⟩, Prod.ext h1 (Prod.mk.inj h2).2⟩
          simp [e, Pi.single_eq_of_ne hne]
      funext ⟨i, v, a⟩
      by_cases hv : v = v₀
      · simp only [Ψ, hv, ite_true, hy_eq]
        congr 1
        refine Finset.sum_congr rfl fun v' hv' => ?_
        have hne' : v' ≠ v₀ := Finset.ne_of_mem_erase hv'
        have hne : (i, v', a) ≠ (i_star, v₀, a_star) := fun h => hne' (congrArg (fun p => p.2.1) h)
        simp [e, Pi.single_eq_of_ne hne]
      · have hne : (i, v, a) ≠ (i_star, v₀, a_star) := fun h => hv (congrArg (fun p => p.2.1) h)
        simp [Ψ, hv, e, Pi.single_eq_of_ne hne]
    have hdet : ∀ w : Idx → ℝ, (fderiv ℝ Ψ w).det = 0 := by
      intro w
      have hd1 : HasDerivAt (fun t : ℝ => w + t • e) e 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add w
      have hd2 : HasDerivAt (fun t : ℝ => Ψ (w + t • e)) ((fderiv ℝ Ψ w) e) 0 := by
        have h0 : w + (0 : ℝ) • e = w := by simp
        have hf : HasFDerivAt Ψ (fderiv ℝ Ψ w) (w + (0 : ℝ) • e) := by
          rw [h0]; exact (hΨ_diff w).hasFDerivAt
        exact hf.comp_hasDerivAt 0 hd1
      have hd3 : HasDerivAt (fun t : ℝ => Ψ (w + t • e)) 0 0 := by
        have hfun : (fun t : ℝ => Ψ (w + t • e)) = fun _ => Ψ w := funext (hΨ_const w)
        rw [hfun]
        exact hasDerivAt_const 0 (Ψ w)
      have hzero : (fderiv ℝ Ψ w) e = 0 := hd2.unique hd3
      have he_ne : e ≠ 0 := by
        intro h0
        have h1 := congrFun h0 (i_star, v₀, a_star)
        simp [e] at h1
      change LinearMap.det (fderiv ℝ Ψ w).toLinearMap = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
      intro hker
      have hmem : e ∈ LinearMap.ker (fderiv ℝ Ψ w).toLinearMap := hzero
      rw [hker] at hmem
      exact he_ne hmem
    have hrange_zero : (volume : Measure (Idx → ℝ)) (Set.range Ψ) = 0 := by
      rw [← Set.image_univ]
      exact MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
        (fun w _ => (hΨ_diff w).hasFDerivAt.hasFDerivWithinAt) (fun w _ => hdet w)
    exact measure_mono_null hsub hrange_zero
  have hunion_zero : (volume : Measure (Idx → ℝ)) (⋃ v₀ : Var n, Bad v₀) = 0 :=
    measure_iUnion_null hBad_zero
  let δ : ℝ := ε / (8 * (n + 1 : ℝ))
  have hδ : 0 < δ := by positivity
  have hball_pos : 0 < (volume : Measure (Idx → ℝ)) (Metric.ball (0 : Idx → ℝ) δ) :=
    Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self hδ⟩
  have hex_c : ∃ c : Idx → ℝ, c ∈ Metric.ball (0 : Idx → ℝ) δ ∧ c ∉ ⋃ v₀ : Var n, Bad v₀ := by
    by_contra h
    push Not at h
    have hle : (volume : Measure (Idx → ℝ)) (Metric.ball (0 : Idx → ℝ) δ) ≤
        (volume : Measure (Idx → ℝ)) (⋃ v₀ : Var n, Bad v₀) := measure_mono h
    rw [hunion_zero] at hle
    exact (not_le_of_gt hball_pos) hle
  obtain ⟨c, hc_ball, hc_good⟩ := hex_c
  have hc_lt : ∀ idx : Idx, |c idx| < δ := by
    intro idx
    have hnorm : ‖c‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hc_ball
    exact lt_of_le_of_lt (norm_le_pi_norm c idx) hnorm
  have hR_exists : ∀ i : Fin n, ∃ r : Poly n (D i),
      ∀ a : Fin 4, comp r.toQuatPoly a =
        - ∑ v : Var n, MvPolynomial.C (c (i, v, a)) * (MvPolynomial.X v) ^ (D i) := by
    intro i
    apply toQuatPoly_surjective
    intro a
    apply MvPolynomial.IsHomogeneous.neg
    apply MvPolynomial.IsHomogeneous.sum
    intro v _
    have h1 : (MvPolynomial.C (c (i, v, a)) : RPoly n).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ _
    have h2 : ((MvPolynomial.X v : RPoly n) ^ (D i)).IsHomogeneous (D i) := by
      simpa using (MvPolynomial.isHomogeneous_X ℝ v).pow (D i)
    simpa using h1.mul h2
  choose R hR using hR_exists
  refine ⟨R, ?_, ?_⟩
  · intro i x hx
    have hcoord_le : ∀ v : Var n, |coords x v| ≤ 1 := by
      rintro ⟨j, b⟩
      have hxj : ‖x j‖ ≤ 1 := (norm_le_pi_norm x j).trans hx.le
      fin_cases b
      · exact (Complex.abs_re_le_norm (x j)).trans hxj
      · exact (Complex.abs_im_le_norm (x j)).trans hxj
    have hcomp_lt : ∀ a : Fin 4,
        |MvPolynomial.eval (coords x) (comp (R i).toQuatPoly a)| < ε / 4 := by
      intro a
      rw [hR i a, map_neg, abs_neg, map_sum]
      calc |∑ v : Var n, MvPolynomial.eval (coords x)
              (MvPolynomial.C (c (i, v, a)) * (MvPolynomial.X v) ^ (D i))|
          ≤ ∑ v : Var n, |c (i, v, a) * (coords x v) ^ (D i)| := by
            simp only [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v : Var n, |c (i, v, a)| := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [abs_mul, abs_pow]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (hcoord_le v))
        _ < ∑ _v : Var n, δ := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => hc_lt (i, v, a)
        _ = ε / 4 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
              Fintype.card_fin, δ]
            push_cast
            have hne : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
            ring
    have hq := quat_norm_le_sum_abs ((R i).eval x)
    have hev := eval_eq_toQuatPoly (R i) x
    have h0 := hcomp_lt 0
    have h1 := hcomp_lt 1
    have h2 := hcomp_lt 2
    have h3 := hcomp_lt 3
    have hr0 : ((R i).eval x).re = MvPolynomial.eval (coords x) (R i).toQuatPoly.re :=
      congrArg QuaternionAlgebra.re hev
    have hr1 : ((R i).eval x).imI = MvPolynomial.eval (coords x) (R i).toQuatPoly.imI :=
      congrArg QuaternionAlgebra.imI hev
    have hr2 : ((R i).eval x).imJ = MvPolynomial.eval (coords x) (R i).toQuatPoly.imJ :=
      congrArg QuaternionAlgebra.imJ hev
    have hr3 : ((R i).eval x).imK = MvPolynomial.eval (coords x) (R i).toQuatPoly.imK :=
      congrArg QuaternionAlgebra.imK hev
    rw [hr0, hr1, hr2, hr3] at hq
    change |MvPolynomial.eval (coords x) (R i).toQuatPoly.re| < ε / 4 at h0
    change |MvPolynomial.eval (coords x) (R i).toQuatPoly.imI| < ε / 4 at h1
    change |MvPolynomial.eval (coords x) (R i).toQuatPoly.imJ| < ε / 4 at h2
    change |MvPolynomial.eval (coords x) (R i).toQuatPoly.imK| < ε / 4 at h3
    linarith
  · rintro ⟨x, hx, hPR⟩
    have hcx : coords x ≠ 0 := (coords_ne_zero_iff x).mpr hx
    have ⟨v₀, hv₀⟩ : ∃ v₀ : Var n, coords x v₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hcx (funext h)
    apply hc_good
    refine Set.mem_iUnion.mpr ⟨v₀, (coords x v₀)⁻¹ • coords x, ?_, ?_⟩
    · simp [hv₀]
    · intro i a
      have hPRi := hPR i
      rw [Poly.eval, eval_eq_toQuatPoly, eval_eq_toQuatPoly] at hPRi
      have hcomp_eq : MvPolynomial.eval (coords x) (comp (P i).toQuatPoly a) +
          MvPolynomial.eval (coords x) (comp (R i).toQuatPoly a) = 0 := by
        fin_cases a
        · exact congrArg QuaternionAlgebra.re hPRi
        · exact congrArg QuaternionAlgebra.imI hPRi
        · exact congrArg QuaternionAlgebra.imJ hPRi
        · exact congrArg QuaternionAlgebra.imK hPRi
      have hhomP : MvPolynomial.eval ((coords x v₀)⁻¹ • coords x) (comp (P i).toQuatPoly a) =
          (coords x v₀)⁻¹ ^ (D i) * MvPolynomial.eval (coords x) (comp (P i).toQuatPoly a) :=
        mvPoly_homog_eval_smul (toQuatPoly_homog (P i) a) _ _
      have hhomR : MvPolynomial.eval ((coords x v₀)⁻¹ • coords x) (comp (R i).toQuatPoly a) =
          (coords x v₀)⁻¹ ^ (D i) * MvPolynomial.eval (coords x) (comp (R i).toQuatPoly a) :=
        mvPoly_homog_eval_smul (toQuatPoly_homog (R i) a) _ _
      have hsum0 : MvPolynomial.eval ((coords x v₀)⁻¹ • coords x) (comp (P i).toQuatPoly a) +
          MvPolynomial.eval ((coords x v₀)⁻¹ • coords x) (comp (R i).toQuatPoly a) = 0 := by
        rw [hhomP, hhomR, ← mul_add, hcomp_eq, mul_zero]
      rw [hR i a, map_neg, map_sum] at hsum0
      simp only [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X] at hsum0
      linarith

/-! Part 3: Real Projective Nullstellensatz / Positivstellensatz -/

private def sphereIdeal (n : ℕ) : Ideal (RPoly n) :=
  Ideal.span {normSqPoly n - 1}

private abbrev SphRing (n : ℕ) := RPoly n ⧸ sphereIdeal n

private def sphMk (n : ℕ) : RPoly n →+* SphRing n :=
  Ideal.Quotient.mk (sphereIdeal n)

private def SphSOS (n : ℕ) : Set (SphRing n) :=
  {a | ∃ (m : ℕ) (s : Fin m → SphRing n), a = ∑ j : Fin m, (s j) ^ 2}

private lemma sphSOS_zero : (0 : SphRing n) ∈ SphSOS n :=
  ⟨0, Fin.elim0, by simp⟩

private lemma sphSOS_one : (1 : SphRing n) ∈ SphSOS n :=
  ⟨1, fun _ => 1, by simp⟩

private lemma sphSOS_sq (a : SphRing n) : a ^ 2 ∈ SphSOS n :=
  ⟨1, fun _ => a, by simp⟩

private lemma sphSOS_add {a b : SphRing n} (ha : a ∈ SphSOS n) (hb : b ∈ SphSOS n) :
    a + b ∈ SphSOS n := by
  rcases ha with ⟨m₁, s₁, rfl⟩
  rcases hb with ⟨m₂, s₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.append s₁ s₂, ?_⟩
  rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · simp [Fin.append_left]
  · simp [Fin.append_right]

private lemma sphSOS_mul {a b : SphRing n} (ha : a ∈ SphSOS n) (hb : b ∈ SphSOS n) :
    a * b ∈ SphSOS n := by
  rcases ha with ⟨m₁, s₁, rfl⟩
  rcases hb with ⟨m₂, s₂, rfl⟩
  let e : Fin (m₁ * m₂) ≃ Fin m₁ × Fin m₂ := finProdFinEquiv.symm
  refine ⟨m₁ * m₂, fun k => s₁ (e k).1 * s₂ (e k).2, ?_⟩
  rw [Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma sphSOS_smul_nonneg {r : ℝ} (hr : 0 ≤ r) {a : SphRing n} (ha : a ∈ SphSOS n) :
    r • a ∈ SphSOS n := by
  rcases ha with ⟨m, s, rfl⟩
  refine ⟨m, fun j => Real.sqrt r • s j, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_pow, Real.sq_sqrt hr]

private lemma sphSOS_algebraMap_nonneg {r : ℝ} (hr : 0 ≤ r) :
    algebraMap ℝ (SphRing n) r ∈ SphSOS n := by
  simpa [Algebra.algebraMap_eq_smul_one] using sphSOS_smul_nonneg (n := n) hr sphSOS_one

private lemma sphMk_normSq : sphMk n (normSqPoly n) = 1 := by
  rw [sphMk, ← map_one (Ideal.Quotient.mk (sphereIdeal n)),
    Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

private lemma half_smul_eq (x y : SphRing n) (h : (2 : ℝ) • x = y) :
    x = (1 / 2 : ℝ) • y := by
  rw [← h, smul_smul]
  norm_num

private lemma sphSOS_order_unit (a : SphRing n) :
    ∃ M : ℝ, 0 ≤ M ∧
      algebraMap ℝ (SphRing n) M - a ∈ SphSOS n ∧
      algebraMap ℝ (SphRing n) M + a ∈ SphSOS n := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨|c|, abs_nonneg c, ?_, ?_⟩
    · have h1 : algebraMap ℝ (SphRing n) |c| - Ideal.Quotient.mk (sphereIdeal n) (MvPolynomial.C c) =
          algebraMap ℝ (SphRing n) (|c| - c) := by
        rw [map_sub]; rfl
      rw [h1]
      exact sphSOS_algebraMap_nonneg (sub_nonneg.mpr (le_abs_self c))
    · have h2 : algebraMap ℝ (SphRing n) |c| + Ideal.Quotient.mk (sphereIdeal n) (MvPolynomial.C c) =
          algebraMap ℝ (SphRing n) (|c| + c) := by
        rw [map_add]; rfl
      rw [h2]
      exact sphSOS_algebraMap_nonneg (by linarith [neg_abs_le c])
  | add p q hp hq =>
    rcases hp with ⟨M₁, hM₁, hm1, hp1⟩
    rcases hq with ⟨M₂, hM₂, hm2, hp2⟩
    refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, ?_, ?_⟩
    · convert sphSOS_add hm1 hm2 using 1
      rw [map_add, map_add]; ring
    · convert sphSOS_add hp1 hp2 using 1
      rw [map_add, map_add]; ring
  | mul_X p v hp =>
    rcases hp with ⟨M₁, hM₁, hm1, hp1⟩
    let xv : SphRing n := Ideal.Quotient.mk (sphereIdeal n) (MvPolynomial.X v)
    have h1x2 : 1 - xv ^ 2 ∈ SphSOS n := by
      have hsum : ∑ u : Var n, (Ideal.Quotient.mk (sphereIdeal n) (MvPolynomial.X u)) ^ 2 = 1 := by
        have h := sphMk_normSq (n := n)
        simpa [sphMk, normSqPoly, map_sum, map_pow] using h
      have hsub : 1 - xv ^ 2 =
          ∑ u ∈ Finset.univ.erase v, (Ideal.Quotient.mk (sphereIdeal n) (MvPolynomial.X u)) ^ 2 := by
        rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        ring
      rw [hsub]
      classical
      let e := (Finset.univ.erase v).equivFin
      refine ⟨(Finset.univ.erase v).card, fun j =>
        Ideal.Quotient.mk (sphereIdeal n) (MvPolynomial.X (e.symm j).1), ?_⟩
      rw [← Finset.sum_coe_sort (Finset.univ.erase v)]
      exact (Equiv.sum_comp e.symm _).symm
    have h1mx : 1 - xv ∈ SphSOS n := by
      have heq : 1 - xv = (1 / 2 : ℝ) • ((1 - xv) ^ 2 + (1 - xv ^ 2)) := by
        apply half_smul_eq
        rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
        ring
      rw [heq]
      exact sphSOS_smul_nonneg (by positivity) (sphSOS_add (sphSOS_sq _) h1x2)
    have h1px : 1 + xv ∈ SphSOS n := by
      have heq : 1 + xv = (1 / 2 : ℝ) • ((1 + xv) ^ 2 + (1 - xv ^ 2)) := by
        apply half_smul_eq
        rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
        ring
      rw [heq]
      exact sphSOS_smul_nonneg (by positivity) (sphSOS_add (sphSOS_sq _) h1x2)
    refine ⟨M₁, hM₁, ?_, ?_⟩
    · have heq : algebraMap ℝ (SphRing n) M₁ -
          Ideal.Quotient.mk (sphereIdeal n) (p * MvPolynomial.X v) =
          (1 / 2 : ℝ) • ((algebraMap ℝ (SphRing n) M₁ - Ideal.Quotient.mk (sphereIdeal n) p) * (1 + xv) +
            (algebraMap ℝ (SphRing n) M₁ + Ideal.Quotient.mk (sphereIdeal n) p) * (1 - xv)) := by
        rw [map_mul]
        apply half_smul_eq
        rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
        ring
      rw [heq]
      exact sphSOS_smul_nonneg (by positivity)
        (sphSOS_add (sphSOS_mul hm1 h1px) (sphSOS_mul hp1 h1mx))
    · have heq : algebraMap ℝ (SphRing n) M₁ +
          Ideal.Quotient.mk (sphereIdeal n) (p * MvPolynomial.X v) =
          (1 / 2 : ℝ) • ((algebraMap ℝ (SphRing n) M₁ + Ideal.Quotient.mk (sphereIdeal n) p) * (1 + xv) +
            (algebraMap ℝ (SphRing n) M₁ - Ideal.Quotient.mk (sphereIdeal n) p) * (1 - xv)) := by
        rw [map_mul]
        apply half_smul_eq
        rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
        ring
      rw [heq]
      exact sphSOS_smul_nonneg (by positivity)
        (sphSOS_add (sphSOS_mul hp1 h1px) (sphSOS_mul hm1 h1mx))

private def sphEval (y : Var n → ℝ) (hy : ∑ v : Var n, (y v) ^ 2 = 1) :
    SphRing n →+* ℝ :=
  Ideal.Quotient.lift (sphereIdeal n) (MvPolynomial.eval y) (by
    intro p hp
    rw [sphereIdeal, Ideal.mem_span_singleton] at hp
    rcases hp with ⟨g, rfl⟩
    simp [normSqPoly, hy])

private lemma sphEval_mk (y : Var n → ℝ) (hy : ∑ v : Var n, (y v) ^ 2 = 1) (p : RPoly n) :
    sphEval y hy (sphMk n p) = MvPolynomial.eval y p :=
  Ideal.Quotient.lift_mk _ _ _

private lemma sphEval_sos_nonneg (y : Var n → ℝ) (hy : ∑ v : Var n, (y v) ^ 2 = 1)
    {q : SphRing n} (hq : q ∈ SphSOS n) : 0 ≤ sphEval y hy q := by
  rcases hq with ⟨m, s, rfl⟩
  rw [map_sum]
  exact Finset.sum_nonneg fun j _ => by rw [map_pow]; exact sq_nonneg _

private lemma exists_unit_var (n : ℕ) : ∃ y : Var n → ℝ, ∑ v : Var n, (y v) ^ 2 = 1 := by
  refine ⟨fun v => if v = (0, 0) then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single (0, 0)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma putinar_sphere (f : SphRing n)
    (hf : ∀ y : Var n → ℝ, (hy : ∑ v : Var n, (y v) ^ 2 = 1) → 0 < sphEval y hy f) :
    f ∈ SphSOS n := by
  classical
  by_contra hf_not
  obtain ⟨y₀, hy₀⟩ := exists_unit_var n
  let sublin (a : SphRing n) : ℝ := sInf {r : ℝ | algebraMap ℝ (SphRing n) r - a ∈ SphSOS n}
  have hS_ne : ∀ a : SphRing n, {r : ℝ | algebraMap ℝ (SphRing n) r - a ∈ SphSOS n}.Nonempty := by
    intro a
    obtain ⟨M, _, hM, _⟩ := sphSOS_order_unit a
    exact ⟨M, hM⟩
  have hS_bdd : ∀ a : SphRing n, BddBelow {r : ℝ | algebraMap ℝ (SphRing n) r - a ∈ SphSOS n} := by
    intro a
    refine ⟨sphEval y₀ hy₀ a, ?_⟩
    intro r hr
    have hnn := sphEval_sos_nonneg y₀ hy₀ hr
    rw [map_sub] at hnn
    have halg : sphEval y₀ hy₀ (algebraMap ℝ (SphRing n) r) = r := by
      change sphEval y₀ hy₀ (sphMk n (MvPolynomial.C r)) = r
      rw [sphEval_mk, MvPolynomial.eval_C]
    linarith
  have hsub_add : ∀ a b : SphRing n, sublin (a + b) ≤ sublin a + sublin b := by
    intro a b
    have h1 : ∀ r₁ ∈ {r : ℝ | algebraMap ℝ (SphRing n) r - a ∈ SphSOS n},
        ∀ r₂ ∈ {r : ℝ | algebraMap ℝ (SphRing n) r - b ∈ SphSOS n},
        sublin (a + b) ≤ r₁ + r₂ := by
      intro r₁ hr₁ r₂ hr₂
      apply csInf_le (hS_bdd (a + b))
      change algebraMap ℝ (SphRing n) (r₁ + r₂) - (a + b) ∈ SphSOS n
      convert sphSOS_add hr₁ hr₂ using 1
      rw [map_add]; ring
    have h2 : ∀ r₁ ∈ {r : ℝ | algebraMap ℝ (SphRing n) r - a ∈ SphSOS n},
        sublin (a + b) - r₁ ≤ sublin b := by
      intro r₁ hr₁
      exact le_csInf (hS_ne b) fun r₂ hr₂ => by linarith [h1 r₁ hr₁ r₂ hr₂]
    have h3 : sublin (a + b) - sublin b ≤ sublin a :=
      le_csInf (hS_ne a) fun r₁ hr₁ => by linarith [h2 r₁ hr₁]
    linarith
  have hsub_hom : ∀ c : ℝ, 0 < c → ∀ a : SphRing n, sublin (c • a) = c * sublin a := by
    intro c hc a
    apply le_antisymm
    · have hle : sublin (c • a) / c ≤ sublin a := by
        apply le_csInf (hS_ne a)
        intro r hr
        rw [div_le_iff₀ hc]
        apply csInf_le (hS_bdd (c • a))
        change algebraMap ℝ (SphRing n) (r * c) - c • a ∈ SphSOS n
        have heq : algebraMap ℝ (SphRing n) (r * c) - c • a =
            c • (algebraMap ℝ (SphRing n) r - a) := by
          rw [smul_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            smul_smul, mul_comm c r]
        rw [heq]
        exact sphSOS_smul_nonneg hc.le hr
      exact ((div_le_iff₀ hc).mp hle).trans_eq (mul_comm _ _)
    · have hle : c * sublin a ≤ sublin (c • a) := by
        apply le_csInf (hS_ne (c • a))
        intro r hr
        rw [← le_div_iff₀' hc]
        apply csInf_le (hS_bdd a)
        change algebraMap ℝ (SphRing n) (r / c) - a ∈ SphSOS n
        have heq : algebraMap ℝ (SphRing n) (r / c) - a =
            c⁻¹ • (algebraMap ℝ (SphRing n) r - c • a) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
            Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            smul_smul, div_eq_inv_mul]
        rw [heq]
        exact sphSOS_smul_nonneg (inv_nonneg.mpr hc.le) hr
      exact hle
  have hsub_one : sublin 1 ≤ 1 :=
    csInf_le (hS_bdd 1) (by simp [sphSOS_zero])
  have hsub_neg_one : sublin (-1) ≤ -1 :=
    csInf_le (hS_bdd (-1)) (by simp [sphSOS_zero])
  have hsub_neg_sos : ∀ q ∈ SphSOS n, sublin (-q) ≤ 0 := by
    intro q hq
    apply csInf_le (hS_bdd (-q))
    simpa using hq
  have hsub_neg_f : 0 ≤ sublin (-f) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr, hr0⟩ := (csInf_lt_iff (hS_bdd (-f)) (hS_ne (-f))).mp hlt
    have hr' : f + algebraMap ℝ (SphRing n) r ∈ SphSOS n := by
      simpa [sub_neg_eq_add, add_comm] using hr
    have hf_eq : f = (f + algebraMap ℝ (SphRing n) r) + algebraMap ℝ (SphRing n) (-r) := by
      rw [map_neg]; ring
    rw [hf_eq] at hf_not
    exact hf_not (sphSOS_add hr' (sphSOS_algebraMap_nonneg (by linarith)))
  have hsub_zero : sublin 0 = 0 := by
    apply le_antisymm
    · exact csInf_le (hS_bdd 0) (by simp [sphSOS_zero])
    · exact le_csInf (hS_ne 0) fun r hr => by
        have hnn := sphEval_sos_nonneg y₀ hy₀ hr
        have halg : sphEval y₀ hy₀ (algebraMap ℝ (SphRing n) r) = r := by
          change sphEval y₀ hy₀ (sphMk n (MvPolynomial.C r)) = r
          rw [sphEval_mk, MvPolynomial.eval_C]
        simp [halg] at hnn
        exact hnn
  have hnegf_ne : (-f : SphRing n) ≠ 0 := by
    intro h0
    have hf0 : f = 0 := neg_eq_zero.mp h0
    have hpos := hf y₀ hy₀
    rw [hf0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  let S₀ : Submodule ℝ (SphRing n) := Submodule.span ℝ {(-f : SphRing n)}
  let e₀ : ℝ ≃ₗ[ℝ] S₀ := LinearEquiv.toSpanNonzeroSingleton ℝ (SphRing n) (-f) hnegf_ne
  let φ₀ : S₀ →ₗ[ℝ] ℝ := (sublin (-f) • LinearMap.id).comp e₀.symm.toLinearMap
  have hφ₀_le : ∀ x : S₀, φ₀ x ≤ sublin x.1 := by
    intro x
    obtain ⟨t, rfl⟩ := e₀.surjective x
    have hval : φ₀ (e₀ t) = t * sublin (-f) := by
      simp [φ₀, smul_eq_mul, mul_comm]
    have hx1 : (e₀ t).1 = t • (-f) := rfl
    rw [hval, hx1]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hnt : 0 < -t := neg_pos.mpr ht
      have h0 := hsub_add (t • (-f)) ((-t) • (-f))
      rw [← add_smul, add_neg_cancel, zero_smul, hsub_zero, hsub_hom (-t) hnt (-f)] at h0
      linarith
    · simp [hsub_zero]
    · rw [hsub_hom t ht (-f)]
  obtain ⟨L_init, hL_ext, hL_le⟩ := exists_extension_of_le_sublinear
    ⟨S₀, φ₀⟩ sublin hsub_hom hsub_add hφ₀_le
  have hL_init_f : L_init f ≤ 0 := by
    have h1 : L_init (-f) = sublin (-f) := by
      have he := hL_ext (e₀ 1)
      change L_init ((1 : ℝ) • (-f)) = φ₀ (e₀ 1) at he
      simpa [φ₀] using he
    rw [map_neg] at h1
    linarith
  have hL_init_one : L_init 1 = 1 := by
    have h1 : L_init 1 ≤ 1 := (hL_le 1).trans hsub_one
    have h2 : L_init (-1) ≤ -1 := (hL_le (-1)).trans hsub_neg_one
    rw [map_neg] at h2
    linarith
  have hL_init_sos : ∀ q ∈ SphSOS n, 0 ≤ L_init q := by
    intro q hq
    have h1 := (hL_le (-q)).trans (hsub_neg_sos q hq)
    rw [map_neg] at h1
    linarith
  let K : Set (SphRing n → ℝ) :=
    {L | (∀ a b, L (a + b) = L a + L b) ∧
         (∀ (r : ℝ) a, L (r • a) = r * L a) ∧
         L 1 = 1 ∧
         ∀ q ∈ SphSOS n, 0 ≤ L q}
  have hL_init_mem : (L_init : SphRing n → ℝ) ∈ K :=
    ⟨fun a b => L_init.map_add a b, fun r a => L_init.map_smul r a, hL_init_one, hL_init_sos⟩
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {L : SphRing n → ℝ | ∀ a b, L (a + b) = L a + L b} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (continuous_apply (a + b)) ((continuous_apply a).add (continuous_apply b))
    have h2 : IsClosed {L : SphRing n → ℝ | ∀ (r : ℝ) a, L (r • a) = r * L a} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun r => isClosed_iInter fun a =>
        isClosed_eq (continuous_apply (r • a)) (continuous_const.mul (continuous_apply a))
    have h3 : IsClosed {L : SphRing n → ℝ | L 1 = 1} :=
      isClosed_eq (continuous_apply 1) continuous_const
    have h4 : IsClosed {L : SphRing n → ℝ | ∀ q ∈ SphSOS n, 0 ≤ L q} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun q => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply q)
    exact h1.inter (h2.inter (h3.inter h4))
  choose M hM_nn hM_sub hM_add using sphSOS_order_unit (n := n)
  have hK_sub : K ⊆ Set.pi Set.univ (fun a => Set.Icc (-M a) (M a)) := by
    intro L hL a _
    rcases hL with ⟨hadd, hsmul, hone, hsos⟩
    have halg : ∀ r : ℝ, L (algebraMap ℝ (SphRing n) r) = r := by
      intro r
      rw [Algebra.algebraMap_eq_smul_one, hsmul, hone, mul_one]
    have hneg : ∀ x, L (-x) = -L x := by
      intro x
      have := hsmul (-1) x
      simpa using this
    have hsub : ∀ x y, L (x - y) = L x - L y := by
      intro x y
      rw [sub_eq_add_neg, hadd, hneg, sub_eq_add_neg]
    have hle := hsos _ (hM_sub a)
    have hge := hsos _ (hM_add a)
    rw [hsub, halg] at hle
    rw [hadd, halg] at hge
    exact ⟨by linarith, by linarith⟩
  have hK_comp : IsCompact K :=
    (isCompact_univ_pi fun a => isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  obtain ⟨L_min, hL_minK, hL_min⟩ :=
    hK_comp.exists_isMinOn ⟨_, hL_init_mem⟩ (continuous_apply f).continuousOn
  let m : ℝ := L_min f
  have hm_le : m ≤ 0 := (hL_min hL_init_mem).trans hL_init_f
  let F : Set (SphRing n → ℝ) := {L ∈ K | L f = m}
  have hF_comp : IsCompact F :=
    hK_comp.of_isClosed_subset (hK_closed.inter (isClosed_eq (continuous_apply f) continuous_const))
      (fun _ h => h.1)
  have hF_ne : F.Nonempty := ⟨L_min, hL_minK, rfl⟩
  have hF_ext : IsExtreme ℝ K F := by
    refine ⟨fun _ h => h.1, ?_⟩
    rintro L₁ hL₁ L₂ hL₂ L hLF ⟨t₁, t₂, ht₁, ht₂, ht12, hcomb⟩
    have hLf : L f = m := hLF.2
    have heval : t₁ * L₁ f + t₂ * L₂ f = m := by
      have := congrFun hcomb f
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hLf] using this
    have h1 : m ≤ L₁ f := hL_min hL₁
    have h2 : m ≤ L₂ f := hL_min hL₂
    have h1eq : L₁ f = m := by nlinarith
    exact ⟨hL₁, h1eq⟩
  obtain ⟨L₀, hL₀F⟩ := hF_comp.extremePoints_nonempty hF_ne
  have hL₀_ext : L₀ ∈ K.extremePoints ℝ := hF_ext.extremePoints_subset_extremePoints hL₀F
  have hL₀K : L₀ ∈ K := hL₀_ext.1
  have hL₀f : L₀ f ≤ 0 := by
    have hmem : L₀ ∈ F := extremePoints_subset hL₀F
    linarith [hmem.2]
  rcases hL₀K with ⟨hL₀_add, hL₀_smul, hL₀_one, hL₀_sos⟩
  have hL₀_neg : ∀ x, L₀ (-x) = -L₀ x := fun x => by simpa using hL₀_smul (-1) x
  have hL₀_sub : ∀ x y, L₀ (x - y) = L₀ x - L₀ y := fun x y => by
    rw [sub_eq_add_neg, hL₀_add, hL₀_neg, sub_eq_add_neg]
  have hL₀_alg : ∀ r : ℝ, L₀ (algebraMap ℝ (SphRing n) r) = r := fun r => by
    rw [Algebra.algebraMap_eq_smul_one, hL₀_smul, hL₀_one, mul_one]
  have hL₀_mul_unit : ∀ a : SphRing n, a ∈ SphSOS n → 1 - a ∈ SphSOS n →
      ∀ x : SphRing n, L₀ (a * x) = L₀ a * L₀ x := by
    intro a ha h1a x
    set t : ℝ := L₀ a
    have ht0 : 0 ≤ t := hL₀_sos a ha
    have ht1 : t ≤ 1 := by
      have h := hL₀_sos (1 - a) h1a
      rw [hL₀_sub, hL₀_one] at h
      linarith
    rcases eq_or_lt_of_le ht0 with ht_eq0 | ht_pos
    · have h0 : L₀ (a * x) = 0 := by
        have h1 := hL₀_sos _ (sphSOS_mul ha (hM_sub x))
        have h2 := hL₀_sos _ (sphSOS_mul ha (hM_add x))
        rw [mul_sub, hL₀_sub, mul_comm a, ← Algebra.smul_def, hL₀_smul] at h1
        rw [mul_add, hL₀_add, mul_comm a, ← Algebra.smul_def, hL₀_smul] at h2
        change 0 ≤ M x * t - L₀ (a * x) at h1
        change 0 ≤ M x * t + L₀ (a * x) at h2
        rw [← ht_eq0, mul_zero] at h1 h2
        linarith
      rw [h0, ← ht_eq0, zero_mul]
    · rcases eq_or_lt_of_le ht1 with ht_eq1 | ht_lt1
      · have h1ma0 : L₀ (1 - a) = 0 := by rw [hL₀_sub, hL₀_one]; linarith
        have h0 : L₀ ((1 - a) * x) = 0 := by
          have h1 := hL₀_sos _ (sphSOS_mul h1a (hM_sub x))
          have h2 := hL₀_sos _ (sphSOS_mul h1a (hM_add x))
          rw [mul_sub, hL₀_sub, mul_comm (1 - a), ← Algebra.smul_def, hL₀_smul, h1ma0] at h1
          rw [mul_add, hL₀_add, mul_comm (1 - a), ← Algebra.smul_def, hL₀_smul, h1ma0] at h2
          linarith
        have hsub' : L₀ x - L₀ (a * x) = 0 := by
          rw [← hL₀_sub]
          simpa [sub_mul] using h0
        rw [ht_eq1, one_mul]
        linarith
      · let G₁ : SphRing n → ℝ := fun u => t⁻¹ * L₀ (a * u)
        let G₂ : SphRing n → ℝ := fun u => (1 - t)⁻¹ * L₀ ((1 - a) * u)
        have hG₁K : G₁ ∈ K := by
          refine ⟨fun u v => ?_, fun r u => ?_, ?_, fun q hq => ?_⟩
          · simp only [G₁, mul_add, hL₀_add]
          · simp only [G₁, mul_smul_comm, hL₀_smul]; ring
          · simp only [G₁, mul_one]; exact inv_mul_cancel₀ ht_pos.ne'
          · exact mul_nonneg (inv_nonneg.mpr ht_pos.le) (hL₀_sos _ (sphSOS_mul ha hq))
        have hG₂K : G₂ ∈ K := by
          refine ⟨fun u v => ?_, fun r u => ?_, ?_, fun q hq => ?_⟩
          · simp only [G₂, mul_add, hL₀_add]
          · simp only [G₂, mul_smul_comm, hL₀_smul]; ring
          · simp only [G₂, mul_one, hL₀_sub, hL₀_one]
            exact inv_mul_cancel₀ (sub_pos.mpr ht_lt1).ne'
          · exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr ht_lt1).le)
              (hL₀_sos _ (sphSOS_mul h1a hq))
        have hseg : L₀ ∈ openSegment ℝ G₁ G₂ := by
          refine ⟨t, 1 - t, ht_pos, sub_pos.mpr ht_lt1, add_sub_cancel _ _, ?_⟩
          funext u
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, G₁, G₂]
          rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul,
            ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr ht_lt1).ne', one_mul,
            ← hL₀_add, ← add_mul, add_sub_cancel, one_mul]
        have hG₁_eq : G₁ = L₀ := hL₀_ext.2 hG₁K hG₂K hseg
        have hx_eq := congrFun hG₁_eq x
        simp only [G₁] at hx_eq
        have := congrArg (fun r => t * r) hx_eq
        simpa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne'] using this
  have hL₀_mul : ∀ b x : SphRing n, L₀ (b * x) = L₀ b * L₀ x := by
    intro b x
    let B : ℝ := M b + 1
    have hB : 0 < B := by linarith [hM_nn b]
    have hBm : algebraMap ℝ (SphRing n) B - b ∈ SphSOS n := by
      have heq : algebraMap ℝ (SphRing n) B - b = (algebraMap ℝ (SphRing n) (M b) - b) + 1 := by
        simp [B, map_add]; ring
      rw [heq]
      exact sphSOS_add (hM_sub b) sphSOS_one
    have hBp : algebraMap ℝ (SphRing n) B + b ∈ SphSOS n := by
      have heq : algebraMap ℝ (SphRing n) B + b = (algebraMap ℝ (SphRing n) (M b) + b) + 1 := by
        simp [B, map_add]; ring
      rw [heq]
      exact sphSOS_add (hM_add b) sphSOS_one
    let a : SphRing n := (2 * B)⁻¹ • (algebraMap ℝ (SphRing n) B + b)
    have ha : a ∈ SphSOS n := sphSOS_smul_nonneg (by positivity) hBp
    have h1a : 1 - a ∈ SphSOS n := by
      have heq : 1 - a = (2 * B)⁻¹ • (algebraMap ℝ (SphRing n) B - b) := by
        have h1eq : (1 : SphRing n) = (2 * B)⁻¹ • ((2 * B) • (1 : SphRing n)) := by
          rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
        have h2B : (2 * B) • (1 : SphRing n) =
            algebraMap ℝ (SphRing n) B + algebraMap ℝ (SphRing n) B := by
          rw [← Algebra.algebraMap_eq_smul_one, two_mul, map_add]
        calc 1 - a
            = (2 * B)⁻¹ • (algebraMap ℝ (SphRing n) B + algebraMap ℝ (SphRing n) B) -
              (2 * B)⁻¹ • (algebraMap ℝ (SphRing n) B + b) := by
                dsimp [a]; rw [← h2B, ← h1eq]
          _ = (2 * B)⁻¹ • ((algebraMap ℝ (SphRing n) B + algebraMap ℝ (SphRing n) B) -
              (algebraMap ℝ (SphRing n) B + b)) := by rw [← smul_sub]
          _ = (2 * B)⁻¹ • (algebraMap ℝ (SphRing n) B - b) := by congr 1; ring
      rw [heq]
      exact sphSOS_smul_nonneg (by positivity) hBm
    have hb_eq : b = (2 * B) • a - algebraMap ℝ (SphRing n) B := by
      dsimp [a]
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
      ring
    have hb_val : L₀ b = 2 * B * L₀ a - B := by
      rw [hb_eq, hL₀_sub, hL₀_smul, hL₀_alg]
    calc L₀ (b * x)
        = L₀ (((2 * B) • a - algebraMap ℝ (SphRing n) B) * x) := by rw [← hb_eq]
      _ = L₀ ((2 * B) • (a * x) - B • x) := by rw [sub_mul, smul_mul_assoc, ← Algebra.smul_def]
      _ = 2 * B * L₀ (a * x) - B * L₀ x := by rw [hL₀_sub, hL₀_smul, hL₀_smul]
      _ = 2 * B * (L₀ a * L₀ x) - B * L₀ x := by rw [hL₀_mul_unit a ha h1a x]
      _ = (2 * B * L₀ a - B) * L₀ x := by ring
      _ = L₀ b * L₀ x := by rw [hb_val]
  let y : Var n → ℝ := fun v => L₀ (sphMk n (MvPolynomial.X v))
  have hL₀_eval : ∀ p : RPoly n, L₀ (sphMk n p) = MvPolynomial.eval y p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      change L₀ (algebraMap ℝ (SphRing n) r) = MvPolynomial.eval y (MvPolynomial.C r)
      rw [MvPolynomial.eval_C, hL₀_alg]
    | add p q hp hq =>
      rw [map_add, hL₀_add, hp, hq, map_add]
    | mul_X p v hp =>
      rw [map_mul, hL₀_mul, hp, map_mul, MvPolynomial.eval_X]
  have hy_sph : ∑ v : Var n, (y v) ^ 2 = 1 := by
    have h1 := hL₀_eval (normSqPoly n)
    rw [sphMk_normSq, hL₀_one] at h1
    simpa [normSqPoly, map_sum, map_pow, MvPolynomial.eval_X] using h1.symm
  obtain ⟨pf, rfl⟩ := Ideal.Quotient.mk_surjective f
  have hpos := hf y hy_sph
  have heq : sphEval y hy_sph (Ideal.Quotient.mk (sphereIdeal n) pf) =
      L₀ (Ideal.Quotient.mk (sphereIdeal n) pf) := by
    change sphEval y hy_sph (sphMk n pf) = L₀ (sphMk n pf)
    rw [sphEval_mk, hL₀_eval]
  linarith

private lemma homogeneousComponent_eval_neg (p : RPoly n) (k : ℕ) (y : Var n → ℝ) :
    MvPolynomial.eval (-y) (MvPolynomial.homogeneousComponent k p) =
      (-1 : ℝ) ^ k * MvPolynomial.eval y (MvPolynomial.homogeneousComponent k p) := by
  have h := mvPoly_homog_eval_smul (MvPolynomial.homogeneousComponent_isHomogeneous k p) (-1) y
  simpa using h

private lemma eval_even_sum (p : RPoly n) (M : ℕ) (hM : p.totalDegree ≤ 2 * M)
    (y : Var n → ℝ) :
    ∑ k ∈ Finset.range (M + 1),
      MvPolynomial.eval y (MvPolynomial.homogeneousComponent (2 * k) p) =
    (MvPolynomial.eval y p + MvPolynomial.eval (-y) p) / 2 := by
  have hsum : ∑ j ∈ Finset.range (2 * M + 2),
      MvPolynomial.eval y (MvPolynomial.homogeneousComponent j p) = MvPolynomial.eval y p := by
    rw [← map_sum (MvPolynomial.eval y)]
    congr 1
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    have hlt : p.totalDegree < j := by
      simp only [Finset.mem_range, not_lt] at hj
      omega
    exact MvPolynomial.homogeneousComponent_eq_zero j p hlt
  have hsum_neg : ∑ j ∈ Finset.range (2 * M + 2),
      (-1 : ℝ) ^ j * MvPolynomial.eval y (MvPolynomial.homogeneousComponent j p) =
      MvPolynomial.eval (-y) p := by
    have h := congrArg (MvPolynomial.eval (-y)) (MvPolynomial.sum_homogeneousComponent p)
    rw [map_sum] at h
    rw [← h]
    symm
    calc ∑ j ∈ Finset.range (p.totalDegree + 1),
          MvPolynomial.eval (-y) (MvPolynomial.homogeneousComponent j p)
        = ∑ j ∈ Finset.range (2 * M + 2),
          MvPolynomial.eval (-y) (MvPolynomial.homogeneousComponent j p) := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
          simp only [Finset.mem_range, not_lt] at hj
          rw [MvPolynomial.homogeneousComponent_eq_zero j p (by omega), map_zero]
      _ = ∑ j ∈ Finset.range (2 * M + 2),
          (-1 : ℝ) ^ j * MvPolynomial.eval y (MvPolynomial.homogeneousComponent j p) := by
          refine Finset.sum_congr rfl fun j _ => homogeneousComponent_eval_neg p j y
  have hsplit : ∀ m : ℕ, ∀ f : ℕ → ℝ,
      ∑ j ∈ Finset.range (2 * m), (f j + (-1 : ℝ) ^ j * f j) =
      2 * ∑ k ∈ Finset.range m, f (2 * k) := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, mul_add]
      have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
      have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [h1, h2]
      ring
  have h2M2 : 2 * M + 2 = 2 * (M + 1) := by ring
  rw [← hsum, ← hsum_neg, ← Finset.sum_add_distrib, h2M2, hsplit]
  ring

private lemma eval_odd_sum (p : RPoly n) (M : ℕ) (hM : p.totalDegree ≤ 2 * M)
    (y : Var n → ℝ) :
    ∑ k ∈ Finset.range (M + 1),
      MvPolynomial.eval y (MvPolynomial.homogeneousComponent (2 * k + 1) p) =
    (MvPolynomial.eval y p - MvPolynomial.eval (-y) p) / 2 := by
  have hsum : ∑ j ∈ Finset.range (2 * M + 2),
      MvPolynomial.eval y (MvPolynomial.homogeneousComponent j p) = MvPolynomial.eval y p := by
    rw [← map_sum (MvPolynomial.eval y)]
    congr 1
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    simp only [Finset.mem_range, not_lt] at hj
    exact MvPolynomial.homogeneousComponent_eq_zero j p (by omega)
  have hsum_neg : ∑ j ∈ Finset.range (2 * M + 2),
      (-1 : ℝ) ^ j * MvPolynomial.eval y (MvPolynomial.homogeneousComponent j p) =
      MvPolynomial.eval (-y) p := by
    have h := congrArg (MvPolynomial.eval (-y)) (MvPolynomial.sum_homogeneousComponent p)
    rw [map_sum] at h
    rw [← h]
    symm
    calc ∑ j ∈ Finset.range (p.totalDegree + 1),
          MvPolynomial.eval (-y) (MvPolynomial.homogeneousComponent j p)
        = ∑ j ∈ Finset.range (2 * M + 2),
          MvPolynomial.eval (-y) (MvPolynomial.homogeneousComponent j p) := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
          simp only [Finset.mem_range, not_lt] at hj
          rw [MvPolynomial.homogeneousComponent_eq_zero j p (by omega), map_zero]
      _ = ∑ j ∈ Finset.range (2 * M + 2),
          (-1 : ℝ) ^ j * MvPolynomial.eval y (MvPolynomial.homogeneousComponent j p) := by
          refine Finset.sum_congr rfl fun j _ => homogeneousComponent_eval_neg p j y
  have hsplit : ∀ m : ℕ, ∀ f : ℕ → ℝ,
      ∑ j ∈ Finset.range (2 * m), (f j - (-1 : ℝ) ^ j * f j) =
      2 * ∑ k ∈ Finset.range m, f (2 * k + 1) := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, mul_add]
      have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
      have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [h1, h2]
      ring
  have h2M2 : 2 * M + 2 = 2 * (M + 1) := by ring
  rw [← hsum, ← hsum_neg, ← Finset.sum_sub_distrib, h2M2, hsplit]
  ring

private lemma normSqPoly_homog (n : ℕ) : (normSqPoly n).IsHomogeneous 2 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro v _
  simpa using (MvPolynomial.isHomogeneous_X ℝ v).pow 2

private def homEven (M : ℕ) (p : RPoly n) : RPoly n :=
  ∑ k ∈ Finset.range (M + 1),
    (normSqPoly n) ^ (M - k) * MvPolynomial.homogeneousComponent (2 * k) p

private def homOdd (M : ℕ) (p : RPoly n) : RPoly n :=
  ∑ k ∈ Finset.range (M + 1),
    (normSqPoly n) ^ (M - k) * MvPolynomial.homogeneousComponent (2 * k + 1) p

private def homParity (M d : ℕ) (p : RPoly n) : RPoly n :=
  ∑ j ∈ (Finset.range (4 * M + 3 - d)).filter (fun j => Even (4 * M + 2 - d - j)),
    (normSqPoly n) ^ ((4 * M + 2 - d - j) / 2) * MvPolynomial.homogeneousComponent j p

private lemma homEven_isHomogeneous (M : ℕ) (p : RPoly n) :
    (homEven M p).IsHomogeneous (2 * M) := by
  apply MvPolynomial.IsHomogeneous.sum
  intro k hk
  have hk' : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 := (normSqPoly_homog n).pow (M - k)
  have h2 := MvPolynomial.homogeneousComponent_isHomogeneous (2 * k) p
  have hdeg : 2 * (M - k) + 2 * k = 2 * M := by omega
  rw [← hdeg]
  exact h1.mul h2

private lemma homOdd_isHomogeneous (M : ℕ) (p : RPoly n) :
    (homOdd M p).IsHomogeneous (2 * M + 1) := by
  apply MvPolynomial.IsHomogeneous.sum
  intro k hk
  have hk' : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 := (normSqPoly_homog n).pow (M - k)
  have h2 := MvPolynomial.homogeneousComponent_isHomogeneous (2 * k + 1) p
  have hdeg : 2 * (M - k) + (2 * k + 1) = 2 * M + 1 := by omega
  rw [← hdeg]
  exact h1.mul h2

private lemma homParity_isHomogeneous (M d : ℕ) (p : RPoly n) (hd : d ≤ 4 * M + 2) :
    (homParity M d p).IsHomogeneous (4 * M + 2 - d) := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j hj
  rw [Finset.mem_filter, Finset.mem_range] at hj
  have h1 := (normSqPoly_homog n).pow ((4 * M + 2 - d - j) / 2)
  have h2 := MvPolynomial.homogeneousComponent_isHomogeneous j p
  rcases hj.2 with ⟨q, hq⟩
  have hdeg : 2 * ((4 * M + 2 - d - j) / 2) + j = 4 * M + 2 - d := by omega
  have hmul := h1.mul h2
  rwa [hdeg] at hmul

private lemma eval_homEven_unit (M : ℕ) (p : RPoly n) (hM : p.totalDegree ≤ 2 * M)
    (u : Var n → ℝ) (hns : MvPolynomial.eval u (normSqPoly n) = 1) :
    MvPolynomial.eval u (homEven M p) =
      (MvPolynomial.eval u p + MvPolynomial.eval (-u) p) / 2 := by
  simp only [homEven, map_sum, map_mul, map_pow, hns, one_pow, one_mul]
  exact eval_even_sum p M hM u

private lemma eval_homOdd_unit (M : ℕ) (p : RPoly n) (hM : p.totalDegree ≤ 2 * M)
    (u : Var n → ℝ) (hns : MvPolynomial.eval u (normSqPoly n) = 1) :
    MvPolynomial.eval u (homOdd M p) =
      (MvPolynomial.eval u p - MvPolynomial.eval (-u) p) / 2 := by
  simp only [homOdd, map_sum, map_mul, map_pow, hns, one_pow, one_mul]
  exact eval_odd_sum p M hM u

private lemma eval_homParity_unit (M d : ℕ) (p : RPoly n) (hM : p.totalDegree + d ≤ 4 * M + 2)
    (u : Var n → ℝ) (hns : MvPolynomial.eval u (normSqPoly n) = 1) :
    MvPolynomial.eval u (homParity M d p) =
      (MvPolynomial.eval u p + (-1 : ℝ) ^ d * MvPolynomial.eval (-u) p) / 2 := by
  simp only [homParity, map_sum, map_mul, map_pow, hns, one_pow, one_mul]
  have hsum1 : ∑ j ∈ Finset.range (4 * M + 3 - d),
      MvPolynomial.eval u (MvPolynomial.homogeneousComponent j p) =
      MvPolynomial.eval u p := by
    rw [← map_sum (MvPolynomial.eval u)]
    congr 1
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    simp only [Finset.mem_range, not_lt] at hj
    exact MvPolynomial.homogeneousComponent_eq_zero j p (by omega)
  have hsum2 : ∑ j ∈ Finset.range (4 * M + 3 - d),
      (-1 : ℝ) ^ j * MvPolynomial.eval u (MvPolynomial.homogeneousComponent j p) =
      MvPolynomial.eval (-u) p := by
    have h := congrArg (MvPolynomial.eval (-u)) (MvPolynomial.sum_homogeneousComponent p)
    rw [map_sum] at h
    rw [← h]
    symm
    calc ∑ j ∈ Finset.range (p.totalDegree + 1),
          MvPolynomial.eval (-u) (MvPolynomial.homogeneousComponent j p)
        = ∑ j ∈ Finset.range (4 * M + 3 - d),
          MvPolynomial.eval (-u) (MvPolynomial.homogeneousComponent j p) := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
          simp only [Finset.mem_range, not_lt] at hj
          rw [MvPolynomial.homogeneousComponent_eq_zero j p (by omega), map_zero]
      _ = _ := Finset.sum_congr rfl fun j _ => homogeneousComponent_eval_neg p j u
  rw [← hsum1, ← hsum2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < 4 * M + 3 - d := Finset.mem_range.mp hj
  have hj_le : j ≤ 4 * M + 2 - d := by omega
  by_cases hev : Even (4 * M + 2 - d - j)
  · rw [if_pos hev]
    have hpar : Even (d + j) := by
      rcases hev with ⟨q, hq⟩
      exact ⟨2 * M + 1 - q, by omega⟩
    rcases hpar with ⟨q, hq⟩
    have hpow : (-1 : ℝ) ^ d * (-1 : ℝ) ^ j = 1 := by
      rw [← pow_add, hq, ← two_mul, pow_mul]; norm_num
    have hcalc : (MvPolynomial.eval u (MvPolynomial.homogeneousComponent j p) +
        (-1 : ℝ) ^ d * ((-1 : ℝ) ^ j *
          MvPolynomial.eval u (MvPolynomial.homogeneousComponent j p))) / 2 =
        MvPolynomial.eval u (MvPolynomial.homogeneousComponent j p) := by
      rw [← mul_assoc, hpow, one_mul]; ring
    exact hcalc.symm
  · rw [if_neg hev]
    have hodd : Odd (d + j) := by
      rw [Nat.not_even_iff_odd] at hev
      rcases hev with ⟨q, hq⟩
      exact ⟨2 * M - q, by omega⟩
    rcases hodd with ⟨q, hq⟩
    have hpow : (-1 : ℝ) ^ d * (-1 : ℝ) ^ j = -1 := by
      rw [← pow_add, hq, pow_succ, pow_mul]; norm_num
    have hcalc : (MvPolynomial.eval u (MvPolynomial.homogeneousComponent j p) +
        (-1 : ℝ) ^ d * ((-1 : ℝ) ^ j *
          MvPolynomial.eval u (MvPolynomial.homogeneousComponent j p))) / 2 = 0 := by
      rw [← mul_assoc, hpow]; ring
    exact hcalc.symm

private lemma sum_append_sq {R : Type*} [Semiring R] {a b : ℕ}
    (f : Fin a → R) (g : Fin b → R) :
    ∑ t : Fin (a + b), (Fin.append f g t) ^ 2 =
      (∑ i : Fin a, (f i) ^ 2) + (∑ j : Fin b, (g j) ^ 2) := by
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.append_right]

private lemma homogenize_sphere_cert {D : Fin n → ℕ} (P : System D)
    {r : ℕ} (s' : Fin r → RPoly n) (g : Fin n × Fin 4 → RPoly n)
    (hid_eval : ∀ u : Var n → ℝ, ∑ v : Var n, (u v) ^ 2 = 1 →
      1 + ∑ j : Fin r, (MvPolynomial.eval u (s' j)) ^ 2 =
      ∑ ic : Fin n × Fin 4, MvPolynomial.eval u (g ic) *
        MvPolynomial.eval u (comp (P ic.1).toQuatPoly ic.2)) :
    ∃ (k m : ℕ) (sqs : Fin m → RPoly n),
      (normSqPoly n) ^ k + ∑ t : Fin m, (sqs t) ^ 2 ∈ realIdeal P := by
  classical
  let M₁ : ℕ := Finset.univ.sup (fun j : Fin r => (s' j).totalDegree)
  let M₂ : ℕ := Finset.univ.sup (fun ic : Fin n × Fin 4 => (g ic).totalDegree + D ic.1)
  let M : ℕ := max M₁ M₂ + 1
  have hM_s : ∀ j : Fin r, (s' j).totalDegree ≤ 2 * M := fun j => by
    have h1 : (s' j).totalDegree ≤ M₁ :=
      Finset.le_sup (f := fun j : Fin r => (s' j).totalDegree) (Finset.mem_univ j)
    omega
  have hM_g : ∀ ic : Fin n × Fin 4, (g ic).totalDegree + D ic.1 ≤ 4 * M + 2 := fun ic => by
    have h1 : (g ic).totalDegree + D ic.1 ≤ M₂ :=
      Finset.le_sup (f := fun ic : Fin n × Fin 4 => (g ic).totalDegree + D ic.1) (Finset.mem_univ ic)
    omega
  let G : Fin n × Fin 4 → RPoly n := fun ic => homParity M (D ic.1) (g ic)
  let LHS : RPoly n :=
    (normSqPoly n) ^ (2 * M + 1) +
      ∑ j : Fin r, (normSqPoly n * (homEven M (s' j)) ^ 2 + (homOdd M (s' j)) ^ 2)
  let RHS : RPoly n :=
    ∑ ic : Fin n × Fin 4, G ic * comp (P ic.1).toQuatPoly ic.2
  have hLHS_hom : LHS.IsHomogeneous (4 * M + 2) := by
    apply MvPolynomial.IsHomogeneous.add
    · have h := (normSqPoly_homog n).pow (2 * M + 1)
      have hdeg : 2 * (2 * M + 1) = 4 * M + 2 := by ring
      rwa [hdeg] at h
    · apply MvPolynomial.IsHomogeneous.sum
      intro j _
      apply MvPolynomial.IsHomogeneous.add
      · have h1 := (homEven_isHomogeneous M (s' j)).pow 2
        have h2 := (normSqPoly_homog n).mul h1
        have hdeg : 2 + (2 * M) * 2 = 4 * M + 2 := by ring
        rwa [hdeg] at h2
      · have h1 := (homOdd_isHomogeneous M (s' j)).pow 2
        have hdeg : (2 * M + 1) * 2 = 4 * M + 2 := by ring
        rwa [hdeg] at h1
  have hRHS_hom : RHS.IsHomogeneous (4 * M + 2) := by
    apply MvPolynomial.IsHomogeneous.sum
    intro ic _
    have hD_le : D ic.1 ≤ 4 * M + 2 := by have := hM_g ic; omega
    have hG : (G ic).IsHomogeneous (4 * M + 2 - D ic.1) :=
      homParity_isHomogeneous M (D ic.1) (g ic) hD_le
    have hmul := hG.mul (toQuatPoly_homog (P ic.1) ic.2)
    have hdeg : (4 * M + 2 - D ic.1) + D ic.1 = 4 * M + 2 := by omega
    rwa [hdeg] at hmul
  have heval_eq : ∀ y : Var n → ℝ, MvPolynomial.eval y (LHS - RHS) = 0 := by
    intro y
    rw [map_sub, sub_eq_zero]
    by_cases hy0 : ∑ v : Var n, (y v) ^ 2 = 0
    · have hyz : y = 0 := by
        funext v
        have hsq : (y v) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun u _ => sq_nonneg _).mp hy0 v (Finset.mem_univ v)
        exact eq_zero_of_pow_eq_zero hsq
      rw [hyz]
      have h1 := mvPoly_homog_eval_smul hLHS_hom 0 (0 : Var n → ℝ)
      have h2 := mvPoly_homog_eval_smul hRHS_hom 0 (0 : Var n → ℝ)
      simp only [zero_smul, zero_pow (by omega : 4 * M + 2 ≠ 0), zero_mul] at h1 h2
      rw [h1, h2]
    · have hy_pos : 0 < ∑ v : Var n, (y v) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun v _ => sq_nonneg _) (Ne.symm hy0)
      let ρ : ℝ := Real.sqrt (∑ v : Var n, (y v) ^ 2)
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hy_pos
      let u : Var n → ℝ := ρ⁻¹ • y
      have hu_sph : ∑ v : Var n, (u v) ^ 2 = 1 := by
        simp only [u, ρ, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
          inv_pow, Real.sq_sqrt hy_pos.le]
        exact inv_mul_cancel₀ hy_pos.ne'
      have hy_eq : y = ρ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hρ_pos.ne']
      rw [hy_eq, mvPoly_homog_eval_smul hLHS_hom ρ u, mvPoly_homog_eval_smul hRHS_hom ρ u]
      congr 1
      have hns_u : MvPolynomial.eval u (normSqPoly n) = 1 := by
        simpa [normSqPoly, map_sum, map_pow, MvPolynomial.eval_X] using hu_sph
      have hLHS_u : MvPolynomial.eval u LHS =
          1 + ∑ j : Fin r, ((MvPolynomial.eval u (s' j)) ^ 2 +
            (MvPolynomial.eval (-u) (s' j)) ^ 2) / 2 := by
        simp only [LHS, map_add, map_pow, map_sum, map_mul, hns_u, one_pow, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [eval_homEven_unit M (s' j) (hM_s j) u hns_u,
          eval_homOdd_unit M (s' j) (hM_s j) u hns_u]
        ring
      have hRHS_u : MvPolynomial.eval u RHS =
          ∑ ic : Fin n × Fin 4,
            (MvPolynomial.eval u (g ic) * MvPolynomial.eval u (comp (P ic.1).toQuatPoly ic.2) +
             MvPolynomial.eval (-u) (g ic) * MvPolynomial.eval (-u) (comp (P ic.1).toQuatPoly ic.2)) / 2 := by
        simp only [RHS, map_sum, map_mul]
        refine Finset.sum_congr rfl fun ic _ => ?_
        have hFneg : MvPolynomial.eval (-u) (comp (P ic.1).toQuatPoly ic.2) =
            (-1 : ℝ) ^ (D ic.1) * MvPolynomial.eval u (comp (P ic.1).toQuatPoly ic.2) := by
          simpa using mvPoly_homog_eval_smul (toQuatPoly_homog (P ic.1) ic.2) (-1) u
        rw [eval_homParity_unit M (D ic.1) (g ic) (hM_g ic) u hns_u, hFneg]
        ring
      rw [hLHS_u, hRHS_u]
      have hu1 := hid_eval u hu_sph
      have hnu_sph : ∑ v : Var n, ((-u) v) ^ 2 = 1 := by
        simpa [Pi.neg_apply, neg_sq] using hu_sph
      have hu2 := hid_eval (-u) hnu_sph
      have hL_rew : (1 : ℝ) + ∑ j : Fin r,
          ((MvPolynomial.eval u (s' j)) ^ 2 + (MvPolynomial.eval (-u) (s' j)) ^ 2) / 2 =
          ((1 + ∑ j : Fin r, (MvPolynomial.eval u (s' j)) ^ 2) +
           (1 + ∑ j : Fin r, (MvPolynomial.eval (-u) (s' j)) ^ 2)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        ring
      have hR_rew : ∑ ic : Fin n × Fin 4,
          (MvPolynomial.eval u (g ic) * MvPolynomial.eval u (comp (P ic.1).toQuatPoly ic.2) +
           MvPolynomial.eval (-u) (g ic) * MvPolynomial.eval (-u) (comp (P ic.1).toQuatPoly ic.2)) / 2 =
          ((∑ ic : Fin n × Fin 4, MvPolynomial.eval u (g ic) *
              MvPolynomial.eval u (comp (P ic.1).toQuatPoly ic.2)) +
           (∑ ic : Fin n × Fin 4, MvPolynomial.eval (-u) (g ic) *
              MvPolynomial.eval (-u) (comp (P ic.1).toQuatPoly ic.2))) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
      rw [hL_rew, hR_rew, hu1, hu2]
  have hLHS_eq_RHS : LHS = RHS :=
    sub_eq_zero.mp ((hLHS_hom.sub hRHS_hom).eq_zero_of_forall_eval_eq_zero heval_eq)
  have hLHS_mem : LHS ∈ realIdeal P := by
    rw [hLHS_eq_RHS]
    exact (Ideal.mem_span_range_iff_exists_fun).mpr ⟨G, rfl⟩
  let eV : Var n ≃ Fin (Fintype.card (Var n)) := Fintype.equivFin (Var n)
  let sqs1 : Fin (r * Fintype.card (Var n)) → RPoly n :=
    fun k =>
      let p := finProdFinEquiv.symm k
      MvPolynomial.X (eV.symm p.2) * homEven M (s' p.1)
  let sqs2 : Fin r → RPoly n := fun j => homOdd M (s' j)
  let sqs : Fin (r * Fintype.card (Var n) + r) → RPoly n := Fin.append sqs1 sqs2
  have hA : ∑ j : Fin r, normSqPoly n * (homEven M (s' j)) ^ 2 =
      ∑ k : Fin (r * Fintype.card (Var n)), (sqs1 k) ^ 2 := by
    calc ∑ j : Fin r, normSqPoly n * (homEven M (s' j)) ^ 2
        = ∑ j : Fin r, ∑ v : Var n, (MvPolynomial.X v * homEven M (s' j)) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [normSqPoly, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ j : Fin r, ∑ k : Fin (Fintype.card (Var n)),
          (MvPolynomial.X (eV.symm k) * homEven M (s' j)) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => (Equiv.sum_comp eV.symm _).symm
      _ = ∑ p : Fin r × Fin (Fintype.card (Var n)),
          (MvPolynomial.X (eV.symm p.2) * homEven M (s' p.1)) ^ 2 :=
          (Fintype.sum_prod_type' _).symm
      _ = ∑ k : Fin (r * Fintype.card (Var n)), (sqs1 k) ^ 2 := by
          exact (Equiv.sum_comp finProdFinEquiv.symm _).symm
  have hsum_app : ∑ t : Fin (r * Fintype.card (Var n) + r), (sqs t) ^ 2 =
      (∑ k : Fin (r * Fintype.card (Var n)), (sqs1 k) ^ 2) +
      (∑ j : Fin r, (sqs2 j) ^ 2) :=
    sum_append_sq sqs1 sqs2
  have hLHS_sqs : LHS = (normSqPoly n) ^ (2 * M + 1) +
      ∑ t : Fin (r * Fintype.card (Var n) + r), (sqs t) ^ 2 := by
    rw [hsum_app, ← hA]
    dsimp only [LHS, sqs2]
    rw [Finset.sum_add_distrib]
  rw [hLHS_sqs] at hLHS_mem
  exact ⟨2 * M + 1, r * Fintype.card (Var n) + r, sqs, hLHS_mem⟩

private lemma real_projective_nullstellensatz (D : Fin n → ℕ) (P : System D) :
    Solvable P ↔
      ∀ (k m : ℕ) (s : Fin m → RPoly n),
        (normSqPoly n) ^ k + ∑ j : Fin m, (s j) ^ 2 ∉ realIdeal P := by
  classical
  constructor
  · rintro ⟨x, hx, hPx⟩ k m s hmem
    have hev_zero : ∀ p ∈ realIdeal P, MvPolynomial.eval (coords x) p = 0 := by
      intro p hp
      rw [realIdeal, Ideal.mem_span_range_iff_exists_fun] at hp
      rcases hp with ⟨g, rfl⟩
      rw [map_sum]
      refine Finset.sum_eq_zero fun ic _ => ?_
      rw [map_mul]
      have hi := hPx ic.1
      rw [eval_eq_toQuatPoly] at hi
      have hc0 : MvPolynomial.eval (coords x) (comp (P ic.1).toQuatPoly ic.2) = 0 := by
        rcases ic with ⟨i, c⟩
        fin_cases c
        · exact congrArg QuaternionAlgebra.re hi
        · exact congrArg QuaternionAlgebra.imI hi
        · exact congrArg QuaternionAlgebra.imJ hi
        · exact congrArg QuaternionAlgebra.imK hi
      rw [hc0, mul_zero]
    have h0 := hev_zero _ hmem
    have hcx : coords x ≠ 0 := (coords_ne_zero_iff x).mpr hx
    have ⟨v₀, hv₀⟩ : ∃ v₀ : Var n, coords x v₀ ≠ 0 := by
      by_contra h; push Not at h; exact hcx (funext h)
    have hns_pos : 0 < MvPolynomial.eval (coords x) (normSqPoly n) := by
      rw [normSqPoly, map_sum]
      calc (0 : ℝ) < (coords x v₀) ^ 2 := sq_pos_of_ne_zero hv₀
        _ ≤ ∑ v : Var n, (coords x v) ^ 2 :=
          Finset.single_le_sum (fun v _ => sq_nonneg _) (Finset.mem_univ v₀)
        _ = ∑ v : Var n, MvPolynomial.eval (coords x) ((MvPolynomial.X v) ^ 2) := by
          simp
    have hsum_nn : 0 ≤ ∑ j : Fin m, (MvPolynomial.eval (coords x) (s j)) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [map_add, map_pow, map_sum] at h0
    simp only [map_pow] at h0
    linarith [pow_pos hns_pos k]
  · intro hnot
    by_contra hnsol
    let H_P : RPoly n := ∑ ic : Fin n × Fin 4, (comp (P ic.1).toQuatPoly ic.2) ^ 2
    have hHP_mem : H_P ∈ realIdeal P := by
      refine Ideal.sum_mem _ fun ic _ => ?_
      rw [sq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨ic, rfl⟩)
    let S_sph : Set (Var n → ℝ) := {y | ∑ v : Var n, (y v) ^ 2 = 1}
    have hS_closed : IsClosed S_sph :=
      isClosed_eq (continuous_finsetSum _ fun v _ => (continuous_apply v).pow 2) continuous_const
    have hS_sub : S_sph ⊆ Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
      intro y hy v _
      have hv : (y v) ^ 2 ≤ 1 := by
        rw [← hy]
        exact Finset.single_le_sum (fun u _ => sq_nonneg _) (Finset.mem_univ v)
      exact ⟨by nlinarith, by nlinarith⟩
    have hS_comp : IsCompact S_sph :=
      (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
    have hS_ne : S_sph.Nonempty := exists_unit_var n
    have hHP_cont : Continuous (fun y : Var n → ℝ => MvPolynomial.eval y H_P) :=
      (differentiable_mvPoly_eval H_P (fun v => differentiable_apply v)).continuous
    obtain ⟨y_min, hy_minS, hy_min⟩ := hS_comp.exists_isMinOn hS_ne hHP_cont.continuousOn
    have hHP_pos : ∀ y ∈ S_sph, 0 < MvPolynomial.eval y H_P := by
      intro y hy
      have hnn : 0 ≤ MvPolynomial.eval y H_P := by
        rw [map_sum]
        exact Finset.sum_nonneg fun ic _ => by rw [map_pow]; exact sq_nonneg _
      rcases lt_or_eq_of_le hnn with hlt | heq
      · exact hlt
      · exfalso
        apply hnsol
        refine ⟨pointOfCoords y, ?_, fun i => ?_⟩
        · rw [← coords_ne_zero_iff, coords_pointOfCoords]
          intro h0
          have h1 : ∑ v : Var n, (y v) ^ 2 = 1 := hy
          simp [h0] at h1
        · rw [eval_eq_toQuatPoly, coords_pointOfCoords]
          have hsum0 : ∑ ic : Fin n × Fin 4,
              (MvPolynomial.eval y (comp (P ic.1).toQuatPoly ic.2)) ^ 2 = 0 := by
            simpa [H_P, map_sum, map_pow] using heq.symm
          have hall0 : ∀ ic : Fin n × Fin 4,
              MvPolynomial.eval y (comp (P ic.1).toQuatPoly ic.2) = 0 := by
            intro ic
            have hsq0 : (MvPolynomial.eval y (comp (P ic.1).toQuatPoly ic.2)) ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsum0 ic (Finset.mem_univ ic)
            exact eq_zero_of_pow_eq_zero hsq0
          ext
          · exact hall0 (i, 0)
          · exact hall0 (i, 1)
          · exact hall0 (i, 2)
          · exact hall0 (i, 3)
    set c : ℝ := MvPolynomial.eval y_min H_P / 2 with hc_def
    have hc_pos : 0 < c := half_pos (hHP_pos y_min hy_minS)
    have hf_pos : ∀ y : Var n → ℝ, (hy : ∑ v : Var n, (y v) ^ 2 = 1) →
        0 < sphEval y hy (sphMk n (H_P - MvPolynomial.C c)) := by
      intro y hy
      rw [sphEval_mk, map_sub, MvPolynomial.eval_C]
      have hge : MvPolynomial.eval y_min H_P ≤ MvPolynomial.eval y H_P := hy_min hy
      linarith [hc_def]
    have hput := putinar_sphere (sphMk n (H_P - MvPolynomial.C c)) hf_pos
    rcases hput with ⟨r, s_q, hs_eq⟩
    have hs_lift : ∀ j : Fin r, ∃ p : RPoly n, sphMk n p = s_q j :=
      fun j => Ideal.Quotient.mk_surjective (s_q j)
    choose s hs using hs_lift
    have hdiff_mem : (H_P - MvPolynomial.C c) - ∑ j : Fin r, (s j) ^ 2 ∈ sphereIdeal n := by
      rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      change sphMk n (H_P - MvPolynomial.C c) = sphMk n (∑ j : Fin r, (s j) ^ 2)
      rw [hs_eq, map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_pow, hs j]
    rw [sphereIdeal, Ideal.mem_span_singleton] at hdiff_mem
    rcases hdiff_mem with ⟨h_rem, hh_rem⟩
    have hHP_comb : ∃ g₀ : Fin n × Fin 4 → RPoly n,
        ∑ ic : Fin n × Fin 4, g₀ ic * comp (P ic.1).toQuatPoly ic.2 = H_P :=
      (Ideal.mem_span_range_iff_exists_fun).mp hHP_mem
    rcases hHP_comb with ⟨g₀, hg₀⟩
    let s' : Fin r → RPoly n := fun j => MvPolynomial.C (Real.sqrt c⁻¹) * s j
    let g : Fin n × Fin 4 → RPoly n := fun ic => MvPolynomial.C c⁻¹ * g₀ ic
    have hid_eval : ∀ u : Var n → ℝ, ∑ v : Var n, (u v) ^ 2 = 1 →
        1 + ∑ j : Fin r, (MvPolynomial.eval u (s' j)) ^ 2 =
        ∑ ic : Fin n × Fin 4, MvPolynomial.eval u (g ic) *
          MvPolynomial.eval u (comp (P ic.1).toQuatPoly ic.2) := by
      intro u hu
      have h1 := congrArg (MvPolynomial.eval u) hh_rem
      simp only [map_sub, map_sum, map_pow, map_mul, MvPolynomial.eval_C, normSqPoly,
        MvPolynomial.eval_X, map_one, hu, sub_self, zero_mul] at h1
      have h2 : MvPolynomial.eval u H_P =
          ∑ ic : Fin n × Fin 4, MvPolynomial.eval u (g₀ ic) *
            MvPolynomial.eval u (comp (P ic.1).toQuatPoly ic.2) := by
        rw [← hg₀, map_sum]
        simp [map_mul]
      have h3 : ∑ j : Fin r, (MvPolynomial.eval u (s' j)) ^ 2 =
          c⁻¹ * ∑ j : Fin r, (MvPolynomial.eval u (s j)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [s', map_mul, MvPolynomial.eval_C, mul_pow,
          Real.sq_sqrt (inv_nonneg.mpr hc_pos.le)]
      have h4 : ∑ ic : Fin n × Fin 4, MvPolynomial.eval u (g ic) *
          MvPolynomial.eval u (comp (P ic.1).toQuatPoly ic.2) =
          c⁻¹ * MvPolynomial.eval u H_P := by
        rw [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ic _ => ?_
        simp only [g, map_mul, MvPolynomial.eval_C, mul_assoc]
      rw [h3, h4]
      have h5 : c + ∑ j : Fin r, (MvPolynomial.eval u (s j)) ^ 2 = MvPolynomial.eval u H_P := by
        linarith
      rw [← h5, mul_add, inv_mul_cancel₀ hc_pos.ne']
    obtain ⟨k, m, sqs, hmem⟩ := homogenize_sphere_cert P s' g hid_eval
    exact hnot k m sqs hmem

end
end OMA.P_mo_396878_c3

open OMA.S_mo_396878_c3 OMA.P_mo_396878_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_396878_c3.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n d p
    exact ⟨toQuatPoly_homog p, eval_eq_toQuatPoly p⟩
  · exact toQuatPoly_surjective
  · intro n hn D hd
    exact ⟨exists_solvable D hd, dense_unsolvable hn D, open_unsolvable D⟩
  · exact fun _ D P => real_projective_nullstellensatz D P
