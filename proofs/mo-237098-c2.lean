import OMAStatements.S_mo_237098_c2

open OMA.S_mo_237098_c2
open Polynomial

namespace OMA.P_mo_237098_c2

-- The Euler–Gérardin identity gives three legs of an orthoscheme.
def euler {R : Type*} [CommRing R] (u v : R) : R :=
  u^7 + u^5*v^2 - 2*u^3*v^4 - 3*u^2*v^5 + u*v^6

def legA {R : Type*} [CommRing R] (p q r s : R) := (p*q)^2 - (r*s)^2
def legB {R : Type*} [CommRing R] (p q r s : R) := 2*p*q*r*s
def legC {R : Type*} [CommRing R] (p q r s : R) := (p*r)^2 - (q*s)^2

def params {R : Type*} [CommRing R] (x : R) : R × R × R × R :=
  (euler x 1, euler x (-1), euler 1 x, euler 1 (-x))

noncomputable def polyA : ℝ[X] := legA (params X).1 (params X).2.1 (params X).2.2.1 (params X).2.2.2
noncomputable def polyB : ℝ[X] := legB (params X).1 (params X).2.1 (params X).2.2.1 (params X).2.2.2
noncomputable def polyC : ℝ[X] := legC (params X).1 (params X).2.1 (params X).2.2.1 (params X).2.2.2

lemma lengths (x : ℚ) : ∃ a b c u v w : ℚ,
    polyA.eval (x : ℝ) = (a : ℝ) ∧ polyB.eval (x : ℝ) = (b : ℝ) ∧ polyC.eval (x : ℝ) = (c : ℝ) ∧
    (a : ℝ)^2 + (b : ℝ)^2 = (u : ℝ)^2 ∧
    (b : ℝ)^2 + (c : ℝ)^2 = (v : ℝ)^2 ∧
    (a : ℝ)^2 + (b : ℝ)^2 + (c : ℝ)^2 = (w : ℝ)^2 := by
  let p := (params x).1
  let q := (params x).2.1
  let r := (params x).2.2.1
  let s := (params x).2.2.2
  refine ⟨legA p q r s, legB p q r s, legC p q r s, (p*q)^2 + (r*s)^2,
    (p*r)^2 + (q*s)^2, p^4 + s^4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [polyA, legA, p, q, r, s, params, euler]
  · simp [polyB, legB, p, q, r, s, params, euler]
  · simp [polyC, legC, p, q, r, s, params, euler]
  · unfold legA legB
    push_cast
    ring
  · unfold legB legC
    push_cast
    ring
  · have h : (p : ℝ)^4 + (s : ℝ)^4 = (q : ℝ)^4 + (r : ℝ)^4 := by
      dsimp [p, q, r, s, params, euler]
      push_cast
      ring
    unfold legA legB legC
    push_cast
    linear_combination -((p : ℝ)^4 + (s : ℝ)^4) * h

noncomputable def points2 (a b : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0,0], WithLp.toLp 2 ![a,0], WithLp.toLp 2 ![a,b]]

noncomputable def points3 (a b c : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0,0,0], WithLp.toLp 2 ![a,0,0],
    WithLp.toLp 2 ![a,b,0], WithLp.toLp 2 ![a,b,c]]

lemma squareMeasure {d k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) (r : ℚ)
    (h : (Matrix.gram ℝ fun i : Fin k => q i.succ - q 0).det = (r : ℝ)^2) :
    ∃ s : ℚ, simplexMeasure q = (s : ℝ) := by
  refine ⟨|r| / (k.factorial : ℚ), ?_⟩
  simp [simplexMeasure, h, Real.sqrt_sq_eq_abs]

lemma mono23 : ∀ f : Fin 2 → Fin 3, f 0 < f 1 →
    f = ![0,1] ∨ f = ![0,2] ∨ f = ![1,2] := by decide +kernel

lemma mono33 : ∀ f : Fin 3 → Fin 3, f 0 < f 1 → f 1 < f 2 →
    f = id := by decide +kernel

lemma mono24 : ∀ f : Fin 2 → Fin 4, f 0 < f 1 →
    f = ![0,1] ∨ f = ![0,2] ∨ f = ![0,3] ∨ f = ![1,2] ∨ f = ![1,3] ∨ f = ![2,3] :=
  by decide +kernel

lemma mono34 : ∀ f : Fin 3 → Fin 4, f 0 < f 1 → f 1 < f 2 →
    f = ![0,1,2] ∨ f = ![0,1,3] ∨ f = ![0,2,3] ∨ f = ![1,2,3] := by decide +kernel

lemma mono44 : ∀ f : Fin 4 → Fin 4, f 0 < f 1 → f 1 < f 2 → f 2 < f 3 →
    f = id := by decide +kernel

lemma det2 (a b : ℝ) :
    (Matrix.gram ℝ fun i : Fin 2 => points2 a b i.succ - points2 a b 0).det = (a*b)^2 := by
  simp [Matrix.det_fin_two, Matrix.gram, PiLp.inner_apply, Fin.sum_univ_succ, points2]
  ring

lemma det3 (a b c : ℝ) :
    (Matrix.gram ℝ fun i : Fin 3 => points3 a b c i.succ - points3 a b c 0).det = (a*b*c)^2 := by
  simp [Matrix.det_fin_three, Matrix.gram, PiLp.inner_apply, Fin.sum_univ_succ, points3]
  ring

lemma rational2 (a b u : ℚ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : (a : ℝ)^2 + (b : ℝ)^2 = (u : ℝ)^2) :
    IsRationalSimplex (points2 a b) := by
  refine ⟨?_, ?_⟩
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
    rw [← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
    apply Matrix.linearIndependent_of_det_gram_ne_zero
    simp only [Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove_zero, vsub_eq_sub]
    change (Matrix.gram ℝ fun i : Fin 2 => points2 a b i.succ - points2 a b 0).det ≠ 0
    rw [det2]
    exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hb))
  · intro k hk f hf
    have hdim := Fintype.card_le_of_injective f hf.injective
    simp only [Fintype.card_fin] at hdim
    have htop : k ≤ 2 := by omega
    interval_cases k
    · rcases mono23 f (hf (by decide : (0 : Fin 2) < 1)) with rfl | rfl | rfl
      · apply squareMeasure _ a
        simp [Matrix.gram, points2, ← pow_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
      · apply squareMeasure _ u
        simpa [Matrix.gram, points2, ← pow_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] using hu
      · apply squareMeasure _ b
        simp [Matrix.gram, points2, ← pow_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    · rw [mono33 f (hf (by decide : (0 : Fin 3) < 1)) (hf (by decide : (1 : Fin 3) < 2))]
      apply squareMeasure _ (a*b)
      simpa [Function.comp_def] using det2 (a : ℝ) b

lemma rational3 (a b c u v w : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : (a : ℝ)^2 + (b : ℝ)^2 = (u : ℝ)^2)
    (hv : (b : ℝ)^2 + (c : ℝ)^2 = (v : ℝ)^2)
    (hw : (a : ℝ)^2 + (b : ℝ)^2 + (c : ℝ)^2 = (w : ℝ)^2) :
    IsRationalSimplex (points3 a b c) := by
  refine ⟨?_, ?_⟩
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
    rw [← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 4))]
    apply Matrix.linearIndependent_of_det_gram_ne_zero
    simp only [Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove_zero, vsub_eq_sub]
    change (Matrix.gram ℝ fun i : Fin 3 => points3 a b c i.succ - points3 a b c 0).det ≠ 0
    rw [det3]
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hb))
      (by exact_mod_cast hc))
  · intro k hk f hf
    have hdim := Fintype.card_le_of_injective f hf.injective
    simp only [Fintype.card_fin] at hdim
    have htop : k ≤ 3 := by omega
    interval_cases k
    · rcases mono24 f (hf (by decide : (0 : Fin 2) < 1)) with rfl | rfl | rfl | rfl | rfl | rfl
      · apply squareMeasure _ a
        simp [Matrix.gram, points3, ← pow_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
      · apply squareMeasure _ u
        simpa [Matrix.gram, points3, ← pow_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] using hu
      · apply squareMeasure _ w
        simpa [Matrix.gram, points3, ← pow_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, add_assoc] using hw
      · apply squareMeasure _ b
        simp [Matrix.gram, points3, ← pow_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
      · apply squareMeasure _ v
        simpa [Matrix.gram, points3, ← pow_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ] using hv
      · apply squareMeasure _ c
        simp [Matrix.gram, points3, ← pow_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    · rcases mono34 f (hf (by decide : (0 : Fin 3) < 1)) (hf (by decide : (1 : Fin 3) < 2)) with
        rfl | rfl | rfl | rfl
      · apply squareMeasure _ (a*b)
        simp [Matrix.det_fin_two, Matrix.gram, PiLp.inner_apply, Fin.sum_univ_succ, points3]
        ring
      · apply squareMeasure _ (a*v)
        simp [Matrix.det_fin_two, Matrix.gram, PiLp.inner_apply, Fin.sum_univ_succ, points3]
        linear_combination (a : ℝ)^2 * hv
      · apply squareMeasure _ (u*c)
        simp [Matrix.det_fin_two, Matrix.gram, PiLp.inner_apply, Fin.sum_univ_succ, points3]
        linear_combination (c : ℝ)^2 * hu
      · apply squareMeasure _ (b*c)
        simp [Matrix.det_fin_two, Matrix.gram, PiLp.inner_apply, Fin.sum_univ_succ, points3]
        ring
    · rw [mono44 f (hf (by decide : (0 : Fin 4) < 1)) (hf (by decide : (1 : Fin 4) < 2))
        (hf (by decide : (2 : Fin 4) < 3))]
      apply squareMeasure _ (a*b*c)
      simpa [Function.comp_def] using det3 (a : ℝ) b c

abbrev Good := { x : ℚ // polyA.eval (x : ℝ) ≠ 0 ∧ polyB.eval (x : ℝ) ≠ 0 ∧ polyC.eval (x : ℝ) ≠ 0 }

lemma finiteZeros (P : ℝ[X]) (h : P ≠ 0) :
    Set.Finite {x : ℚ | P.eval (x : ℝ) = 0} :=
  (finite_setOfPred_isRoot h).preimage (Rat.cast_injective.injOn)

set_option maxHeartbeats 2000000 in
lemma infiniteGood : Infinite Good := by
  classical
  have hA : polyA ≠ 0 := by
    intro h
    have he := congrArg (eval (2 : ℝ)) h
    norm_num [polyA, params, legA, euler] at he
  have hB : polyB ≠ 0 := by
    intro h
    have he := congrArg (eval (2 : ℝ)) h
    norm_num [polyB, params, legB, euler] at he
  have hC : polyC ≠ 0 := by
    intro h
    have he := congrArg (eval (2 : ℝ)) h
    norm_num [polyC, params, legC, euler] at he
  apply Set.Infinite.to_subtype
  apply Set.infinite_of_finite_compl
  exact ((finiteZeros _ hA).union ((finiteZeros _ hB).union (finiteZeros _ hC))).subset (by
    intro x hx
    change ¬ (polyA.eval (x : ℝ) ≠ 0 ∧ polyB.eval (x : ℝ) ≠ 0 ∧ polyC.eval (x : ℝ) ≠ 0) at hx
    change polyA.eval (x : ℝ) = 0 ∨ polyB.eval (x : ℝ) = 0 ∨ polyC.eval (x : ℝ) = 0
    by_cases ha : polyA.eval (x : ℝ) = 0
    · exact Or.inl ha
    by_cases hb : polyB.eval (x : ℝ) = 0
    · exact Or.inr (Or.inl hb)
    by_cases hc : polyC.eval (x : ℝ) = 0
    · exact Or.inr (Or.inr hc)
    exact (hx ⟨ha, hb, hc⟩).elim)

lemma family {d : ℕ} (T : Good → Fin (d+1) → EuclideanSpace ℝ (Fin d))
    (hT : ∀ x, IsRationalSimplex (T x))
    (i j k l : Fin (d+1)) (hij : i ≠ j)
    (P Q : ℝ[X]) (hP : P.eval 0 = 0) (hQ : Q.eval 0 = 1)
    (hi : ∀ x : Good, dist (T x i) (T x j)^2 = P.eval ((x : ℚ) : ℝ))
    (hk : ∀ x : Good, dist (T x k) (T x l)^2 = Q.eval ((x : ℚ) : ℝ)) :
    ∃ U : ℕ → Fin (d+1) → EuclideanSpace ℝ (Fin d),
      (∀ n, IsRationalSimplex (U n)) ∧ ∀ m n, m ≠ n → ¬ SimilarSimplices (U m) (U n) := by
  classical
  let S : Setoid Good := ⟨fun x y => SimilarSimplices (T x) (T y), by
    constructor
    · intro x
      exact ⟨1, Similar.refl _⟩
    · rintro x y ⟨σ, h⟩
      exact ⟨σ.symm, by simpa [Function.comp_def] using h.symm.index_map σ.symm⟩
    · rintro x y z ⟨σ, h⟩ ⟨τ, ht⟩
      exact ⟨τ.trans σ, (h.index_map τ).trans ht⟩⟩
  have fib (x : Good) : Set.Finite {y : Good | S.r x y} := by
    let R (σ : Equiv.Perm (Fin (d+1))) : ℝ[X] :=
      C (dist (T x (σ i)) (T x (σ j))^2) * Q -
      C (dist (T x (σ k)) (T x (σ l))^2) * P
    refine (Set.finite_iUnion fun σ => (finiteZeros _ (?_ : R σ ≠ 0)).preimage
      Subtype.val_injective.injOn).subset ?_
    · intro e
      have hpos : dist (T x (σ i)) (T x (σ j)) ≠ 0 :=
        dist_ne_zero.mpr ((hT x).1.injective.ne (σ.injective.ne hij))
      have he := congrArg (eval (0 : ℝ)) e
      simp [R, hP, hQ, hpos] at he
    · rintro y ⟨σ, h⟩
      obtain ⟨r, -, hr⟩ := h.exists_dist_eq
      refine Set.mem_iUnion.2 ⟨σ, ?_⟩
      change (R σ).eval ((y : ℚ) : ℝ) = 0
      simp only [R, eval_sub, eval_mul, eval_C, ← hi y, ← hk y]
      rw [show dist (T x (σ i)) (T x (σ j)) = r * dist (T y i) (T y j) from hr i j,
        show dist (T x (σ k)) (T x (σ l)) = r * dist (T y k) (T y l) from hr k l]
      ring
  have := infiniteGood
  have : Infinite (Quotient S) := by
    constructor
    intro h
    refine Set.infinite_univ (Set.Finite.of_finite_fibers (Quotient.mk S) (Set.toFinite _) ?_)
    rintro _ ⟨x, -, rfl⟩
    exact (fib x).subset fun y hy => Quotient.exact (Set.mem_singleton_iff.mp hy.2).symm
  let E := Infinite.natEmbedding (Quotient S)
  refine ⟨fun n => T (E n).out, fun n => hT _, ?_⟩
  intro m n hmn h
  apply hmn (E.injective ?_)
  simpa using (Quotient.sound (s := S) h : Quotient.mk S (E m).out = Quotient.mk S (E n).out)

lemma two :
    ∃ U : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ n, IsRationalSimplex (U n)) ∧ ∀ m n, m ≠ n → ¬ SimilarSimplices (U m) (U n) := by
  let T (x : Good) := points2 (polyA.eval (x : ℚ)) (polyB.eval (x : ℚ))
  refine family T ?_ 1 2 0 2 (by decide) (polyB^2) (polyA^2 + polyB^2) ?_ ?_ ?_ ?_
  · intro x
    obtain ⟨a, b, c, u, v, w, ha, hb, hc, hu, hv, hw⟩ := lengths x.1
    have ha' : (a : ℝ) ≠ 0 := ha ▸ x.2.1
    have hb' : (b : ℝ) ≠ 0 := hb ▸ x.2.2.1
    simpa [T, ha, hb] using rational2 a b u (by exact_mod_cast ha') (by exact_mod_cast hb') hu
  · rw [eval_pow]
    norm_num [polyB, params, legB, euler]
  · simp only [eval_add, eval_pow]
    norm_num [polyA, polyB, params, legA, legB, euler]
  · intro x
    simp [T, points2, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ]
  · intro x
    simp [T, points2, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ]

lemma three :
    ∃ U : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 3),
      (∀ n, IsRationalSimplex (U n)) ∧ ∀ m n, m ≠ n → ¬ SimilarSimplices (U m) (U n) := by
  let T (x : Good) := points3 (polyA.eval (x : ℚ)) (polyB.eval (x : ℚ)) (polyC.eval (x : ℚ))
  refine family T ?_ 1 2 0 3 (by decide) (polyB^2) (polyA^2 + polyB^2 + polyC^2) ?_ ?_ ?_ ?_
  · intro x
    obtain ⟨a, b, c, u, v, w, ha, hb, hc, hu, hv, hw⟩ := lengths x.1
    have ha' : (a : ℝ) ≠ 0 := ha ▸ x.2.1
    have hb' : (b : ℝ) ≠ 0 := hb ▸ x.2.2.1
    have hc' : (c : ℝ) ≠ 0 := hc ▸ x.2.2.2
    simpa [T, ha, hb, hc] using rational3 a b c u v w (by exact_mod_cast ha')
      (by exact_mod_cast hb') (by exact_mod_cast hc') hu hv hw
  · rw [eval_pow]
    norm_num [polyB, params, legB, euler]
  · simp only [eval_add, eval_pow]
    norm_num [polyA, polyB, polyC, params, legA, legB, legC, euler]
  · intro x
    simp [T, points3, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ]
  · intro x
    simp [T, points3, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ, add_assoc]

end OMA.P_mo_237098_c2

open OMA.P_mo_237098_c2

theorem OMA.solution : type_of% @OMA.S_mo_237098_c2.main := by
  rintro d (rfl | rfl)
  · exact two
  · exact three
