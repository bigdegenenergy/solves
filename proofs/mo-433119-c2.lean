import OMAStatements.S_mo_433119_c2

open scoped ArithmeticFunction
open OMA.S_mo_433119_c2

private theorem geom_bounds (a : ℤ) (ha : a = -1 ∨ a = 0 ∨ a = 1) :
    ∀ k : ℕ, 0 ≤ ∑ i ∈ Finset.range (k + 1), a ^ i ∧
      (Even k → 1 ≤ ∑ i ∈ Finset.range (k + 1), a ^ i) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => rcases ha with h | h | h <;> subst a <;> decide
  | more k ih _ =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : 0 ≤ a ^ (k + 1) + a ^ (k + 2) := by
      rcases ha with h | h | h
      · rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, h]
        ring_nf
        simp
      · simp [h]
      · simp [h]
    exact ⟨by linarith [ih.1], fun hk => by
      have he : Even k := by simpa [Nat.even_add] using hk
      linarith [ih.2 he]⟩

theorem OMA.solution : type_of% @OMA.S_mo_433119_c2.main := by
  intro N χ n hn
  let f : ArithmeticFunction ℤ := ⟨fun k => if k = 0 then 0 else χ k, by simp⟩
  have hf : f.IsMultiplicative := by
    constructor
    · simp [f]
    · intro a b hab
      by_cases ha : a = 0
      · simp [f, ha]
      by_cases hb : b = 0
      · simp [f, hb]
      simp [f, ha, hb, mul_ne_zero ha hb, Nat.cast_mul, map_mul]
  have hg := (ArithmeticFunction.isMultiplicative_zeta.natCast (R := ℤ)).mul hf
  have hs (m : ℕ) : ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * f) m = ∑ d ∈ m.divisors, χ d := by
    rw [ArithmeticFunction.coe_zeta_mul_apply]
    apply Finset.sum_congr rfl
    intro d hd
    simp [f, (Nat.pos_of_mem_divisors hd).ne']
  rw [← hs, ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hg (Nat.ne_of_gt hn)]
  simp only [Finsupp.prod, Nat.support_factorization]
  have hp (p k : ℕ) (h : p.Prime) :
      0 ≤ ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * f) (p ^ k) ∧ (Even k → 1 ≤ ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * f) (p ^ k)) := by
    rw [hs, Nat.divisors_prime_pow h]
    rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.cast_pow, map_pow]
    apply geom_bounds
    by_cases hu : IsUnit (p : ZMod N)
    · have hz := hu.map χ.toMonoidHom
      rcases Int.isUnit_iff.mp hz with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · exact Or.inr (Or.inl (χ.map_nonunit hu))
  constructor
  · apply Finset.prod_nonneg
    intro p hp'
    exact (hp p _ (Nat.prime_of_mem_primeFactors hp')).1
  · rintro ⟨m, rfl⟩
    apply Finset.one_le_prod
    intro p hp'
    apply (hp p _ (Nat.prime_of_mem_primeFactors hp')).2
    have hm : m ≠ 0 := by
      intro h
      simp [h] at hn
    rw [Nat.factorization_mul hm hm, Finsupp.add_apply]
    exact ⟨m.factorization p, rfl⟩
