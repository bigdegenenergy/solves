import OMAStatements.S_mo_353651_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_353651_c2
open AlgebraicGeometry CategoryTheory

namespace OMA.P_mo_353651_c2

noncomputable section

universe u

section AlgCore

variable (K : Type u) [Field K]

abbrev Poly3 := MvPolynomial (Fin 3) K

noncomputable def ev0 : Poly3 K →ₐ[K] K :=
  MvPolynomial.aeval ![0, 0, 0]

noncomputable def ev1 : Poly3 K →ₐ[K] K :=
  MvPolynomial.aeval ![1, 0, 0]

@[simp] lemma ev0_X0 : ev0 K (MvPolynomial.X 0) = 0 := by simp [ev0]
@[simp] lemma ev0_X1 : ev0 K (MvPolynomial.X 1) = 0 := by simp [ev0]
@[simp] lemma ev0_X2 : ev0 K (MvPolynomial.X 2) = 0 := by simp [ev0]
@[simp] lemma ev1_X0 : ev1 K (MvPolynomial.X 0) = 1 := by simp [ev1]
@[simp] lemma ev1_X1 : ev1 K (MvPolynomial.X 1) = 0 := by simp [ev1]
@[simp] lemma ev1_X2 : ev1 K (MvPolynomial.X 2) = 0 := by simp [ev1]

def Pinch : Subalgebra K (Poly3 K) where
  carrier := { f : Poly3 K | ev0 K f = ev1 K f }
  mul_mem' {a b} ha hb := by
    change ev0 K a = ev1 K a at ha
    change ev0 K b = ev1 K b at hb
    change ev0 K (a * b) = ev1 K (a * b)
    rw [map_mul, map_mul, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    change ev0 K a = ev1 K a at ha
    change ev0 K b = ev1 K b at hb
    change ev0 K (a + b) = ev1 K (a + b)
    rw [map_add, map_add, ha, hb]
  zero_mem' := by simp
  algebraMap_mem' r := by simp

instance : IsDomain (Pinch K) := inferInstance
instance : _root_.IsReduced (Pinch K) := inferInstance

abbrev X0 : Poly3 K := MvPolynomial.X 0
abbrev X1 : Poly3 K := MvPolynomial.X 1
abbrev X2 : Poly3 K := MvPolynomial.X 2

lemma mem_pinch_iff (f : Poly3 K) : f ∈ Pinch K ↔ ev0 K f = ev1 K f := Iff.rfl

def g1Poly : Poly3 K := X0 K * X2 K * (X0 K - X1 K * X2 K)
def g2Poly : Poly3 K := X0 K * X1 K * (X0 K - X1 K * X2 K)

lemma g1Poly_mem : g1Poly K ∈ Pinch K := by
  simp [mem_pinch_iff, g1Poly]

lemma g2Poly_mem : g2Poly K ∈ Pinch K := by
  simp [mem_pinch_iff, g2Poly]

def g1 : Pinch K := ⟨g1Poly K, g1Poly_mem K⟩
def g2 : Pinch K := ⟨g2Poly K, g2Poly_mem K⟩

lemma ev0_g1 : ev0 K (g1Poly K) = 0 := by simp [g1Poly]
lemma ev1_g1 : ev1 K (g1Poly K) = 0 := by simp [g1Poly]
lemma ev0_g2 : ev0 K (g2Poly K) = 0 := by simp [g2Poly]
lemma ev1_g2 : ev1 K (g2Poly K) = 0 := by simp [g2Poly]

lemma mul_g1Poly_mem (f : Poly3 K) : f * g1Poly K ∈ Pinch K := by
  simp [mem_pinch_iff, ev0_g1, ev1_g1]

lemma mul_g2Poly_mem (f : Poly3 K) : f * g2Poly K ∈ Pinch K := by
  simp [mem_pinch_iff, ev0_g2, ev1_g2]

lemma pinch_finiteType : Algebra.FiniteType K (Pinch K) := by
  classical
  let S : Finset (Pinch K) := {
    ⟨X0 K * (X0 K - 1), by simp [mem_pinch_iff]⟩,
    ⟨X0 K ^ 2 * (X0 K - 1), by simp [mem_pinch_iff]⟩,
    ⟨X1 K, by simp [mem_pinch_iff]⟩,
    ⟨X0 K * X1 K, by simp [mem_pinch_iff]⟩,
    ⟨X2 K, by simp [mem_pinch_iff]⟩,
    ⟨X0 K * X2 K, by simp [mem_pinch_iff]⟩
  }
  refine ⟨⟨S, eq_top_iff.mpr ?_⟩⟩
  intro ⟨f, hf⟩ _
  -- Show f lies in the image of Algebra.adjoin K (S : Set (Pinch K)) in Poly3 K
  set A : Subalgebra K (Poly3 K) := (Algebra.adjoin K (S : Set (Pinch K))).map (Pinch K).val
  suffices hA : f ∈ A by
    rcases hA with ⟨y, hy, hyf⟩
    have : y = ⟨f, hf⟩ := Subtype.ext hyf
    exact this ▸ hy
  have hp1 : X0 K * (X0 K - 1) ∈ A :=
    ⟨⟨X0 K * (X0 K - 1), by simp [mem_pinch_iff]⟩, Algebra.subset_adjoin (by simp [S]), rfl⟩
  have hp2 : X0 K ^ 2 * (X0 K - 1) ∈ A :=
    ⟨⟨X0 K ^ 2 * (X0 K - 1), by simp [mem_pinch_iff]⟩, Algebra.subset_adjoin (by simp [S]), rfl⟩
  have hp3 : X1 K ∈ A :=
    ⟨⟨X1 K, by simp [mem_pinch_iff]⟩, Algebra.subset_adjoin (by simp [S]), rfl⟩
  have hp4 : X0 K * X1 K ∈ A :=
    ⟨⟨X0 K * X1 K, by simp [mem_pinch_iff]⟩, Algebra.subset_adjoin (by simp [S]), rfl⟩
  have hp5 : X2 K ∈ A :=
    ⟨⟨X2 K, by simp [mem_pinch_iff]⟩, Algebra.subset_adjoin (by simp [S]), rfl⟩
  have hp6 : X0 K * X2 K ∈ A :=
    ⟨⟨X0 K * X2 K, by simp [mem_pinch_iff]⟩, Algebra.subset_adjoin (by simp [S]), rfl⟩
  have hpow : ∀ n : ℕ, 1 ≤ n → X0 K ^ n * (X0 K - 1) ∈ A := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      match n with
      | 1 => simpa using hp1
      | 2 => exact hp2
      | m + 3 =>
        have h1 : X0 K ^ (m + 1) * (X0 K - 1) ∈ A := ih (m + 1) (by omega) (by omega)
        have h2 : X0 K ^ (m + 2) * (X0 K - 1) ∈ A := ih (m + 2) (by omega) (by omega)
        have heq : X0 K ^ (m + 3) * (X0 K - 1) =
            (X0 K * (X0 K - 1)) * (X0 K ^ (m + 1) * (X0 K - 1)) +
              X0 K ^ (m + 2) * (X0 K - 1) := by ring
        rw [heq]
        exact A.add_mem (A.mul_mem hp1 h1) h2
  have hpowX1 : ∀ k : ℕ, X0 K ^ k * X1 K ∈ A := by
    intro k
    induction k with
    | zero => simpa using hp3
    | succ k ih =>
      cases k with
      | zero => simpa using hp4
      | succ m =>
        have heq : X0 K ^ (m + 2) * X1 K =
            (X0 K ^ (m + 1) * (X0 K - 1)) * X1 K + X0 K ^ (m + 1) * X1 K := by ring
        rw [heq]
        exact A.add_mem (A.mul_mem (hpow (m + 1) (by omega)) hp3) ih
  have hpowX2 : ∀ k : ℕ, X0 K ^ k * X2 K ∈ A := by
    intro k
    induction k with
    | zero => simpa using hp5
    | succ k ih =>
      cases k with
      | zero => simpa using hp6
      | succ m =>
        have heq : X0 K ^ (m + 2) * X2 K =
            (X0 K ^ (m + 1) * (X0 K - 1)) * X2 K + X0 K ^ (m + 1) * X2 K := by ring
        rw [heq]
        exact A.add_mem (A.mul_mem (hpow (m + 1) (by omega)) hp5) ih
  -- Every monomial with d 1 > 0 or d 2 > 0 is in A
  have hmon_pos : ∀ d : Fin 3 →₀ ℕ, (0 < d 1 ∨ 0 < d 2) →
      MvPolynomial.monomial d (1 : K) ∈ A := by
    intro d hd
    have hprod : MvPolynomial.monomial d (1 : K) =
        X0 K ^ (d 0) * X1 K ^ (d 1) * X2 K ^ (d 2) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp [Fin.prod_univ_three, mul_assoc]
    rw [hprod]
    rcases hd with h1 | h2
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h1)
      rw [hk, pow_succ]
      have heq : X0 K ^ d 0 * (X1 K ^ k * X1 K) * X2 K ^ d 2 =
          (X0 K ^ d 0 * X1 K) * X1 K ^ k * X2 K ^ d 2 := by ring
      rw [heq]
      exact A.mul_mem (A.mul_mem (hpowX1 (d 0)) (A.pow_mem hp3 k)) (A.pow_mem hp5 (d 2))
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h2)
      rw [hk, pow_succ]
      have heq : X0 K ^ d 0 * X1 K ^ d 1 * (X2 K ^ k * X2 K) =
          (X0 K ^ d 0 * X2 K) * X1 K ^ d 1 * X2 K ^ k := by ring
      rw [heq]
      exact A.mul_mem (A.mul_mem (hpowX2 (d 0)) (A.pow_mem hp3 (d 1))) (A.pow_mem hp5 k)
  -- For any k >= 1, X0^k - X0 ∈ A
  have hpow_sub : ∀ k : ℕ, 1 ≤ k → X0 K ^ k - X0 K ∈ A := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp [A.zero_mem]
      | succ n =>
        have heq : X0 K ^ (n + 2) - X0 K =
            X0 K ^ (n + 1) * (X0 K - 1) + (X0 K ^ (n + 1) - X0 K) := by ring
        rw [heq]
        exact A.add_mem (hpow (n + 1) (by omega)) (ih (by omega))
  -- Split f into sum of monomials
  have hf_eq : f = ∑ d ∈ f.support, MvPolynomial.C (f.coeff d) * MvPolynomial.monomial d (1 : K) := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.C_mul_monomial, mul_one]
  -- Let s0 be the sum of coefficients of pure-X0 monomials with d 0 >= 1
  -- Since ev0 f = ev1 f, this sum is 0!
  let s_pure := f.support.filter (fun d => d 1 = 0 ∧ d 2 = 0 ∧ 1 ≤ d 0)
  have hsum_zero : ∑ d ∈ s_pure, f.coeff d = 0 := by
    have h01 : ev1 K f - ev0 K f = 0 := sub_eq_zero.mpr hf.symm
    have hev : ∀ d : Fin 3 →₀ ℕ,
        ev1 K (MvPolynomial.monomial d (1 : K)) - ev0 K (MvPolynomial.monomial d (1 : K)) =
          if d 1 = 0 ∧ d 2 = 0 ∧ 1 ≤ d 0 then 1 else 0 := by
      intro d
      have hprod : MvPolynomial.monomial d (1 : K) =
          X0 K ^ (d 0) * X1 K ^ (d 1) * X2 K ^ (d 2) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp [Fin.prod_univ_three, mul_assoc]
      rw [hprod]
      simp only [map_mul, map_pow, ev1_X0, ev1_X1, ev1_X2, ev0_X0, ev0_X1, ev0_X2, one_pow, one_mul]
      by_cases h1 : d 1 = 0 <;> by_cases h2 : d 2 = 0 <;> by_cases h0 : 1 ≤ d 0
      · have hd0 : d 0 ≠ 0 := by omega
        simp [h1, h2, h0, zero_pow hd0]
      · have hd0 : d 0 = 0 := by omega
        simp [h1, h2, h0, hd0]
      · simp [h1, h2, h0, zero_pow h2]
      · simp [h1, h2, h0, zero_pow h2]
      · simp [h1, h2, h0, zero_pow h1]
      · simp [h1, h2, h0, zero_pow h1]
      · simp [h1, h2, h0, zero_pow h1]
      · simp [h1, h2, h0, zero_pow h1]
    rw [hf_eq, map_sum, map_sum, ← Finset.sum_sub_distrib] at h01
    have h02 : ∑ d ∈ f.support,
        (ev1 K (MvPolynomial.C (f.coeff d) * MvPolynomial.monomial d 1) -
          ev0 K (MvPolynomial.C (f.coeff d) * MvPolynomial.monomial d 1)) =
        ∑ d ∈ s_pure, f.coeff d := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_mul, map_mul,
        show ev1 K (MvPolynomial.C (f.coeff d)) = f.coeff d from by simp [ev1],
        show ev0 K (MvPolynomial.C (f.coeff d)) = f.coeff d from by simp [ev0],
        ← mul_sub, hev]
      split_ifs <;> simp
    rw [← h02]
    exact h01
  -- Rewrite f as f - (∑ d ∈ s_pure, C (f.coeff d)) * X0
  have hf_sub : f = ∑ d ∈ f.support, MvPolynomial.C (f.coeff d) *
      (if d 1 = 0 ∧ d 2 = 0 ∧ 1 ≤ d 0 then MvPolynomial.monomial d 1 - X0 K
       else MvPolynomial.monomial d 1) := by
    conv_lhs => rw [hf_eq]
    have : ∑ d ∈ f.support, MvPolynomial.C (f.coeff d) *
        (if d 1 = 0 ∧ d 2 = 0 ∧ 1 ≤ d 0 then MvPolynomial.monomial d 1 - X0 K
         else MvPolynomial.monomial d 1) =
        (∑ d ∈ f.support, MvPolynomial.C (f.coeff d) * MvPolynomial.monomial d 1) -
        (∑ d ∈ s_pure, MvPolynomial.C (f.coeff d)) * X0 K := by
      rw [Finset.sum_mul, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    rw [this, ← map_sum, hsum_zero, map_zero, zero_mul, sub_zero]
  rw [hf_sub]
  refine A.sum_mem fun d _ => A.mul_mem (A.algebraMap_mem (f.coeff d)) ?_
  split_ifs with h
  · have hprod : MvPolynomial.monomial d (1 : K) = X0 K ^ (d 0) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp [Fin.prod_univ_three, h.1, h.2.1]
    rw [hprod]
    exact hpow_sub (d 0) h.2.2
  · by_cases hpos : 0 < d 1 ∨ 0 < d 2
    · exact hmon_pos d hpos
    · have h1 : d 1 = 0 := by omega
      have h2 : d 2 = 0 := by omega
      have h0 : d 0 = 0 := by omega
      have hd0 : d = 0 := by ext i; fin_cases i <;> assumption
      rw [hd0, MvPolynomial.monomial_zero', map_one]
      exact A.one_mem

-- Localization ring B = Localization.Away (g1Poly K)
abbrev B1Ring := Localization.Away (g1Poly K)
abbrev B2Ring := Localization.Away (g2Poly K)

noncomputable def a1B : B1Ring K := algebraMap (Poly3 K) (B1Ring K) (X0 K)
noncomputable def b1B : B1Ring K := algebraMap (Poly3 K) (B1Ring K) (X1 K)
noncomputable def c1B : B1Ring K := algebraMap (Poly3 K) (B1Ring K) (X2 K)
noncomputable def d1B : B1Ring K := a1B K - b1B K * c1B K

lemma isUnit_g1B : IsUnit (algebraMap (Poly3 K) (B1Ring K) (g1Poly K)) :=
  IsLocalization.Away.algebraMap_isUnit (g1Poly K)

lemma isUnit_a1B : IsUnit (a1B K) := by
  have h : algebraMap (Poly3 K) (B1Ring K) (g1Poly K) = a1B K * (c1B K * d1B K) := by
    simp only [g1Poly, a1B, b1B, c1B, d1B, map_mul, map_sub]; ring
  exact isUnit_of_mul_isUnit_left (h ▸ isUnit_g1B K)

lemma isUnit_c1B : IsUnit (c1B K) := by
  have h : algebraMap (Poly3 K) (B1Ring K) (g1Poly K) = c1B K * (a1B K * d1B K) := by
    simp only [g1Poly, a1B, b1B, c1B, d1B, map_mul, map_sub]; ring
  exact isUnit_of_mul_isUnit_left (h ▸ isUnit_g1B K)

lemma isUnit_d1B : IsUnit (d1B K) := by
  have h : algebraMap (Poly3 K) (B1Ring K) (g1Poly K) = d1B K * (a1B K * c1B K) := by
    simp only [g1Poly, a1B, b1B, c1B, d1B, map_mul, map_sub]; ring
  exact isUnit_of_mul_isUnit_left (h ▸ isUnit_g1B K)

noncomputable def a2B2 : B2Ring K := algebraMap (Poly3 K) (B2Ring K) (X0 K)
noncomputable def b2B2 : B2Ring K := algebraMap (Poly3 K) (B2Ring K) (X1 K)
noncomputable def c2B2 : B2Ring K := algebraMap (Poly3 K) (B2Ring K) (X2 K)
noncomputable def d2B2 : B2Ring K := a2B2 K - b2B2 K * c2B2 K

lemma isUnit_g2B2 : IsUnit (algebraMap (Poly3 K) (B2Ring K) (g2Poly K)) :=
  IsLocalization.Away.algebraMap_isUnit (g2Poly K)

lemma isUnit_a2B2 : IsUnit (a2B2 K) := by
  have h : algebraMap (Poly3 K) (B2Ring K) (g2Poly K) = a2B2 K * (b2B2 K * d2B2 K) := by
    simp only [g2Poly, a2B2, b2B2, c2B2, d2B2, map_mul, map_sub]; ring
  exact isUnit_of_mul_isUnit_left (h ▸ isUnit_g2B2 K)

lemma isUnit_b2B2 : IsUnit (b2B2 K) := by
  have h : algebraMap (Poly3 K) (B2Ring K) (g2Poly K) = b2B2 K * (a2B2 K * d2B2 K) := by
    simp only [g2Poly, a2B2, b2B2, c2B2, d2B2, map_mul, map_sub]; ring
  exact isUnit_of_mul_isUnit_left (h ▸ isUnit_g2B2 K)

lemma isUnit_d2B2 : IsUnit (d2B2 K) := by
  have h : algebraMap (Poly3 K) (B2Ring K) (g2Poly K) = d2B2 K * (a2B2 K * b2B2 K) := by
    simp only [g2Poly, a2B2, b2B2, c2B2, d2B2, map_mul, map_sub]; ring
  exact isUnit_of_mul_isUnit_left (h ▸ isUnit_g2B2 K)

def invA1B : B1Ring K := ↑((isUnit_a1B K).unit⁻¹)
def invC1B : B1Ring K := ↑((isUnit_c1B K).unit⁻¹)
def invD1B : B1Ring K := ↑((isUnit_d1B K).unit⁻¹)

def invA2B2 : B2Ring K := ↑((isUnit_a2B2 K).unit⁻¹)
def invB2B2 : B2Ring K := ↑((isUnit_b2B2 K).unit⁻¹)
def invD2B2 : B2Ring K := ↑((isUnit_d2B2 K).unit⁻¹)

@[simp] lemma a1B_mul_inv : a1B K * invA1B K = 1 := (isUnit_a1B K).mul_val_inv
@[simp] lemma inv_mul_a1B : invA1B K * a1B K = 1 := (isUnit_a1B K).val_inv_mul
@[simp] lemma c1B_mul_inv : c1B K * invC1B K = 1 := (isUnit_c1B K).mul_val_inv
@[simp] lemma inv_mul_c1B : invC1B K * c1B K = 1 := (isUnit_c1B K).val_inv_mul
@[simp] lemma d1B_mul_inv : d1B K * invD1B K = 1 := (isUnit_d1B K).mul_val_inv
@[simp] lemma inv_mul_d1B : invD1B K * d1B K = 1 := (isUnit_d1B K).val_inv_mul

@[simp] lemma a2B2_mul_inv : a2B2 K * invA2B2 K = 1 := (isUnit_a2B2 K).mul_val_inv
@[simp] lemma inv_mul_a2B2 : invA2B2 K * a2B2 K = 1 := (isUnit_a2B2 K).val_inv_mul
@[simp] lemma b2B2_mul_inv : b2B2 K * invB2B2 K = 1 := (isUnit_b2B2 K).mul_val_inv
@[simp] lemma inv_mul_b2B2 : invB2B2 K * b2B2 K = 1 := (isUnit_b2B2 K).val_inv_mul
@[simp] lemma d2B2_mul_inv : d2B2 K * invD2B2 K = 1 := (isUnit_d2B2 K).mul_val_inv
@[simp] lemma inv_mul_d2B2 : invD2B2 K * d2B2 K = 1 := (isUnit_d2B2 K).val_inv_mul

-- Transition maps Poly3 -> B2Ring and Poly3 -> B1Ring
noncomputable def phiPoly : Poly3 K →ₐ[K] B2Ring K :=
  MvPolynomial.aeval ![
    a2B2 K * invD2B2 K,
    b2B2 K * (a2B2 K - 1) * invA2B2 K * invD2B2 K ^ 3,
    a2B2 K * d2B2 K ^ 2 * invB2B2 K
  ]

noncomputable def psiPoly : Poly3 K →ₐ[K] B1Ring K :=
  MvPolynomial.aeval ![
    a1B K * invD1B K,
    a1B K * invC1B K * invD1B K ^ 3,
    c1B K * (a1B K - 1) * d1B K ^ 2 * invA1B K
  ]

lemma phiPoly_d1 : phiPoly K (X0 K - X1 K * X2 K) = invD2B2 K := by
  simp only [phiPoly, map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  calc a2B2 K * invD2B2 K -
        b2B2 K * (a2B2 K - 1) * invA2B2 K * invD2B2 K ^ 3 * (a2B2 K * d2B2 K ^ 2 * invB2B2 K)
      = a2B2 K * invD2B2 K -
        (b2B2 K * invB2B2 K) * (a2B2 K * invA2B2 K) * (d2B2 K * invD2B2 K) ^ 2 *
          ((a2B2 K - 1) * invD2B2 K) := by ring
    _ = a2B2 K * invD2B2 K - (a2B2 K - 1) * invD2B2 K := by
        rw [b2B2_mul_inv, a2B2_mul_inv, d2B2_mul_inv]; ring
    _ = invD2B2 K := by ring

lemma psiPoly_d2 : psiPoly K (X0 K - X1 K * X2 K) = invD1B K := by
  simp only [psiPoly, map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  calc a1B K * invD1B K -
        a1B K * invC1B K * invD1B K ^ 3 * (c1B K * (a1B K - 1) * d1B K ^ 2 * invA1B K)
      = a1B K * invD1B K -
        (a1B K * invA1B K) * (c1B K * invC1B K) * (d1B K * invD1B K) ^ 2 *
          ((a1B K - 1) * invD1B K) := by ring
    _ = a1B K * invD1B K - (a1B K - 1) * invD1B K := by
        rw [a1B_mul_inv, c1B_mul_inv, d1B_mul_inv]; ring
    _ = invD1B K := by ring

lemma isUnit_phiPoly_g1 : IsUnit (phiPoly K (g1Poly K)) := by
  have h : phiPoly K (g1Poly K) = a2B2 K ^ 2 * invB2B2 K := by
    rw [g1Poly, map_mul, map_mul, phiPoly_d1]
    simp only [phiPoly, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val]
    calc a2B2 K * invD2B2 K * (a2B2 K * d2B2 K ^ 2 * invB2B2 K) * invD2B2 K
        = a2B2 K ^ 2 * invB2B2 K * (d2B2 K * invD2B2 K) ^ 2 := by ring
      _ = a2B2 K ^ 2 * invB2B2 K := by rw [d2B2_mul_inv]; ring
  rw [h]
  exact ((isUnit_a2B2 K).pow 2).mul (isUnit_b2B2 K).unit⁻¹.isUnit

lemma isUnit_psiPoly_g2 : IsUnit (psiPoly K (g2Poly K)) := by
  have h : psiPoly K (g2Poly K) = a1B K ^ 2 * invC1B K * invD1B K ^ 5 := by
    rw [g2Poly, map_mul, map_mul, psiPoly_d2]
    simp only [psiPoly, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [h]
  exact (((isUnit_a1B K).pow 2).mul (isUnit_c1B K).unit⁻¹.isUnit).mul
    ((isUnit_d1B K).unit⁻¹.isUnit.pow 5)

def phiHom : B1Ring K →ₐ[K] B2Ring K :=
  { IsLocalization.Away.lift (S := B1Ring K) (g1Poly K) (isUnit_phiPoly_g1 K) with
    commutes' := fun r => by
      change (IsLocalization.Away.lift (S := B1Ring K) (g1Poly K) (isUnit_phiPoly_g1 K))
        (algebraMap (Poly3 K) (B1Ring K) (algebraMap K (Poly3 K) r)) = _
      rw [IsLocalization.Away.lift_eq]
      exact (phiPoly K).commutes r }

def psiHom : B2Ring K →ₐ[K] B1Ring K :=
  { IsLocalization.Away.lift (S := B2Ring K) (g2Poly K) (isUnit_psiPoly_g2 K) with
    commutes' := fun r => by
      change (IsLocalization.Away.lift (S := B2Ring K) (g2Poly K) (isUnit_psiPoly_g2 K))
        (algebraMap (Poly3 K) (B2Ring K) (algebraMap K (Poly3 K) r)) = _
      rw [IsLocalization.Away.lift_eq]
      exact (psiPoly K).commutes r }

@[simp] lemma phiHom_algebraMap (f : Poly3 K) :
    phiHom K (algebraMap (Poly3 K) (B1Ring K) f) = phiPoly K f :=
  IsLocalization.Away.lift_eq (S := B1Ring K) (g1Poly K) (isUnit_phiPoly_g1 K) f

@[simp] lemma psiHom_algebraMap (f : Poly3 K) :
    psiHom K (algebraMap (Poly3 K) (B2Ring K) f) = psiPoly K f :=
  IsLocalization.Away.lift_eq (S := B2Ring K) (g2Poly K) (isUnit_psiPoly_g2 K) f

lemma psiHom_comp_phiHom : (psiHom K).comp (phiHom K) = AlgHom.id K (B1Ring K) := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (g1Poly K))
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.comp_apply, AlgHom.id_apply]
    change psiHom K (phiHom K (algebraMap K (B1Ring K) r)) = algebraMap K (B1Ring K) r
    rw [AlgHom.commutes, AlgHom.commutes]
  intro i
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AlgHom.comp_apply, AlgHom.id_apply]
  change psiHom K (phiHom K (algebraMap (Poly3 K) (B1Ring K) (MvPolynomial.X i))) =
    algebraMap (Poly3 K) (B1Ring K) (MvPolynomial.X i)
  rw [phiHom_algebraMap]
  have hd2 : psiHom K (d2B2 K) = invD1B K := by
    rw [d2B2, a2B2, b2B2, c2B2, ← map_mul, ← map_sub, psiHom_algebraMap, psiPoly_d2]
  have hinv_d2 : psiHom K (invD2B2 K) = d1B K := by
    have h1 : psiHom K (d2B2 K) * psiHom K (invD2B2 K) = 1 := by
      rw [← map_mul, d2B2_mul_inv, map_one]
    rw [hd2] at h1
    calc psiHom K (invD2B2 K) = (d1B K * invD1B K) * psiHom K (invD2B2 K) := by
          rw [d1B_mul_inv, one_mul]
      _ = d1B K * (invD1B K * psiHom K (invD2B2 K)) := by ring
      _ = d1B K := by rw [h1, mul_one]
  have ha2 : psiHom K (a2B2 K) = a1B K * invD1B K := by
    change psiHom K (algebraMap (Poly3 K) (B2Ring K) (X0 K)) = _
    rw [psiHom_algebraMap]; simp [psiPoly]
  have hinv_a2 : psiHom K (invA2B2 K) = d1B K * invA1B K := by
    have h1 : psiHom K (a2B2 K) * psiHom K (invA2B2 K) = 1 := by
      rw [← map_mul, a2B2_mul_inv, map_one]
    rw [ha2] at h1
    calc psiHom K (invA2B2 K)
        = (d1B K * invA1B K) * ((a1B K * invD1B K) * psiHom K (invA2B2 K)) := by
          calc psiHom K (invA2B2 K)
              = (a1B K * invA1B K) * (d1B K * invD1B K) * psiHom K (invA2B2 K) := by
                rw [a1B_mul_inv, d1B_mul_inv]; ring
            _ = _ := by ring
      _ = d1B K * invA1B K := by rw [h1, mul_one]
  have hb2 : psiHom K (b2B2 K) = a1B K * invC1B K * invD1B K ^ 3 := by
    change psiHom K (algebraMap (Poly3 K) (B2Ring K) (X1 K)) = _
    rw [psiHom_algebraMap]; simp [psiPoly]
  have hinv_b2 : psiHom K (invB2B2 K) = c1B K * d1B K ^ 3 * invA1B K := by
    have h1 : psiHom K (b2B2 K) * psiHom K (invB2B2 K) = 1 := by
      rw [← map_mul, b2B2_mul_inv, map_one]
    rw [hb2] at h1
    calc psiHom K (invB2B2 K)
        = (c1B K * d1B K ^ 3 * invA1B K) *
            ((a1B K * invC1B K * invD1B K ^ 3) * psiHom K (invB2B2 K)) := by
          calc psiHom K (invB2B2 K)
              = (a1B K * invA1B K) * (c1B K * invC1B K) * (d1B K * invD1B K) ^ 3 *
                  psiHom K (invB2B2 K) := by
                rw [a1B_mul_inv, c1B_mul_inv, d1B_mul_inv]; ring
            _ = _ := by ring
      _ = c1B K * d1B K ^ 3 * invA1B K := by rw [h1, mul_one]
  fin_cases i
  · simp only [Fin.zero_eta, phiPoly, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_mul,
      ha2, hinv_d2]
    change a1B K * invD1B K * d1B K = a1B K
    calc a1B K * invD1B K * d1B K = a1B K * (d1B K * invD1B K) := by ring
      _ = a1B K := by rw [d1B_mul_inv, mul_one]
  · simp only [Fin.mk_one, phiPoly, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_mul, map_sub, map_one, map_pow, hb2, ha2, hinv_a2, hinv_d2]
    change a1B K * invC1B K * invD1B K ^ 3 * (a1B K * invD1B K - 1) * (d1B K * invA1B K) *
      d1B K ^ 3 = b1B K
    have hsub : a1B K * invD1B K - 1 = b1B K * c1B K * invD1B K := by
      have : a1B K - d1B K = b1B K * c1B K := by simp [d1B]
      calc a1B K * invD1B K - 1 = a1B K * invD1B K - d1B K * invD1B K := by rw [d1B_mul_inv]
        _ = (a1B K - d1B K) * invD1B K := by ring
        _ = b1B K * c1B K * invD1B K := by rw [this]
    rw [hsub]
    calc a1B K * invC1B K * invD1B K ^ 3 * (b1B K * c1B K * invD1B K) * (d1B K * invA1B K) *
          d1B K ^ 3
        = b1B K * (a1B K * invA1B K) * (c1B K * invC1B K) * (d1B K * invD1B K) ^ 4 := by ring
      _ = b1B K := by rw [a1B_mul_inv, c1B_mul_inv, d1B_mul_inv]; ring
  · simp only [Fin.reduceFinMk, phiPoly, MvPolynomial.aeval_X, Matrix.cons_val, map_mul, map_pow,
      ha2, hd2, hinv_b2]
    change a1B K * invD1B K * invD1B K ^ 2 * (c1B K * d1B K ^ 3 * invA1B K) = c1B K
    calc a1B K * invD1B K * invD1B K ^ 2 * (c1B K * d1B K ^ 3 * invA1B K)
        = c1B K * (a1B K * invA1B K) * (d1B K * invD1B K) ^ 3 := by ring
      _ = c1B K := by rw [a1B_mul_inv, d1B_mul_inv]; ring

lemma phiHom_comp_psiHom : (phiHom K).comp (psiHom K) = AlgHom.id K (B2Ring K) := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (g2Poly K))
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.comp_apply, AlgHom.id_apply]
    change phiHom K (psiHom K (algebraMap K (B2Ring K) r)) = algebraMap K (B2Ring K) r
    rw [AlgHom.commutes, AlgHom.commutes]
  intro i
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AlgHom.comp_apply, AlgHom.id_apply]
  change phiHom K (psiHom K (algebraMap (Poly3 K) (B2Ring K) (MvPolynomial.X i))) =
    algebraMap (Poly3 K) (B2Ring K) (MvPolynomial.X i)
  rw [psiHom_algebraMap]
  have hd1 : phiHom K (d1B K) = invD2B2 K := by
    rw [d1B, a1B, b1B, c1B, ← map_mul, ← map_sub, phiHom_algebraMap, phiPoly_d1]
  have hinv_d1 : phiHom K (invD1B K) = d2B2 K := by
    have h1 : phiHom K (d1B K) * phiHom K (invD1B K) = 1 := by
      rw [← map_mul, d1B_mul_inv, map_one]
    rw [hd1] at h1
    calc phiHom K (invD1B K) = (d2B2 K * invD2B2 K) * phiHom K (invD1B K) := by
          rw [d2B2_mul_inv, one_mul]
      _ = d2B2 K * (invD2B2 K * phiHom K (invD1B K)) := by ring
      _ = d2B2 K := by rw [h1, mul_one]
  have ha1 : phiHom K (a1B K) = a2B2 K * invD2B2 K := by
    change phiHom K (algebraMap (Poly3 K) (B1Ring K) (X0 K)) = _
    rw [phiHom_algebraMap]; simp [phiPoly]
  have hinv_a1 : phiHom K (invA1B K) = d2B2 K * invA2B2 K := by
    have h1 : phiHom K (a1B K) * phiHom K (invA1B K) = 1 := by
      rw [← map_mul, a1B_mul_inv, map_one]
    rw [ha1] at h1
    calc phiHom K (invA1B K)
        = (d2B2 K * invA2B2 K) * ((a2B2 K * invD2B2 K) * phiHom K (invA1B K)) := by
          calc phiHom K (invA1B K)
              = (a2B2 K * invA2B2 K) * (d2B2 K * invD2B2 K) * phiHom K (invA1B K) := by
                rw [a2B2_mul_inv, d2B2_mul_inv]; ring
            _ = _ := by ring
      _ = d2B2 K * invA2B2 K := by rw [h1, mul_one]
  have hc1 : phiHom K (c1B K) = a2B2 K * d2B2 K ^ 2 * invB2B2 K := by
    change phiHom K (algebraMap (Poly3 K) (B1Ring K) (X2 K)) = _
    rw [phiHom_algebraMap]; simp [phiPoly]
  have hinv_c1 : phiHom K (invC1B K) = b2B2 K * invA2B2 K * invD2B2 K ^ 2 := by
    have h1 : phiHom K (c1B K) * phiHom K (invC1B K) = 1 := by
      rw [← map_mul, c1B_mul_inv, map_one]
    rw [hc1] at h1
    calc phiHom K (invC1B K)
        = (b2B2 K * invA2B2 K * invD2B2 K ^ 2) *
            ((a2B2 K * d2B2 K ^ 2 * invB2B2 K) * phiHom K (invC1B K)) := by
          calc phiHom K (invC1B K)
              = (a2B2 K * invA2B2 K) * (b2B2 K * invB2B2 K) * (d2B2 K * invD2B2 K) ^ 2 *
                  phiHom K (invC1B K) := by
                rw [a2B2_mul_inv, b2B2_mul_inv, d2B2_mul_inv]; ring
            _ = _ := by ring
      _ = b2B2 K * invA2B2 K * invD2B2 K ^ 2 := by rw [h1, mul_one]
  fin_cases i
  · simp only [Fin.zero_eta, psiPoly, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_mul,
      ha1, hinv_d1]
    change a2B2 K * invD2B2 K * d2B2 K = a2B2 K
    calc a2B2 K * invD2B2 K * d2B2 K = a2B2 K * (d2B2 K * invD2B2 K) := by ring
      _ = a2B2 K := by rw [d2B2_mul_inv, mul_one]
  · simp only [Fin.mk_one, psiPoly, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_mul, map_pow, ha1, hinv_c1, hinv_d1]
    change a2B2 K * invD2B2 K * (b2B2 K * invA2B2 K * invD2B2 K ^ 2) * d2B2 K ^ 3 = b2B2 K
    calc a2B2 K * invD2B2 K * (b2B2 K * invA2B2 K * invD2B2 K ^ 2) * d2B2 K ^ 3
        = b2B2 K * (a2B2 K * invA2B2 K) * (d2B2 K * invD2B2 K) ^ 3 := by ring
      _ = b2B2 K := by rw [a2B2_mul_inv, d2B2_mul_inv]; ring
  · simp only [Fin.reduceFinMk, psiPoly, MvPolynomial.aeval_X, Matrix.cons_val, map_mul, map_sub,
      map_one, map_pow, hc1, ha1, hd1, hinv_a1]
    change a2B2 K * d2B2 K ^ 2 * invB2B2 K * (a2B2 K * invD2B2 K - 1) * invD2B2 K ^ 2 *
      (d2B2 K * invA2B2 K) = c2B2 K
    have hsub : a2B2 K * invD2B2 K - 1 = b2B2 K * c2B2 K * invD2B2 K := by
      have : a2B2 K - d2B2 K = b2B2 K * c2B2 K := by simp [d2B2]
      calc a2B2 K * invD2B2 K - 1 = a2B2 K * invD2B2 K - d2B2 K * invD2B2 K := by rw [d2B2_mul_inv]
        _ = (a2B2 K - d2B2 K) * invD2B2 K := by ring
        _ = b2B2 K * c2B2 K * invD2B2 K := by rw [this]
    rw [hsub]
    calc a2B2 K * d2B2 K ^ 2 * invB2B2 K * (b2B2 K * c2B2 K * invD2B2 K) * invD2B2 K ^ 2 *
          (d2B2 K * invA2B2 K)
        = c2B2 K * (a2B2 K * invA2B2 K) * (b2B2 K * invB2B2 K) * (d2B2 K * invD2B2 K) ^ 3 := by ring
      _ = c2B2 K := by rw [a2B2_mul_inv, b2B2_mul_inv, d2B2_mul_inv]; ring

noncomputable def phiEquiv : B1Ring K ≃ₐ[K] B2Ring K :=
  AlgEquiv.ofAlgHom (phiHom K) (psiHom K) (phiHom_comp_psiHom K) (psiHom_comp_phiHom K)

-- Two maps Pinch K -> B1Ring K
noncomputable def incl1 : Pinch K →ₐ[K] B1Ring K :=
  (IsScalarTower.toAlgHom K (Poly3 K) (B1Ring K)).comp (Pinch K).val

noncomputable def incl2 : Pinch K →ₐ[K] B1Ring K :=
  (psiPoly K).comp (Pinch K).val

lemma surj_tensor_to_B1 :
    Function.Surjective (Algebra.TensorProduct.lift (incl1 K) (incl2 K) fun _ _ => Commute.all _ _) := by
  let f := Algebra.TensorProduct.lift (incl1 K) (incl2 K) fun _ _ => Commute.all _ _
  have hmem1 : ∀ p : Poly3 K, p ∈ Pinch K → algebraMap (Poly3 K) (B1Ring K) p ∈ f.range := by
    intro p hp
    refine ⟨⟨p, hp⟩ ⊗ₜ[K] 1, ?_⟩
    simp [f, incl1]
  have hmem2 : ∀ p : Poly3 K, p ∈ Pinch K → psiPoly K p ∈ f.range := by
    intro p hp
    refine ⟨1 ⊗ₜ[K] ⟨p, hp⟩, ?_⟩
    simp [f, incl2]
  have hb1 : b1B K ∈ f.range := hmem1 (X1 K) (by simp [mem_pinch_iff])
  have hc1 : c1B K ∈ f.range := hmem1 (X2 K) (by simp [mem_pinch_iff])
  have hb2 : a1B K * invC1B K * invD1B K ^ 3 ∈ f.range := by
    have := hmem2 (X1 K) (by simp [mem_pinch_iff])
    simpa [psiPoly] using this
  have hc2 : c1B K * (a1B K - 1) * d1B K ^ 2 * invA1B K ∈ f.range := by
    have := hmem2 (X2 K) (by simp [mem_pinch_iff])
    simpa [psiPoly] using this
  have hd3c1 : d1B K ^ 3 * c1B K ∈ f.range := by
    have hp : (X0 K - X1 K * X2 K) ^ 3 * X2 K ∈ Pinch K := by simp [mem_pinch_iff]
    simpa [a1B, b1B, c1B, d1B] using hmem1 _ hp
  have ha1 : a1B K ∈ f.range := by
    have heq : a1B K = (d1B K ^ 3 * c1B K) * (a1B K * invC1B K * invD1B K ^ 3) := by
      calc a1B K = a1B K * (c1B K * invC1B K) * (d1B K * invD1B K) ^ 3 := by
            rw [c1B_mul_inv, d1B_mul_inv]; ring
        _ = _ := by ring
    rw [heq]
    exact f.range.mul_mem hd3c1 hb2
  have hd1 : d1B K ∈ f.range := f.range.sub_mem ha1 (f.range.mul_mem hb1 hc1)
  have ha2 : a1B K * invD1B K ∈ f.range := by
    have heq : a1B K * invD1B K = (d1B K ^ 2 * c1B K) * (a1B K * invC1B K * invD1B K ^ 3) := by
      calc a1B K * invD1B K = a1B K * invD1B K * (c1B K * invC1B K) * (d1B K * invD1B K) ^ 2 := by
            rw [c1B_mul_inv, d1B_mul_inv]; ring
        _ = _ := by ring
    rw [heq]
    exact f.range.mul_mem (f.range.mul_mem (f.range.pow_mem hd1 2) hc1) hb2
  have hinv_d1 : invD1B K ∈ f.range := by
    have heq : invD1B K = a1B K * invD1B K -
        (a1B K * invC1B K * invD1B K ^ 3) * (c1B K * (a1B K - 1) * d1B K ^ 2 * invA1B K) := by
      calc invD1B K = a1B K * invD1B K - (a1B K - 1) * invD1B K := by ring
        _ = a1B K * invD1B K -
            (a1B K * invA1B K) * (c1B K * invC1B K) * (d1B K * invD1B K) ^ 2 *
              ((a1B K - 1) * invD1B K) := by
            rw [a1B_mul_inv, c1B_mul_inv, d1B_mul_inv]; ring
        _ = _ := by ring
    rw [heq]
    exact f.range.sub_mem ha2 (f.range.mul_mem hb2 hc2)
  have hu1_u3 : a1B K * invC1B K ∈ f.range := by
    have heq : a1B K * invC1B K = (a1B K * invC1B K * invD1B K ^ 3) * d1B K ^ 3 := by
      calc a1B K * invC1B K = a1B K * invC1B K * (d1B K * invD1B K) ^ 3 := by
            rw [d1B_mul_inv]; ring
        _ = _ := by ring
    rw [heq]
    exact f.range.mul_mem hb2 (f.range.pow_mem hd1 3)
  have hu3_u1 : c1B K * invA1B K ∈ f.range := by
    have heq : c1B K * invA1B K =
        c1B K - (c1B K * (a1B K - 1) * d1B K ^ 2 * invA1B K) * invD1B K ^ 2 := by
      calc c1B K * invA1B K = c1B K * (a1B K * invA1B K) - c1B K * (a1B K - 1) * invA1B K := by
            ring
        _ = c1B K - c1B K * (a1B K - 1) * invA1B K * (d1B K * invD1B K) ^ 2 := by
            rw [a1B_mul_inv, d1B_mul_inv]; ring
        _ = _ := by ring
    rw [heq]
    exact f.range.sub_mem hc1 (f.range.mul_mem hc2 (f.range.pow_mem hinv_d1 2))
  have hinv_a2 : d1B K * invA1B K ∈ f.range := by
    have heq : d1B K * invA1B K = 1 - b1B K * (c1B K * invA1B K) := by
      have : d1B K = a1B K - b1B K * c1B K := rfl
      rw [this]
      calc (a1B K - b1B K * c1B K) * invA1B K = a1B K * invA1B K - b1B K * (c1B K * invA1B K) := by ring
        _ = 1 - b1B K * (c1B K * invA1B K) := by rw [a1B_mul_inv]
    rw [heq]
    exact f.range.sub_mem f.range.one_mem (f.range.mul_mem hb1 hu3_u1)
  have hinv_a1 : invA1B K ∈ f.range := by
    have heq : invA1B K = (d1B K * invA1B K) * invD1B K := by
      calc invA1B K = invA1B K * (d1B K * invD1B K) := by rw [d1B_mul_inv, mul_one]
        _ = _ := by ring
    rw [heq]
    exact f.range.mul_mem hinv_a2 hinv_d1
  have hinv_c1 : invC1B K ∈ f.range := by
    have heq : invC1B K = invA1B K * (a1B K * invC1B K) := by
      calc invC1B K = (a1B K * invA1B K) * invC1B K := by rw [a1B_mul_inv, one_mul]
        _ = _ := by ring
    rw [heq]
    exact f.range.mul_mem hinv_a1 hu1_u3
  have hpoly : ∀ p : Poly3 K, algebraMap (Poly3 K) (B1Ring K) p ∈ f.range := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      have : algebraMap (Poly3 K) (B1Ring K) (MvPolynomial.C r) = algebraMap K (B1Ring K) r := rfl
      rw [this]
      exact f.range.algebraMap_mem r
    | add p q hp hq => rw [map_add]; exact f.range.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine f.range.mul_mem hp ?_
      fin_cases i
      · exact ha1
      · exact hb1
      · exact hc1
  have hinv_g1 : IsLocalization.Away.invSelf (S := B1Ring K) (g1Poly K) ∈ f.range := by
    have heq : IsLocalization.Away.invSelf (S := B1Ring K) (g1Poly K) =
        invA1B K * invC1B K * invD1B K := by
      have h1 : algebraMap (Poly3 K) (B1Ring K) (g1Poly K) *
          IsLocalization.Away.invSelf (S := B1Ring K) (g1Poly K) = 1 :=
        IsLocalization.Away.mul_invSelf (g1Poly K)
      have h2 : algebraMap (Poly3 K) (B1Ring K) (g1Poly K) = a1B K * c1B K * d1B K := by
        simp [g1Poly, a1B, b1B, c1B, d1B]
      calc IsLocalization.Away.invSelf (S := B1Ring K) (g1Poly K)
          = (invA1B K * invC1B K * invD1B K) *
              (algebraMap (Poly3 K) (B1Ring K) (g1Poly K) *
                IsLocalization.Away.invSelf (S := B1Ring K) (g1Poly K)) := by
            rw [h2]
            calc IsLocalization.Away.invSelf (S := B1Ring K) (g1Poly K)
                = (a1B K * invA1B K) * (c1B K * invC1B K) * (d1B K * invD1B K) *
                    IsLocalization.Away.invSelf (S := B1Ring K) (g1Poly K) := by
                  rw [a1B_mul_inv, c1B_mul_inv, d1B_mul_inv]; ring
              _ = _ := by ring
        _ = invA1B K * invC1B K * invD1B K := by rw [h1, mul_one]
    rw [heq]
    exact f.range.mul_mem (f.range.mul_mem hinv_a1 hinv_c1) hinv_d1
  intro y
  obtain ⟨⟨p, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (g1Poly K)) y
  obtain ⟨n, hn⟩ := m.2
  have hmk : IsLocalization.mk' (B1Ring K) p m =
      algebraMap (Poly3 K) (B1Ring K) p *
        (IsLocalization.Away.invSelf (S := B1Ring K) (g1Poly K)) ^ n := by
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    have hm : (m : Poly3 K) = g1Poly K ^ n := hn.symm
    rw [hm, map_pow]
    rw [mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _),
      IsLocalization.Away.mul_invSelf, one_pow, mul_one]
  change IsLocalization.mk' (B1Ring K) p m ∈ f.range
  rw [hmk]
  exact f.range.mul_mem (hpoly p) (f.range.pow_mem hinv_g1 n)

end AlgCore

section LaurentRigidity

variable (K : Type u) [Field K]

abbrev Lat := Fin 3 → ℤ
abbrev Laurent := AddMonoidAlgebra K Lat

noncomputable def embedL : Poly3 K →ₐ[K] Laurent K :=
  MvPolynomial.aeval (fun i => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : K))

lemma embedL_X (i : Fin 3) :
    embedL K (MvPolynomial.X i) = AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : K) := by
  simp [embedL]

lemma embedL_monomial (d : Fin 3 →₀ ℕ) (c : K) :
    embedL K (MvPolynomial.monomial d c) =
      AddMonoidAlgebra.single (fun i => (d i : ℤ)) c := by
  rw [MvPolynomial.monomial_eq, map_mul,
    show embedL K (MvPolynomial.C c) = algebraMap K (Laurent K) c from by simp [embedL]]
  have hprod : embedL K (d.prod fun i k => MvPolynomial.X i ^ k) =
      AddMonoidAlgebra.single (fun i => (d i : ℤ)) (1 : K) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    simp only [map_pow, embedL_X, AddMonoidAlgebra.single_pow, one_pow]
    rw [Fin.prod_univ_three, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      one_mul, one_mul]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hprod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

lemma embedL_apply (p : Poly3 K) (m : Lat) :
    (embedL K p).coeff m =
      if ∀ i, 0 ≤ m i then p.coeff (Finsupp.equivFunOnFinite.symm (fun i => (m i).toNat))
      else 0 := by
  conv_lhs => rw [p.as_sum, map_sum, AddMonoidAlgebra.coeff_sum]
  rw [Finsupp.finset_sum_apply]
  have hterm : ∀ d : Fin 3 →₀ ℕ, (embedL K (MvPolynomial.monomial d (p.coeff d))).coeff m =
      if (fun i => (d i : ℤ)) = m then p.coeff d else 0 := by
    intro d
    rw [embedL_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp_rw [hterm]
  split_ifs with hm
  · let d₀ : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (m i).toNat)
    have hd₀ : (fun i => (d₀ i : ℤ)) = m := by
      ext i
      simp [d₀, Int.toNat_of_nonneg (hm i)]
    have huniq : ∀ d : Fin 3 →₀ ℕ, (fun i => (d i : ℤ)) = m ↔ d = d₀ := by
      intro d
      constructor
      · intro h
        ext i
        have hi : (d i : ℤ) = (d₀ i : ℤ) := congr_fun (h.trans hd₀.symm) i
        exact Int.ofNat.inj hi
      · rintro rfl; exact hd₀
    simp_rw [huniq]
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
  · refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs with h
    · exfalso
      apply hm
      intro i
      rw [← h]
      exact Int.natCast_nonneg (d i)
    · rfl

lemma embedL_injective : Function.Injective (embedL K) := by
  intro p q hpq
  ext d
  have h := congr_arg (fun f : Laurent K => f.coeff (fun i => (d i : ℤ))) hpq
  rw [embedL_apply, embedL_apply] at h
  have hnn : ∀ i : Fin 3, 0 ≤ (d i : ℤ) := fun i => Int.natCast_nonneg (d i)
  rw [if_pos hnn, if_pos hnn] at h
  have hd : Finsupp.equivFunOnFinite.symm (fun i => ((d i : ℤ)).toNat) = d := by
    ext i; simp
  simpa only [hd] using h

lemma exists_embedL_of_support_nonneg (f : Laurent K) (hf : ∀ m ∈ f.coeff.support, ∀ i, 0 ≤ m i) :
    ∃ p : Poly3 K, embedL K p = f := by
  refine ⟨∑ m ∈ f.coeff.support, MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm (fun i => (m i).toNat)) (f.coeff m), ?_⟩
  rw [map_sum]
  ext m
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  have hterm : ∀ k ∈ f.coeff.support,
      (embedL K (MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => (k i).toNat)) (f.coeff k))).coeff m =
        if k = m then f.coeff k else 0 := by
    intro k hk
    rw [embedL_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hk' : (fun i => ((Finsupp.equivFunOnFinite.symm (fun j => (k j).toNat) i : ℕ) : ℤ)) = k := by
      ext i
      simp [Int.toNat_of_nonneg (hf k hk i)]
    rw [hk']
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hm).symm

lemma embedL_ev0 (p : Poly3 K) : ev0 K p = (embedL K p).coeff 0 := by
  rw [embedL_apply]
  have h0 : ∀ i : Fin 3, (0 : ℤ) ≤ (0 : Lat) i := fun _ => le_refl 0
  simp only [h0, ↓reduceIte]
  have hz : Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => ((0 : Lat) i).toNat) = 0 := by
    ext i; simp
  rw [hz]
  conv_lhs => rw [p.as_sum, map_sum]
  have hterm : ∀ d ∈ p.support, ev0 K (MvPolynomial.monomial d (p.coeff d)) =
      if d = 0 then p.coeff 0 else 0 := by
    intro d _
    rw [MvPolynomial.monomial_eq, map_mul,
      show ev0 K (MvPolynomial.C (p.coeff d)) = p.coeff d from by simp [ev0],
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    simp only [map_pow, Fin.prod_univ_three, ev0_X0, ev0_X1, ev0_X2]
    by_cases hd : d = 0
    · subst hd; simp
    · simp only [hd, ↓reduceIte]
      have hne : d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply hd
        ext i; fin_cases i <;> tauto
      rcases hne with h | h | h <;> simp [zero_pow h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : (0 : Fin 3 →₀ ℕ) ∈ p.support
  · simp [hmem]
  · simp [hmem, MvPolynomial.notMem_support_iff.mp hmem]

lemma single_zero_one_laurent : AddMonoidAlgebra.single (0 : Lat) (1 : K) = 1 :=
  (AddMonoidAlgebra.one_def).symm

lemma domCongr_comp_symm (e : Lat ≃+ Lat) (x : Laurent K) :
    AddMonoidAlgebra.domCongr K K e (AddMonoidAlgebra.domCongr K K e.symm x) = x := by
  ext m; simp

-- Prove IsUnit for embedL (X0*X1*X2) and clearing denominators
lemma isUnit_embedL_xyz : IsUnit (embedL K (X0 K * X1 K * X2 K)) := by
  refine ⟨⟨embedL K (X0 K * X1 K * X2 K),
    AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) (1 : K), ?_, ?_⟩, rfl⟩
  · simp only [map_mul, embedL_X, AddMonoidAlgebra.single_mul_single, one_mul]
    have h0 : ((Pi.single 0 (1 : ℤ) + Pi.single 1 1 + Pi.single 2 1 + fun _ => (-1 : ℤ)) : Lat) = 0 := by
      ext i; fin_cases i <;> simp
    rw [h0, single_zero_one_laurent]
  · simp only [map_mul, embedL_X, AddMonoidAlgebra.single_mul_single, one_mul]
    have h0 : (((fun _ => (-1 : ℤ)) + (Pi.single 0 (1 : ℤ) + Pi.single 1 1 + Pi.single 2 1)) : Lat) = 0 := by
      ext i; fin_cases i <;> simp
    rw [h0, single_zero_one_laurent]

lemma exists_mul_xyz_pow_mem_embedL (f : Laurent K) :
    ∃ (n : ℕ) (p : Poly3 K), f * embedL K ((X0 K * X1 K * X2 K) ^ n) = embedL K p := by
  let N : ℕ := f.coeff.support.sup fun m => Finset.univ.sup fun i => (-m i).toNat
  have hpow : embedL K ((X0 K * X1 K * X2 K) ^ N) =
      AddMonoidAlgebra.single (fun _ => (N : ℤ)) (1 : K) := by
    simp only [map_pow, map_mul, embedL_X, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_pow, one_mul, one_pow]
    congr 1
    ext i
    fin_cases i <;> simp
  have hsupp : ∀ m ∈ (f * embedL K ((X0 K * X1 K * X2 K) ^ N)).coeff.support, ∀ i, 0 ≤ m i := by
    intro m hm i
    rw [hpow, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul_single_apply, mul_one] at hm
    let m' : Lat := m + -(fun _ => (N : ℤ))
    have hmem : m' ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hm
    have hle : (-m' i).toNat ≤ N := by
      calc (-m' i).toNat
          ≤ Finset.univ.sup (fun j => (-m' j).toNat) :=
            Finset.le_sup (f := fun j => (-m' j).toNat) (Finset.mem_univ i)
        _ ≤ N := Finset.le_sup (f := fun m : Lat => Finset.univ.sup fun j => (-m j).toNat) hmem
    simp only [m', Pi.add_apply, Pi.neg_apply] at hle
    omega
  obtain ⟨p, hp⟩ := exists_embedL_of_support_nonneg K _ hsupp
  exact ⟨N, p, hp.symm⟩

instance laurent_isDomain : IsDomain (Laurent K) := by
  have h10 : (1 : Laurent K) ≠ 0 := by
    intro h
    have : (1 : Poly3 K) = 0 := embedL_injective K (by simpa using h)
    exact one_ne_zero this
  haveI : Nontrivial (Laurent K) := ⟨⟨1, 0, h10⟩⟩
  haveI : NoZeroDivisors (Laurent K) := ⟨fun {f g} hfg => by
    obtain ⟨n₁, p₁, hp₁⟩ := exists_mul_xyz_pow_mem_embedL K f
    obtain ⟨n₂, p₂, hp₂⟩ := exists_mul_xyz_pow_mem_embedL K g
    have hmul : embedL K (p₁ * p₂) = 0 := by
      rw [map_mul, ← hp₁, ← hp₂]
      calc f * embedL K ((X0 K * X1 K * X2 K) ^ n₁) * (g * embedL K ((X0 K * X1 K * X2 K) ^ n₂))
          = (f * g) * (embedL K ((X0 K * X1 K * X2 K) ^ n₁) *
              embedL K ((X0 K * X1 K * X2 K) ^ n₂)) := by ring
        _ = 0 := by rw [hfg, zero_mul]
    have hp12 : p₁ * p₂ = 0 := embedL_injective K (by simpa using hmul)
    rcases mul_eq_zero.mp hp12 with rfl | rfl
    · left
      have hu : IsUnit (embedL K ((X0 K * X1 K * X2 K) ^ n₁)) := by
        rw [map_pow]; exact (isUnit_embedL_xyz K).pow n₁
      rw [map_zero] at hp₁
      exact hu.mul_left_eq_zero.mp hp₁
    · right
      have hu : IsUnit (embedL K ((X0 K * X1 K * X2 K) ^ n₂)) := by
        rw [map_pow]; exact (isUnit_embedL_xyz K).pow n₂
      rw [map_zero] at hp₂
      exact hu.mul_left_eq_zero.mp hp₂⟩
  exact NoZeroDivisors.to_isDomain _

lemma prime_X_poly3 (i : Fin 3) : Prime (MvPolynomial.X i : Poly3 K) := by
  let π : Poly3 K →ₐ[K] Poly3 K := MvPolynomial.aeval (Function.update MvPolynomial.X i 0)
  have hπ_X : ∀ j : Fin 3, π (MvPolynomial.X j) = if j = i then 0 else MvPolynomial.X j := by
    intro j; simp [π, Function.update_apply]
  have hπ_zero_iff : ∀ p : Poly3 K, π p = 0 ↔ MvPolynomial.X i ∣ p := by
    intro p
    constructor
    · intro hp
      have hsupp : ∀ d ∈ p.support, 0 < d i := by
        intro d hd
        by_contra h0
        have hdi : d i = 0 := by omega
        have hcoeff : (π p).coeff d = p.coeff d := by
          conv_lhs => rw [p.as_sum, map_sum]
          rw [MvPolynomial.coeff_sum]
          have hterm : ∀ e ∈ p.support,
              (π (MvPolynomial.monomial e (p.coeff e))).coeff d = if e = d then p.coeff d else 0 := by
            intro e _
            rw [MvPolynomial.monomial_eq, map_mul,
              show π (MvPolynomial.C (p.coeff e)) = MvPolynomial.C (p.coeff e) from by simp [π],
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
            by_cases hei : e i = 0
            · have hprod : ∏ j : Fin 3, π (MvPolynomial.X j ^ e j) =
                  e.prod fun j k => MvPolynomial.X j ^ k := by
                rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
                refine Finset.prod_congr rfl fun j _ => ?_
                rw [map_pow, hπ_X]
                split_ifs with hj
                · subst hj; simp [hei]
                · rfl
              rw [hprod, ← MvPolynomial.monomial_eq, MvPolynomial.coeff_monomial]
              split_ifs with h <;> simp [h]
            · have hprod0 : ∏ j : Fin 3, π (MvPolynomial.X j ^ e j) = 0 := by
                refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
                rw [map_pow, hπ_X, if_pos rfl, zero_pow hei]
              rw [hprod0, mul_zero, MvPolynomial.coeff_zero]
              have hne : e ≠ d := fun h => hei (by rw [h, hdi])
              simp [hne]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          simp [hd]
        rw [hp, MvPolynomial.coeff_zero] at hcoeff
        exact MvPolynomial.mem_support_iff.mp hd hcoeff.symm
      refine ⟨∑ d ∈ p.support, MvPolynomial.monomial (d - Finsupp.single i 1) (p.coeff d), ?_⟩
      rw [Finset.mul_sum]
      conv_lhs => rw [p.as_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      refine congr_arg (fun e => MvPolynomial.monomial e (p.coeff d)) ?_
      ext j
      by_cases hj : j = i
      · subst hj; have := hsupp d hd; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.tsub_apply]; omega
      · simp [hj]
    · rintro ⟨r, rfl⟩
      rw [map_mul, hπ_X, if_pos rfl, zero_mul]
  refine ⟨MvPolynomial.X_ne_zero i, ?_, fun a b hab => ?_⟩
  · rintro ⟨u, hu⟩
    have h1 := congr_arg (ev0 K) (show (MvPolynomial.X i : Poly3 K) * (u⁻¹ : (Poly3 K)ˣ) = 1 by
      rw [← hu]; exact u.mul_inv)
    rw [map_mul, map_one] at h1
    have h0 : ev0 K (MvPolynomial.X i) = 0 := by fin_cases i <;> simp
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  · rw [← hπ_zero_iff, map_mul] at hab
    rcases mul_eq_zero.mp hab with ha | hb
    · exact Or.inl ((hπ_zero_iff a).mp ha)
    · exact Or.inr ((hπ_zero_iff b).mp hb)

lemma isRelPrime_of_not_dvd_prime {R : Type*} [CommRing R] [IsDomain R] {a p : R}
    (hp : Prime p) (hnd : ¬ p ∣ a) : IsRelPrime a p := by
  intro d hda hdp
  rcases hp.irreducible.dvd_iff.mp hdp with hunit | hassoc
  · exact hunit
  · exfalso
    exact hnd (hassoc.dvd.trans hda)

lemma isRelPrime_xyz_pow {u : Poly3 K} (h0 : ¬ X0 K ∣ u) (h1 : ¬ X1 K ∣ u) (h2 : ¬ X2 K ∣ u)
    (n : ℕ) : IsRelPrime u ((X0 K * X1 K * X2 K) ^ n) := by
  have r0 : IsRelPrime u (X0 K) := isRelPrime_of_not_dvd_prime (prime_X_poly3 K 0) h0
  have r1 : IsRelPrime u (X1 K) := isRelPrime_of_not_dvd_prime (prime_X_poly3 K 1) h1
  have r2 : IsRelPrime u (X2 K) := isRelPrime_of_not_dvd_prime (prime_X_poly3 K 2) h2
  exact ((r0.mul_right r1).mul_right r2).pow_right

lemma exists_eq_mul_xyz_pow (u : Poly3 K) (hu : u ≠ 0) :
    ∃ (a b c : ℕ) (u₁ : Poly3 K),
      u = X0 K ^ a * X1 K ^ b * X2 K ^ c * u₁ ∧
      ¬ X0 K ∣ u₁ ∧ ¬ X1 K ∣ u₁ ∧ ¬ X2 K ∣ u₁ := by
  have hdegX_self : ∀ (i : Fin 3) (r : Poly3 K), r ≠ 0 →
      (MvPolynomial.X i * r).degreeOf i = r.degreeOf i + 1 := by
    intro i r hr
    rw [MvPolynomial.degreeOf_mul_eq (MvPolynomial.X_ne_zero i) hr, MvPolynomial.degreeOf_X]
    simp [add_comm]
  have hdegX_ne : ∀ (i j : Fin 3), i ≠ j → ∀ (r : Poly3 K), r ≠ 0 →
      (MvPolynomial.X i * r).degreeOf j = r.degreeOf j := by
    intro i j hij r hr
    rw [MvPolynomial.degreeOf_mul_eq (MvPolynomial.X_ne_zero i) hr, MvPolynomial.degreeOf_X]
    simp [hij.symm]
  suffices h : ∀ N : ℕ, ∀ u : Poly3 K, u ≠ 0 →
      u.degreeOf 0 + u.degreeOf 1 + u.degreeOf 2 ≤ N →
      ∃ (a b c : ℕ) (u₁ : Poly3 K),
        u = X0 K ^ a * X1 K ^ b * X2 K ^ c * u₁ ∧
        ¬ X0 K ∣ u₁ ∧ ¬ X1 K ∣ u₁ ∧ ¬ X2 K ∣ u₁ from
    h (u.degreeOf 0 + u.degreeOf 1 + u.degreeOf 2) u hu le_rfl
  intro N
  induction N with
  | zero =>
    intro u hu hdeg
    refine ⟨0, 0, 0, u, by simp, ?_, ?_, ?_⟩
    · rintro ⟨r, rfl⟩
      have := hdegX_self 0 r (right_ne_zero_of_mul hu)
      dsimp [X0] at hdeg; omega
    · rintro ⟨r, rfl⟩
      have := hdegX_self 1 r (right_ne_zero_of_mul hu)
      dsimp [X1] at hdeg; omega
    · rintro ⟨r, rfl⟩
      have := hdegX_self 2 r (right_ne_zero_of_mul hu)
      dsimp [X2] at hdeg; omega
  | succ N ih =>
    intro u hu hdeg
    by_cases h0 : X0 K ∣ u
    · obtain ⟨r, rfl⟩ := h0
      have hr : r ≠ 0 := right_ne_zero_of_mul hu
      have hd0 := hdegX_self 0 r hr
      have hd1 := hdegX_ne 0 1 (by decide) r hr
      have hd2 := hdegX_ne 0 2 (by decide) r hr
      dsimp [X0] at hdeg
      obtain ⟨a, b, c, u₁, hru, ha, hb, hc⟩ := ih r hr (by omega)
      refine ⟨a + 1, b, c, u₁, ?_, ha, hb, hc⟩
      rw [hru]; ring
    · by_cases h1 : X1 K ∣ u
      · obtain ⟨r, rfl⟩ := h1
        have hr : r ≠ 0 := right_ne_zero_of_mul hu
        have hd0 := hdegX_ne 1 0 (by decide) r hr
        have hd1 := hdegX_self 1 r hr
        have hd2 := hdegX_ne 1 2 (by decide) r hr
        dsimp [X1] at hdeg
        obtain ⟨a, b, c, u₁, hru, ha, hb, hc⟩ := ih r hr (by omega)
        refine ⟨a, b + 1, c, u₁, ?_, ha, hb, hc⟩
        rw [hru]; ring
      · by_cases h2 : X2 K ∣ u
        · obtain ⟨r, rfl⟩ := h2
          have hr : r ≠ 0 := right_ne_zero_of_mul hu
          have hd0 := hdegX_ne 2 0 (by decide) r hr
          have hd1 := hdegX_ne 2 1 (by decide) r hr
          have hd2 := hdegX_self 2 r hr
          dsimp [X2] at hdeg
          obtain ⟨a, b, c, u₁, hru, ha, hb, hc⟩ := ih r hr (by omega)
          refine ⟨a, b, c + 1, u₁, ?_, ha, hb, hc⟩
          rw [hru]; ring
        · exact ⟨0, 0, 0, u, by simp, h0, h1, h2⟩

lemma isUnit_embedL_X (i : Fin 3) : IsUnit (embedL K (MvPolynomial.X i)) := by
  refine ⟨⟨embedL K (MvPolynomial.X i),
    AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) (1 : K), ?_, ?_⟩, rfl⟩
  · rw [embedL_X, AddMonoidAlgebra.single_mul_single, one_mul]
    have h0 : ((Pi.single i (1 : ℤ) + Pi.single i (-1 : ℤ)) : Lat) = 0 := by
      ext j; by_cases h : j = i <;> simp [h]
    rw [h0, single_zero_one_laurent]
  · rw [embedL_X, AddMonoidAlgebra.single_mul_single, one_mul]
    have h0 : ((Pi.single i (-1 : ℤ) + Pi.single i (1 : ℤ)) : Lat) = 0 := by
      ext j; by_cases h : j = i <;> simp [h]
    rw [h0, single_zero_one_laurent]

lemma isUnit_of_dvd_of_isRelPrime {P Q : Poly3 K} (hPQ : IsRelPrime P Q)
    {u : Laurent K} (huP : u ∣ embedL K P) (huQ : u ∣ embedL K Q) : IsUnit u := by
  obtain ⟨n, u₀, hu₀⟩ := exists_mul_xyz_pow_mem_embedL K u
  have hu_ne : u ≠ 0 := by
    rintro rfl
    have hP0 : P = 0 := embedL_injective K (by simpa using zero_dvd_iff.mp huP)
    have hQ0 : Q = 0 := embedL_injective K (by simpa using zero_dvd_iff.mp huQ)
    rw [hP0, hQ0] at hPQ
    exact not_isUnit_zero (hPQ (dvd_refl 0) (dvd_refl 0))
  have hu₀_ne : u₀ ≠ 0 := by
    intro h
    rw [h, map_zero] at hu₀
    have hunit : IsUnit (embedL K ((X0 K * X1 K * X2 K) ^ n)) := by
      rw [map_pow]; exact (isUnit_embedL_xyz K).pow n
    exact hu_ne (hunit.mul_left_eq_zero.mp hu₀)
  obtain ⟨a, b, c, u₁, rfl, h0, h1, h2⟩ := exists_eq_mul_xyz_pow K u₀ hu₀_ne
  have hunit_mon : IsUnit (embedL K (X0 K ^ a * X1 K ^ b * X2 K ^ c)) := by
    simp only [map_mul, map_pow]
    exact (((isUnit_embedL_X K 0).pow a).mul ((isUnit_embedL_X K 1).pow b)).mul
      ((isUnit_embedL_X K 2).pow c)
  have hunit_n : IsUnit (embedL K ((X0 K * X1 K * X2 K) ^ n)) := by
    rw [map_pow]; exact (isUnit_embedL_xyz K).pow n
  have hdvd : ∀ R : Poly3 K, u ∣ embedL K R → u₁ ∣ R := by
    intro R ⟨v, hv⟩
    obtain ⟨m, v₀, hv₀⟩ := exists_mul_xyz_pow_mem_embedL K v
    have heq : embedL K ((X0 K ^ a * X1 K ^ b * X2 K ^ c * u₁) * v₀) =
        embedL K (R * (X0 K * X1 K * X2 K) ^ (n + m)) := by
      rw [map_mul, ← hu₀, ← hv₀, map_mul, hv, pow_add, map_mul]
      ring
    have heqP : u₁ * ((X0 K ^ a * X1 K ^ b * X2 K ^ c) * v₀) =
        (X0 K * X1 K * X2 K) ^ (n + m) * R := by
      have := embedL_injective K heq
      linear_combination this
    have hdvd_mul : u₁ ∣ (X0 K * X1 K * X2 K) ^ (n + m) * R := ⟨_, heqP.symm⟩
    exact (isRelPrime_xyz_pow K h0 h1 h2 (n + m)).dvd_of_dvd_mul_left hdvd_mul
  have hu₁_unit : IsUnit u₁ := hPQ (hdvd P huP) (hdvd Q huQ)
  have hprod_unit : IsUnit (u * embedL K ((X0 K * X1 K * X2 K) ^ n)) := by
    rw [hu₀, map_mul]
    exact hunit_mon.mul (hu₁_unit.map (embedL K))
  exact isUnit_of_mul_isUnit_left hprod_unit

lemma isUnit_of_isUnit_embedL {d : Poly3 K} (hd : IsUnit (embedL K d))
    (h0 : ¬ X0 K ∣ d) (h1 : ¬ X1 K ∣ d) (h2 : ¬ X2 K ∣ d) : IsUnit d := by
  obtain ⟨v, hv⟩ := hd.exists_right_inv
  obtain ⟨m, v₀, hv₀⟩ := exists_mul_xyz_pow_mem_embedL K v
  have heq : embedL K (d * v₀) = embedL K ((X0 K * X1 K * X2 K) ^ m) := by
    rw [map_mul, ← hv₀, ← mul_assoc, hv, one_mul]
  have hdvd : d ∣ (X0 K * X1 K * X2 K) ^ m := ⟨v₀, (embedL_injective K heq).symm⟩
  have h1dvd : d ∣ 1 := by
    have hr := isRelPrime_xyz_pow K h0 h1 h2 m
    exact hr.dvd_of_dvd_mul_left (by simpa using hdvd)
  exact isUnit_of_dvd_one h1dvd

-- Lexicographic order trick for clearing denominators in Laurent K
lemma support_nonneg_of_mul_support_nonneg {F G : Laurent K}
    (hG0 : G.coeff 0 ≠ 0) (hGnn : ∀ l ∈ G.coeff.support, ∀ j : Fin 3, 0 ≤ l j)
    (hFGnn : ∀ n ∈ (F * G).coeff.support, ∀ j : Fin 3, 0 ≤ n j) :
    ∀ k ∈ F.coeff.support, ∀ j : Fin 3, 0 ≤ k j := by
  intro k hk j
  let key : Lat → ℤ ×ₗ ℤ ×ₗ ℤ := fun m => toLex (m j, toLex (m (j + 1), m (j + 2)))
  have key_inj : Function.Injective key := by
    intro a b hab
    have h1 : a j = b j := congr_arg (fun x => (ofLex x).1) hab
    have h2 : a (j + 1) = b (j + 1) := congr_arg (fun x => (ofLex (ofLex x).2).1) hab
    have h3 : a (j + 2) = b (j + 2) := congr_arg (fun x => (ofLex (ofLex x).2).2) hab
    ext i
    fin_cases j <;> fin_cases i <;> assumption
  have key_add_lt : ∀ {a₁ a₂ b₁ b₂ : Lat},
      key a₁ ≤ key a₂ → key b₁ ≤ key b₂ → (key a₁ < key a₂ ∨ key b₁ < key b₂) →
      key (a₁ + b₁) < key (a₂ + b₂) := by
    intro a₁ a₂ b₁ b₂ ha hb hor
    simp only [key, Prod.Lex.le_iff, Prod.Lex.lt_iff, ofLex_toLex, Pi.add_apply] at ha hb hor ⊢
    rcases hor with hlt | hlt <;> omega
  have hFne : F.coeff.support.Nonempty := ⟨k, hk⟩
  have hGne : G.coeff.support.Nonempty := ⟨0, Finsupp.mem_support_iff.mpr hG0⟩
  obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := Finset.exists_min_image F.coeff.support key hFne
  obtain ⟨l₀, hl₀_mem, hl₀_min⟩ := Finset.exists_min_image G.coeff.support key hGne
  have hl₀_j : l₀ j = 0 := by
    have hle1 : 0 ≤ l₀ j := hGnn l₀ hl₀_mem j
    have hle2 : key l₀ ≤ key 0 := hl₀_min 0 (Finsupp.mem_support_iff.mpr hG0)
    have hle3 : l₀ j ≤ (0 : Lat) j := by
      simp only [key, Prod.Lex.le_iff, ofLex_toLex] at hle2
      rcases hle2 with h | ⟨h, _⟩ <;> omega
    simp only [Pi.zero_apply] at hle3
    omega
  have hcoeff : (F * G).coeff (k₀ + l₀) = F.coeff k₀ * G.coeff l₀ := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    have hsum1 : ∀ a ∈ F.coeff.support,
        F.coeff a * G.coeff (-a + (k₀ + l₀)) =
        if a = k₀ then F.coeff k₀ * G.coeff l₀ else 0 := by
      intro a ha
      by_cases hak : a = k₀
      · subst hak
        simp
      · simp only [hak, ↓reduceIte]
        by_cases hb : -a + (k₀ + l₀) ∈ G.coeff.support
        · exfalso
          have hka : key k₀ < key a :=
            lt_of_le_of_ne (hk₀_min a ha) (fun h => hak (key_inj h).symm)
          have hlb : key l₀ ≤ key (-a + (k₀ + l₀)) := hl₀_min _ hb
          have hlt := key_add_lt (le_of_lt hka) hlb (Or.inl hka)
          have heq : a + (-a + (k₀ + l₀)) = k₀ + l₀ := by abel
          rw [heq] at hlt
          exact lt_irrefl _ hlt
        · rw [Finsupp.notMem_support_iff.mp hb, mul_zero]
    rw [Finset.sum_congr rfl hsum1, Finset.sum_ite_eq']
    simp [hk₀_mem]
  have hFG_ne : (F * G).coeff (k₀ + l₀) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hk₀_mem) (Finsupp.mem_support_iff.mp hl₀_mem)
  have hkl_nn : 0 ≤ (k₀ + l₀) j := hFGnn (k₀ + l₀) (Finsupp.mem_support_iff.mpr hFG_ne) j
  have hk₀_nn : 0 ≤ k₀ j := by
    simp only [Pi.add_apply, hl₀_j, add_zero] at hkl_nn
    exact hkl_nn
  have hle : key k₀ ≤ key k := hk₀_min k hk
  have hk₀_le : k₀ j ≤ k j := by
    simp only [key, Prod.Lex.le_iff, ofLex_toLex] at hle
    rcases hle with h | ⟨h, _⟩ <;> omega
  omega

-- Generic chart lemma for any lattice automorphism e : Lat ≃+ Lat
lemma chart_lemma (e : Lat ≃+ Lat)
    {P Q A B : Poly3 K} (hQ : Q ≠ 0) (hPQ : IsRelPrime P Q) (hB : ev0 K B ≠ 0)
    (heq : embedL K P * (AddMonoidAlgebra.domCongr K K e.symm (embedL K B)) =
           embedL K Q * (AddMonoidAlgebra.domCongr K K e.symm (embedL K A))) :
    let hQ_supp : (embedL K Q).coeff.support.Nonempty := by
      refine Finsupp.support_nonempty_iff.mpr ?_
      intro h0
      exact hQ (embedL_injective K (by simpa [AddMonoidAlgebra.coeff_eq_zero] using h0))
    let h : Lat := fun i => (embedL K Q).coeff.support.inf' hQ_supp (fun m => e m i)
    let m_e : Lat := e.symm h
    (embedL K Q).coeff m_e ≠ 0 ∧ ev0 K A / ev0 K B = (embedL K P).coeff m_e / (embedL K Q).coeff m_e := by
  intro hQ_supp h m_e
  let Φ : Laurent K ≃ₐ[K] Laurent K := AddMonoidAlgebra.domCongr K K e
  have hΦeq : Φ (embedL K P) * embedL K B = Φ (embedL K Q) * embedL K A := by
    have := congr_arg Φ heq
    simp only [map_mul, Φ, domCongr_comp_symm] at this
    exact this
  let s : Laurent K := AddMonoidAlgebra.single (-h) (1 : K)
  have hs_unit : IsUnit s := by
    refine ⟨⟨s, AddMonoidAlgebra.single h (1 : K), ?_, ?_⟩, rfl⟩
    · simp [s, AddMonoidAlgebra.single_mul_single, single_zero_one_laurent]
    · simp [s, AddMonoidAlgebra.single_mul_single, single_zero_one_laurent]
  -- Step 1: s * Φ (embedL K Q) is supported on nonneg vectors, so equals embedL K Q_c
  have hQ_supp_nn : ∀ k ∈ (s * Φ (embedL K Q)).coeff.support, ∀ i, 0 ≤ k i := by
    intro k hk i
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
      AddMonoidAlgebra.coeff_domCongr, neg_neg] at hk
    have hmem : e.symm (h + k) ∈ (embedL K Q).coeff.support := Finsupp.mem_support_iff.mpr hk
    have hle : h i ≤ e (e.symm (h + k)) i := Finset.inf'_le (fun m => e m i) hmem
    simp only [AddEquiv.apply_symm_apply, Pi.add_apply] at hle
    omega
  obtain ⟨Q_c, hQ_c⟩ := exists_embedL_of_support_nonneg K (s * Φ (embedL K Q)) hQ_supp_nn
  have hQ_c_not_dvd : ∀ i : Fin 3, ¬ MvPolynomial.X i ∣ Q_c := by
    intro i ⟨r, hr⟩
    obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.exists_mem_eq_inf' hQ_supp (fun m => e m i)
    let k₀ : Lat := e m₀ - h
    have hk₀_i : k₀ i = 0 := by
      simp only [k₀, Pi.sub_apply, h]
      omega
    have hk₀_ne : (embedL K Q_c).coeff k₀ ≠ 0 := by
      rw [hQ_c, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
        AddMonoidAlgebra.coeff_domCongr, neg_neg]
      have : h + k₀ = e m₀ := add_sub_cancel h (e m₀)
      rw [this, e.symm_apply_apply]
      exact Finsupp.mem_support_iff.mp hm₀_mem
    have hk₀_zero : (embedL K Q_c).coeff k₀ = 0 := by
      rw [hr, map_mul, embedL_X, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, embedL_apply]
      let k₁ : Lat := -Pi.single i (1 : ℤ) + k₀
      have hneg : ¬ ∀ j : Fin 3, 0 ≤ k₁ j := by
        intro hall
        have hi := hall i
        simp only [k₁, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same, hk₀_i] at hi
        omega
      exact if_neg hneg
    exact hk₀_ne hk₀_zero
  -- Step 2: Shift Φ (embedL K P) into Poly3 K
  let N : ℕ := max
    ((Φ (embedL K P)).coeff.support.sup fun k => Finset.univ.sup fun i => (-k i).toNat)
    (Finset.univ.sup fun i => (-h i).toNat)
  let shiftN : Laurent K := AddMonoidAlgebra.single (fun _ => (N : ℤ)) (1 : K)
  have hshiftN_unit : IsUnit shiftN := by
    refine ⟨⟨shiftN, AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (1 : K), ?_, ?_⟩, rfl⟩
    · simp only [shiftN, AddMonoidAlgebra.single_mul_single, one_mul]
      have : (fun _ : Fin 3 => (N : ℤ)) + (fun _ : Fin 3 => -(N : ℤ)) = 0 := by ext; simp
      rw [this, single_zero_one_laurent]
    · simp only [shiftN, AddMonoidAlgebra.single_mul_single, one_mul]
      have : (fun _ : Fin 3 => -(N : ℤ)) + (fun _ : Fin 3 => (N : ℤ)) = 0 := by ext; simp
      rw [this, single_zero_one_laurent]
  have hP_supp_nn : ∀ k ∈ (shiftN * Φ (embedL K P)).coeff.support, ∀ i, 0 ≤ k i := by
    intro k hk i
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at hk
    let k' : Lat := -(fun _ => (N : ℤ)) + k
    have hmem : k' ∈ (Φ (embedL K P)).coeff.support := Finsupp.mem_support_iff.mpr hk
    have hle1 : (-k' i).toNat ≤ N := by
      calc (-k' i).toNat
          ≤ Finset.univ.sup (fun j => (-k' j).toNat) :=
            Finset.le_sup (f := fun j => (-k' j).toNat) (Finset.mem_univ i)
        _ ≤ (Φ (embedL K P)).coeff.support.sup (fun m => Finset.univ.sup fun j => (-m j).toNat) :=
            Finset.le_sup (f := fun m : Lat => Finset.univ.sup fun j => (-m j).toNat) hmem
        _ ≤ N := le_max_left _ _
    simp only [k', Pi.add_apply, Pi.neg_apply] at hle1
    omega
  obtain ⟨P', hP'⟩ := exists_embedL_of_support_nonneg K (shiftN * Φ (embedL K P)) hP_supp_nn
  have hM_nn : ∀ i : Fin 3, 0 ≤ (N : ℤ) + h i := by
    intro i
    have hle : (-h i).toNat ≤ N :=
      le_trans (Finset.le_sup (f := fun j => (-h j).toNat) (Finset.mem_univ i)) (le_max_right _ _)
    omega
  let M_poly : Poly3 K := MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm fun i => ((N : ℤ) + h i).toNat) (1 : K)
  have hM_eq : embedL K M_poly = AddMonoidAlgebra.single ((fun _ => (N : ℤ)) + h) (1 : K) := by
    rw [embedL_monomial]
    congr 1
    ext i
    simp [Int.toNat_of_nonneg (hM_nn i)]
  have hP'_mul : P' * B = Q_c * (M_poly * A) := by
    apply embedL_injective K
    simp only [map_mul, hP', hQ_c, hM_eq]
    have hmul_s : s * AddMonoidAlgebra.single ((fun _ => (N : ℤ)) + h) (1 : K) = shiftN := by
      simp only [s, shiftN, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1; ext i; simp
    calc shiftN * Φ (embedL K P) * embedL K B
        = shiftN * (Φ (embedL K P) * embedL K B) := by ring
      _ = shiftN * (Φ (embedL K Q) * embedL K A) := by rw [hΦeq]
      _ = (s * AddMonoidAlgebra.single ((fun _ => (N : ℤ)) + h) (1 : K)) *
            (Φ (embedL K Q) * embedL K A) := by rw [hmul_s]
      _ = s * Φ (embedL K Q) * (AddMonoidAlgebra.single ((fun _ => (N : ℤ)) + h) (1 : K) *
            embedL K A) := by ring
  -- Step 3: Prove IsRelPrime Q_c P'
  have hRel : IsRelPrime Q_c P' := by
    intro d hdQ hdP
    have hd_nd : ∀ i : Fin 3, ¬ MvPolynomial.X i ∣ d := fun i hi =>
      hQ_c_not_dvd i (hi.trans hdQ)
    have hdu_Q : Φ.symm (embedL K d) ∣ embedL K Q := by
      have h1 : embedL K d ∣ s * Φ (embedL K Q) := hQ_c ▸ map_dvd (embedL K) hdQ
      have h2 : embedL K d ∣ Φ (embedL K Q) := by
        rcases h1 with ⟨r, hr⟩
        obtain ⟨s_inv, hs_inv⟩ := hs_unit.exists_left_inv
        refine ⟨s_inv * r, ?_⟩
        calc Φ (embedL K Q) = (s_inv * s) * Φ (embedL K Q) := by rw [hs_inv, one_mul]
          _ = s_inv * (s * Φ (embedL K Q)) := by ring
          _ = s_inv * (embedL K d * r) := by rw [hr]
          _ = embedL K d * (s_inv * r) := by ring
      have := map_dvd Φ.symm h2
      simpa using this
    have hdu_P : Φ.symm (embedL K d) ∣ embedL K P := by
      have h1 : embedL K d ∣ shiftN * Φ (embedL K P) := hP' ▸ map_dvd (embedL K) hdP
      have h2 : embedL K d ∣ Φ (embedL K P) := by
        rcases h1 with ⟨r, hr⟩
        obtain ⟨sh_inv, hsh_inv⟩ := hshiftN_unit.exists_left_inv
        refine ⟨sh_inv * r, ?_⟩
        calc Φ (embedL K P) = (sh_inv * shiftN) * Φ (embedL K P) := by rw [hsh_inv, one_mul]
          _ = sh_inv * (shiftN * Φ (embedL K P)) := by ring
          _ = sh_inv * (embedL K d * r) := by rw [hr]
          _ = embedL K d * (sh_inv * r) := by ring
      have := map_dvd Φ.symm h2
      simpa using this
    have hu_unit : IsUnit (Φ.symm (embedL K d)) :=
      isUnit_of_dvd_of_isRelPrime K hPQ hdu_P hdu_Q
    have hd_unit_L : IsUnit (embedL K d) := by
      have := hu_unit.map Φ
      simpa using this
    exact isUnit_of_isUnit_embedL K hd_unit_L (hd_nd 0) (hd_nd 1) (hd_nd 2)
  -- Step 4: Q_c ∣ B
  have hQ_c_dvd_B : Q_c ∣ B := hRel.dvd_of_dvd_mul_left ⟨M_poly * A, hP'_mul⟩
  obtain ⟨C, hBC⟩ := hQ_c_dvd_B
  have hQ_c_ev0 : ev0 K Q_c ≠ 0 := by
    intro h0
    apply hB
    rw [hBC, map_mul, h0, zero_mul]
  have hC_ev0 : ev0 K C ≠ 0 := by
    intro h0
    apply hB
    rw [hBC, map_mul, h0, mul_zero]
  have hQ_c_ne : embedL K Q_c ≠ 0 := by
    intro h0
    apply hQ_c_ev0
    rw [embedL_ev0, h0]; rfl
  -- Step 5: (s * Φ (embedL K P)) * embedL K C = embedL K A
  have hPC_eq : (s * Φ (embedL K P)) * embedL K C = embedL K A := by
    have h1 : embedL K Q_c * ((s * Φ (embedL K P)) * embedL K C) = embedL K Q_c * embedL K A := by
      calc embedL K Q_c * ((s * Φ (embedL K P)) * embedL K C)
          = s * (Φ (embedL K P) * (embedL K Q_c * embedL K C)) := by ring
        _ = s * (Φ (embedL K P) * embedL K B) := by rw [← map_mul, ← hBC]
        _ = s * (Φ (embedL K Q) * embedL K A) := by rw [hΦeq]
        _ = (s * Φ (embedL K Q)) * embedL K A := by ring
        _ = embedL K Q_c * embedL K A := by rw [hQ_c]
    exact mul_left_cancel₀ hQ_c_ne h1
  -- Step 6: s * Φ (embedL K P) is supported on nonneg vectors -> P_c : Poly3 K
  have hPc_supp_nn : ∀ k ∈ (s * Φ (embedL K P)).coeff.support, ∀ i, 0 ≤ k i := by
    refine support_nonneg_of_mul_support_nonneg K (G := embedL K C) ?_ ?_ ?_
    · rw [← embedL_ev0]; exact hC_ev0
    · intro l hl j
      by_contra hlt
      push_neg at hlt
      have h0 : (embedL K C).coeff l = 0 := by
        rw [embedL_apply]
        have : ¬ ∀ i : Fin 3, 0 ≤ l i := fun hall => not_le.mpr hlt (hall j)
        simp [this]
      exact Finsupp.mem_support_iff.mp hl h0
    · intro n hn j
      rw [hPC_eq] at hn
      by_contra hlt
      push_neg at hlt
      have h0 : (embedL K A).coeff n = 0 := by
        rw [embedL_apply]
        have : ¬ ∀ i : Fin 3, 0 ≤ n i := fun hall => not_le.mpr hlt (hall j)
        simp [this]
      exact Finsupp.mem_support_iff.mp hn h0
  obtain ⟨P_c, hP_c⟩ := exists_embedL_of_support_nonneg K (s * Φ (embedL K P)) hPc_supp_nn
  have hAC : P_c * C = A := embedL_injective K (by rw [map_mul, hP_c, hPC_eq])
  -- Step 7: Compute ev0 Q_c = (embedL Q).coeff m_e and ev0 P_c = (embedL P).coeff m_e
  have hev_Q : ev0 K Q_c = (embedL K Q).coeff m_e := by
    rw [embedL_ev0, hQ_c, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
      AddMonoidAlgebra.coeff_domCongr]
    simp [m_e]
  have hev_P : ev0 K P_c = (embedL K P).coeff m_e := by
    rw [embedL_ev0, hP_c, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
      AddMonoidAlgebra.coeff_domCongr]
    simp [m_e]
  refine ⟨hev_Q ▸ hQ_c_ev0, ?_⟩
  rw [← hev_P, ← hev_Q, ← hAC, hBC, map_mul, map_mul]
  exact mul_div_mul_right (ev0 K P_c) (ev0 K Q_c) hC_ev0

-- Explicit lattice automorphisms for R1, R4, R5, R6
-- R1: rays v1=(1,0,0), v2=(0,1,0), w1=(2,1,1); dual: (1,0,-2), (0,1,-1), (0,0,1)
def eR1 : Lat ≃+ Lat where
  toFun m := ![m 0, m 1, 2 * m 0 + m 1 + m 2]
  invFun k := ![k 0, k 1, -2 * k 0 - k 1 + k 2]
  left_inv m := by ext i; fin_cases i <;> simp <;> ring
  right_inv k := by ext i; fin_cases i <;> simp <;> ring
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring

-- R4: rays v3=(0,0,1), w3=(1,1,2), w2=(1,2,1); dual: (-3,1,1), (2,-1,0), (-1,1,0)
def eR4 : Lat ≃+ Lat where
  toFun m := ![m 2, m 0 + m 1 + 2 * m 2, m 0 + 2 * m 1 + m 2]
  invFun k := ![-3 * k 0 + 2 * k 1 - k 2, k 0 - k 1 + k 2, k 0]
  left_inv m := by ext i; fin_cases i <;> simp <;> ring
  right_inv k := by ext i; fin_cases i <;> simp <;> ring
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring

-- R5: rays v3=(0,0,1), v1=(1,0,0), w3=(1,1,2); dual: (0,-2,1), (1,-1,0), (0,1,0)
def eR5 : Lat ≃+ Lat where
  toFun m := ![m 2, m 0, m 0 + m 1 + 2 * m 2]
  invFun k := ![k 1, -2 * k 0 - k 1 + k 2, k 0]
  left_inv m := by ext i; fin_cases i <;> simp <;> ring
  right_inv k := by ext i; fin_cases i <;> simp <;> ring
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring

-- R6: rays v1=(1,0,0), w1=(2,1,1), w3=(1,1,2); dual: (1,-3,1), (0,2,-1), (0,-1,1)
def eR6 : Lat ≃+ Lat where
  toFun m := ![m 0, 2 * m 0 + m 1 + m 2, m 0 + m 1 + 2 * m 2]
  invFun k := ![k 0, -3 * k 0 + 2 * k 1 - k 2, k 0 - k 1 + k 2]
  left_inv m := by ext i; fin_cases i <;> simp <;> ring
  right_inv k := by ext i; fin_cases i <;> simp <;> ring
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring

-- Homogenization/clearing denominators for chart substitutions:
-- Type A (R1, R4): A = t/(t-1), B = u/(t-1)^3, C = s*(t-1)^2
-- For R1: (u, t, s) = (X0, X1, X2). For R4: (U, S, T) = (X0, X1, X2) so t = X2, u = X0, s = X1!
-- Let's make a single helper for evaluating a Poly3 at (r0 / d, r1 / d^3, r2 * d^2) cleared by d^(3*N)!
lemma clear_denom_eval (p : Poly3 K) (u t s : Poly3 K) (c : Poly3 K) (N : ℕ)
    (hN : p.totalDegree ≤ N) :
    ∃ q : Poly3 K,
      ∀ {R : Type u} [CommRing R] (φ : Poly3 K →+* R) (c_inv : R),
        φ c * c_inv = 1 →
        φ q = φ c ^ (3 * N) *
          MvPolynomial.eval₂ (φ.comp MvPolynomial.C)
            ![φ t * c_inv, φ u * c_inv ^ 3, φ s * φ c ^ 2] p := by
  let q : Poly3 K := ∑ d ∈ p.support,
    MvPolynomial.C (p.coeff d) *
      (t ^ d 0 * u ^ d 1 * s ^ d 2 * c ^ (3 * N - d 0 - 3 * d 1 + 2 * d 2))
  refine ⟨q, fun {R} _ φ c_inv hc => ?_⟩
  have hterm : ∀ d ∈ p.support,
      φ (MvPolynomial.C (p.coeff d) *
          (t ^ d 0 * u ^ d 1 * s ^ d 2 * c ^ (3 * N - d 0 - 3 * d 1 + 2 * d 2))) =
      φ c ^ (3 * N) *
        (φ (MvPolynomial.C (p.coeff d)) *
          ((φ t * c_inv) ^ d 0 * (φ u * c_inv ^ 3) ^ d 1 * (φ s * φ c ^ 2) ^ d 2)) := by
    intro d hd
    have hdeg : d 0 + d 1 + d 2 ≤ N := by
      have h1 : d.sum (fun _ k => k) ≤ p.totalDegree := MvPolynomial.le_totalDegree hd
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
      omega
    have hexp : d 0 + 3 * d 1 ≤ 3 * N := by omega
    have hsub : 3 * N - d 0 - 3 * d 1 + 2 * d 2 + (d 0 + 3 * d 1) = 3 * N + 2 * d 2 := by omega
    simp only [map_mul, map_pow, mul_pow]
    calc φ (MvPolynomial.C (p.coeff d)) *
          (φ t ^ d 0 * φ u ^ d 1 * φ s ^ d 2 * φ c ^ (3 * N - d 0 - 3 * d 1 + 2 * d 2))
        = φ (MvPolynomial.C (p.coeff d)) *
          (φ t ^ d 0 * φ u ^ d 1 * φ s ^ d 2 * φ c ^ (3 * N - d 0 - 3 * d 1 + 2 * d 2)) *
          (φ c * c_inv) ^ (d 0 + 3 * d 1) := by rw [hc, one_pow, mul_one]
      _ = φ (MvPolynomial.C (p.coeff d)) *
          (φ t ^ d 0 * φ u ^ d 1 * φ s ^ d 2 *
            φ c ^ (3 * N - d 0 - 3 * d 1 + 2 * d 2 + (d 0 + 3 * d 1)) *
            c_inv ^ (d 0 + 3 * d 1)) := by rw [mul_pow, pow_add]; ring
      _ = φ (MvPolynomial.C (p.coeff d)) *
          (φ t ^ d 0 * φ u ^ d 1 * φ s ^ d 2 *
            φ c ^ (3 * N + 2 * d 2) * c_inv ^ (d 0 + 3 * d 1)) := by rw [hsub]
      _ = φ c ^ (3 * N) *
          (φ (MvPolynomial.C (p.coeff d)) *
            (φ t ^ d 0 * c_inv ^ d 0 * (φ u ^ d 1 * (c_inv ^ 3) ^ d 1) *
              (φ s ^ d 2 * (φ c ^ 2) ^ d 2))) := by
        rw [pow_add, pow_add, ← pow_mul, ← pow_mul]; ring
  rw [map_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rw [MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  try rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [RingHom.comp_apply, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  try ring

section FieldIds

variable {F : Type*} [Field F] {x y z : F}

private lemma fid_d1 (hyz : y - z ≠ 0) (hz : z ≠ 0) :
    y / (y - z) - x * z / (y - z) ^ 3 * ((y - z) ^ 2 / z) = -(x - y) / (y - z) := by
  field_simp; try ring

private lemma fid_psi0 (hyz : y - z ≠ 0) (hxy : x - y ≠ 0) :
    y / (y - z) * (-(x - y) / (y - z))⁻¹ = -y / (x - y) := by
  field_simp

private lemma fid_psi1 (hyz : y - z ≠ 0) (hxy : x - y ≠ 0) (hz : z ≠ 0) :
    y / (y - z) * ((y - z) ^ 2 / z)⁻¹ * (-(x - y) / (y - z))⁻¹ ^ 3 = -y * z / (x - y) ^ 3 := by
  field_simp

private lemma fid_psi2 (hyz : y - z ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (y - z) ^ 2 / z * (y / (y - z) - 1) * (-(x - y) / (y - z)) ^ 2 * (y / (y - z))⁻¹ =
      (x - y) ^ 2 / y := by
  field_simp; try ring

private lemma fid_R1_0 (hz : z ≠ 0) (hyz : y - z ≠ 0) :
    y / z * (y / z - 1)⁻¹ = y / (y - z) := by
  have h : y / z - 1 ≠ 0 := by rw [div_sub_one hz]; exact div_ne_zero hyz hz
  field_simp

private lemma fid_R1_1 (hz : z ≠ 0) (hyz : y - z ≠ 0) :
    x / z ^ 2 * (y / z - 1)⁻¹ ^ 3 = x * z / (y - z) ^ 3 := by
  have h : y / z - 1 ≠ 0 := by rw [div_sub_one hz]; exact div_ne_zero hyz hz
  field_simp

private lemma fid_R1_2 (hz : z ≠ 0) :
    z * (y / z - 1) ^ 2 = (y - z) ^ 2 / z := by
  field_simp

private lemma fid_R6_0 (hy : y ≠ 0) (hyz : y - z ≠ 0) :
    (1 - z / y)⁻¹ = y / (y - z) := by
  have h : 1 - z / y ≠ 0 := by rw [one_sub_div hy]; exact div_ne_zero hyz hy
  field_simp

private lemma fid_R6_1 (hy : y ≠ 0) (hyz : y - z ≠ 0) :
    x * z / y ^ 3 * (1 - z / y)⁻¹ ^ 3 = x * z / (y - z) ^ 3 := by
  have h : 1 - z / y ≠ 0 := by rw [one_sub_div hy]; exact div_ne_zero hyz hy
  field_simp

private lemma fid_R6_2 (hy : y ≠ 0) (hz : z ≠ 0) :
    y ^ 2 / z * (1 - z / y) ^ 2 = (y - z) ^ 2 / z := by
  field_simp

private lemma fid_R4_0 (hx : x ≠ 0) (hxy : x - y ≠ 0) :
    y / x * (y / x - 1)⁻¹ = -y / (x - y) := by
  have hyx : y - x ≠ 0 := fun h0 => hxy (by linear_combination -h0)
  have h : y / x - 1 ≠ 0 := by rw [div_sub_one hx]; exact div_ne_zero hyx hx
  rw [div_sub_one hx]; field_simp; ring

private lemma fid_R4_1 (hx : x ≠ 0) (hxy : x - y ≠ 0) :
    y * z / x ^ 3 * (y / x - 1)⁻¹ ^ 3 = -y * z / (x - y) ^ 3 := by
  have hyx : y - x ≠ 0 := fun h0 => hxy (by linear_combination -h0)
  have h : y / x - 1 ≠ 0 := by rw [div_sub_one hx]; exact div_ne_zero hyx hx
  rw [div_sub_one hx]; field_simp; ring

private lemma fid_R4_2 (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^ 2 / y * (y / x - 1) ^ 2 = (x - y) ^ 2 / y := by
  field_simp; ring

private lemma fid_R5_0 (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    (1 - x / y)⁻¹ = -y / (x - y) := by
  have hyx : y - x ≠ 0 := fun h0 => hxy (by linear_combination -h0)
  rw [one_sub_div hy]; field_simp; ring

private lemma fid_R5_1 (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    z / y ^ 2 * (1 - x / y)⁻¹ ^ 3 = -y * z / (x - y) ^ 3 := by
  have hyx : y - x ≠ 0 := fun h0 => hxy (by linear_combination -h0)
  rw [one_sub_div hy]; field_simp; ring

private lemma fid_R5_2 (hy : y ≠ 0) :
    y * (1 - x / y) ^ 2 = (x - y) ^ 2 / y := by
  field_simp; ring

end FieldIds

abbrev FL := FractionRing (Laurent K)
def toFL : Laurent K →+* FL K := algebraMap (Laurent K) (FL K)

lemma toFL_inj : Function.Injective (toFL K) := IsFractionRing.injective (Laurent K) (FL K)

def xF : FL K := toFL K (embedL K (X0 K))
def yF : FL K := toFL K (embedL K (X1 K))
def zF : FL K := toFL K (embedL K (X2 K))

lemma hxF : xF K ≠ 0 := fun h =>
  MvPolynomial.X_ne_zero 0 (embedL_injective K (toFL_inj K (h.trans (map_zero _).symm)))
lemma hyF : yF K ≠ 0 := fun h =>
  MvPolynomial.X_ne_zero 1 (embedL_injective K (toFL_inj K (h.trans (map_zero _).symm)))
lemma hzF : zF K ≠ 0 := fun h =>
  MvPolynomial.X_ne_zero 2 (embedL_injective K (toFL_inj K (h.trans (map_zero _).symm)))

lemma hyzF : yF K - zF K ≠ 0 := by
  intro h
  have h0 : X1 K - X2 K = 0 := embedL_injective K (toFL_inj K (by
    rw [map_sub, map_sub, map_zero, map_zero]; exact h))
  have h1 := congr_arg (MvPolynomial.aeval ![0, (1 : K), 0]) h0
  simp at h1

lemma hxyF : xF K - yF K ≠ 0 := by
  intro h
  have h0 : X0 K - X1 K = 0 := embedL_injective K (toFL_inj K (by
    rw [map_sub, map_sub, map_zero, map_zero]; exact h))
  have h1 := congr_arg (MvPolynomial.aeval ![(1 : K), 0, 0]) h0
  simp at h1

def A1F : FL K := yF K / (yF K - zF K)
def B1F : FL K := xF K * zF K / (yF K - zF K) ^ 3
def C1F : FL K := (yF K - zF K) ^ 2 / zF K
def A2F : FL K := -yF K / (xF K - yF K)
def B2F : FL K := -yF K * zF K / (xF K - yF K) ^ 3
def C2F : FL K := (xF K - yF K) ^ 2 / yF K

def evalW16 : Poly3 K →+* FL K :=
  MvPolynomial.eval₂Hom (((toFL K).comp (embedL K).toRingHom).comp MvPolynomial.C)
    ![A1F K, B1F K, C1F K]

def evalW45 : Poly3 K →+* FL K :=
  MvPolynomial.eval₂Hom (((toFL K).comp (embedL K).toRingHom).comp MvPolynomial.C)
    ![A2F K, B2F K, C2F K]

lemma lift_hrel {a₁ b₁ a₂ b₂ : Poly3 K}
    (hrel : algebraMap (Poly3 K) (B1Ring K) a₁ * psiPoly K b₂ =
            algebraMap (Poly3 K) (B1Ring K) b₁ * psiPoly K a₂) :
    evalW16 K a₁ * evalW45 K b₂ = evalW16 K b₁ * evalW45 K a₂ := by
  have hd1F : A1F K - B1F K * C1F K = -(xF K - yF K) / (yF K - zF K) :=
    fid_d1 (hyzF K) (hzF K)
  have hg1F : evalW16 K (g1Poly K) ≠ 0 := by
    have hval : evalW16 K (g1Poly K) = A1F K * C1F K * (A1F K - B1F K * C1F K) := by
      simp [evalW16, g1Poly]
    rw [hval, hd1F]
    simp only [A1F, C1F]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (hyF K) (hyzF K))
      (div_ne_zero (pow_ne_zero 2 (hyzF K)) (hzF K)))
      (div_ne_zero (neg_ne_zero.mpr (hxyF K)) (hyzF K))
  let liftW16 : B1Ring K →+* FL K :=
    IsLocalization.Away.lift (S := B1Ring K) (g1Poly K) (isUnit_iff_ne_zero.mpr hg1F)
  have hlift_poly : ∀ p : Poly3 K, liftW16 (algebraMap (Poly3 K) (B1Ring K) p) = evalW16 K p :=
    fun p => IsLocalization.Away.lift_eq (S := B1Ring K) (g1Poly K) (isUnit_iff_ne_zero.mpr hg1F) p
  have hlift_psi : ∀ p : Poly3 K, liftW16 (psiPoly K p) = evalW45 K p := by
    intro p
    have hK : ∀ r : K, liftW16 (algebraMap K (B1Ring K) r) =
        toFL K (embedL K (MvPolynomial.C r)) := by
      intro r
      change liftW16 (algebraMap (Poly3 K) (B1Ring K) (MvPolynomial.C r)) = _
      rw [hlift_poly]; simp [evalW16]
    have ha1L : liftW16 (a1B K) = A1F K := by rw [a1B, hlift_poly]; simp [evalW16]
    have hb1L : liftW16 (b1B K) = B1F K := by rw [b1B, hlift_poly]; simp [evalW16]
    have hc1L : liftW16 (c1B K) = C1F K := by rw [c1B, hlift_poly]; simp [evalW16]
    have hd1L : liftW16 (d1B K) = -(xF K - yF K) / (yF K - zF K) := by
      rw [d1B, map_sub, map_mul, ha1L, hb1L, hc1L, hd1F]
    have hinv_a1L : liftW16 (invA1B K) = (A1F K)⁻¹ := by
      have h1 : liftW16 (a1B K) * liftW16 (invA1B K) = 1 := by rw [← map_mul, a1B_mul_inv, map_one]
      rw [ha1L] at h1
      exact eq_inv_of_mul_eq_one_right h1
    have hinv_c1L : liftW16 (invC1B K) = (C1F K)⁻¹ := by
      have h1 : liftW16 (c1B K) * liftW16 (invC1B K) = 1 := by rw [← map_mul, c1B_mul_inv, map_one]
      rw [hc1L] at h1
      exact eq_inv_of_mul_eq_one_right h1
    have hinv_d1L : liftW16 (invD1B K) = (-(xF K - yF K) / (yF K - zF K))⁻¹ := by
      have h1 : liftW16 (d1B K) * liftW16 (invD1B K) = 1 := by rw [← map_mul, d1B_mul_inv, map_one]
      rw [hd1L] at h1
      exact eq_inv_of_mul_eq_one_right h1
    induction p using MvPolynomial.induction_on with
    | C r =>
      have : psiPoly K (MvPolynomial.C r) = algebraMap K (B1Ring K) r := (psiPoly K).commutes r
      rw [this, hK]; simp [evalW45]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      refine congr_arg (evalW45 K p * ·) ?_
      fin_cases i
      · simp only [Fin.zero_eta, psiPoly, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_mul,
          ha1L, hinv_d1L, evalW45, MvPolynomial.eval₂Hom_X']
        exact fid_psi0 (hyzF K) (hxyF K)
      · simp only [Fin.mk_one, psiPoly, MvPolynomial.aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_zero, map_mul, map_pow, ha1L, hinv_c1L, hinv_d1L, evalW45,
          MvPolynomial.eval₂Hom_X']
        exact fid_psi1 (hyzF K) (hxyF K) (hzF K)
      · simp only [Fin.reduceFinMk, psiPoly, MvPolynomial.aeval_X, Matrix.cons_val, map_mul,
          map_sub, map_one, map_pow, hc1L, ha1L, hd1L, hinv_a1L, evalW45, MvPolynomial.eval₂Hom_X']
        exact fid_psi2 (hyzF K) (hyF K) (hzF K)
  have := congr_arg liftW16 hrel
  simpa only [map_mul, hlift_poly, hlift_psi] using this

def ιChart (e : Lat ≃+ Lat) : Poly3 K →+* FL K :=
  (toFL K).comp ((AddMonoidAlgebra.domCongr K K e.symm).toRingHom.comp (embedL K).toRingHom)

lemma toFL_single (m : Lat) :
    toFL K (AddMonoidAlgebra.single m (1 : K)) = xF K ^ m 0 * yF K ^ m 1 * zF K ^ m 2 := by
  have hsplit : m = m 0 • (Pi.single 0 (1 : ℤ) : Lat) + m 1 • (Pi.single 1 (1 : ℤ) : Lat) +
      m 2 • (Pi.single 2 (1 : ℤ) : Lat) := by
    ext i; fin_cases i <;> simp
  have hpow_i : ∀ (i : Fin 3) (n : ℤ),
      toFL K (AddMonoidAlgebra.single (n • (Pi.single i (1 : ℤ) : Lat)) (1 : K)) =
        toFL K (embedL K (MvPolynomial.X i)) ^ n := by
    intro i n
    have h1 : ∀ k : ℕ, toFL K (AddMonoidAlgebra.single ((k : ℤ) • (Pi.single i (1 : ℤ) : Lat)) (1 : K)) =
        toFL K (embedL K (MvPolynomial.X i)) ^ k := by
      intro k
      rw [← map_pow, embedL_X, AddMonoidAlgebra.single_pow, one_pow, natCast_zsmul]
    cases n with
    | ofNat k => simpa using h1 k
    | negSucc k =>
      have hpos := h1 (k + 1)
      have hmul : AddMonoidAlgebra.single (Int.negSucc k • (Pi.single i (1 : ℤ) : Lat)) (1 : K) *
          AddMonoidAlgebra.single (((k + 1 : ℕ) : ℤ) • (Pi.single i (1 : ℤ) : Lat)) (1 : K) = 1 := by
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        have : ((Int.negSucc k • (Pi.single i (1 : ℤ) : Lat) +
            ((k + 1 : ℕ) : ℤ) • (Pi.single i (1 : ℤ) : Lat)) : Lat) = 0 := by
          ext j; by_cases h : j = i <;> simp [h, Int.negSucc_eq]
        rw [this, single_zero_one_laurent]
      have hmulF : toFL K (AddMonoidAlgebra.single (Int.negSucc k • (Pi.single i (1 : ℤ) : Lat)) (1 : K)) *
          toFL K (embedL K (MvPolynomial.X i)) ^ (k + 1) = 1 := by
        rw [← hpos, ← map_mul, hmul, map_one]
      rw [zpow_negSucc]
      exact eq_inv_of_mul_eq_one_left hmulF
  conv_lhs => rw [hsplit]
  rw [← one_mul (1 : K), ← AddMonoidAlgebra.single_mul_single,
    ← one_mul (1 : K), ← AddMonoidAlgebra.single_mul_single,
    map_mul, map_mul, one_mul, hpow_i 0 (m 0), hpow_i 1 (m 1), hpow_i 2 (m 2)]
  rfl

lemma ιChart_X (e : Lat ≃+ Lat) (i : Fin 3) :
    ιChart K e (MvPolynomial.X i) =
    xF K ^ (e.symm (Pi.single i 1) 0) * yF K ^ (e.symm (Pi.single i 1) 1) *
      zF K ^ (e.symm (Pi.single i 1) 2) := by
  change toFL K (AddMonoidAlgebra.domCongr K K e.symm (embedL K (MvPolynomial.X i))) = _
  rw [embedL_X, AddMonoidAlgebra.domCongr_single]
  exact toFL_single K _

lemma ιChart_C (e : Lat ≃+ Lat) (r : K) :
    ιChart K e (MvPolynomial.C r) = toFL K (embedL K (MvPolynomial.C r)) := by
  change toFL K (AddMonoidAlgebra.domCongr K K e.symm (embedL K (MvPolynomial.C r))) = _
  have h1 : embedL K (MvPolynomial.C r) = AddMonoidAlgebra.single (0 : Lat) r := by
    rw [← MvPolynomial.monomial_zero', embedL_monomial]
    congr 1
  rw [h1, AddMonoidAlgebra.domCongr_single, map_zero]

lemma ιChart_R1_0 : ιChart K eR1 (X0 K) = xF K / zF K ^ 2 := by
  rw [ιChart_X]; simp [eR1, zpow_neg, div_eq_mul_inv]
lemma ιChart_R1_1 : ιChart K eR1 (X1 K) = yF K / zF K := by
  rw [ιChart_X]; simp [eR1, div_eq_mul_inv]
lemma ιChart_R1_2 : ιChart K eR1 (X2 K) = zF K := by
  rw [ιChart_X]; simp [eR1]

lemma ιChart_R4_0 : ιChart K eR4 (X0 K) = yF K * zF K / xF K ^ 3 := by
  rw [ιChart_X]; simp [eR4, zpow_neg, div_eq_mul_inv]; ring
lemma ιChart_R4_1 : ιChart K eR4 (X1 K) = xF K ^ 2 / yF K := by
  rw [ιChart_X]; simp [eR4, div_eq_mul_inv]
lemma ιChart_R4_2 : ιChart K eR4 (X2 K) = yF K / xF K := by
  rw [ιChart_X]; simp [eR4, div_eq_mul_inv]; ring

lemma ιChart_R5_0 : ιChart K eR5 (X0 K) = zF K / yF K ^ 2 := by
  rw [ιChart_X]; simp [eR5, zpow_neg, div_eq_mul_inv]; ring
lemma ιChart_R5_1 : ιChart K eR5 (X1 K) = xF K / yF K := by
  rw [ιChart_X]; simp [eR5, div_eq_mul_inv]
lemma ιChart_R5_2 : ιChart K eR5 (X2 K) = yF K := by
  rw [ιChart_X]; simp [eR5]

lemma ιChart_R6_0 : ιChart K eR6 (X0 K) = xF K * zF K / yF K ^ 3 := by
  rw [ιChart_X]; simp [eR6, zpow_neg, div_eq_mul_inv]; ring
lemma ιChart_R6_1 : ιChart K eR6 (X1 K) = yF K ^ 2 / zF K := by
  rw [ιChart_X]; simp [eR6, div_eq_mul_inv]
lemma ιChart_R6_2 : ιChart K eR6 (X2 K) = zF K / yF K := by
  rw [ιChart_X]; simp [eR6, div_eq_mul_inv]; ring

lemma exists_cleared_R1 (p : Poly3 K) (N : ℕ) (hN : p.totalDegree ≤ N) :
    ∃ q : Poly3 K, ev0 K q = (-1 : K) ^ (3 * N) * ev0 K p ∧
      ιChart K eR1 q = (yF K / zF K - 1) ^ (3 * N) * evalW16 K p := by
  obtain ⟨q, hq⟩ := clear_denom_eval K p (X0 K) (X1 K) (X2 K) (X1 K - 1) N hN
  refine ⟨q, ?_, ?_⟩
  · have h := hq (ev0 K).toRingHom (-1 : K) (by simp)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, ev0_X1, map_one, zero_sub,
      ev0_X0, ev0_X2, zero_mul] at h
    rw [h]
    refine congr_arg ((-1 : K) ^ (3 * N) * ·) ?_
    simp only [ev0, MvPolynomial.aeval_def]
    refine congr_arg (fun f => MvPolynomial.eval₂ f ![(0 : K), 0, 0] p) ?_
    ext r; simp
  · have hc : ιChart K eR1 (X1 K - 1) = yF K / zF K - 1 := by
      rw [map_sub, map_one, ιChart_R1_1]
    have hc_ne : yF K / zF K - 1 ≠ 0 := by
      rw [div_sub_one (hzF K)]; exact div_ne_zero (hyzF K) (hzF K)
    have h := hq (ιChart K eR1) (yF K / zF K - 1)⁻¹ (by rw [hc]; exact mul_inv_cancel₀ hc_ne)
    rw [hc] at h
    rw [h]
    refine congr_arg ((yF K / zF K - 1) ^ (3 * N) * ·) ?_
    simp only [evalW16, MvPolynomial.coe_eval₂Hom]
    have hfn : (ιChart K eR1).comp MvPolynomial.C =
        ((toFL K).comp (embedL K).toRingHom).comp MvPolynomial.C := by
      ext r; exact ιChart_C K eR1 r
    have hvec : ![ιChart K eR1 (X1 K) * (yF K / zF K - 1)⁻¹,
        ιChart K eR1 (X0 K) * (yF K / zF K - 1)⁻¹ ^ 3,
        ιChart K eR1 (X2 K) * (yF K / zF K - 1) ^ 2] = ![A1F K, B1F K, C1F K] := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, ιChart_R1_1, A1F]; exact fid_R1_0 (hzF K) (hyzF K)
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, ιChart_R1_0, B1F]; exact fid_R1_1 (hzF K) (hyzF K)
      · simp only [Fin.reduceFinMk, Matrix.cons_val, ιChart_R1_2, C1F]; exact fid_R1_2 (hzF K)
    rw [hfn, hvec]

lemma exists_cleared_R6 (p : Poly3 K) (N : ℕ) (hN : p.totalDegree ≤ N) :
    ∃ q : Poly3 K, ev0 K q = ev1 K p ∧
      ιChart K eR6 q = (1 - zF K / yF K) ^ (3 * N) * evalW16 K p := by
  obtain ⟨q, hq⟩ := clear_denom_eval K p (X0 K) (1 : Poly3 K) (X1 K) (1 - X2 K) N hN
  refine ⟨q, ?_, ?_⟩
  · have h := hq (ev0 K).toRingHom (1 : K) (by simp)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_one, ev0_X2, sub_zero,
      one_pow, one_mul, ev0_X0, ev0_X1, zero_mul] at h
    rw [h]
    simp only [ev1, MvPolynomial.aeval_def]
    refine congr_arg (fun f => MvPolynomial.eval₂ f ![(1 : K), 0, 0] p) ?_
    ext r; simp [ev0]
  · have hc : ιChart K eR6 (1 - X2 K) = 1 - zF K / yF K := by
      rw [map_sub, map_one, ιChart_R6_2]
    have hc_ne : 1 - zF K / yF K ≠ 0 := by
      rw [one_sub_div (hyF K)]; exact div_ne_zero (hyzF K) (hyF K)
    have h := hq (ιChart K eR6) (1 - zF K / yF K)⁻¹ (by rw [hc]; exact mul_inv_cancel₀ hc_ne)
    rw [hc] at h
    rw [h]
    refine congr_arg ((1 - zF K / yF K) ^ (3 * N) * ·) ?_
    simp only [evalW16, MvPolynomial.coe_eval₂Hom]
    have hfn : (ιChart K eR6).comp MvPolynomial.C =
        ((toFL K).comp (embedL K).toRingHom).comp MvPolynomial.C := by
      ext r; exact ιChart_C K eR6 r
    have hvec : ![ιChart K eR6 (1 : Poly3 K) * (1 - zF K / yF K)⁻¹,
        ιChart K eR6 (X0 K) * (1 - zF K / yF K)⁻¹ ^ 3,
        ιChart K eR6 (X1 K) * (1 - zF K / yF K) ^ 2] = ![A1F K, B1F K, C1F K] := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one, one_mul, A1F]; exact fid_R6_0 (hyF K) (hyzF K)
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, ιChart_R6_0, B1F]; exact fid_R6_1 (hyF K) (hyzF K)
      · simp only [Fin.reduceFinMk, Matrix.cons_val, ιChart_R6_1, C1F]; exact fid_R6_2 (hyF K) (hzF K)
    rw [hfn, hvec]

lemma exists_cleared_R4 (p : Poly3 K) (N : ℕ) (hN : p.totalDegree ≤ N) :
    ∃ q : Poly3 K, ev0 K q = (-1 : K) ^ (3 * N) * ev0 K p ∧
      ιChart K eR4 q = (yF K / xF K - 1) ^ (3 * N) * evalW45 K p := by
  obtain ⟨q, hq⟩ := clear_denom_eval K p (X0 K) (X2 K) (X1 K) (X2 K - 1) N hN
  refine ⟨q, ?_, ?_⟩
  · have h := hq (ev0 K).toRingHom (-1 : K) (by simp)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, ev0_X2, map_one, zero_sub,
      ev0_X0, ev0_X1, zero_mul] at h
    rw [h]
    refine congr_arg ((-1 : K) ^ (3 * N) * ·) ?_
    simp only [ev0, MvPolynomial.aeval_def]
    refine congr_arg (fun f => MvPolynomial.eval₂ f ![(0 : K), 0, 0] p) ?_
    ext r; simp
  · have hc : ιChart K eR4 (X2 K - 1) = yF K / xF K - 1 := by
      rw [map_sub, map_one, ιChart_R4_2]
    have hc_ne : yF K / xF K - 1 ≠ 0 := by
      rw [div_sub_one (hxF K)]
      have : yF K - xF K = -(xF K - yF K) := by ring
      rw [this]; exact div_ne_zero (neg_ne_zero.mpr (hxyF K)) (hxF K)
    have h := hq (ιChart K eR4) (yF K / xF K - 1)⁻¹ (by rw [hc]; exact mul_inv_cancel₀ hc_ne)
    rw [hc] at h
    rw [h]
    refine congr_arg ((yF K / xF K - 1) ^ (3 * N) * ·) ?_
    simp only [evalW45, MvPolynomial.coe_eval₂Hom]
    have hfn : (ιChart K eR4).comp MvPolynomial.C =
        ((toFL K).comp (embedL K).toRingHom).comp MvPolynomial.C := by
      ext r; exact ιChart_C K eR4 r
    have hvec : ![ιChart K eR4 (X2 K) * (yF K / xF K - 1)⁻¹,
        ιChart K eR4 (X0 K) * (yF K / xF K - 1)⁻¹ ^ 3,
        ιChart K eR4 (X1 K) * (yF K / xF K - 1) ^ 2] = ![A2F K, B2F K, C2F K] := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, ιChart_R4_2, A2F]; exact fid_R4_0 (hxF K) (hxyF K)
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, ιChart_R4_0, B2F]; exact fid_R4_1 (hxF K) (hxyF K)
      · simp only [Fin.reduceFinMk, Matrix.cons_val, ιChart_R4_1, C2F]; exact fid_R4_2 (hxF K) (hyF K)
    rw [hfn, hvec]

lemma exists_cleared_R5 (p : Poly3 K) (N : ℕ) (hN : p.totalDegree ≤ N) :
    ∃ q : Poly3 K, ev0 K q = ev1 K p ∧
      ιChart K eR5 q = (1 - xF K / yF K) ^ (3 * N) * evalW45 K p := by
  obtain ⟨q, hq⟩ := clear_denom_eval K p (X0 K) (1 : Poly3 K) (X2 K) (1 - X1 K) N hN
  refine ⟨q, ?_, ?_⟩
  · have h := hq (ev0 K).toRingHom (1 : K) (by simp)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_one, ev0_X1, sub_zero,
      one_pow, one_mul, ev0_X0, ev0_X2, zero_mul] at h
    rw [h]
    simp only [ev1, MvPolynomial.aeval_def]
    refine congr_arg (fun f => MvPolynomial.eval₂ f ![(1 : K), 0, 0] p) ?_
    ext r; simp [ev0]
  · have hc : ιChart K eR5 (1 - X1 K) = 1 - xF K / yF K := by
      rw [map_sub, map_one, ιChart_R5_1]
    have hc_ne : 1 - xF K / yF K ≠ 0 := by
      rw [one_sub_div (hyF K)]
      have : yF K - xF K = -(xF K - yF K) := by ring
      rw [this]; exact div_ne_zero (neg_ne_zero.mpr (hxyF K)) (hyF K)
    have h := hq (ιChart K eR5) (1 - xF K / yF K)⁻¹ (by rw [hc]; exact mul_inv_cancel₀ hc_ne)
    rw [hc] at h
    rw [h]
    refine congr_arg ((1 - xF K / yF K) ^ (3 * N) * ·) ?_
    simp only [evalW45, MvPolynomial.coe_eval₂Hom]
    have hfn : (ιChart K eR5).comp MvPolynomial.C =
        ((toFL K).comp (embedL K).toRingHom).comp MvPolynomial.C := by
      ext r; exact ιChart_C K eR5 r
    have hvec : ![ιChart K eR5 (1 : Poly3 K) * (1 - xF K / yF K)⁻¹,
        ιChart K eR5 (X0 K) * (1 - xF K / yF K)⁻¹ ^ 3,
        ιChart K eR5 (X2 K) * (1 - xF K / yF K) ^ 2] = ![A2F K, B2F K, C2F K] := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one, one_mul, A2F]; exact fid_R5_0 (hyF K) (hxyF K)
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, ιChart_R5_0, B2F]; exact fid_R5_1 (hyF K) (hxyF K)
      · simp only [Fin.reduceFinMk, Matrix.cons_val, ιChart_R5_2, C2F]; exact fid_R5_2 (hyF K)
    rw [hfn, hvec]

-- Main Algebraic Rigidity Theorem!
theorem rigidity_theorem {a₁ b₁ a₂ b₂ : Poly3 K}
    (hb₁0 : ev0 K b₁ ≠ 0) (hb₁1 : ev1 K b₁ ≠ 0)
    (hb₂0 : ev0 K b₂ ≠ 0) (hb₂1 : ev1 K b₂ ≠ 0)
    (hrel : algebraMap (Poly3 K) (B1Ring K) a₁ * psiPoly K b₂ =
            algebraMap (Poly3 K) (B1Ring K) b₁ * psiPoly K a₂) :
    ev1 K a₁ / ev1 K b₁ = ev1 K a₂ / ev1 K b₂ := by
  have hrelF : evalW16 K a₁ * evalW45 K b₂ = evalW16 K b₁ * evalW45 K a₂ := lift_hrel K hrel
  let N1 := max a₁.totalDegree b₁.totalDegree
  let N2 := max a₂.totalDegree b₂.totalDegree
  obtain ⟨A1c, hA1c_ev, hA1c_ι⟩ := exists_cleared_R1 K a₁ N1 (le_max_left _ _)
  obtain ⟨B1c, hB1c_ev, hB1c_ι⟩ := exists_cleared_R1 K b₁ N1 (le_max_right _ _)
  obtain ⟨A6c, hA6c_ev, hA6c_ι⟩ := exists_cleared_R6 K a₁ N1 (le_max_left _ _)
  obtain ⟨B6c, hB6c_ev, hB6c_ι⟩ := exists_cleared_R6 K b₁ N1 (le_max_right _ _)
  obtain ⟨A4c, hA4c_ev, hA4c_ι⟩ := exists_cleared_R4 K a₂ N2 (le_max_left _ _)
  obtain ⟨B4c, hB4c_ev, hB4c_ι⟩ := exists_cleared_R4 K b₂ N2 (le_max_right _ _)
  obtain ⟨A5c, hA5c_ev, hA5c_ι⟩ := exists_cleared_R5 K a₂ N2 (le_max_left _ _)
  obtain ⟨B5c, hB5c_ev, hB5c_ι⟩ := exists_cleared_R5 K b₂ N2 (le_max_right _ _)
  have hB1c_ne : ev0 K B1c ≠ 0 := by rw [hB1c_ev]; exact mul_ne_zero (pow_ne_zero _ (by simp)) hb₁0
  have hB6c_ne : ev0 K B6c ≠ 0 := by rw [hB6c_ev]; exact hb₁1
  have hB4c_ne : ev0 K B4c ≠ 0 := by rw [hB4c_ev]; exact mul_ne_zero (pow_ne_zero _ (by simp)) hb₂0
  have hB5c_ne : ev0 K B5c ≠ 0 := by rw [hB5c_ev]; exact hb₂1
  have hB1c_nz : B1c ≠ 0 := fun h => hB1c_ne (by rw [h, map_zero])
  have hι1_B1c_ne : ιChart K eR1 B1c ≠ 0 := by
    intro h
    have h1 : AddMonoidAlgebra.domCongr K K eR1.symm (embedL K B1c) = 0 :=
      toFL_inj K (h.trans (map_zero _).symm)
    have h2 : embedL K B1c = 0 :=
      (AddMonoidAlgebra.domCongr K K eR1.symm).injective (h1.trans (map_zero _).symm)
    exact hB1c_nz (embedL_injective K (h2.trans (map_zero _).symm))
  have hevalW16_b1_ne : evalW16 K b₁ ≠ 0 := fun h => hι1_B1c_ne (by rw [hB1c_ι, h, mul_zero])
  -- Write ιChart eR1 A1c / ιChart eR1 B1c as reduced fraction P / Q with IsRelPrime P Q
  let L1A := AddMonoidAlgebra.domCongr K K eR1.symm (embedL K A1c)
  let L1B := AddMonoidAlgebra.domCongr K K eR1.symm (embedL K B1c)
  obtain ⟨nA, pA, hpA⟩ := exists_mul_xyz_pow_mem_embedL K L1A
  obtain ⟨nB, pB, hpB⟩ := exists_mul_xyz_pow_mem_embedL K L1B
  let P₀ : Poly3 K := pA * (X0 K * X1 K * X2 K) ^ nB
  let Q₀ : Poly3 K := pB * (X0 K * X1 K * X2 K) ^ nA
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0
    apply hι1_B1c_ne
    have h1 : embedL K Q₀ = 0 := by rw [h0, map_zero]
    simp only [Q₀, map_mul, ← hpB] at h1
    have hu1 : IsUnit (embedL K ((X0 K * X1 K * X2 K) ^ nB)) := by rw [map_pow]; exact (isUnit_embedL_xyz K).pow nB
    have hu2 : IsUnit (embedL K ((X0 K * X1 K * X2 K) ^ nA)) := by rw [map_pow]; exact (isUnit_embedL_xyz K).pow nA
    have hL1B : L1B = 0 := hu1.mul_left_eq_zero.mp (hu2.mul_left_eq_zero.mp h1)
    change toFL K L1B = 0
    rw [hL1B, map_zero]
  letI : GCDMonoid (Poly3 K) := UniqueFactorizationMonoid.toGCDMonoid (Poly3 K)
  set g := gcd P₀ Q₀ with hg_def
  obtain ⟨P, hP⟩ := gcd_dvd_left P₀ Q₀
  obtain ⟨Q, hQ⟩ := gcd_dvd_right P₀ Q₀
  have hg_ne : g ≠ 0 := fun h => hQ₀_ne (by rw [hQ, ← hg_def, h, zero_mul])
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hQ₀_ne)
  have hPQ : IsRelPrime P Q := by
    intro d hdP hdQ
    have hdg : g * d ∣ g := dvd_gcd (hP ▸ mul_dvd_mul_left g hdP) (hQ ▸ mul_dvd_mul_left g hdQ)
    obtain ⟨r, hr⟩ := hdg
    have h1 : d * r = 1 := mul_left_cancel₀ hg_ne (by linear_combination -hr)
    exact ⟨⟨d, r, h1, mul_comm d r ▸ h1⟩, rfl⟩
  have hf_eq1 : toFL K (embedL K P) * evalW16 K b₁ = toFL K (embedL K Q) * evalW16 K a₁ := by
    have hP₀Q₀ : toFL K (embedL K P₀) * ιChart K eR1 B1c =
        toFL K (embedL K Q₀) * ιChart K eR1 A1c := by
      have h1 : embedL K P₀ * L1B = embedL K Q₀ * L1A := by
        simp only [P₀, Q₀, map_mul, ← hpA, ← hpB]; ring
      have h2 := congr_arg (toFL K) h1
      rw [map_mul (toFL K), map_mul (toFL K)] at h2
      exact h2
    rw [hA1c_ι, hB1c_ι] at hP₀Q₀
    have hc1_ne : (yF K / zF K - 1) ^ (3 * N1) ≠ 0 := by
      refine pow_ne_zero _ ?_
      rw [div_sub_one (hzF K)]; exact div_ne_zero (hyzF K) (hzF K)
    have hgF_ne : toFL K (embedL K g) ≠ 0 := fun h =>
      hg_ne (embedL_injective K (toFL_inj K (h.trans (map_zero _).symm)))
    have h2 : toFL K (embedL K g) * (yF K / zF K - 1) ^ (3 * N1) *
        (toFL K (embedL K P) * evalW16 K b₁) =
        toFL K (embedL K g) * (yF K / zF K - 1) ^ (3 * N1) *
        (toFL K (embedL K Q) * evalW16 K a₁) := by
      have hP' : toFL K (embedL K P₀) = toFL K (embedL K g) * toFL K (embedL K P) := by
        rw [hP, ← hg_def, map_mul, map_mul]
      have hQ' : toFL K (embedL K Q₀) = toFL K (embedL K g) * toFL K (embedL K Q) := by
        rw [hQ, ← hg_def, map_mul, map_mul]
      rw [hP', hQ'] at hP₀Q₀
      linear_combination hP₀Q₀
    exact mul_left_cancel₀ (mul_ne_zero hgF_ne hc1_ne) h2
  have hf_eq2 : toFL K (embedL K P) * evalW45 K b₂ = toFL K (embedL K Q) * evalW45 K a₂ := by
    have h1 : evalW16 K b₁ * (toFL K (embedL K P) * evalW45 K b₂) =
        evalW16 K b₁ * (toFL K (embedL K Q) * evalW45 K a₂) := by
      calc evalW16 K b₁ * (toFL K (embedL K P) * evalW45 K b₂)
          = (toFL K (embedL K P) * evalW16 K b₁) * evalW45 K b₂ := by ring
        _ = (toFL K (embedL K Q) * evalW16 K a₁) * evalW45 K b₂ := by rw [hf_eq1]
        _ = toFL K (embedL K Q) * (evalW16 K a₁ * evalW45 K b₂) := by ring
        _ = toFL K (embedL K Q) * (evalW16 K b₁ * evalW45 K a₂) := by rw [hrelF]
        _ = evalW16 K b₁ * (toFL K (embedL K Q) * evalW45 K a₂) := by ring
    exact mul_left_cancel₀ hevalW16_b1_ne h1
  -- Deduce the 4 chart equations in Laurent K!
  have hchart1 : embedL K P * (AddMonoidAlgebra.domCongr K K eR1.symm (embedL K B1c)) =
      embedL K Q * (AddMonoidAlgebra.domCongr K K eR1.symm (embedL K A1c)) := by
    apply toFL_inj K
    rw [map_mul, map_mul]
    change toFL K (embedL K P) * ιChart K eR1 B1c = toFL K (embedL K Q) * ιChart K eR1 A1c
    rw [hA1c_ι, hB1c_ι]
    linear_combination (yF K / zF K - 1) ^ (3 * N1) * hf_eq1
  have hchart6 : embedL K P * (AddMonoidAlgebra.domCongr K K eR6.symm (embedL K B6c)) =
      embedL K Q * (AddMonoidAlgebra.domCongr K K eR6.symm (embedL K A6c)) := by
    apply toFL_inj K
    rw [map_mul, map_mul]
    change toFL K (embedL K P) * ιChart K eR6 B6c = toFL K (embedL K Q) * ιChart K eR6 A6c
    rw [hA6c_ι, hB6c_ι]
    linear_combination (1 - zF K / yF K) ^ (3 * N1) * hf_eq1
  have hchart4 : embedL K P * (AddMonoidAlgebra.domCongr K K eR4.symm (embedL K B4c)) =
      embedL K Q * (AddMonoidAlgebra.domCongr K K eR4.symm (embedL K A4c)) := by
    apply toFL_inj K
    rw [map_mul, map_mul]
    change toFL K (embedL K P) * ιChart K eR4 B4c = toFL K (embedL K Q) * ιChart K eR4 A4c
    rw [hA4c_ι, hB4c_ι]
    linear_combination (yF K / xF K - 1) ^ (3 * N2) * hf_eq2
  have hchart5 : embedL K P * (AddMonoidAlgebra.domCongr K K eR5.symm (embedL K B5c)) =
      embedL K Q * (AddMonoidAlgebra.domCongr K K eR5.symm (embedL K A5c)) := by
    apply toFL_inj K
    rw [map_mul, map_mul]
    change toFL K (embedL K P) * ιChart K eR5 B5c = toFL K (embedL K Q) * ιChart K eR5 A5c
    rw [hA5c_ι, hB5c_ι]
    linear_combination (1 - xF K / yF K) ^ (3 * N2) * hf_eq2
  -- Apply chart_lemma to all 4 charts!
  have h1 := chart_lemma K eR1 hQ_ne hPQ hB1c_ne hchart1
  have h4 := chart_lemma K eR4 hQ_ne hPQ hB4c_ne hchart4
  have h5 := chart_lemma K eR5 hQ_ne hPQ hB5c_ne hchart5
  have h6 := chart_lemma K eR6 hQ_ne hPQ hB6c_ne hchart6
  -- Extract the 6 ray minima!
  have hQ_supp : (embedL K Q).coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 =>
    hQ_ne (embedL_injective K (by simpa [AddMonoidAlgebra.coeff_eq_zero] using h0))
  let hv1 := (embedL K Q).coeff.support.inf' hQ_supp (fun m => m 0)
  let hv2 := (embedL K Q).coeff.support.inf' hQ_supp (fun m => m 1)
  let hv3 := (embedL K Q).coeff.support.inf' hQ_supp (fun m => m 2)
  let hw1 := (embedL K Q).coeff.support.inf' hQ_supp (fun m => 2 * m 0 + m 1 + m 2)
  let hw2 := (embedL K Q).coeff.support.inf' hQ_supp (fun m => m 0 + 2 * m 1 + m 2)
  let hw3 := (embedL K Q).coeff.support.inf' hQ_supp (fun m => m 0 + m 1 + 2 * m 2)
  let m1 : Lat := eR1.symm ![hv1, hv2, hw1]
  let m4 : Lat := eR4.symm ![hv3, hw3, hw2]
  let m5 : Lat := eR5.symm ![hv3, hv1, hw3]
  let m6 : Lat := eR6.symm ![hv1, hw1, hw3]
  have hm1_eq : (fun i => (embedL K Q).coeff.support.inf' hQ_supp (fun m => eR1 m i)) = ![hv1, hv2, hw1] := by
    ext i; fin_cases i <;> rfl
  have hm4_eq : (fun i => (embedL K Q).coeff.support.inf' hQ_supp (fun m => eR4 m i)) = ![hv3, hw3, hw2] := by
    ext i; fin_cases i <;> rfl
  have hm5_eq : (fun i => (embedL K Q).coeff.support.inf' hQ_supp (fun m => eR5 m i)) = ![hv3, hv1, hw3] := by
    ext i; fin_cases i <;> rfl
  have hm6_eq : (fun i => (embedL K Q).coeff.support.inf' hQ_supp (fun m => eR6 m i)) = ![hv1, hw1, hw3] := by
    ext i; fin_cases i <;> rfl
  have hm1_supp : m1 ∈ (embedL K Q).coeff.support :=
    Finsupp.mem_support_iff.mpr (by simpa [m1, hm1_eq] using h1.1)
  have hm4_supp : m4 ∈ (embedL K Q).coeff.support :=
    Finsupp.mem_support_iff.mpr (by simpa [m4, hm4_eq] using h4.1)
  have hm5_supp : m5 ∈ (embedL K Q).coeff.support :=
    Finsupp.mem_support_iff.mpr (by simpa [m5, hm5_eq] using h5.1)
  -- The 3 Oda wall inequalities!
  have hineq1 : hw2 ≤ m1 0 + 2 * m1 1 + m1 2 := Finset.inf'_le _ hm1_supp
  have hineq4 : hv2 ≤ m4 1 := Finset.inf'_le _ hm4_supp
  have hineq5 : hw1 ≤ 2 * m5 0 + m5 1 + m5 2 := Finset.inf'_le _ hm5_supp
  have hm1_0 : m1 0 = hv1 := by simp [m1, eR1]
  have hm1_1 : m1 1 = hv2 := by simp [m1, eR1]
  have hm1_2 : m1 2 = -2 * hv1 - hv2 + hw1 := by simp [m1, eR1]
  have hm4_1 : m4 1 = hv3 - hw3 + hw2 := by simp [m4, eR4]
  have hm5_0 : m5 0 = hv1 := by simp [m5, eR5]
  have hm5_1 : m5 1 = -2 * hv3 - hv1 + hw3 := by simp [m5, eR5]
  have hm5_2 : m5 2 = hv3 := by simp [m5, eR5]
  have hm6_0 : m6 0 = hv1 := by simp [m6, eR6]
  have hm6_1 : m6 1 = -3 * hv1 + 2 * hw1 - hw3 := by simp [m6, eR6]
  have hm6_2 : m6 2 = hv1 - hw1 + hw3 := by simp [m6, eR6]
  rw [hm1_0, hm1_1, hm1_2] at hineq1
  rw [hm4_1] at hineq4
  rw [hm5_0, hm5_1, hm5_2] at hineq5
  have hm56 : m5 = m6 := by
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      hm5_0, hm5_1, hm5_2, hm6_0, hm6_1, hm6_2] <;> omega
  have hval6 : ev1 K a₁ / ev1 K b₁ = (embedL K P).coeff m6 / (embedL K Q).coeff m6 := by
    rw [← hA6c_ev, ← hB6c_ev]
    simpa [m6, hm6_eq] using h6.2
  have hval5 : ev1 K a₂ / ev1 K b₂ = (embedL K P).coeff m5 / (embedL K Q).coeff m5 := by
    rw [← hA5c_ev, ← hB5c_ev]
    simpa [m5, hm5_eq] using h5.2
  rw [hval6, hval5, hm56]

end LaurentRigidity

section SchemeConstruction

open CategoryTheory.Limits TopologicalSpace

variable (K : Type u) [Field K]

-- Prove B1Ring K is a localization of Pinch K away from g1 (via incl1)
-- and B2Ring K is a localization of Pinch K away from g2 (via incl2_B2)!
lemma isLocalization_B1_of_pinch :
    letI : Algebra (Pinch K) (B1Ring K) := (incl1 K).toRingHom.toAlgebra
    IsLocalization.Away (g1 K) (B1Ring K) := by
  letI : Algebra (Pinch K) (B1Ring K) := (incl1 K).toRingHom.toAlgebra
  have halg : ∀ x : Pinch K, algebraMap (Pinch K) (B1Ring K) x =
      algebraMap (Poly3 K) (B1Ring K) x.1 := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow, halg]
    exact (isUnit_g1B K).pow n
  · intro z
    obtain ⟨⟨p, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (g1Poly K)) z
    obtain ⟨n, hn⟩ := m.2
    refine ⟨⟨⟨p * g1Poly K, mul_g1Poly_mem K p⟩, ⟨g1 K ^ (n + 1), n + 1, rfl⟩⟩, ?_⟩
    change IsLocalization.mk' (B1Ring K) p m *
        algebraMap (Pinch K) (B1Ring K) (g1 K ^ (n + 1)) =
        algebraMap (Pinch K) (B1Ring K) ⟨p * g1Poly K, mul_g1Poly_mem K p⟩
    have hmk : IsLocalization.mk' (B1Ring K) p m *
        algebraMap (Poly3 K) (B1Ring K) (g1Poly K ^ n) =
        algebraMap (Poly3 K) (B1Ring K) p := by
      have h1 : IsLocalization.mk' (B1Ring K) p m * algebraMap (Poly3 K) (B1Ring K) m =
          algebraMap (Poly3 K) (B1Ring K) p := IsLocalization.mk'_spec _ _ _
      rwa [← hn] at h1
    change IsLocalization.mk' (B1Ring K) p m *
        algebraMap (Poly3 K) (B1Ring K) (g1Poly K ^ (n + 1)) =
        algebraMap (Poly3 K) (B1Ring K) (p * g1Poly K)
    rw [pow_succ, map_mul, ← mul_assoc, hmk, map_mul]
  · intro x y hxy
    rw [halg, halg] at hxy
    have hpoly : x.1 = y.1 := by
      have hg1_nzd : g1Poly K ∈ nonZeroDivisors (Poly3 K) := by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        intro h0
        have h1 := congr_arg (MvPolynomial.aeval ![(1 : K), 0, 1]) h0
        simp [g1Poly] at h1
      exact IsLocalization.injective (B1Ring K) (Submonoid.powers_le.mpr hg1_nzd) hxy
    exact ⟨1, by simp [Subtype.ext hpoly]⟩

lemma isLocalization_B2_of_pinch :
    letI : Algebra (Pinch K) (B2Ring K) :=
      ((IsScalarTower.toAlgHom K (Poly3 K) (B2Ring K)).comp (Pinch K).val).toRingHom.toAlgebra
    IsLocalization.Away (g2 K) (B2Ring K) := by
  letI : Algebra (Pinch K) (B2Ring K) :=
    ((IsScalarTower.toAlgHom K (Poly3 K) (B2Ring K)).comp (Pinch K).val).toRingHom.toAlgebra
  have halg : ∀ x : Pinch K, algebraMap (Pinch K) (B2Ring K) x =
      algebraMap (Poly3 K) (B2Ring K) x.1 := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow, halg]
    exact (isUnit_g2B2 K).pow n
  · intro z
    obtain ⟨⟨p, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (g2Poly K)) z
    obtain ⟨n, hn⟩ := m.2
    refine ⟨⟨⟨p * g2Poly K, mul_g2Poly_mem K p⟩, ⟨g2 K ^ (n + 1), n + 1, rfl⟩⟩, ?_⟩
    change IsLocalization.mk' (B2Ring K) p m *
        algebraMap (Pinch K) (B2Ring K) (g2 K ^ (n + 1)) =
        algebraMap (Pinch K) (B2Ring K) ⟨p * g2Poly K, mul_g2Poly_mem K p⟩
    have hmk : IsLocalization.mk' (B2Ring K) p m *
        algebraMap (Poly3 K) (B2Ring K) (g2Poly K ^ n) =
        algebraMap (Poly3 K) (B2Ring K) p := by
      have h1 : IsLocalization.mk' (B2Ring K) p m * algebraMap (Poly3 K) (B2Ring K) m =
          algebraMap (Poly3 K) (B2Ring K) p := IsLocalization.mk'_spec _ _ _
      rwa [← hn] at h1
    change IsLocalization.mk' (B2Ring K) p m *
        algebraMap (Poly3 K) (B2Ring K) (g2Poly K ^ (n + 1)) =
        algebraMap (Poly3 K) (B2Ring K) (p * g2Poly K)
    rw [pow_succ, map_mul, ← mul_assoc, hmk, map_mul]
  · intro x y hxy
    rw [halg, halg] at hxy
    have hpoly : x.1 = y.1 := by
      have hg2_nzd : g2Poly K ∈ nonZeroDivisors (Poly3 K) := by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        intro h0
        have h1 := congr_arg (MvPolynomial.aeval ![(1 : K), 1, 0]) h0
        simp [g2Poly] at h1
      exact IsLocalization.injective (B2Ring K) (Submonoid.powers_le.mpr hg2_nzd) hxy
    exact ⟨1, by simp [Subtype.ext hpoly]⟩

lemma incl1_injective : Function.Injective (incl1 K) := by
  letI : Algebra (Pinch K) (B1Ring K) := (incl1 K).toRingHom.toAlgebra
  haveI := isLocalization_B1_of_pinch K
  have hg1_nzd : g1 K ∈ nonZeroDivisors (Pinch K) := by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    have h1 := congr_arg (fun x : Pinch K => MvPolynomial.aeval ![(1 : K), 0, 1] x.1) h0
    simp [g1, g1Poly] at h1
  exact IsLocalization.injective (B1Ring K) (Submonoid.powers_le.mpr hg1_nzd)

lemma incl2_injective : Function.Injective (incl2 K) := by
  letI : Algebra (Pinch K) (B2Ring K) :=
    ((IsScalarTower.toAlgHom K (Poly3 K) (B2Ring K)).comp (Pinch K).val).toRingHom.toAlgebra
  haveI := isLocalization_B2_of_pinch K
  have hg2_nzd : g2 K ∈ nonZeroDivisors (Pinch K) := by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    have h1 := congr_arg (fun x : Pinch K => MvPolynomial.aeval ![(1 : K), 1, 0] x.1) h0
    simp [g2, g2Poly] at h1
  have hinj2 : Function.Injective (algebraMap (Pinch K) (B2Ring K)) :=
    IsLocalization.injective (B2Ring K) (Submonoid.powers_le.mpr hg2_nzd)
  have hcomp : (incl2 K : Pinch K → B1Ring K) = (phiEquiv K).symm ∘ algebraMap (Pinch K) (B2Ring K) := by
    ext x
    change psiPoly K x.1 = psiHom K (algebraMap (Poly3 K) (B2Ring K) x.1)
    rw [psiHom_algebraMap]
  rw [hcomp]
  exact (phiEquiv K).symm.injective.comp hinj2

instance b1Ring_isDomain {K : Type u} [Field K] : IsDomain (B1Ring K) := by
  have hg1_nzd : g1Poly K ∈ nonZeroDivisors (Poly3 K) := by
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    have h1 := congr_arg (MvPolynomial.aeval ![(1 : K), 0, 1]) h0
    simp [g1Poly] at h1
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (B1Ring K)
    (Submonoid.powers_le.mpr hg1_nzd)

-- Use CategoryStruct.toQuiver directly so X ⟶ Y matches Mathlib's Scheme.instCategory (not catToReflQuiver)
abbrev SHom (X Y : Scheme.{u}) := @Quiver.Hom Scheme CategoryStruct.toQuiver X Y

-- Scheme morphisms f1, f2 : Spec B1Ring -> Spec Pinch
def f1Map : SHom (Spec (.of (B1Ring K))) (Spec (.of (Pinch K))) :=
  Spec.map (CommRingCat.ofHom (incl1 K).toRingHom)

def f2Map : SHom (Spec (.of (B1Ring K))) (Spec (.of (Pinch K))) :=
  Spec.map (CommRingCat.ofHom (incl2 K).toRingHom)

instance isOpenImmersion_f1Map {K : Type u} [Field K] : IsOpenImmersion (f1Map K) := by
  letI : Algebra (Pinch K) (B1Ring K) := (incl1 K).toRingHom.toAlgebra
  haveI : IsLocalization.Away (g1 K) (B1Ring K) := isLocalization_B1_of_pinch K
  exact IsOpenImmersion.of_isLocalization (g1 K)

instance isOpenImmersion_f2Map {K : Type u} [Field K] : IsOpenImmersion (f2Map K) := by
  letI : Algebra (Pinch K) (B2Ring K) :=
    ((IsScalarTower.toAlgHom K (Poly3 K) (B2Ring K)).comp (Pinch K).val).toRingHom.toAlgebra
  haveI : IsLocalization.Away (g2 K) (B2Ring K) := isLocalization_B2_of_pinch K
  have h1 : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (Pinch K) (B2Ring K)))) :=
    IsOpenImmersion.of_isLocalization (g2 K)
  have h2 : f2Map K =
      Spec.map (CommRingCat.ofHom (psiHom K).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (Pinch K) (B2Ring K))) := by
    rw [f2Map, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext x
    change psiPoly K x.1 = psiHom K (algebraMap (Poly3 K) (B2Ring K) x.1)
    rw [psiHom_algebraMap]
  have h3 : IsIso (Spec.map (CommRingCat.ofHom (psiHom K).toRingHom)) := by
    have : CommRingCat.ofHom (psiHom K).toRingHom =
        (phiEquiv K).toRingEquiv.toCommRingCatIso.inv := rfl
    rw [this]; infer_instance
  rw [h2]
  infer_instance

-- The glued counterexample scheme V = pushout (f1Map K) (f2Map K)
def VScheme : Scheme.{u} := pushout (f1Map K) (f2Map K)

def inlV : SHom (Spec (.of (Pinch K))) (VScheme K) := pushout.inl (f1Map K) (f2Map K)
def inrV : SHom (Spec (.of (Pinch K))) (VScheme K) := pushout.inr (f1Map K) (f2Map K)

instance isOpenImmersion_inlV {K : Type u} [Field K] : IsOpenImmersion (inlV K) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span (f1Map K) (f2Map K)) WalkingSpan.left))

instance isOpenImmersion_inrV {K : Type u} [Field K] : IsOpenImmersion (inrV K) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span (f1Map K) (f2Map K)) WalkingSpan.right))

-- Structure morphism w : VScheme K ⟶ Spec (.of K)
def wPinch : SHom (Spec (.of (Pinch K))) (Spec (.of K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (Pinch K)))

def wV : SHom (VScheme K) (Spec (.of K)) :=
  pushout.desc (wPinch K) (wPinch K) (by
    simp only [f1Map, f2Map, wPinch, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext r
    simp [incl1, incl2])

@[simp] lemma inlV_wV : inlV K ≫ wV K = wPinch K := pushout.inl_desc _ _ _
@[simp] lemma inrV_wV : inrV K ≫ wV K = wPinch K := pushout.inr_desc _ _ _

-- Two-chart open cover of VScheme K
def coverV : Scheme.OpenCover.{u} (VScheme K) where
  I₀ := ULift.{u} Bool
  X _ := Spec (.of (Pinch K))
  f b := Bool.rec (inlV K) (inrV K) b.down
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun b => by rcases b with ⟨_ | _⟩ <;> dsimp <;> infer_instance⟩
    obtain ⟨i, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span (f1Map K) (f2Map K)) x
    cases i with
    | none =>
      refine ⟨ULift.up false, f1Map K y, ?_⟩
      have h : f1Map K ≫ inlV K = colimit.ι (span (f1Map K) (f2Map K)) WalkingSpan.zero :=
        colimit.w (span (f1Map K) (f2Map K)) WalkingSpan.Hom.fst
      exact (Scheme.Hom.comp_apply (f1Map K) (inlV K) y).symm.trans
        (congr_arg (fun m : SHom _ (VScheme K) => m y) h)
    | some j =>
      cases j with
      | left => exact ⟨ULift.up false, y, rfl⟩
      | right => exact ⟨ULift.up true, y, rfl⟩

-- Property 1: IsReduced (VScheme K)
lemma isReduced_V : IsReduced (VScheme K) := by
  haveI : ∀ i, IsReduced ((coverV K).X i) := fun _ => inferInstanceAs (IsReduced (Spec (.of (Pinch K))))
  exact IsReduced.of_openCover (VScheme K) (coverV K)

-- Property 2: LocallyOfFiniteType (wV K)
lemma locallyOfFiniteType_wV : LocallyOfFiniteType (wV K) := by
  haveI : ∀ i, IsAffine ((coverV K).X i) := fun _ => inferInstanceAs (IsAffine (Spec (.of (Pinch K))))
  rw [HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFiniteType) (coverV K)]
  intro b
  have hft : LocallyOfFiniteType (wPinch K) := by
    rw [wPinch, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    change RingHom.FiniteType (algebraMap K (Pinch K))
    rw [RingHom.finiteType_algebraMap]
    exact pinch_finiteType K
  have hcomp : (coverV K).f b ≫ wV K = wPinch K := by
    rcases b with ⟨_ | _⟩
    · exact inlV_wV K
    · exact inrV_wV K
  have hft' : LocallyOfFiniteType ((coverV K).f b ≫ wV K) := by
    dsimp only [coverV] at hcomp ⊢
    rw [hcomp]
    exact hft
  exact (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp hft'

-- Property 3: QuasiCompact (wV K)
lemma quasiCompact_wV : QuasiCompact (wV K) := by
  have : CompactSpace (VScheme K) := by
    rw [← isCompact_univ_iff]
    have huniv : (Set.univ : Set (VScheme K)) =
        Set.range (inlV K) ∪ Set.range (inrV K) := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
      obtain ⟨⟨_ | _⟩, y, hy⟩ := (coverV K).exists_eq x
      · exact Or.inl ⟨y, hy⟩
      · exact Or.inr ⟨y, hy⟩
    rw [huniv]
    exact (isCompact_range (inlV K).continuous).union (isCompact_range (inrV K).continuous)
  exact quasiCompact_of_compactSpace (wV K)

-- Key pullback square for pushout (f1Map K) (f2Map K)
lemma isPullback_f1_f2 : IsPullback (f1Map K) (f2Map K) (inlV K) (inrV K) := by
  have hcomm_sq : f1Map K ≫ inlV K = f2Map K ≫ inrV K := pushout.condition
  have hrange_fn : ∀ (s : PullbackCone (inlV K) (inrV K)),
      Set.range s.fst ⊆ Set.range (f1Map K) := by
    intro s
    rintro _ ⟨t, rfl⟩
    have hcond : s.fst ≫ inlV K = s.snd ≫ inrV K := s.condition
    have heq : inlV K (s.fst t) = inrV K (s.snd t) :=
      (Scheme.Hom.comp_apply s.fst (inlV K) t).symm.trans
        ((congr_arg (fun m : SHom s.pt (VScheme K) => m t) hcond).trans
          (Scheme.Hom.comp_apply s.snd (inrV K) t))
    obtain ⟨k, fk1, fk2, z, hz1, -⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (span (f1Map K) (f2Map K))).mp heq
    cases k with
    | none =>
      change WidePushoutShape.Hom none (some WalkingPair.left) at fk1
      cases fk1
      exact ⟨z, hz1⟩
    | some j =>
      cases j with
      | left =>
        change WidePushoutShape.Hom (some WalkingPair.left) (some WalkingPair.right) at fk2
        cases fk2
      | right =>
        change WidePushoutShape.Hom (some WalkingPair.right) (some WalkingPair.left) at fk1
        cases fk1
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm_sq
    (fun s => IsOpenImmersion.lift (f1Map K) s.fst (hrange_fn s))
    (fun s => IsOpenImmersion.lift_fac (f1Map K) s.fst (hrange_fn s))
    (fun s => by
      apply (cancel_mono (inrV K)).mp
      rw [Category.assoc, ← hcomm_sq, ← Category.assoc,
        IsOpenImmersion.lift_fac, s.condition])
    (fun s m hm1 _ => by
      apply (cancel_mono (f1Map K)).mp
      rw [hm1, IsOpenImmersion.lift_fac]))

private lemma f1_wPinch_eq_f2_wPinch : f1Map K ≫ wPinch K = f2Map K ≫ wPinch K := by
  rw [f1Map, f2Map, wPinch, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  simp [incl1, incl2]

private lemma isPullback_diag_chart (f : SHom (Spec (.of (Pinch K))) (VScheme K)) [IsOpenImmersion f] :
    IsPullback (pullback.diagonal (f ≫ wV K)) f
      (pullback.map (f ≫ wV K) (f ≫ wV K) (wV K) (wV K) f f (𝟙 _)
        (Category.comp_id _) (Category.comp_id _))
      (pullback.diagonal (wV K)) := by
  let h := pullback.diagonal (f ≫ wV K)
  let m := pullback.map (f ≫ wV K) (f ≫ wV K) (wV K) (wV K) f f (𝟙 _)
    (Category.comp_id _) (Category.comp_id _)
  have hsq : h ≫ m = f ≫ pullback.diagonal (wV K) := by
    apply pullback.hom_ext
    · simp only [h, m, pullback.map, Category.assoc, pullback.lift_fst,
        pullback.diagonal_fst_assoc, pullback.diagonal_fst, Category.id_comp, Category.comp_id]
    · simp only [h, m, pullback.map, Category.assoc, pullback.lift_snd,
        pullback.diagonal_snd_assoc, pullback.diagonal_snd, Category.id_comp, Category.comp_id]
  have hf_fn : ∀ (s : PullbackCone m (pullback.diagonal (wV K))),
      s.fst ≫ pullback.fst _ _ ≫ f = s.snd := fun s => by
    have := congr_arg (· ≫ pullback.fst (wV K) (wV K)) s.condition
    simpa only [m, Category.assoc, pullback.map, pullback.lift_fst,
      pullback.diagonal_fst, Category.comp_id] using this
  have hs_fn : ∀ (s : PullbackCone m (pullback.diagonal (wV K))),
      s.fst ≫ pullback.snd _ _ ≫ f = s.snd := fun s => by
    have := congr_arg (· ≫ pullback.snd (wV K) (wV K)) s.condition
    simpa only [m, Category.assoc, pullback.map, pullback.lift_snd,
      pullback.diagonal_snd, Category.comp_id] using this
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hsq
    (fun s => s.fst ≫ pullback.fst _ _)
    (fun s => by
      have hfs : s.fst ≫ pullback.fst _ _ = s.fst ≫ pullback.snd _ _ :=
        (cancel_mono f).mp (by rw [Category.assoc, hf_fn s, Category.assoc, hs_fn s])
      apply pullback.hom_ext
      · simp [h, pullback.diagonal_fst]
      · simp [h, hfs, pullback.diagonal_snd])
    (fun s => by rw [Category.assoc, hf_fn s])
    (fun s k hk1 _ => by
      have := congr_arg (· ≫ pullback.fst _ _) hk1
      simpa [h, pullback.diagonal_fst] using this))

private lemma isPullback_cross_chart
    (f₁ f₂ : SHom (Spec (.of (Pinch K))) (VScheme K))
    (g₁ g₂ : SHom (Spec (.of (B1Ring K))) (Spec (.of (Pinch K))))
    (hpb : IsPullback g₁ g₂ f₁ f₂)
    (hw : g₁ ≫ (f₁ ≫ wV K) = g₂ ≫ (f₂ ≫ wV K)) :
    IsPullback (pullback.lift g₁ g₂ hw) (g₁ ≫ f₁)
      (pullback.map (f₁ ≫ wV K) (f₂ ≫ wV K) (wV K) (wV K) f₁ f₂ (𝟙 _)
        (Category.comp_id _) (Category.comp_id _))
      (pullback.diagonal (wV K)) := by
  let h := pullback.lift g₁ g₂ hw
  let m := pullback.map (f₁ ≫ wV K) (f₂ ≫ wV K) (wV K) (wV K) f₁ f₂ (𝟙 _)
    (Category.comp_id _) (Category.comp_id _)
  have hsq : h ≫ m = (g₁ ≫ f₁) ≫ pullback.diagonal (wV K) := by
    apply pullback.hom_ext
    · simp only [h, m, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        pullback.diagonal_fst, Category.comp_id]
    · simp only [h, m, pullback.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        pullback.diagonal_snd, Category.comp_id, hpb.w]
  have hf_fn : ∀ (s : PullbackCone m (pullback.diagonal (wV K))),
      s.fst ≫ pullback.fst _ _ ≫ f₁ = s.snd := fun s => by
    have := congr_arg (· ≫ pullback.fst (wV K) (wV K)) s.condition
    simpa only [m, Category.assoc, pullback.map, pullback.lift_fst,
      pullback.diagonal_fst, Category.comp_id] using this
  have hs_fn : ∀ (s : PullbackCone m (pullback.diagonal (wV K))),
      s.fst ≫ pullback.snd _ _ ≫ f₂ = s.snd := fun s => by
    have := congr_arg (· ≫ pullback.snd (wV K) (wV K)) s.condition
    simpa only [m, Category.assoc, pullback.map, pullback.lift_snd,
      pullback.diagonal_snd, Category.comp_id] using this
  have hcomm_fn : ∀ (s : PullbackCone m (pullback.diagonal (wV K))),
      (s.fst ≫ pullback.fst _ _) ≫ f₁ = (s.fst ≫ pullback.snd _ _) ≫ f₂ := fun s => by
    rw [Category.assoc, hf_fn s, Category.assoc, hs_fn s]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hsq
    (fun s => hpb.lift (s.fst ≫ pullback.fst _ _) (s.fst ≫ pullback.snd _ _) (hcomm_fn s))
    (fun s => by
      apply pullback.hom_ext
      · simp only [h, Category.assoc, pullback.lift_fst, IsPullback.lift_fst]
      · simp only [h, Category.assoc, pullback.lift_snd, IsPullback.lift_snd])
    (fun s => by rw [← Category.assoc, IsPullback.lift_fst, Category.assoc, hf_fn s])
    (fun s k hk1 _ => by
      apply hpb.hom_ext
      · rw [IsPullback.lift_fst]
        have := congr_arg (· ≫ pullback.fst _ _) hk1
        simpa only [h, Category.assoc, pullback.lift_fst] using this
      · rw [IsPullback.lift_snd]
        have := congr_arg (· ≫ pullback.snd _ _) hk1
        simpa only [h, Category.assoc, pullback.lift_snd] using this))

private lemma isClosedImmersion_cross
    (f₁ f₂ : SHom (Spec (.of (Pinch K))) (VScheme K))
    (hf₁ : f₁ ≫ wV K = wPinch K) (hf₂ : f₂ ≫ wV K = wPinch K)
    (α₁ α₂ : Pinch K →ₐ[K] B1Ring K)
    (hw : Spec.map (CommRingCat.ofHom α₁.toRingHom) ≫ (f₁ ≫ wV K) =
          Spec.map (CommRingCat.ofHom α₂.toRingHom) ≫ (f₂ ≫ wV K))
    (hsurj : Function.Surjective
      (Algebra.TensorProduct.lift α₁ α₂ fun _ _ => Commute.all _ _)) :
    IsClosedImmersion (pullback.lift (f := f₁ ≫ wV K) (g := f₂ ≫ wV K)
      (Spec.map (CommRingCat.ofHom α₁.toRingHom))
      (Spec.map (CommRingCat.ofHom α₂.toRingHom)) hw) := by
  let h := pullback.lift (f := f₁ ≫ wV K) (g := f₂ ≫ wV K)
    (Spec.map (CommRingCat.ofHom α₁.toRingHom))
    (Spec.map (CommRingCat.ofHom α₂.toRingHom)) hw
  let iso1 : pullback (f₁ ≫ wV K) (f₂ ≫ wV K) ≅ pullback (wPinch K) (wPinch K) :=
    pullback.congrHom hf₁ hf₂
  let iso2 : pullback (wPinch K) (wPinch K) ≅
      Spec (.of (TensorProduct K (Pinch K) (Pinch K))) :=
    pullbackSpecIso K (Pinch K) (Pinch K)
  let e := iso1 ≪≫ iso2
  rw [← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion h e.hom]
  have hspec : h ≫ e.hom = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.lift α₁ α₂ fun _ _ => Commute.all _ _).toRingHom) := by
    rw [← Iso.eq_comp_inv e]
    apply pullback.hom_ext
    · have hl : h ≫ pullback.fst (f₁ ≫ wV K) (f₂ ≫ wV K) =
          Spec.map (CommRingCat.ofHom α₁.toRingHom) := pullback.lift_fst _ _ _
      have hr1 : iso1.inv ≫ pullback.fst (f₁ ≫ wV K) (f₂ ≫ wV K) =
          pullback.fst (wPinch K) (wPinch K) := by
        simp only [iso1, pullback.congrHom_inv, pullback.map, pullback.lift_fst, Category.comp_id]
      have hr2 : iso2.inv ≫ pullback.fst (wPinch K) (wPinch K) =
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) :=
        pullbackSpecIso_inv_fst K (Pinch K) (Pinch K)
      rw [hl, Iso.trans_inv, Category.assoc, Category.assoc, hr1, hr2,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; apply CommRingCat.hom_ext; ext x
      simp
    · have hl : h ≫ pullback.snd (f₁ ≫ wV K) (f₂ ≫ wV K) =
          Spec.map (CommRingCat.ofHom α₂.toRingHom) := pullback.lift_snd _ _ _
      have hr1 : iso1.inv ≫ pullback.snd (f₁ ≫ wV K) (f₂ ≫ wV K) =
          pullback.snd (wPinch K) (wPinch K) := by
        simp only [iso1, pullback.congrHom_inv, pullback.map, pullback.lift_snd, Category.comp_id]
      have hr2 : iso2.inv ≫ pullback.snd (wPinch K) (wPinch K) =
          Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := K) (A := Pinch K) (B := Pinch K)).toRingHom) :=
        pullbackSpecIso_inv_snd K (Pinch K) (Pinch K)
      rw [hl, Iso.trans_inv, Category.assoc, Category.assoc, hr1, hr2,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; apply CommRingCat.hom_ext; ext x
      simp
  rw [hspec]
  exact IsClosedImmersion.spec_of_surjective _ hsurj

-- Property 4: IsSeparated (wV K)
lemma isSeparated_wV : IsSeparated (wV K) := by
  constructor
  let 𝒲 := Scheme.Pullback.openCoverOfLeftRight (coverV K) (coverV K) (wV K) (wV K)
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) 𝒲]
  rintro ⟨⟨b₁⟩, ⟨b₂⟩⟩
  have hfrom : ∀ {P : Scheme.{u}} (k : SHom P (VScheme K))
      (h : SHom P (𝒲.X (ULift.up b₁, ULift.up b₂))),
      IsPullback h k (𝒲.f (ULift.up b₁, ULift.up b₂)) (pullback.diagonal (wV K)) →
      IsClosedImmersion h →
      IsClosedImmersion (𝒲.pullbackHom (pullback.diagonal (wV K)) (ULift.up b₁, ULift.up b₂)) := by
    intro P k h hpb hh
    let hiso : pullback (pullback.diagonal (wV K)) (𝒲.f (ULift.up b₁, ULift.up b₂)) ≅ P :=
      (IsPullback.of_hasPullback (pullback.diagonal (wV K)) (𝒲.f (ULift.up b₁, ULift.up b₂))).flip.isoIsPullback
        _ _ hpb
    have hfac : hiso.inv ≫ 𝒲.pullbackHom (pullback.diagonal (wV K)) (ULift.up b₁, ULift.up b₂) = h := by
      simp [hiso, Scheme.Cover.pullbackHom]
    rw [← hfac] at hh
    exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion hiso.inv _).mp hh
  cases b₁ <;> cases b₂
  · -- (false, false): top map is diagonal of wPinch
    refine hfrom (inlV K) (pullback.diagonal (inlV K ≫ wV K)) (isPullback_diag_chart K (inlV K)) ?_
    change IsClosedImmersion (pullback.diagonal (inlV K ≫ wV K))
    rw [inlV_wV]
    exact (inferInstance : IsSeparated (wPinch K)).isClosedImmersion_diagonal
  · -- (false, true): top map is Spec B1Ring -> Spec Pinch ×_K Spec Pinch
    have hw : f1Map K ≫ (inlV K ≫ wV K) = f2Map K ≫ (inrV K ≫ wV K) := by
      rw [inlV_wV, inrV_wV]; exact f1_wPinch_eq_f2_wPinch K
    let h := pullback.lift (f := inlV K ≫ wV K) (g := inrV K ≫ wV K) (f1Map K) (f2Map K) hw
    refine hfrom (f1Map K ≫ inlV K) h
      (isPullback_cross_chart K (inlV K) (inrV K) (f1Map K) (f2Map K) (isPullback_f1_f2 K) hw) ?_
    exact isClosedImmersion_cross K (inlV K) (inrV K) (inlV_wV K) (inrV_wV K)
      (incl1 K) (incl2 K) hw (surj_tensor_to_B1 K)
  · -- (true, false): symmetric!
    have hw : f2Map K ≫ (inrV K ≫ wV K) = f1Map K ≫ (inlV K ≫ wV K) := by
      rw [inlV_wV, inrV_wV]; exact (f1_wPinch_eq_f2_wPinch K).symm
    let h := pullback.lift (f := inrV K ≫ wV K) (g := inlV K ≫ wV K) (f2Map K) (f1Map K) hw
    refine hfrom (f2Map K ≫ inrV K) h
      (isPullback_cross_chart K (inrV K) (inlV K) (f2Map K) (f1Map K) (isPullback_f1_f2 K).flip hw) ?_
    refine isClosedImmersion_cross K (inrV K) (inlV K) (inrV_wV K) (inlV_wV K)
      (incl2 K) (incl1 K) hw ?_
    intro y
    obtain ⟨t, ht⟩ := surj_tensor_to_B1 K y
    refine ⟨Algebra.TensorProduct.comm K (Pinch K) (Pinch K) t, ?_⟩
    have hswap : (Algebra.TensorProduct.lift (incl2 K) (incl1 K) fun _ _ => Commute.all _ _).comp
        (Algebra.TensorProduct.comm K (Pinch K) (Pinch K)).toAlgHom =
        Algebra.TensorProduct.lift (incl1 K) (incl2 K) fun _ _ => Commute.all _ _ := by
      ext x <;> simp
    exact (AlgHom.congr_fun hswap t).trans ht
  · -- (true, true): diagonal of wPinch
    refine hfrom (inrV K) (pullback.diagonal (inrV K ≫ wV K)) (isPullback_diag_chart K (inrV K)) ?_
    change IsClosedImmersion (pullback.diagonal (inrV K ≫ wV K))
    rw [inrV_wV]
    exact (inferInstance : IsSeparated (wPinch K)).isClosedImmersion_diagonal

-- The two distinct K-points pV, qV : Spec K ⟶ VScheme K
def ev0Pinch : Pinch K →ₐ[K] K := (ev0 K).comp (Pinch K).val

def ptPinch : SHom (Spec (.of K)) (Spec (.of (Pinch K))) :=
  Spec.map (CommRingCat.ofHom (ev0Pinch K).toRingHom)

def pV : SHom (Spec (.of K)) (VScheme K) := ptPinch K ≫ inlV K
def qV : SHom (Spec (.of K)) (VScheme K) := ptPinch K ≫ inrV K

lemma pV_wV : pV K ≫ wV K = 𝟙 (Spec (.of K)) := by
  rw [pV, Category.assoc, inlV_wV, ptPinch, wPinch, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (ev0Pinch K).toRingHom.comp (algebraMap K (Pinch K)) = RingHom.id K := by
    ext r; simp [ev0Pinch]
  rw [h, CommRingCat.ofHom_id, Spec.map_id]

lemma qV_wV : qV K ≫ wV K = 𝟙 (Spec (.of K)) := by
  rw [qV, Category.assoc, inrV_wV, ptPinch, wPinch, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (ev0Pinch K).toRingHom.comp (algebraMap K (Pinch K)) = RingHom.id K := by
    ext r; simp [ev0Pinch]
  rw [h, CommRingCat.ofHom_id, Spec.map_id]

lemma pV_ne_qV : pV K ≠ qV K := by
  intro h
  have hpt : inlV K (ptPinch K (IsLocalRing.closedPoint K)) =
      inrV K (ptPinch K (IsLocalRing.closedPoint K)) :=
    (Scheme.Hom.comp_apply (ptPinch K) (inlV K) (IsLocalRing.closedPoint K)).symm.trans
      ((congr_arg (fun m : SHom (Spec (.of K)) (VScheme K) => m (IsLocalRing.closedPoint K)) h).trans
        (Scheme.Hom.comp_apply (ptPinch K) (inrV K) (IsLocalRing.closedPoint K)))
  obtain ⟨k, fk1, fk2, z, hz1, -⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff (span (f1Map K) (f2Map K))).mp hpt
  cases k with
  | none =>
    change WidePushoutShape.Hom none (some WalkingPair.left) at fk1
    cases fk1
    have hg1_mem : g1 K ∈ (ptPinch K (IsLocalRing.closedPoint K)).asIdeal := by
      change ev0Pinch K (g1 K) ∈ (IsLocalRing.closedPoint K).asIdeal
      have : ev0Pinch K (g1 K) = 0 := ev0_g1 K
      rw [this]
      exact Ideal.zero_mem _
    rw [← hz1] at hg1_mem
    have hunit : IsUnit (incl1 K (g1 K)) := isUnit_g1B K
    have hmem : incl1 K (g1 K) ∈ z.asIdeal := hg1_mem
    exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem z.asIdeal hmem hunit)
  | some j =>
    cases j with
    | left =>
      change WidePushoutShape.Hom (some WalkingPair.left) (some WalkingPair.right) at fk2
      cases fk2
    | right =>
      change WidePushoutShape.Hom (some WalkingPair.right) (some WalkingPair.left) at fk1
      cases fk1

-- Helper for rewriting morphism equality under appLE
lemma appLE_congr {X Y : Scheme.{u}} {f₁ f₂ : SHom X Y} (h : f₁ = f₂)
    (U : Y.Opens) (V : X.Opens) (e₁ : V ≤ f₁ ⁻¹ᵁ U) (e₂ : V ≤ f₂ ⁻¹ᵁ U) (s : Γ(Y, U)) :
    f₁.appLE U V e₁ s = f₂.appLE U V e₂ s := by
  subst h; rfl

-- Helper: (g ≫ f).appLE U ⊤ = g.appTop ∘ f.appLE U ⊤
lemma appLE_comp_top {X Y Z : Scheme.{u}} (g : SHom X Y) (f : SHom Y Z)
    (U : Z.Opens) (ef : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ U) (egf : (⊤ : X.Opens) ≤ (g ≫ f) ⁻¹ᵁ U)
    (s : Γ(Z, U)) :
    (g ≫ f).appLE U ⊤ egf s = g.appTop (f.appLE U ⊤ ef s) := by
  have h1 := ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE g f U ⊤ ⊤ ef (le_top : (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤)) s
  have hmap : X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤)).op = 𝟙 Γ(X, ⊤) :=
    X.presheaf.map_id (Opposite.op (⊤ : X.Opens))
  have h2 : g.appLE ⊤ ⊤ (le_top : (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤) = g.appTop := by
    change g.appTop ≫ X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤)).op = g.appTop
    rw [hmap, Category.comp_id]
  rw [ConcreteCategory.comp_apply, h2] at h1
  exact h1.symm

private lemma away_pow_frac {R : Type u} [CommRing R]
    (b₀ b a a' : R) (k : ℕ) (m : Submonoid.powers b₀)
    (floc : Localization.Away b₀)
    (hfloc : IsLocalization.mk' (Localization.Away b₀) a m = floc)
    (hk : b₀ ^ k = m.1) (hb_def : b₀ ^ (k + 1) = b) (ha'_def : a * b₀ = a')
    (map_b₀_b : Localization.Away b₀ →+* Localization.Away b)
    (hmap_alg : ∀ r : R, map_b₀_b (algebraMap R (Localization.Away b₀) r) =
      algebraMap R (Localization.Away b) r) :
    map_b₀_b floc =
      algebraMap R (Localization.Away b) a' *
        IsLocalization.Away.invSelf (S := Localization.Away b) b := by
  have hspec : floc * algebraMap R (Localization.Away b₀) (b₀ ^ k) =
      algebraMap R (Localization.Away b₀) a := by
    rw [← hfloc, hk]
    exact IsLocalization.mk'_spec (Localization.Away b₀) a m
  have hspec2 := congr_arg map_b₀_b hspec
  rw [map_mul, hmap_alg, hmap_alg] at hspec2
  have hb_alg : algebraMap R (Localization.Away b) b =
      algebraMap R (Localization.Away b) (b₀ ^ k) * algebraMap R (Localization.Away b) b₀ := by
    rw [← map_mul, ← pow_succ, hb_def]
  have ha'_alg : algebraMap R (Localization.Away b) a' =
      algebraMap R (Localization.Away b) a * algebraMap R (Localization.Away b) b₀ := by
    rw [← map_mul, ha'_def]
  have hspec3 : map_b₀_b floc * algebraMap R (Localization.Away b) b =
      algebraMap R (Localization.Away b) a' := by
    rw [hb_alg, ← mul_assoc, hspec2, ha'_alg]
  calc map_b₀_b floc
      = map_b₀_b floc * (algebraMap R (Localization.Away b) b *
          IsLocalization.Away.invSelf (S := Localization.Away b) b) := by
        rw [IsLocalization.Away.mul_invSelf, mul_one]
    _ = (map_b₀_b floc * algebraMap R (Localization.Away b) b) *
          IsLocalization.Away.invSelf (S := Localization.Away b) b := by ring
    _ = algebraMap R (Localization.Away b) a' *
          IsLocalization.Away.invSelf (S := Localization.Away b) b := by rw [hspec3]

private lemma spec_pull_eval {V : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (g : SHom (Spec (.of R)) V) (h : SHom (Spec (.of S)) V)
    (hcomp : h = Spec.map (CommRingCat.ofHom φ) ≫ g)
    (U : V.Opens) (f : Γ(V, U))
    (hg : (⊤ : (Spec (.of R)).Opens) ≤ g ⁻¹ᵁ U)
    (hh : (⊤ : (Spec (.of S)).Opens) ≤ h ⁻¹ᵁ U) :
    (Scheme.ΓSpecIso (.of S)).hom (h.appLE U ⊤ hh f) =
      φ ((Scheme.ΓSpecIso (.of R)).hom (g.appLE U ⊤ hg f)) := by
  have h2 : h.appLE U ⊤ hh f = (Spec.map (CommRingCat.ofHom φ)).appTop (g.appLE U ⊤ hg f) :=
    (appLE_congr hcomp U ⊤ hh (fun x _ => by rw [← hcomp]; exact hh trivial) f).trans
      (appLE_comp_top (Spec.map (CommRingCat.ofHom φ)) g U hg _ f)
  rw [h2]
  have hnat := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)) (g.appLE U ⊤ hg f)
  simpa only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] using hnat

private lemma exists_frac_from_away {V : Scheme.{u}} {R : Type u} [CommRing R]
    (ev : R →+* K) {ι : SHom (Spec (.of R)) V}
    (U : V.Opens) (hp : (Spec.map (CommRingCat.ofHom ev) ≫ ι) (specKPoint (K := K)) ∈ U) (f : Γ(V, U))
    (b₀ b a a' : R) (k : ℕ) (m : Submonoid.powers b₀)
    (hb₀_ne : ev b₀ ≠ 0)
    (hj₀_mem : ∀ x, (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b₀))) ≫ ι) x ∈ U)
    (hfloc : IsLocalization.mk' (Localization.Away b₀) a m =
      (Scheme.ΓSpecIso (.of (Localization.Away b₀))).hom
        ((Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b₀))) ≫ ι).appLE
          U ⊤ (fun x _ => hj₀_mem x) f))
    (hk : b₀ ^ k = m.1) (hb_def : b₀ ^ (k + 1) = b) (ha'_def : a * b₀ = a') :
    ∃ (_hb : ev b ≠ 0)
      (hj : ∀ x, (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b))) ≫ ι) x ∈ U),
      (Scheme.ΓSpecIso (.of (Localization.Away b))).hom
        ((Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b))) ≫ ι).appLE
          U ⊤ (fun x _ => hj x) f) =
        algebraMap R (Localization.Away b) a' *
          IsLocalization.Away.invSelf (S := Localization.Away b) b ∧
      evalAt (K := K) (Spec.map (CommRingCat.ofHom ev) ≫ ι) U hp f = ev a' / ev b := by
  have hb_ne : ev b ≠ 0 := by
    rw [← hb_def, map_pow]; exact pow_ne_zero _ hb₀_ne
  have hb₀_unit_b : IsUnit (algebraMap R (Localization.Away b) b₀) := by
    have hpow : algebraMap R (Localization.Away b) b₀ ^ (k + 1) =
        algebraMap R (Localization.Away b) b := by rw [← map_pow, hb_def]
    have hu : IsUnit (algebraMap R (Localization.Away b) b) :=
      IsLocalization.Away.algebraMap_isUnit b
    rw [← hpow, pow_succ] at hu
    exact isUnit_of_mul_isUnit_right hu
  let map_b₀_b : Localization.Away b₀ →+* Localization.Away b :=
    IsLocalization.Away.lift (S := Localization.Away b₀) b₀ hb₀_unit_b
  have hmap_alg : ∀ r : R,
      map_b₀_b (algebraMap R (Localization.Away b₀) r) =
        algebraMap R (Localization.Away b) r := fun r =>
    IsLocalization.Away.lift_eq (S := Localization.Away b₀) b₀ hb₀_unit_b r
  have hcomp_j : Spec.map (CommRingCat.ofHom map_b₀_b) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b₀))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext; ext r
    exact hmap_alg r
  have hcomp_jι :
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b))) ≫ ι =
      Spec.map (CommRingCat.ofHom map_b₀_b) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b₀))) ≫ ι) := by
    rw [← Category.assoc, hcomp_j]
  have hj_mem : ∀ x, (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b))) ≫ ι) x ∈ U := by
    intro x
    rw [hcomp_jι, Scheme.Hom.comp_apply]
    exact hj₀_mem _
  have hfloc_b : (Scheme.ΓSpecIso (.of (Localization.Away b))).hom
      ((Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b))) ≫ ι).appLE
        U ⊤ (fun x _ => hj_mem x) f) =
      map_b₀_b ((Scheme.ΓSpecIso (.of (Localization.Away b₀))).hom
        ((Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b₀))) ≫ ι).appLE
          U ⊤ (fun x _ => hj₀_mem x) f)) :=
    spec_pull_eval map_b₀_b _ _ hcomp_jι U f (fun x _ => hj₀_mem x) (fun x _ => hj_mem x)
  have hmap_floc : map_b₀_b ((Scheme.ΓSpecIso (.of (Localization.Away b₀))).hom
        ((Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b₀))) ≫ ι).appLE
          U ⊤ (fun x _ => hj₀_mem x) f)) =
      algebraMap R (Localization.Away b) a' *
        IsLocalization.Away.invSelf (S := Localization.Away b) b :=
    away_pow_frac b₀ b a a' k m _ hfloc hk hb_def ha'_def map_b₀_b hmap_alg
  have hfrac : (Scheme.ΓSpecIso (.of (Localization.Away b))).hom
      ((Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b))) ≫ ι).appLE
        U ⊤ (fun x _ => hj_mem x) f) =
      algebraMap R (Localization.Away b) a' *
        IsLocalization.Away.invSelf (S := Localization.Away b) b :=
    hfloc_b.trans hmap_floc
  let ev_b : Localization.Away b →+* K :=
    IsLocalization.Away.lift (S := Localization.Away b) (g := ev) b
      (isUnit_iff_ne_zero.mpr hb_ne)
  have hev_alg : ∀ r : R,
      ev_b (algebraMap R (Localization.Away b) r) = ev r := fun r =>
    IsLocalization.Away.lift_eq (S := Localization.Away b) (g := ev) b
      (isUnit_iff_ne_zero.mpr hb_ne) r
  have hpt_fac : Spec.map (CommRingCat.ofHom ev_b) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b))) =
      Spec.map (CommRingCat.ofHom ev) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext; ext r
    exact hev_alg r
  have hcomp_pt : Spec.map (CommRingCat.ofHom ev) ≫ ι =
      Spec.map (CommRingCat.ofHom ev_b) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away b))) ≫ ι) := by
    rw [← Category.assoc, hpt_fac]
  have heval : evalAt (K := K) (Spec.map (CommRingCat.ofHom ev) ≫ ι) U hp f = ev a' / ev b := by
    unfold OMA.S_mo_353651_c2.evalAt
    rw [spec_pull_eval ev_b _ _ hcomp_pt U f (fun x _ => hj_mem x)
      (fun x _ => (Subsingleton.elim x (specKPoint (K := K))).symm ▸ hp)]
    rw [hfrac, map_mul, hev_alg]
    have hinv : ev_b (IsLocalization.Away.invSelf (S := Localization.Away b) b) =
        (ev b)⁻¹ := by
      have hm : ev_b (algebraMap R (Localization.Away b) b) *
          ev_b (IsLocalization.Away.invSelf (S := Localization.Away b) b) = 1 := by
        rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
      rw [hev_alg] at hm
      exact eq_inv_of_mul_eq_one_right hm
    rw [hinv, div_eq_mul_inv]
  exact ⟨hb_ne, hj_mem, hfrac, heval⟩

-- Key extraction lemma on one chart (Spec Pinch ⟶ V)
lemma exists_frac_on_chart {ι : SHom (Spec (.of (Pinch K))) (VScheme K)}
    (U : (VScheme K).Opens) (hp : (ptPinch K ≫ ι) (specKPoint (K := K)) ∈ U) (f : Γ(VScheme K, U)) :
    ∃ (a b : Pinch K) (_hb : ev0Pinch K b ≠ 0)
      (hj : ∀ x, (Spec.map (CommRingCat.ofHom (algebraMap (Pinch K) (Localization.Away b))) ≫ ι) x ∈ U),
      (Scheme.ΓSpecIso (.of (Localization.Away b))).hom
        ((Spec.map (CommRingCat.ofHom (algebraMap (Pinch K) (Localization.Away b))) ≫ ι).appLE
          U ⊤ (fun x _ => hj x) f) =
        algebraMap (Pinch K) (Localization.Away b) a *
          IsLocalization.Away.invSelf (S := Localization.Away b) b ∧
      evalAt (K := K) (ptPinch K ≫ ι) U hp f = ev0Pinch K a / ev0Pinch K b := by
  have hpU : ptPinch K (specKPoint (K := K)) ∈ ι ⁻¹ᵁ U := hp
  obtain ⟨_, ⟨_, ⟨b₀ : Pinch K, rfl⟩, rfl⟩, hb₀_mem, hb₀_sub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hpU (ι ⁻¹ᵁ U).isOpen
  have hb₀_ne : ev0Pinch K b₀ ≠ 0 := by
    intro h0
    apply hb₀_mem
    change ev0Pinch K b₀ ∈ (specKPoint (K := K)).asIdeal
    rw [h0]
    exact Ideal.zero_mem _
  have hj₀_mem : ∀ x, (Spec.map (CommRingCat.ofHom (algebraMap (Pinch K) (Localization.Away b₀))) ≫ ι) x ∈ U := by
    intro x
    have hx : Spec.map (CommRingCat.ofHom (algebraMap (Pinch K) (Localization.Away b₀))) x ∈
        PrimeSpectrum.basicOpen b₀ := by
      intro hmem
      exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem x.asIdeal hmem
        (IsLocalization.Away.algebraMap_isUnit b₀))
    exact hb₀_sub hx
  obtain ⟨⟨a, m⟩, hfloc⟩ := IsLocalization.mk'_surjective (Submonoid.powers b₀)
    ((Scheme.ΓSpecIso (.of (Localization.Away b₀))).hom
      ((Spec.map (CommRingCat.ofHom (algebraMap (Pinch K) (Localization.Away b₀))) ≫ ι).appLE
        U ⊤ (fun x _ => hj₀_mem x) f))
  dsimp only at hfloc
  obtain ⟨k, hk⟩ := m.2
  dsimp only at hk
  obtain ⟨hb_ne, hj_mem, hfrac, heval⟩ :=
    exists_frac_from_away K (ev0Pinch K).toRingHom U hp f b₀ (b₀ ^ (k + 1)) a (a * b₀) k m hb₀_ne hj₀_mem hfloc hk rfl rfl
  exact ⟨a * b₀, b₀ ^ (k + 1), hb_ne, hj_mem, hfrac, heval⟩

private lemma pull_eq_on_spec {R₁ R₂ C : Type u} [CommRing R₁] [CommRing R₂] [CommRing C]
    (u₁ : R₁ →+* C) (u₂ : R₂ →+* C)
    (g₁ : SHom (Spec (.of R₁)) (VScheme K)) (g₂ : SHom (Spec (.of R₂)) (VScheme K))
    (U : (VScheme K).Opens) (f : Γ(VScheme K, U))
    (hg₁ : ∀ x, g₁ x ∈ U) (hg₂ : ∀ x, g₂ x ∈ U)
    (hpath : Spec.map (CommRingCat.ofHom u₁) ≫ g₁ = Spec.map (CommRingCat.ofHom u₂) ≫ g₂) :
    u₁ ((Scheme.ΓSpecIso (.of R₁)).hom (g₁.appLE U ⊤ (fun x _ => hg₁ x) f)) =
    u₂ ((Scheme.ΓSpecIso (.of R₂)).hom (g₂.appLE U ⊤ (fun x _ => hg₂ x) f)) := by
  have hnat1 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom u₁))
    (g₁.appLE U ⊤ (fun x _ => hg₁ x) f)
  have hnat2 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom u₂))
    (g₂.appLE U ⊤ (fun x _ => hg₂ x) f)
  have hg₁' : (⊤ : (Spec (.of C)).Opens) ≤ (Spec.map (CommRingCat.ofHom u₁) ≫ g₁) ⁻¹ᵁ U :=
    fun x _ => by
      show (Spec.map (CommRingCat.ofHom u₁) ≫ g₁) x ∈ U
      rw [Scheme.Hom.comp_apply]; exact hg₁ _
  have hg₂' : (⊤ : (Spec (.of C)).Opens) ≤ (Spec.map (CommRingCat.ofHom u₂) ≫ g₂) ⁻¹ᵁ U :=
    fun x _ => by
      show (Spec.map (CommRingCat.ofHom u₂) ≫ g₂) x ∈ U
      rw [Scheme.Hom.comp_apply]; exact hg₂ _
  have h1 := appLE_comp_top (Spec.map (CommRingCat.ofHom u₁)) g₁ U (fun x _ => hg₁ x) hg₁' f
  have h2 := appLE_comp_top (Spec.map (CommRingCat.ofHom u₂)) g₂ U (fun x _ => hg₂ x) hg₂' f
  have hnat1' : u₁ ((Scheme.ΓSpecIso (.of R₁)).hom (g₁.appLE U ⊤ (fun x _ => hg₁ x) f)) =
      (Scheme.ΓSpecIso (.of C)).hom ((Spec.map (CommRingCat.ofHom u₁)).appTop
        (g₁.appLE U ⊤ (fun x _ => hg₁ x) f)) := by
    simpa only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] using hnat1.symm
  have hnat2' : u₂ ((Scheme.ΓSpecIso (.of R₂)).hom (g₂.appLE U ⊤ (fun x _ => hg₂ x) f)) =
      (Scheme.ΓSpecIso (.of C)).hom ((Spec.map (CommRingCat.ofHom u₂)).appTop
        (g₂.appLE U ⊤ (fun x _ => hg₂ x) f)) := by
    simpa only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] using hnat2.symm
  rw [hnat1', hnat2', ← h1, ← h2]
  exact congr_arg (Scheme.ΓSpecIso (.of C)).hom (appLE_congr hpath U ⊤ hg₁' hg₂' f)

-- Main contradiction theorem!
theorem no_separating_function :
    ¬ ∃ (U : (VScheme K).Opens) (hp : pV K (specKPoint (K := K)) ∈ U) (hq : qV K (specKPoint (K := K)) ∈ U)
        (f : Γ(VScheme K, U)),
        evalAt (K := K) (pV K) U hp f ≠ evalAt (K := K) (qV K) U hq f := by
  rintro ⟨U, hp, hq, f, hne⟩
  obtain ⟨a₁, b₁, hb₁_ne, hj₁, hf₁, hev₁⟩ := exists_frac_on_chart K (ι := inlV K) U hp f
  obtain ⟨a₂, b₂, hb₂_ne, hj₂, hf₂, hev₂⟩ := exists_frac_on_chart K (ι := inrV K) U hq f
  -- Compare on C = Localization.Away s over B1Ring K (generalize s to avoid unfolding in isDefEq)
  generalize hs_def : incl1 K b₁ * incl2 K b₂ = s
  let C := Localization.Away s
  have hs_eq : algebraMap (B1Ring K) C s =
      algebraMap (B1Ring K) C (incl1 K b₁) * algebraMap (B1Ring K) C (incl2 K b₂) := by
    rw [← map_mul, hs_def]
  have hu₁ : IsUnit (((algebraMap (B1Ring K) C).comp (incl1 K).toRingHom) b₁) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := C) s
    rw [hs_eq] at h
    exact isUnit_of_mul_isUnit_left h
  have hu₂ : IsUnit (((algebraMap (B1Ring K) C).comp (incl2 K).toRingHom) b₂) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := C) s
    rw [hs_eq] at h
    exact isUnit_of_mul_isUnit_right h
  let u₁ : Localization.Away b₁ →+* C :=
    IsLocalization.Away.lift (S := Localization.Away b₁)
      (g := (algebraMap (B1Ring K) C).comp (incl1 K).toRingHom) b₁ hu₁
  let u₂ : Localization.Away b₂ →+* C :=
    IsLocalization.Away.lift (S := Localization.Away b₂)
      (g := (algebraMap (B1Ring K) C).comp (incl2 K).toRingHom) b₂ hu₂
  have hu₁_alg : ∀ r : Pinch K,
      u₁ (algebraMap (Pinch K) (Localization.Away b₁) r) =
        algebraMap (B1Ring K) C (incl1 K r) := fun r =>
    IsLocalization.Away.lift_eq (S := Localization.Away b₁)
      (g := (algebraMap (B1Ring K) C).comp (incl1 K).toRingHom) b₁ hu₁ r
  have hu₂_alg : ∀ r : Pinch K,
      u₂ (algebraMap (Pinch K) (Localization.Away b₂) r) =
        algebraMap (B1Ring K) C (incl2 K r) := fun r =>
    IsLocalization.Away.lift_eq (S := Localization.Away b₂)
      (g := (algebraMap (B1Ring K) C).comp (incl2 K).toRingHom) b₂ hu₂ r
  let jC := Spec.map (CommRingCat.ofHom (algebraMap (B1Ring K) C))
  have hm₁ : Spec.map (CommRingCat.ofHom u₁) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (Pinch K) (Localization.Away b₁))) = jC ≫ f1Map K := by
    dsimp only [jC]
    rw [f1Map, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext; ext r
    exact hu₁_alg r
  have hm₂ : Spec.map (CommRingCat.ofHom u₂) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (Pinch K) (Localization.Away b₂))) = jC ≫ f2Map K := by
    dsimp only [jC]
    rw [f2Map, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext; ext r
    exact hu₂_alg r
  have hpath : Spec.map (CommRingCat.ofHom u₁) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (Pinch K) (Localization.Away b₁))) ≫ inlV K) =
      Spec.map (CommRingCat.ofHom u₂) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (Pinch K) (Localization.Away b₂))) ≫ inrV K) := by
    rw [← Category.assoc, hm₁, ← Category.assoc, hm₂, Category.assoc, Category.assoc]
    exact congr_arg (jC ≫ ·) (pushout.condition (f := f1Map K) (g := f2Map K))
  -- Pull back f along both equal paths into C!
  have hu_eq := pull_eq_on_spec K u₁ u₂
    (Spec.map (CommRingCat.ofHom (algebraMap (Pinch K) (Localization.Away b₁))) ≫ inlV K)
    (Spec.map (CommRingCat.ofHom (algebraMap (Pinch K) (Localization.Away b₂))) ≫ inrV K)
    U f hj₁ hj₂ hpath
  rw [hf₁, hf₂] at hu_eq
  -- Clear denominators in C and pull back to B1Ring K!
  have hmulC : algebraMap (B1Ring K) C (incl1 K a₁ * incl2 K b₂) =
      algebraMap (B1Ring K) C (incl1 K b₁ * incl2 K a₂) := by
    have h1 : u₁ (algebraMap (Pinch K) (Localization.Away b₁) b₁) = algebraMap (B1Ring K) C (incl1 K b₁) :=
      hu₁_alg b₁
    have h2 : u₂ (algebraMap (Pinch K) (Localization.Away b₂) b₂) = algebraMap (B1Ring K) C (incl2 K b₂) :=
      hu₂_alg b₂
    have ha1 : u₁ (algebraMap (Pinch K) (Localization.Away b₁) a₁) = algebraMap (B1Ring K) C (incl1 K a₁) :=
      hu₁_alg a₁
    have ha2 : u₂ (algebraMap (Pinch K) (Localization.Away b₂) a₂) = algebraMap (B1Ring K) C (incl2 K a₂) :=
      hu₂_alg a₂
    have hinv1 : u₁ (IsLocalization.Away.invSelf (S := Localization.Away b₁) b₁) *
        algebraMap (B1Ring K) C (incl1 K b₁) = 1 := by
      rw [← h1, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    have hinv2 : u₂ (IsLocalization.Away.invSelf (S := Localization.Away b₂) b₂) *
        algebraMap (B1Ring K) C (incl2 K b₂) = 1 := by
      rw [← h2, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    have hm := congr_arg (· * (algebraMap (B1Ring K) C (incl1 K b₁) *
        algebraMap (B1Ring K) C (incl2 K b₂))) hu_eq
    simp only [map_mul, ha1, ha2] at hm ⊢
    calc algebraMap (B1Ring K) C (incl1 K a₁) * algebraMap (B1Ring K) C (incl2 K b₂)
        = algebraMap (B1Ring K) C (incl1 K a₁) *
            (u₁ (IsLocalization.Away.invSelf (S := Localization.Away b₁) b₁) *
              algebraMap (B1Ring K) C (incl1 K b₁)) *
            algebraMap (B1Ring K) C (incl2 K b₂) := by rw [hinv1, mul_one]
      _ = (algebraMap (B1Ring K) C (incl1 K a₁) *
            u₁ (IsLocalization.Away.invSelf (S := Localization.Away b₁) b₁)) *
            (algebraMap (B1Ring K) C (incl1 K b₁) * algebraMap (B1Ring K) C (incl2 K b₂)) := by ring
      _ = (algebraMap (B1Ring K) C (incl2 K a₂) *
            u₂ (IsLocalization.Away.invSelf (S := Localization.Away b₂) b₂)) *
            (algebraMap (B1Ring K) C (incl1 K b₁) * algebraMap (B1Ring K) C (incl2 K b₂)) := hm
      _ = algebraMap (B1Ring K) C (incl1 K b₁) *
            (algebraMap (B1Ring K) C (incl2 K a₂) *
              (u₂ (IsLocalization.Away.invSelf (S := Localization.Away b₂) b₂) *
                algebraMap (B1Ring K) C (incl2 K b₂))) := by ring
      _ = algebraMap (B1Ring K) C (incl1 K b₁) * algebraMap (B1Ring K) C (incl2 K a₂) := by
            rw [hinv2, mul_one]
  -- Since B1Ring K is a domain and s != 0, algebraMap (B1Ring K) C is injective!
  have hs_ne : s ≠ 0 := by
    rw [← hs_def]
    have hb₁_nz : b₁ ≠ 0 := fun h => hb₁_ne (by rw [h, map_zero])
    have hb₂_nz : b₂ ≠ 0 := fun h => hb₂_ne (by rw [h, map_zero])
    exact mul_ne_zero (fun h => hb₁_nz (incl1_injective K (h.trans (map_zero _).symm)))
      (fun h => hb₂_nz (incl2_injective K (h.trans (map_zero _).symm)))
  have hrel : algebraMap (Poly3 K) (B1Ring K) a₁.1 * psiPoly K b₂.1 =
      algebraMap (Poly3 K) (B1Ring K) b₁.1 * psiPoly K a₂.1 := by
    have hsub : Submonoid.powers s ≤ nonZeroDivisors (B1Ring K) := by
      rintro _ ⟨n, rfl⟩
      exact pow_mem (mem_nonZeroDivisors_iff_ne_zero.mpr hs_ne) n
    exact IsLocalization.injective C hsub hmulC
  -- Apply rigidity_theorem!
  have hrig := rigidity_theorem K
    (a₁ := a₁.1) (b₁ := b₁.1) (a₂ := a₂.1) (b₂ := b₂.1)
    hb₁_ne (b₁.2 ▸ hb₁_ne) hb₂_ne (b₂.2 ▸ hb₂_ne) hrel
  apply hne
  have hev₁' : evalAt (K := K) (pV K) U hp f = ev0Pinch K a₁ / ev0Pinch K b₁ := hev₁
  have hev₂' : evalAt (K := K) (qV K) U hq f = ev0Pinch K a₂ / ev0Pinch K b₂ := hev₂
  rw [hev₁', hev₂']
  change ev0 K a₁.1 / ev0 K b₁.1 = ev0 K a₂.1 / ev0 K b₂.1
  rw [a₁.2, b₁.2, a₂.2, b₂.2]
  exact hrig

end SchemeConstruction

end

end OMA.P_mo_353651_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353651_c2.main) := by
  intro h
  exact OMA.P_mo_353651_c2.no_separating_function (ULift ℚ)
    (@h (ULift ℚ) inferInstance
      (OMA.P_mo_353651_c2.VScheme (ULift ℚ))
      (OMA.P_mo_353651_c2.wV (ULift ℚ))
      (OMA.P_mo_353651_c2.isReduced_V (ULift ℚ))
      (OMA.P_mo_353651_c2.isSeparated_wV (ULift ℚ))
      (OMA.P_mo_353651_c2.locallyOfFiniteType_wV (ULift ℚ))
      (OMA.P_mo_353651_c2.quasiCompact_wV (ULift ℚ))
      (OMA.P_mo_353651_c2.pV (ULift ℚ))
      (OMA.P_mo_353651_c2.qV (ULift ℚ))
      (OMA.P_mo_353651_c2.pV_wV (ULift ℚ))
      (OMA.P_mo_353651_c2.qV_wV (ULift ℚ))
      (OMA.P_mo_353651_c2.pV_ne_qV (ULift ℚ)))
