import OMAStatements.S_mo_26365_c3
import Mathlib

/-!
Proof of `OMA.S_mo_26365_c3.main`.

The diagonal-dominance reduction (`Hyp`, `r`, `v`, `T`, `card_T`, `v_lt_one`, and the `n`-step
Banach contraction argument) is adapted from `mo-26365-c2`. We factor out the common contraction
convergence lemma `converges_of_iter_le` and show that both projected Jacobi and projected
Gauss-Seidel satisfy the same coordinatewise `v`-bound under strict or irreducible diagonal
dominance. For symmetric positive-definite matrices, we prove convergence of projected
Gauss-Seidel via monotone descent of the strictly convex quadratic objective
`x ↦ (1 / 2) * (x ⬝ᵥ (A *ᵥ x)) - b ⬝ᵥ x` on the nonnegative orthant and uniqueness of the
fixed point.
-/

namespace OMA.P_mo_26365_c3

open OMA.S_mo_26365_c3 Filter Topology Finset Function

variable {n : ℕ}

/-! ### Part 1: Diagonal dominance framework (adapted from `mo-26365-c2`) -/

/-- Weak dominance together with the chain property (implied by both SDD and IDD). -/
structure Hyp (A : Matrix (Fin n) (Fin n) ℝ) : Prop where
  weak : ∀ i, ∑ j ∈ univ.erase i, |A i j| ≤ |A i i|
  chain : ∀ S : Finset (Fin n), S.Nonempty → ∃ i ∈ S,
    (∑ j ∈ univ.erase i, |A i j| < |A i i|) ∨ ∃ j ∉ S, A i j ≠ 0

theorem hyp_of (A : Matrix (Fin n) (Fin n) ℝ)
    (h : StrictlyDiagDominant A ∨ IrreduciblyDiagDominant A) : Hyp A := by
  rcases h with h | ⟨hw, ⟨i0, hi0⟩, hirr⟩
  · exact ⟨fun i => (h i).le, fun S ⟨i, hi⟩ => ⟨i, hi, Or.inl (h i)⟩⟩
  · refine ⟨hw, fun S hS => ?_⟩
    by_cases hU : S = univ
    · exact ⟨i0, hU ▸ mem_univ _, Or.inl hi0⟩
    · obtain ⟨i, hi, j, hj, hij⟩ := hirr S hS hU
      exact ⟨i, hi, Or.inr ⟨j, hj, hij⟩⟩

theorem diag_ne {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (i : Fin n) : A i i ≠ 0 := by
  obtain ⟨i', hi', hc⟩ := h.chain {i} ⟨i, mem_singleton_self i⟩
  rw [mem_singleton] at hi'
  rw [hi'] at hc
  intro h0
  rcases hc with hc | ⟨j, hj, hij⟩
  · rw [h0, abs_zero] at hc
    exact absurd hc (not_lt.2 (sum_nonneg fun _ _ => abs_nonneg _))
  · have hji : j ∈ univ.erase i :=
      mem_erase.2 ⟨fun e => hj (e ▸ mem_singleton_self _), mem_univ _⟩
    have hw := h.weak i
    rw [h0, abs_zero] at hw
    have hle : |A i j| ≤ ∑ k ∈ univ.erase i, |A i k| :=
      single_le_sum (f := fun k => |A i k|) (fun _ _ => abs_nonneg _) hji
    exact hij (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))

noncomputable def r (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ := |A i j| / |A i i|

theorem r_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : 0 ≤ r A i j :=
  div_nonneg (abs_nonneg _) (abs_nonneg _)

theorem sum_r {A : Matrix (Fin n) (Fin n) ℝ} (i : Fin n) :
    ∑ j ∈ univ.erase i, r A i j = (∑ j ∈ univ.erase i, |A i j|) / |A i i| := by
  rw [sum_div]; rfl

theorem sum_r_le {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (i : Fin n) :
    ∑ j ∈ univ.erase i, r A i j ≤ 1 := by
  rw [sum_r, div_le_one (abs_pos.2 (diag_ne h i))]; exact h.weak i

theorem sum_r_lt {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (i : Fin n)
    (hi : ∑ j ∈ univ.erase i, |A i j| < |A i i|) : ∑ j ∈ univ.erase i, r A i j < 1 := by
  rw [sum_r, div_lt_one (abs_pos.2 (diag_ne h i))]; exact hi

noncomputable def v (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → Fin n → ℝ
  | 0 => fun _ => 1
  | m + 1 => fun i => ∑ j ∈ univ.erase i, r A i j * v A m j

theorem v_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : ∀ m i, 0 ≤ v A m i
  | 0, _ => zero_le_one
  | m + 1, i => sum_nonneg fun j _ => mul_nonneg (r_nonneg A i j) (v_nonneg A m j)

theorem v_le_one {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) : ∀ m i, v A m i ≤ 1
  | 0, _ => le_rfl
  | m + 1, i => by
    show ∑ j ∈ univ.erase i, r A i j * v A m j ≤ 1
    calc ∑ j ∈ univ.erase i, r A i j * v A m j ≤ ∑ j ∈ univ.erase i, r A i j :=
          sum_le_sum fun j _ => mul_le_of_le_one_right (r_nonneg A i j) (v_le_one h m j)
      _ ≤ 1 := sum_r_le h i

theorem v_succ_le {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) : ∀ m i, v A (m + 1) i ≤ v A m i
  | 0, i => v_le_one h 1 i
  | m + 1, i => by
    show ∑ j ∈ univ.erase i, r A i j * v A (m + 1) j ≤ ∑ j ∈ univ.erase i, r A i j * v A m j
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (v_succ_le h m j) (r_nonneg A i j)

theorem v_succ_lt {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (m : ℕ) (i : Fin n)
    (hi : (∑ j ∈ univ.erase i, |A i j| < |A i i|) ∨
      ∃ j ∈ univ.erase i, v A m j < 1 ∧ A i j ≠ 0) : v A (m + 1) i < 1 := by
  show ∑ j ∈ univ.erase i, r A i j * v A m j < 1
  rcases hi with hi | ⟨j, hj, hvj, hAj⟩
  · calc ∑ j ∈ univ.erase i, r A i j * v A m j ≤ ∑ j ∈ univ.erase i, r A i j :=
          sum_le_sum fun j _ => mul_le_of_le_one_right (r_nonneg A i j) (v_le_one h m j)
      _ < 1 := sum_r_lt h i hi
  · have hr : 0 < r A i j := div_pos (abs_pos.2 hAj) (abs_pos.2 (diag_ne h i))
    calc ∑ j ∈ univ.erase i, r A i j * v A m j < ∑ j ∈ univ.erase i, r A i j :=
          sum_lt_sum (fun k _ => mul_le_of_le_one_right (r_nonneg A i k) (v_le_one h m k))
            ⟨j, hj, mul_lt_of_lt_one_right hr hvj⟩
      _ ≤ 1 := sum_r_le h i

noncomputable def T (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : Finset (Fin n) :=
  univ.filter fun i => ¬ v A m i < 1

theorem card_T {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) : ∀ m, (T A m).card ≤ n - m
  | 0 => by simpa using card_le_univ (T A 0)
  | m + 1 => by
    have hsub : T A (m + 1) ⊆ T A m := by
      intro i hi
      simp only [T, mem_filter, mem_univ, true_and, not_lt] at hi ⊢
      exact hi.trans (v_succ_le h m i)
    rcases (T A m).eq_empty_or_nonempty with he | hne
    · rw [he, subset_empty] at hsub; rw [hsub, card_empty]; exact Nat.zero_le _
    · obtain ⟨i, hi, hc⟩ := h.chain (T A m) hne
      have hlt : v A (m + 1) i < 1 := by
        apply v_succ_lt h m i
        rcases hc with hc | ⟨j, hj, hij⟩
        · exact Or.inl hc
        · refine Or.inr ⟨j, mem_erase.2 ⟨fun e => hj (e ▸ hi), mem_univ _⟩, ?_, hij⟩
          simpa [T] using hj
      have hss : T A (m + 1) ⊂ T A m :=
        (ssubset_iff_of_subset hsub).2 ⟨i, hi, by simp [T, hlt]⟩
      have := card_lt_card hss
      have := card_T h m
      omega

theorem v_lt_one {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (i : Fin n) : v A n i < 1 := by
  have h0 : T A n = ∅ := by
    have := card_T h n
    rw [Nat.sub_self, Nat.le_zero, card_eq_zero] at this
    exact this
  by_contra hc
  have : i ∈ T A n := by simp only [T, mem_filter, mem_univ, true_and]; exact hc
  rw [h0] at this; exact absurd this (notMem_empty i)

theorem coord_step_le {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (b x y : Fin n → ℝ) (i : Fin n) :
    |max ((b i - ∑ j ∈ univ.erase i, A i j * x j) / A i i) 0 -
      max ((b i - ∑ j ∈ univ.erase i, A i j * y j) / A i i) 0| ≤
      ∑ j ∈ univ.erase i, r A i j * |x j - y j| := by
  have hpos : 0 < |A i i| := abs_pos.2 (diag_ne h i)
  have e : (b i - ∑ j ∈ univ.erase i, A i j * x j) / A i i -
      (b i - ∑ j ∈ univ.erase i, A i j * y j) / A i i =
      (∑ j ∈ univ.erase i, A i j * (y j - x j)) / A i i := by
    rw [div_sub_div_same]
    congr 1
    rw [show ∑ j ∈ univ.erase i, A i j * (y j - x j) =
        ∑ j ∈ univ.erase i, (A i j * y j - A i j * x j) from
        sum_congr rfl fun _ _ => mul_sub _ _ _, sum_sub_distrib]
    ring
  calc |max ((b i - ∑ j ∈ univ.erase i, A i j * x j) / A i i) 0 -
        max ((b i - ∑ j ∈ univ.erase i, A i j * y j) / A i i) 0|
      ≤ |(b i - ∑ j ∈ univ.erase i, A i j * x j) / A i i -
          (b i - ∑ j ∈ univ.erase i, A i j * y j) / A i i| := abs_max_sub_max_le_abs _ _ _
    _ = |∑ j ∈ univ.erase i, A i j * (y j - x j)| / |A i i| := by rw [e, abs_div]
    _ ≤ (∑ j ∈ univ.erase i, |A i j| * |x j - y j|) / |A i i| := by
        apply div_le_div_of_nonneg_right _ hpos.le
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
        rw [abs_mul, abs_sub_comm]
    _ = ∑ j ∈ univ.erase i, r A i j * |x j - y j| := by
        rw [sum_div]; refine sum_congr rfl fun j _ => ?_; rw [r]; ring

/-- Generic convergence theorem: any map satisfying the coordinatewise `v`-bound converges
from every starting vector. -/
theorem converges_of_iter_le {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A)
    (Φ : (Fin n → ℝ) → Fin n → ℝ)
    (hiter : ∀ (m : ℕ) (x y : Fin n → ℝ) (i : Fin n),
      |Φ^[m] x i - Φ^[m] y i| ≤ dist x y * v A m i)
    (x : Fin n → ℝ) : convergesFrom Φ x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨x, ?_⟩
    have hc : ∀ k, Φ^[k] x = x := fun k => funext fun i => i.elim0
    simp only [hc]
    exact tendsto_const_nhds
  have hdist : ∀ (m : ℕ) (K : ℝ), 0 ≤ K → (∀ i, v A m i ≤ K) →
      ∀ a c : Fin n → ℝ, dist (Φ^[m] a) (Φ^[m] c) ≤ K * dist a c := by
    intro m K hK hv a c
    refine (dist_pi_le_iff (mul_nonneg hK dist_nonneg)).2 fun i => ?_
    rw [Real.dist_eq]
    calc |Φ^[m] a i - Φ^[m] c i| ≤ dist a c * v A m i := hiter m a c i
      _ ≤ dist a c * K := mul_le_mul_of_nonneg_left (hv i) dist_nonneg
      _ = K * dist a c := mul_comm _ _
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  set K := univ.sup' hne (v A n) with hKdef
  have hvK : ∀ i, v A n i ≤ K := fun i => le_sup' (v A n) (mem_univ i)
  have hK1 : K < 1 := (sup'_lt_iff hne).2 fun i _ => v_lt_one h i
  have hK0 : 0 ≤ K := (v_nonneg A n ⟨0, hn⟩).trans (hvK _)
  have hg : ContractingWith (⟨K, hK0⟩ : NNReal) Φ^[n] := by
    refine ⟨(NNReal.coe_lt_coe (r₁ := ⟨K, hK0⟩) (r₂ := 1)).1 hK1,
      LipschitzWith.of_dist_le_mul fun a c => ?_⟩
    exact hdist n K hK0 hvK a c
  set z := ContractingWith.fixedPoint Φ^[n] hg
  have hzn : Φ^[n] z = z := ContractingWith.fixedPoint_isFixedPt hg
  have hz : Φ z = z := by
    have : IsFixedPt Φ^[n] (Φ z) := by
      show Φ^[n] (Φ z) = Φ z
      rw [← iterate_succ_apply, iterate_succ_apply', hzn]
    exact ContractingWith.fixedPoint_unique hg this
  have h1 : ∀ a c : Fin n → ℝ, dist (Φ a) (Φ c) ≤ dist a c := fun a c => by
    have := hdist 1 1 zero_le_one (fun i => v_le_one h 1 i) a c
    simpa using this
  refine ⟨z, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hanti : Antitone fun k => dist (Φ^[k] x) z := by
    refine antitone_nat_of_succ_le fun k => ?_
    show dist (Φ^[k + 1] x) z ≤ dist (Φ^[k] x) z
    rw [iterate_succ_apply']
    calc dist (Φ (Φ^[k] x)) z = dist (Φ (Φ^[k] x)) (Φ z) := by rw [hz]
      _ ≤ dist (Φ^[k] x) z := h1 _ _
  have hsub : Tendsto (fun q => dist (Φ^[n * q] x) z) atTop (𝓝 0) := by
    have := tendsto_iff_dist_tendsto_zero.1 (hg.tendsto_iterate_fixedPoint x)
    refine this.congr fun q => ?_
    rw [iterate_mul]
  refine squeeze_zero (fun k => dist_nonneg) (fun k => hanti (Nat.mul_div_le k n))
    (hsub.comp (Nat.tendsto_div_const_atTop hn.ne'))

/-! ### Part 2: Projected Jacobi under SDD / IDD -/

theorem pj_iter_le {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (b : Fin n → ℝ) :
    ∀ (m : ℕ) (x y : Fin n → ℝ) (i : Fin n),
      |(projection ∘ jacobi A b)^[m] x i - (projection ∘ jacobi A b)^[m] y i| ≤
        dist x y * v A m i
  | 0, x, y, i => by
    simp only [iterate_zero, id_eq, v, mul_one]
    rw [← Real.dist_eq]; exact dist_le_pi_dist x y i
  | m + 1, x, y, i => by
    rw [iterate_succ_apply', iterate_succ_apply']
    refine (coord_step_le h b _ _ i).trans ?_
    show _ ≤ dist x y * ∑ j ∈ univ.erase i, r A i j * v A m j
    rw [mul_sum]
    exact sum_le_sum fun j _ => by
      calc r A i j * |_ - _| ≤ r A i j * (dist x y * v A m j) :=
            mul_le_mul_of_nonneg_left (pj_iter_le h b m x y j) (r_nonneg A i j)
        _ = dist x y * (r A i j * v A m j) := by ring

theorem pj_converges_of_dom {A : Matrix (Fin n) (Fin n) ℝ} (b : Fin n → ℝ)
    (hdom : StrictlyDiagDominant A ∨ IrreduciblyDiagDominant A) (x : Fin n → ℝ) :
    convergesFrom (projection ∘ jacobi A b) x := by
  have h := hyp_of A hdom
  exact converges_of_iter_le h (projection ∘ jacobi A b) (pj_iter_le h b) x

/-! ### Part 3: Projected Gauss-Seidel under SDD / IDD -/

theorem pgsStep_bound {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (b : Fin n → ℝ)
    (m : ℕ) (d : ℝ) (i : Fin n) {x y : Fin n → ℝ}
    (hxy : ∀ j, |x j - y j| ≤ d * v A m j) :
    |pgsStep A b i x i - pgsStep A b i y i| ≤ d * v A (m + 1) i := by
  simp only [pgsStep, Function.update_self]
  refine (coord_step_le h b x y i).trans ?_
  show _ ≤ d * ∑ j ∈ univ.erase i, r A i j * v A m j
  rw [mul_sum]
  exact sum_le_sum fun j _ => by
    calc r A i j * |x j - y j| ≤ r A i j * (d * v A m j) :=
          mul_le_mul_of_nonneg_left (hxy j) (r_nonneg A i j)
      _ = d * (r A i j * v A m j) := by ring

theorem pgs_foldl_bound {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (b : Fin n → ℝ)
    (m : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    ∀ (l : List (Fin n)) (S : Finset (Fin n)) (x y : Fin n → ℝ),
      (∀ j, |x j - y j| ≤ d * v A m j) →
      (∀ j ∈ S, |x j - y j| ≤ d * v A (m + 1) j) →
      (∀ j, |l.foldl (fun z i => pgsStep A b i z) x j -
              l.foldl (fun z i => pgsStep A b i z) y j| ≤ d * v A m j) ∧
      (∀ j, j ∈ S ∨ j ∈ l →
        |l.foldl (fun z i => pgsStep A b i z) x j -
          l.foldl (fun z i => pgsStep A b i z) y j| ≤ d * v A (m + 1) j)
  | [], S, x, y, hxy, hS => by
    refine ⟨hxy, fun j hj => ?_⟩
    rcases hj with hj | hj
    · exact hS j hj
    · simp at hj
  | i :: l, S, x, y, hxy, hS => by
    have hi_new : |pgsStep A b i x i - pgsStep A b i y i| ≤ d * v A (m + 1) i :=
      pgsStep_bound h b m d i hxy
    have hxy' : ∀ j, |pgsStep A b i x j - pgsStep A b i y j| ≤ d * v A m j := by
      intro j
      by_cases hji : j = i
      · subst hji
        exact hi_new.trans (mul_le_mul_of_nonneg_left (v_succ_le h m j) hd)
      · simp only [pgsStep, Function.update_of_ne hji]
        exact hxy j
    have hS' : ∀ j ∈ insert i S, |pgsStep A b i x j - pgsStep A b i y j| ≤ d * v A (m + 1) j := by
      intro j hj
      by_cases hji : j = i
      · subst hji; exact hi_new
      · simp only [pgsStep, Function.update_of_ne hji]
        exact hS j (mem_of_mem_insert_of_ne hj hji)
    have ih := pgs_foldl_bound h b m d hd l (insert i S) (pgsStep A b i x) (pgsStep A b i y) hxy' hS'
    refine ⟨ih.1, fun j hj => ih.2 j ?_⟩
    rcases hj with hj | hj
    · exact Or.inl (mem_insert_of_mem hj)
    · rcases List.mem_cons.1 hj with rfl | hjl
      · exact Or.inl (mem_insert_self j S)
      · exact Or.inr hjl

theorem pgs_iter_le {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (b : Fin n → ℝ) :
    ∀ (m : ℕ) (x y : Fin n → ℝ) (i : Fin n),
      |(projectedGaussSeidel A b)^[m] x i - (projectedGaussSeidel A b)^[m] y i| ≤
        dist x y * v A m i
  | 0, x, y, i => by
    simp only [iterate_zero, id_eq, v, mul_one]
    rw [← Real.dist_eq]; exact dist_le_pi_dist x y i
  | m + 1, x, y, i => by
    rw [iterate_succ_apply', iterate_succ_apply']
    have hrec := pgs_foldl_bound h b m (dist x y) dist_nonneg (List.finRange n) ∅
      ((projectedGaussSeidel A b)^[m] x) ((projectedGaussSeidel A b)^[m] y)
      (pgs_iter_le h b m x y) (fun j hj => absurd hj (notMem_empty j))
    exact hrec.2 i (Or.inr (List.mem_finRange i))

theorem pgs_converges_of_dom {A : Matrix (Fin n) (Fin n) ℝ} (b : Fin n → ℝ)
    (hdom : StrictlyDiagDominant A ∨ IrreduciblyDiagDominant A) (x : Fin n → ℝ) :
    convergesFrom (projectedGaussSeidel A b) x := by
  have h := hyp_of A hdom
  exact converges_of_iter_le h (projectedGaussSeidel A b) (pgs_iter_le h b) x

/-! ### Part 4: Projected Gauss-Seidel under Symmetric Positive-Definiteness -/

/-- The quadratic objective minimized by projected Gauss-Seidel on the nonnegative orthant. -/
noncomputable def quad (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ A.mulVec x) - b ⬝ᵥ x

theorem symm_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (i j : Fin n) :
    A i j = A j i := by
  have h := congr_fun (congr_fun hA.isHermitian j) i
  simpa [Matrix.conjTranspose_apply] using h

theorem quad_sub_update {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b x : Fin n → ℝ)
    (i : Fin n) (t : ℝ) :
    quad A b x - quad A b (Function.update x i t) =
      (x i - t) * (A.mulVec (Function.update x i t) i - b i) +
        (1 / 2 : ℝ) * A i i * (x i - t) ^ 2 := by
  set y := Function.update x i t with hy
  set d := x i - t with hd
  have hx : x = y + d • Pi.single i (1 : ℝ) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [hy, hd]
    · simp [hy, hji]
  have he_dot : ∀ z : Fin n → ℝ, Pi.single i (1 : ℝ) ⬝ᵥ z = z i := by
    intro z
    simp [dotProduct, Pi.single_apply]
  have hdot_e : ∀ z : Fin n → ℝ, z ⬝ᵥ A.mulVec (Pi.single i (1 : ℝ)) = A.mulVec z i := by
    intro z
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine sum_congr rfl fun j _ => ?_
    rw [symm_of_posDef hA j i, mul_comm]
  have heAe : Pi.single i (1 : ℝ) ⬝ᵥ A.mulVec (Pi.single i (1 : ℝ)) = A i i := by
    rw [hdot_e]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hq : x ⬝ᵥ A.mulVec x =
      y ⬝ᵥ A.mulVec y + 2 * d * A.mulVec y i + d ^ 2 * A i i := by
    rw [hx, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      he_dot, hdot_e, heAe]
    simp only [smul_eq_mul]
    ring
  have hb : b ⬝ᵥ x = b ⬝ᵥ y + d * b i := by
    rw [hx, dotProduct_add, dotProduct_smul, dotProduct_comm b (Pi.single i 1), he_dot]
    simp only [smul_eq_mul]
  unfold quad
  rw [hq, hb]
  ring

theorem pgsStep_descent {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b x : Fin n → ℝ)
    (i : Fin n) (hxi : 0 ≤ x i) :
    (1 / 2 : ℝ) * A i i * (x i - pgsStep A b i x i) ^ 2 ≤
      quad A b x - quad A b (pgsStep A b i x) := by
  have hAii : 0 < A i i := hA.diag_pos
  set s := (b i - ∑ j ∈ univ.erase i, A i j * x j) / A i i
  set t := max s 0
  have hpgs : pgsStep A b i x = Function.update x i t := rfl
  have hpgs_i : pgsStep A b i x i = t := by simp [hpgs]
  rw [hpgs_i, hpgs, quad_sub_update hA b x i t]
  have hAy : A.mulVec (Function.update x i t) i - b i = A i i * (t - s) := by
    have hmul : A.mulVec (Function.update x i t) i =
        A i i * t + ∑ j ∈ univ.erase i, A i j * x j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← add_sum_erase _ _ (mem_univ i)]
      congr 1
      · simp
      · refine sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (mem_erase.1 hj).1]
    rw [hmul]
    have hs : A i i * s = b i - ∑ j ∈ univ.erase i, A i j * x j := by
      dsimp only [s]; exact mul_div_cancel₀ _ hAii.ne'
    linarith
  rw [hAy]
  have hterm : 0 ≤ (x i - t) * (A i i * (t - s)) := by
    rcases le_total 0 s with hs0 | hs0
    · have ht : t = s := max_eq_left hs0
      rw [ht, sub_self, mul_zero, mul_zero]
    · have ht : t = 0 := max_eq_right hs0
      rw [ht, sub_zero, zero_sub]
      exact mul_nonneg hxi (mul_nonneg hAii.le (neg_nonneg.2 hs0))
  linarith

theorem pgsStep_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (b x : Fin n → ℝ) (i : Fin n) :
    0 ≤ pgsStep A b i x i := by
  simp [pgsStep]

theorem pgsStep_nonneg_of_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (b : Fin n → ℝ) (i : Fin n)
    {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) : ∀ j, 0 ≤ pgsStep A b i x j := by
  intro j
  by_cases hji : j = i
  · subst hji; exact pgsStep_nonneg b x j
  · simp [pgsStep, Function.update_of_ne hji, hx j]

theorem foldl_pgsStep_eq_of_not_mem (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    ∀ (l : List (Fin n)) (x : Fin n → ℝ) (j : Fin n), j ∉ l →
      l.foldl (fun z i => pgsStep A b i z) x j = x j
  | [], _, _, _ => rfl
  | i :: l, x, j, hj => by
    have hji : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
    have hjl : j ∉ l := fun h => hj (List.mem_cons_of_mem i h)
    rw [List.foldl_cons, foldl_pgsStep_eq_of_not_mem A b l (pgsStep A b i x) j hjl]
    simp [pgsStep, Function.update_of_ne hji]

theorem foldl_pgsStep_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    ∀ (l : List (Fin n)) (S : Finset (Fin n)) (x : Fin n → ℝ),
      (∀ j ∈ S, 0 ≤ x j) →
      ∀ j, j ∈ S ∨ j ∈ l → 0 ≤ l.foldl (fun z i => pgsStep A b i z) x j
  | [], S, x, hS, j, hj => by
    rcases hj with hj | hj
    · exact hS j hj
    · simp at hj
  | i :: l, S, x, hS, j, hj => by
    rw [List.foldl_cons]
    refine foldl_pgsStep_nonneg A b l (insert i S) (pgsStep A b i x) ?_ j ?_
    · intro k hk
      by_cases hki : k = i
      · subst hki; exact pgsStep_nonneg b x k
      · simp only [pgsStep, Function.update_of_ne hki]
        exact hS k (mem_of_mem_insert_of_ne hk hki)
    · rcases hj with hj | hj
      · exact Or.inl (mem_insert_of_mem hj)
      · rcases List.mem_cons.1 hj with rfl | hjl
        · exact Or.inl (mem_insert_self j S)
        · exact Or.inr hjl

theorem pgs_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) (j : Fin n) :
    0 ≤ projectedGaussSeidel A b x j :=
  foldl_pgsStep_nonneg A b (List.finRange n) ∅ x (fun _ h => absurd h (notMem_empty _)) j
    (Or.inr (List.mem_finRange j))

theorem foldl_pgsStep_descent {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : Fin n → ℝ) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ (x : Fin n → ℝ), (∀ j, 0 ≤ x j) →
      ∑ j ∈ l.toFinset,
        (1 / 2 : ℝ) * A j j * (x j - l.foldl (fun z i => pgsStep A b i z) x j) ^ 2 ≤
        quad A b x - quad A b (l.foldl (fun z i => pgsStep A b i z) x)
  | [], _, x, _ => by simp
  | i :: l, hnd, x, hx => by
    obtain ⟨hil, hndl⟩ := List.nodup_cons.1 hnd
    set x₁ := pgsStep A b i x
    set y := l.foldl (fun z k => pgsStep A b k z) x₁
    have hyi : y i = x₁ i := foldl_pgsStep_eq_of_not_mem A b l x₁ i hil
    have h1 : (1 / 2 : ℝ) * A i i * (x i - y i) ^ 2 ≤ quad A b x - quad A b x₁ := by
      rw [hyi]; exact pgsStep_descent hA b x i (hx i)
    have h2 : ∑ j ∈ l.toFinset, (1 / 2 : ℝ) * A j j * (x₁ j - y j) ^ 2 ≤
        quad A b x₁ - quad A b y :=
      foldl_pgsStep_descent hA b l hndl x₁ (pgsStep_nonneg_of_nonneg b i hx)
    have hsum : ∑ j ∈ l.toFinset, (1 / 2 : ℝ) * A j j * (x j - y j) ^ 2 =
        ∑ j ∈ l.toFinset, (1 / 2 : ℝ) * A j j * (x₁ j - y j) ^ 2 := by
      refine sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => hil (h ▸ List.mem_toFinset.1 hj)
      have : x₁ j = x j := by simp [x₁, pgsStep, Function.update_of_ne hji]
      rw [this]
    have hi_not : i ∉ l.toFinset := by simpa using hil
    show ∑ j ∈ (i :: l).toFinset, (1 / 2 : ℝ) * A j j * (x j - y j) ^ 2 ≤
      quad A b x - quad A b y
    rw [List.toFinset_cons, sum_insert hi_not, hsum]
    linarith

theorem pgs_descent {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : Fin n → ℝ)
    {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ∑ j : Fin n, (1 / 2 : ℝ) * A j j * (x j - projectedGaussSeidel A b x j) ^ 2 ≤
      quad A b x - quad A b (projectedGaussSeidel A b x) := by
  have h := foldl_pgsStep_descent hA b (List.finRange n) (List.nodup_finRange n) x hx
  have hfin : (List.finRange n).toFinset = univ := by
    ext j; simp
  simpa [projectedGaussSeidel, hfin] using h

theorem foldl_pgsStep_fixed {A : Matrix (Fin n) (Fin n) ℝ} (b : Fin n → ℝ) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ (y : Fin n → ℝ),
      l.foldl (fun z i => pgsStep A b i z) y = y →
      ∀ j ∈ l, pgsStep A b j y = y
  | [], _, _, _, _, hj => by simp at hj
  | i :: l, hnd, y, hfix, j, hj => by
    obtain ⟨hil, hndl⟩ := List.nodup_cons.1 hnd
    rw [List.foldl_cons] at hfix
    have hyi : pgsStep A b i y i = y i := by
      have h1 := foldl_pgsStep_eq_of_not_mem A b l (pgsStep A b i y) i hil
      have h2 := congr_fun hfix i
      linarith
    have hstep : pgsStep A b i y = y := by
      simp only [pgsStep, Function.update_self] at hyi
      exact Function.update_eq_self_iff.2 hyi
    rw [hstep] at hfix
    rcases List.mem_cons.1 hj with rfl | hjl
    · exact hstep
    · exact foldl_pgsStep_fixed b l hndl y hfix j hjl

theorem pgs_fixed_unique {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : Fin n → ℝ)
    {y₁ y₂ : Fin n → ℝ}
    (h1 : projectedGaussSeidel A b y₁ = y₁) (h2 : projectedGaussSeidel A b y₂ = y₂) :
    y₁ = y₂ := by
  have hcomp : ∀ y : Fin n → ℝ, projectedGaussSeidel A b y = y →
      (∀ i, 0 ≤ y i) ∧ (∀ i, 0 ≤ A.mulVec y i - b i) ∧
      (∀ i, y i * (A.mulVec y i - b i) = 0) := by
    intro y hy
    have hstep : ∀ i, pgsStep A b i y = y := fun i =>
      foldl_pgsStep_fixed b (List.finRange n) (List.nodup_finRange n) y hy i (List.mem_finRange i)
    have hyi : ∀ i, y i = max ((b i - ∑ j ∈ univ.erase i, A i j * y j) / A i i) 0 := fun i => by
      have := congr_fun (hstep i) i
      simpa [pgsStep] using this.symm
    have hAy : ∀ i, A.mulVec y i - b i =
        A i i * (y i - (b i - ∑ j ∈ univ.erase i, A i j * y j) / A i i) := by
      intro i
      have hAii : (A i i) ≠ 0 := hA.diag_pos.ne'
      have hmul : A.mulVec y i = A i i * y i + ∑ j ∈ univ.erase i, A i j * y j := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← add_sum_erase _ _ (mem_univ i)]
      rw [hmul, mul_sub, mul_div_cancel₀ _ hAii]
      ring
    refine ⟨fun i => by rw [hyi i]; exact le_max_right _ _, fun i => ?_, fun i => ?_⟩
    · rw [hAy i]
      refine mul_nonneg hA.diag_pos.le (sub_nonneg.2 ?_)
      rw [hyi i]; exact le_max_left _ _
    · rw [hAy i]
      set s := (b i - ∑ j ∈ univ.erase i, A i j * y j) / A i i
      have hys : y i = max s 0 := hyi i
      rcases le_total 0 s with hs | hs
      · rw [hys, max_eq_left hs, sub_self, mul_zero, mul_zero]
      · rw [hys, max_eq_right hs, zero_mul]
  obtain ⟨h1n, h1r, h1c⟩ := hcomp y₁ h1
  obtain ⟨h2n, h2r, h2c⟩ := hcomp y₂ h2
  by_contra hne
  have hdiff : y₁ - y₂ ≠ 0 := sub_ne_zero.2 hne
  have hpos : 0 < (y₁ - y₂) ⬝ᵥ A.mulVec (y₁ - y₂) := by
    simpa using hA.dotProduct_mulVec_pos hdiff
  have hle : (y₁ - y₂) ⬝ᵥ A.mulVec (y₁ - y₂) ≤ 0 := by
    rw [Matrix.mulVec_sub]
    simp only [dotProduct, Pi.sub_apply]
    refine sum_nonpos fun i _ => ?_
    have heq : (y₁ i - y₂ i) * (A.mulVec y₁ i - A.mulVec y₂ i) =
        y₁ i * (A.mulVec y₁ i - b i) - y₁ i * (A.mulVec y₂ i - b i) -
        y₂ i * (A.mulVec y₁ i - b i) + y₂ i * (A.mulVec y₂ i - b i) := by ring
    rw [heq, h1c i, h2c i]
    have ha : 0 ≤ y₁ i * (A.mulVec y₂ i - b i) := mul_nonneg (h1n i) (h2r i)
    have hb : 0 ≤ y₂ i * (A.mulVec y₁ i - b i) := mul_nonneg (h2n i) (h1r i)
    linarith
  linarith

theorem continuous_pgsStep (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n) :
    Continuous (pgsStep A b i) := by
  refine continuous_pi fun j => ?_
  by_cases hji : j = i
  · subst hji
    have heq : (fun x : Fin n → ℝ => pgsStep A b j x j) =
        fun x => max ((b j - ∑ k ∈ univ.erase j, A j k * x k) / A j j) 0 := by
      funext x; simp [pgsStep]
    rw [heq]
    fun_prop
  · have heq : (fun x : Fin n → ℝ => pgsStep A b i x j) = fun x => x j := by
      funext x; simp [pgsStep, Function.update_of_ne hji]
    rw [heq]
    exact continuous_apply j

theorem continuous_foldl_pgsStep (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    ∀ (l : List (Fin n)), Continuous (fun x => l.foldl (fun z i => pgsStep A b i z) x)
  | [] => continuous_id
  | i :: l => by
    simp only [List.foldl_cons]
    exact (continuous_foldl_pgsStep A b l).comp (continuous_pgsStep A b i)

theorem continuous_pgs (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Continuous (projectedGaussSeidel A b) :=
  continuous_foldl_pgsStep A b (List.finRange n)

theorem quad_coercive {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hn : 0 < n) :
    ∃ c > 0, ∀ x : Fin n → ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ A.mulVec x := by
  have hcont : Continuous (fun x : Fin n → ℝ => x ⬝ᵥ A.mulVec x) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hsne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty := by
    refine ⟨Pi.single ⟨0, hn⟩ (1 : ℝ), ?_⟩
    simp [Pi.norm_single]
  obtain ⟨v0, hv0S, hv0min⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hsne
    hcont.continuousOn
  have hv0_norm : ‖v0‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv0S
  have hv0_ne : v0 ≠ 0 := by intro h0; rw [h0, norm_zero] at hv0_norm; norm_num at hv0_norm
  have hc : 0 < v0 ⬝ᵥ A.mulVec v0 := by simpa using hA.dotProduct_mulVec_pos hv0_ne
  refine ⟨v0 ⬝ᵥ A.mulVec v0, hc, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    set u := ‖x‖⁻¹ • x
    have huS : u ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hxpos.ne']
    have hmin : v0 ⬝ᵥ A.mulVec v0 ≤ u ⬝ᵥ A.mulVec u := hv0min huS
    have hu_eq : u ⬝ᵥ A.mulVec u = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ A.mulVec x) := by
      simp only [u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hu_eq] at hmin
    have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hxpos
    have hmul := mul_le_mul_of_nonneg_left hmin hsq.le
    calc v0 ⬝ᵥ A.mulVec v0 * ‖x‖ ^ 2 = ‖x‖ ^ 2 * (v0 ⬝ᵥ A.mulVec v0) := mul_comm _ _
      _ ≤ ‖x‖ ^ 2 * (‖x‖⁻¹ ^ 2 * (x ⬝ᵥ A.mulVec x)) := hmul
      _ = x ⬝ᵥ A.mulVec x := by field_simp [hxpos.ne']

theorem quad_lower_bound {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : Fin n → ℝ)
    (hn : 0 < n) :
    ∃ c > 0, ∃ C : ℝ, ∀ x : Fin n → ℝ, c * ‖x‖ ^ 2 - C ≤ quad A b x := by
  obtain ⟨c0, hc0, hcoerc⟩ := quad_coercive hA hn
  set B := ∑ i : Fin n, |b i|
  refine ⟨c0 / 4, by linarith, B ^ 2 / c0, fun x => ?_⟩
  have hbx : b ⬝ᵥ x ≤ B * ‖x‖ := by
    calc b ⬝ᵥ x ≤ |b ⬝ᵥ x| := le_abs_self _
      _ = |∑ i : Fin n, b i * x i| := rfl
      _ ≤ ∑ i : Fin n, |b i * x i| := abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |b i| * |x i| := sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i : Fin n, |b i| * ‖x‖ := sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)
              (abs_nonneg _)
      _ = B * ‖x‖ := by rw [← sum_mul]
  have hsq : 0 ≤ (c0 / 4) * (‖x‖ - 2 * B / c0) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have halg : (c0 / 4) * (‖x‖ - 2 * B / c0) ^ 2 =
      (c0 / 4) * ‖x‖ ^ 2 - B * ‖x‖ + B ^ 2 / c0 := by
    field_simp [hc0.ne']; ring
  have hq := hcoerc x
  unfold quad
  linarith

theorem pgs_converges_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (b : Fin n → ℝ)
    (hA : A.PosDef) (x0 : Fin n → ℝ) :
    convergesFrom (projectedGaussSeidel A b) x0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨x0, ?_⟩
    have hc : ∀ k, (projectedGaussSeidel A b)^[k] x0 = x0 := fun k => funext fun i => i.elim0
    simp only [hc]
    exact tendsto_const_nhds
  set Φ := projectedGaussSeidel A b
  set u : ℕ → Fin n → ℝ := fun k => Φ^[k] (Φ x0)
  have hu_step : ∀ k, u (k + 1) = Φ (u k) := fun k => iterate_succ_apply' Φ k (Φ x0)
  have hu_nonneg : ∀ k i, 0 ≤ u k i := by
    intro k i
    cases k with
    | zero => exact pgs_nonneg A b x0 i
    | succ k => rw [hu_step k]; exact pgs_nonneg A b (u k) i
  have hu_desc : ∀ k, ∑ i : Fin n, (1 / 2 : ℝ) * A i i * (u k i - u (k + 1) i) ^ 2 ≤
      quad A b (u k) - quad A b (u (k + 1)) := fun k => by
    rw [hu_step k]
    exact pgs_descent hA b (hu_nonneg k)
  have hq_anti : Antitone (fun k => quad A b (u k)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    have hsum_nn : 0 ≤ ∑ i : Fin n, (1 / 2 : ℝ) * A i i * (u k i - u (k + 1) i) ^ 2 :=
      sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) hA.diag_pos.le) (sq_nonneg _)
    linarith [hu_desc k]
  obtain ⟨c, hc, C, hlb⟩ := quad_lower_bound hA b hn
  have hq_bdd : BddBelow (Set.range (fun k => quad A b (u k))) := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h0 : 0 ≤ c * ‖u k‖ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    linarith [hlb (u k)]
  have hq_tend : Tendsto (fun k => quad A b (u k)) atTop (𝓝 (⨅ k, quad A b (u k))) :=
    tendsto_atTop_ciInf hq_anti hq_bdd
  have hq_diff : Tendsto (fun k => quad A b (u k) - quad A b (u (k + 1))) atTop (𝓝 0) := by
    have h1 := hq_tend.sub (hq_tend.comp (tendsto_add_atTop_nat 1))
    simpa [sub_self] using h1
  have hcoord_diff : ∀ i : Fin n, Tendsto (fun k => |u k i - u (k + 1) i|) atTop (𝓝 0) := by
    intro i
    have hAii : 0 < A i i := hA.diag_pos
    have hsq_tend : Tendsto (fun k => (u k i - u (k + 1) i) ^ 2) atTop (𝓝 0) := by
      have hscale : Tendsto (fun k => (2 / A i i) * (quad A b (u k) - quad A b (u (k + 1))))
          atTop (𝓝 0) := by
        simpa using hq_diff.const_mul (2 / A i i)
      refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) hscale
      have hsingle : (1 / 2 : ℝ) * A i i * (u k i - u (k + 1) i) ^ 2 ≤
          quad A b (u k) - quad A b (u (k + 1)) :=
        (single_le_sum (f := fun j => (1 / 2 : ℝ) * A j j * (u k j - u (k + 1) j) ^ 2)
          (fun j _ => mul_nonneg (mul_nonneg (by norm_num) hA.diag_pos.le) (sq_nonneg _))
          (mem_univ i)).trans (hu_desc k)
      have hmul := mul_le_mul_of_nonneg_left hsingle (div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hAii.le)
      have hsimp : (2 / A i i) * ((1 / 2 : ℝ) * A i i * (u k i - u (k + 1) i) ^ 2) =
          (u k i - u (k + 1) i) ^ 2 := by
        field_simp [hAii.ne']
      linarith
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqrt
  have hdist_step : Tendsto (fun k => dist (u (k + 1)) (u k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcoord_ev : ∀ i : Fin n, ∃ N, ∀ k ≥ N, |u k i - u (k + 1) i| < ε := by
      intro i
      have := (Metric.tendsto_atTop.1 (hcoord_diff i)) ε hε
      rcases this with ⟨N, hN⟩
      exact ⟨N, fun k hk => by simpa [Real.dist_eq, abs_abs] using hN k hk⟩
    choose N hN using hcoord_ev
    refine ⟨univ.sup N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq, abs_sub_comm]
    exact hN i k ((le_sup (mem_univ i)).trans hk)
  set R := Real.sqrt (max ((quad A b (u 0) + C) / c) 0)
  have hu_ball : ∀ k, u k ∈ Metric.closedBall (0 : Fin n → ℝ) R := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle1 : c * ‖u k‖ ^ 2 - C ≤ quad A b (u 0) := (hlb (u k)).trans (hq_anti (Nat.zero_le k))
    have hle2 : ‖u k‖ ^ 2 ≤ (quad A b (u 0) + C) / c := by
      rw [le_div_iff₀ hc]; linarith
    have hle3 : ‖u k‖ ^ 2 ≤ max ((quad A b (u 0) + C) / c) 0 := hle2.trans (le_max_left _ _)
    have := Real.sqrt_le_sqrt hle3
    simpa [Real.sqrt_sq (norm_nonneg _), R] using this
  have hcluster_fix : ∀ (φ : ℕ → ℕ) (z : Fin n → ℝ), StrictMono φ →
      Tendsto (fun m => u (φ m)) atTop (𝓝 z) → Φ z = z := by
    intro φ z hφ hconv
    have hΦ_conv : Tendsto (fun m => Φ (u (φ m))) atTop (𝓝 (Φ z)) :=
      ((continuous_pgs A b).tendsto z).comp hconv
    have hstep_sub : Tendsto (fun m => dist (Φ (u (φ m))) (u (φ m))) atTop (𝓝 0) := by
      have := hdist_step.comp hφ.tendsto_atTop
      exact this.congr fun m => by simp [hu_step]
    have hΦ_to_z : Tendsto (fun m => Φ (u (φ m))) atTop (𝓝 z) := by
      rw [tendsto_iff_dist_tendsto_zero] at hconv ⊢
      refine squeeze_zero (fun _ => dist_nonneg) (fun m => dist_triangle _ (u (φ m)) z) ?_
      simpa using hstep_sub.add hconv
    exact tendsto_nhds_unique hΦ_conv hΦ_to_z
  obtain ⟨y, _, φ, hφ, hφ_conv⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).tendsto_subseq hu_ball
  have hy_fix : Φ y = y := hcluster_fix φ y hφ hφ_conv
  have hu_tend : Tendsto u atTop (𝓝 y) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    choose next hnext_ge hnext_dist using hbad
    let ψ : ℕ → ℕ := Nat.rec (next 0) (fun _ p => next (p + 1))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m => by
      change ψ m < next (ψ m + 1)
      have := hnext_ge (ψ m + 1)
      omega
    have hψ_dist : ∀ m, ε ≤ dist (u (ψ m)) y := by
      intro m
      cases m with
      | zero => exact hnext_dist 0
      | succ m => exact hnext_dist (ψ m + 1)
    obtain ⟨z, _, ρ, hρ, hρ_conv⟩ :=
      (isCompact_closedBall (0 : Fin n → ℝ) R).tendsto_subseq (fun m => hu_ball (ψ m))
    have hz_fix : Φ z = z := hcluster_fix (ψ ∘ ρ) z (hψ_mono.comp hρ) hρ_conv
    have hzy : z = y := pgs_fixed_unique hA b hz_fix hy_fix
    rw [hzy] at hρ_conv
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hρ_conv) ε hε
    have hlt := hM M le_rfl
    have hge := hψ_dist (ρ M)
    exact not_lt.2 hge hlt
  refine ⟨y, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hu_tend.congr fun k => ?_
  show Φ^[k] (Φ x0) = Φ^[k + 1] x0
  rw [iterate_succ_apply]

end OMA.P_mo_26365_c3

open OMA.P_mo_26365_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_26365_c3.main := by
  refine ⟨?_, ?_⟩
  · intro n A b h x
    rcases h with hpd | hdom
    · exact pgs_converges_of_posDef b hpd x
    · exact pgs_converges_of_dom b hdom x
  · intro n A b hdom x
    exact pj_converges_of_dom b hdom x
