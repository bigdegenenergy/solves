import OMAReductions.R_mo_15775_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Elementary proof inside B, with no representation theory.
-- 1. The unitary hypothesis extends to strict contractions (Gardner's argument for Russo-Dye).
-- 2. Positive parts give a nonzero d for which the three relevant quadratic forms are
--    scalar multiples of (star d * d) up to a small relative error.
-- 3. A rotation balances the two columns, and c = l • (x d)(y d)^* is the test contraction.

namespace OMA.P_mo_15775_R1_H1_R1_H1

open Filter Topology

section Unitaries

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

lemma half_sum_of_isUnit (y : B) (hy : IsUnit y) (hn : ‖y‖ ≤ 1) :
    ∃ u₁ ∈ unitary B, ∃ u₂ ∈ unitary B, y = (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ := by
  set p := CFC.abs y with hp
  have hpp : p * p = star y * y := CFC.abs_mul_abs y
  have hpsa : IsSelfAdjoint p := (CFC.abs_nonneg y).isSelfAdjoint
  have hpn : ‖p‖ ≤ 1 := by rw [hp, CFC.norm_abs]; exact hn
  have hpu : IsUnit p := by
    have h1 : IsUnit (p * p) := hpp ▸ hy.star.mul hy
    exact (Commute.isUnit_mul_iff (Commute.refl p)).mp h1 |>.1
  obtain ⟨P, hP⟩ := hpu
  have hPs : star (↑P⁻¹ : B) = ↑P⁻¹ := by
    have : star P = P := by ext; simp [hP, hpsa.star_eq]
    rw [← Units.coe_star, star_inv, this]
  set w : B := y * ↑P⁻¹ with hw
  have hw1 : star w * w = 1 := by
    rw [hw, star_mul, hPs]
    calc (↑P⁻¹ : B) * star y * (y * ↑P⁻¹) = ↑P⁻¹ * (star y * y) * ↑P⁻¹ := by noncomm_ring
      _ = (↑P⁻¹ * ↑P) * (↑P * ↑P⁻¹) := by rw [← hpp, ← hP]; noncomm_ring
      _ = 1 := by simp
  have hwu : IsUnit w := hy.mul (Units.isUnit _)
  have hwU : w ∈ unitary B := by
    refine ⟨hw1, ?_⟩
    obtain ⟨W, hW⟩ := hwu
    have : star w = ↑W⁻¹ := by
      rw [← hW] at hw1 ⊢
      exact (Units.inv_eq_of_mul_eq_one_left hw1).symm
    rw [this, ← hW]; simp
  have hyw : y = w * p := by rw [hw, ← hP, mul_assoc]; simp
  have hv := hpsa.self_add_I_smul_cfcSqrt_sub_sq_mem_unitary p hpn
  have hv' := Unitary.star_mem hv
  refine ⟨_, mul_mem hwU hv, _, mul_mem hwU hv', ?_⟩
  have hs : star (CFC.sqrt (1 - p ^ 2)) = CFC.sqrt (1 - p ^ 2) :=
    (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  rw [← smul_add, ← mul_add, star_add, star_smul, hs, hpsa.star_eq]
  have : p + Complex.I • CFC.sqrt (1 - p ^ 2) + (p + star Complex.I • CFC.sqrt (1 - p ^ 2))
      = (2 : ℝ) • p := by
    rw [two_smul]; simp; abel
  rw [this, mul_smul_comm, smul_smul, ← hyw]; norm_num

lemma mid_mem_hull (c : B) (hc : ‖c‖ < 1) (s : B) (hs : s ∈ convexHull ℝ (unitary B : Set B)) :
    (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • c ∈ convexHull ℝ (unitary B : Set B) := by
  have key : convexHull ℝ (unitary B : Set B) ⊆
      {s | (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • c ∈ convexHull ℝ (unitary B : Set B)} := by
    apply convexHull_min
    · intro u hu
      have hu' : u ∈ unitary B := hu
      have huu : u * star u = 1 := hu'.2
      have hsn : ‖star u * c‖ < 1 := by
        rcases subsingleton_or_nontrivial B with h | h
        · rw [Subsingleton.elim (star u * c) 0]; simp
        · calc ‖star u * c‖ ≤ ‖star u‖ * ‖c‖ := norm_mul_le _ _
            _ = ‖c‖ := by rw [norm_star, CStarRing.norm_of_mem_unitary hu', one_mul]
            _ < 1 := hc
      have h1 : IsUnit (1 + star u * c) := by
        have := isUnit_one_sub_of_norm_lt_one (x := -(star u * c)) (by rwa [norm_neg])
        simpa using this
      have h2 : IsUnit ((1 / 2 : ℝ) • (1 + star u * c)) := by
        have := h1.smul (Units.mk0 (1 / 2 : ℝ) (by norm_num))
        simpa [Units.smul_def] using this
      have h3 : ‖(1 / 2 : ℝ) • (1 + star u * c)‖ ≤ 1 := by
        rcases subsingleton_or_nontrivial B with h | h
        · rw [Subsingleton.elim ((1 / 2 : ℝ) • (1 + star u * c)) 0]; simp
        · rw [norm_smul]
          have := norm_add_le (1 : B) (star u * c)
          rw [CStarRing.norm_one] at this
          rw [Real.norm_of_nonneg (by norm_num)]
          linarith
      obtain ⟨u₁, h₁, u₂, h₂, he⟩ := half_sum_of_isUnit _ h2 h3
      have he' : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • c =
          (1 / 2 : ℝ) • (u * u₁) + (1 / 2 : ℝ) • (u * u₂) := by
        calc _ = u * ((1 / 2 : ℝ) • (1 + star u * c)) := by
              rw [mul_smul_comm, mul_add, ← mul_assoc, huu, mul_one, one_mul, smul_add]
          _ = _ := by rw [he, mul_add, mul_smul_comm, mul_smul_comm]
      show _ ∈ _
      rw [Set.mem_ofPred_eq, he']
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (mul_mem hu' h₁))
        (subset_convexHull ℝ _ (mul_mem hu' h₂)) (by norm_num) (by norm_num) (by norm_num)
    · intro s hs t ht p q hp hq hpq
      rw [Set.mem_ofPred_eq] at hs ht ⊢
      have := convex_convexHull ℝ (unitary B : Set B) hs ht hp hq hpq
      convert this using 1
      obtain rfl : q = 1 - p := by linarith
      module
  exact key hs

lemma contraction_bound (x y : B) (t : ℝ)
    (h : ∀ u ∈ unitary B, ‖x + u * y‖ ≤ t) (c : B) (hc : ‖c‖ < 1) : ‖x + c * y‖ ≤ t := by
  have hK : convexHull ℝ (unitary B : Set B) ⊆ {c | ‖x + c * y‖ ≤ t} := by
    refine convexHull_min (fun u hu => h u hu) ?_
    intro a ha b hb p q hp hq hpq
    replace ha : ‖x + a * y‖ ≤ t := ha
    replace hb : ‖x + b * y‖ ≤ t := hb
    show ‖x + (p • a + q • b) * y‖ ≤ t
    have : x + (p • a + q • b) * y = p • (x + a * y) + q • (x + b * y) := by
      have hx : x = (p + q) • x := by rw [hpq, one_smul]
      rw [add_mul, smul_mul_assoc, smul_mul_assoc]
      nth_rewrite 1 [hx]
      module
    rw [this]
    calc _ ≤ ‖p • (x + a * y)‖ + ‖q • (x + b * y)‖ := norm_add_le _ _
      _ = p * ‖x + a * y‖ + q * ‖x + b * y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
      _ ≤ p * t + q * t := by gcongr
      _ = t := by rw [← add_mul, hpq, one_mul]
  have hseq : ∀ n : ℕ, c + ((1 / 2 : ℝ) ^ n) • (1 - c) ∈ convexHull ℝ (unitary B : Set B) := by
    intro n
    induction n with
    | zero => simpa using subset_convexHull ℝ _ (one_mem (unitary B))
    | succ n ih =>
      have := mid_mem_hull c hc _ ih
      convert this using 1
      rw [pow_succ]
      module
  have hlim : Tendsto (fun n : ℕ => c + ((1 / 2 : ℝ) ^ n) • (1 - c)) atTop (𝓝 c) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).smul_const (1 - c)
    simpa using h0.const_add c
  have hcl : IsClosed {c : B | ‖x + c * y‖ ≤ t} :=
    isClosed_le (by fun_prop) continuous_const
  exact hcl.mem_of_tendsto hlim (Eventually.of_forall fun n => hK (hseq n))

end Unitaries

section Cut

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

lemma pos_cut (W : B) (hW : IsSelfAdjoint W) (hn : ¬ W ≤ 0) :
    ∃ h : B, W * h ≠ 0 ∧ 0 ≤ star h * W * h := by
  have hp0 : (0 : B) ≤ W⁺ := CFC.posPart_nonneg W
  have hs : star (W⁺) = W⁺ := hp0.isSelfAdjoint.star_eq
  have hd : W⁺ - W⁻ = W := CFC.posPart_sub_negPart W hW
  have hm : W⁻ * W⁺ = 0 := CFC.negPart_mul_posPart W
  have he : W * W⁺ = W⁺ * W⁺ := by
    nth_rewrite 1 [← hd]; rw [sub_mul, hm, sub_zero]
  refine ⟨W⁺, ?_, ?_⟩
  · intro h0
    rw [he] at h0
    have : star (W⁺) * W⁺ = 0 := by rw [hs]; exact h0
    have h1 : W⁺ = 0 := CStarRing.star_mul_self_eq_zero_iff _ |>.mp this
    exact hn ((CFC.posPart_eq_zero_iff W hW).mp h1)
  · rw [mul_assoc, he, ← mul_assoc]
    have := star_left_conjugate_nonneg hp0 (W⁺)
    exact this

lemma conj_le {f T S : B} (h : star f * T * f ≤ star f * S * f) (g : B) :
    star (f * g) * T * (f * g) ≤ star (f * g) * S * (f * g) := by
  have := star_left_conjugate_le_conjugate h g
  simpa only [star_mul, mul_assoc] using this

/-- Relative scalar form of a self-adjoint element after a cut. -/
lemma scalar_cut (T f : B) (hT : IsSelfAdjoint T) (hf : f ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ (t : ℝ) (h : B), f * h ≠ 0 ∧
      star (f * h) * (t • (1 : B)) * (f * h) ≤ star (f * h) * T * (f * h) ∧
      star (f * h) * T * (f * h) ≤ star (f * h) * ((t + ε) • (1 : B)) * (f * h) := by
  let S : Set ℝ := {t | star f * T * f ≤ star f * (t • (1 : B)) * f}
  have hne : S.Nonempty := by
    refine ⟨‖T‖, ?_⟩
    have := star_left_conjugate_le_conjugate (hT.le_algebraMap_norm_self) f
    simpa only [S, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one] using this
  have hq : (0 : B) ≤ star f * f := star_mul_self_nonneg f
  have hq0 : star f * f ≠ 0 := fun h => hf (CStarRing.star_mul_self_eq_zero_iff _ |>.mp h)
  have hbd : BddBelow S := by
    refine ⟨-‖T‖, ?_⟩
    intro t ht
    by_contra! hlt
    have h1 := star_left_conjugate_le_conjugate (hT.neg_algebraMap_norm_le_self) f
    have h2 : star f * (-(algebraMap ℝ B ‖T‖)) * f ≤ star f * (t • (1 : B)) * f := h1.trans ht
    have h3 : (0 : B) ≤ (t + ‖T‖) • (star f * f) := by
      have := sub_nonneg.mpr h2
      convert this using 1
      rw [Algebra.algebraMap_eq_smul_one]
      simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_one]
      module
    have h4 : (0 : B) ≤ (-(t + ‖T‖)) • (star f * f) := smul_nonneg (by linarith) hq
    have h5 : (t + ‖T‖) • (star f * f) = 0 := by
      refine le_antisymm ?_ h3
      rw [neg_smul] at h4
      exact neg_nonneg.mp h4
    rcases smul_eq_zero.mp h5 with h | h
    · linarith
    · exact hq0 h
  obtain ⟨t₁, ht₁, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf S < sInf S + ε by linarith)
  have hnot : t₁ - ε ∉ S := fun h => by have := csInf_le hbd h; linarith
  let W := star f * (T - (t₁ - ε) • (1 : B)) * f
  have hWe : W = star f * T * f - star f * ((t₁ - ε) • (1 : B)) * f := by
    simp only [W, mul_sub, sub_mul]
  have hone : IsSelfAdjoint ((t₁ - ε) • (1 : B)) := (IsSelfAdjoint.all _).smul (IsSelfAdjoint.one B)
  have hWs : IsSelfAdjoint W := (hT.sub hone).conjugate' f
  obtain ⟨h, h0, hh⟩ := pos_cut W hWs (by
    intro hle
    rw [hWe] at hle
    exact hnot (sub_nonpos.mp hle))
  refine ⟨t₁ - ε, h, ?_, ?_, ?_⟩
  · intro hz
    apply h0
    simp only [W, mul_assoc, hz, mul_zero]
  · rw [hWe, mul_sub, sub_mul, sub_nonneg] at hh
    simpa only [star_mul, mul_assoc] using hh
  · rw [sub_add_cancel]
    exact conj_le ht₁ h

lemma top_cut (P : B) (hP : 0 ≤ P) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ ‖P‖) :
    ∃ f : B, f ≠ 0 ∧ star f * ((‖P‖ - ε) • (1 : B)) * f ≤ star f * P * f := by
  have hs : IsSelfAdjoint (P - (‖P‖ - ε) • (1 : B)) :=
    hP.isSelfAdjoint.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one B))
  obtain ⟨h, h0, hh⟩ := pos_cut _ hs (by
    intro hle
    have h1 : P ≤ algebraMap ℝ B (‖P‖ - ε) := by
      rw [Algebra.algebraMap_eq_smul_one]; exact sub_nonpos.mp hle
    have := (CStarAlgebra.norm_le_iff_le_algebraMap P (by linarith) hP).mpr h1
    linarith)
  refine ⟨h, ?_, ?_⟩
  · rintro rfl; simp at h0
  · rw [mul_sub, sub_mul, sub_nonneg] at hh
    exact hh

lemma scaled_error {q E : B} {ε C : ℝ} (h0 : 0 ≤ E) (h1 : E ≤ ε • q)
    (hC : -1 ≤ C) (hC' : C ≤ 1) : -(ε • q) ≤ C • E ∧ C • E ≤ ε • q := by
  have h2 : 0 ≤ ε • q - E := sub_nonneg.mpr h1
  constructor
  · rw [← sub_nonneg]
    have : 0 ≤ (ε • q - E) + (1 + C) • E := add_nonneg h2 (smul_nonneg (by linarith) h0)
    convert this using 1
    module
  · rw [← sub_nonneg]
    have : 0 ≤ (ε • q - E) + (1 - C) • E := add_nonneg h2 (smul_nonneg (by linarith) h0)
    convert this using 1
    module

lemma final_bound [Nontrivial B] (x y d : B) (α β l t : ℝ) (hα : 0 < α) (hβ : 0 < β) (hl : 0 < l)
    (hlβ : l * β < 1) (hd : ‖d‖ = 1)
    (H : ∀ c : B, ‖c‖ < 1 → ‖x + c * y‖ ≤ t)
    (hx1 : α • (star d * d) ≤ star (x * d) * (x * d))
    (hx2 : star (x * d) * (x * d) ≤ β • (star d * d))
    (hy1 : α • (star d * d) ≤ star (y * d) * (y * d))
    (hy2 : star (y * d) * (y * d) ≤ β • (star d * d)) :
    α / β * (α * (1 + l * α) ^ 2) ≤ t ^ 2 := by
  set X := x * d with hX
  set Y := y * d with hY
  set q := star d * d with hq
  have hq0 : 0 ≤ q := star_mul_self_nonneg d
  have hqn : ‖q‖ = 1 := by rw [hq, CStarRing.norm_star_mul_self, hd, one_mul]
  have nb (Z : B) (hZ : star Z * Z ≤ β • q) : ‖Z‖ * ‖Z‖ ≤ β := by
    rw [← CStarRing.norm_star_mul_self]
    have := CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg Z) hZ
    rwa [norm_smul, hqn, mul_one, Real.norm_of_nonneg hβ.le] at this
  have hXn := nb X hx2
  have hYn := nb Y hy2
  have hXY : ‖X‖ * ‖Y‖ ≤ β := by nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]
  have hc : ‖l • (X * star Y)‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    have : ‖X * star Y‖ ≤ β := (norm_mul_le _ _).trans (by rwa [norm_star])
    nlinarith
  have h1 := H _ hc
  set G := star Y * Y with hG
  have hG0 : 0 ≤ G := star_mul_self_nonneg Y
  have hGs : star G = G := hG0.isSelfAdjoint.star_eq
  set R := 1 + l • G with hR
  have hRs : star R = R := by rw [hR, star_add, star_one, star_smul, hGs]; simp
  have hZ : (x + l • (X * star Y) * y) * d = X * R := by
    rw [hR, mul_add, mul_one, add_mul, ← hX]
    congr 1
    rw [hG, hY]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  have h2 : ‖X * R‖ ≤ t := by
    rw [← hZ]
    exact (norm_mul_le _ _).trans (by rwa [hd, mul_one])
  have h3 : (α / β) • (star R * G * R) ≤ star (X * R) * (X * R) := by
    have e1 : (α / β) • G ≤ α • q := by
      have := smul_le_smul_of_nonneg_left hy2 (show (0 : ℝ) ≤ α / β by positivity)
      rwa [smul_smul, div_mul_cancel₀ _ hβ.ne'] at this
    have e2 := star_left_conjugate_le_conjugate (e1.trans hx1) R
    simpa only [star_mul, mul_assoc, mul_smul_comm, smul_mul_assoc] using e2
  have hW0 : 0 ≤ star R * G * R := star_left_conjugate_nonneg hG0 R
  have h4 : α / β * ‖star R * G * R‖ ≤ t ^ 2 := by
    have := CStarAlgebra.norm_le_norm_of_nonneg_of_le
      (smul_nonneg (show (0 : ℝ) ≤ α / β by positivity) hW0) h3
    rw [norm_smul, Real.norm_of_nonneg (by positivity), CStarRing.norm_star_mul_self] at this
    nlinarith [norm_nonneg (X * R)]
  have hγ : α ≤ ‖G‖ := by
    have := CStarAlgebra.norm_le_norm_of_nonneg_of_le (smul_nonneg hα.le hq0) hy1
    rwa [norm_smul, hqn, mul_one, Real.norm_of_nonneg hα.le] at this
  have hspec : ‖G‖ * (1 + l * ‖G‖) ^ 2 ≤ ‖star R * G * R‖ := by
    have hm : ‖G‖ ∈ spectrum ℝ G := CStarAlgebra.norm_mem_spectrum_of_nonneg hG0
    let p : Polynomial ℝ := (1 + Polynomial.C l * Polynomial.X) * Polynomial.X *
      (1 + Polynomial.C l * Polynomial.X)
    have hp : Polynomial.aeval G p = star R * G * R := by
      rw [hRs]
      simp [p, hR, Algebra.smul_def]
    have h5 := spectrum.subset_polynomial_aeval G p ⟨‖G‖, hm, rfl⟩
    rw [hp] at h5
    have h6 := spectrum.norm_le_norm_of_mem h5
    have h7 : Polynomial.eval ‖G‖ p = ‖G‖ * (1 + l * ‖G‖) ^ 2 := by
      simp [p]; ring
    simp only [h7] at h6
    exact (le_abs_self _).trans h6
  have h8 : α * (1 + l * α) ^ 2 ≤ ‖G‖ * (1 + l * ‖G‖) ^ 2 := by gcongr
  calc _ ≤ α / β * ‖star R * G * R‖ := by
        apply mul_le_mul_of_nonneg_left (h8.trans hspec); positivity
    _ ≤ _ := h4

end Cut

lemma balance (t₁ t₂ : ℝ) : ∃ r s : ℝ, r ^ 2 + s ^ 2 = 1 ∧
    (r ^ 2 - s ^ 2) * t₁ + (2 * r * s) * t₂ = 0 := by
  let z : ℂ := ⟨-t₂, t₁⟩
  refine ⟨Real.cos (z.arg / 2), Real.sin (z.arg / 2), Real.cos_sq_add_sin_sq _, ?_⟩
  have h1 : Real.cos (z.arg / 2) ^ 2 - Real.sin (z.arg / 2) ^ 2 = Real.cos z.arg := by
    rw [← Real.cos_two_mul']; congr 1; ring
  have h2 : 2 * Real.cos (z.arg / 2) * Real.sin (z.arg / 2) = Real.sin z.arg := by
    rw [mul_right_comm, ← Real.sin_two_mul]; congr 1; ring
  rw [h1, h2]
  have h3 : ‖z‖ * Real.cos z.arg = -t₂ := Complex.norm_mul_cos_arg z
  have h4 : ‖z‖ * Real.sin z.arg = t₁ := Complex.norm_mul_sin_arg z
  rw [← h4]
  have h5 : t₂ = -(‖z‖ * Real.cos z.arg) := by rw [h3, neg_neg]
  rw [h5]; ring

lemma choose_eps (M : ℝ) (hM : 1 < M) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧
    2 < ((M - 3 * ε) / 2) / ((M + 2 * ε) / 2) * (((M - 3 * ε) / 2) *
      (1 + ((1 - ε) / ((M + 2 * ε) / 2)) * ((M - 3 * ε) / 2)) ^ 2) := by
  let F : ℝ → ℝ := fun ε => ((M - 3 * ε) / 2) / ((M + 2 * ε) / 2) * (((M - 3 * ε) / 2) *
      (1 + ((1 - ε) / ((M + 2 * ε) / 2)) * ((M - 3 * ε) / 2)) ^ 2)
  have hF : ContinuousAt F 0 := by
    have : (M + 2 * (0 : ℝ)) / 2 ≠ 0 := by simp; linarith
    fun_prop (disch := assumption)
  have hF0 : F 0 = 2 * M := by
    simp only [F]
    have : M ≠ 0 := by linarith
    field_simp
    ring
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 < F ε :=
    (hF.eventually (lt_mem_nhds (by rw [hF0]; linarith))).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ε, h, h'⟩ := (h1.and h2).exists
  exact ⟨ε, h'.1, h'.2, h⟩

set_option maxHeartbeats 1000000 in
theorem core {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (a b : B)
    (h : ∀ r s : ℝ, r ^ 2 + s ^ 2 = 1 → ∀ v : B, star v * v = 1 → v * star v = 1 →
      ‖(r • a + s • b) + star v * (r • b - s • a)‖ ^ 2 ≤ 2) :
    ‖star a * a + star b * b‖ ≤ 1 := by
  by_contra! hM
  have : Nontrivial B := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    rw [Subsingleton.elim (star a * a + star b * b) 0, norm_zero] at hM
    linarith
  set P := star a * a + star b * b with hPdef
  set M := ‖P‖ with hMdef
  have hP0 : 0 ≤ P := add_nonneg (star_mul_self_nonneg a) (star_mul_self_nonneg b)
  obtain ⟨ε, hε, hε4, hF⟩ := choose_eps M hM
  obtain ⟨f, hf, hPf⟩ := top_cut P hP0 ε hε (by linarith)
  have hT1 : IsSelfAdjoint (star a * a - star b * b) :=
    (IsSelfAdjoint.star_mul_self a).sub (IsSelfAdjoint.star_mul_self b)
  have hT2 : IsSelfAdjoint (star a * b + star b * a) := by
    rw [isSelfAdjoint_iff]; simp [add_comm]
  obtain ⟨t₁, h₁, hf1, l1, u1⟩ := scalar_cut _ f hT1 hf ε hε
  obtain ⟨t₂, h₂, hf2, l2, u2⟩ := scalar_cut _ (f * h₁) hT2 hf1 ε hε
  have lP := conj_le (conj_le hPf h₁) h₂
  replace l1 := conj_le l1 h₂
  replace u1 := conj_le u1 h₂
  set e := f * h₁ * h₂ with he
  have hen : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr hf2
  let g : B := ‖e‖⁻¹ • 1
  replace lP := conj_le lP g
  replace l1 := conj_le l1 g
  replace u1 := conj_le u1 g
  replace l2 := conj_le l2 g
  replace u2 := conj_le u2 g
  have hd : ‖e * g‖ = 1 := by
    simp only [g, mul_smul_comm, mul_one, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hen
  set d := e * g with hddef
  have uP : star d * P * d ≤ star d * (M • (1 : B)) * d := by
    have := star_left_conjugate_le_conjugate (hP0.isSelfAdjoint.le_algebraMap_norm_self) d
    simpa only [Algebra.algebraMap_eq_smul_one] using this
  simp only [mul_smul_comm, smul_mul_assoc, mul_one] at lP l1 u1 l2 u2 uP
  set q := star d * d with hq
  have hq0 : 0 ≤ q := star_mul_self_nonneg d
  obtain ⟨r, s, hrs, hbal⟩ := balance t₁ t₂
  set C := r ^ 2 - s ^ 2 with hC
  set S := 2 * r * s with hS
  have hC1 : -1 ≤ C := by nlinarith [sq_nonneg r, sq_nonneg s]
  have hC2 : C ≤ 1 := by nlinarith [sq_nonneg r, sq_nonneg s]
  have hS1 : -1 ≤ S := by nlinarith [sq_nonneg (r + s)]
  have hS2 : S ≤ 1 := by nlinarith [sq_nonneg (r - s)]
  set T1 := star d * (star a * a - star b * b) * d with hT1d
  set T2 := star d * (star a * b + star b * a) * d with hT2d
  set Q := star d * P * d with hQ
  obtain ⟨e1, e2⟩ := scaled_error (q := q) (E := T1 - t₁ • q) (ε := ε) (sub_nonneg.mpr l1)
    (by rw [sub_le_iff_le_add, ← add_smul, add_comm ε]; exact u1) hC1 hC2
  obtain ⟨e3, e4⟩ := scaled_error (q := q) (E := T2 - t₂ • q) (ε := ε) (sub_nonneg.mpr l2)
    (by rw [sub_le_iff_le_add, ← add_smul, add_comm ε]; exact u2) hS1 hS2
  have hsum : C • (T1 - t₁ • q) + S • (T2 - t₂ • q) = C • T1 + S • T2 := by
    have : (C * t₁ + S * t₂) • q = 0 := by rw [hbal, zero_smul]
    calc _ = C • T1 + S • T2 - (C * t₁ + S * t₂) • q := by module
      _ = _ := by rw [this, sub_zero]
  have dl := add_le_add e1 e3
  have du := add_le_add e2 e4
  rw [hsum] at dl du
  let x := r • a + s • b
  let y := r • b - s • a
  have hr : r ^ 2 = (1 + C) / 2 := by rw [hC]; linarith
  have hs' : s ^ 2 = (1 - C) / 2 := by rw [hC]; linarith
  have xe : star (x * d) * (x * d) = (1 / 2 : ℝ) • (Q + (C • T1 + S • T2)) := by
    have e0 : star x * x = (r ^ 2) • (star a * a) + (s ^ 2) • (star b * b)
        + (r * s) • (star a * b + star b * a) := by
      simp only [x, star_add, star_smul, star_trivial, add_mul, mul_add, smul_mul_assoc,
        mul_smul_comm]
      module
    have e0' : star x * x = (1 / 2 : ℝ) • (P + (C • (star a * a - star b * b)
        + S • (star a * b + star b * a))) := by
      rw [e0, hr, hs', hPdef, hS]; module
    calc _ = star d * (star x * x) * d := by rw [star_mul]; simp only [mul_assoc]
      _ = _ := by
        rw [e0', hQ, hT1d, hT2d]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have ye : star (y * d) * (y * d) = (1 / 2 : ℝ) • (Q - (C • T1 + S • T2)) := by
    have e0 : star y * y = (r ^ 2) • (star b * b) + (s ^ 2) • (star a * a)
        - (r * s) • (star a * b + star b * a) := by
      simp only [y, star_sub, star_smul, star_trivial, sub_mul, mul_sub, smul_mul_assoc,
        mul_smul_comm]
      module
    have e0' : star y * y = (1 / 2 : ℝ) • (P - (C • (star a * a - star b * b)
        + S • (star a * b + star b * a))) := by
      rw [e0, hr, hs', hPdef, hS]; module
    calc _ = star d * (star y * y) * d := by rw [star_mul]; simp only [mul_assoc]
      _ = _ := by
        rw [e0', hQ, hT1d, hT2d]
        simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  set D := C • T1 + S • T2 with hD
  have hεq : 0 ≤ ε • q := smul_nonneg hε.le hq0
  have half {u v : B} (huv : u ≤ v) : (1 / 2 : ℝ) • u ≤ (1 / 2 : ℝ) • v :=
    smul_le_smul_of_nonneg_left huv (by norm_num)
  have hxl : ((M - 3 * ε) / 2) • q ≤ star (x * d) * (x * d) := by
    rw [xe]
    have := half (add_le_add lP dl)
    convert this using 1
    module
  have hxu : star (x * d) * (x * d) ≤ ((M + 2 * ε) / 2) • q := by
    rw [xe]
    have := half (add_le_add uP du)
    convert this using 1
    module
  have hyl : ((M - 3 * ε) / 2) • q ≤ star (y * d) * (y * d) := by
    rw [ye]
    have := half (sub_le_sub lP du)
    convert this using 1
    module
  have hyu : star (y * d) * (y * d) ≤ ((M + 2 * ε) / 2) • q := by
    rw [ye]
    have := half (sub_le_sub uP dl)
    convert this using 1
    module
  have hβ : 0 < (M + 2 * ε) / 2 := by linarith
  have H : ∀ c : B, ‖c‖ < 1 → ‖x + c * y‖ ≤ Real.sqrt 2 := by
    apply contraction_bound
    intro u hu
    apply Real.le_sqrt_of_sq_le
    have := h r s hrs (star u) (by rw [star_star]; exact hu.2) (by rw [star_star]; exact hu.1)
    rwa [star_star] at this
  have hfin := final_bound x y d ((M - 3 * ε) / 2) ((M + 2 * ε) / 2)
    ((1 - ε) / ((M + 2 * ε) / 2)) (Real.sqrt 2) (by linarith) hβ
    (div_pos (by linarith) hβ) (by rw [div_mul_cancel₀ _ hβ.ne']; linarith) hd H hxl hxu hyl hyu
  rw [Real.sq_sqrt (by norm_num)] at hfin
  linarith

end OMA.P_mo_15775_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_15775_R1_H1_R1.H1 := by
  intro B _ a b _ h
  letI : PartialOrder B := CStarAlgebra.spectralOrder B
  letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  exact OMA.P_mo_15775_R1_H1_R1_H1.core a b h
