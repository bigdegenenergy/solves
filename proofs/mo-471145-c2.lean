import OMAStatements.S_mo_471145_c2

open OMA.S_mo_471145_c2
open Filter Topology

namespace OMA.S_mo_471145_c2

private def domain {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : ℕ → E →L[ℝ] F) (S : F →L[ℝ] G) (U : E →L[ℝ] G) :
    Submodule ℝ E where
  carrier := {x | ∃ q, Tendsto (fun n => T n x) atTop (𝓝 q) ∧ S q = U x}
  zero_mem' := ⟨0, by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : F)) atTop (𝓝 0)),
    by simp⟩
  add_mem' := by
    rintro x y ⟨q, hq, eq⟩ ⟨r, hr, er⟩
    exact ⟨q + r, by simpa only [map_add] using hq.add hr, by simp [eq, er]⟩
  smul_mem' := by
    rintro c x ⟨q, hq, eq⟩
    exact ⟨c • q, by simpa only [map_smul] using tendsto_const_nhds.smul hq,
      by simp [eq]⟩

private theorem criterion {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : ℕ → E →L[ℝ] F) (S : F →L[ℝ] G) (U : E →L[ℝ] G) :
    IsClosed (domain T S U : Set E) ↔
      ∃ C : ℝ, ∀ x ∈ (domain T S U : Set E), ∀ n, ‖T n x‖ ≤ C * ‖x‖ := by
  let D := domain T S U
  change IsClosed (D : Set E) ↔ _
  constructor
  · intro hc
    letI : CompleteSpace D := hc.completeSpace_coe
    let V (n : ℕ) : D →L[ℝ] F := (T n).comp D.subtypeL
    have hb (x : D) : ∃ C : ℝ, ∀ n, ‖V n x‖ ≤ C := by
      obtain ⟨q, hq, _⟩ := x.property
      obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hq).exists_norm_le
      exact ⟨B, fun n => hB _ ⟨n, rfl⟩⟩
    obtain ⟨C, hC⟩ := banach_steinhaus hb
    exact ⟨C, fun x hx n => ((V n).le_opNorm ⟨x, hx⟩).trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg x))⟩
  · rintro ⟨C, hC⟩
    apply isClosed_of_closure_subset
    intro x hx
    have hdiff (y : E) (hy : y ∈ D) (n : ℕ) :
        ‖T n x - T n y‖ ≤ C * ‖x - y‖ := by
      apply (closure_minimal _ (isClosed_le
        (((T n).continuous.sub continuous_const).norm)
        (continuous_const.mul ((continuous_id.sub continuous_const).norm)))) hx
      intro z hz
      change ‖T n z - T n y‖ ≤ C * ‖z - y‖
      simpa only [map_sub] using hC (z - y) (D.sub_mem hz hy) n
    have hcauchy : CauchySeq (fun n => T n x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.mp hx
        (ε / (3 * (|C| + 1))) (by positivity)
      have hsmall : C * ‖x - y‖ < ε / 3 := by
        rw [dist_eq_norm] at hyx
        have hp : 0 < 3 * (|C| + 1) := by positivity
        have h := (lt_div_iff₀ hp).mp hyx
        have h' := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg (x - y))
        nlinarith [norm_nonneg (x - y)]
      have hy' := hy
      obtain ⟨r, hr, _⟩ := hy'
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hr.cauchySeq (ε / 3) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h₁ : dist (T m x) (T m y) < ε / 3 :=
        by rw [dist_eq_norm]; exact (hdiff y hy m).trans_lt hsmall
      have h₂ : dist (T n x) (T n y) < ε / 3 :=
        by rw [dist_eq_norm]; exact (hdiff y hy n).trans_lt hsmall
      have h₃ := hN m hm n hn
      have h₄ := dist_triangle (T m x) (T m y) (T n x)
      have h₅ := dist_triangle (T m y) (T n y) (T n x)
      rw [dist_comm (T n y) (T n x)] at h₅
      linarith
    obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨q, hq, sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))⟩
    have hlim (y : E) (hy : y ∈ D) : ‖S q - U y‖ ≤ (‖S‖ * C) * ‖x - y‖ := by
      have hy' := hy
      obtain ⟨r, hr, er⟩ := hy'
      rw [← er]
      have h : Tendsto (fun n => ‖S (T n x) - S (T n y)‖) atTop (𝓝 ‖S q - S r‖) :=
        ((S.continuous.continuousAt.tendsto.comp hq).sub
          (S.continuous.continuousAt.tendsto.comp hr)).norm
      apply le_of_tendsto h (Eventually.of_forall fun n => ?_)
      rw [← map_sub, mul_assoc]
      exact (S.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hdiff y hy n) (norm_nonneg S))
    have hh := (closure_minimal hlim (isClosed_le
      ((continuous_const.sub U.continuous).norm)
      (continuous_const.mul ((continuous_const.sub continuous_id).norm)))) hx
    change ‖S q - U x‖ ≤ (‖S‖ * C) * ‖x - x‖ at hh
    simpa only [sub_self, norm_zero, mul_zero] using hh

end OMA.S_mo_471145_c2

theorem OMA.solution : type_of% @OMA.S_mo_471145_c2.main := by
  intro a _
  let A := ContinuousLinearMap.fst ℝ H H
  let B := ContinuousLinearMap.snd ℝ H H
  have hg := criterion (fun n => (trunc a n).comp A) (A + B) B
  have hk := criterion (trunc a) (A + B) (0 : H →L[ℝ] H)
  exact ⟨hg, hk⟩
