import OMAStatements.S_mo_365609_c2

-- ID: mo-365609-c2
-- UTC: 2027-01-01T13:58:47Z
-- SHA: 7a7c9b2092c20b3d2b4f293b089fb6c0ce05bec6
-- Model: GPT-6
-- Adapted from proofs/mo-365609.lean
-- Author of original proof: Michael Siebert (later commits by pankaj and Ixionnyu)
open OMA.S_mo_365609_c2

private def x : Fin 4 → ℕ := ![0,1,3,6]
private noncomputable def pts (i : Fin 4) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(x i : ℝ) / 6]

private def w (i j : Fin 4) : ℚ := 1 - |(x i : ℚ) / 6 - (x j : ℚ) / 6|

private lemma dist_pts (i j : Fin 4) :
    dist (pts i) (pts j) = |(x i : ℝ) / 6 - (x j : ℝ) / 6| := by
  rw [EuclideanSpace.dist_eq]
  simp [pts, Real.dist_eq, Real.sqrt_sq_eq_abs]

set_option maxHeartbeats 8000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365609_c2.main) := by
  intro h
  have inj : Function.Injective pts := by
    intro i j e
    have hx : ∀ i j, x i = x j → i = j := by decide
    apply hx
    simpa [pts] using congrArg (fun x => x 0) e
  have bound (i j) : dist (pts i) (pts j) ≤ 1 := by
    fin_cases i <;> fin_cases j <;> norm_num [dist_pts, x]
  have score_eq (p) : score pts p = ((tripleScore w p : ℚ) : ℝ) := by
    simp [score, tripleScore, dist_pts, w, apply_ite Rat.cast]
  obtain ⟨p, top, good⟩ := h 1 4 pts inj bound ⟨0, 3, by rw [dist_pts, show x 0 = 0 from rfl, show x 3 = 6 from rfl]; norm_num⟩
  have hp := top 1
  rw [score_eq, score_eq, Rat.cast_le] at hp
  have first : ∀ q, tripleScore w 1 ≤ tripleScore w q → q 0 < q 2 := by
    decide +kernel
  have bad := good 0 2 (first p hp)
  have avg (i j) : meanBefore (score pts) i j = ((meanBefore (tripleScore w) i j : ℚ) : ℝ) := by
    simp [meanBefore, score_eq]
  rw [avg, avg, Rat.cast_le] at bad
  exact absurd bad (by decide +kernel)
