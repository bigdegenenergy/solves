import OMAStatements.S_mo_301691_c2

open OMA.S_mo_301691_c2
open scoped lp InnerProductSpace ENNReal
open InnerProductSpace ContinuousLinearMap

noncomputable section

private abbrev H := ℓ²(ℕ, ℝ)
private abbrev A := H →L[ℝ] H

private theorem twoPos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def backFun (v : H) : H :=
  ⟨fun n => v (n + 1), memℓp_gen <|
    (summable_nat_add_iff 1).2 ((lp.memℓp v).summable twoPos)⟩

private def back : A :=
  LinearMap.mkContinuous
    { toFun := backFun
      map_add' := by intro u v; exact lp.ext (funext fun n => rfl)
      map_smul' := by intro c v; exact lp.ext (funext fun n => rfl) } 1 (by
        intro v
        change ‖backFun v‖ ≤ 1 * ‖v‖
        rw [one_mul]
        apply lp.norm_le_of_tsum_le twoPos (norm_nonneg _)
        rw [lp.norm_rpow_eq_tsum twoPos]
        exact le_of_le_of_eq (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))
          ((lp.memℓp v).summable twoPos).tsum_eq_zero_add.symm)

private theorem back_apply (v : H) (n : ℕ) : back v n = v (n + 1) := rfl

private def b (n : ℕ) : H := lp.single 2 n 1

private theorem b_apply (n k : ℕ) : b n k = if k = n then 1 else 0 := by
  by_cases h : k = n
  · subst k; simp [b]
  · simp [b, h, lp.single_apply_ne]

private theorem b_inner (n : ℕ) (v : H) : ⟪b n, v⟫_ℝ = v n := by
  rw [b, lp.inner_single_left]
  simp [Real.inner_apply]

private theorem b_norm (n : ℕ) : ‖b n‖ = 1 := by simp [b, lp.norm_single]

private theorem back_b (n : ℕ) : back (b (n + 1)) = b n := by
  apply lp.ext
  funext k
  simp [back_apply, b_apply]

private def shift : A := star back

private theorem shift_apply (v : H) (n : ℕ) : shift v (n + 1) = v n := by
  rw [← b_inner, shift, star_eq_adjoint, adjoint_inner_right, back_b, b_inner]

private theorem shift_zero (v : H) : shift v 0 = 0 := by
  have hb : back (b 0) = 0 := lp.ext (funext fun k => by simp [back_apply, b_apply])
  rw [← b_inner, shift, star_eq_adjoint, adjoint_inner_right, hb]
  simp

private theorem shift_b (n : ℕ) : shift (b n) = b (n + 1) := by
  apply lp.ext
  funext k
  cases k with
  | zero => simp [shift_zero, b_apply]
  | succ k => simp [shift_apply, b_apply]

private theorem proj_flip {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f)
    (h : e * f = e) : f * e = e := by
  simpa only [star_mul, he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq] using congrArg star h

private theorem baer : IsBaerStarRing A := by
  intro S
  let K : Submodule ℝ H := ⨅ s : S, s.val.ker
  have km (v : H) : v ∈ K ↔ ∀ s ∈ S, s v = 0 := by
    simp [K, Submodule.mem_iInf]
  have hclosed : IsClosed (K : Set H) := by
    rw [show (K : Set H) = ⋂ s : S, (s.val.ker : Set H) by
      ext v; simp [K, Submodule.mem_iInf]]
    exact isClosed_iInter fun s => s.val.isClosed_ker
  letI : CompleteSpace K := hclosed.completeSpace_coe
  refine ⟨K.starProjection, isStarProjection_starProjection, fun y => ⟨?_, ?_⟩⟩
  · intro hy
    refine ⟨y, ContinuousLinearMap.ext fun v => ?_⟩
    change y v = K.starProjection (y v)
    exact (K.starProjection_eq_self_iff.mpr ((km _).mpr fun s hs =>
      congrArg (fun g : A => g v) (hy s hs))).symm
  · rintro ⟨a, rfl⟩ s hs
    exact ContinuousLinearMap.ext fun v =>
      (km _).mp (K.starProjection_apply_mem (a v)) s hs

private theorem leftRank {u v : H} {c : ℝ} (hu : ‖u‖ = 1) (hv : v ≠ 0) (hc : c ≠ 0) :
    IsLeftProj (rankOne ℝ (c • u) v) (rankOne ℝ u u) := by
  have huu : ⟪u, u⟫_ℝ = 1 := by simp [real_inner_self_eq_norm_sq, hu]
  have hp := isStarProjection_rankOne_self (𝕜 := ℝ) hu
  refine ⟨hp, ?_, ?_⟩
  · change (rankOne ℝ u u).comp _ = _
    rw [comp_rankOne, map_smul, rankOne_apply, huu, one_smul]
  · intro f hf h
    have he := congrArg (fun g : A => g v) h
    change f (rankOne ℝ (c • u) v v) = rankOne ℝ (c • u) v v at he
    have hvv : ⟪v, v⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
    rw [rankOne_apply] at he
    simp only [map_smul] at he
    have hfu := smul_right_injective H hc (smul_right_injective H hvv he)
    have hfp : f * rankOne ℝ u u = rankOne ℝ u u := by
      change f.comp (rankOne ℝ u u) = _
      rw [comp_rankOne, hfu]
    simpa only [ProjLE, star_mul, hf.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq]
      using congrArg star hfp

private def e (n : ℕ) : A := rankOne ℝ (b n) (b n)

private theorem shiftPow (n : ℕ) : (shift ^ n) (b 0) = b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change shift ((shift ^ n) (b 0)) = b (n + 1)
    rw [ih, shift_b]

private theorem e_basis (n k : ℕ) : e n (b k) = if n = k then b k else 0 := by
  by_cases h : n = k
  · subst k; simp [e, b_inner, b_apply, b_norm]
  · simp [e, b_inner, b_apply, h]

private theorem isShift : IsUnilateralShift shift := by
  refine ⟨?_, e 0, isStarProjection_rankOne_self (𝕜 := ℝ) (b_norm 0), e, ?_, ?_, ?_⟩
  · rw [show star shift = back by simp [shift]]
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext n
    change back (shift v) n = v n
    rw [back_apply, shift_apply]
  · intro n
    change IsLeftProj ((shift ^ n).comp (rankOne ℝ (b 0) (b 0))) (e n)
    rw [comp_rankOne, shiftPow]
    simpa only [e, one_smul] using leftRank (u := b n) (v := b 0) (c := 1) (b_norm n)
      (by intro h; simpa [h] using b_norm 0) one_ne_zero
  · intro n m h
    change (e n).comp (rankOne ℝ (b m) (b m)) = 0
    rw [comp_rankOne, e_basis, if_neg h]
    simp
  · refine ⟨by simp, by simp [ProjLE], ?_⟩
    intro f hf hs
    have hb (n : ℕ) : f (b n) = b n := by
      let P : A := ∑ k ∈ Finset.range (n + 1), e k
      have hh : P * f = P := hs P ⟨n, rfl⟩
      have hPs : star P = P := by simp [P, star_sum, e, star_eq_adjoint]
      have hh' : f * P = P := by
        simpa only [star_mul, hf.isSelfAdjoint.star_eq, hPs] using congrArg star hh
      have hP : P (b n) = b n := by simp [P, sum_apply, e_basis]
      have hh'' := congrArg (fun g : A => g (b n)) hh'
      change f (P (b n)) = P (b n) at hh''
      simpa only [hP] using hh''
    change 1 * f = 1
    rw [one_mul]
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext n
    change f v n = v n
    rw [← b_inner n (f v), ← b_inner n v, ← adjoint_inner_left]
    rw [← star_eq_adjoint, hf.isSelfAdjoint.star_eq, hb]

private theorem finiteRank {v : H} (hv : ‖v‖ = 1) : IsFiniteProj (rankOne ℝ v v) := by
  let q : A := rankOne ℝ v v
  have hq := isStarProjection_rankOne_self (𝕜 := ℝ) hv
  have hqv : q v = v := by simp [q, real_inner_self_eq_norm_sq, hv]
  refine ⟨hq, fun w f hf hw hw' hle => ?_⟩
  have hfq : f * q = f := hle
  have hqf := proj_flip hf hq hfq
  have hc : ⟪v, f v⟫_ℝ • v = f v := by
    have hh := congrArg (fun g : A => g v) hqf
    change q (f v) = f v at hh
    simpa only [q, rankOne_apply] using hh
  have hff : f (f v) = f v := congrArg (fun g : A => g v) hf.isIdempotentElem
  have hscalar : (⟪v, f v⟫_ℝ - 1) • f v = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    simpa only [map_smul] using (congrArg f hc).trans hff
  have hfv : f v = v := by
    rcases smul_eq_zero.mp hscalar with h | h
    · simpa [sub_eq_zero.mp h] using hc.symm
    · have hf0 : f = 0 := by
        rw [← hfq]
        change f.comp (rankOne ℝ v v) = 0
        simp [comp_rankOne, h]
      have hw0 := (CStarRing.mul_star_self_eq_zero_iff w).mp (hw'.trans hf0)
      have h0 : q = 0 := by simpa only [hw0, star_zero, mul_zero] using hw.symm
      have hv0 : v = 0 := by simpa [h0] using hqv.symm
      exact False.elim (by simpa [hv0] using hv)
  rw [← hfq]
  change f.comp (rankOne ℝ v v) = _
  rw [comp_rankOne, hfv]

private def geometric : H :=
  ⟨fun n => (1 / 2 : ℝ) ^ n, memℓp_gen <| by
    refine (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ) ^ 2‖ < 1)).congr ?_
    intro n
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num) _), ← pow_mul, ← pow_mul, Nat.mul_comm]⟩

private theorem geone : geometric ≠ 0 := by
  intro h
  have hh := congrArg (fun v : H => v 0) h
  change (1 / 2 : ℝ) ^ 0 = 0 at hh
  norm_num at hh

private def v : H := ‖geometric‖⁻¹ • geometric

private theorem vnorm : ‖v‖ = 1 := by
  rw [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr geone)

private theorem back_v : back v = (1 / 2 : ℝ) • v := by
  have h : back geometric = (1 / 2 : ℝ) • geometric := by
    apply lp.ext
    funext n
    change (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n
    rw [pow_succ']
  rw [v, map_smul, h, smul_comm]

private theorem backPow (n : ℕ) : (back ^ n) v = (1 / 2 : ℝ) ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change back ((back ^ n) v) = _
    rw [ih, map_smul, back_v, smul_smul, pow_succ]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301691_c2.main) := by
  intro h
  let q : A := rankOne ℝ v v
  have hv : v ≠ 0 := by intro hz; simpa [hz] using vnorm
  have hq := finiteRank vnorm
  have hh := h A baer shift q isShift hq (fun _ => q) (fun n _ => by
    change IsLeftProj ((star shift ^ n).comp (rankOne ℝ v v)) (rankOne ℝ v v)
    rw [show star shift = back by simp [shift], comp_rankOne, backPow]
    exact leftRank vnorm hv (pow_ne_zero _ (by norm_num)))
  have hz : ProjLE q 0 := hh.2.2 q hq.1 (fun _ ⟨n, _, hn⟩ => hn ▸ hq.1.isIdempotentElem)
  have hzero : q = 0 := by simpa only [ProjLE, mul_zero] using hz.symm
  exact rankOne_ne_zero hv hv hzero
