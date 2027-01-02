import OMAStatements.S_mo_271853_c3

/-!
The nested comparison search adapts mo-271853-c2 to inexact norm values.
The reflection and diagonal examples use mo-271853.
-/

namespace OMA.P_mo_271853_c3
open OMA.S_mo_271853_c3 Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
private lemma sdp_one {m n : ℕ} (R : Mat m n) :
    ‖R‖ ≤ 1 ↔ (fromBlocks (1:Mat m m) R Rᴴ (1:Mat n n)).PosSemidef := by
  let : Invertible (1:Mat m m) := invertibleOne
  rw [Matrix.PosDef.fromBlocks₁₁ R _ Matrix.PosDef.one, inv_one, Matrix.mul_one,
    ← Matrix.nonneg_iff_posSemidef, sub_nonneg]
  have hs := CStarAlgebra.norm_le_iff_le_algebraMap (Rᴴ*R) (show (0:ℝ) ≤ 1 by norm_num)
    (Matrix.posSemidef_conjTranspose_mul_self R).nonneg
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, map_one] at hs
  rw [← hs]
  constructor
  · intro h
    nlinarith [norm_nonneg R]
  · intro h
    nlinarith [norm_nonneg R]

lemma sdp {m n : ℕ} (R : Mat m n) (t : ℝ) (ht : 0≤t) :
    ‖R‖ ≤ t ↔ (fromBlocks ((t:ℂ) • (1:Mat m m)) R Rᴴ ((t:ℂ) • (1:Mat n n))).PosSemidef := by
  rcases ht.eq_or_lt with rfl|hpos
  · simp only [Complex.ofReal_zero, zero_smul, norm_le_zero_iff]
    constructor
    · rintro rfl
      simp [fromBlocks_zero, Matrix.PosSemidef.zero]
    · intro hb
      have htrace : (fromBlocks (0:Mat m m) R Rᴴ (0:Mat n n)).trace = 0 := by
        simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
      have hz := hb.trace_eq_zero_iff.mp htrace
      ext i j
      exact congrArg (fun M => M (Sum.inl i) (Sum.inr j)) hz
  · let Q : Mat m n := (t:ℂ)⁻¹ • R
    have hc : (t:ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hblock : (t:ℂ) • fromBlocks (1:Mat m m) Q Qᴴ (1:Mat n n) =
        fromBlocks ((t:ℂ) • (1:Mat m m)) R Rᴴ ((t:ℂ) • (1:Mat n n)) := by
      rw [fromBlocks_smul]
      simp [Q, smul_smul, hc, Matrix.conjTranspose_smul]
    have hnorm : ‖Q‖ = t⁻¹ * ‖R‖ := by
      simp [Q, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    rw [← hblock]
    have hnon : (0:ℂ) ≤ t := Complex.zero_le_real.mpr hpos.le
    have hnon' : (0:ℂ) ≤ (t:ℂ)⁻¹ := by simpa using (Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le))
    have iffQ : ‖R‖ ≤ t ↔ ‖Q‖ ≤ 1 := by
      rw [hnorm, ← div_eq_inv_mul, div_le_one hpos]
    rw [iffQ, sdp_one]
    constructor
    · intro h
      exact h.smul hnon
    · intro h
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h.smul hnon'
private def flatten {m n : ℕ} : Mat m n →ₗ[ℂ] EuclideanSpace ℂ (Fin m × Fin n) where
  toFun A := WithLp.toLp 2 (fun i => A i.1 i.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma flatten_injective {m n : ℕ} : Function.Injective (flatten (m:=m) (n:=n)) := by
  intro A B h
  exact Matrix.ext fun i j => congrArg (fun x : EuclideanSpace ℂ (Fin m × Fin n) => x (i,j)) h

private lemma flatten_sq {m n : ℕ} (A : Mat m n) :
    ‖flatten A‖^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  rfl

private lemma op_le_flatten {m n : ℕ} (A : Mat m n) : ‖A‖ ≤ ‖flatten A‖ := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h := Matrix.frobenius_norm_mul A (Matrix.replicateCol Unit (WithLp.ofLp v))
  rw [← Matrix.replicateCol_mulVec, Matrix.frobenius_norm_replicateCol,
    Matrix.frobenius_norm_replicateCol] at h
  change _ ≤ ‖WithLp.toLp 2 (fun p : Fin m × Fin n => A p.1 p.2)‖ * ‖v‖
  simpa [Matrix.frobenius_norm_def, PiLp.norm_eq_of_L2,
    Fintype.sum_prod_type, Real.sqrt_eq_rpow, Real.rpow_two] using h

private lemma flatten_col {m n : ℕ} (A : Mat m n) : ‖flatten A‖^2 ≤ (n:ℝ)*‖A‖^2 := by
  rw [flatten_sq,sum_comm]
  have hc (j : Fin n) : (∑ i, ‖A i j‖^2) ≤ ‖A‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (A.l2_opNorm_mulVec (PiLp.single 2 j 1)) 2
    simpa [EuclideanSpace.norm_sq_eq] using h
  calc ∑ j,∑ i,‖A i j‖^2 ≤ ∑ _j : Fin n, ‖A‖^2 := sum_le_sum fun j _ => hc j
    _ = _ := by simp

private lemma flatten_op {m n : ℕ} (A : Mat m n) :
    ‖flatten A‖ ≤ Real.sqrt (min m n)*‖A‖ := by
  have ht : ‖flatten Aᴴ‖^2 = ‖flatten A‖^2 := by
    rw [flatten_sq,flatten_sq,sum_comm]
    simp [conjTranspose_apply]
  have hm := flatten_col Aᴴ
  rw [ht,l2_opNorm_conjTranspose] at hm
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  rw [min_mul_of_nonneg _ _ (sq_nonneg _)]
  exact le_min hm (flatten_col A)

private lemma flat_projection {m n : ℕ} (X Y : Mat m n) :
    (ℂ ∙ flatten Y).starProjection (flatten X) = flatten (coef X Y • Y) := by
  rw [Submodule.starProjection_singleton,map_smul,flatten_sq]
  congr 1
  unfold coef
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

lemma loss {m n : ℕ} (_hm : 1 ≤ m) (_hn : 1 ≤ n) (X Y : Mat m n) (z : ℂ) :
    ‖X - coef X Y • Y‖ ≤ ((1+Real.sqrt (min m n))/2) * ‖X-z•Y‖ := by
  let R := X-z•Y
  let P := coef R Y • Y
  let K := ℂ ∙ flatten Y
  have hz : K.starProjection (flatten (z•Y)) = flatten (z•Y) := by
    apply Submodule.starProjection_eq_self_iff.mpr
    rw [map_smul]
    exact K.smul_mem z (Submodule.mem_span_singleton_self _)
  have hR : X - coef X Y • Y = R - P := by
    apply flatten_injective
    simp only [map_sub,P,←flat_projection]
    change flatten X - K.starProjection (flatten X) =
      flatten R - K.starProjection (flatten R)
    simp only [R,map_sub,hz]
    abel
  have hS : ‖flatten (R-(P+P))‖ = ‖flatten R‖ := by
    rw [map_sub,map_add, norm_sub_rev]
    change ‖flatten (coef R Y • Y) + flatten (coef R Y • Y) - flatten R‖ = _
    rw [← flat_projection, ← two_nsmul, ← Submodule.reflection_apply]
    exact K.reflection.norm_map (flatten R)
  have bound := (op_le_flatten (R-(P+P))).trans (hS.le.trans (flatten_op R))
  have htri := norm_add_le R (R-(P+P))
  rw [show R+(R-(P+P))=(R-P)+(R-P) by abel, ←two_nsmul, ←Nat.cast_smul_eq_nsmul ℂ, norm_smul] at htri
  rw [hR]
  change ‖R-P‖ ≤ ((1+Real.sqrt (min m n))/2)*‖R‖
  norm_num only [Nat.cast_ofNat,Complex.norm_ofNat] at htri
  linarith
lemma diag_res_norm {n : ℕ} (d : Fin n → ℂ) (z : ℂ) :
    ‖(1:Mat n n) - z • diagonal d‖ = ‖fun i => 1-z*d i‖ := by
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub,
    Matrix.l2_opNorm_diagonal]
  rfl

private lemma herm_res_norm {n : ℕ} {Y : Mat n n} (hY : Y.IsHermitian) (z : ℂ) :
    ‖(1:Mat n n) - z • Y‖ = ‖fun i => 1-z*(hY.eigenvalues i:ℂ)‖ := by
  let U := hY.eigenvectorUnitary
  let E := Unitary.conjStarAlgAut ℂ (Mat n n) U
  let D := diagonal (fun i => (hY.eigenvalues i:ℂ))
  have he : E D = Y := hY.spectral_theorem.symm
  have he' : E (1-z•D) = 1-z•Y := by rw [map_sub,map_one,map_smul,he]
  rw [← he', StarAlgEquiv.norm_map]
  exact diag_res_norm _ _

lemma positive_case (n : ℕ) (Y : Mat n n) (hY : Y.IsHermitian) (lo hi : ℝ) (hl : 0<lo)
    (hall : ∀ i, lo≤hY.eigenvalues i ∧ hY.eigenvalues i≤hi)
    (hlo : ∃ i, hY.eigenvalues i=lo) (hhi : ∃ j, hY.eigenvalues j=hi) :
    ‖(1:Mat n n)-((2/(lo+hi):ℝ):ℂ) • Y‖=(hi-lo)/(hi+lo) ∧
      ∀ z : ℂ, (hi-lo)/(hi+lo)≤‖(1:Mat n n)-z•Y‖ := by
  obtain ⟨i,hi'⟩ := hlo
  obtain ⟨j,hj'⟩ := hhi
  have hlh : lo≤hi := hi' ▸ (hall i).2
  have hh : 0<hi := hl.trans_le hlh
  have hp : 0<hi+lo := by linarith
  have hq : 0<lo+hi := by linarith
  have hn : 0 ≤ (hi-lo)/(hi+lo) := div_nonneg (sub_nonneg.mpr hlh) hp.le
  have lower (z : ℂ) : (hi-lo)/(hi+lo) ≤ ‖(1:Mat n n)-z•Y‖ := by
    rw [herm_res_norm hY]
    let R := ‖fun t => (1:ℂ)-z*(hY.eigenvalues t:ℂ)‖
    have ha : ‖1-z*(lo:ℂ)‖ ≤ R := by
      simpa only [hi'] using (norm_le_pi_norm (fun t => (1:ℂ)-z*(hY.eigenvalues t:ℂ)) i)
    have hb : ‖1-z*(hi:ℂ)‖ ≤ R := by
      simpa only [hj'] using (norm_le_pi_norm (fun t => (1:ℂ)-z*(hY.eigenvalues t:ℂ)) j)
    have he : ((hi-lo:ℝ):ℂ) = hi*(1-z*lo)-lo*(1-z*hi) := by push_cast; ring
    have ht := norm_sub_le ((hi:ℂ)*(1-z*lo)) ((lo:ℂ)*(1-z*hi))
    rw [←he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hlh)] at ht
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,abs_of_pos hh] at ht
    apply (div_le_iff₀ hp).mpr
    change hi-lo ≤ R*(hi+lo)
    nlinarith [mul_le_mul_of_nonneg_left ha hh.le,mul_le_mul_of_nonneg_left hb hl.le]
  refine ⟨le_antisymm ?_ (lower _),lower⟩
  rw [herm_res_norm hY]
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  intro t
  change ‖(1:ℂ)-((2/(lo+hi):ℝ):ℂ)*(hY.eigenvalues t:ℂ)‖ ≤ _
  rw [←Complex.ofReal_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h1 := (hall t).1
  have h2 := (hall t).2
  rw [add_comm hi lo,abs_le]
  constructor
  · field_simp; linarith
  · field_simp; linarith
private lemma coef_diagonal {n : ℕ} (d : Fin n → ℂ) :
    coef (1 : Mat n n) (diagonal d) = (∑ i, star (d i)) / ((∑ i, ‖d i‖^2 : ℝ) : ℂ) := by
  simp [coef, Matrix.one_apply, Matrix.diagonal_apply, apply_ite, eq_comm]

lemma sharp (n : ℕ) (hn : 2 ≤ n) : ∃ Y : Mat n n,
    (∀ z : ℂ, 1 ≤ ‖1-z•Y‖) ∧ ‖(1:Mat n n)-coef 1 Y • Y‖=(1+Real.sqrt n)/2 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  let r : ℝ := Real.sqrt (m+2)
  have hr : r^2 = (m:ℝ)+2 := Real.sq_sqrt (by positivity)
  have hrr : 1 < r := by nlinarith [show 0≤r from Real.sqrt_nonneg _]
  let d : Fin (m+2) → ℂ := Fin.cases ((r-1:ℝ):ℂ) (fun _ => -1)
  have hc : coef (1:Mat (m+2) (m+2)) (diagonal d) = ((-1/2:ℝ):ℂ) := by
    rw [coef_diagonal]
    have hnum : (∑ i, star (d i)) = (((r-1)-(m+1):ℝ):ℂ) := by
      rw [Fin.sum_univ_succ]
      simp [d]; ring
    have hden : (∑ i, ‖d i‖^2) = (r-1)^2+((m:ℝ)+1) := by
      rw [Fin.sum_univ_succ]
      simp [d]
      rw [←Complex.ofReal_one,←Complex.ofReal_sub]
      simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [hnum,hden,←Complex.ofReal_div]
    apply congrArg Complex.ofReal
    apply (div_eq_iff (by positivity : (r-1)^2+((m:ℝ)+1)≠0)).mpr
    nlinarith
  refine ⟨diagonal d,?_,?_⟩
  · intro z
    rw [diag_res_norm]
    let v : Fin (m+2) → ℂ := fun i => 1-z*d i
    change 1 ≤ ‖v‖
    by_cases hz : 0 ≤ z.re
    · have h := Complex.re_le_norm (v (Fin.succ 0))
      have hv : (v (Fin.succ 0)).re = 1 + z.re := by change (1-z*(-1)).re = 1+z.re; simp
      exact (show 1 ≤ ‖v (Fin.succ 0)‖ by linarith).trans (norm_le_pi_norm v _)
    · have h := Complex.re_le_norm (v 0)
      have hv : (v 0).re = 1 - z.re*(r-1) := by simp [v,d]
      have hmul := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) (sub_nonneg.mpr hrr.le)
      exact (show 1 ≤ ‖v 0‖ by linarith).trans (norm_le_pi_norm v _)
  · rw [hc,diag_res_norm]
    push_cast
    change ‖fun i => (1:ℂ) - (-1/2)*d i‖ = (1+r)/2
    have hzero : ‖(1:ℂ) - (-1/2)*d 0‖ = (1+r)/2 := by
      have he : (1:ℂ) - (-1/2)*d 0 = (((1+r)/2:ℝ):ℂ) := by simp [d]; ring
      rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by linarith : 0≤(1+r)/2)).mpr
      intro i
      refine Fin.cases hzero.le (fun j => ?_) i
      change ‖(1:ℂ)-(-1/2)*d j.succ‖ ≤ _
      have he : (1:ℂ)-(-1/2)*d j.succ = ((1/2:ℝ):ℂ) := by simp [d]; ring
      rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
      linarith
    · rw [←hzero]
      exact norm_le_pi_norm (fun i => (1:ℂ) - (-1/2)*d i) 0
private def point (x y : ℝ) : ℂ := ⟨x,y⟩
private lemma convex_obj {m n : ℕ} (X Y : Mat m n) (a b x y t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    objective X Y (point ((1-t)*a+t*x) ((1-t)*b+t*y)) ≤
    (1-t)*objective X Y (point a b) + t*objective X Y (point x y) := by
  let u : ℂ := ((1-t:ℝ) : ℂ)
  let v : ℂ := t
  have huv : u+v = 1 := by simp [u,v]
  have e : point ((1-t)*a+t*x) ((1-t)*b+t*y) = u*point a b + v*point x y := by
    apply Complex.ext <;> simp [u,v,point]
  have eq : X - (u*point a b + v*point x y) • Y =
      u • (X - point a b • Y) + v • (X - point x y • Y) := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul, sub_add_sub_comm,
      ← add_smul, huv, one_smul, add_smul]
  unfold objective
  rw [e, eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, show ‖u‖ = 1-t by
        rw [show u = ((1-t:ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht')],
      show ‖v‖ = t by simp [v,abs_of_nonneg ht]]

private lemma lip_obj {m n : ℕ} (X Y : Mat m n) (u v : ℂ) :
    objective X Y u ≤ objective X Y v + ‖Y‖*‖v-u‖ := by
  unfold objective
  calc
    _ = ‖(X - v • Y) + (v-u) • Y‖ := by rw [sub_smul, sub_add_sub_cancel]
    _ ≤ _ := by simpa only [norm_smul, mul_comm] using norm_add_le (X - v • Y) ((v-u) • Y)

private lemma vertical (a x y : ℝ) (h : a ≤ y) :
    ‖point x y - point x a‖ = y-a := by
  have he : point x y - point x a = ((y-a:ℝ):ℂ) * Complex.I := by
    apply Complex.ext <;> simp [point]
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h)]

private lemma horizontal (a x y : ℝ) (h : a ≤ x) :
    ‖point x y - point a y‖ = x-a := by
  have he : point x y - point a y = ((x-a:ℝ):ℂ) := by apply Complex.ext <;> simp [point]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]
private noncomputable def exactRadius {m n : ℕ} (X Y : Mat m n) : ℝ := 2 * ‖X‖ / ‖Y‖
private lemma restrict_disk {m n : ℕ} (X Y : Mat m n) (hY : Y ≠ 0) (z : ℂ) :
    ∃ w : ℂ, ‖w‖ ≤ exactRadius X Y ∧ objective X Y w ≤ objective X Y z := by
  have hy := norm_pos_iff.mpr hY
  by_cases hz : ‖z‖ ≤ exactRadius X Y
  · exact ⟨z,hz,le_rfl⟩
  refine ⟨0, by rw [norm_zero]; unfold exactRadius; positivity, ?_⟩
  have hz' := (div_lt_iff₀ hy).mp (lt_of_not_ge hz)
  have h := norm_sub_norm_le (z • Y) X
  rw [norm_smul, norm_sub_rev] at h
  unfold objective
  rw [zero_smul, sub_zero]
  linarith
private lemma attained {m n : ℕ} (X Y : Mat m n) :
    ∃ z : ℂ, ∀ w : ℂ, objective X Y z ≤ objective X Y w := by
  by_cases hy : Y = 0
  · exact ⟨0, fun w => by simp [objective, hy]⟩
  have hR : 0 ≤ exactRadius X Y := by unfold exactRadius; positivity
  have hcont : Continuous (objective X Y) := by
    unfold objective
    fun_prop
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0:ℂ) (exactRadius X Y)).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR⟩ hcont.continuousOn
  refine ⟨z, fun w => ?_⟩
  obtain ⟨v, hv, hvw⟩ := restrict_disk X Y hy w
  exact (hz (show v ∈ Metric.closedBall (0:ℂ) (exactRadius X Y) by
    rwa [Metric.mem_closedBall, dist_zero_right])).trans hvw

private def pad {m n : ℕ} (p : ℕ) (A : Mat m n) : Mat m (n+p) :=
  fun i => Fin.addCases (A i) (fun _ => 0)

private lemma pad_norm {m n : ℕ} (p : ℕ) (A : Mat m n) : ‖pad p A‖ = ‖A‖ := by
  have hgram : pad p A * (pad p A)ᴴ = A * Aᴴ := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_add, pad, Matrix.conjTranspose_apply]
  have gram_norm {n' : ℕ} (B : Mat m n') : ‖B * Bᴴ‖ = ‖B‖ ^ 2 := by
    simpa [pow_two, l2_opNorm_conjTranspose] using l2_opNorm_conjTranspose_mul_self Bᴴ
  have h := congrArg (fun B : Mat m m => ‖B‖) hgram
  simp only [gram_norm] at h
  nlinarith [norm_nonneg (pad p A), norm_nonneg A]

private lemma pad_coef {m n : ℕ} (p : ℕ) (X Y : Mat m n) :
    coef (pad p X) (pad p Y) = coef X Y := by
  simp [coef, pad, Fin.sum_univ_add]

private lemma pad_obj {m n : ℕ} (p : ℕ) (X Y : Mat m n) (z : ℂ) :
    objective (pad p X) (pad p Y) z = objective X Y z := by
  have h : pad p X - z • pad p Y = pad p (X - z • Y) := by
    ext i j
    refine Fin.addCases ?_ ?_ j <;> intro t <;> simp [pad]
  unfold objective
  rw [h, pad_norm]

private lemma coef_adjoint {m n : ℕ} (X Y : Mat m n) :
    coef Xᴴ Yᴴ = star (coef X Y) := by
  simp only [coef, map_div₀, Matrix.conjTranspose_apply, star_star, norm_star,
    map_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
  congr 1
  · rw [Finset.sum_comm]
    congr 1
    ext
    simp [mul_comm]
  · rw [Finset.sum_comm]
    simp

private lemma sharpExample (n : ℕ) (hn : 0 < n) :
    ∃ X Y : Mat n n, objective X Y 0 = 1 ∧
      objective X Y (coef X Y) = (1+Real.sqrt n)/2 := by
  by_cases h : 2 ≤ n
  · obtain ⟨Y, _, he⟩ := sharp n h
    refine ⟨1, Y, ?_, he⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp [objective]
  · have hn' : n = 1 := by omega
    subst n
    refine ⟨1, 0, ?_, ?_⟩ <;> norm_num [objective]

private lemma sharpWide (m n : ℕ) (hm : 0 < m) (h : m ≤ n) :
    ∃ X Y : Mat m n, objective X Y 0 = 1 ∧
      objective X Y (coef X Y) = (1+Real.sqrt m)/2 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨X, Y, hzero, hcoef⟩ := sharpExample m hm
  refine ⟨pad p X, pad p Y, (pad_obj p X Y 0).trans hzero, ?_⟩
  rw [pad_coef, pad_obj, hcoef]

private lemma sharpRect (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    IsLeast {c : ℝ | ∀ (X Y : Mat m n) (z : ℂ),
        objective X Y (coef X Y) ≤ c * objective X Y z}
        ((1+Real.sqrt (min m n))/2) := by
  refine ⟨loss hm hn, ?_⟩
  intro c hc
  change ∀ (X Y : Mat m n) (z : ℂ), _ at hc
  by_cases h : m ≤ n
  · obtain ⟨X,Y,hzero,hcoef⟩ := sharpWide m n hm h
    simpa [hzero, hcoef, min_eq_left (show (m:ℝ) ≤ n by exact_mod_cast h)] using hc X Y 0
  · have h' : n ≤ m := by omega
    obtain ⟨X,Y,hzero,hcoef⟩ := sharpWide n m hn h'
    have hadj (z : ℂ) : objective Xᴴ Yᴴ (star z) = objective X Y z := by
      unfold objective
      rw [← Matrix.conjTranspose_smul, ← Matrix.conjTranspose_sub, l2_opNorm_conjTranspose]
    rw [min_eq_right (show (n:ℝ) ≤ m by exact_mod_cast h'), ← hcoef, ← hadj, ← coef_adjoint]
    have hh := hc Xᴴ Yᴴ 0
    rw [← star_zero (R := ℂ), hadj, hzero, mul_one] at hh
    exact hh

private lemma tabulate_apply {α : Type} {m n : ℕ} (f : Fin m → Fin n → α)
    (i : Fin m) (j : Fin n) : tabulate f i j = f i j := by
  simp [tabulate]

section FieldLift

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (e : K →+* ℝ)

private lemma lift_zero : lift e (0 : Pair K) = 0 := by
  apply Complex.ext <;> simp [lift]

private lemma lift_sub (x y : Pair K) : lift e (x-y) = lift e x - lift e y := by
  apply Complex.ext <;> simp [lift]

private lemma lift_mul (x y : Pair K) : lift e (x*y) = lift e x * lift e y := by
  apply Complex.ext <;> simp [lift, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, sub_eq_add_neg]

private lemma lift_real (x : K) : lift e (⟨x,0⟩ : Pair K) = (e x : ℂ) := by
  apply Complex.ext <;> simp [lift]

private lemma lift_conjugate (x : Pair K) : lift e (conjugate x) = star (lift e x) := by
  apply Complex.ext <;> simp [conjugate, lift, Complex.star_def]

end FieldLift

private lemma pd_reindex {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ)
    (A : Matrix κ κ ℂ) : (A.submatrix e e).PosDef ↔ A.PosDef := by
  refine ⟨fun h => ?_, fun h => h.submatrix e.injective⟩
  simpa [Matrix.submatrix_submatrix] using h.submatrix e.symm.injective

private lemma pd_schur {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ)
    (hA : A.PosDef) (hD : D.IsHermitian) :
    (fromBlocks A B Bᴴ D).PosDef ↔ (D-Bᴴ*A⁻¹*B).PosDef := by
  letI := hA.isUnit.invertible
  have hS : (D-Bᴴ*A⁻¹*B).IsHermitian := by
    apply hD.sub
    exact Matrix.isHermitian_conjTranspose_mul_mul B hA.inv.isHermitian
  constructor
  · intro h
    apply Matrix.PosDef.of_dotProduct_mulVec_pos hS
    intro y hy
    let x := -((A⁻¹*B)*ᵥy)
    have hv : Sum.elim x y ≠ 0 := by
      intro eq
      exact hy (funext fun i => congrFun eq (Sum.inr i))
    have hp := h.dotProduct_mulVec_pos hv
    rw [Matrix.dotProduct_mulVec, Matrix.schur_complement_eq₁₁ B D x y hA.isHermitian] at hp
    simpa [x, ← Matrix.dotProduct_mulVec] using hp
  · intro h
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.fromBlocks hA.isHermitian rfl hD)
    intro v hv
    let x := v ∘ Sum.inl
    let y := v ∘ Sum.inr
    have he : Sum.elim x y = v := Sum.elim_comp_inl_inr v
    rw [← he, Matrix.dotProduct_mulVec, Matrix.schur_complement_eq₁₁ B D x y hA.isHermitian,
      ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        intro hx
        apply hv
        rw [← he, hx, hy]
        exact funext fun i => by cases i <;> rfl
      simpa [hy] using hA.dotProduct_mulVec_pos hx
    · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
        (h.dotProduct_mulVec_pos hy)

private def pivotEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by cases x <;> simp; exact Subsingleton.elim _ _
  right_inv i := by cases i using Fin.cases <;> rfl

private lemma pd_pivots {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e : K →+* ℝ) (he : StrictMono e) (n : ℕ) (A : Input K n n)
    (hH : (A.map (lift e)).IsHermitian) :
    positivePivots n A = true ↔ (A.map (lift e)).PosDef := by
  induction n with
  | zero =>
    simp only [positivePivots, true_iff]
    apply Matrix.PosDef.of_dotProduct_mulVec_pos hH
    intro x hx
    exact (hx (Subsingleton.elim _ _)).elim
  | succ n ih =>
    let H := A.map (lift e)
    let a : ℝ := (H 0 0).re
    have haa : H 0 0 = (a : ℂ) := by
      have hc := congrArg Complex.im (hH.apply 0 0)
      change -(H 0 0).im = (H 0 0).im at hc
      exact Complex.ext rfl (by simp; linarith)
    have ha : 0 < (A 0 0).re ↔ 0 < a := by
      change 0 < (A 0 0).re ↔ 0 < e (A 0 0).re
      exact (he.lt_iff_lt (a := (0 : K)) (b := (A 0 0).re)).symm.trans
        (by rw [map_zero])
    by_cases hp : 0 < (A 0 0).re
    · let P : Mat 1 1 := diagonal (fun _ => (a : ℂ))
      let B : Mat 1 n := fun _ j => H 0 j.succ
      let D : Mat n n := H.submatrix Fin.succ Fin.succ
      have hP : P.PosDef := Matrix.PosDef.diagonal (fun _ => Complex.zero_lt_real.mpr (ha.mp hp))
      have hD := hH.submatrix Fin.succ
      have hblock : H.submatrix (pivotEquiv n) (pivotEquiv n) = fromBlocks P B Bᴴ D := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · have hij : i = j := Subsingleton.elim _ _
          simp [pivotEquiv, P, hij, haa]
        · rfl
        · exact (hH.apply i.succ 0).symm
        · rfl
      have hstep : (pivotStep A).map (lift e) = D - Bᴴ * P⁻¹ * B := by
        ext i j
        have hmul : (Bᴴ * P⁻¹ * B) i j = (a⁻¹ : ℝ) • (H i.succ 0 * H 0 j.succ) := by
          rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one]
          simp only [Matrix.inv_subsingleton, Ring.inverse_eq_inv, P,
            Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply, B,
            Complex.real_smul, Complex.ofReal_inv]
          change star (H 0 i.succ) * _ * _ = _
          rw [hH.apply i.succ 0]
          ring
        rw [Matrix.sub_apply, hmul]
        change lift e (pivotStep A i j) = _
        simp only [pivotStep, tabulate_apply, lift_sub, lift_mul, lift_real, map_inv₀,
          Complex.real_smul]
        change H i.succ j.succ - (↑a⁻¹ : ℂ) * H i.succ 0 * H 0 j.succ = _
        change _ = H i.succ j.succ - (↑a⁻¹ : ℂ) * (H i.succ 0 * H 0 j.succ)
        ring
      have hS : ((pivotStep A).map (lift e)).IsHermitian := by
        rw [hstep]
        apply hD.sub
        exact Matrix.isHermitian_conjTranspose_mul_mul B hP.inv.isHermitian
      rw [positivePivots, if_pos hp, ih _ hS, hstep, ← pd_schur P B D hP hD,
        ← hblock, pd_reindex]
    · rw [positivePivots, if_neg hp]
      refine ⟨by simp, fun h => ?_⟩
      exact (hp (ha.mpr (Complex.pos_iff.mp (h.diag_pos (i := 0))).1)).elim

private lemma pd_block {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e : K →+* ℝ) (he : StrictMono e) {m n : ℕ} (A : Input K m n) (t : K) :
    positivePivots (m+n) (block A t) = true ↔
      (fromBlocks ((e t : ℂ) • (1 : Mat m m)) (A.map (lift e)) (A.map (lift e))ᴴ
        ((e t : ℂ) • (1 : Mat n n))).PosDef := by
  let H := (block A t).map (lift e)
  let B := fromBlocks ((e t : ℂ) • (1 : Mat m m)) (A.map (lift e)) (A.map (lift e))ᴴ
      ((e t : ℂ) • (1 : Mat n n))
  have hb : H.submatrix finSumFinEquiv finSumFinEquiv = B := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · by_cases hij : i = j <;>
        simp [H, B, block, tabulate_apply, finSumFinEquiv_apply_left,
          Matrix.one_apply, lift_real, lift_zero, hij]
    · simp [H, B, block, tabulate_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    · simp [H, B, block, tabulate_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        lift_conjugate]
    · by_cases hij : i = j <;>
        simp [H, B, block, tabulate_apply, finSumFinEquiv_apply_right,
          Matrix.one_apply, lift_real, lift_zero, hij]
  have hB : B.IsHermitian := by
    apply Matrix.IsHermitian.fromBlocks _ rfl _
    all_goals simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
  have hH : H.IsHermitian := by
    simpa [Matrix.submatrix_submatrix] using (hb ▸ hB : (H.submatrix finSumFinEquiv finSumFinEquiv).IsHermitian).submatrix finSumFinEquiv.symm
  rw [pd_pivots e he _ _ hH, ← pd_reindex finSumFinEquiv, hb]

private lemma strict_block {m n : ℕ} (A : Mat m n) (t : ℝ) (ht : ‖A‖ < t) :
    (fromBlocks ((t:ℂ) • (1:Mat m m)) A Aᴴ ((t:ℂ) • (1:Mat n n))).PosDef := by
  let N := fromBlocks ((‖A‖:ℂ) • (1:Mat m m)) A Aᴴ ((‖A‖:ℂ) • (1:Mat n n))
  let P : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
    diagonal (fun _ => ((t-‖A‖ : ℝ) : ℂ))
  have hN : N.PosSemidef := (sdp A _ (norm_nonneg A)).mp le_rfl
  have hP : P.PosDef := Matrix.PosDef.diagonal (fun _ => Complex.zero_lt_real.mpr (sub_pos.mpr ht))
  have hsum : N + P = fromBlocks ((t:ℂ) • (1:Mat m m)) A Aᴴ ((t:ℂ) • (1:Mat n n)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [N, P, Matrix.diagonal_apply, Matrix.one_apply] <;> split <;> simp_all
  rw [← hsum]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (hN.1.add hP.1)
  intro x hx
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hN.dotProduct_mulVec_nonneg _)
    (hP.dotProduct_mulVec_pos hx)

private noncomputable def realTest {m n : ℕ} (A : Mat m n) (t : ℝ) : Bool :=
  @decide ((fromBlocks ((t:ℂ) • (1:Mat m m)) A Aᴴ ((t:ℂ) • (1:Mat n n))).PosDef)
    (Classical.propDecidable _)

private noncomputable def realScore {m n : ℕ} (X Y : Mat m n) (d : ℕ) (U : ℝ) (z : ℂ) : ℝ :=
  bisect (realTest (X-z•Y)) d 0 U

private lemma bisect_accuracy (test : ℝ → Bool) (v : ℝ)
    (ht : ∀ t, 0 ≤ t → test t = true → v ≤ t)
    (hf : ∀ t, test t = false → t ≤ v)
    (d : ℕ) (a b : ℝ) (ha₀ : 0 ≤ a) (ha : a ≤ v) (hb : v ≤ b) :
    v ≤ bisect test d a b ∧ bisect test d a b ≤ v+(b-a)/2^d := by
  induction d generalizing a b with
  | zero => simp only [bisect, pow_zero, div_one]; exact ⟨hb, by linarith⟩
  | succ d ih =>
    let t := (a+b)/2
    have ht₀ : 0 ≤ t := by dsimp [t]; linarith
    have hl : (t-a)/2^d = (b-a)/2^(d+1) := by simp [t, pow_succ]; ring
    have hr : (b-t)/2^d = (b-a)/2^(d+1) := by simp [t, pow_succ]; ring
    change v ≤ (if test t then _ else _) ∧ (if test t then _ else _) ≤ _
    cases h : test t
    · simpa only [h, Bool.false_eq_true, if_false, hr] using ih t b ht₀ (hf t h) hb
    · simpa only [h, if_true, hl] using ih a t ha₀ ha (ht t ht₀ h)

private lemma realScore_accuracy {m n : ℕ} (X Y : Mat m n) (d : ℕ) (U : ℝ)
    (z : ℂ) (hU : objective X Y z ≤ U) :
    objective X Y z ≤ realScore X Y d U z ∧
      realScore X Y d U z ≤ objective X Y z + U/2^d := by
  classical
  have h := bisect_accuracy (realTest (X-z•Y)) (objective X Y z) ?_ ?_
    d 0 U le_rfl (norm_nonneg _) hU
  · simpa [realScore] using h
  · intro t ht ht'
    exact (sdp _ _ ht).mpr ((of_decide_eq_true ht').posSemidef)
  · intro t ht
    exact le_of_not_gt (fun hv => (of_decide_eq_false ht) (strict_block _ _ hv))

private noncomputable def entrySize {m n : ℕ} (A : Mat m n) : ℝ :=
  ∑ i, ∑ j, (|(A i j).re|+|(A i j).im|)

private lemma entry_bound {m n : ℕ} (A : Mat m n) (i : Fin m) (j : Fin n) :
    ‖A i j‖ ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (PiLp.single 2 j 1)
  have hi := PiLp.norm_apply_le (A *ᵥ PiLp.single 2 j (1:ℂ) |> WithLp.toLp 2) i
  have hj : (A *ᵥ (WithLp.ofLp (PiLp.single 2 j (1:ℂ)))) i = A i j := by
    simp [Matrix.mulVec, dotProduct, PiLp.single_apply, apply_ite]
  simpa [hj] using hi.trans (by simpa [PiLp.norm_single] using h)

private lemma entrySize_bounds {m n : ℕ} (A : Mat m n) :
    ‖A‖ ≤ entrySize A ∧ entrySize A ≤ (2*((m+1:ℕ):ℝ)*((n+1:ℕ):ℝ))*‖A‖ := by
  have h₁ (i : Fin m) (j : Fin n) : ‖A i j‖ ≤ |(A i j).re|+|(A i j).im| := by
    have h : A i j = ((A i j).re : ℂ) + ((A i j).im : ℂ)*Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [h]
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      norm_add_le ((A i j).re : ℂ) (((A i j).im : ℂ)*Complex.I)
  have h₂ : ‖flatten A‖ ≤ ∑ i : Fin m × Fin n, ‖A i.1 i.2‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)).mp
    rw [flatten_sq, ← Fintype.sum_prod_type (fun i : Fin m × Fin n => ‖A i.1 i.2‖^2)]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  refine ⟨(op_le_flatten A).trans (h₂.trans ?_), ?_⟩
  · rw [Fintype.sum_prod_type]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => h₁ i j
  · calc
      entrySize A ≤ ∑ _i : Fin m, ∑ _j : Fin n, 2*‖A‖ := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        have h := entry_bound A i j
        linarith [Complex.abs_re_le_norm (A i j), Complex.abs_im_le_norm (A i j)]
      _ = (m:ℝ)*n*(2*‖A‖) := by simp; ring
      _ ≤ _ := by
        push_cast
        have h : (m:ℝ)*n ≤ ((m:ℝ)+1)*((n:ℝ)+1) := by gcongr <;> linarith
        nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg A)]

section MapAlgorithm

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (e : K →+* ℝ) (he : StrictMono e)

private lemma bisect_map (f : K → Bool) (g : ℝ → Bool)
    (h : ∀ t, f t = g (e t)) (d : ℕ) (a b : K) :
    e (bisect f d a b) = bisect g d (e a) (e b) := by
  induction d generalizing a b with
  | zero => rfl
  | succ d ih =>
    let t := (a+b)/2
    have ht : e t = (e a+e b)/2 := by simp [t, map_ofNat]
    rw [bisect, bisect, ← ht]
    change e (if f t then _ else _) = (if g (e t) then _ else _)
    rw [← h]
    cases f t <;> simp only [Bool.false_eq_true, if_false, if_true, ih] <;> rfl

include he

private lemma search_map {α β : Type} (l : α → β)
    (f : K → α) (g : ℝ → β) (s : α → K) (t : β → ℝ)
    (hf : ∀ x, l (f x) = g (e x)) (hs : ∀ y, e (s y) = t (l y))
    (d : ℕ) (a b : K) :
    l (search f s d a b) = search g t d (e a) (e b) := by
  induction d generalizing a b with
  | zero => exact hf a
  | succ d ih =>
    let p := (2*a+b)/3
    let q := (a+2*b)/3
    have hp : e p = (2*e a+e b)/3 := by simp [p, map_ofNat]
    have hq : e q = (e a+2*e b)/3 := by simp [q, map_ofNat]
    have hc : t (g (e p)) ≤ t (g (e q)) ↔ s (f p) ≤ s (f q) := by
      rw [← hf, ← hf, ← hs, ← hs, he.le_iff_le]
    rw [search, search, ← hp, ← hq]
    change l (if s (f p) ≤ s (f q) then _ else _) = (if t (g (e p)) ≤ t (g (e q)) then _ else _)
    rw [if_congr hc rfl rfl]
    split <;> simp only [ih] <;> rfl

private lemma score_map {m n : ℕ} (X Y : Input K m n) (d : ℕ) (U : K) (z : Pair K) :
    e (bisect (fun t => positivePivots (m+n) (block (tabulate (fun i j => X i j-z*Y i j)) t))
      d 0 U) = realScore (X.map (lift e)) (Y.map (lift e)) d (e U) (lift e z) := by
  let A := tabulate (fun i j => X i j-z*Y i j)
  have hA : A.map (lift e) = X.map (lift e) - lift e z • Y.map (lift e) := by
    ext i j
    change lift e (A i j) = _
    simp [A, tabulate_apply, lift_sub, lift_mul]
  classical
  unfold realScore
  rw [← hA, ← map_zero e]
  apply bisect_map e
  intro t
  exact Bool.eq_iff_iff.mpr ((pd_block e he A t).trans (by simp [realTest]))

private lemma size_map {m n : ℕ} (A : Input K m n) :
    e (size A) = entrySize (A.map (lift e)) := by
  have habs (x : K) : e |x| = |e x| := by
    by_cases hx : 0 ≤ x
    · have hh := he.monotone hx
      rw [map_zero] at hh
      rw [abs_of_nonneg hx, abs_of_nonneg hh]
    · have hlt := lt_of_not_ge hx
      have hh := he hlt
      rw [map_zero] at hh
      rw [abs_of_neg hlt, abs_of_neg hh, map_neg]
  simp [size, entrySize, lift, habs]

set_option maxHeartbeats 800000 in
private lemma algorithm_map {m n : ℕ} (X Y : Input K m n) (k : ℕ)
    (hne : size Y ≠ 0) :
    let x := X.map (lift e)
    let y := Y.map (lift e)
    let S := entrySize x
    let T := entrySize y
    let D : ℝ := 2*((m+1:ℕ):ℝ)*((n+1:ℕ):ℝ)
    let R := 2*D*S/T
    let U := S+2*R*T
    let d := steps m n k
    let f := realScore x y d U
    lift e (algorithm X Y k) =
      search (fun a => search (point a) f d (-R) R) f d (-R) R := by
  dsimp only
  simp only [algorithm, algorithmAtDepth, if_neg hne]
  let S := size X
  let T := size Y
  let D : K := 2*((m+1:ℕ):K)*((n+1:ℕ):K)
  let R := 2*D*S/T
  let U := S+2*R*T
  let d := steps m n k
  let s := fun z => bisect (fun t => positivePivots (m+n)
    (block (tabulate (fun i j => X i j-z*Y i j)) t)) d 0 U
  let f := realScore (X.map (lift e)) (Y.map (lift e)) d (e U)
  have hs (z : Pair K) : e (s z) = f (lift e z) := score_map e he X Y d U z
  have hcolumn (a : K) : lift e (search (fun b => (⟨a,b⟩ : Pair K)) s d (-R) R) =
      search (point (e a)) f d (e (-R)) (e R) :=
    search_map e he (lift e) _ _ s f (fun _ => rfl) hs d _ _
  have h := search_map e he (lift e)
    (fun a => search (fun b => (⟨a,b⟩ : Pair K)) s d (-R) R)
    (fun a => search (point a) f d (e (-R)) (e R)) s f hcolumn hs d (-R) R
  have hS : e S = entrySize (X.map (lift e)) := size_map e he X
  have hT : e T = entrySize (Y.map (lift e)) := size_map e he Y
  have hD : e D = 2*((m+1:ℕ):ℝ)*((n+1:ℕ):ℝ) := by
    simp only [D, map_mul, map_ofNat, map_natCast]
  have hR : e R = 2*(e D)*(e S)/(e T) := by
    simp only [R, map_div₀, map_mul, map_ofNat]
  have hU : e U = e S+2*(e R)*(e T) := by
    simp only [U, map_add, map_mul, map_ofNat]
  change lift e (search
    (fun a => search (fun b => (⟨a,b⟩ : Pair K)) s d (-R) R) s d (-R) R) = _
  simp only [f, map_neg, hU, hR, hD, hS, hT] at h
  exact h

end MapAlgorithm

private lemma search_location {α : Type} (ev : ℝ → α) (f : α → ℝ) (d : ℕ)
    (a b : ℝ) (hab : a ≤ b) :
    ∃ x ∈ Set.Icc a b, search ev f d a b = ev x := by
  induction d generalizing a b with
  | zero => exact ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  | succ n ih =>
    simp only [search]
    split
    · obtain ⟨x, ⟨hx, hx'⟩, ex⟩ := ih a ((a+2*b)/3) (by linarith)
      exact ⟨x, ⟨hx, by linarith⟩, ex⟩
    · obtain ⟨x, ⟨hx, hx'⟩, ex⟩ := ih ((2*a+b)/3) b (by linarith)
      exact ⟨x, ⟨by linarith, hx'⟩, ex⟩

private def AlmostConvex (I : Set ℝ) (g : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ u ∈ I, ∀ x ∈ I, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    g ((1-t)*u + t*x) ≤ (1-t)*g u + t*g x + ε

private lemma discard {I : Set ℝ} {g : ℝ → ℝ} {ε : ℝ} (hc : AlmostConvex I g ε)
    (he : 0 ≤ ε) {u v x : ℝ} (hu : u ∈ I) (hx : x ∈ I) (h : g u ≤ g v)
    (hpos : (u < v ∧ v ≤ x ∧ x ≤ 2*v-u) ∨ (v < u ∧ x ≤ v ∧ 2*v-u ≤ x)) :
    g u ≤ g x + 2*ε := by
  let t := (v-u)/(x-u)
  have ht : 1/2 ≤ t ∧ t ≤ 1 ∧ x-u ≠ 0 := by
    dsimp [t]
    rcases hpos with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
    · have hp : 0 < x-u := by linarith
      exact ⟨(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 (by linarith), hp.ne'⟩
    · have hn : x-u < 0 := by linarith
      exact ⟨(le_div_iff_of_neg hn).2 (by linarith), (div_le_iff_of_neg hn).2 (by linarith), hn.ne⟩
  have e : (1-t)*u+t*x = v := by
    have hmul : t*(x-u) = v-u := div_mul_cancel₀ _ ht.2.2
    linarith
  have hq := hc u hu x hx t (by linarith [ht.1]) ht.2.1
  rw [e] at hq
  by_cases hle : g u ≤ g x
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr (le_of_not_ge hle))]

private noncomputable def err (d : ℕ) (a b L ε : ℝ) : ℝ :=
  L*(b-a)*(2/3)^d + (2*(d:ℝ)+1)*ε

set_option maxHeartbeats 800000 in
private lemma search_accuracy {α : Type} {lo hi L ε : ℝ}
    (ev : ℝ → α) (f : α → ℝ) (g : ℝ → ℝ) (hg : ∀ x, f (ev x) = g x)
    (hL : 0 ≤ L) (he : 0 ≤ ε)
    (hc : AlmostConvex (Set.Icc lo hi) g ε)
    (hl : ∀ a ∈ Set.Icc lo hi, ∀ x ∈ Set.Icc lo hi, a ≤ x → g a ≤ g x + L*(x-a) + ε)
    (d : ℕ) (a b x : ℝ) (hlo : lo ≤ a) (hhi : b ≤ hi) (ha : a ≤ x) (hb : x ≤ b) :
    f (search ev f d a b) ≤ g x + err d a b L ε := by
  have hx : x ∈ Set.Icc lo hi := ⟨hlo.trans ha, hb.trans hhi⟩
  induction d generalizing a b x with
  | zero =>
    rw [search, hg]
    simp only [err, pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_add, one_mul]
    linarith [hl a ⟨hlo, ha.trans (hb.trans hhi)⟩ x hx ha, mul_le_mul_of_nonneg_left hb hL]
  | succ d ih =>
    let p := (2*a+b)/3
    let q := (a+2*b)/3
    have hp : 3*p = 2*a+b := by dsimp [p]; ring
    have hq : 3*q = a+2*b := by dsimp [q]; ring
    have el : err (d+1) a b L ε = err d a q L ε + 2*ε := by
      simp only [err, q, pow_succ, Nat.cast_succ]; ring
    have er : err (d+1) a b L ε = err d p b L ε + 2*ε := by
      simp only [err, p, pow_succ, Nat.cast_succ]; ring
    simp only [search, hg]
    split
    · rename_i h
      change g p ≤ g q at h
      rw [el]
      by_cases hxq : x ≤ q
      · exact (ih a q x hlo (by linarith) ha hxq (by exact hx)).trans (by linarith)
      · have hd := discard hc he (show p ∈ Set.Icc lo hi from ⟨by linarith, by linarith⟩)
          hx h (Or.inl ⟨by linarith, by linarith, by linarith⟩)
        refine (ih a q p hlo (by linarith) (by linarith) (by linarith) ?_).trans (by linarith)
        exact ⟨by linarith, by linarith⟩
    · rename_i h
      change ¬ g p ≤ g q at h
      rw [er]
      by_cases hpx : p ≤ x
      · exact (ih p b x (by linarith) hhi hpx hb (by exact hx)).trans (by linarith)
      · have hd := discard hc he (show q ∈ Set.Icc lo hi from ⟨by linarith, by linarith⟩)
          hx (le_of_not_ge h) (Or.inr ⟨by linarith, by linarith, by linarith⟩)
        refine (ih p b q (by linarith) hhi (by linarith) (by linarith) ?_).trans (by linarith)
        exact ⟨by linarith, by linarith⟩

private lemma mix_in_Icc {R v w t : ℝ} (hv : v ∈ Set.Icc (-R) R)
    (hw : w ∈ Set.Icc (-R) R) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t)*v+t*w ∈ Set.Icc (-R) R := by
  have hp := sub_nonneg.mpr ht'
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hv.1 hp, mul_le_mul_of_nonneg_left hw.1 ht]
  · nlinarith [mul_le_mul_of_nonneg_left hv.2 hp, mul_le_mul_of_nonneg_left hw.2 ht]

set_option maxHeartbeats 800000 in
private lemma nested_accuracy {m n : ℕ} (X Y : Mat m n) (d : ℕ) (R E : ℝ)
    (hR : 0 ≤ R) (hE : 0 ≤ E) (f : ℂ → ℝ)
    (hf : ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R,
      objective X Y (point x y) ≤ f (point x y) ∧
      f (point x y) ≤ objective X Y (point x y) + E)
    (x y : ℝ) (hx : x ∈ Set.Icc (-R) R) (hy : y ∈ Set.Icc (-R) R) :
    objective X Y (search (fun a => search (point a) f d (-R) R) f d (-R) R) ≤
      objective X Y (point x y) +
        (2*(d:ℝ)+2)*(err d (-R) R ‖Y‖ E+E) + ‖Y‖*(R- -R)*(2/3)^d := by
  let I := Set.Icc (-R) R
  let col := fun a => search (point a) f d (-R) R
  let g := fun a => f (col a)
  let J := err d (-R) R ‖Y‖ E + E
  have hJ : 0 ≤ J := by
    have h : 0 ≤ R - -R := by linarith
    unfold J err
    positivity
  have hab : -R ≤ R := by linarith
  have loc (u : ℝ) : ∃ v ∈ I, col u = point u v :=
    search_location (point u) f d (-R) R hab
  have spec (u : ℝ) (hu : u ∈ I) (v : ℝ) (hv : v ∈ I) : g u ≤ objective X Y (point u v) + J := by
    let gu := fun b => f (point u b)
    have hc : AlmostConvex I gu E := by
      intro a ha b hb t ht ht'
      have hco := convex_obj X Y u a u b t ht ht'
      rw [show (1-t)*u+t*u = u by ring] at hco
      dsimp [gu]
      linarith [(hf u hu _ (mix_in_Icc ha hb ht ht')).2,
        mul_le_mul_of_nonneg_left (hf u hu a ha).1 (sub_nonneg.mpr ht'),
        mul_le_mul_of_nonneg_left (hf u hu b hb).1 ht]
    have hl (a : ℝ) (ha : a ∈ I) (b : ℝ) (hb : b ∈ I) (h : a ≤ b) : gu a ≤ gu b + ‖Y‖*(b-a) + E := by
      have hop := lip_obj X Y (point u a) (point u b)
      rw [vertical a u b h] at hop
      dsimp [gu]
      linarith [(hf u hu a ha).2, (hf u hu b hb).1]
    have hh := search_accuracy (point u) f gu (fun _ => rfl) (norm_nonneg Y) hE hc hl
      d (-R) R v le_rfl le_rfl hv.1 hv.2
    have hv' := (hf u hu v hv).2
    change g u ≤ gu v + _ at hh
    unfold J gu at *
    linarith
  have hc : AlmostConvex I g J := by
    intro a ha b hb t ht ht'
    obtain ⟨v,hv,ev⟩ := loc a
    obtain ⟨w,hw,ew⟩ := loc b
    have hco := convex_obj X Y a v b w t ht ht'
    have hs := spec _ (mix_in_Icc ha hb ht ht') _ (mix_in_Icc hv hw ht ht')
    have h₁ : objective X Y (point a v) ≤ g a := by simpa [g, ev] using (hf a ha v hv).1
    have h₂ : objective X Y (point b w) ≤ g b := by simpa [g, ew] using (hf b hb w hw).1
    linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left h₂ ht]
  have hl (a : ℝ) (ha : a ∈ I) (b : ℝ) (hb : b ∈ I) (hab' : a ≤ b) : g a ≤ g b + ‖Y‖*(b-a) + J := by
    obtain ⟨w,hw,ew⟩ := loc b
    have h := lip_obj X Y (point a w) (point b w)
    rw [horizontal a b w hab'] at h
    have h₁ : objective X Y (point b w) ≤ g b := by simpa [g, ew] using (hf b hb w hw).1
    linarith [spec a ha w hw]
  have hmain := search_accuracy col f g (fun _ => rfl) (norm_nonneg Y) hJ hc hl
    d (-R) R x le_rfl le_rfl hx.1 hx.2
  obtain ⟨a,ha,ea⟩ := search_location col f d (-R) R hab
  obtain ⟨b,hb,eb⟩ := loc a
  have hle : objective X Y (search col f d (-R) R) ≤ f (search col f d (-R) R) := by
    rw [ea, eb]
    exact (hf a ha b hb).1
  change objective X Y (search col f d (-R) R) ≤ _
  refine hle.trans (hmain.trans ?_)
  calc
    _ ≤ (objective X Y (point x y) + J) + err d (-R) R ‖Y‖ J :=
      add_le_add_left (spec x hx y hy) _
    _ = _ := by unfold J err; ring

private lemma decaySquared (j : ℕ) :
    (2*((4*j+16:ℕ):ℝ)+4)^2*(2/3 : ℝ)^(4*j+16) ≤ 4/2^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    let d := 4*j+16
    have hd : (16:ℝ) ≤ d := by exact_mod_cast (show 16 ≤ d by dsimp [d]; omega)
    have hsteps : 4*(j+1)+16 = d+4 := by dsimp [d]; omega
    have hg : 2*(d:ℝ)+12 ≤ (5/4)*(2*(d:ℝ)+4) := by linarith
    rw [hsteps, Nat.cast_add, Nat.cast_ofNat, pow_add, pow_succ (2:ℝ)]
    calc
      _ = ((2*(d:ℝ)+12)^2*(2/3)^4)*(2/3)^d := by ring
      _ ≤ (((5/4)*(2*(d:ℝ)+4))^2*(2/3)^4)*(2/3)^d := by gcongr
      _ ≤ ((2*(d:ℝ)+4)^2*(1/2))*(2/3)^d := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h₀ : (5/4:ℝ)^2*(2/3)^4 ≤ 1/2 := by norm_num
        convert mul_le_mul_of_nonneg_right h₀ (sq_nonneg (2*(d:ℝ)+4)) using 1 <;> ring
      _ = ((2*(d:ℝ)+4)^2*(2/3)^d)/2 := by ring
      _ ≤ (4/2^j)/2 := by gcongr
      _ = _ := by ring

private lemma dimensionGrowth (P : ℕ) (hP : 0 < P) :
    4*(1+4*(2*(P:ℝ)))*(2*(P:ℝ)) ≤ (2:ℝ)^(4*P+4) := by
  by_cases hp : P = 1
  · subst P
    norm_num
  · have hp2 : 2 ≤ P := by omega
    have hpow : (P:ℝ) ≤ (2:ℝ)^P := by
      exact_mod_cast (Nat.lt_two_pow_self (n := P)).le
    have hP' : (1:ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
    have hP'' : (2:ℝ) ≤ P := by exact_mod_cast hp2
    calc
      _ ≤ 128*(P:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hP') (by positivity : 0 ≤ (P:ℝ))]
      _ ≤ 128*((2:ℝ)^P)^2 := by gcongr
      _ = (2:ℝ)^(2*P+7) := by rw [pow_add, Nat.mul_comm 2 P, pow_mul]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

private lemma point_le {R x y : ℝ} (hx : x ∈ Set.Icc (-R) R) (hy : y ∈ Set.Icc (-R) R) :
    ‖point x y‖ ≤ 2*R := by
  have he : point x y = (x : ℂ) + (y : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [point]
  rw [he]
  have h := norm_add_le (x : ℂ) ((y : ℂ)*Complex.I)
  simp [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
  linarith [(abs_le.mpr hx : |x| ≤ R), (abs_le.mpr hy : |y| ≤ R)]

set_option maxHeartbeats 1000000 in
private lemma guaranteeReal {m n : ℕ} (X Y : Mat m n) (k : ℕ) (z : ℂ) :
    let S := entrySize X
    let T := entrySize Y
    let D : ℝ := 2*((m+1:ℕ):ℝ)*((n+1:ℕ):ℝ)
    let R := 2*D*S/T
    let U := S+2*R*T
    let d := steps m n k
    let f := realScore X Y d U
    objective X Y (search (fun x => search (point x) f d (-R) R) f d (-R) R) ≤
      objective X Y z + ‖X‖/2^k := by
  dsimp only
  by_cases hY : Y = 0
  · simp only [hY, objective, smul_zero, sub_zero, le_add_iff_nonneg_right]
    positivity
  let P := (m+1)*(n+1)
  let S := entrySize X
  let T := entrySize Y
  let D : ℝ := 2*((m+1:ℕ):ℝ)*((n+1:ℕ):ℝ)
  let R := 2*D*S/T
  let U := S+2*R*T
  let d := steps m n k
  let E := U/2^d
  let f := realScore X Y d U
  change objective X Y (search (fun x => search (point x) f d (-R) R) f d (-R) R) ≤ _
  have hD : 0 ≤ D := by unfold D; positivity
  have hDP : D = 2*(P:ℝ) := by simp [P, D, mul_assoc]
  have hP : 0 < P := by unfold P; positivity
  have hX := entrySize_bounds X
  have hY' := entrySize_bounds Y
  have hS : 0 ≤ S := (norm_nonneg X).trans hX.1
  have hyNorm := norm_pos_iff.mpr hY
  have hT : 0 < T := hyNorm.trans_le hY'.1
  have hR : 0 ≤ R := by unfold R; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hRT : R*T = 2*D*S := div_mul_cancel₀ _ hT.ne'
  have hRadius : exactRadius X Y ≤ R := by
    unfold exactRadius
    apply (div_le_iff₀ hyNorm).mpr
    apply (le_of_mul_le_mul_right _ hT)
    calc
      2*‖X‖*T ≤ 2*S*(D*‖Y‖) := by gcongr <;> first | exact hX.1 | exact hY'.2
      _ = R*‖Y‖*T := by rw [mul_right_comm R, hRT]; ring
  obtain ⟨w, hw, hzw⟩ := restrict_disk X Y hY z
  have hxr := abs_le.mp ((Complex.abs_re_le_norm w).trans (hw.trans hRadius))
  have hyr := abs_le.mp ((Complex.abs_im_le_norm w).trans (hw.trans hRadius))
  have hf (x : ℝ) (hx : x ∈ Set.Icc (-R) R) (y : ℝ) (hy : y ∈ Set.Icc (-R) R) :
      objective X Y (point x y) ≤ f (point x y) ∧
        f (point x y) ≤ objective X Y (point x y) + E := by
    apply realScore_accuracy
    unfold objective
    calc
      _ ≤ ‖X‖ + ‖point x y • Y‖ := norm_sub_le _ _
      _ ≤ U := by
        unfold U
        rw [norm_smul]
        gcongr <;> first | exact hX.1 | exact hY'.1 | exact point_le hx hy
  have hh := nested_accuracy X Y d R E hR hE f hf w.re w.im hxr hyr
  have hpoint : point w.re w.im = w := by cases w; rfl
  rw [hpoint] at hh
  refine hh.trans ?_
  have hLength : ‖Y‖*(R- -R) ≤ U := by
    have h₁ := mul_le_mul_of_nonneg_left hY'.1 (show 0 ≤ 2*R by positivity)
    change 2*R*‖Y‖ ≤ 2*R*T at h₁
    unfold U
    linarith
  let q := (2/3 : ℝ)^d
  have hq : 0 ≤ q := by unfold q; positivity
  have hEq : E ≤ U*q := by
    unfold E q
    rw [div_eq_mul_inv, ← inv_pow]
    gcongr
    norm_num
  have hJ : err d (-R) R ‖Y‖ E + E ≤ (2*(d:ℝ)+3)*(U*q) := by
    have h₁ := mul_le_mul_of_nonneg_right hLength hq
    have h₂ := mul_le_mul_of_nonneg_left hEq (show 0 ≤ 2*(d:ℝ)+1 by positivity)
    change ‖Y‖*(R- -R)*q ≤ U*q at h₁
    change ‖Y‖*(R- -R)*q + (2*(d:ℝ)+1)*E + E ≤ _
    linarith
  have hfactors : (2*(d:ℝ)+2)*((2*(d:ℝ)+3)*(U*q)) + U*q ≤
      (2*(d:ℝ)+4)^2*(U*q) := by
    have h : 0 ≤ (6*(d:ℝ)+9)*(U*q) := by positivity
    nlinarith
  have hUbound : U ≤ (1+4*D)*D*‖X‖ := by
    have hx' : S ≤ D*‖X‖ := hX.2
    have heq : U = (1+4*D)*S := by
      unfold U
      linear_combination 2*hRT
    rw [heq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx' (by positivity)
  have hdec : (2*(d:ℝ)+4)^2*q ≤ 4/2^(k+4*P+4) := decaySquared (k+4*P+4)
  have hscale : 4*(1+4*D)*D ≤ 2^(4*P+4) := by rw [hDP]; exact dimensionGrowth P hP
  have h₃ : 0 ≤ (1+4*D)*D := by positivity
  have herr :
      (2*(d:ℝ)+2)*(err d (-R) R ‖Y‖ E + E) + ‖Y‖*(R- -R)*q ≤ ‖X‖/2^k := by
    calc
      _ ≤ (2*(d:ℝ)+2)*((2*(d:ℝ)+3)*(U*q)) + U*q := by gcongr
      _ ≤ (2*(d:ℝ)+4)^2*(U*q) := hfactors
      _ = ((2*(d:ℝ)+4)^2*q)*U := by ring
      _ ≤ (4/2^(k+4*P+4))*((1+4*D)*D*‖X‖) := by gcongr
      _ = (4*(1+4*D)*D / 2^(4*P+4)) * (‖X‖/2^k) := by
        rw [show k+4*P+4 = k+(4*P+4) by omega, pow_add]
        ring
      _ ≤ _ := by
        have hdiv := (div_le_one (by positivity : 0 < (2:ℝ)^(4*P+4))).mpr hscale
        simpa using mul_le_mul_of_nonneg_right hdiv (show 0 ≤ ‖X‖/2^k by positivity)
  linarith

private lemma guaranteeField (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e : K →+* ℝ) (he : StrictMono e) (m n : ℕ) (X Y : Input K m n) (k : ℕ) (z : ℂ) :
    objective (X.map (lift e)) (Y.map (lift e)) (lift e (algorithm X Y k)) ≤
      objective (X.map (lift e)) (Y.map (lift e)) z + ‖X.map (lift e)‖ / 2^k := by
  by_cases hY : size Y = 0
  · have hs := size_map e he Y
    rw [hY, map_zero] at hs
    have hz : Y.map (lift e) = 0 :=
      norm_le_zero_iff.mp ((entrySize_bounds (Y.map (lift e))).1.trans hs.symm.le)
    simp only [hz, objective, smul_zero, sub_zero, le_add_iff_nonneg_right]
    positivity
  · rw [algorithm_map e he X Y k hY]
    exact guaranteeReal _ _ k z

/-- The positive-pivot test uses one comparison and at most one inverse per
step, then updates at most n² entries. Charge 32 scalar operations per update
for the two complex-coordinate products and the subtraction. -/
private def pivotWork : ℕ → ℕ
  | 0 => 0
  | n+1 => 4 + 32*n^2 + pivotWork n

/-- One bisection iteration forms a midpoint, fills the block matrix, and
runs a positive-pivot test. -/
private def bisectWork (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => 8 + 4*s^2 + pivotWork s + bisectWork s d

/-- One ternary iteration forms two coordinates, evaluates both, scores
both, compares the scores, and continues in one interval. The final
iteration only evaluates its endpoint. -/
private def searchWork (evaluate score : ℕ) : ℕ → ℕ
  | 0 => evaluate
  | d+1 => 12 + 2*(evaluate+score) + searchWork evaluate score d

/-- Worst-case arithmetic work, counting real coordinate operations and
comparisons. The setup reads both inputs. Each score forms one residual and
then bisects. The inner search evaluates a coordinate pair with zero field
operations. The outer search evaluates an entire inner search. -/
private def workBound (m n k : ℕ) : ℕ :=
  let d := steps m n k
  let score := 16*m*n + bisectWork (m+n) d
  32*(m+1)*(n+1) + 32 + searchWork (searchWork 0 score d) score d

private lemma pivot_work_le (n : ℕ) :
    pivotWork n ≤ n*(4+32*n^2) := by
  induction n with
  | zero => simp [pivotWork]
  | succ n ih =>
    rw [pivotWork]
    have h : 4+32*n^2 ≤ 4+32*(n+1)^2 := by gcongr <;> omega
    calc
      _ ≤ (4+32*(n+1)^2) + n*(4+32*(n+1)^2) :=
        Nat.add_le_add h (ih.trans (Nat.mul_le_mul_left n h))
      _ = _ := by ring

private lemma bisect_work_eq (s d : ℕ) :
    bisectWork s d = d*(8+4*s^2+pivotWork s) := by
  induction d with
  | zero => simp [bisectWork]
  | succ d ih => rw [bisectWork, ih]; ring

private lemma search_work_eq (a b d : ℕ) :
    searchWork a b d = a+d*(12+2*(a+b)) := by
  induction d with
  | zero => simp [searchWork]
  | succ d ih => rw [searchWork, ih]; ring

private lemma loop_work_le (m n k : ℕ) :
    workBound m n k ≤
      32*(m+1)*(n+1) + 32 + 64*(2*steps m n k+1)^2*(steps m n k+1)*(m+n+1)^3 := by
  let r := m+n
  let d := steps m n k
  let A := 16*m*n + bisectWork r d
  have hm : m ≤ r := by dsimp [r]; omega
  have hn : n ≤ r := by dsimp [r]; omega
  have hp : pivotWork r ≤ r*(4+32*r^2) := pivot_work_le r
  have hb : 8+4*r^2+pivotWork r ≤ 48*(r+1)^3 := by
    calc
      _ ≤ 8+4*r^2+r*(4+32*r^2) := by omega
      _ ≤ _ := by
        calc
          _ = 32*r^3 + 4*r^2 + 4*r + 8 := by ring
          _ ≤ 48*r^3 + 144*r^2 + 144*r + 48 := by omega
          _ = _ := by ring
  have hs : A+6 ≤ 64*(d+1)*(r+1)^3 := by
    unfold A
    rw [bisect_work_eq]
    calc
      _ ≤ 16*r^2 + d*(48*(r+1)^3)+6 := by
        have hmn : 16*m*n ≤ 16*r^2 := by
          rw [pow_two, mul_assoc]
          exact Nat.mul_le_mul_left 16 (Nat.mul_le_mul hm hn)
        exact Nat.add_le_add_right (Nat.add_le_add hmn (Nat.mul_le_mul_left d hb)) 6
      _ ≤ _ := by
        have hbase : 16*r^2+6 ≤ 64*(r+1)^3 := by
          calc
            _ ≤ 64*r^3 + 192*r^2 + 192*r + 64 := by omega
            _ = _ := by ring
        have hstep : 48*d*(r+1)^3 ≤ 64*d*(r+1)^3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        calc
          _ = 48*d*(r+1)^3 + (16*r^2+6) := by ring
          _ ≤ 64*d*(r+1)^3 + 64*(r+1)^3 := Nat.add_le_add hstep hbase
          _ = _ := by ring
  change 32*(m+1)*(n+1)+32+searchWork (searchWork 0 A d) A d ≤ _
  have hsearch : searchWork (searchWork 0 A d) A d ≤ (2*d+1)^2*(A+6) := by
    simp only [search_work_eq]
    calc
      _ = (4*d^2+4*d)*(A+6) := by ring
      _ ≤ (4*d^2+4*d+1)*(A+6) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = _ := by ring
  calc
    _ ≤ 32*(m+1)*(n+1)+32+(2*d+1)^2*(A+6) := by omega
    _ ≤ 32*(m+1)*(n+1)+32+(2*d+1)^2*(64*(d+1)*(r+1)^3) := by gcongr
    _ = _ := by ring

private lemma work_polynomial : ∃ C : ℕ, ∀ m n k, workBound m n k ≤ C*(m+n+k+1)^9 := by
  refine ⟨40000000, fun m n k => ?_⟩
  let s := m+n+k+1
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hm : m+1 ≤ s := by dsimp [s]; omega
  have hn : n+1 ≤ s := by dsimp [s]; omega
  have hk : k ≤ s := by dsimp [s]; omega
  have hmn : m+n+1 ≤ s := by dsimp [s]; omega
  have hP : (m+1)*(n+1) ≤ s^2 := by simpa [pow_two] using Nat.mul_le_mul hm hn
  have hs2 : s ≤ s^2 := by simpa [pow_two] using Nat.mul_le_mul_left s hs
  have hs2₀ : 1 ≤ s^2 := hs.trans hs2
  have hd : steps m n k ≤ 52*s^2 := by
    unfold steps
    omega
  have hd₁ : 2*steps m n k+1 ≤ 105*s^2 := by omega
  have hd₂ : steps m n k+1 ≤ 53*s^2 := by omega
  have hs9 : s^2 ≤ s^9 := Nat.pow_le_pow_right hs (by decide)
  refine (loop_work_le m n k).trans ?_
  rw [mul_assoc 32 (m+1) (n+1)]
  calc
    _ ≤ 32*s^2 + 32 + 64*(105*s^2)^2*(53*s^2)*s^3 := by gcongr
    _ = 32*s^2 + 32 + 37396800*s^9 := by ring
    _ ≤ 40000000*s^9 := by omega

section OperationCount

variable {K : Type} [Field K] [LinearOrder K]

@[simp] private lemma value_pure {α : Type} (a : α) :
    (pure a : Metered α).value = a := rfl

@[simp] private lemma count_pure {α : Type} (a : α) :
    (pure a : Metered α).count = 0 := rfl

@[simp] private lemma value_bind {α β : Type} (a : Metered α) (f : α → Metered β) :
    (a >>= f).value = (f a.value).value := rfl

@[simp] private lemma count_bind {α β : Type} (a : Metered α) (f : α → Metered β) :
    (a >>= f).count = a.count + (f a.value).count := rfl

@[simp] private lemma value_scalar {α : Type} (a : α) : (scalar a).value = a := rfl
@[simp] private lemma count_scalar {α : Type} (a : α) : (scalar a).count = 1 := rfl

private lemma tabulate_value {α : Type} {m n : ℕ} (f : Fin m → Fin n → Metered α) :
    (tabulateCounted f).value = tabulate (fun i j => (f i j).value) := by
  simp only [tabulateCounted, tabulate_apply]

private lemma tabulate_count {α : Type} {m n : ℕ} (f : Fin m → Fin n → Metered α)
    (b : ℕ) (h : ∀ i j, (f i j).count ≤ b) :
    (tabulateCounted f).count ≤ m*n*b := by
  simp only [tabulateCounted, tabulate_apply, mul_assoc]
  calc
    _ ≤ ∑ _ : Fin m, ∑ _ : Fin n, b :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = _ := by simp

@[simp] private lemma sum_value {n : ℕ} (f : Fin n → Metered K) :
    (sumCounted f).value = ∑ i, (f i).value := by simp [sumCounted]

private lemma sum_count {n : ℕ} (f : Fin n → Metered K)
    (b : ℕ) (h : ∀ i, (f i).count ≤ b) :
    (sumCounted f).count ≤ n*(b+1) := by
  simp only [sumCounted, Vector.get_ofFn]
  calc
    _ ≤ ∑ _ : Fin n, (b+1) := sum_le_sum fun i _ => Nat.add_le_add_right (h i) 1
    _ = _ := by simp

private lemma abs_value [IsStrictOrderedRing K] (a : K) :
    (absCounted a).value = |a| := by
  by_cases h : a < 0
  · simp [absCounted, h, abs_of_neg h]
  · simp [absCounted, h, abs_of_nonneg (le_of_not_gt h)]

private lemma abs_count (a : K) : (absCounted a).count ≤ 2 := by
  by_cases h : a < 0 <;> simp [absCounted, h]

@[simp] private lemma size_value [IsStrictOrderedRing K] {m n : ℕ} (A : Input K m n) :
    (sizeCounted A).value = size A := by
  simp [sizeCounted, size, abs_value]

private lemma size_count {m n : ℕ} (A : Input K m n) :
    (sizeCounted A).count ≤ m*(n*6+1) := by
  unfold sizeCounted
  apply sum_count
  intro i
  apply sum_count
  intro j
  simp only [count_bind, count_scalar]
  have ha := abs_count (A i j).re
  have hb := abs_count (A i j).im
  omega

@[simp] private lemma mul_value (a b : Pair K) : (pairMulCounted a b).value = a*b := by
  apply QuadraticAlgebra.ext <;>
    simp [pairMulCounted, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      sub_eq_add_neg, add_comm]

@[simp] private lemma sub_value (a b : Pair K) : (pairSubCounted a b).value = a-b := by
  apply QuadraticAlgebra.ext <;> simp [pairSubCounted]

@[simp] private lemma count_pair_mul (a b : Pair K) : (pairMulCounted a b).count = 6 := rfl
@[simp] private lemma count_pair_sub (a b : Pair K) : (pairSubCounted a b).count = 2 := rfl

@[simp] private lemma pivot_step_value {n : ℕ} (A : Input K (n+1) (n+1)) :
    (pivotStepCounted A).value = pivotStep A := by
  simp [pivotStepCounted, pivotStep, tabulate_value]

private lemma pivot_step_count {n : ℕ} (A : Input K (n+1) (n+1)) :
    (pivotStepCounted A).count ≤ 1+14*n^2 := by
  simp only [pivotStepCounted, count_bind, count_scalar, value_scalar]
  rw [pow_two, mul_comm 14]
  apply Nat.add_le_add_left
  apply tabulate_count
  intro i j
  simp

@[simp] private lemma pivots_value (n : ℕ) (A : Input K n n) :
    (positivePivotsCounted n A).value = positivePivots n A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : 0 < (A 0 0).re <;> simp [positivePivotsCounted, positivePivots, h, ih]

private lemma pivots_count (n : ℕ) (A : Input K n n) :
    (positivePivotsCounted n A).count ≤ pivotWork n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    by_cases h : 0 < (A 0 0).re
    · simp only [positivePivotsCounted, count_bind, count_scalar, value_scalar, h,
        decide_true, if_true, pivotWork, pivot_step_value]
      have hstep := pivot_step_count A
      have hsub := ih (pivotStep A)
      omega
    · simp only [positivePivotsCounted, count_bind, count_scalar, value_scalar, h,
        decide_false, Bool.false_eq_true, if_false, count_pure, pivotWork]
      omega

@[simp] private lemma block_value {m n : ℕ} (A : Input K m n) (t : K) :
    (blockCounted A t).value = block A t := by
  apply Matrix.ext
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp [blockCounted, block, tabulate_value, tabulate_apply, conjugate]

private lemma block_count {m n : ℕ} (A : Input K m n) (t : K) :
    (blockCounted A t).count ≤ (m+n)^2 := by
  unfold blockCounted
  rw [pow_two, ← mul_one ((m+n)*(m+n))]
  apply tabulate_count
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

private lemma bisect_value (test : K → Metered Bool) (d : ℕ) (a b : K) :
    (bisectCounted test d a b).value = bisect (fun t => (test t).value) d a b := by
  induction d generalizing a b with
  | zero => rfl
  | succ d ih =>
    simp only [bisectCounted, value_bind, value_scalar, bisect]
    split <;> apply ih

private lemma bisect_count (test : K → Metered Bool) (s : ℕ)
    (ht : ∀ t, (test t).count ≤ s^2+pivotWork s) (d : ℕ) (a b : K) :
    (bisectCounted test d a b).count ≤ bisectWork s d := by
  induction d generalizing a b with
  | zero => exact Nat.le_refl 0
  | succ d ih =>
    simp only [bisectCounted, count_bind, count_scalar, value_scalar, bisectWork]
    have h := ht ((a+b)/2)
    split
    · have := ih a ((a+b)/2)
      omega
    · have := ih ((a+b)/2) b
      omega

private lemma search_value {α : Type} (eval : K → Metered α) (score : α → Metered K)
    (d : ℕ) (a b : K) :
    (searchCounted eval score d a b).value =
      search (fun v => (eval v).value) (fun v => (score v).value) d a b := by
  induction d generalizing a b with
  | zero => rfl
  | succ d ih =>
    simp only [searchCounted, value_bind, value_scalar, decide_eq_true_eq, search]
    split <;> apply ih

private lemma search_count {α : Type} (eval : K → Metered α) (score : α → Metered K)
    (e c : ℕ) (he : ∀ x, (eval x).count ≤ e) (hc : ∀ x, (score x).count ≤ c)
    (d : ℕ) (a b : K) :
    (searchCounted eval score d a b).count ≤ searchWork e c d := by
  induction d generalizing a b with
  | zero => exact he a
  | succ d ih =>
    simp only [searchCounted, count_bind, count_scalar, value_scalar, searchWork]
    let p := (2*a+b)/3
    let q := (a+2*b)/3
    have hpe := he p
    have hqe := he q
    have hps := hc (eval p).value
    have hqs := hc (eval q).value
    have hl := ih a q
    have hr := ih p b
    dsimp only [p, q] at hpe hqe hps hqs hl hr
    by_cases h : (score (eval ((2*a+b)/3)).value).value ≤
        (score (eval ((a+2*b)/3)).value).value <;>
      simp only [decide_eq_true_eq, h, if_true, if_false] <;> omega

@[simp] private lemma residual_value {m n : ℕ} (X Y : Input K m n) (z : Pair K) :
    (residualCounted X Y z).value = tabulate (fun i j => X i j-z*Y i j) := by
  simp [residualCounted, tabulate_value]

private lemma residual_count {m n : ℕ} (X Y : Input K m n) (z : Pair K) :
    (residualCounted X Y z).count ≤ m*n*8 := by
  unfold residualCounted
  apply tabulate_count
  intro i j
  simp

@[simp] private lemma score_value {m n : ℕ} (X Y : Input K m n) (d : ℕ)
    (U : K) (z : Pair K) :
    (scoreCounted X Y d U z).value =
      bisect (fun t => positivePivots (m+n) (block (tabulate (fun i j => X i j-z*Y i j)) t))
        d 0 U := by
  simp [scoreCounted, bisect_value]

private lemma score_count {m n : ℕ} (X Y : Input K m n) (d : ℕ)
    (U : K) (z : Pair K) :
    (scoreCounted X Y d U z).count ≤ 16*m*n + bisectWork (m+n) d := by
  have hA := residual_count X Y z
  simp only [scoreCounted, count_bind]
  have hb := bisect_count
    (fun t => do
      let B ← blockCounted (residualCounted X Y z).value t
      positivePivotsCounted (m+n) B)
    (m+n) (fun t => by
      rw [count_bind]
      exact Nat.add_le_add (block_count _ _) (pivots_count _ _)) d 0 U
  rw [mul_assoc, mul_comm 16]
  omega

private lemma box_search_value {m n : ℕ} (X Y : Input K m n) (d : ℕ) (L R U : K) :
    let score := scoreCounted X Y d U
    let f := fun z =>
      bisect (fun t => positivePivots (m+n) (block (tabulate (fun i j => X i j-z*Y i j)) t))
        d 0 U
    (searchCounted (fun x => searchCounted (fun y => pure (⟨x,y⟩ : Pair K)) score d L R)
      score d L R).value =
    search (fun x => search (fun y => (⟨x,y⟩ : Pair K)) f d L R) f d L R := by
  intro score f
  let eval := fun x => searchCounted (fun y => pure (⟨x,y⟩ : Pair K)) score d L R
  have hf : (fun z => (score z).value) = f := funext (score_value X Y d U)
  have he : (fun x => (eval x).value) =
      fun x => search (fun y => (⟨x,y⟩ : Pair K)) f d L R := by
    funext x
    dsimp only [eval]
    rw [search_value, hf]
    rfl
  change (searchCounted eval score d L R).value = _
  rw [search_value, he, hf]

private lemma setup_value [IsStrictOrderedRing K] {m n : ℕ} (X Y : Input K m n) :
    (setupCounted X Y).value =
      if size Y = 0 then none else
        let D : K := 2 * ((m+1 : ℕ) : K) * ((n+1 : ℕ) : K)
        let R := 2 * D * size X / size Y
        let U := size X + 2*R*size Y
        some (-R, R, U) := by
  by_cases h : size Y = 0 <;>
    simp only [setupCounted, value_bind, size_value, h, decide_true, decide_false,
      Bool.false_eq_true, if_true, if_false, value_scalar, value_pure]

private lemma instrument_value_at [IsStrictOrderedRing K] {m n : ℕ}
    (X Y : Input K m n) (d : ℕ) :
    (algorithmCountedAtDepth X Y d).value = algorithmAtDepth X Y d := by
  by_cases h : size Y = 0
  · simp only [algorithmCountedAtDepth, algorithmAtDepth, value_bind, setup_value,
      h, if_true, value_pure]
  · simp only [algorithmCountedAtDepth, algorithmAtDepth, value_bind, setup_value,
      h, if_false]
    exact box_search_value X Y d _ _ _

private lemma instrument_value [IsStrictOrderedRing K] {m n : ℕ}
    (X Y : Input K m n) (k : ℕ) : (algorithmCounted X Y k).value = algorithm X Y k :=
  instrument_value_at X Y (steps m n k)

private lemma setup_bound [IsStrictOrderedRing K] {m n : ℕ} (X Y : Input K m n) :
    (setupCounted X Y).count ≤ 32*(m+1)*(n+1) + 32 := by
  have hX := size_count X
  have hY := size_count Y
  have hsetup : (sizeCounted X).count + (sizeCounted Y).count + 12 ≤
      32*(m+1)*(n+1) + 32 := by
    ring_nf at hX hY ⊢
    omega
  by_cases h : size Y = 0 <;>
    simp only [setupCounted, count_bind, value_scalar, size_value, h, decide_true, decide_false,
      Bool.false_eq_true, if_true, if_false, count_scalar, count_pure] <;> omega

private lemma instrument_bound_at [IsStrictOrderedRing K] {m n : ℕ}
    (X Y : Input K m n) (d : ℕ) :
    let c := 16*m*n + bisectWork (m+n) d
    (algorithmCountedAtDepth X Y d).count ≤
      32*(m+1)*(n+1) + 32 + searchWork (searchWork 0 c d) c d := by
  intro c
  simp only [algorithmCountedAtDepth, count_bind]
  apply Nat.add_le_add (setup_bound X Y)
  cases (setupCounted X Y).value with
  | none => exact Nat.zero_le _
  | some bounds =>
    obtain ⟨L, R, U⟩ := bounds
    exact search_count _ _ _ _ (fun _ => search_count _ _ 0 c (fun _ => Nat.le_refl 0)
      (score_count X Y d U) d L R) (score_count X Y d U) d L R

private lemma instrument_bound [IsStrictOrderedRing K] {m n : ℕ}
    (X Y : Input K m n) (k : ℕ) : (algorithmCounted X Y k).count ≤ workBound m n k :=
  instrument_bound_at X Y (steps m n k)

end OperationCount

private lemma counted_polynomial :
    ∃ C : ℕ, ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (m n : ℕ) (X Y : Input K m n) (k : ℕ),
      (algorithmCounted X Y k).value = algorithm X Y k ∧
      (algorithmCounted X Y k).count ≤ C*(m+n+k+1)^9 := by
  obtain ⟨C, hC⟩ := work_polynomial
  exact ⟨C, fun _ _ _ _ _ _ X Y k => ⟨instrument_value X Y k,
    (instrument_bound X Y k).trans (hC _ _ _)⟩⟩

end OMA.P_mo_271853_c3

open OMA.P_mo_271853_c3

theorem OMA.solution : type_of% @OMA.S_mo_271853_c3.main :=
  ⟨guaranteeField, counted_polynomial, fun _ _ => attained, sharpRect, positive_case⟩
