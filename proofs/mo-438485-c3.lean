import OMAStatements.S_mo_438485_c3

/-!
Disproof of `OMA.S_mo_438485_c3.main`.

We construct an explicit smooth Morse function `fCounter : CP 2 → ℝ` with exactly 3 critical
points, namely the three coordinate points `[1:0:0]`, `[0:1:0]`, `[0:0:1]`:
  `fCounter([z₀ : z₁ : z₂]) = (‖z₀‖² - ‖z₁‖²) / ‖z‖² + Re(conj(z₂)² z₀ z₁) / (2 ‖z‖⁴)`.

1. Homogeneity and smoothness follow immediately since `‖z‖² ≥ 1` in every affine chart.
2. Computing the derivative of the homogeneous lift shows that `fderiv ℝ (fCounter ∘ affinePoint i) x = 0`
   iff `x = 0`, so `criticalPoints fCounter = {e₀, e₁, e₂}` has cardinality 3.
3. Explicit second derivatives at `x = 0` in the three charts prove `IsMorse fCounter`.
4. If `Φ : CP 2 ≃ CP 2` is a symplectomorphism with `HeightLike (fCounter ∘ Φ)`, then every `eᵢ`
   is a critical point of `fCounter ∘ Φ`, so `Φ` maps `{e₀, e₁, e₂}` bijectively onto
   `criticalPoints fCounter`, giving some `i` with `Φ(eᵢ) = e₂`. Comparing the quadratic Taylor
   terms of `(fCounter ∘ Φ) ∘ affinePoint i` and `fCounter ∘ affinePoint 2` via the symplectic
   derivative `A = DΦ(eᵢ)` yields a real-linear conjugacy `M_Q ∘ A = A ∘ M_H` between the
   Hamiltonian Hessian operators. Since `(M_Q² + (15/16) I)² = -(1/4) I` while `M_H²` acts
   diagonally with real entries `-aₖ²`, applying both sides to a coordinate basis vector gives
   `(-a₀² + 15/16)² = -1/4`, contradiction.

The `HeightLike` predicate on `CP 2` and the symplectic Hessian obstruction strategy build on
`mo-438485-c2`, supplying the missing global smooth Morse function on `CP 2` with exactly 3
critical points to settle the full global conjecture negatively.
-/

namespace OMA.P_mo_438485_c3

open OMA.S_mo_438485_c3 Filter Topology
open scoped ContDiff

noncomputable section

/-! Section 1: Basic helpers on complex numbers and affine charts -/

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma hasFDerivAt_norm_sq_complex (a : ℂ) :
    HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2)
      ((2 * a.re) • Complex.reCLM + (2 * a.im) • Complex.imCLM) a := by
  have hfun : (fun z : ℂ => ‖z‖ ^ 2) =
      fun z : ℂ => Complex.reCLM z * Complex.reCLM z + Complex.imCLM z * Complex.imCLM z := by
    ext z
    rw [norm_sq_eq_re_sq_add_im_sq]
    simp [sq]
  rw [hfun]
  have h1 := (Complex.reCLM.hasFDerivAt (x := a)).mul (Complex.reCLM.hasFDerivAt (x := a))
  have h2 := (Complex.imCLM.hasFDerivAt (x := a)).mul (Complex.imCLM.hasFDerivAt (x := a))
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp
  ring

private lemma contDiff_norm_sq_complex : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := by
  have hfun : (fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 := by
    ext z
    exact norm_sq_eq_re_sq_add_im_sq z
  rw [hfun]
  exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

private def coordCLM (k : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
  ContinuousLinearMap.proj (R := ℝ) k

private lemma hasFDerivAt_coord_norm_sq (k : Fin 3) (z : Fin 3 → ℂ) :
    HasFDerivAt (fun w : Fin 3 → ℂ => ‖w k‖ ^ 2)
      (((2 * (z k).re) • Complex.reCLM + (2 * (z k).im) • Complex.imCLM).comp (coordCLM k)) z := by
  simpa [Function.comp_def, coordCLM] using
    (hasFDerivAt_norm_sq_complex (z k)).comp z (coordCLM k).hasFDerivAt

private def coordAffineCLM {i : Fin 3} (k : {j : Fin 3 // j ≠ i}) : Affine i →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) k).comp
    ((WithLp.linearEquiv 2 ℝ ({j : Fin 3 // j ≠ i} → ℂ)).toContinuousLinearEquiv.toContinuousLinearMap)

private lemma coordAffineCLM_apply {i : Fin 3} (k : {j : Fin 3 // j ≠ i}) (x : Affine i) :
    coordAffineCLM k x = x.ofLp k := rfl

private def dι (i : Fin 3) : Affine i →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun j =>
    if h : j = i then 0 else coordAffineCLM ⟨j, h⟩

private def ι (i : Fin 3) (x : Affine i) : Fin 3 → ℂ :=
  fun j => if h : j = i then 1 else x.ofLp ⟨j, h⟩

private lemma ι_eq_single_add_dι (i : Fin 3) (x : Affine i) :
    ι i x = Pi.single i (1 : ℂ) + dι i x := by
  ext j
  by_cases h : j = i
  · subst h
    simp [ι, dι]
  · simp [ι, dι, coordAffineCLM, h]

private lemma contDiff_ι (i : Fin 3) : ContDiff ℝ ∞ (ι i) := by
  have h : ι i = fun x => Pi.single i (1 : ℂ) + dι i x := funext (ι_eq_single_add_dι i)
  rw [h]
  exact contDiff_const.add (dι i).contDiff

private lemma hasFDerivAt_ι (i : Fin 3) (x : Affine i) : HasFDerivAt (ι i) (dι i) x := by
  have h : ι i = fun y => Pi.single i (1 : ℂ) + dι i y := funext (ι_eq_single_add_dι i)
  rw [h]
  exact (dι i).hasFDerivAt.const_add _

private lemma ι_apply_self (i : Fin 3) (x : Affine i) : ι i x i = 1 := by
  simp [ι]

private lemma ι_ne_zero (i : Fin 3) (x : Affine i) : ι i x ≠ 0 := by
  intro h
  have h1 := congrFun h i
  simp [ι] at h1

private lemma affinePoint_eq_mk_ι (i : Fin 3) (x : Affine i) :
    affinePoint i x = Projectivization.mk ℂ (ι i x) (ι_ne_zero i x) := rfl

private lemma affinePoint_zero_inj {i j : Fin 3} (h : affinePoint i 0 = affinePoint j 0) : i = j := by
  rw [affinePoint_eq_mk_ι, affinePoint_eq_mk_ι, Projectivization.mk_eq_mk_iff'] at h
  rcases h with ⟨a, ha⟩
  have hi := congrFun ha i
  simp [ι] at hi
  by_contra hne
  simp [hne] at hi

private lemma affinePoint_eq_zero_imp {i j : Fin 3} {y : Affine j}
    (h : affinePoint j y = affinePoint i 0) : j = i := by
  rw [affinePoint_eq_mk_ι, affinePoint_eq_mk_ι, Projectivization.mk_eq_mk_iff'] at h
  rcases h with ⟨a, ha⟩
  have hj := congrFun ha j
  have hj1 : ι j y j = 1 := ι_apply_self j y
  rw [hj1] at hj
  by_contra hne
  have h0 : ι i 0 j = 0 := by simp [ι, hne]
  simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero] at hj
  norm_num at hj

private lemma affinePoint_same_eq_zero {i : Fin 3} {y : Affine i}
    (h : affinePoint i y = affinePoint i 0) : y = 0 := by
  rw [affinePoint_eq_mk_ι, affinePoint_eq_mk_ι, Projectivization.mk_eq_mk_iff'] at h
  rcases h with ⟨a, ha⟩
  ext ⟨k, hk⟩
  have hk' := congrFun ha k
  simp [ι, hk] at hk'
  exact hk'.symm

/-! Section 2: The counterexample function `fCounter : CP 2 → ℝ` -/

private def R (z : Fin 3 → ℂ) : ℝ :=
  ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2

private def Afun (z : Fin 3 → ℂ) : ℝ :=
  ‖z 0‖ ^ 2 - ‖z 1‖ ^ 2

private def Bfun (z : Fin 3 → ℂ) : ℝ :=
  ((starRingEnd ℂ (z 2)) ^ 2 * z 0 * z 1).re / 2

private def fLift (z : Fin 3 → ℂ) : ℝ :=
  Afun z / R z + Bfun z / (R z) ^ 2

private lemma R_pos {z : Fin 3 → ℂ} (hz : z ≠ 0) : 0 < R z := by
  have hex : ∃ k : Fin 3, z k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz (funext hall)
  rcases hex with ⟨k, hk⟩
  have hpos : 0 < ‖z k‖ ^ 2 := by positivity
  fin_cases k <;> dsimp [R] <;> positivity

private lemma sq_norm_le_R (z : Fin 3 → ℂ) (i : Fin 3) : ‖z i‖ ^ 2 ≤ R z := by
  fin_cases i <;> dsimp [R] <;>
    linarith [sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖, sq_nonneg ‖z 2‖]

private lemma R_ι_ge_one (i : Fin 3) (x : Affine i) : 1 ≤ R (ι i x) := by
  simpa [ι_apply_self] using sq_norm_le_R (ι i x) i

private lemma R_ι_pos (i : Fin 3) (x : Affine i) : 0 < R (ι i x) :=
  lt_of_lt_of_le zero_lt_one (R_ι_ge_one i x)

private lemma R_smul (t : ℂ) (z : Fin 3 → ℂ) : R (t • z) = ‖t‖ ^ 2 * R z := by
  simp [R, mul_pow]
  ring

private lemma Afun_smul (t : ℂ) (z : Fin 3 → ℂ) : Afun (t • z) = ‖t‖ ^ 2 * Afun z := by
  simp [Afun, mul_pow]
  ring

private lemma Bfun_smul (t : ℂ) (z : Fin 3 → ℂ) : Bfun (t • z) = ‖t‖ ^ 4 * Bfun z := by
  dsimp [Bfun]
  have hct : starRingEnd ℂ t * t = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    push_cast
    rfl
  have hct2 : (starRingEnd ℂ t) ^ 2 * t ^ 2 = ((‖t‖ ^ 4 : ℝ) : ℂ) := by
    calc (starRingEnd ℂ t) ^ 2 * t ^ 2 = (starRingEnd ℂ t * t) ^ 2 := by ring
      _ = (((‖t‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by rw [hct]
      _ = ((‖t‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
  have h1 : (starRingEnd ℂ (t * z 2)) ^ 2 * (t * z 0) * (t * z 1) =
      ((‖t‖ ^ 4 : ℝ) : ℂ) * ((starRingEnd ℂ (z 2)) ^ 2 * z 0 * z 1) := by
    calc (starRingEnd ℂ (t * z 2)) ^ 2 * (t * z 0) * (t * z 1)
        = ((starRingEnd ℂ t) ^ 2 * t ^ 2) * ((starRingEnd ℂ (z 2)) ^ 2 * z 0 * z 1) := by
          simp [map_mul]; ring
      _ = ((‖t‖ ^ 4 : ℝ) : ℂ) * ((starRingEnd ℂ (z 2)) ^ 2 * z 0 * z 1) := by rw [hct2]
  change ((starRingEnd ℂ (t * z 2)) ^ 2 * (t * z 0) * (t * z 1)).re / 2 = _
  rw [h1, Complex.re_ofReal_mul]
  ring

private lemma fLift_smul {t : ℂ} (ht : t ≠ 0) {z : Fin 3 → ℂ} (hz : z ≠ 0) :
    fLift (t • z) = fLift z := by
  dsimp [fLift]
  rw [Afun_smul, Bfun_smul, R_smul]
  have hR : R z ≠ 0 := (R_pos hz).ne'
  have ht' : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
  field_simp

private noncomputable def fCounter : CP 2 → ℝ :=
  Projectivization.lift (fun z => fLift z.1) (by
    rintro ⟨z, hz⟩ w t htw
    have ht : t ≠ 0 := by
      rintro rfl
      simp at htw
      exact hz htw
    have hw : w.1 ≠ 0 := w.2
    simpa [← htw] using fLift_smul ht hw)

private lemma fCounter_affine (i : Fin 3) (x : Affine i) :
    fCounter (affinePoint i x) = fLift (ι i x) := rfl

private lemma contDiff_fCounter_affine (i : Fin 3) :
    ContDiff ℝ ∞ (fCounter ∘ affinePoint i) := by
  have hfun : fCounter ∘ affinePoint i = fun x => fLift (ι i x) := funext (fCounter_affine i)
  rw [hfun]
  have hι := contDiff_ι i
  have hcoord : ∀ k : Fin 3, ContDiff ℝ ∞ (fun x : Affine i => ι i x k) :=
    fun k => (coordCLM k).contDiff.comp hι
  have hsq : ∀ k : Fin 3, ContDiff ℝ ∞ (fun x : Affine i => ‖ι i x k‖ ^ 2) :=
    fun k => contDiff_norm_sq_complex.comp (hcoord k)
  have hR : ContDiff ℝ ∞ (fun x : Affine i => R (ι i x)) :=
    ((hsq 0).add (hsq 1)).add (hsq 2)
  have hA : ContDiff ℝ ∞ (fun x : Affine i => Afun (ι i x)) :=
    (hsq 0).sub (hsq 1)
  have hconj2 : ContDiff ℝ ∞ (fun x : Affine i => starRingEnd ℂ (ι i x 2)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hcoord 2)
  have hB : ContDiff ℝ ∞ (fun x : Affine i => Bfun (ι i x)) :=
    (Complex.reCLM.contDiff.comp (((hconj2.pow 2).mul (hcoord 0)).mul (hcoord 1))).div_const 2
  have hRne : ∀ x : Affine i, R (ι i x) ≠ 0 := fun x => (R_ι_pos i x).ne'
  exact (hA.div hR hRne).add (hB.div (hR.pow 2) (fun x => pow_ne_zero 2 (hRne x)))

/-! Section 3: First derivative of `fLift` and exact critical points of `fCounter` -/

private def g0 (z : Fin 3 → ℂ) : ℂ :=
  ((R z) ^ 2 - (R z * Afun z + 2 * Bfun z)) • z 0 +
    (R z / 4) • ((z 2) ^ 2 * starRingEnd ℂ (z 1))

private def g1 (z : Fin 3 → ℂ) : ℂ :=
  (-(R z) ^ 2 - (R z * Afun z + 2 * Bfun z)) • z 1 +
    (R z / 4) • ((z 2) ^ 2 * starRingEnd ℂ (z 0))

private def g2 (z : Fin 3 → ℂ) : ℂ :=
  (-(R z * Afun z + 2 * Bfun z)) • z 2 +
    (R z / 2) • (starRingEnd ℂ (z 2) * z 0 * z 1)

private def realInnerCLM (a : ℂ) : ℂ →L[ℝ] ℝ :=
  a.re • Complex.reCLM + a.im • Complex.imCLM

private lemma realInnerCLM_apply (a b : ℂ) :
    realInnerCLM a b = (starRingEnd ℂ a * b).re := by
  simp [realInnerCLM, Complex.reCLM_apply, Complex.imCLM_apply]

private def dfLiftCLM (z : Fin 3 → ℂ) : (Fin 3 → ℂ) →L[ℝ] ℝ :=
  (2 / (R z) ^ 3) •
    ((realInnerCLM (g0 z)).comp (coordCLM 0) +
      (realInnerCLM (g1 z)).comp (coordCLM 1) +
      (realInnerCLM (g2 z)).comp (coordCLM 2))

private lemma hasFDerivAt_fLift {z : Fin 3 → ℂ} (hz : z ≠ 0) :
    HasFDerivAt fLift (dfLiftCLM z) z := by
  have hRpos : 0 < R z := R_pos hz
  have hRne : R z ≠ 0 := hRpos.ne'
  have h0 := hasFDerivAt_coord_norm_sq 0 z
  have h1 := hasFDerivAt_coord_norm_sq 1 z
  have h2 := hasFDerivAt_coord_norm_sq 2 z
  have hR : HasFDerivAt R _ z := (h0.add h1).add h2
  have hA : HasFDerivAt Afun _ z := h0.sub h1
  have hc0 : HasFDerivAt (fun w : Fin 3 → ℂ => w 0) (coordCLM 0) z := (coordCLM 0).hasFDerivAt
  have hc1 : HasFDerivAt (fun w : Fin 3 → ℂ => w 1) (coordCLM 1) z := (coordCLM 1).hasFDerivAt
  have hc2conj : HasFDerivAt (fun w : Fin 3 → ℂ => starRingEnd ℂ (w 2))
      (Complex.conjCLE.toContinuousLinearMap.comp (coordCLM 2)) z :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (coordCLM 2).hasFDerivAt
  have hB0 := (Complex.reCLM.hasFDerivAt.comp z (((hc2conj.pow 2).mul hc0).mul hc1)).mul_const (1 / 2 : ℝ)
  have hB : HasFDerivAt Bfun _ z := hB0.congr_of_eventuallyEq (Eventually.of_forall fun w => by
    simp [Bfun, div_eq_mul_inv])
  have hRinv := (hasDerivAt_inv hRne).comp_hasFDerivAt z hR
  have hR2inv := (hasDerivAt_inv (pow_ne_zero 2 hRne)).comp_hasFDerivAt z (hR.pow 2)
  have htot := (hA.mul hRinv).add (hB.mul hR2inv)
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun w => by
    simp [fLift, div_eq_mul_inv])).congr_fderiv ?_
  have hsmul_re : ∀ (r : ℝ) (a b : ℂ),
      (starRingEnd ℂ (r • a) * b).re = r * (starRingEnd ℂ a * b).re := by
    intro r a b
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul]
  have hinner_add : ∀ (a b c : ℂ),
      (starRingEnd ℂ (a + b) * c).re = (starRingEnd ℂ a * c).re + (starRingEnd ℂ b * c).re := by
    intro a b c
    rw [map_add, add_mul, Complex.add_re]
  ext v
  have hg0v : realInnerCLM (g0 z) (v 0) =
      ((R z) ^ 2 - (R z * Afun z + 2 * Bfun z)) * (starRingEnd ℂ (z 0) * v 0).re +
        (R z / 4) * (starRingEnd ℂ ((z 2) ^ 2 * starRingEnd ℂ (z 1)) * v 0).re := by
    rw [realInnerCLM_apply, g0, hinner_add, hsmul_re, hsmul_re]
  have hg1v : realInnerCLM (g1 z) (v 1) =
      (-(R z) ^ 2 - (R z * Afun z + 2 * Bfun z)) * (starRingEnd ℂ (z 1) * v 1).re +
        (R z / 4) * (starRingEnd ℂ ((z 2) ^ 2 * starRingEnd ℂ (z 0)) * v 1).re := by
    rw [realInnerCLM_apply, g1, hinner_add, hsmul_re, hsmul_re]
  have hg2v : realInnerCLM (g2 z) (v 2) =
      (-(R z * Afun z + 2 * Bfun z)) * (starRingEnd ℂ (z 2) * v 2).re +
        (R z / 2) * (starRingEnd ℂ (starRingEnd ℂ (z 2) * z 0 * z 1) * v 2).re := by
    rw [realInnerCLM_apply, g2, hinner_add, hsmul_re, hsmul_re]
  have hL : dfLiftCLM z v =
      (2 / (R z) ^ 3) *
        (realInnerCLM (g0 z) (v 0) + realInnerCLM (g1 z) (v 1) + realInnerCLM (g2 z) (v 2)) := by
    simp [dfLiftCLM, coordCLM]
    ring
  change _ = dfLiftCLM z v
  rw [hL, hg0v, hg1v, hg2v]
  simp [coordCLM]
  field_simp [hRne]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, sq]
  ring

private lemma dfLiftCLM_smul_self {z : Fin 3 → ℂ} (hz : z ≠ 0) (α : ℂ) :
    dfLiftCLM z (α • z) = 0 := by
  let γ : ℝ → Fin 3 → ℂ := fun t => ((1 : ℂ) + (t : ℂ) * α) • z
  have hγ : HasDerivAt γ (α • z) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) + (t : ℂ) * α) α 0 := by
      have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      simpa using (ht.mul_const α).const_add 1
    simpa [γ] using h1.smul_const z
  have hcomp : HasDerivAt (fLift ∘ γ) (dfLiftCLM z (α • z)) 0 := by
    have h0 : γ 0 = z := by simp [γ]
    have hf0 : HasFDerivAt fLift (dfLiftCLM (γ 0)) (γ 0) :=
      hasFDerivAt_fLift (by simpa [h0] using hz)
    simpa [h0] using hf0.comp_hasDerivAt 0 hγ
  have hev : (fLift ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ => fLift z := by
    have hcont : Continuous (fun t : ℝ => (1 : ℂ) + (t : ℂ) * α) := by fun_prop
    have hne : (1 : ℂ) + ((0 : ℝ) : ℂ) * α ≠ 0 := by simp
    filter_upwards [hcont.continuousAt.eventually_ne hne] with t ht
    exact fLift_smul ht hz
  have hconst : HasDerivAt (fLift ∘ γ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (fLift z)).congr_of_eventuallyEq hev
  exact hcomp.unique hconst

private lemma hasFDerivAt_fCounter_affine (i : Fin 3) (x : Affine i) :
    HasFDerivAt (fCounter ∘ affinePoint i) ((dfLiftCLM (ι i x)).comp (dι i)) x := by
  have hfun : fCounter ∘ affinePoint i = fLift ∘ ι i := funext (fCounter_affine i)
  rw [hfun]
  exact (hasFDerivAt_fLift (ι_ne_zero i x)).comp x (hasFDerivAt_ι i x)

private lemma fderiv_fCounter_affine_eq_zero_iff_g_zero (i : Fin 3) (x : Affine i) :
    fderiv ℝ (fCounter ∘ affinePoint i) x = 0 ↔
      g0 (ι i x) = 0 ∧ g1 (ι i x) = 0 ∧ g2 (ι i x) = 0 := by
  rw [(hasFDerivAt_fCounter_affine i x).fderiv]
  set z := ι i x
  have hz : z ≠ 0 := ι_ne_zero i x
  have hRpos : 0 < R z := R_pos hz
  constructor
  · intro hcomp
    have hvanish_i : ∀ w : Fin 3 → ℂ, w i = 0 → dfLiftCLM z w = 0 := by
      intro w hwi
      let v : Affine i := WithLp.toLp 2 (fun k => w k.1)
      have hv : dι i v = w := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp [dι, hwi]
        · simp [dι, coordAffineCLM, v, hj]
      have := congrArg (fun L => L v) hcomp
      simpa [hv] using this
    have hall : ∀ w : Fin 3 → ℂ, dfLiftCLM z w = 0 := by
      intro w
      have hdecomp : w = w i • z + (w - w i • z) := by abel
      rw [hdecomp, map_add, dfLiftCLM_smul_self hz (w i), zero_add]
      apply hvanish_i
      simp [z, ι]
    have hzero_k : ∀ k : Fin 3, ∀ a : ℂ,
        (∀ w : Fin 3 → ℂ, (2 / (R z) ^ 3) * (starRingEnd ℂ a * w k).re = 0) → a = 0 := by
      intro k a ha
      have h1 := ha (Pi.single k a)
      simp only [Pi.single_eq_same] at h1
      have hpos2 : (2 / (R z) ^ 3) ≠ 0 := by positivity
      have hre : (starRingEnd ℂ a * a).re = 0 := (mul_eq_zero.mp h1).resolve_left hpos2
      have hsq : ‖a‖ ^ 2 = 0 := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at hre
        exact hre
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    refine ⟨?_, ?_, ?_⟩
    · apply hzero_k 0
      intro w
      have h1 := hall (Pi.single 0 (w 0))
      simpa [dfLiftCLM, realInnerCLM_apply, coordCLM] using h1
    · apply hzero_k 1
      intro w
      have h1 := hall (Pi.single 1 (w 1))
      simpa [dfLiftCLM, realInnerCLM_apply, coordCLM] using h1
    · apply hzero_k 2
      intro w
      have h1 := hall (Pi.single 2 (w 2))
      simpa [dfLiftCLM, realInnerCLM_apply, coordCLM] using h1
  · rintro ⟨h0, h1, h2⟩
    ext v
    simp [dfLiftCLM, realInnerCLM_apply, h0, h1, h2]

private lemma g_zero_implies_axis {z : Fin 3 → ℂ} (hz : z ≠ 0)
    (h0 : g0 z = 0) (h1 : g1 z = 0) (h2 : g2 z = 0) :
    (z 1 = 0 ∧ z 2 = 0) ∨ (z 0 = 0 ∧ z 2 = 0) ∨ (z 0 = 0 ∧ z 1 = 0) := by
  have hRpos : 0 < R z := R_pos hz
  set r := R z
  set M := r * Afun z + 2 * Bfun z
  set μ := M / r ^ 2
  have hM : M = μ * r ^ 2 := by
    dsimp [μ]
    field_simp [hRpos.ne']
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hRpos.ne'
  have heq0 : (((1 - μ) * r : ℝ) : ℂ) * z 0 = -((1 / 4 : ℝ) : ℂ) * (z 2) ^ 2 * starRingEnd ℂ (z 1) := by
    have h0' : (((r ^ 2 - M : ℝ) : ℂ) * z 0) = -(((r / 4 : ℝ) : ℂ) * ((z 2) ^ 2 * starRingEnd ℂ (z 1))) := by
      have := eq_neg_of_add_eq_zero_left h0
      simpa [g0, Complex.real_smul, r, M] using this
    apply mul_left_cancel₀ hrC
    have hsub : (r : ℂ) * (((1 - μ) * r : ℝ) : ℂ) = ((r ^ 2 - M : ℝ) : ℂ) := by
      rw [hM]; push_cast; ring
    calc (r : ℂ) * ((((1 - μ) * r : ℝ) : ℂ) * z 0)
        = ((r ^ 2 - M : ℝ) : ℂ) * z 0 := by rw [← mul_assoc, hsub]
      _ = -(((r / 4 : ℝ) : ℂ) * ((z 2) ^ 2 * starRingEnd ℂ (z 1))) := h0'
      _ = (r : ℂ) * (-((1 / 4 : ℝ) : ℂ) * (z 2) ^ 2 * starRingEnd ℂ (z 1)) := by push_cast; ring
  have heq1 : (((1 + μ) * r : ℝ) : ℂ) * z 1 = ((1 / 4 : ℝ) : ℂ) * (z 2) ^ 2 * starRingEnd ℂ (z 0) := by
    have h1' : (((-r ^ 2 - M : ℝ) : ℂ) * z 1) = -(((r / 4 : ℝ) : ℂ) * ((z 2) ^ 2 * starRingEnd ℂ (z 0))) := by
      have := eq_neg_of_add_eq_zero_left h1
      simpa [g1, Complex.real_smul, r, M] using this
    apply mul_left_cancel₀ hrC
    have hsub : (r : ℂ) * (((1 + μ) * r : ℝ) : ℂ) = -((-r ^ 2 - M : ℝ) : ℂ) := by
      rw [hM]; push_cast; ring
    calc (r : ℂ) * ((((1 + μ) * r : ℝ) : ℂ) * z 1)
        = -(((-r ^ 2 - M : ℝ) : ℂ) * z 1) := by rw [← mul_assoc, hsub]; ring
      _ = ((r / 4 : ℝ) : ℂ) * ((z 2) ^ 2 * starRingEnd ℂ (z 0)) := by rw [h1']; ring
      _ = (r : ℂ) * (((1 / 4 : ℝ) : ℂ) * (z 2) ^ 2 * starRingEnd ℂ (z 0)) := by push_cast; ring
  have heq2 : ((μ * r : ℝ) : ℂ) * z 2 = ((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ (z 2) * z 0 * z 1 := by
    have h2' : (((-M : ℝ) : ℂ) * z 2) = -(((r / 2 : ℝ) : ℂ) * (starRingEnd ℂ (z 2) * z 0 * z 1)) := by
      have := eq_neg_of_add_eq_zero_left h2
      simpa [g2, Complex.real_smul, r, M] using this
    apply mul_left_cancel₀ hrC
    have hsub : (r : ℂ) * ((μ * r : ℝ) : ℂ) = -((-M : ℝ) : ℂ) := by
      rw [hM]; push_cast; ring
    calc (r : ℂ) * (((μ * r : ℝ) : ℂ) * z 2)
        = -(((-M : ℝ) : ℂ) * z 2) := by rw [← mul_assoc, hsub]; ring
      _ = ((r / 2 : ℝ) : ℂ) * (starRingEnd ℂ (z 2) * z 0 * z 1) := by rw [h2']; ring
      _ = (r : ℂ) * (((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ (z 2) * z 0 * z 1) := by push_cast; ring
  by_cases hz2 : z 2 = 0
  · simp [hz2] at heq0 heq1
    rcases heq0 with hmu0 | hz0
    · have hmu1 : 1 - μ = 0 := by
        rcases hmu0 with hmu0 | hr0
        · exact_mod_cast hmu0
        · exact absurd hr0 hRpos.ne'
      have h1C : ¬ (1 + (μ : ℂ) = 0 ∨ r = 0) := by
        rintro (h | h)
        · have h' : 1 + μ = 0 := by exact_mod_cast h
          linarith
        · exact hRpos.ne' h
      exact Or.inl ⟨heq1.resolve_left h1C, hz2⟩
    · exact Or.inr (Or.inl ⟨hz0, hz2⟩)
  · have hn2 : 0 < ‖z 2‖ := norm_pos_iff.2 hz2
    have hn2eq := congrArg norm heq2
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj] at hn2eq
    have hμr : |μ| * r = (1 / 2) * ‖z 0‖ * ‖z 1‖ := by
      have h1' : |μ| * r * ‖z 2‖ = (1 / 2) * ‖z 2‖ * ‖z 0‖ * ‖z 1‖ := by
        rw [abs_of_pos hRpos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hn2eq
        exact hn2eq
      have h2' : |μ| * r * ‖z 2‖ = ((1 / 2) * ‖z 0‖ * ‖z 1‖) * ‖z 2‖ := by linarith
      exact mul_right_cancel₀ hn2.ne' h2'
    have hprod_le : 2 * ‖z 0‖ * ‖z 1‖ ≤ r := by
      dsimp [r, R]
      nlinarith only [sq_nonneg (‖z 0‖ - ‖z 1‖), sq_nonneg ‖z 2‖]
    have habsμ : |μ| ≤ 1 / 4 := by
      have h1' : |μ| * r ≤ (1 / 4) * r := by linarith
      exact le_of_mul_le_mul_right h1' hRpos
    have hμlo : -(1 / 4 : ℝ) ≤ μ := (abs_le.mp habsμ).1
    have hμhi : μ ≤ 1 / 4 := (abs_le.mp habsμ).2
    have h1m_pos : 0 < 1 - μ := by linarith
    have h1p_pos : 0 < 1 + μ := by linarith
    have hn0eq := congrArg norm heq0
    have hn1eq := congrArg norm heq1
    simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      RCLike.norm_conj] at hn0eq hn1eq
    have ha0 : (1 - μ) * r * ‖z 0‖ = (1 / 4) * ‖z 2‖ ^ 2 * ‖z 1‖ := by
      rw [abs_of_pos h1m_pos, abs_of_pos hRpos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hn0eq
      exact hn0eq
    have ha1 : (1 + μ) * r * ‖z 1‖ = (1 / 4) * ‖z 2‖ ^ 2 * ‖z 0‖ := by
      rw [abs_of_pos h1p_pos, abs_of_pos hRpos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at hn1eq
      exact hn1eq
    have hmul : (1 - μ ^ 2) * r ^ 2 * (‖z 0‖ * ‖z 1‖) = (1 / 16) * ‖z 2‖ ^ 4 * (‖z 0‖ * ‖z 1‖) := by
      calc (1 - μ ^ 2) * r ^ 2 * (‖z 0‖ * ‖z 1‖)
          = ((1 - μ) * r * ‖z 0‖) * ((1 + μ) * r * ‖z 1‖) := by ring
        _ = ((1 / 4) * ‖z 2‖ ^ 2 * ‖z 1‖) * ((1 / 4) * ‖z 2‖ ^ 2 * ‖z 0‖) := by rw [ha0, ha1]
        _ = (1 / 16) * ‖z 2‖ ^ 4 * (‖z 0‖ * ‖z 1‖) := by ring
    have hz2_le : ‖z 2‖ ^ 2 ≤ r := by
      dsimp [r, R]
      nlinarith only [sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖]
    have hstrict : (1 / 16) * ‖z 2‖ ^ 4 < (1 - μ ^ 2) * r ^ 2 := by
      have h1' : ‖z 2‖ ^ 4 ≤ r ^ 2 := by nlinarith only [hz2_le, sq_nonneg ‖z 2‖]
      have h2' : μ ^ 2 ≤ 1 / 16 := by nlinarith only [hμlo, hμhi]
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hRpos
      nlinarith only [h1', h2', hr2]
    have hprod0 : ‖z 0‖ * ‖z 1‖ = 0 := by
      have hsub : ((1 - μ ^ 2) * r ^ 2 - (1 / 16) * ‖z 2‖ ^ 4) * (‖z 0‖ * ‖z 1‖) = 0 := by
        linear_combination hmul
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hstrict.ne')
    rcases mul_eq_zero.mp hprod0 with h0n | h1n
    · have hz0 : z 0 = 0 := norm_eq_zero.mp h0n
      rw [h0n, mul_zero] at ha1
      have h1n' : ‖z 1‖ = 0 := (mul_eq_zero.mp ha1).resolve_left (mul_pos h1p_pos hRpos).ne'
      exact Or.inr (Or.inr ⟨hz0, norm_eq_zero.mp h1n'⟩)
    · have hz1 : z 1 = 0 := norm_eq_zero.mp h1n
      rw [h1n, mul_zero] at ha0
      have h0n' : ‖z 0‖ = 0 := (mul_eq_zero.mp ha0).resolve_left (mul_pos h1m_pos hRpos).ne'
      exact Or.inr (Or.inr ⟨norm_eq_zero.mp h0n', hz1⟩)

private lemma fderiv_fCounter_affine_eq_zero_iff (i : Fin 3) (x : Affine i) :
    fderiv ℝ (fCounter ∘ affinePoint i) x = 0 ↔ x = 0 := by
  rw [fderiv_fCounter_affine_eq_zero_iff_g_zero]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have hax := g_zero_implies_axis (ι_ne_zero i x) h0 h1 h2
    ext ⟨k, hk⟩
    fin_cases i
    · rcases hax with ⟨h1', h2'⟩ | ⟨h0', _⟩ | ⟨h0', _⟩
      · fin_cases k
        · exact absurd rfl hk
        · simpa [ι] using h1'
        · simpa [ι] using h2'
      · simp [ι] at h0'
      · simp [ι] at h0'
    · rcases hax with ⟨h1', _⟩ | ⟨h0', h2'⟩ | ⟨_, h1'⟩
      · simp [ι] at h1'
      · fin_cases k
        · simpa [ι] using h0'
        · exact absurd rfl hk
        · simpa [ι] using h2'
      · simp [ι] at h1'
    · rcases hax with ⟨_, h2'⟩ | ⟨_, h2'⟩ | ⟨h0', h1'⟩
      · simp [ι] at h2'
      · simp [ι] at h2'
      · fin_cases k
        · simpa [ι] using h0'
        · simpa [ι] using h1'
        · exact absurd rfl hk
  · rintro rfl
    fin_cases i <;> simp [g0, g1, g2, R, Afun, Bfun, ι]

private lemma criticalPoints_fCounter :
    criticalPoints fCounter = Set.range (fun i : Fin 3 => affinePoint i 0) := by
  ext p
  simp only [criticalPoints, Set.mem_ofPred_eq, Set.mem_range, fderiv_fCounter_affine_eq_zero_iff]
  constructor
  · rintro ⟨i, x, rfl, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, 0, rfl, rfl⟩

private lemma card_criticalPoints_fCounter :
    Nat.card ↥(criticalPoints fCounter) = 3 := by
  rw [criticalPoints_fCounter, Nat.card_range_of_injective (fun _ _ h => affinePoint_zero_inj h),
    Nat.card_fin]

/-! Section 4: Second derivatives at `x = 0` and `IsMorse fCounter` -/

private lemma hasFDerivAt_scalar_smul_vanish {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : E → ℝ} {G : E → F} {G' : E →L[ℝ] F}
    (hc : ContinuousAt c 0) (hG0 : G 0 = 0) (hG : HasFDerivAt G G' 0) :
    HasFDerivAt (fun x => c x • G x) (c 0 • G') 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hG ⊢
  simp only [zero_add, hG0, smul_zero, sub_zero] at hG ⊢
  have h1 : (fun x => (c x - c 0) • G x) =o[𝓝 0] (fun x => x) := by
    have hG_O : G =O[𝓝 0] (fun x => x) :=
      (hG.isBigO.add (G'.isBigO_id (𝓝 0))).congr'
        (Eventually.of_forall fun x => sub_add_cancel (G x) (G' x)) EventuallyEq.rfl
    have hc_o : (fun x => c x - c 0) =o[𝓝 0] (fun _ : E => (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa using hc.tendsto.sub_const (c 0)
    simpa using hc_o.smul_isBigO hG_O
  have h2 : (fun x => c 0 • (G x - G' x)) =o[𝓝 0] (fun x => x) := hG.const_smul_left (c 0)
  exact (h1.add h2).congr' (Eventually.of_forall fun x => by
    simp only [sub_smul, smul_sub]
    abel) EventuallyEq.rfl

private lemma hasFDerivAt_scalar_smul_vanish_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : E → ℝ} {G : E → F} {G' : E →L[ℝ] F} {r : ℝ}
    (hc : ContinuousAt c 0) (hc0 : c 0 = r) (hG0 : G 0 = 0) (hG : HasFDerivAt G G' 0) :
    HasFDerivAt (fun x => c x • G x) (r • G') 0 := by
  rw [← hc0]
  exact hasFDerivAt_scalar_smul_vanish hc hG0 hG

private lemma hasFDerivAt_mul_vanish_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℂ} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    {a' b' : E →L[ℝ] ℂ} (ha : HasFDerivAt a a' 0) (hb : HasFDerivAt b b' 0) :
    HasFDerivAt (fun x => a x * b x) (0 : E →L[ℝ] ℂ) 0 := by
  refine (ha.mul hb).congr_fderiv ?_
  ext v
  simp [ha0, hb0]

private def realInnerDualCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) : ℂ →L[ℝ] (E →L[ℝ] ℝ) :=
  (Complex.reCLM.smulRight (Complex.reCLM.comp L)) +
    (Complex.imCLM.smulRight (Complex.imCLM.comp L))

private lemma realInnerDualCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (a : ℂ) :
    realInnerDualCLM L a = (realInnerCLM a).comp L := by
  ext v
  simp [realInnerDualCLM, realInnerCLM, Complex.reCLM_apply, Complex.imCLM_apply]

private lemma cont_R_ι (i : Fin 3) : Continuous (fun x : Affine i => R (ι i x)) := by
  have hι := (contDiff_ι i).continuous
  unfold R
  fun_prop

private lemma cont_M_ι (i : Fin 3) :
    Continuous (fun x : Affine i => R (ι i x) * Afun (ι i x) + 2 * Bfun (ι i x)) := by
  have hι := (contDiff_ι i).continuous
  unfold R Afun Bfun
  fun_prop

private lemma isMorse_chart0 :
    Function.Injective (fun v : Affine (0 : Fin 3) =>
      fderiv ℝ (fderiv ℝ (fCounter ∘ affinePoint 0)) 0 v) := by
  have hfderiv : fderiv ℝ (fCounter ∘ affinePoint 0) = fun y => (dfLiftCLM (ι 0 y)).comp (dι 0) :=
    funext (fun y => (hasFDerivAt_fCounter_affine 0 y).fderiv)
  rw [hfderiv]
  have hRcont : ContinuousAt (fun y : Affine (0 : Fin 3) => R (ι 0 y)) 0 :=
    (cont_R_ι 0).continuousAt
  have hMcont : ContinuousAt (fun y : Affine (0 : Fin 3) =>
      R (ι 0 y) * Afun (ι 0 y) + 2 * Bfun (ι 0 y)) 0 :=
    (cont_M_ι 0).continuousAt
  have hscale_cont : ContinuousAt (fun y : Affine (0 : Fin 3) => 2 / (R (ι 0 y)) ^ 3) 0 :=
    continuousAt_const.div (hRcont.pow 3) (pow_ne_zero 3 (R_ι_pos 0 0).ne')
  let c1 : Affine (0 : Fin 3) →L[ℝ] ℂ := coordAffineCLM ⟨1, by decide⟩
  let c2 : Affine (0 : Fin 3) →L[ℝ] ℂ := coordAffineCLM ⟨2, by decide⟩
  have hfun : (fun y : Affine (0 : Fin 3) => (dfLiftCLM (ι 0 y)).comp (dι 0)) =
      fun y => (2 / (R (ι 0 y)) ^ 3) •
        (realInnerDualCLM c1 (g1 (ι 0 y)) + realInnerDualCLM c2 (g2 (ι 0 y))) := by
    ext y v
    simp [dfLiftCLM, realInnerDualCLM_apply, coordCLM, dι, c1, c2]
  rw [hfun]
  have hg1 : HasFDerivAt (fun y : Affine (0 : Fin 3) => g1 (ι 0 y)) ((-2 : ℝ) • c1) 0 := by
    have hterm1 : HasFDerivAt
        (fun y : Affine (0 : Fin 3) =>
          (-(R (ι 0 y)) ^ 2 - (R (ι 0 y) * Afun (ι 0 y) + 2 * Bfun (ι 0 y))) • c1 y)
        ((-2 : ℝ) • c1) 0 :=
      hasFDerivAt_scalar_smul_vanish_eq
        ((hRcont.pow 2).neg.sub hMcont) (by simp [R, Afun, Bfun, ι]; norm_num)
        (by simp [c1, coordAffineCLM_apply]) c1.hasFDerivAt
    have hterm2 : HasFDerivAt
        (fun y : Affine (0 : Fin 3) => (R (ι 0 y) / 4) • (c2 y * c2 y))
        (0 : Affine (0 : Fin 3) →L[ℝ] ℂ) 0 := by
      have hsq : HasFDerivAt (fun y : Affine (0 : Fin 3) => c2 y * c2 y) 0 0 :=
        hasFDerivAt_mul_vanish_zero (by simp [c2, coordAffineCLM_apply])
          (by simp [c2, coordAffineCLM_apply]) c2.hasFDerivAt c2.hasFDerivAt
      exact (hasFDerivAt_scalar_smul_vanish (hRcont.div_const 4)
        (by simp [c2, coordAffineCLM_apply]) hsq).congr_fderiv (by simp)
    refine (hterm1.add hterm2).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      |>.congr_fderiv (by simp)
    simp [g1, ι, c1, c2, coordAffineCLM_apply, sq]
  have hg2 : HasFDerivAt (fun y : Affine (0 : Fin 3) => g2 (ι 0 y)) ((-1 : ℝ) • c2) 0 := by
    have hterm1 : HasFDerivAt
        (fun y : Affine (0 : Fin 3) => (-(R (ι 0 y) * Afun (ι 0 y) + 2 * Bfun (ι 0 y))) • c2 y)
        ((-1 : ℝ) • c2) 0 :=
      hasFDerivAt_scalar_smul_vanish_eq hMcont.neg (by simp [R, Afun, Bfun, ι])
        (by simp [c2, coordAffineCLM_apply]) c2.hasFDerivAt
    have hterm2 : HasFDerivAt
        (fun y : Affine (0 : Fin 3) => (R (ι 0 y) / 2) • (starRingEnd ℂ (c2 y) * c1 y))
        (0 : Affine (0 : Fin 3) →L[ℝ] ℂ) 0 := by
      have hc2conj : HasFDerivAt (fun y : Affine (0 : Fin 3) => starRingEnd ℂ (c2 y))
          (Complex.conjCLE.toContinuousLinearMap.comp c2) 0 :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp 0 c2.hasFDerivAt
      have hprod : HasFDerivAt (fun y : Affine (0 : Fin 3) => starRingEnd ℂ (c2 y) * c1 y) 0 0 :=
        hasFDerivAt_mul_vanish_zero (by simp [c2, coordAffineCLM_apply])
          (by simp [c1, coordAffineCLM_apply]) hc2conj c1.hasFDerivAt
      exact (hasFDerivAt_scalar_smul_vanish (hRcont.div_const 2)
        (by simp [c1, coordAffineCLM_apply]) hprod).congr_fderiv (by simp)
    refine (hterm1.add hterm2).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      |>.congr_fderiv (by simp)
    simp [g2, ι, c1, c2, coordAffineCLM_apply]
  have hG : HasFDerivAt
      (fun y : Affine (0 : Fin 3) => realInnerDualCLM c1 (g1 (ι 0 y)) + realInnerDualCLM c2 (g2 (ι 0 y)))
      ((realInnerDualCLM c1).comp ((-2 : ℝ) • c1) + (realInnerDualCLM c2).comp ((-1 : ℝ) • c2)) 0 :=
    ((realInnerDualCLM c1).hasFDerivAt.comp 0 hg1).add ((realInnerDualCLM c2).hasFDerivAt.comp 0 hg2)
  have hG0 : realInnerDualCLM c1 (g1 (ι 0 0)) + realInnerDualCLM c2 (g2 (ι 0 0)) = 0 := by
    simp [g1, g2, R, Afun, Bfun, ι]
  have htot := hasFDerivAt_scalar_smul_vanish hscale_cont hG0 hG
  rw [htot.fderiv]
  intro u v huv
  dsimp only at huv
  set w := u - v
  have hdiff : ((2 / (R (ι 0 0)) ^ 3) •
      ((realInnerDualCLM c1).comp ((-2 : ℝ) • c1) + (realInnerDualCLM c2).comp ((-1 : ℝ) • c2))) w = 0 := by
    rw [show w = u - v from rfl, map_sub, huv, sub_self]
  have heval := congrArg (fun L => L w) hdiff
  simp [realInnerDualCLM_apply, realInnerCLM_apply, R, ι] at heval
  have hc1z : c1 w = 0 := Complex.ext (by simp; nlinarith only [heval]) (by simp; nlinarith only [heval])
  have hc2z : c2 w = 0 := Complex.ext (by simp; nlinarith only [heval]) (by simp; nlinarith only [heval])
  apply sub_eq_zero.mp
  show w = 0
  ext ⟨k, hk⟩
  fin_cases k
  · exact absurd rfl hk
  · exact hc1z
  · exact hc2z

private lemma isMorse_chart1 :
    Function.Injective (fun v : Affine (1 : Fin 3) =>
      fderiv ℝ (fderiv ℝ (fCounter ∘ affinePoint 1)) 0 v) := by
  have hfderiv : fderiv ℝ (fCounter ∘ affinePoint 1) = fun y => (dfLiftCLM (ι 1 y)).comp (dι 1) :=
    funext (fun y => (hasFDerivAt_fCounter_affine 1 y).fderiv)
  rw [hfderiv]
  have hRcont : ContinuousAt (fun y : Affine (1 : Fin 3) => R (ι 1 y)) 0 :=
    (cont_R_ι 1).continuousAt
  have hMcont : ContinuousAt (fun y : Affine (1 : Fin 3) =>
      R (ι 1 y) * Afun (ι 1 y) + 2 * Bfun (ι 1 y)) 0 :=
    (cont_M_ι 1).continuousAt
  have hscale_cont : ContinuousAt (fun y : Affine (1 : Fin 3) => 2 / (R (ι 1 y)) ^ 3) 0 :=
    continuousAt_const.div (hRcont.pow 3) (pow_ne_zero 3 (R_ι_pos 1 0).ne')
  let c0 : Affine (1 : Fin 3) →L[ℝ] ℂ := coordAffineCLM ⟨0, by decide⟩
  let c2 : Affine (1 : Fin 3) →L[ℝ] ℂ := coordAffineCLM ⟨2, by decide⟩
  have hfun : (fun y : Affine (1 : Fin 3) => (dfLiftCLM (ι 1 y)).comp (dι 1)) =
      fun y => (2 / (R (ι 1 y)) ^ 3) •
        (realInnerDualCLM c0 (g0 (ι 1 y)) + realInnerDualCLM c2 (g2 (ι 1 y))) := by
    ext y v
    simp [dfLiftCLM, realInnerDualCLM_apply, coordCLM, dι, c0, c2]
  rw [hfun]
  have hg0 : HasFDerivAt (fun y : Affine (1 : Fin 3) => g0 (ι 1 y)) ((2 : ℝ) • c0) 0 := by
    have hterm1 : HasFDerivAt
        (fun y : Affine (1 : Fin 3) =>
          ((R (ι 1 y)) ^ 2 - (R (ι 1 y) * Afun (ι 1 y) + 2 * Bfun (ι 1 y))) • c0 y)
        ((2 : ℝ) • c0) 0 :=
      hasFDerivAt_scalar_smul_vanish_eq
        ((hRcont.pow 2).sub hMcont) (by simp [R, Afun, Bfun, ι]; norm_num)
        (by simp [c0, coordAffineCLM_apply]) c0.hasFDerivAt
    have hterm2 : HasFDerivAt
        (fun y : Affine (1 : Fin 3) => (R (ι 1 y) / 4) • (c2 y * c2 y))
        (0 : Affine (1 : Fin 3) →L[ℝ] ℂ) 0 := by
      have hsq : HasFDerivAt (fun y : Affine (1 : Fin 3) => c2 y * c2 y) 0 0 :=
        hasFDerivAt_mul_vanish_zero (by simp [c2, coordAffineCLM_apply])
          (by simp [c2, coordAffineCLM_apply]) c2.hasFDerivAt c2.hasFDerivAt
      exact (hasFDerivAt_scalar_smul_vanish (hRcont.div_const 4)
        (by simp [c2, coordAffineCLM_apply]) hsq).congr_fderiv (by simp)
    refine (hterm1.add hterm2).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      |>.congr_fderiv (by simp)
    simp [g0, ι, c0, c2, coordAffineCLM_apply, sq]
  have hg2 : HasFDerivAt (fun y : Affine (1 : Fin 3) => g2 (ι 1 y)) ((1 : ℝ) • c2) 0 := by
    have hterm1 : HasFDerivAt
        (fun y : Affine (1 : Fin 3) => (-(R (ι 1 y) * Afun (ι 1 y) + 2 * Bfun (ι 1 y))) • c2 y)
        ((1 : ℝ) • c2) 0 :=
      hasFDerivAt_scalar_smul_vanish_eq hMcont.neg (by simp [R, Afun, Bfun, ι])
        (by simp [c2, coordAffineCLM_apply]) c2.hasFDerivAt
    have hterm2 : HasFDerivAt
        (fun y : Affine (1 : Fin 3) => (R (ι 1 y) / 2) • (starRingEnd ℂ (c2 y) * c0 y))
        (0 : Affine (1 : Fin 3) →L[ℝ] ℂ) 0 := by
      have hc2conj : HasFDerivAt (fun y : Affine (1 : Fin 3) => starRingEnd ℂ (c2 y))
          (Complex.conjCLE.toContinuousLinearMap.comp c2) 0 :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp 0 c2.hasFDerivAt
      have hprod : HasFDerivAt (fun y : Affine (1 : Fin 3) => starRingEnd ℂ (c2 y) * c0 y) 0 0 :=
        hasFDerivAt_mul_vanish_zero (by simp [c2, coordAffineCLM_apply])
          (by simp [c0, coordAffineCLM_apply]) hc2conj c0.hasFDerivAt
      exact (hasFDerivAt_scalar_smul_vanish (hRcont.div_const 2)
        (by simp [c0, coordAffineCLM_apply]) hprod).congr_fderiv (by simp)
    refine (hterm1.add hterm2).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      |>.congr_fderiv (by simp)
    simp [g2, ι, c0, c2, coordAffineCLM_apply]
  have hG : HasFDerivAt
      (fun y : Affine (1 : Fin 3) => realInnerDualCLM c0 (g0 (ι 1 y)) + realInnerDualCLM c2 (g2 (ι 1 y)))
      ((realInnerDualCLM c0).comp ((2 : ℝ) • c0) + (realInnerDualCLM c2).comp ((1 : ℝ) • c2)) 0 :=
    ((realInnerDualCLM c0).hasFDerivAt.comp 0 hg0).add ((realInnerDualCLM c2).hasFDerivAt.comp 0 hg2)
  have hG0 : realInnerDualCLM c0 (g0 (ι 1 0)) + realInnerDualCLM c2 (g2 (ι 1 0)) = 0 := by
    simp [g0, g2, R, Afun, Bfun, ι]
  have htot := hasFDerivAt_scalar_smul_vanish hscale_cont hG0 hG
  rw [htot.fderiv]
  intro u v huv
  dsimp only at huv
  set w := u - v
  have hdiff : ((2 / (R (ι 1 0)) ^ 3) •
      ((realInnerDualCLM c0).comp ((2 : ℝ) • c0) + (realInnerDualCLM c2).comp ((1 : ℝ) • c2))) w = 0 := by
    rw [show w = u - v from rfl, map_sub, huv, sub_self]
  have heval := congrArg (fun L => L w) hdiff
  simp [realInnerDualCLM_apply, realInnerCLM_apply, R, ι] at heval
  have hc0z : c0 w = 0 := Complex.ext (by simp; nlinarith only [heval]) (by simp; nlinarith only [heval])
  have hc2z : c2 w = 0 := Complex.ext (by simp; nlinarith only [heval]) (by simp; nlinarith only [heval])
  apply sub_eq_zero.mp
  show w = 0
  ext ⟨k, hk⟩
  fin_cases k
  · exact hc0z
  · exact absurd rfl hk
  · exact hc2z

private lemma isMorse_chart2 :
    Function.Injective (fun v : Affine (2 : Fin 3) =>
      fderiv ℝ (fderiv ℝ (fCounter ∘ affinePoint 2)) 0 v) := by
  have hfderiv : fderiv ℝ (fCounter ∘ affinePoint 2) = fun y => (dfLiftCLM (ι 2 y)).comp (dι 2) :=
    funext (fun y => (hasFDerivAt_fCounter_affine 2 y).fderiv)
  rw [hfderiv]
  have hRcont : ContinuousAt (fun y : Affine (2 : Fin 3) => R (ι 2 y)) 0 :=
    (cont_R_ι 2).continuousAt
  have hMcont : ContinuousAt (fun y : Affine (2 : Fin 3) =>
      R (ι 2 y) * Afun (ι 2 y) + 2 * Bfun (ι 2 y)) 0 :=
    (cont_M_ι 2).continuousAt
  have hscale_cont : ContinuousAt (fun y : Affine (2 : Fin 3) => 2 / (R (ι 2 y)) ^ 3) 0 :=
    continuousAt_const.div (hRcont.pow 3) (pow_ne_zero 3 (R_ι_pos 2 0).ne')
  let c0 : Affine (2 : Fin 3) →L[ℝ] ℂ := coordAffineCLM ⟨0, by decide⟩
  let c1 : Affine (2 : Fin 3) →L[ℝ] ℂ := coordAffineCLM ⟨1, by decide⟩
  let conjC0 : Affine (2 : Fin 3) →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp c0
  let conjC1 : Affine (2 : Fin 3) →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp c1
  have hfun : (fun y : Affine (2 : Fin 3) => (dfLiftCLM (ι 2 y)).comp (dι 2)) =
      fun y => (2 / (R (ι 2 y)) ^ 3) •
        (realInnerDualCLM c0 (g0 (ι 2 y)) + realInnerDualCLM c1 (g1 (ι 2 y))) := by
    ext y v
    simp [dfLiftCLM, realInnerDualCLM_apply, coordCLM, dι, c0, c1]
  rw [hfun]
  let d0 : Affine (2 : Fin 3) →L[ℝ] ℂ := (1 : ℝ) • c0 + (1 / 4 : ℝ) • conjC1
  let d1 : Affine (2 : Fin 3) →L[ℝ] ℂ := (-1 : ℝ) • c1 + (1 / 4 : ℝ) • conjC0
  have hg0 : HasFDerivAt (fun y : Affine (2 : Fin 3) => g0 (ι 2 y)) d0 0 := by
    have hterm1 : HasFDerivAt
        (fun y : Affine (2 : Fin 3) =>
          ((R (ι 2 y)) ^ 2 - (R (ι 2 y) * Afun (ι 2 y) + 2 * Bfun (ι 2 y))) • c0 y)
        ((1 : ℝ) • c0) 0 :=
      hasFDerivAt_scalar_smul_vanish_eq
        ((hRcont.pow 2).sub hMcont) (by simp [R, Afun, Bfun, ι])
        (by simp [c0, coordAffineCLM_apply]) c0.hasFDerivAt
    have hterm2 : HasFDerivAt
        (fun y : Affine (2 : Fin 3) => (R (ι 2 y) / 4) • conjC1 y)
        ((1 / 4 : ℝ) • conjC1) 0 :=
      hasFDerivAt_scalar_smul_vanish_eq
        (hRcont.div_const 4) (by simp [R, ι])
        (by simp [conjC1, c1, coordAffineCLM_apply]) conjC1.hasFDerivAt
    exact (hterm1.add hterm2).congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp [g0, ι, c0, c1, conjC1, coordAffineCLM_apply])
  have hg1 : HasFDerivAt (fun y : Affine (2 : Fin 3) => g1 (ι 2 y)) d1 0 := by
    have hterm1 : HasFDerivAt
        (fun y : Affine (2 : Fin 3) =>
          (-(R (ι 2 y)) ^ 2 - (R (ι 2 y) * Afun (ι 2 y) + 2 * Bfun (ι 2 y))) • c1 y)
        ((-1 : ℝ) • c1) 0 :=
      hasFDerivAt_scalar_smul_vanish_eq
        ((hRcont.pow 2).neg.sub hMcont) (by simp [R, Afun, Bfun, ι])
        (by simp [c1, coordAffineCLM_apply]) c1.hasFDerivAt
    have hterm2 : HasFDerivAt
        (fun y : Affine (2 : Fin 3) => (R (ι 2 y) / 4) • conjC0 y)
        ((1 / 4 : ℝ) • conjC0) 0 :=
      hasFDerivAt_scalar_smul_vanish_eq
        (hRcont.div_const 4) (by simp [R, ι])
        (by simp [conjC0, c0, coordAffineCLM_apply]) conjC0.hasFDerivAt
    exact (hterm1.add hterm2).congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp [g1, ι, c0, c1, conjC0, coordAffineCLM_apply])
  have hG : HasFDerivAt
      (fun y : Affine (2 : Fin 3) => realInnerDualCLM c0 (g0 (ι 2 y)) + realInnerDualCLM c1 (g1 (ι 2 y)))
      ((realInnerDualCLM c0).comp d0 + (realInnerDualCLM c1).comp d1) 0 :=
    ((realInnerDualCLM c0).hasFDerivAt.comp 0 hg0).add ((realInnerDualCLM c1).hasFDerivAt.comp 0 hg1)
  have hG0 : realInnerDualCLM c0 (g0 (ι 2 0)) + realInnerDualCLM c1 (g1 (ι 2 0)) = 0 := by
    simp [g0, g1, R, Afun, Bfun, ι]
  have htot := hasFDerivAt_scalar_smul_vanish hscale_cont hG0 hG
  rw [htot.fderiv]
  intro u v huv
  dsimp only at huv
  set w := u - v
  have hdiff : ((2 / (R (ι 2 0)) ^ 3) •
      ((realInnerDualCLM c0).comp d0 + (realInnerDualCLM c1).comp d1)) w = 0 := by
    rw [show w = u - v from rfl, map_sub, huv, sub_self]
  let test : Affine (2 : Fin 3) := WithLp.toLp 2 (fun k =>
    if k.1 = 0 then d0 w else d1 w)
  have htest0 : c0 test = d0 w := rfl
  have htest1 : c1 test = d1 w := rfl
  have heval := congrArg (fun L => L test) hdiff
  simp [realInnerDualCLM_apply, realInnerCLM_apply, htest0, htest1, R, ι] at heval
  have hd0 : d0 w = 0 := Complex.ext (by simp; nlinarith only [heval]) (by simp; nlinarith only [heval])
  have hd1 : d1 w = 0 := Complex.ext (by simp; nlinarith only [heval]) (by simp; nlinarith only [heval])
  have he0 : c0 w + ((1 / 4 : ℝ) : ℂ) * starRingEnd ℂ (c1 w) = 0 := by
    simpa [d0, conjC1, Complex.real_smul] using hd0
  have he1 : -(c1 w) + ((1 / 4 : ℝ) : ℂ) * starRingEnd ℂ (c0 w) = 0 := by
    simpa [d1, conjC0, Complex.real_smul] using hd1
  have hc1eq : c1 w = ((1 / 4 : ℝ) : ℂ) * starRingEnd ℂ (c0 w) := by
    linear_combination -he1
  have hconj1 : starRingEnd ℂ (c1 w) = ((1 / 4 : ℝ) : ℂ) * c0 w := by
    rw [hc1eq, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  rw [hconj1] at he0
  have hc0z : c0 w = 0 := by
    have h17 : ((17 / 16 : ℝ) : ℂ) * c0 w = 0 := by
      push_cast at he0 ⊢
      linear_combination he0
    exact (mul_eq_zero.mp h17).resolve_left (by norm_num)
  have hc1z : c1 w = 0 := by rw [hc1eq, hc0z, map_zero, mul_zero]
  apply sub_eq_zero.mp
  show w = 0
  ext ⟨k, hk⟩
  fin_cases k
  · exact hc0z
  · exact hc1z
  · exact absurd rfl hk

private lemma isMorse_fCounter : IsMorse fCounter := by
  intro i
  refine ⟨contDiff_fCounter_affine i, ?_⟩
  intro x hx
  have hx0 : x = 0 := (fderiv_fCounter_affine_eq_zero_iff i x).1 hx
  subst hx0
  fin_cases i
  · exact isMorse_chart0
  · exact isMorse_chart1
  · exact isMorse_chart2

/-! Section 5: Symplectic Hessian obstruction and disproof -/

private lemma fubiniStudy_at_zero {i : Fin 3} (u v : Affine i) :
    fubiniStudy i 0 u v = Complex.im (inner ℂ u v) := by
  simp [fubiniStudy]

private lemma inner_affine_eq_sum {i : Fin 3} (u v : Affine i) :
    inner ℂ u v = ∑ k : {j : Fin 3 // j ≠ i}, starRingEnd ℂ (u.ofLp k) * v.ofLp k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

private lemma omega_nondegenerate {i : Fin 3} {v : Affine i}
    (hv : ∀ u : Affine i, Complex.im (inner ℂ u v) = 0) : v = 0 := by
  have h1 := hv (Complex.I • v)
  have h2 : inner ℂ (Complex.I • v) v = -Complex.I * inner ℂ v v := by
    rw [inner_smul_left]
    simp
  rw [h2] at h1
  have h3 : (-Complex.I * inner ℂ v v).im = -(inner ℂ v v).re := by simp
  rw [h3, neg_eq_zero] at h1
  have h4 : (inner ℂ v v).re = ‖v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [sq]
  rw [h4] at h1
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)

private lemma finrank_affine (i : Fin 3) : Module.finrank ℝ (Affine i) = 4 := by
  have e : Affine i ≃ₗ[ℝ] ({j : Fin 3 // j ≠ i} → ℂ) :=
    WithLp.linearEquiv 2 ℝ ({j : Fin 3 // j ≠ i} → ℂ)
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  have hcard : Fintype.card {j : Fin 3 // j ≠ i} = 2 := by
    fin_cases i <;> decide
  simp [Complex.finrank_real_complex, hcard]

private lemma symplectic_linear_bijective {i j : Fin 3}
    (A : Affine i →L[ℝ] Affine j)
    (hA : ∀ u v : Affine i, Complex.im (inner ℂ (A u) (A v)) = Complex.im (inner ℂ u v)) :
    Function.Bijective A := by
  have hinj : Function.Injective A.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply omega_nondegenerate
    intro u
    change A v = 0 at hv
    rw [← hA u v, hv, inner_zero_right, Complex.zero_im]
  have hsurj : Function.Surjective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_affine, finrank_affine])).mp hinj
  exact ⟨hinj, hsurj⟩

private lemma heightLike_neg_invariant {h : CP 2 → ℝ} (hh : HeightLike h)
    (i : Fin 3) (x : Affine i) :
    h (affinePoint i (-x)) = h (affinePoint i x) := by
  rcases hh with ⟨g, hg⟩
  rw [affinePoint_eq_mk_ι, affinePoint_eq_mk_ι, hg, hg]
  congr 1
  ext j
  by_cases hj : j = i
  · simp [ι, hj]
  · simp [ι, hj]

private lemma heightLike_rot_invariant {h : CP 2 → ℝ} (hh : HeightLike h)
    (i : Fin 3) (k : {j : Fin 3 // j ≠ i}) (x : Affine i) :
    h (affinePoint i (WithLp.toLp 2 fun m => if m = k then Complex.I * x.ofLp m else x.ofLp m)) =
      h (affinePoint i x) := by
  rcases hh with ⟨g, hg⟩
  rw [affinePoint_eq_mk_ι, affinePoint_eq_mk_ι, hg, hg]
  congr 1
  ext j
  by_cases hj : j = i
  · simp [ι, hj]
  · by_cases hjk : (⟨j, hj⟩ : {m : Fin 3 // m ≠ i}) = k
    · simp [ι, hj, hjk]
    · simp [ι, hj, hjk]

private def Q2 (y : Affine (2 : Fin 3)) : ℝ :=
  ‖y.ofLp ⟨0, by decide⟩‖ ^ 2 - ‖y.ofLp ⟨1, by decide⟩‖ ^ 2 +
    (y.ofLp ⟨0, by decide⟩ * y.ofLp ⟨1, by decide⟩).re / 2

private def BQ2 (x y : Affine (2 : Fin 3)) : ℝ :=
  (starRingEnd ℂ (x.ofLp ⟨0, by decide⟩) * y.ofLp ⟨0, by decide⟩).re -
    (starRingEnd ℂ (x.ofLp ⟨1, by decide⟩) * y.ofLp ⟨1, by decide⟩).re +
    (x.ofLp ⟨0, by decide⟩ * y.ofLp ⟨1, by decide⟩ +
      x.ofLp ⟨1, by decide⟩ * y.ofLp ⟨0, by decide⟩).re / 4

private lemma Q2_smul (t : ℝ) (y : Affine (2 : Fin 3)) : Q2 (t • y) = t ^ 2 * Q2 y := by
  dsimp [Q2]
  simp [mul_pow]
  ring

private lemma continuous_Q2 : Continuous Q2 := by
  unfold Q2
  have h0 : Continuous (fun y : Affine (2 : Fin 3) => y.ofLp ⟨0, by decide⟩) :=
    (coordAffineCLM ⟨0, by decide⟩).continuous
  have h1 : Continuous (fun y : Affine (2 : Fin 3) => y.ofLp ⟨1, by decide⟩) :=
    (coordAffineCLM ⟨1, by decide⟩).continuous
  fun_prop

private lemma BQ2_polar (x y : Affine (2 : Fin 3)) :
    2 * BQ2 x y = Q2 (x + y) - Q2 x - Q2 y := by
  dsimp [BQ2, Q2]
  simp only [norm_sq_eq_re_sq_add_im_sq, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma BQ2_symm (x y : Affine (2 : Fin 3)) : BQ2 x y = BQ2 y x := by
  dsimp [BQ2]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma BQ2_add_left (x1 x2 y : Affine (2 : Fin 3)) :
    BQ2 (x1 + x2) y = BQ2 x1 y + BQ2 x2 y := by
  dsimp [BQ2]
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_im]
  ring

private lemma BQ2_smul_left (r : ℝ) (x y : Affine (2 : Fin 3)) :
    BQ2 (r • x) y = r * BQ2 x y := by
  dsimp [BQ2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma fCounter_chart2_approx (y : Affine (2 : Fin 3)) (hy : ‖y‖ ≤ 1) :
    |fCounter (affinePoint 2 y) - Q2 y| ≤ 2 * ‖y‖ ^ 4 := by
  set y0 := y.ofLp ⟨0, by decide⟩
  set y1 := y.ofLp ⟨1, by decide⟩
  set r := ‖y0‖ ^ 2 + ‖y1‖ ^ 2
  have hr_eq : r = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ k : {j : Fin 3 // j ≠ 2}, ‖y.ofLp k‖ ^ 2) = ‖y0‖ ^ 2 + ‖y1‖ ^ 2 := by
      have hfin : (Finset.univ : Finset {j : Fin 3 // j ≠ 2}) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
      rw [hfin, Finset.sum_pair (by decide)]
    exact hsum.symm
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_le : r ≤ 1 := by
    rw [hr_eq]
    nlinarith [norm_nonneg y]
  have h1r : 1 ≤ 1 + r := by linarith
  have h1r_pos : 0 < 1 + r := by linarith
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hι0 : ι 2 y 0 = y0 := by simp [ι, h02, y0]
  have hι1 : ι 2 y 1 = y1 := by simp [ι, h12, y1]
  have hι2 : ι 2 y 2 = 1 := ι_apply_self 2 y
  have hf : fCounter (affinePoint 2 y) =
      (‖y0‖ ^ 2 - ‖y1‖ ^ 2) / (1 + r) + (y0 * y1).re / (2 * (1 + r) ^ 2) := by
    simp only [fCounter_affine, fLift, Afun, Bfun, R, hι0, hι1, hι2, map_one, one_pow, one_mul,
      norm_one, r]
    field_simp [h1r_pos.ne']
    ring
  have hdiff : fCounter (affinePoint 2 y) - Q2 y =
      -(‖y0‖ ^ 2 - ‖y1‖ ^ 2) * r / (1 + r) -
        (y0 * y1).re * (2 * r + r ^ 2) / (2 * (1 + r) ^ 2) := by
    rw [hf]
    dsimp [Q2]
    field_simp [h1r_pos.ne']
    ring
  rw [hdiff, show ‖y‖ ^ 4 = r ^ 2 by rw [hr_eq]; ring]
  have h1 : |-(‖y0‖ ^ 2 - ‖y1‖ ^ 2) * r / (1 + r)| ≤ r ^ 2 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos h1r_pos, abs_of_nonneg hr_nonneg]
    have hab : |‖y0‖ ^ 2 - ‖y1‖ ^ 2| ≤ r := by
      rw [abs_le]
      constructor <;> dsimp [r] <;> nlinarith [sq_nonneg ‖y0‖, sq_nonneg ‖y1‖]
    have hnum : |‖y0‖ ^ 2 - ‖y1‖ ^ 2| * r ≤ r ^ 2 := by nlinarith
    exact (div_le_iff₀ h1r_pos).2 (by nlinarith)
  have h2 : |(y0 * y1).re * (2 * r + r ^ 2) / (2 * (1 + r) ^ 2)| ≤ r ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * (1 + r) ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ 2 * r + r ^ 2)]
    have hre : |(y0 * y1).re| ≤ r / 2 := by
      calc |(y0 * y1).re| ≤ ‖y0 * y1‖ := Complex.abs_re_le_norm (y0 * y1)
        _ = ‖y0‖ * ‖y1‖ := norm_mul y0 y1
        _ ≤ r / 2 := by dsimp [r]; nlinarith [sq_nonneg (‖y0‖ - ‖y1‖)]
    have hnum : |(y0 * y1).re| * (2 * r + r ^ 2) ≤ (r / 2) * (3 * r) := by
      have : 2 * r + r ^ 2 ≤ 3 * r := by nlinarith
      nlinarith [abs_nonneg (y0 * y1).re]
    exact (div_le_iff₀ (by positivity : 0 < 2 * (1 + r) ^ 2)).2 (by nlinarith)
  have htri := abs_sub (-(‖y0‖ ^ 2 - ‖y1‖ ^ 2) * r / (1 + r))
    ((y0 * y1).re * (2 * r + r ^ 2) / (2 * (1 + r) ^ 2))
  have hr4 : r ^ 2 = (‖y‖ ^ 2) ^ 2 := by rw [hr_eq]
  linarith [htri, h1, h2]

private lemma tendsto_quadratic_limit {i : Fin 3}
    {F : Affine i → Affine (2 : Fin 3)} {A : Affine i →L[ℝ] Affine (2 : Fin 3)}
    (hF0 : F 0 = 0) (hF : HasFDerivAt F A 0) (u : Affine i) :
    Tendsto (fun t : ℝ => fCounter (affinePoint 2 (F (t • u))) / t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (Q2 (A u))) := by
  have hderiv : HasDerivAt (fun t : ℝ => F (t • u)) (A u) 0 := by
    have hline : HasDerivAt (fun t : ℝ => t • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    have hF0' : HasFDerivAt F A ((0 : ℝ) • u) := by simpa using hF
    exact hF0'.comp_hasDerivAt 0 hline
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • F (t • u)) (𝓝[≠] (0 : ℝ)) (𝓝 (A u)) := by
    rw [hasDerivAt_iff_tendsto_slope] at hderiv
    refine hderiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope, hF0]
  have hQlim : Tendsto (fun t : ℝ => Q2 (F (t • u)) / t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (Q2 (A u))) := by
    have hc : Tendsto (fun t : ℝ => Q2 (t⁻¹ • F (t • u))) (𝓝[≠] (0 : ℝ)) (𝓝 (Q2 (A u))) :=
      (continuous_Q2.tendsto (A u)).comp hslope
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Q2_smul]
    field_simp [ht]
  have herr : Tendsto (fun t : ℝ => (fCounter (affinePoint 2 (F (t • u))) - Q2 (F (t • u))) / t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hFcont : Tendsto (fun t : ℝ => F (t • u)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h0 : ContinuousAt (fun t : ℝ => F (t • u)) 0 := hderiv.continuousAt
      simpa [hF0] using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hbound_lim : Tendsto (fun t : ℝ => 2 * t ^ 2 * ‖t⁻¹ • F (t • u)‖ ^ 4)
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have ht0 : Tendsto (fun t : ℝ => (2 : ℝ) * t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have : ContinuousAt (fun t : ℝ => (2 : ℝ) * t ^ 2) 0 := by fun_prop
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      have hn4 : Tendsto (fun t : ℝ => ‖t⁻¹ • F (t • u)‖ ^ 4) (𝓝[≠] (0 : ℝ)) (𝓝 (‖A u‖ ^ 4)) :=
        (hslope.norm).pow 4
      simpa using ht0.mul hn4
    refine squeeze_zero_norm' ?_ hbound_lim
    have hle1 : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ‖F (t • u)‖ ≤ 1 := by
      filter_upwards [hFcont.norm.eventually
        (ge_mem_nhds (by simp : ‖(0 : Affine (2 : Fin 3))‖ < 1))] with t ht
      exact ht
    filter_upwards [self_mem_nhdsWithin, hle1] with t ht hlt
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_ne_zero ht)]
    have h1 := fCounter_chart2_approx (F (t • u)) hlt
    have h2 : ‖F (t • u)‖ ^ 4 / t ^ 2 = t ^ 2 * ‖t⁻¹ • F (t • u)‖ ^ 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow]
      have ht2 : |t| ^ 4 = t ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rw [ht2]
      field_simp [ht]
    calc |fCounter (affinePoint 2 (F (t • u))) - Q2 (F (t • u))| / t ^ 2
        ≤ (2 * ‖F (t • u)‖ ^ 4) / t ^ 2 := by gcongr
      _ = 2 * (‖F (t • u)‖ ^ 4 / t ^ 2) := by ring
      _ = 2 * t ^ 2 * ‖t⁻¹ • F (t • u)‖ ^ 4 := by rw [h2]; ring
  have hsum := hQlim.add herr
  simpa using hsum.congr' (Eventually.of_forall fun t => by ring)

private def rotMap {i : Fin 3} (k : {j : Fin 3 // j ≠ i}) (u : Affine i) : Affine i :=
  WithLp.toLp 2 fun m => if m = k then Complex.I * u.ofLp m else u.ofLp m

private lemma rotMap_add {i : Fin 3} (k : {j : Fin 3 // j ≠ i}) (u v : Affine i) :
    rotMap k (u + v) = rotMap k u + rotMap k v := by
  ext m
  by_cases h : m = k <;> simp [rotMap, h, mul_add]

private lemma rotMap_smul {i : Fin 3} (k : {j : Fin 3 // j ≠ i}) (t : ℝ) (u : Affine i) :
    rotMap k (t • u) = t • rotMap k u := by
  ext m
  by_cases h : m = k
  · simp [rotMap, h, Complex.real_smul]; ring
  · simp [rotMap, h, Complex.real_smul]

private def basisVec {i : Fin 3} (k : {j : Fin 3 // j ≠ i}) : Affine i :=
  WithLp.toLp 2 fun m => if m = k then 1 else 0

private def basisVecI {i : Fin 3} (k : {j : Fin 3 // j ≠ i}) : Affine i :=
  WithLp.toLp 2 fun m => if m = k then Complex.I else 0

private lemma decomp_affine {i : Fin 3} (u : Affine i) :
    u = ∑ k : {j : Fin 3 // j ≠ i},
      ((u.ofLp k).re • basisVec k + (u.ofLp k).im • basisVecI k) := by
  ext m
  have hsum : (∑ k : {j : Fin 3 // j ≠ i},
      ((u.ofLp k).re • basisVec k + (u.ofLp k).im • basisVecI k)).ofLp m =
      ∑ k : {j : Fin 3 // j ≠ i},
        ((u.ofLp k).re • basisVec k + (u.ofLp k).im • basisVecI k).ofLp m := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [hsum, Finset.sum_eq_single m]
  · simp [basisVec, basisVecI, Complex.real_smul, Complex.re_add_im]
  · intro k _ hkm
    simp [basisVec, basisVecI, hkm.symm]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

private lemma rotMap_basisVec_same {i : Fin 3} (k : {j : Fin 3 // j ≠ i}) :
    rotMap k (basisVec k) = basisVecI k := by
  ext m
  by_cases h : m = k <;> simp [rotMap, basisVec, basisVecI, h]

private lemma rotMap_basisVecI_same {i : Fin 3} (k : {j : Fin 3 // j ≠ i}) :
    rotMap k (basisVecI k) = -basisVec k := by
  ext m
  by_cases h : m = k <;> simp [rotMap, basisVec, basisVecI, h]

private lemma rotMap_basisVec_ne {i : Fin 3} {k m : {j : Fin 3 // j ≠ i}} (hkm : m ≠ k) :
    rotMap k (basisVec m) = basisVec m := by
  ext j
  by_cases hj : j = k
  · subst hj; simp [rotMap, basisVec, hkm.symm]
  · simp [rotMap, basisVec, hj]

private lemma rotMap_basisVecI_ne {i : Fin 3} {k m : {j : Fin 3 // j ≠ i}} (hkm : m ≠ k) :
    rotMap k (basisVecI m) = basisVecI m := by
  ext j
  by_cases hj : j = k
  · subst hj; simp [rotMap, basisVecI, hkm.symm]
  · simp [rotMap, basisVecI, hj]

private def MQ : Affine (2 : Fin 3) →ₗ[ℝ] Affine (2 : Fin 3) where
  toFun w := WithLp.toLp 2 fun k =>
    if k.1 = 0 then
      Complex.I * w.ofLp ⟨0, by decide⟩ + ((1 / 4 : ℝ) : ℂ) * Complex.I * starRingEnd ℂ (w.ofLp ⟨1, by decide⟩)
    else
      -Complex.I * w.ofLp ⟨1, by decide⟩ + ((1 / 4 : ℝ) : ℂ) * Complex.I * starRingEnd ℂ (w.ofLp ⟨0, by decide⟩)
  map_add' x y := by
    ext ⟨k, hk⟩
    fin_cases k
    · simp; ring
    · simp; ring
    · exact absurd rfl hk
  map_smul' r x := by
    ext ⟨k, hk⟩
    fin_cases k
    · simp [Complex.real_smul]; ring
    · simp [Complex.real_smul]; ring
    · exact absurd rfl hk

private lemma omega_MQ (x y : Affine (2 : Fin 3)) :
    Complex.im (inner ℂ x (MQ y)) = BQ2 x y := by
  rw [inner_affine_eq_sum]
  have hfin : (Finset.univ : Finset {j : Fin 3 // j ≠ 2}) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
  rw [hfin, Finset.sum_pair (by decide)]
  simp [MQ, BQ2, Complex.mul_im, Complex.mul_re]
  ring

private lemma MQ_poly_identity (w : Affine (2 : Fin 3)) :
    let T : Affine (2 : Fin 3) →ₗ[ℝ] Affine (2 : Fin 3) :=
      MQ.comp MQ + ((15 / 16 : ℝ) • LinearMap.id)
    T (T w) = (-1 / 4 : ℝ) • w := by
  intro T
  have hT : ∀ z : Affine (2 : Fin 3),
      (T z).ofLp ⟨0, by decide⟩ = ((-1 / 2 : ℝ) : ℂ) * starRingEnd ℂ (z.ofLp ⟨1, by decide⟩) ∧
      (T z).ofLp ⟨1, by decide⟩ = ((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ (z.ofLp ⟨0, by decide⟩) := by
    intro z
    constructor
    · simp only [T, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, MQ, LinearMap.coe_mk, AddHom.coe_mk,
        Complex.real_smul]
      apply Complex.ext <;> simp <;> ring
    · simp only [T, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, MQ, LinearMap.coe_mk, AddHom.coe_mk,
        Complex.real_smul]
      apply Complex.ext <;> simp <;> ring
  ext ⟨k, hk⟩
  fin_cases k
  · change (T (T w)).ofLp ⟨0, by decide⟩ = ((-1 / 4 : ℝ) • w).ofLp ⟨0, by decide⟩
    rw [(hT (T w)).1, (hT w).2, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    simp only [PiLp.smul_apply, Complex.real_smul]
    push_cast; ring
  · change (T (T w)).ofLp ⟨1, by decide⟩ = ((-1 / 4 : ℝ) • w).ofLp ⟨1, by decide⟩
    rw [(hT (T w)).2, (hT w).1, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    simp only [PiLp.smul_apply, Complex.real_smul]
    push_cast; ring
  · exact absurd rfl hk

private def MH {i : Fin 3} (a : {j : Fin 3 // j ≠ i} → ℝ) : Affine i →ₗ[ℝ] Affine i where
  toFun v := WithLp.toLp 2 fun k => Complex.I * ((a k : ℝ) : ℂ) * v.ofLp k
  map_add' u v := by
    ext k
    simp [mul_add]
  map_smul' r v := by
    ext k
    simp [Complex.real_smul]
    ring

private lemma omega_MH {i : Fin 3} (a : {j : Fin 3 // j ≠ i} → ℝ) (u v : Affine i) :
    Complex.im (inner ℂ u (MH a v)) =
      ∑ k : {j : Fin 3 // j ≠ i}, a k * (starRingEnd ℂ (u.ofLp k) * v.ofLp k).re := by
  rw [inner_affine_eq_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [MH, LinearMap.coe_mk, AddHom.coe_mk, Complex.mul_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma no_symplectomorphism_heightLike :
    ¬ ∃ Φ : CP 2 ≃ CP 2, IsSymplectomorphism Φ ∧ HeightLike (fun p => fCounter (Φ p)) := by
  rintro ⟨Φ, hΦ, hHL⟩
  let h : CP 2 → ℝ := fun p => fCounter (Φ p)
  -- Step 1: Every coordinate point `affinePoint i 0` maps under `Φ` into `criticalPoints fCounter`.
  have hΦ_crit : ∀ i : Fin 3, Φ (affinePoint i 0) ∈ criticalPoints fCounter := by
    intro i
    rcases hΦ.1 i 0 with ⟨j, F, ⟨U, hUopen, h0U, hFsmooth, hFeq⟩, hFsymp⟩
    have hFdiff : DifferentiableAt ℝ F 0 :=
      (hFsmooth.contDiffAt (hUopen.mem_nhds h0U)).differentiableAt (by simp)
    have hfdiff : DifferentiableAt ℝ (fCounter ∘ affinePoint j) (F 0) :=
      (contDiff_fCounter_affine j).differentiable (by simp) (F 0)
    have hev : (h ∘ affinePoint i) =ᶠ[𝓝 (0 : Affine i)] (fCounter ∘ affinePoint j) ∘ F := by
      filter_upwards [hUopen.mem_nhds h0U] with y hy
      simp [h, hFeq y hy]
    have hcomp : HasFDerivAt (h ∘ affinePoint i)
        ((fderiv ℝ (fCounter ∘ affinePoint j) (F 0)).comp (fderiv ℝ F 0)) 0 :=
      (hfdiff.hasFDerivAt.comp 0 hFdiff.hasFDerivAt).congr_of_eventuallyEq hev
    have hneg_eq : (h ∘ affinePoint i) ∘ (fun y : Affine i => -y) = h ∘ affinePoint i := by
      ext y
      exact heightLike_neg_invariant hHL i y
    have hneg_deriv : HasFDerivAt ((h ∘ affinePoint i) ∘ (fun y : Affine i => -y))
        (-((fderiv ℝ (fCounter ∘ affinePoint j) (F 0)).comp (fderiv ℝ F 0))) 0 := by
      have h1 : HasFDerivAt (fun y : Affine i => -y) (-ContinuousLinearMap.id ℝ (Affine i)) 0 :=
        (-(ContinuousLinearMap.id ℝ (Affine i))).hasFDerivAt
      have hcomp0 : HasFDerivAt (h ∘ affinePoint i)
          ((fderiv ℝ (fCounter ∘ affinePoint j) (F 0)).comp (fderiv ℝ F 0)) (-(0 : Affine i)) := by
        simpa using hcomp
      simpa using hcomp0.comp 0 h1
    rw [hneg_eq] at hneg_deriv
    have heqL := hcomp.unique hneg_deriv
    have hzeroL : (fderiv ℝ (fCounter ∘ affinePoint j) (F 0)).comp (fderiv ℝ F 0) = 0 := by
      ext v
      have hv := congrArg (fun L => L v) heqL
      simp at hv ⊢
      linarith
    -- Show `fderiv ℝ F 0` is surjective using `hFsymp` and nondegeneracy of `fubiniStudy i 0`.
    have hF0_symp_inj : Function.Injective (fderiv ℝ F 0).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      apply omega_nondegenerate
      intro u
      have hsymp := hFsymp u v
      rw [fubiniStudy_at_zero] at hsymp
      have hv' : fderiv ℝ F 0 v = 0 := hv
      rw [hv'] at hsymp
      have hzero_fs : fubiniStudy j (F 0) (fderiv ℝ F 0 u) 0 = 0 := by
        simp [fubiniStudy]
      linarith
    have hF0_surj : Function.Surjective (fderiv ℝ F 0) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_affine, finrank_affine])).mp hF0_symp_inj
    have hcrit_j : fderiv ℝ (fCounter ∘ affinePoint j) (F 0) = 0 := by
      ext w
      rcases hF0_surj w with ⟨v, rfl⟩
      have hv := congrArg (fun L => L v) hzeroL
      simpa using hv
    exact ⟨j, F 0, (hFeq 0 h0U).symm, hcrit_j⟩
  -- Step 2: By finiteness of `Fin 3`, some `i : Fin 3` satisfies `Φ (affinePoint i 0) = affinePoint 2 0`.
  have hmem : ∀ i : Fin 3, ∃ k : Fin 3, Φ (affinePoint i 0) = affinePoint k 0 := by
    intro i
    have hi := hΦ_crit i
    rw [criticalPoints_fCounter] at hi
    rcases hi with ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  choose σ hσ using hmem
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    have h1 : Φ (affinePoint a 0) = Φ (affinePoint b 0) := by rw [hσ a, hσ b, hab]
    exact affinePoint_zero_inj (Φ.injective h1)
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
  rcases hσ_surj 2 with ⟨i, hi⟩
  have hΦi : Φ (affinePoint i 0) = affinePoint 2 0 := by rw [hσ i, hi]
  -- Step 3: Extract local symplectic expression `F : Affine i → Affine 2` at `0`.
  rcases hΦ.1 i 0 with ⟨j, F, ⟨U, hUopen, h0U, hFsmooth, hFeq⟩, hFsymp⟩
  have hj2 : j = 2 := by
    have h0 : affinePoint j (F 0) = affinePoint 2 0 := (hFeq 0 h0U).symm.trans hΦi
    exact affinePoint_eq_zero_imp h0
  subst hj2
  have hF0 : F 0 = 0 := affinePoint_same_eq_zero ((hFeq 0 h0U).symm.trans hΦi)
  set A : Affine i →L[ℝ] Affine (2 : Fin 3) := fderiv ℝ F 0
  have hFA : HasFDerivAt F A 0 :=
    ((hFsmooth.contDiffAt (hUopen.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
  have hAsymp : ∀ u v : Affine i, Complex.im (inner ℂ (A u) (A v)) = Complex.im (inner ℂ u v) := by
    intro u v
    have hs := hFsymp u v
    rw [hF0, fubiniStudy_at_zero, fubiniStudy_at_zero] at hs
    exact hs
  have hAbij := symplectic_linear_bijective A hAsymp
  -- Step 4: Rotational invariance of `Q2 (A u)` under `rotMap k`.
  have hQ_rot : ∀ (k : {m : Fin 3 // m ≠ i}) (u : Affine i), Q2 (A (rotMap k u)) = Q2 (A u) := by
    intro k u
    have hlim1 := tendsto_quadratic_limit hF0 hFA (rotMap k u)
    have hlim2 := tendsto_quadratic_limit hF0 hFA u
    have hev : (fun t : ℝ => fCounter (affinePoint 2 (F (t • rotMap k u))) / t ^ 2) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun t : ℝ => fCounter (affinePoint 2 (F (t • u))) / t ^ 2) := by
      have h1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • rotMap k u ∈ U := by
        have hc : ContinuousAt (fun t : ℝ => t • rotMap k u) 0 := by fun_prop
        exact hc.eventually (by simpa using hUopen.mem_nhds h0U)
      have h2 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • u ∈ U := by
        have hc : ContinuousAt (fun t : ℝ => t • u) 0 := by fun_prop
        exact hc.eventually (by simpa using hUopen.mem_nhds h0U)
      filter_upwards [(h1.and h2).filter_mono nhdsWithin_le_nhds] with t ⟨ht1, ht2⟩
      rw [← hFeq _ ht1, ← hFeq _ ht2]
      have hrot : t • rotMap k u = rotMap k (t • u) := (rotMap_smul k t u).symm
      rw [hrot]
      have hinv := heightLike_rot_invariant hHL i k (t • u)
      dsimp [rotMap] at hinv ⊢
      rw [hinv]
    exact tendsto_nhds_unique (hlim1.congr' hev) hlim2
  -- Step 5: Deduce diagonal form of `BH u v := BQ2 (A u) (A v)`.
  let BH : Affine i → Affine i → ℝ := fun u v => BQ2 (A u) (A v)
  have hBH_rot : ∀ (k : {m : Fin 3 // m ≠ i}) (u v : Affine i),
      BH (rotMap k u) (rotMap k v) = BH u v := by
    intro k u v
    have h1 := BQ2_polar (A (rotMap k u)) (A (rotMap k v))
    have h2 := BQ2_polar (A u) (A v)
    have hadd : A (rotMap k u) + A (rotMap k v) = A (rotMap k (u + v)) := by
      rw [← map_add, ← rotMap_add]
    have hadd' : A u + A v = A (u + v) := (map_add A u v).symm
    rw [hadd, hQ_rot k (u + v), hQ_rot k u, hQ_rot k v] at h1
    rw [hadd'] at h2
    dsimp [BH]
    linarith
  have hBH_symm : ∀ u v, BH u v = BH v u := fun u v => BQ2_symm (A u) (A v)
  have hBH_add_left : ∀ u1 u2 v, BH (u1 + u2) v = BH u1 v + BH u2 v := by
    intro u1 u2 v
    dsimp [BH]
    rw [map_add, BQ2_add_left]
  have hBH_smul_left : ∀ (r : ℝ) u v, BH (r • u) v = r * BH u v := by
    intro r u v
    dsimp [BH]
    rw [map_smul, BQ2_smul_left]
  have hBH_add_right : ∀ u v1 v2, BH u (v1 + v2) = BH u v1 + BH u v2 := by
    intro u v1 v2
    rw [hBH_symm, hBH_add_left, hBH_symm v1, hBH_symm v2]
  have hBH_smul_right : ∀ (r : ℝ) u v, BH u (r • v) = r * BH u v := by
    intro r u v
    rw [hBH_symm, hBH_smul_left, hBH_symm]
  have hBH_neg_left : ∀ u v, BH (-u) v = -BH u v := by
    intro u v
    simpa using hBH_smul_left (-1) u v
  have hBH_neg_right : ∀ u v, BH u (-v) = -BH u v := by
    intro u v
    simpa using hBH_smul_right (-1) u v
  have hBH_sum_left : ∀ (s : Finset {j : Fin 3 // j ≠ i}) (f : {j : Fin 3 // j ≠ i} → Affine i) (v : Affine i),
      BH (∑ k ∈ s, f k) v = ∑ k ∈ s, BH (f k) v := by
    intro s f v
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : BH 0 v = 0 := by simpa using hBH_smul_left 0 0 v
      simp [h0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hBH_add_left, ih]
  have hBH_sum_right : ∀ (s : Finset {j : Fin 3 // j ≠ i}) (u : Affine i) (f : {j : Fin 3 // j ≠ i} → Affine i),
      BH u (∑ k ∈ s, f k) = ∑ k ∈ s, BH u (f k) := by
    intro s u f
    rw [hBH_symm, hBH_sum_left]
    refine Finset.sum_congr rfl fun k _ => hBH_symm _ _
  let a : {m : Fin 3 // m ≠ i} → ℝ := fun k => BH (basisVec k) (basisVec k)
  have hBH_II : ∀ k, BH (basisVecI k) (basisVecI k) = a k := by
    intro k
    simpa [rotMap_basisVec_same] using hBH_rot k (basisVec k) (basisVec k)
  have hBH_RI : ∀ k, BH (basisVec k) (basisVecI k) = 0 := by
    intro k
    have h1 := hBH_rot k (basisVec k) (basisVecI k)
    rw [rotMap_basisVec_same, rotMap_basisVecI_same, hBH_neg_right, hBH_symm (basisVecI k)] at h1
    linarith
  have hBH_IR : ∀ k, BH (basisVecI k) (basisVec k) = 0 := fun k => by rw [hBH_symm, hBH_RI]
  have hBH_RR_ne : ∀ {k m}, m ≠ k → BH (basisVec k) (basisVec m) = 0 := by
    intro k m hkm
    have h1 := hBH_rot k (rotMap k (basisVec k)) (rotMap k (basisVec m))
    rw [hBH_rot k (basisVec k) (basisVec m)] at h1
    rw [rotMap_basisVec_same, rotMap_basisVecI_same, rotMap_basisVec_ne hkm,
      rotMap_basisVec_ne hkm, hBH_neg_left] at h1
    linarith
  have hBH_RI_ne : ∀ {k m}, m ≠ k → BH (basisVec k) (basisVecI m) = 0 := by
    intro k m hkm
    have h1 := hBH_rot k (rotMap k (basisVec k)) (rotMap k (basisVecI m))
    rw [hBH_rot k (basisVec k) (basisVecI m)] at h1
    rw [rotMap_basisVec_same, rotMap_basisVecI_same, rotMap_basisVecI_ne hkm,
      rotMap_basisVecI_ne hkm, hBH_neg_left] at h1
    linarith
  have hBH_IR_ne : ∀ {k m}, m ≠ k → BH (basisVecI k) (basisVec m) = 0 := by
    intro k m hkm
    rw [hBH_symm]
    exact hBH_RI_ne hkm.symm
  have hBH_II_ne : ∀ {k m}, m ≠ k → BH (basisVecI k) (basisVecI m) = 0 := by
    intro k m hkm
    have h1 := hBH_rot k (rotMap k (basisVecI k)) (rotMap k (basisVecI m))
    rw [hBH_rot k (basisVecI k) (basisVecI m)] at h1
    have h2 : rotMap k (-basisVec k) = -basisVecI k := by
      ext j
      by_cases hj : j = k <;> simp [rotMap, basisVec, basisVecI, hj]
    rw [rotMap_basisVecI_same, h2, rotMap_basisVecI_ne hkm,
      rotMap_basisVecI_ne hkm, hBH_neg_left] at h1
    linarith
  have hBH_eq : ∀ u v : Affine i,
      BH u v = ∑ k : {j : Fin 3 // j ≠ i}, a k * (starRingEnd ℂ (u.ofLp k) * v.ofLp k).re := by
    intro u v
    conv_lhs => rw [decomp_affine u, decomp_affine v]
    rw [hBH_sum_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hBH_sum_right, Finset.sum_eq_single k]
    · simp only [hBH_add_left, hBH_add_right, hBH_smul_left, hBH_smul_right,
        hBH_II, hBH_RI, hBH_IR]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      dsimp [a]
      ring
    · intro m _ hmk
      simp only [hBH_add_left, hBH_add_right, hBH_smul_left, hBH_smul_right,
        hBH_RR_ne hmk, hBH_RI_ne hmk, hBH_IR_ne hmk, hBH_II_ne hmk]
      ring
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  -- Step 6: Conjugacy `MQ (A v) = A (MH a v)` and contradiction.
  have hconj : ∀ v : Affine i, MQ (A v) = A (MH a v) := by
    intro v
    apply sub_eq_zero.mp
    apply omega_nondegenerate
    intro x
    rcases hAbij.2 x with ⟨u, rfl⟩
    rw [inner_sub_right, Complex.sub_im, omega_MQ, hAsymp, omega_MH]
    have h1 := hBH_eq u v
    dsimp [BH] at h1
    linarith
  let TQ : Affine (2 : Fin 3) →ₗ[ℝ] Affine (2 : Fin 3) :=
    MQ.comp MQ + ((15 / 16 : ℝ) • LinearMap.id)
  let TH : Affine i →ₗ[ℝ] Affine i :=
    (MH a).comp (MH a) + ((15 / 16 : ℝ) • LinearMap.id)
  have hTconj : ∀ v : Affine i, TQ (A v) = A (TH v) := by
    intro v
    simp only [TQ, TH, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_add, map_smul, hconj]
  have hTH_sq : ∀ v : Affine i, TH (TH v) = (-1 / 4 : ℝ) • v := by
    intro v
    apply hAbij.1
    rw [← hTconj, ← hTconj, map_smul]
    exact MQ_poly_identity (A v)
  -- Pick a coordinate `k0 : {m : Fin 3 // m ≠ i}` and evaluate `hTH_sq` at `basisVec k0`.
  let k0 : {m : Fin 3 // m ≠ i} :=
    if hi0 : i = 0 then ⟨1, by subst hi0; decide⟩ else ⟨0, fun h => hi0 h.symm⟩
  have hMH2_k0 : (MH a (MH a (basisVec k0))).ofLp k0 = ((-(a k0) ^ 2 : ℝ) : ℂ) := by
    simp only [MH, LinearMap.coe_mk, AddHom.coe_mk, basisVec, ite_true]
    calc Complex.I * ((a k0 : ℝ) : ℂ) * (Complex.I * ((a k0 : ℝ) : ℂ) * 1)
        = Complex.I ^ 2 * ((a k0 : ℝ) : ℂ) ^ 2 := by ring
      _ = ((-(a k0) ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  have hTH_k0 : TH (basisVec k0) = ((-(a k0) ^ 2 + 15 / 16 : ℝ)) • basisVec k0 := by
    ext m
    by_cases hm : m = k0
    · subst hm
      simp only [TH, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply]
      rw [hMH2_k0]
      simp only [basisVec, ite_true, Complex.real_smul]
      push_cast; ring
    · simp only [TH, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, MH, LinearMap.coe_mk, AddHom.coe_mk,
        basisVec, hm, ite_false, mul_zero, smul_zero, add_zero]
  have hcontra := hTH_sq (basisVec k0)
  rw [hTH_k0, map_smul, hTH_k0, smul_smul] at hcontra
  have hcoord := congrArg (fun v : Affine i => (v.ofLp k0).re) hcontra
  simp only [PiLp.smul_apply, basisVec, ite_true, Complex.real_smul, mul_one,
    Complex.ofReal_re] at hcoord
  nlinarith

end

end OMA.P_mo_438485_c3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438485_c3.main) := by
  intro hmain
  have h2 := hmain 2 OMA.P_mo_438485_c3.fCounter
    OMA.P_mo_438485_c3.isMorse_fCounter
    OMA.P_mo_438485_c3.card_criticalPoints_fCounter
  exact OMA.P_mo_438485_c3.no_symplectomorphism_heightLike h2
