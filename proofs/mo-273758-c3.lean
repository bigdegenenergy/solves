import OMAStatements.S_mo_273758_c3

/-!
Proof of `OMA.S_mo_273758_c3.main`.

The finite-dimensional closedness step for the ray spanned by `ξ` adapts the
standard span argument used in `mo-273758-c2`. The non-unital quasi-inverse
argument, the Cayley transform reduction for trivial commutants, and the
unitary representation characterizations are proved directly below.
-/

open OMA.S_mo_273758_c3

namespace OMA.P_mo_273758_c3

section AlgebraicHelpers

/-- Positive powers in a non-unital semigroup: `powSucc a n = a^(n+1)`. -/
def powSucc {A : Type} [Mul A] (a : A) : ℕ → A
  | 0 => a
  | n + 1 => powSucc a n * a

lemma a_mul_powSucc {A : Type} [Semigroup A] (a : A) :
    ∀ n : ℕ, a * powSucc a n = powSucc a (n + 1)
  | 0 => rfl
  | n + 1 => by
      change a * (powSucc a n * a) = powSucc a (n + 1) * a
      rw [← mul_assoc, a_mul_powSucc a n]

lemma norm_powSucc_le {A : Type} [NonUnitalNormedRing A] (a : A) :
    ∀ n : ℕ, ‖powSucc a n‖ ≤ ‖a‖ ^ (n + 1)
  | 0 => by simp [powSucc]
  | n + 1 => by
      change ‖powSucc a n * a‖ ≤ ‖a‖ ^ (n + 2)
      calc
        ‖powSucc a n * a‖ ≤ ‖powSucc a n‖ * ‖a‖ := norm_mul_le _ _
        _ ≤ ‖a‖ ^ (n + 1) * ‖a‖ := by
            gcongr
            exact norm_powSucc_le a n
        _ = ‖a‖ ^ (n + 2) := by ring

/-- Every element of a non-unital C*-algebra admits a nonzero complex multiple
with a two-sided quasi-inverse. -/
lemma exists_quasi_inv {A : Type} [NonUnitalCStarAlgebra A] (a : A) :
    ∃ z : ℂ, z ≠ 0 ∧ ∃ b : A,
      z • a + b + (z • a) * b = 0 ∧ z • a + b + b * (z • a) = 0 := by
  let r : ℝ := 2 * (‖a‖ + 1)
  have hr_pos : 0 < r := by positivity
  let z : ℂ := ((r : ℂ)⁻¹)
  have hz0 : z ≠ 0 := by
    simp only [z, ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
    exact ne_of_gt hr_pos
  have hz_norm : ‖z‖ = r⁻¹ := by
    simp [z, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
  have hza_lt : ‖z‖ * ‖a‖ < 1 := by
    rw [hz_norm]
    have h1 : ‖a‖ < r := by
      dsimp [r]
      linarith [norm_nonneg a]
    rw [inv_mul_lt_iff₀ hr_pos]
    simpa using h1
  have hza_nonneg : 0 ≤ ‖z‖ * ‖a‖ := by positivity
  let f : ℕ → A := fun n => (-z) ^ (n + 1) • powSucc a n
  have hf_bound : ∀ n : ℕ, ‖f n‖ ≤ (‖z‖ * ‖a‖) ^ (n + 1) := by
    intro n
    dsimp [f]
    rw [norm_smul, norm_pow, norm_neg, mul_pow]
    gcongr
    exact norm_powSucc_le a n
  have hgeom : Summable (fun n : ℕ => (‖z‖ * ‖a‖) ^ (n + 1)) := by
    have h0 := summable_geometric_of_lt_one hza_nonneg hza_lt
    simpa [pow_succ] using h0.mul_right (‖z‖ * ‖a‖)
  have hf_sum : Summable f := Summable.of_norm_bounded hgeom hf_bound
  let b : A := ∑' n : ℕ, f n
  have hb : HasSum f b := hf_sum.hasSum
  have hf0 : f 0 = -(z • a) := by
    simp [f, powSucc]
  have hshift : HasSum (fun n : ℕ => f (n + 1)) (b + z • a) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hb
    simpa [hf0, sub_neg_eq_add] using h1
  have hleft_term : ∀ n : ℕ, (z • a) * f n = -(f (n + 1)) := by
    intro n
    dsimp [f]
    rw [smul_mul_smul_comm, a_mul_powSucc, ← neg_smul]
    congr 1
    ring
  have hright_term : ∀ n : ℕ, f n * (z • a) = -(f (n + 1)) := by
    intro n
    dsimp [f]
    rw [smul_mul_smul_comm, ← neg_smul]
    change ((-z) ^ (n + 1) * z) • powSucc a (n + 1) = -((-z) ^ (n + 2)) • powSucc a (n + 1)
    congr 1
    ring
  have hleft_hasSum : HasSum (fun n : ℕ => f (n + 1)) (-((z • a) * b)) := by
    have h1 := hb.mul_left (z • a)
    have h2 := h1.neg
    have hfun : (fun n : ℕ => -((z • a) * f n)) = (fun n : ℕ => f (n + 1)) := by
      ext n
      rw [hleft_term, neg_neg]
    rwa [hfun] at h2
  have hright_hasSum : HasSum (fun n : ℕ => f (n + 1)) (-(b * (z • a))) := by
    have h1 := hb.mul_right (z • a)
    have h2 := h1.neg
    have hfun : (fun n : ℕ => -(f n * (z • a))) = (fun n : ℕ => f (n + 1)) := by
      ext n
      rw [hright_term, neg_neg]
    rwa [hfun] at h2
  have hleft_eq : b + z • a = -((z • a) * b) := hshift.unique hleft_hasSum
  have hright_eq : b + z • a = -(b * (z • a)) := hshift.unique hright_hasSum
  refine ⟨z, hz0, b, ?_, ?_⟩
  · rw [add_comm (z • a) b, hleft_eq, neg_add_cancel]
  · rw [add_comm (z • a) b, hright_eq, neg_add_cancel]

end AlgebraicHelpers

section CentralizerHelpers

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma one_mem_centralizer (S : Set (H →L[ℂ] H)) : (1 : H →L[ℂ] H) ∈ S.centralizer := by
  intro s _
  simp

lemma smul_mem_centralizer {S : Set (H →L[ℂ] H)} {T : H →L[ℂ] H}
    (c : ℂ) (hT : T ∈ S.centralizer) : c • T ∈ S.centralizer := by
  intro s hs
  rw [mul_smul_comm, smul_mul_assoc, hT s hs]

lemma add_mem_centralizer {S : Set (H →L[ℂ] H)} {T₁ T₂ : H →L[ℂ] H}
    (h₁ : T₁ ∈ S.centralizer) (h₂ : T₂ ∈ S.centralizer) :
    T₁ + T₂ ∈ S.centralizer := by
  intro s hs
  rw [mul_add, add_mul, h₁ s hs, h₂ s hs]

lemma sub_mem_centralizer {S : Set (H →L[ℂ] H)} {T₁ T₂ : H →L[ℂ] H}
    (h₁ : T₁ ∈ S.centralizer) (h₂ : T₂ ∈ S.centralizer) :
    T₁ - T₂ ∈ S.centralizer := by
  intro s hs
  rw [mul_sub, sub_mul, h₁ s hs, h₂ s hs]

lemma mul_mem_centralizer {S : Set (H →L[ℂ] H)} {T₁ T₂ : H →L[ℂ] H}
    (h₁ : T₁ ∈ S.centralizer) (h₂ : T₂ ∈ S.centralizer) :
    T₁ * T₂ ∈ S.centralizer := by
  intro s hs
  rw [← mul_assoc, h₁ s hs, mul_assoc, h₂ s hs, ← mul_assoc]

lemma inv_mem_centralizer {S : Set (H →L[ℂ] H)} {T Tinv : H →L[ℂ] H}
    (hT : T ∈ S.centralizer) (hl : Tinv * T = 1) (hr : T * Tinv = 1) :
    Tinv ∈ S.centralizer := by
  intro s hs
  calc
    s * Tinv = (Tinv * T) * (s * Tinv) := by rw [hl, one_mul]
    _ = Tinv * (T * s) * Tinv := by simp only [mul_assoc]
    _ = Tinv * (s * T) * Tinv := by rw [hT s hs]
    _ = (Tinv * s) * (T * Tinv) := by simp only [mul_assoc]
    _ = Tinv * s := by rw [hr, mul_one]

lemma star_mem_centralizer [CompleteSpace H] {S : Set (H →L[ℂ] H)}
    (hS : ∀ x ∈ S, star x ∈ S) {T : H →L[ℂ] H} (hT : T ∈ S.centralizer) :
    star T ∈ S.centralizer := by
  intro s hs
  have h1 := congrArg star (hT (star s) (hS s hs))
  simpa [star_mul, star_star] using h1.symm

lemma subset_bicommutant (S : Set (H →L[ℂ] H)) :
    S ⊆ S.centralizer.centralizer := by
  intro s hs T hT
  exact (hT s hs).symm

end CentralizerHelpers

section OperatorHelpers

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma unitary_inner (u : unitary (H →L[ℂ] H)) (x y : H) :
    inner ℂ ((u : H →L[ℂ] H) x) ((u : H →L[ℂ] H) y) = inner ℂ x y := by
  have hstar : star (u : H →L[ℂ] H) * (u : H →L[ℂ] H) = 1 :=
    (Unitary.mem_iff.mp u.2).1
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
  change inner ℂ x ((star (u : H →L[ℂ] H) * (u : H →L[ℂ] H)) y) = inner ℂ x y
  rw [hstar]
  rfl

lemma unitary_norm (u : unitary (H →L[ℂ] H)) (x : H) :
    ‖(u : H →L[ℂ] H) x‖ = ‖x‖ := by
  have h2 := congrArg (RCLike.re (K := ℂ)) (unitary_inner u x x)
  have h1 : ‖(u : H →L[ℂ] H) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h2
    exact h2
  nlinarith [norm_nonneg ((u : H →L[ℂ] H) x), norm_nonneg x]

lemma unitary_separatingVNA {S : Set (H →L[ℂ] H)} {ξ : H}
    (hsep : SeparatingVNA S ξ) (u : unitary (H →L[ℂ] H))
    (hu : (u : H →L[ℂ] H) ∈ S.centralizer) :
    SeparatingVNA S ((u : H →L[ℂ] H) ξ) := by
  intro T hT hTu
  apply hsep T hT
  have hcomm : (u : H →L[ℂ] H) * T = T * (u : H →L[ℂ] H) := hT (u : H →L[ℂ] H) hu
  have h1 : (u : H →L[ℂ] H) (T ξ) = 0 := by
    change ((u : H →L[ℂ] H) * T) ξ = 0
    rw [hcomm]
    exact hTu
  have hstar : star (u : H →L[ℂ] H) * (u : H →L[ℂ] H) = 1 :=
    (Unitary.mem_iff.mp u.2).1
  calc
    T ξ = (star (u : H →L[ℂ] H) * (u : H →L[ℂ] H)) (T ξ) := by rw [hstar]; rfl
    _ = star (u : H →L[ℂ] H) ((u : H →L[ℂ] H) (T ξ)) := rfl
    _ = 0 := by rw [h1, map_zero]

/-- For a self-adjoint bounded operator `S`, the operator `S + i·1` is invertible. -/
lemma cayley_inv_exists (S : H →L[ℂ] H) (hS : star S = S) :
    ∃ R : H →L[ℂ] H, (S + Complex.I • 1) * R = 1 ∧ R * (S + Complex.I • 1) = 1 := by
  let A₁ : H →L[ℂ] H := S + Complex.I • 1
  let A₂ : H →L[ℂ] H := S - Complex.I • 1
  have him_zero : ∀ x : H, (inner ℂ (S x) x).im = 0 := by
    intro x
    have hconj : starRingEnd ℂ (inner ℂ (S x) x) = inner ℂ (S x) x := by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hS]
    exact Complex.conj_eq_iff_im.mp hconj
  have hnorm1 : ∀ x : H, ‖A₁ x‖ ^ 2 = ‖S x‖ ^ 2 + ‖x‖ ^ 2 := by
    intro x
    have hx : A₁ x = S x + Complex.I • x := rfl
    rw [hx, norm_add_sq (𝕜 := ℂ)]
    have hre : RCLike.re (inner ℂ (S x) (Complex.I • x)) = 0 := by
      rw [inner_smul_right]
      simp [him_zero x]
    rw [hre, norm_smul, Complex.norm_I, one_mul]
    ring
  have hnorm2 : ∀ x : H, ‖A₂ x‖ ^ 2 = ‖S x‖ ^ 2 + ‖x‖ ^ 2 := by
    intro x
    have hx : A₂ x = S x + (-Complex.I) • x := by
      change S x - Complex.I • x = S x + (-Complex.I) • x
      rw [neg_smul, sub_eq_add_neg]
    rw [hx, norm_add_sq (𝕜 := ℂ)]
    have hre : RCLike.re (inner ℂ (S x) ((-Complex.I) • x)) = 0 := by
      rw [inner_smul_right]
      simp [him_zero x]
    rw [hre, norm_smul, norm_neg, Complex.norm_I, one_mul]
    ring
  have hge1 : ∀ x : H, ‖x‖ ≤ ‖A₁ x‖ := by
    intro x
    have hsq : ‖x‖ ^ 2 ≤ ‖A₁ x‖ ^ 2 := by
      rw [hnorm1 x]
      nlinarith [norm_nonneg (S x)]
    nlinarith [norm_nonneg x, norm_nonneg (A₁ x)]
  have hge2 : ∀ x : H, ‖x‖ ≤ ‖A₂ x‖ := by
    intro x
    have hsq : ‖x‖ ^ 2 ≤ ‖A₂ x‖ ^ 2 := by
      rw [hnorm2 x]
      nlinarith [norm_nonneg (S x)]
    nlinarith [norm_nonneg x, norm_nonneg (A₂ x)]
  have hker : LinearMap.ker A₁.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx0 : A₁ x = 0 := LinearMap.mem_ker.mp hx
    have h0 : ‖x‖ ≤ 0 := by
      calc
        ‖x‖ ≤ ‖A₁ x‖ := hge1 x
        _ = 0 := by simp [hx0]
    exact norm_le_zero_iff.mp h0
  have hclosed : IsClosed (LinearMap.range A₁.toLinearMap : Set H) := by
    apply IsSeqClosed.isClosed
    intro u y hu hlim
    choose x hx using hu
    have hx' : ∀ n : ℕ, A₁ (x n) = u n := hx
    have hcauchy_u : CauchySeq u := hlim.cauchySeq
    have hcauchy_x : CauchySeq x := by
      rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_u ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      calc
        dist (x m) (x n) = ‖x m - x n‖ := dist_eq_norm _ _
        _ ≤ ‖A₁ (x m - x n)‖ := hge1 _
        _ = ‖u m - u n‖ := by rw [map_sub, hx' m, hx' n]
        _ = dist (u m) (u n) := (dist_eq_norm _ _).symm
        _ < ε := hN m hm n hn
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy_x
    have hlim' : Filter.Tendsto u Filter.atTop (nhds (A₁ x₀)) := by
      have hc := A₁.continuous.tendsto x₀
      have hcomp := hc.comp hx₀
      convert hcomp using 1
      ext n
      exact (hx' n).symm
    have hy : y = A₁ x₀ := tendsto_nhds_unique hlim hlim'
    exact ⟨x₀, hy.symm⟩
  have : CompleteSpace (LinearMap.range A₁.toLinearMap) := hclosed.completeSpace_coe
  have hstarA1 : star A₁ = A₂ := by
    simp only [A₁, A₂, star_add, star_smul, star_one, hS, Complex.star_def, Complex.conj_I,
      neg_smul, sub_eq_add_neg]
  have horth : (LinearMap.range A₁.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hA2y : A₂ y = 0 := by
      have hinner : inner ℂ (A₂ y) (A₂ y) = 0 := by
        have h1 : inner ℂ (A₁ (A₂ y)) y = 0 := hy (A₁ (A₂ y)) ⟨A₂ y, rfl⟩
        rw [← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, hstarA1] at h1
        exact h1
      exact inner_self_eq_zero.mp hinner
    have h0 : ‖y‖ ≤ 0 := by
      calc
        ‖y‖ ≤ ‖A₂ y‖ := hge2 y
        _ = 0 := by simp [hA2y]
    exact norm_le_zero_iff.mp h0
  have hrange : LinearMap.range A₁.toLinearMap = ⊤ :=
    (Submodule.orthogonal_eq_bot_iff).mp horth
  let e : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective A₁ hker hrange
  refine ⟨e.symm.toContinuousLinearMap, ?_, ?_⟩
  · ext x
    exact e.apply_symm_apply x
  · ext x
    exact e.symm_apply_apply x

/-- If `S` is a *-closed set of operators on a nontrivial Hilbert space `H` such that
every unitary in `S'` is a scalar multiple of the identity, then `S'` is trivial. -/
lemma trivialCommutant_of_unitary_scalar {S : Set (H →L[ℂ] H)}
    (hS : ∀ x ∈ S, star x ∈ S) (hne : ∃ ξ : H, ξ ≠ 0)
    (hu : ∀ u : unitary (H →L[ℂ] H), (u : H →L[ℂ] H) ∈ S.centralizer →
      ∃ c : ℂ, (u : H →L[ℂ] H) = c • (1 : H →L[ℂ] H)) :
    TrivialCommutant S := by
  have hsa : ∀ T ∈ S.centralizer, star T = T → ∃ c : ℂ, T = c • (1 : H →L[ℂ] H) := by
    intro T hT hstar
    let A₁ : H →L[ℂ] H := T + Complex.I • 1
    let A₂ : H →L[ℂ] H := T - Complex.I • 1
    have hA1_mem : A₁ ∈ S.centralizer :=
      add_mem_centralizer hT (smul_mem_centralizer _ (one_mem_centralizer S))
    have hA2_mem : A₂ ∈ S.centralizer :=
      sub_mem_centralizer hT (smul_mem_centralizer _ (one_mem_centralizer S))
    obtain ⟨R, hA1R, hRA1⟩ := cayley_inv_exists T hstar
    have hR_mem : R ∈ S.centralizer := inv_mem_centralizer hA1_mem hRA1 hA1R
    have hstarA1 : star A₁ = A₂ := by
      simp only [A₁, A₂, star_add, star_smul, star_one, hstar, Complex.star_def, Complex.conj_I,
        neg_smul, sub_eq_add_neg]
    have hstarA2 : star A₂ = A₁ := by
      rw [← hstarA1, star_star]
    have hRstar_A2 : star R * A₂ = 1 := by
      calc
        star R * A₂ = star R * star A₁ := by rw [hstarA1]
        _ = star (A₁ * R) := (star_mul A₁ R).symm
        _ = 1 := by rw [hA1R, star_one]
    have hA2_Rstar : A₂ * star R = 1 := by
      calc
        A₂ * star R = star A₁ * star R := by rw [hstarA1]
        _ = star (R * A₁) := (star_mul R A₁).symm
        _ = 1 := by rw [hRA1, star_one]
    have hcomm12 : A₁ * A₂ = A₂ * A₁ := by
      dsimp [A₁, A₂]
      simp only [mul_sub, sub_mul, add_mul, mul_add, mul_smul_comm, smul_mul_assoc,
        smul_add, smul_sub, mul_one, one_mul]
      abel
    have hcommRA2 : R * A₂ = A₂ * R := by
      calc
        R * A₂ = R * A₂ * (A₁ * R) := by rw [hA1R, mul_one]
        _ = R * (A₂ * A₁) * R := by simp only [mul_assoc]
        _ = R * (A₁ * A₂) * R := by rw [← hcomm12]
        _ = (R * A₁) * (A₂ * R) := by simp only [mul_assoc]
        _ = A₂ * R := by rw [hRA1, one_mul]
    have hcommR_Rstar : R * star R = star R * R := by
      calc
        R * star R = (star R * A₂) * (R * star R) := by rw [hRstar_A2, one_mul]
        _ = star R * (A₂ * R) * star R := by simp only [mul_assoc]
        _ = star R * (R * A₂) * star R := by rw [← hcommRA2]
        _ = (star R * R) * (A₂ * star R) := by simp only [mul_assoc]
        _ = star R * R := by rw [hA2_Rstar, mul_one]
    let U : H →L[ℂ] H := A₂ * R
    have hU_mem : U ∈ S.centralizer := mul_mem_centralizer hA2_mem hR_mem
    have hU_star : star U = star R * A₁ := by
      dsimp [U]
      rw [star_mul, hstarA2]
    have hU_unitary : U ∈ unitary (H →L[ℂ] H) := by
      rw [Unitary.mem_iff]
      constructor
      · rw [hU_star]
        dsimp [U]
        calc
          star R * A₁ * (A₂ * R) = star R * (A₁ * A₂) * R := by simp only [mul_assoc]
          _ = star R * (A₂ * A₁) * R := by rw [hcomm12]
          _ = (star R * A₂) * (A₁ * R) := by simp only [mul_assoc]
          _ = 1 := by rw [hRstar_A2, hA1R, mul_one]
      · rw [hU_star]
        dsimp [U]
        calc
          A₂ * R * (star R * A₁) = A₂ * (R * star R) * A₁ := by simp only [mul_assoc]
          _ = A₂ * (star R * R) * A₁ := by rw [hcommR_Rstar]
          _ = (A₂ * star R) * (R * A₁) := by simp only [mul_assoc]
          _ = 1 := by rw [hA2_Rstar, hRA1, mul_one]
    obtain ⟨c, hc⟩ := hu ⟨U, hU_unitary⟩ hU_mem
    change U = c • (1 : H →L[ℂ] H) at hc
    have hA2_eq : A₂ = c • A₁ := by
      calc
        A₂ = U * A₁ := by dsimp [U]; rw [mul_assoc, hRA1, mul_one]
        _ = (c • (1 : H →L[ℂ] H)) * A₁ := by rw [hc]
        _ = c • A₁ := by rw [smul_mul_assoc, one_mul]
    have hrel : (1 - c) • T = (Complex.I * (1 + c)) • (1 : H →L[ℂ] H) := by
      have hsub : A₂ - c • A₁ = 0 := sub_eq_zero.mpr hA2_eq
      dsimp [A₁, A₂] at hsub
      rw [smul_add, smul_smul] at hsub
      rw [sub_smul, one_smul]
      have h2 : T - c • T - (Complex.I • (1 : H →L[ℂ] H) + (c * Complex.I) • (1 : H →L[ℂ] H)) = 0 := by
        convert hsub using 1
        abel
      have h3 := sub_eq_zero.mp h2
      rw [h3, ← add_smul]
      congr 1
      ring
    have hc1 : 1 - c ≠ 0 := by
      intro h0
      have hceq : c = 1 := (sub_eq_zero.mp h0).symm
      rw [h0, zero_smul, hceq] at hrel
      obtain ⟨ξ, hξ⟩ := hne
      have hξ0 : ((Complex.I * (1 + 1)) • (1 : H →L[ℂ] H)) ξ = 0 := by
        rw [← hrel]
        rfl
      have hξ1 : (Complex.I * 2) • ξ = 0 := by
        simpa [one_add_one_eq_two] using hξ0
      rcases smul_eq_zero.mp hξ1 with hI | hξz
      · exact (mul_ne_zero Complex.I_ne_zero two_ne_zero) hI
      · exact hξ hξz
    refine ⟨(1 - c)⁻¹ * (Complex.I * (1 + c)), ?_⟩
    calc
      T = (1 - c)⁻¹ • ((1 - c) • T) := by rw [inv_smul_smul₀ hc1]
      _ = (1 - c)⁻¹ • ((Complex.I * (1 + c)) • (1 : H →L[ℂ] H)) := by rw [hrel]
      _ = ((1 - c)⁻¹ * (Complex.I * (1 + c))) • (1 : H →L[ℂ] H) := by rw [smul_smul]
  intro T hT
  have hTstar : star T ∈ S.centralizer := star_mem_centralizer hS hT
  let S₁ : H →L[ℂ] H := ((2 : ℂ)⁻¹) • (T + star T)
  let S₂ : H →L[ℂ] H := ((2 * Complex.I : ℂ)⁻¹) • (T - star T)
  have hS1_mem : S₁ ∈ S.centralizer :=
    smul_mem_centralizer _ (add_mem_centralizer hT hTstar)
  have hS2_mem : S₂ ∈ S.centralizer :=
    smul_mem_centralizer _ (sub_mem_centralizer hT hTstar)
  have hS1_sa : star S₁ = S₁ := by
    dsimp [S₁]
    rw [star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  have hS2_sa : star S₂ = S₂ := by
    dsimp [S₂]
    rw [star_smul, star_sub, star_star]
    have hcoeff : star ((2 * Complex.I : ℂ)⁻¹) = -((2 * Complex.I : ℂ)⁻¹) := by
      simp
    rw [hcoeff, neg_smul, ← smul_neg, neg_sub]
  obtain ⟨c₁, hc₁⟩ := hsa S₁ hS1_mem hS1_sa
  obtain ⟨c₂, hc₂⟩ := hsa S₂ hS2_mem hS2_sa
  have hdecomp : T = S₁ + Complex.I • S₂ := by
    dsimp [S₁, S₂]
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    rw [smul_smul]
    have hI2I : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
      field_simp [h2, Complex.I_ne_zero]
    rw [hI2I, smul_add, smul_sub]
    have hmid : (2 : ℂ)⁻¹ • T + (2 : ℂ)⁻¹ • star T + ((2 : ℂ)⁻¹ • T - (2 : ℂ)⁻¹ • star T) =
        ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • T := by
      rw [add_smul]
      abel
    rw [hmid]
    have hhalf : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by ring
    rw [hhalf, one_smul]
  refine ⟨c₁ + Complex.I * c₂, ?_⟩
  rw [hdecomp, hc₁, hc₂, smul_smul, ← add_smul]

omit [CompleteSpace H] in
/-- A separating vector for `S''` together with trivial commutant `S' = ℂ·1`
forces `H` to be one-dimensional. -/
lemma isOneDim_of_separatingVNA_trivialCommutant {S : Set (H →L[ℂ] H)} {ξ : H}
    (hξ : ξ ≠ 0) (hsep : SeparatingVNA S ξ) (htriv : TrivialCommutant S) :
    IsOneDim H := by
  have hall : ∀ T : H →L[ℂ] H, T ∈ S.centralizer.centralizer := by
    intro T C hC
    obtain ⟨c, rfl⟩ := htriv C hC
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  let L : Submodule ℂ H := Submodule.span ℂ ({ξ} : Set H)
  have : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton ξ)
  have : CompleteSpace L := L.complete_of_finiteDimensional.completeSpace_coe
  let P : H →L[ℂ] H := 1 - L.starProjection
  have hPξ : P ξ = 0 := by
    have hξL : ξ ∈ L := Submodule.subset_span (Set.mem_singleton ξ)
    have hproj : L.starProjection ξ = ξ := (Submodule.starProjection_eq_self_iff).mpr hξL
    change ξ - L.starProjection ξ = 0
    rw [hproj, sub_self]
  have hP0 : P = 0 := hsep P (hall P) hPξ
  have hproj1 : L.starProjection = 1 := (sub_eq_zero.mp hP0).symm
  refine ⟨ξ, hξ, fun w => ?_⟩
  have hwL : w ∈ L := by
    have := L.starProjection_apply_mem w
    simpa [hproj1] using this
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwL
  exact ⟨c, hc.symm⟩

omit [CompleteSpace H] in
lemma isOneDim_exists_unit (h1 : IsOneDim H) :
    ∃ v : H, ‖v‖ = 1 ∧ ∀ w : H, ∃ c : ℂ, w = c • v := by
  obtain ⟨u, hu, hspan⟩ := h1
  have hnorm_pos : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu
  have hnorm_ne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)
  let v : H := (‖u‖ : ℂ)⁻¹ • u
  refine ⟨v, ?_, ?_⟩
  · dsimp [v]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u),
      inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
  · intro w
    obtain ⟨c, rfl⟩ := hspan w
    refine ⟨c * (‖u‖ : ℂ), ?_⟩
    dsimp [v]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnorm_ne, mul_one]

omit [CompleteSpace H] in
lemma isOneDim_op_eq_zero {v : H} (hspan : ∀ w : H, ∃ c : ℂ, w = c • v)
    (T : H →L[ℂ] H) (hTv : T v = 0) : T = 0 := by
  ext w
  obtain ⟨c, rfl⟩ := hspan w
  simp [hTv]

omit [CompleteSpace H] in
lemma isOneDim_trivialCommutant (S : Set (H →L[ℂ] H)) (h1 : IsOneDim H) :
    TrivialCommutant S := by
  obtain ⟨v, _, hspan⟩ := h1
  intro T _
  obtain ⟨c, hc⟩ := hspan (T v)
  refine ⟨c, ?_⟩
  ext w
  obtain ⟨d, rfl⟩ := hspan w
  simp [hc, smul_smul, mul_comm]

end OperatorHelpers

section StarRepProof

variable {A H : Type} [NonUnitalCStarAlgebra A] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

lemma rep_ne_zero_of_cyclic {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {ξ : H}
    (hξ : ξ ≠ 0) (hc : CyclicRep π ξ) : π ≠ 0 := by
  intro h0
  have hsub : Set.range (fun a : A => π a ξ) ⊆ ({0} : Set H) := by
    rintro _ ⟨a, rfl⟩
    simp [h0]
  have hcl : closure (Set.range fun a : A => π a ξ) ⊆ ({0} : Set H) :=
    closure_minimal hsub isClosed_singleton
  have hmem : ξ ∈ ({0} : Set H) := hcl (hc ξ)
  exact hξ (Set.mem_singleton_iff.mp hmem)

lemma rep_cyclic_of_oneDim {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : π ≠ 0)
    {v : H} (hspan : ∀ w : H, ∃ c : ℂ, w = c • v) :
    CyclicRep π v := by
  have ha0 : ∃ a : A, π a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hπ
    ext a x
    simp [hall a]
  obtain ⟨a₀, ha₀⟩ := ha0
  have hav : π a₀ v ≠ 0 := fun h0 => ha₀ (isOneDim_op_eq_zero hspan (π a₀) h0)
  obtain ⟨lam, hlam⟩ := hspan (π a₀ v)
  have hlam0 : lam ≠ 0 := by
    intro h0
    apply hav
    rw [hlam, h0, zero_smul]
  have hsurj : Function.Surjective (fun a : A => π a v) := by
    intro w
    obtain ⟨c, rfl⟩ := hspan w
    refine ⟨(c * lam⁻¹) • a₀, ?_⟩
    dsimp only
    rw [map_smul, smul_apply, hlam, smul_smul, mul_assoc,
      inv_mul_cancel₀ hlam0, mul_one]
  rw [CyclicRep, Set.range_eq_univ.mpr hsurj]
  exact dense_univ

lemma rep_quasi_inv_cyclic {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {ξ : H}
    (hc : CyclicRep π ξ) {a b : A} {z : ℂ}
    (hright : z • a + b + b * (z • a) = 0) :
    CyclicRep π ((1 + z • π a) ξ) := by
  apply hc.mono
  rintro _ ⟨x, rfl⟩
  refine ⟨x + x * b, ?_⟩
  have halg : (1 + π b) * (1 + z • π a) = 1 := by
    have hmap := congrArg π hright
    simp only [map_add, map_smul, map_mul, map_zero] at hmap
    calc
      (1 + π b) * (1 + z • π a) = 1 + (z • π a + π b + π b * (z • π a)) := by
        simp only [add_mul, mul_add, one_mul, mul_one]
        abel
      _ = 1 := by rw [hmap, add_zero]
  have hxb : π (x + x * b) = π x * (1 + π b) := by
    rw [map_add, map_mul, mul_add, mul_one]
  change (π (x + x * b) * (1 + z • π a)) ξ = π x ξ
  rw [hxb, mul_assoc, halg, mul_one]

lemma rep_isOneDim_of_uniqueRay_alg {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hu : UniqueRay (fun ξ => CyclicRep π ξ ∧ SeparatingAlg π ξ)) :
    π ≠ 0 ∧ IsOneDim H := by
  obtain ⟨ξ, hξ, ⟨hc, hs⟩, huniq⟩ := hu
  refine ⟨rep_ne_zero_of_cyclic hξ hc, ?_⟩
  let L : Submodule ℂ H := Submodule.span ℂ ({ξ} : Set H)
  have hξL : ξ ∈ L := Submodule.subset_span (Set.mem_singleton ξ)
  have horbit : Set.range (fun a : A => π a ξ) ⊆ (L : Set H) := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨z, hz0, b, hleft, hright⟩ := exists_quasi_inv a
    let T : H →L[ℂ] H := 1 + z • π a
    let S : H →L[ℂ] H := 1 + π b
    have hTS : T * S = 1 := by
      have hmap := congrArg π hleft
      simp only [map_add, map_smul, map_mul, map_zero] at hmap
      dsimp [T, S]
      calc
        (1 + z • π a) * (1 + π b) = 1 + (z • π a + π b + (z • π a) * π b) := by
          simp only [add_mul, mul_add, one_mul, mul_one]
          abel
        _ = 1 := by rw [hmap, add_zero]
    have hST : S * T = 1 := by
      have hmap := congrArg π hright
      simp only [map_add, map_smul, map_mul, map_zero] at hmap
      dsimp [T, S]
      calc
        (1 + π b) * (1 + z • π a) = 1 + (z • π a + π b + π b * (z • π a)) := by
          simp only [add_mul, mul_add, one_mul, mul_one]
          abel
        _ = 1 := by rw [hmap, add_zero]
    have hTξ_ne : T ξ ≠ 0 := by
      intro h0
      apply hξ
      calc
        ξ = (S * T) ξ := by rw [hST]; rfl
        _ = S (T ξ) := rfl
        _ = 0 := by rw [h0, map_zero]
    have hTξ_cyc : CyclicRep π (T ξ) := rep_quasi_inv_cyclic hc hright
    have hTξ_sep : SeparatingAlg π (T ξ) := by
      intro x hx
      have h1 : π (x + z • (x * a)) ξ = 0 := by
        have hmul : π (x + z • (x * a)) = π x * T := by
          dsimp [T]
          rw [map_add, map_smul, map_mul, mul_add, mul_one, mul_smul_comm]
        rw [hmul]
        exact hx
      have h2 : π (x + z • (x * a)) = 0 := hs _ h1
      have hmul : π x * T = 0 := by
        dsimp [T]
        rw [mul_add, mul_one, mul_smul_comm]
        simpa [map_add, map_smul, map_mul] using h2
      calc
        π x = π x * (T * S) := by rw [hTS, mul_one]
        _ = (π x * T) * S := by rw [mul_assoc]
        _ = 0 := by rw [hmul, zero_mul]
    obtain ⟨c, _, heq⟩ := huniq (T ξ) hTξ_ne ⟨hTξ_cyc, hTξ_sep⟩
    have hmem : ξ + z • π a ξ ∈ L := by
      have : T ξ = ξ + z • π a ξ := rfl
      rw [← this, heq]
      exact L.smul_mem c hξL
    have hmem2 : z • π a ξ ∈ L := by
      simpa using L.sub_mem hmem hξL
    have hmem3 := L.smul_mem z⁻¹ hmem2
    simpa [inv_smul_smul₀ hz0] using hmem3
  refine ⟨ξ, hξ, fun w => ?_⟩
  have hw : w ∈ L := closure_minimal horbit L.closed_of_finiteDimensional (hc w)
  obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨c, hc'.symm⟩

lemma rep_isOneDim_of_uniqueRay_vna {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (hu : UniqueRay (fun ξ => CyclicRep π ξ ∧ SeparatingVNA (Set.range π) ξ)) :
    π ≠ 0 ∧ IsOneDim H := by
  obtain ⟨ξ, hξ, ⟨hc, hs⟩, huniq⟩ := hu
  refine ⟨rep_ne_zero_of_cyclic hξ hc, ?_⟩
  let L : Submodule ℂ H := Submodule.span ℂ ({ξ} : Set H)
  have hξL : ξ ∈ L := Submodule.subset_span (Set.mem_singleton ξ)
  have horbit : Set.range (fun a : A => π a ξ) ⊆ (L : Set H) := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨z, hz0, b, hleft, hright⟩ := exists_quasi_inv a
    let T : H →L[ℂ] H := 1 + z • π a
    let S : H →L[ℂ] H := 1 + π b
    have hTS : T * S = 1 := by
      have hmap := congrArg π hleft
      simp only [map_add, map_smul, map_mul, map_zero] at hmap
      dsimp [T, S]
      calc
        (1 + z • π a) * (1 + π b) = 1 + (z • π a + π b + (z • π a) * π b) := by
          simp only [add_mul, mul_add, one_mul, mul_one]
          abel
        _ = 1 := by rw [hmap, add_zero]
    have hST : S * T = 1 := by
      have hmap := congrArg π hright
      simp only [map_add, map_smul, map_mul, map_zero] at hmap
      dsimp [T, S]
      calc
        (1 + π b) * (1 + z • π a) = 1 + (z • π a + π b + π b * (z • π a)) := by
          simp only [add_mul, mul_add, one_mul, mul_one]
          abel
        _ = 1 := by rw [hmap, add_zero]
    have hT_mem : T ∈ (Set.range π).centralizer.centralizer :=
      add_mem_centralizer (one_mem_centralizer _)
        (smul_mem_centralizer z (subset_bicommutant (Set.range π) ⟨a, rfl⟩))
    have hTξ_ne : T ξ ≠ 0 := by
      intro h0
      apply hξ
      calc
        ξ = (S * T) ξ := by rw [hST]; rfl
        _ = S (T ξ) := rfl
        _ = 0 := by rw [h0, map_zero]
    have hTξ_cyc : CyclicRep π (T ξ) := rep_quasi_inv_cyclic hc hright
    have hTξ_sep : SeparatingVNA (Set.range π) (T ξ) := by
      intro R hR hRT
      have hRT_zero : R * T = 0 :=
        hs (R * T) (mul_mem_centralizer hR hT_mem) hRT
      calc
        R = R * (T * S) := by rw [hTS, mul_one]
        _ = (R * T) * S := by rw [mul_assoc]
        _ = 0 := by rw [hRT_zero, zero_mul]
    obtain ⟨c, _, heq⟩ := huniq (T ξ) hTξ_ne ⟨hTξ_cyc, hTξ_sep⟩
    have hmem : ξ + z • π a ξ ∈ L := by
      have : T ξ = ξ + z • π a ξ := rfl
      rw [← this, heq]
      exact L.smul_mem c hξL
    have hmem2 : z • π a ξ ∈ L := by
      simpa using L.sub_mem hmem hξL
    have hmem3 := L.smul_mem z⁻¹ hmem2
    simpa [inv_smul_smul₀ hz0] using hmem3
  refine ⟨ξ, hξ, fun w => ?_⟩
  have hw : w ∈ L := closure_minimal horbit L.closed_of_finiteDimensional (hc w)
  obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨c, hc'.symm⟩

lemma rep_isOneDim_of_fixedState {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (h : ∃ ξ : H, ‖ξ‖ = 1 ∧ CyclicRep π ξ ∧ SeparatingVNA (Set.range π) ξ ∧
      ∀ η : H, ‖η‖ = 1 → CyclicRep π η → SeparatingVNA (Set.range π) η →
        (∀ a : A, inner ℂ η (π a η) = inner ℂ ξ (π a ξ)) →
        ∃ c : ℂ, ‖c‖ = 1 ∧ η = c • ξ) :
    π ≠ 0 ∧ IsOneDim H := by
  obtain ⟨ξ, hξ_norm, hc, hsep, huniq⟩ := h
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hξ_norm
    norm_num at hξ_norm
  refine ⟨rep_ne_zero_of_cyclic hξ_ne hc, ?_⟩
  have hstar_closed : ∀ x ∈ Set.range π, star x ∈ Set.range π := by
    rintro _ ⟨a, rfl⟩
    exact ⟨star a, map_star π a⟩
  have hsep_comm : ∀ C ∈ (Set.range π).centralizer, C ξ = 0 → C = 0 := by
    intro C hC hCξ
    have hsub : Set.range (fun a : A => π a ξ) ⊆ (LinearMap.ker C.toLinearMap : Set H) := by
      rintro _ ⟨a, rfl⟩
      show C (π a ξ) = 0
      change (C * π a) ξ = 0
      rw [← hC (π a) ⟨a, rfl⟩]
      change π a (C ξ) = 0
      rw [hCξ, map_zero]
    have hclosed : IsClosed (LinearMap.ker C.toLinearMap : Set H) :=
      isClosed_singleton.preimage C.continuous
    ext w
    exact closure_minimal hsub hclosed (hc w)
  have htriv : TrivialCommutant (Set.range π) := by
    apply trivialCommutant_of_unitary_scalar hstar_closed ⟨ξ, hξ_ne⟩
    intro u hu
    let η : H := (u : H →L[ℂ] H) ξ
    have hη_norm : ‖η‖ = 1 := by
      dsimp [η]
      rw [unitary_norm, hξ_norm]
    have hη_cyc : CyclicRep π η := by
      have hrange : Set.range (fun a : A => π a η) =
          (u : H →L[ℂ] H) '' Set.range (fun a : A => π a ξ) := by
        ext y
        constructor
        · rintro ⟨a, rfl⟩
          refine ⟨π a ξ, ⟨a, rfl⟩, ?_⟩
          change (u : H →L[ℂ] H) (π a ξ) = π a ((u : H →L[ℂ] H) ξ)
          have hcomm := hu (π a) ⟨a, rfl⟩
          exact congrArg (fun T : H →L[ℂ] H => T ξ) hcomm.symm
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
          refine ⟨a, ?_⟩
          change π a ((u : H →L[ℂ] H) ξ) = (u : H →L[ℂ] H) (π a ξ)
          exact congrArg (fun T : H →L[ℂ] H => T ξ) (hu (π a) ⟨a, rfl⟩)
      rw [CyclicRep, hrange]
      have hsurj : Function.Surjective (u : H →L[ℂ] H) := by
        intro y
        refine ⟨star (u : H →L[ℂ] H) y, ?_⟩
        change ((u : H →L[ℂ] H) * star (u : H →L[ℂ] H)) y = y
        rw [(Unitary.mem_iff.mp u.2).2]
        rfl
      intro y
      obtain ⟨x, rfl⟩ := hsurj y
      exact image_closure_subset_closure_image (u : H →L[ℂ] H).continuous ⟨x, hc x, rfl⟩
    have hη_sep : SeparatingVNA (Set.range π) η := unitary_separatingVNA hsep u hu
    have hη_state : ∀ a : A, inner ℂ η (π a η) = inner ℂ ξ (π a ξ) := by
      intro a
      dsimp [η]
      have hcomm : π a ((u : H →L[ℂ] H) ξ) = (u : H →L[ℂ] H) (π a ξ) :=
        congrArg (fun T : H →L[ℂ] H => T ξ) (hu (π a) ⟨a, rfl⟩)
      rw [hcomm, unitary_inner]
    obtain ⟨c, _, heq⟩ := huniq η hη_norm hη_cyc hη_sep hη_state
    refine ⟨c, ?_⟩
    have hzero : (u : H →L[ℂ] H) - c • (1 : H →L[ℂ] H) = 0 := by
      apply hsep_comm
      · exact sub_mem_centralizer hu (smul_mem_centralizer c (one_mem_centralizer _))
      · change (u : H →L[ℂ] H) ξ - c • ξ = 0
        exact sub_eq_zero.mpr heq
    exact sub_eq_zero.mp hzero
  exact isOneDim_of_separatingVNA_trivialCommutant hξ_ne hsep htriv

end StarRepProof

section UnitaryRepProof

variable {G H : Type} [Group G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

lemma unitary_cyclic_of_oneDim (U : G →* unitary (H →L[ℂ] H))
    {v : H} (hspan : ∀ w : H, ∃ c : ℂ, w = c • v) :
    CyclicUnitary U v := by
  have hv_mem : v ∈ Submodule.span ℂ (Set.range fun g : G => (U g : H →L[ℂ] H) v) := by
    apply Submodule.subset_span
    refine ⟨1, ?_⟩
    simp
  have huniv : (Submodule.span ℂ (Set.range fun g : G => (U g : H →L[ℂ] H) v) : Set H) =
      Set.univ := by
    ext w
    simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
    obtain ⟨c, rfl⟩ := hspan w
    exact Submodule.smul_mem _ c hv_mem
  rw [CyclicUnitary, huniv]
  exact dense_univ

lemma unitary_mul_cyclic (U : G →* unitary (H →L[ℂ] H)) {ξ : H}
    (hc : CyclicUnitary U ξ) (g : G) :
    CyclicUnitary U ((U g : H →L[ℂ] H) ξ) := by
  have hrange : (Set.range fun h : G => (U h : H →L[ℂ] H) ((U g : H →L[ℂ] H) ξ)) =
      (Set.range fun k : G => (U k : H →L[ℂ] H) ξ) := by
    ext y
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨h * g, ?_⟩
      simp [map_mul]
    · rintro ⟨k, rfl⟩
      refine ⟨k * g⁻¹, ?_⟩
      have h1 : (U (k * g⁻¹) : H →L[ℂ] H) * (U g : H →L[ℂ] H) = (U k : H →L[ℂ] H) := by
        have h2 : U (k * g⁻¹) * U g = U k := by rw [← map_mul, inv_mul_cancel_right]
        exact congrArg Subtype.val h2
      exact congrArg (fun T : H →L[ℂ] H => T ξ) h1
  rw [CyclicUnitary, hrange]
  exact hc

lemma unitary_isOneDim_of_uniqueRay_alg {U : G →* unitary (H →L[ℂ] H)}
    (hu : UniqueRay (fun ξ => CyclicUnitary U ξ ∧ SeparatingUnitaryAlg U ξ)) :
    IsOneDim H := by
  obtain ⟨ξ, hξ, ⟨hc, hs⟩, huniq⟩ := hu
  let L : Submodule ℂ H := Submodule.span ℂ ({ξ} : Set H)
  have hξL : ξ ∈ L := Submodule.subset_span (Set.mem_singleton ξ)
  have horbit : Set.range (fun g : G => (U g : H →L[ℂ] H) ξ) ⊆ (L : Set H) := by
    rintro _ ⟨g, rfl⟩
    let η : H := (U g : H →L[ℂ] H) ξ
    have hη_ne : η ≠ 0 := by
      intro h0
      apply hξ
      have h1 : (U g⁻¹ : H →L[ℂ] H) * (U g : H →L[ℂ] H) = 1 := by
        have h2 : U g⁻¹ * U g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        exact congrArg Subtype.val h2
      calc
        ξ = ((U g⁻¹ : H →L[ℂ] H) * (U g : H →L[ℂ] H)) ξ := by rw [h1]; rfl
        _ = (U g⁻¹ : H →L[ℂ] H) η := rfl
        _ = 0 := by rw [h0, map_zero]
    have hη_cyc : CyclicUnitary U η := unitary_mul_cyclic U hc g
    have hη_sep : SeparatingUnitaryAlg U η := by
      intro T hT hTη
      have hTg_mem : T * (U g : H →L[ℂ] H) ∈ Submodule.span ℂ (unitaryOps U) := by
        clear hTη
        induction hT using Submodule.span_induction with
        | mem x hx =>
            obtain ⟨h, rfl⟩ := hx
            apply Submodule.subset_span
            refine ⟨h * g, ?_⟩
            simp [map_mul]
        | zero =>
            rw [zero_mul]
            exact Submodule.zero_mem _
        | add x y _ _ hx hy =>
            rw [add_mul]
            exact Submodule.add_mem _ hx hy
        | smul c x _ hx =>
            rw [smul_mul_assoc]
            exact Submodule.smul_mem _ c hx
      have hTg_zero : T * (U g : H →L[ℂ] H) = 0 := hs _ hTg_mem hTη
      have hginv : (U g : H →L[ℂ] H) * (U g⁻¹ : H →L[ℂ] H) = 1 := by
        have h2 : U g * U g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        exact congrArg Subtype.val h2
      calc
        T = T * ((U g : H →L[ℂ] H) * (U g⁻¹ : H →L[ℂ] H)) := by rw [hginv, mul_one]
        _ = (T * (U g : H →L[ℂ] H)) * (U g⁻¹ : H →L[ℂ] H) := by rw [mul_assoc]
        _ = 0 := by rw [hTg_zero, zero_mul]
    obtain ⟨c, _, heq⟩ := huniq η hη_ne ⟨hη_cyc, hη_sep⟩
    change η ∈ L
    rw [heq]
    exact L.smul_mem c hξL
  have hspan_le : Submodule.span ℂ (Set.range fun g : G => (U g : H →L[ℂ] H) ξ) ≤ L :=
    Submodule.span_le.mpr horbit
  refine ⟨ξ, hξ, fun w => ?_⟩
  have hw : w ∈ L := closure_minimal hspan_le L.closed_of_finiteDimensional (hc w)
  obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨c, hc'.symm⟩

lemma unitary_isOneDim_of_uniqueRay_vna {U : G →* unitary (H →L[ℂ] H)}
    (hu : UniqueRay (fun ξ => CyclicUnitary U ξ ∧ SeparatingVNA (unitaryOps U) ξ)) :
    IsOneDim H := by
  obtain ⟨ξ, hξ, ⟨hc, hs⟩, huniq⟩ := hu
  let L : Submodule ℂ H := Submodule.span ℂ ({ξ} : Set H)
  have hξL : ξ ∈ L := Submodule.subset_span (Set.mem_singleton ξ)
  have horbit : Set.range (fun g : G => (U g : H →L[ℂ] H) ξ) ⊆ (L : Set H) := by
    rintro _ ⟨g, rfl⟩
    let η : H := (U g : H →L[ℂ] H) ξ
    have hη_ne : η ≠ 0 := by
      intro h0
      apply hξ
      have h1 : (U g⁻¹ : H →L[ℂ] H) * (U g : H →L[ℂ] H) = 1 := by
        have h2 : U g⁻¹ * U g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        exact congrArg Subtype.val h2
      calc
        ξ = ((U g⁻¹ : H →L[ℂ] H) * (U g : H →L[ℂ] H)) ξ := by rw [h1]; rfl
        _ = (U g⁻¹ : H →L[ℂ] H) η := rfl
        _ = 0 := by rw [h0, map_zero]
    have hη_cyc : CyclicUnitary U η := unitary_mul_cyclic U hc g
    have hη_sep : SeparatingVNA (unitaryOps U) η := by
      intro T hT hTη
      have hUg_mem : (U g : H →L[ℂ] H) ∈ (unitaryOps U).centralizer.centralizer :=
        subset_bicommutant (unitaryOps U) ⟨g, rfl⟩
      have hTg_zero : T * (U g : H →L[ℂ] H) = 0 :=
        hs (T * (U g : H →L[ℂ] H)) (mul_mem_centralizer hT hUg_mem) hTη
      have hginv : (U g : H →L[ℂ] H) * (U g⁻¹ : H →L[ℂ] H) = 1 := by
        have h2 : U g * U g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        exact congrArg Subtype.val h2
      calc
        T = T * ((U g : H →L[ℂ] H) * (U g⁻¹ : H →L[ℂ] H)) := by rw [hginv, mul_one]
        _ = (T * (U g : H →L[ℂ] H)) * (U g⁻¹ : H →L[ℂ] H) := by rw [mul_assoc]
        _ = 0 := by rw [hTg_zero, zero_mul]
    obtain ⟨c, _, heq⟩ := huniq η hη_ne ⟨hη_cyc, hη_sep⟩
    change η ∈ L
    rw [heq]
    exact L.smul_mem c hξL
  have hspan_le : Submodule.span ℂ (Set.range fun g : G => (U g : H →L[ℂ] H) ξ) ≤ L :=
    Submodule.span_le.mpr horbit
  refine ⟨ξ, hξ, fun w => ?_⟩
  have hw : w ∈ L := closure_minimal hspan_le L.closed_of_finiteDimensional (hc w)
  obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨c, hc'.symm⟩

lemma unitary_isOneDim_of_fixedState {U : G →* unitary (H →L[ℂ] H)}
    (h : ∃ ξ : H, ‖ξ‖ = 1 ∧ CyclicUnitary U ξ ∧ SeparatingVNA (unitaryOps U) ξ ∧
      ∀ η : H, ‖η‖ = 1 → CyclicUnitary U η → SeparatingVNA (unitaryOps U) η →
        (∀ g : G, inner ℂ η ((U g : H →L[ℂ] H) η) =
          inner ℂ ξ ((U g : H →L[ℂ] H) ξ)) →
        ∃ c : ℂ, ‖c‖ = 1 ∧ η = c • ξ) :
    IsOneDim H := by
  obtain ⟨ξ, hξ_norm, hc, hsep, huniq⟩ := h
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hξ_norm
    norm_num at hξ_norm
  have hstar_closed : ∀ x ∈ unitaryOps U, star x ∈ unitaryOps U := by
    rintro _ ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    have h1 : (U g⁻¹ : H →L[ℂ] H) * (U g : H →L[ℂ] H) = 1 := by
      have h2 : U g⁻¹ * U g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      exact congrArg Subtype.val h2
    have h2 : (U g : H →L[ℂ] H) * star (U g : H →L[ℂ] H) = 1 :=
      (Unitary.mem_iff.mp (U g).2).2
    calc
      (U g⁻¹ : H →L[ℂ] H) = (U g⁻¹ : H →L[ℂ] H) * ((U g : H →L[ℂ] H) * star (U g : H →L[ℂ] H)) := by
        rw [h2, mul_one]
      _ = ((U g⁻¹ : H →L[ℂ] H) * (U g : H →L[ℂ] H)) * star (U g : H →L[ℂ] H) := by
        rw [mul_assoc]
      _ = star (U g : H →L[ℂ] H) := by rw [h1, one_mul]
  have hsep_comm : ∀ C ∈ (unitaryOps U).centralizer, C ξ = 0 → C = 0 := by
    intro C hC hCξ
    have hsub : Submodule.span ℂ (Set.range fun g : G => (U g : H →L[ℂ] H) ξ) ≤
        LinearMap.ker C.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      show C ((U g : H →L[ℂ] H) ξ) = 0
      change (C * (U g : H →L[ℂ] H)) ξ = 0
      rw [← hC (U g : H →L[ℂ] H) ⟨g, rfl⟩]
      change (U g : H →L[ℂ] H) (C ξ) = 0
      rw [hCξ, map_zero]
    have hclosed : IsClosed (LinearMap.ker C.toLinearMap : Set H) :=
      isClosed_singleton.preimage C.continuous
    ext w
    exact closure_minimal hsub hclosed (hc w)
  have htriv : TrivialCommutant (unitaryOps U) := by
    apply trivialCommutant_of_unitary_scalar hstar_closed ⟨ξ, hξ_ne⟩
    intro u hu
    let η : H := (u : H →L[ℂ] H) ξ
    have hη_norm : ‖η‖ = 1 := by
      dsimp [η]
      rw [unitary_norm, hξ_norm]
    have hη_cyc : CyclicUnitary U η := by
      have hrange : Set.range (fun g : G => (U g : H →L[ℂ] H) η) =
          (u : H →L[ℂ] H) '' Set.range (fun g : G => (U g : H →L[ℂ] H) ξ) := by
        ext y
        constructor
        · rintro ⟨g, rfl⟩
          refine ⟨(U g : H →L[ℂ] H) ξ, ⟨g, rfl⟩, ?_⟩
          exact congrArg (fun T : H →L[ℂ] H => T ξ) (hu (U g : H →L[ℂ] H) ⟨g, rfl⟩).symm
        · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
          refine ⟨g, ?_⟩
          exact congrArg (fun T : H →L[ℂ] H => T ξ) (hu (U g : H →L[ℂ] H) ⟨g, rfl⟩)
      have hspan_eq : (Submodule.span ℂ (Set.range fun g : G => (U g : H →L[ℂ] H) η) : Set H) =
          (u : H →L[ℂ] H) '' (Submodule.span ℂ (Set.range fun g : G => (U g : H →L[ℂ] H) ξ) : Set H) := by
        rw [hrange]
        have hmap := Submodule.map_span (u : H →L[ℂ] H).toLinearMap
          (Set.range fun g : G => (U g : H →L[ℂ] H) ξ)
        exact congrArg SetLike.coe hmap.symm
      rw [CyclicUnitary, hspan_eq]
      have hsurj : Function.Surjective (u : H →L[ℂ] H) := by
        intro y
        refine ⟨star (u : H →L[ℂ] H) y, ?_⟩
        change ((u : H →L[ℂ] H) * star (u : H →L[ℂ] H)) y = y
        rw [(Unitary.mem_iff.mp u.2).2]
        rfl
      intro y
      obtain ⟨x, rfl⟩ := hsurj y
      exact image_closure_subset_closure_image (u : H →L[ℂ] H).continuous ⟨x, hc x, rfl⟩
    have hη_sep : SeparatingVNA (unitaryOps U) η := unitary_separatingVNA hsep u hu
    have hη_state : ∀ g : G, inner ℂ η ((U g : H →L[ℂ] H) η) =
        inner ℂ ξ ((U g : H →L[ℂ] H) ξ) := by
      intro g
      dsimp [η]
      have hcomm : (U g : H →L[ℂ] H) ((u : H →L[ℂ] H) ξ) =
          (u : H →L[ℂ] H) ((U g : H →L[ℂ] H) ξ) :=
        congrArg (fun T : H →L[ℂ] H => T ξ) (hu (U g : H →L[ℂ] H) ⟨g, rfl⟩)
      rw [hcomm, unitary_inner]
    obtain ⟨c, _, heq⟩ := huniq η hη_norm hη_cyc hη_sep hη_state
    refine ⟨c, ?_⟩
    have hzero : (u : H →L[ℂ] H) - c • (1 : H →L[ℂ] H) = 0 := by
      apply hsep_comm
      · exact sub_mem_centralizer hu (smul_mem_centralizer c (one_mem_centralizer _))
      · change (u : H →L[ℂ] H) ξ - c • ξ = 0
        exact sub_eq_zero.mpr heq
    exact sub_eq_zero.mp hzero
  exact isOneDim_of_separatingVNA_trivialCommutant hξ_ne hsep htriv

end UnitaryRepProof

end OMA.P_mo_273758_c3

open OMA.P_mo_273758_c3

theorem OMA.solution : type_of% @OMA.S_mo_273758_c3.main := by
  constructor
  · intro A H _ _ _ _ π
    refine ⟨⟨rep_isOneDim_of_uniqueRay_alg, ?_⟩,
      ⟨rep_isOneDim_of_uniqueRay_vna, ?_⟩,
      ⟨rep_isOneDim_of_fixedState, ?_⟩,
      ⟨?_, ?_⟩⟩
    · rintro ⟨hπ, ⟨v, hv, hspan⟩⟩
      refine ⟨v, hv, ⟨rep_cyclic_of_oneDim hπ hspan,
        fun a ha => isOneDim_op_eq_zero hspan (π a) ha⟩, ?_⟩
      intro η hη _
      obtain ⟨c, hc⟩ := hspan η
      exact ⟨c, fun h0 => hη (by rw [hc, h0, zero_smul]), hc⟩
    · rintro ⟨hπ, ⟨v, hv, hspan⟩⟩
      refine ⟨v, hv, ⟨rep_cyclic_of_oneDim hπ hspan,
        fun T _ hTv => isOneDim_op_eq_zero hspan T hTv⟩, ?_⟩
      intro η hη _
      obtain ⟨c, hc⟩ := hspan η
      exact ⟨c, fun h0 => hη (by rw [hc, h0, zero_smul]), hc⟩
    · rintro ⟨hπ, h1⟩
      obtain ⟨v, hv_norm, hspan⟩ := isOneDim_exists_unit h1
      refine ⟨v, hv_norm, rep_cyclic_of_oneDim hπ hspan,
        fun T _ hTv => isOneDim_op_eq_zero hspan T hTv, ?_⟩
      intro η hη_norm _ _ _
      obtain ⟨c, hc⟩ := hspan η
      refine ⟨c, ?_, hc⟩
      have h1' : ‖η‖ = ‖c‖ * ‖v‖ := by rw [hc, norm_smul]
      rw [hη_norm, hv_norm, mul_one] at h1'
      exact h1'.symm
    · rintro ⟨⟨ξ, hξ, hc, hsep⟩, htriv⟩
      exact ⟨rep_ne_zero_of_cyclic hξ hc,
        isOneDim_of_separatingVNA_trivialCommutant hξ hsep htriv⟩
    · rintro ⟨hπ, h1⟩
      obtain ⟨v, hv, hspan⟩ := h1
      refine ⟨⟨v, hv, rep_cyclic_of_oneDim hπ hspan,
        fun T _ hTv => isOneDim_op_eq_zero hspan T hTv⟩,
        isOneDim_trivialCommutant (Set.range π) ⟨v, hv, hspan⟩⟩
  · intro G H _ _ _ _ U
    refine ⟨⟨unitary_isOneDim_of_uniqueRay_alg, ?_⟩,
      ⟨unitary_isOneDim_of_uniqueRay_vna, ?_⟩,
      ⟨unitary_isOneDim_of_fixedState, ?_⟩,
      ⟨?_, ?_⟩⟩
    · rintro ⟨v, hv, hspan⟩
      refine ⟨v, hv, ⟨unitary_cyclic_of_oneDim U hspan,
        fun T _ hTv => isOneDim_op_eq_zero hspan T hTv⟩, ?_⟩
      intro η hη _
      obtain ⟨c, hc⟩ := hspan η
      exact ⟨c, fun h0 => hη (by rw [hc, h0, zero_smul]), hc⟩
    · rintro ⟨v, hv, hspan⟩
      refine ⟨v, hv, ⟨unitary_cyclic_of_oneDim U hspan,
        fun T _ hTv => isOneDim_op_eq_zero hspan T hTv⟩, ?_⟩
      intro η hη _
      obtain ⟨c, hc⟩ := hspan η
      exact ⟨c, fun h0 => hη (by rw [hc, h0, zero_smul]), hc⟩
    · intro h1
      obtain ⟨v, hv_norm, hspan⟩ := isOneDim_exists_unit h1
      refine ⟨v, hv_norm, unitary_cyclic_of_oneDim U hspan,
        fun T _ hTv => isOneDim_op_eq_zero hspan T hTv, ?_⟩
      intro η hη_norm _ _ _
      obtain ⟨c, hc⟩ := hspan η
      refine ⟨c, ?_, hc⟩
      have h1' : ‖η‖ = ‖c‖ * ‖v‖ := by rw [hc, norm_smul]
      rw [hη_norm, hv_norm, mul_one] at h1'
      exact h1'.symm
    · rintro ⟨⟨ξ, hξ, _, hsep⟩, htriv⟩
      exact isOneDim_of_separatingVNA_trivialCommutant hξ hsep htriv
    · intro h1
      obtain ⟨v, hv, hspan⟩ := h1
      refine ⟨⟨v, hv, unitary_cyclic_of_oneDim U hspan,
        fun T _ hTv => isOneDim_op_eq_zero hspan T hTv⟩,
        isOneDim_trivialCommutant (unitaryOps U) ⟨v, hv, hspan⟩⟩
