import OMAStatements.S_arxiv_2311_03234_c2

open OMA.S_arxiv_2311_03234_c2

namespace OMA.P_arxiv_2311_03234_c2
open PowerSeries


theorem eq_zero_of_dvd (f : PowerSeries ℚ) (h : ∀ k : ℕ, (X : PowerSeries ℚ) ^ k ∣ f) : f = 0 := by
  ext n
  have := (PowerSeries.X_pow_dvd_iff.1 (h (n+1))) n (Nat.lt_succ_self n)
  simpa using this

set_option maxHeartbeats 1000000 in
theorem quadKF {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra (PowerSeries ℚ) F]
    [IsFractionRing (PowerSeries ℚ) F] [Algebra (Polynomial ℚ) K] [Algebra (Polynomial ℚ) F]
    [IsScalarTower (Polynomial ℚ) K F] [IsScalarTower (Polynomial ℚ) (PowerSeries ℚ) F]
    {Q σ : Type} [Fintype Q] [DecidableEq Q] [Fintype σ] (p : σ → ℚ)
    (τ : Q → σ → Q) (m : Q → σ → ℕ) (g : Q → Q → PowerSeries ℚ)
    (hg : ∀ q q', g q q' = X * ∑ s, C (p s) * (if m q s = 0 then (if τ q s = q' then 1 else 0)
      else if m q s = 1 then g (τ q s) q' else ∑ r, g (τ q s) r * g r q')) :
    ∀ q q', IsAlgebraic K (algebraMap (PowerSeries ℚ) F (g q q')) := by
  classical
  let ι : PowerSeries ℚ →+* F := algebraMap (PowerSeries ℚ) F
  have ιinj : Function.Injective ι := IsFractionRing.injective (PowerSeries ℚ) F
  let S : Set F := Set.range (fun i : Q × Q => ι (g i.1 i.2))
  let E := IntermediateField.adjoin K S
  have hfg : E.FG := IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  have : Algebra.EssFiniteType K E := IntermediateField.essFiniteType_iff.2 hfg
  let γ : Q → Q → E := fun q q' => ⟨ι (g q q'), IntermediateField.subset_adjoin _ _ ⟨(q,q'),rfl⟩⟩
  let D := KaehlerDifferential.D K E
  let kk : Polynomial ℚ → E := fun f => algebraMap K E (algebraMap (Polynomial ℚ) K f)
  have hkk : ∀ f : Polynomial ℚ, ((kk f : E) : F) = ι (f : PowerSeries ℚ) := by
    intro f
    have h1 : ((kk f : E) : F) = algebraMap K F (algebraMap (Polynomial ℚ) K f) := rfl
    rw [h1, ← IsScalarTower.algebraMap_apply (Polynomial ℚ) K F,
      IsScalarTower.algebraMap_apply (Polynomial ℚ) (PowerSeries ℚ) F]
    rfl
  have key : ∀ q q', D (γ q q') = 0 := by
    intro q0 q0'
    rw [← Module.forall_dual_apply_eq_zero_iff E]
    intro φ
    let δ : E →+ F := (algebraMap E F : E →+* F).toAddMonoidHom.comp
      (φ.toAddMonoidHom.comp (D : E →ₗ[K] _).toAddMonoidHom)
    have hδ : ∀ z, δ z = ((φ (D z) : E) : F) := fun z => rfl
    have δmul : ∀ a b : E, δ (a * b) = (a : F) * δ b + (b : F) * δ a := by
      intro a b
      rw [hδ, hδ, hδ, Derivation.leibniz, map_add, map_smul, map_smul]
      simp
    have δK : ∀ f, δ (kk f) = 0 := by
      intro f
      rw [hδ, show D (kk f) = 0 from Derivation.map_algebraMap _ _]
      simp
    have δ1 : δ 1 = 0 := by rw [hδ, Derivation.map_one_eq_zero]; simp
    have eqγ : ∀ q q', γ q q' = kk Polynomial.X * ∑ s, kk (Polynomial.C (p s)) *
        (if m q s = 0 then (if τ q s = q' then 1 else 0)
          else if m q s = 1 then γ (τ q s) q' else ∑ r, γ (τ q s) r * γ r q') := by
      intro q q'
      apply Subtype.ext
      have h0 : ((γ q q' : E) : F) = ι (g q q') := rfl
      rw [h0, hg q q', map_mul, map_sum, IntermediateField.coe_mul, IntermediateField.coe_sum, hkk,
        Polynomial.coe_X]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      rw [map_mul, IntermediateField.coe_mul, hkk, Polynomial.coe_C]
      congr 1
      split_ifs
      · simp
      · simp
      · rfl
      · rw [map_sum, IntermediateField.coe_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [map_mul, IntermediateField.coe_mul]
    have eq1 : ∀ q q', δ (γ q q') = ι X * ∑ s, ι (C (p s)) *
        (if m q s = 0 then 0 else if m q s = 1 then δ (γ (τ q s) q')
          else ∑ r, (ι (g (τ q s) r) * δ (γ r q') + ι (g r q') * δ (γ (τ q s) r))) := by
      intro q q'
      conv_lhs => rw [eqγ q q']
      rw [δmul, δK, mul_zero, add_zero, hkk, Polynomial.coe_X, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      rw [δmul, δK, mul_zero, add_zero, hkk, Polynomial.coe_C]
      congr 1
      split_ifs
      · exact δ1
      · exact map_zero δ
      · rfl
      · rw [map_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [δmul]
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors (PowerSeries ℚ)) (fun i : Q × Q => δ (γ i.1 i.2))
    have hb' : ∀ q q', ∃ v, ι v = ι (b : PowerSeries ℚ) * δ (γ q q') := by
      intro q q'
      obtain ⟨v, hv⟩ := hb (q, q')
      refine ⟨v, hv.trans ?_⟩
      exact Algebra.smul_def _ _
    choose v hv using hb'
    have eqv : ∀ q q', v q q' = X * ∑ s, C (p s) *
        (if m q s = 0 then 0 else if m q s = 1 then v (τ q s) q'
          else ∑ r, (g (τ q s) r * v r q' + g r q' * v (τ q s) r)) := by
      intro q q'
      apply ιinj
      rw [hv, eq1, map_mul, map_sum, mul_left_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      rw [map_mul, mul_left_comm]
      congr 1
      split_ifs
      · simp
      · rw [hv]
      · rw [map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [map_add, map_mul, map_mul, hv, hv]
        ring
    have hdvd : ∀ k : ℕ, ∀ q q', (X : PowerSeries ℚ) ^ k ∣ v q q' := by
      intro k
      induction k with
      | zero => intro q q'; simp
      | succ k ih =>
        intro q q'
        rw [eqv q q', pow_succ']
        apply mul_dvd_mul_left
        apply Finset.dvd_sum
        intro s _
        apply Dvd.dvd.mul_left
        split_ifs
        · exact dvd_zero _
        · exact ih _ _
        · apply Finset.dvd_sum
          intro r _
          exact dvd_add ((ih _ _).mul_left _) ((ih _ _).mul_left _)
    have hv0 : v q0 q0' = 0 := eq_zero_of_dvd _ (fun k => hdvd k q0 q0')
    have h2 := hv q0 q0'
    rw [hv0, map_zero] at h2
    have hb0 : ι (b : PowerSeries ℚ) ≠ 0 := by
      intro h
      exact nonZeroDivisors.coe_ne_zero b (ιinj (by rw [h, map_zero]))
    have h3 : δ (γ q0 q0') = 0 := (mul_eq_zero.1 h2.symm).resolve_left hb0
    rw [hδ] at h3
    exact_mod_cast h3
  have all0 : ∀ z : E, D z = 0 := by
    rintro ⟨z, hz⟩
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨q, q'⟩, rfl⟩ := hx
      exact key q q'
    | algebraMap x => exact Derivation.map_algebraMap D x
    | add x y hx hy h1 h2 =>
      have : (⟨x + y, add_mem hx hy⟩ : E) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, h1, h2, add_zero]
    | inv x hx h1 =>
      have : (⟨x⁻¹, inv_mem hx⟩ : E) = (⟨x, hx⟩ : E)⁻¹ := rfl
      rw [this, Derivation.leibniz_inv, h1, smul_zero]
    | mul x y hx hy h1 h2 =>
      have : (⟨x * y, mul_mem hx hy⟩ : E) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [this, Derivation.leibniz, h1, h2, smul_zero, smul_zero, add_zero]
  have hsub : Subsingleton (Ω[E⁄K]) := by
    have htop := KaehlerDifferential.span_range_derivation K E
    have : Set.range (KaehlerDifferential.D K E) ⊆ {0} := by
      rintro _ ⟨z, rfl⟩
      exact all0 z
    have h2 : (⊤ : Submodule E (Ω[E⁄K])) ≤ ⊥ := by
      rw [← htop, Submodule.span_le]
      intro x hx
      exact this hx
    exact (Submodule.subsingleton_iff E).1 (subsingleton_of_bot_eq_top (bot_le.antisymm h2))
  have : Algebra.FormallyUnramified K E := ⟨hsub⟩
  have hsep : Algebra.IsSeparable K E := (Algebra.FormallyUnramified.iff_isSeparable K E).1 inferInstance
  have : Algebra.IsAlgebraic K E := Algebra.IsSeparable.isAlgebraic K E
  intro q q'
  have h1 : IsAlgebraic K (γ q q') := Algebra.IsAlgebraic.isAlgebraic _
  exact h1.algebraMap (A := F)

theorem quad {Q σ : Type} [Fintype Q] [DecidableEq Q] [Fintype σ] (p : σ → ℚ)
    (τ : Q → σ → Q) (m : Q → σ → ℕ) (g : Q → Q → PowerSeries ℚ)
    (hg : ∀ q q', g q q' = X * ∑ s, C (p s) * (if m q s = 0 then (if τ q s = q' then 1 else 0)
      else if m q s = 1 then g (τ q s) q' else ∑ r, g (τ q s) r * g r q')) :
    ∀ q q', IsAlgebraic (Polynomial ℚ) (g q q') := by
  let F := FractionRing (PowerSeries ℚ)
  have ιinj : Function.Injective (algebraMap (PowerSeries ℚ) F) := IsFractionRing.injective (PowerSeries ℚ) F
  have hinj : Function.Injective (algebraMap (Polynomial ℚ) F) := by
    rw [IsScalarTower.algebraMap_eq (Polynomial ℚ) (PowerSeries ℚ) F]
    exact ιinj.comp (Polynomial.coe_injective ℚ)
  have : FaithfulSMul (Polynomial ℚ) F := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  let K := FractionRing (Polynomial ℚ)
  let _ : Algebra K F := FractionRing.liftAlgebra (Polynomial ℚ) F
  have : IsScalarTower (Polynomial ℚ) K F := FractionRing.isScalarTower_liftAlgebra (Polynomial ℚ) F
  intro q q'
  have h2 := quadKF (K := K) (F := F) p τ m g hg q q'
  have h3 := (IsFractionRing.isAlgebraic_iff (Polynomial ℚ) K F).2 h2
  exact (isAlgebraic_algebraMap_iff ιinj).1 h3

/-- the subalgebra of algebraic series -/
noncomputable abbrev AA : Subalgebra (Polynomial ℚ) (PowerSeries ℚ) :=
  Subalgebra.algebraicClosure (Polynomial ℚ) (PowerSeries ℚ)

theorem X_mem : (X : PowerSeries ℚ) ∈ AA := by
  have := AA.algebraMap_mem (Polynomial.X)
  have h : algebraMap (Polynomial ℚ) (PowerSeries ℚ) Polynomial.X = X := Polynomial.coe_X
  rwa [h] at this

theorem C_mem (c : ℚ) : (C c : PowerSeries ℚ) ∈ AA := by
  have := AA.algebraMap_mem (Polynomial.C c)
  have h : algebraMap (Polynomial ℚ) (PowerSeries ℚ) (Polynomial.C c) = C c := Polynomial.coe_C c
  rwa [h] at this

theorem cancel {d x : PowerSeries ℚ} (hd : d ∈ AA) (h0 : d ≠ 0) (h : d * x ∈ AA) : x ∈ AA := by
  have hd' : IsAlgebraic (Polynomial ℚ) d := hd
  have h' : IsAlgebraic (Polynomial ℚ) (d * x) := h
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero h0) hd' h'

theorem lin {ι : Type} [Fintype ι] [DecidableEq ι] (N : ι → ι → PowerSeries ℚ) (b d : ι → PowerSeries ℚ)
    (hN : ∀ i j, N i j ∈ AA) (hb : ∀ i, b i ∈ AA)
    (h : ∀ i, d i = b i + X * ∑ j, N i j * d j) : ∀ i, d i ∈ AA := by
  let M' : Matrix ι ι AA := 1 - (⟨X, X_mem⟩ : AA) • Matrix.of (fun i j => (⟨N i j, hN i j⟩ : AA))
  let f : AA →+* PowerSeries ℚ := AA.val.toRingHom
  let M : Matrix ι ι (PowerSeries ℚ) := f.mapMatrix M'
  have hMe : M = 1 - (X : PowerSeries ℚ) • Matrix.of N := by
    change f.mapMatrix M' = _
    rw [map_sub, map_one]
    congr 1
  have hM : M.mulVec d = b := by
    rw [hMe, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    funext i
    have := h i
    simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, smul_eq_mul]
    rw [sub_eq_iff_eq_add]
    exact this
  have h1 : M.det • d = M.adjugate.mulVec b := by
    rw [← hM, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hdet : M.det ∈ AA := by
    have : M.det = f M'.det := (RingHom.map_det f M').symm
    rw [this]; exact (M'.det).2
  have hadj : ∀ i j, M.adjugate i j ∈ AA := by
    intro i j
    have : M.adjugate = f.mapMatrix M'.adjugate := (RingHom.map_adjugate f M').symm
    rw [this]; exact (M'.adjugate i j).2
  have hne : M.det ≠ 0 := by
    intro h0
    have h2 : (constantCoeff (R := ℚ)) M.det = 1 := by
      rw [RingHom.map_det, hMe, map_sub, map_one]
      have : (constantCoeff (R := ℚ)).mapMatrix ((X : PowerSeries ℚ) • Matrix.of N) = 0 := by
        ext i j
        simp
      rw [this, sub_zero, Matrix.det_one]
    rw [h0, map_zero] at h2
    exact zero_ne_one h2
  intro i
  apply cancel hdet hne
  have h3 := congrFun h1 i
  simp only [Pi.smul_apply, smul_eq_mul] at h3
  rw [h3]
  exact Subalgebra.sum_mem _ (fun j _ => mul_mem (hadj i j) (hb j))

theorem linm {Q σ : Type} [Fintype Q] [DecidableEq Q] [Fintype σ] (c : Q → σ → PowerSeries ℚ)
    (f : Q → σ → Q) (b d : Q → PowerSeries ℚ) (hc : ∀ q s, c q s ∈ AA) (hb : ∀ i, b i ∈ AA)
    (h : ∀ i, d i = b i + X * ∑ s, c i s * d (f i s)) : ∀ i, d i ∈ AA := by
  apply lin (fun i j => ∑ s, c i s * if f i s = j then 1 else 0) b d _ hb
  · intro i
    rw [h i]
    congr 2
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp [mul_assoc]
  · intro i j
    apply Subalgebra.sum_mem
    intro s _
    apply mul_mem (hc i s)
    split_ifs
    · exact one_mem _
    · exact zero_mem _

/-- coefficients of the generating function of a weighted machine -/
noncomputable def cf {Ω σ : Type} [Fintype σ] (p : σ → ℚ) (st : Ω → σ → Ω) (b : Ω → PowerSeries ℚ) :
    ℕ → Ω → ℚ
  | 0, ω => coeff 0 (b ω)
  | n+1, ω => coeff (n+1) (b ω) + ∑ s, p s * cf p st b n (st ω s)

noncomputable def Sol {Ω σ : Type} [Fintype σ] (p : σ → ℚ) (st : Ω → σ → Ω) (b : Ω → PowerSeries ℚ)
    (ω : Ω) : PowerSeries ℚ := PowerSeries.mk (fun n => cf p st b n ω)

theorem sol_eq {Ω σ : Type} [Fintype σ] (p : σ → ℚ) (st : Ω → σ → Ω) (b : Ω → PowerSeries ℚ) (ω : Ω) :
    Sol p st b ω = b ω + X * ∑ s, C (p s) * Sol p st b (st ω s) := by
  ext n
  cases n with
  | zero => simp [Sol, cf]
  | succ n => simp [Sol, cf, coeff_succ_X_mul]

theorem rel_uniq {Ω1 Ω2 σ : Type} [Fintype σ] (p : σ → ℚ) (st1 : Ω1 → σ → Ω1) (st2 : Ω2 → σ → Ω2)
    (H1 : Ω1 → PowerSeries ℚ) (H2 : Ω2 → PowerSeries ℚ) (R : Ω1 → Ω2 → Prop)
    (hR : ∀ x y, R x y → ∀ s, R (st1 x s) (st2 y s))
    (h : ∀ x y, R x y → ∃ β, H1 x = β + X * ∑ s, C (p s) * H1 (st1 x s) ∧
      H2 y = β + X * ∑ s, C (p s) * H2 (st2 y s)) :
    ∀ x y, R x y → H1 x = H2 y := by
  have key : ∀ k : ℕ, ∀ x y, R x y → (X : PowerSeries ℚ) ^ k ∣ H1 x - H2 y := by
    intro k
    induction k with
    | zero => intro x y _; simp
    | succ k ih =>
      intro x y hxy
      obtain ⟨β, h1, h2⟩ := h x y hxy
      have : H1 x - H2 y = X * ∑ s, C (p s) * (H1 (st1 x s) - H2 (st2 y s)) := by
        rw [h1, h2, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
        simp_rw [mul_sub]
      rw [this, pow_succ']
      apply mul_dvd_mul_left
      apply Finset.dvd_sum
      intro s _
      exact (ih _ _ (hR x y hxy s)).mul_left _
  intro x y hxy
  exact sub_eq_zero.1 (eq_zero_of_dvd _ (fun k => key k x y hxy))

section OC
variable {Q σ : Type} [Fintype Q] [DecidableEq Q] [Fintype σ] (p : σ → ℚ) (τ : Q → σ → Q) (m : Q → σ → ℕ)

def gam : ℕ → Q → ℕ → Q → ℚ
  | 0, q, n, q' => if n = 0 ∧ q = q' then 1 else 0
  | _+1, _, 0, _ => 0
  | k+1, q, n+1, q' => ∑ s, p s * gam k (τ q s) (n + m q s) q'

noncomputable def Gam (q : Q) (n : ℕ) (q' : Q) : PowerSeries ℚ := PowerSeries.mk (fun k => gam p τ m k q n q')

theorem Gam_zero (q q' : Q) : Gam p τ m q 0 q' = if q = q' then 1 else 0 := by
  ext k
  cases k with
  | zero => by_cases h : q = q' <;> simp [Gam, gam, h]
  | succ k => by_cases h : q = q' <;> simp [Gam, gam, h, coeff_one]

theorem Gam_succ (q q' : Q) (n : ℕ) : Gam p τ m q (n+1) q' =
    X * ∑ s, C (p s) * Gam p τ m (τ q s) (n + m q s) q' := by
  ext k
  cases k with
  | zero => simp [Gam, gam]
  | succ k => simp [Gam, gam, coeff_succ_X_mul]

theorem lev_uniq (H : Q → ℕ → PowerSeries ℚ) (h0 : ∀ q, H q 0 = 0)
    (h1 : ∀ q n, H q (n+1) = X * ∑ s, C (p s) * H (τ q s) (n + m q s)) : ∀ q n, H q n = 0 := by
  have key : ∀ k : ℕ, ∀ q n, (X : PowerSeries ℚ) ^ k ∣ H q n := by
    intro k
    induction k with
    | zero => intro q n; simp
    | succ k ih =>
      intro q n
      cases n with
      | zero => rw [h0]; exact dvd_zero _
      | succ n =>
        rw [h1, pow_succ']
        apply mul_dvd_mul_left
        apply Finset.dvd_sum
        intro s _
        exact (ih _ _).mul_left _
  intro q n
  exact eq_zero_of_dvd _ (fun k => key k q n)

theorem Gam_add (n l : ℕ) (q q' : Q) :
    Gam p τ m q (n + l) q' = ∑ r, Gam p τ m q n r * Gam p τ m r l q' := by
  have := lev_uniq p τ m (fun q n => Gam p τ m q (n + l) q' - ∑ r, Gam p τ m q n r * Gam p τ m r l q')
    (by intro q; simp [Gam_zero])
    (by
      intro q n
      try simp only
      rw [show n + 1 + l = (n + l) + 1 by ring, Gam_succ]
      simp_rw [Gam_succ, mul_sub, Finset.sum_sub_distrib]
      rw [mul_sub]
      congr 1
      · simp_rw [show ∀ s, n + l + m q s = n + m q s + l from fun s => by ring]
      · simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [mul_assoc])
    q n
  exact sub_eq_zero.1 this

theorem Gam_one_alg (hm : ∀ q s, m q s ≤ 2) (q q' : Q) : Gam p τ m q 1 q' ∈ AA := by
  refine quad p τ m (fun q q' => Gam p τ m q 1 q') ?_ q q'
  intro q q'
  try simp only
  rw [show (1:ℕ) = 0 + 1 from rfl, Gam_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  have := hm q s
  rw [Nat.zero_add]
  split_ifs with h1 h2 h3
  · rw [h1, Gam_zero, if_pos h2]
  · rw [h1, Gam_zero, if_neg h2]
  · rw [h3]
  · rw [show m q s = 1 + 1 by omega, Gam_add]

theorem Gam_alg (hm : ∀ q s, m q s ≤ 2) (n : ℕ) : ∀ q q' : Q, Gam p τ m q n q' ∈ AA := by
  induction n with
  | zero =>
    intro q q'
    rw [Gam_zero]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | succ n ih =>
    intro q q'
    rw [Gam_add]
    exact Subalgebra.sum_mem _ (fun r _ => mul_mem (ih _ _) (Gam_one_alg p τ m hm _ _))

theorem oc (hm : ∀ q s, m q s ≤ 2) (a b : Q → PowerSeries ℚ) (ha : ∀ q, a q ∈ AA) (hb : ∀ q, b q ∈ AA)
    (τ0 : Q → σ → Q) (m0 : Q → σ → ℕ) (G : Q → ℕ → PowerSeries ℚ)
    (h1 : ∀ q n, G q (n+1) = a q + X * ∑ s, C (p s) * G (τ q s) (n + m q s))
    (h0 : ∀ q, G q 0 = b q + X * ∑ s, C (p s) * G (τ0 q s) (m0 q s)) : ∀ q n, G q n ∈ AA := by
  let U : Q → PowerSeries ℚ := Sol p τ a
  have hU : ∀ q, U q = a q + X * ∑ s, C (p s) * U (τ q s) := sol_eq p τ a
  have hUA : ∀ q, U q ∈ AA := linm (fun _ s => C (p s)) τ a U (fun _ s => C_mem _) ha hU
  have hdec : ∀ q n, G q n = U q + ∑ r, Gam p τ m q n r * (G r 0 - U r) := by
    intro q n
    have := lev_uniq p τ m (fun q n => G q n - U q - ∑ r, Gam p τ m q n r * (G r 0 - U r))
      (by intro q; simp [Gam_zero])
      (by
        intro q n
        try simp only
        rw [h1 q n, hU q]
        simp_rw [Gam_succ]
        have e : ∀ f : Q → PowerSeries ℚ, ∑ r, (X * ∑ s, C (p s) * Gam p τ m (τ q s) (n + m q s) r) * f r
            = X * ∑ s, C (p s) * ∑ r, Gam p τ m (τ q s) (n + m q s) r * f r := by
          intro f
          simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp_rw [mul_assoc]
        have e2 : ∀ A B D : σ → PowerSeries ℚ, X * ∑ s, C (p s) * (A s - B s - D s)
            = X * ∑ s, C (p s) * A s - X * ∑ s, C (p s) * B s - X * ∑ s, C (p s) * D s := by
          intro A B D
          simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
        rw [e (fun r => G r 0 - U r)]
        refine Eq.trans ?_ (e2 _ _ _).symm
        ring)
      q n
    try simp only at this
    linear_combination this
  have hG0 : ∀ q, G q 0 ∈ AA := by
    apply lin (fun q r => ∑ s, C (p s) * Gam p τ m (τ0 q s) (m0 q s) r)
      (fun q => b q + X * ∑ s, C (p s) * (U (τ0 q s) - ∑ r, Gam p τ m (τ0 q s) (m0 q s) r * U r))
    · intro q r
      exact Subalgebra.sum_mem _ (fun s _ => mul_mem (C_mem _) (Gam_alg p τ m hm _ _ _))
    · intro q
      exact add_mem (hb q) (mul_mem X_mem (Subalgebra.sum_mem _ (fun s _ => mul_mem (C_mem _)
        (sub_mem (hUA _) (Subalgebra.sum_mem _ (fun r _ => mul_mem (Gam_alg p τ m hm _ _ _) (hUA _)))))))
    · intro q
      rw [h0 q, add_assoc, ← mul_add]
      congr 2
      have e : ∑ r, (∑ s, C (p s) * Gam p τ m (τ0 q s) (m0 q s) r) * G r 0
          = ∑ s, C (p s) * ∑ r, Gam p τ m (τ0 q s) (m0 q s) r * G r 0 := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [mul_assoc]
      rw [e, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      rw [hdec (τ0 q s) (m0 q s)]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
  intro q n
  rw [hdec]
  exact add_mem (hUA q) (Subalgebra.sum_mem _ (fun r _ => mul_mem (Gam_alg p τ m hm _ _ _)
    (sub_mem (hG0 r) (hUA r))))

end OC
/-- one step on sets of reachable heights -/
def act (A : Set ℤ) (s : Finset ℤ) : Set ℤ := {y | 0 ≤ y ∧ ∃ x ∈ A, ∃ a ∈ s, y = x + a}

def bar (L : ℕ) (A : Set ℤ) : Set ℤ := {y | ∃ x ∈ A, ∃ k : ℕ, y = x + k * L}

def Inv (D : ℕ) (A : Set ℤ) (h : ℕ) : Prop :=
  (h : ℤ) ∈ A ∧ ∀ y ∈ A, 0 ≤ y ∧ ∃ m : Multiset ℕ, (∀ v ∈ m, v ≤ D) ∧ (h : ℤ) = y + (m.sum : ℕ) ∧
    ∀ m' ≤ m, (h : ℤ) - (m'.sum : ℕ) ∈ A

def Rel (D N : ℕ) (A : Set ℤ) (ω : ℕ × Finset (Fin (N+1))) : Prop :=
  (A = ∅ ∧ ω.2 = ∅) ∨ (Inv D A ω.1 ∧ ∀ t : Fin (N+1), t ∈ ω.2 ↔ ((ω.1 : ℤ) - ((t : ℕ) : ℤ)) ∈ A)

open Classical in
noncomputable def wst {σ : Type} (N : ℕ) (st : σ → Finset ℤ) (tp : σ → ℤ)
    (ω : ℕ × Finset (Fin (N+1))) (s : σ) : ℕ × Finset (Fin (N+1)) :=
  (((ω.1 : ℤ) + tp s).toNat, Finset.univ.filter (fun t' => ∃ t ∈ ω.2, ∃ a ∈ st s,
    ((t' : ℕ) : ℤ) = ((t : ℕ) : ℤ) + tp s - a ∧ ((t' : ℕ) : ℤ) ≤ ω.1 + tp s))

theorem act_empty (s : Finset ℤ) : act ∅ s = ∅ := by
  ext y; simp [act]

theorem bar_empty (L : ℕ) : bar L ∅ = ∅ := by
  ext y; simp [bar]

structure Good {σ : Type} (D : ℕ) (st : σ → Finset ℤ) (tp : σ → ℤ) : Prop where
  mem : ∀ s, tp s ∈ st s
  le : ∀ s, ∀ a ∈ st s, a ≤ tp s
  lo : ∀ s, ∀ a ∈ st s, -(D : ℤ) ≤ 2 * a
  hi : ∀ s, ∀ a ∈ st s, 2 * a ≤ (D : ℤ)

theorem Inv.le {D : ℕ} {A : Set ℤ} {h : ℕ} (H : Inv D A h) {y : ℤ} (hy : y ∈ A) : y ≤ h := by
  obtain ⟨_, m, _, h2, _⟩ := H.2 y hy
  omega

theorem rel_step {σ : Type} {D N : ℕ} {st : σ → Finset ℤ} {tp : σ → ℤ} (hg : Good D st tp)
    (A : Set ℤ) (ω : ℕ × Finset (Fin (N+1))) (H : Rel D N A ω) (s : σ) :
    Rel D N (act A (st s)) (wst N st tp ω s) := by
  obtain ⟨h, T⟩ := ω
  rcases H with ⟨h1, h2⟩ | ⟨H, hT⟩
  · left
    simp only at h2
    subst h1 h2
    refine ⟨act_empty _, ?_⟩
    simp [wst]
  · simp only at H hT
    by_cases hneg : (h : ℤ) + tp s < 0
    · left
      constructor
      · ext y
        simp only [act, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, x, hx, a, ha, rfl⟩
        have := H.le hx
        have := hg.le s a ha
        omega
      · simp only [wst]
        ext t'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨t, _, a, _, _, h3⟩
        omega
    · right
      have hcast : (((h : ℤ) + tp s).toNat : ℤ) = h + tp s := Int.toNat_of_nonneg (by omega)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [wst]
        rw [hcast]
        exact ⟨by omega, h, H.1, tp s, hg.mem s, rfl⟩
      · rintro y ⟨h0, x, hx, a, ha, rfl⟩
        refine ⟨h0, ?_⟩
        obtain ⟨hx0, m, hm1, hm2, hm3⟩ := H.2 x hx
        have ha1 := hg.le s a ha
        have ha2 := hg.lo s a ha
        have ha3 := hg.hi s _ (hg.mem s)
        have hd : ((tp s - a).toNat : ℤ) = tp s - a := Int.toNat_of_nonneg (by omega)
        refine ⟨(tp s - a).toNat ::ₘ m, ?_, ?_, ?_⟩
        · intro v hv
          rcases Multiset.mem_cons.1 hv with rfl | hv
          · omega
          · exact hm1 v hv
        · simp only [wst]
          rw [hcast, Multiset.sum_cons, Nat.cast_add, hd]
          linarith
        · intro m' hm'
          simp only [wst]
          rw [hcast]
          by_cases hmem : (tp s - a).toNat ∈ m'
          · obtain ⟨m'', rfl⟩ := Multiset.exists_cons_of_mem hmem
            have hle := (Multiset.cons_le_cons_iff _).1 hm'
            have h5 := hm3 m'' hle
            have h6 : m''.sum ≤ m.sum := by
              obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.1 hle
              simp
            rw [Multiset.sum_cons, Nat.cast_add, hd]
            exact ⟨by omega, _, h5, a, ha, by ring⟩
          · have hle := (Multiset.le_cons_of_notMem hmem).1 hm'
            have h5 := hm3 m' hle
            have h6 : m'.sum ≤ m.sum := by
              obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.1 hle
              simp
            exact ⟨by omega, _, h5, tp s, hg.mem s, by ring⟩
      · intro t'
        simp only [wst, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hcast]
        constructor
        · rintro ⟨t, ht, a, ha, h1, h2⟩
          exact ⟨by omega, _, (hT t).1 ht, a, ha, by omega⟩
        · rintro ⟨h0, x, hx, a, ha, h1⟩
          have h2 := H.le hx
          have h3 := hg.le s a ha
          have h4 := t'.2
          refine ⟨⟨((h : ℤ) - x).toNat, by omega⟩, ?_, a, ha, ?_, by omega⟩
          · rw [hT]
            have : (((((h : ℤ) - x).toNat : ℕ)) : ℤ) = h - x := Int.toNat_of_nonneg (by omega)
            simp only [this]
            simpa using hx
          · have : (((((h : ℤ) - x).toNat : ℕ)) : ℤ) = h - x := Int.toNat_of_nonneg (by omega)
            simp only [this]
            omega

theorem rel_init (D N : ℕ) : Rel D N {0} (0, {0}) := by
  right
  refine ⟨⟨by simp, ?_⟩, ?_⟩
  · intro y hy
    have : y = 0 := hy
    subst this
    refine ⟨le_refl _, 0, by simp, by simp, ?_⟩
    intro m' hm'
    have : m' = 0 := Multiset.le_zero.1 hm'
    subst this
    simp
  · intro t
    rw [Finset.mem_singleton, Set.mem_singleton_iff]
    constructor
    · intro h; rw [h]; rfl
    · intro h
      apply Fin.ext
      have h2 : ((0:ℕ):ℤ) - ((t:ℕ):ℤ) = 0 := h
      have h3 : (t:ℕ) = 0 := by omega
      rw [h3]; rfl

theorem up {D L : ℕ} (hL : 0 < L) (hdiv : ∀ v, 1 ≤ v → v ≤ D → v ∣ L) {A : Set ℤ} {h : ℕ}
    (H : Inv D A h) {y : ℤ} (hy : y ∈ A) (hlt : y + D * L < h) : y + L ∈ A := by
  obtain ⟨h0, m, hm1, hm2, hm3⟩ := H.2 y hy
  have hsum : D * L < m.sum := by
    have : ((D * L : ℕ) : ℤ) < (m.sum : ℕ) := by rw [Nat.cast_mul]; linarith
    exact_mod_cast this
  have : ∃ v, 1 ≤ v ∧ v ≤ D ∧ L ≤ v * m.count v := by
    by_contra hcon
    push Not at hcon
    have h1 : m.sum = ∑ i ∈ Finset.range (D+1), m.count i • i := by
      apply Finset.sum_multiset_count_of_subset
      intro v hv
      have := hm1 v (Multiset.mem_toFinset.1 hv)
      simp; omega
    rw [Finset.sum_range_succ'] at h1
    have h2 : ∑ i ∈ Finset.range D, m.count (i+1) • (i+1) ≤ ∑ _i ∈ Finset.range D, L := by
      apply Finset.sum_le_sum
      intro i hi
      have := hcon (i+1) (by omega) (by have := Finset.mem_range.1 hi; omega)
      rw [smul_eq_mul, mul_comm]
      exact this.le
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_zero, add_zero] at h1 h2
    omega
  obtain ⟨v, hv1, hv2, hv3⟩ := this
  obtain ⟨e, he⟩ := hdiv v hv1 hv2
  have hle : Multiset.replicate e v ≤ m := by
    rw [← Multiset.le_count_iff_replicate_le]
    rw [he] at hv3
    exact Nat.le_of_mul_le_mul_left hv3 (by omega)
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 hle
  have h3 := hm3 u (by rw [hu]; exact Multiset.le_add_left _ _)
  have h4 : m.sum = L + u.sum := by
    rw [hu, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, he, mul_comm]
  have : y + L = (h : ℤ) - (u.sum : ℕ) := by
    rw [h4, Nat.cast_add] at hm2; linarith
  rw [this]; exact h3

theorem up_k {D L : ℕ} (hL : 0 < L) (hdiv : ∀ v, 1 ≤ v → v ≤ D → v ∣ L) {A : Set ℤ} {h : ℕ}
    (H : Inv D A h) {y : ℤ} (hy : y ∈ A) (k : ℕ) :
    ∃ j : ℕ, j ≤ k ∧ y + j * L ∈ A ∧ (j = k ∨ (h : ℤ) ≤ y + j * L + D * L) := by
  induction k with
  | zero => exact ⟨0, le_refl _, by simpa using hy, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨j, h1, h2, h3⟩ := ih
    by_cases hc : (h : ℤ) ≤ y + j * L + D * L
    · exact ⟨j, by omega, h2, Or.inr hc⟩
    · rcases h3 with rfl | h3
      · have := up hL hdiv H h2 (by linarith)
        refine ⟨j+1, le_refl _, ?_, Or.inl rfl⟩
        push_cast
        rw [show y + ((j:ℤ)+1) * L = y + j * L + L by ring]
        exact this
      · exact absurd h3 hc

theorem act_bar {σ : Type} {D L : ℕ} {st : σ → Finset ℤ} {tp : σ → ℤ} (hg : Good D st tp)
    (hL : 0 < L) (hdiv : ∀ v, 1 ≤ v → v ≤ D → v ∣ L) {A : Set ℤ} {h : ℕ}
    (H : Inv D A h) (hh : D * L + D ≤ h) (s : σ) :
    act (bar L A) (st s) = bar L (act A (st s)) := by
  ext y
  constructor
  · rintro ⟨h0, x', ⟨x, hx, k, rfl⟩, a, ha, rfl⟩
    obtain ⟨j, h1, h2, h3⟩ := up_k hL hdiv H hx k
    have h4 : 0 ≤ x + j * L + a := by
      rcases h3 with rfl | h3
      · exact h0
      · have := hg.lo s a ha
        have h5 : ((D * L + D : ℕ) : ℤ) ≤ h := by exact_mod_cast hh
        push_cast at h5
        have h6 : -(D : ℤ) ≤ a := by omega
        linarith
    refine ⟨x + j * L + a, ⟨h4, _, h2, a, ha, rfl⟩, k - j, ?_⟩
    rw [Nat.cast_sub h1]; ring
  · rintro ⟨x', ⟨h0, x, hx, a, ha, rfl⟩, k, rfl⟩
    refine ⟨by positivity, x + k * L, ⟨x, hx, k, rfl⟩, a, ha, by ring⟩

section W
variable {σ : Type} [Fintype σ] (p : σ → ℚ)

open Classical in
noncomputable def XX (st : σ → Finset ℤ) : Set ℤ → PowerSeries ℚ :=
  Sol p (fun A s => act A (st s)) (fun A => if (0:ℤ) ∈ A then 1 else 0)

theorem ocwin {D N : ℕ} {st : σ → Finset ℤ} {tp : σ → ℤ} (hg : Good D st tp)
    (β : ℕ × Finset (Fin (N+1)) → PowerSeries ℚ) (hβ : ∀ ω, β ω ∈ AA) (P : ℕ) (hP : N + D + 1 ≤ P)
    (hper : ∀ h T, P ≤ h → β (h + P, T) = β (h, T)) (ω : ℕ × Finset (Fin (N+1))) :
    Sol p (wst N st tp) β ω ∈ AA := by
  classical
  have hP0 : 0 < P := by omega
  let Q := Fin P × Finset (Fin (N+1))
  let G : Q → ℕ → PowerSeries ℚ := fun q n => Sol p (wst N st tp) β (P * n + q.1, q.2)
  let fm : ℕ → Fin P := fun e => ⟨e % P, Nat.mod_lt _ hP0⟩
  let τ : Q → σ → Q := fun q s => (fm ((P + q.1 : ℤ) + tp s).toNat, (wst N st tp (P + q.1, q.2) s).2)
  let m : Q → σ → ℕ := fun q s => ((P + q.1 : ℤ) + tp s).toNat / P
  let τ0 : Q → σ → Q := fun q s => (fm (wst N st tp (q.1, q.2) s).1, (wst N st tp (q.1, q.2) s).2)
  let m0 : Q → σ → ℕ := fun q s => (wst N st tp (q.1, q.2) s).1 / P
  have hb1 : ∀ s, -(D:ℤ) ≤ tp s ∧ tp s ≤ D := by
    intro s
    have h1 := hg.lo s _ (hg.mem s)
    have h2 := hg.hi s _ (hg.mem s)
    omega
  have main := oc p τ m (by
      intro q s
      have h1 := hb1 s
      have h2 := q.1.2
      have : ((P + q.1 : ℤ) + tp s).toNat < 3 * P := by omega
      have := Nat.div_lt_of_lt_mul (by rw [mul_comm] at this; exact this)
      exact Nat.lt_succ_iff.1 this)
    (fun q => β (P + q.1, q.2)) (fun q => β (q.1, q.2)) (fun q => hβ _) (fun q => hβ _) τ0 m0 G
    (by
      intro q n
      change Sol p (wst N st tp) β (P * (n+1) + q.1, q.2) = _
      rw [sol_eq]
      congr 1
      · have : ∀ n : ℕ, β (P * (n+1) + q.1, q.2) = β (P + q.1, q.2) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [← ih, ← hper (P * (n+1) + q.1) q.2 (by nlinarith [q.1.2])]
            congr 2; ring
        exact this n
      · congr 1
        apply Finset.sum_congr rfl
        intro s _
        congr 1
        change _ = Sol p (wst N st tp) β _
        congr 1
        have h1 := hb1 s
        apply Prod.ext
        · change (((P * (n+1) + q.1 : ℕ) : ℤ) + tp s).toNat = P * (n + ((P + q.1 : ℤ) + tp s).toNat / P)
            + ((P + q.1 : ℤ) + tp s).toNat % P
          have h3 := Nat.div_add_mod ((P + q.1 : ℤ) + tp s).toNat P
          have h4 : (((P * (n+1) + q.1 : ℕ) : ℤ) + tp s).toNat = P * n + ((P + q.1 : ℤ) + tp s).toNat := by
            push_cast
            rw [show (P:ℤ) * (n+1) + q.1 + tp s = ((P * n : ℕ) : ℤ) + ((P + q.1 : ℤ) + tp s) by push_cast; ring]
            rw [Int.toNat_add (by positivity) (by omega), Int.toNat_natCast]
          rw [h4, mul_add]
          linarith
        · change (wst N st tp (P * (n+1) + q.1, q.2) s).2 = (wst N st tp (P + q.1, q.2) s).2
          simp only [wst]
          ext t'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h5 := t'.2
          have h6 : P ≤ P * (n+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          constructor
          · rintro ⟨t, ht, a, ha, e, _⟩
            exact ⟨t, ht, a, ha, e, by push_cast; omega⟩
          · rintro ⟨t, ht, a, ha, e, _⟩
            refine ⟨t, ht, a, ha, e, ?_⟩
            rw [Nat.cast_add]
            omega)
    (by
      intro q
      change Sol p (wst N st tp) β (P * 0 + q.1, q.2) = _
      rw [mul_zero, zero_add, sol_eq]
      congr 2
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      change _ = Sol p (wst N st tp) β _
      congr 1
      apply Prod.ext
      · exact (Nat.div_add_mod _ P).symm
      · rfl)
  obtain ⟨h, T⟩ := ω
  have := main (fm h, T) (h / P)
  have e : P * (h / P) + h % P = h := Nat.div_add_mod h P
  change Sol p (wst N st tp) β (P * (h / P) + h % P, T) ∈ AA at this
  rwa [e] at this

/-- reversal -/
theorem dual (st : σ → Finset ℤ) (n : ℕ) : ∀ V A : Set ℤ, (∀ y ∈ V, 0 ≤ y) → (∀ y ∈ A, 0 ≤ y) →
    ∀ (b b' : Set ℤ → Set ℤ → PowerSeries ℚ),
    (∀ V A, (V ∩ A).Nonempty → b A V = 1 ∧ b' V A = 1) →
    (∀ V A, ¬ (V ∩ A).Nonempty → b A V = 0 ∧ b' V A = 0) →
    cf p (fun A s => act A (st s)) (b A) n V
      = cf p (fun A s => act A ((st s).image Neg.neg)) (b' V) n A := by
  intro V A hV hA b b' h1 h0
  have bb : ∀ V A, b A V = b' V A := by
    intro V A
    by_cases h : (V ∩ A).Nonempty
    · rw [(h1 V A h).1, (h1 V A h).2]
    · rw [(h0 V A h).1, (h0 V A h).2]
  have b1 : ∀ n V A, coeff (n+1) (b A V) = 0 := by
    intro n V A
    by_cases h : (V ∩ A).Nonempty
    · rw [(h1 V A h).1, coeff_one]; simp
    · rw [(h0 V A h).1]; simp
  have pos : ∀ A s, ∀ y ∈ act A s, 0 ≤ y := fun A s y hy => hy.1
  have swap : ∀ V A, (∀ y ∈ V, 0 ≤ y) → (∀ y ∈ A, 0 ≤ y) → ∀ s : σ,
      b A (act V (st s)) = b (act A ((st s).image Neg.neg)) V := by
    intro V A hV hA s
    have : (act V (st s) ∩ A).Nonempty ↔ (V ∩ act A ((st s).image Neg.neg)).Nonempty := by
      constructor
      · rintro ⟨y, ⟨_, x, hx, a, ha, rfl⟩, hy⟩
        exact ⟨x, hx, hV x hx, _, hy, -a, Finset.mem_image_of_mem _ ha, by ring⟩
      · rintro ⟨x, hx, _, y, hy, a', ha', e⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
        exact ⟨y, ⟨hA y hy, x, hx, a, ha, by rw [e]; ring⟩, hy⟩
    by_cases h : (act V (st s) ∩ A).Nonempty
    · rw [(h1 _ _ h).1, (h1 _ _ (this.1 h)).1]
    · rw [(h0 _ _ h).1, (h0 _ _ (fun h' => h (this.2 h'))).1]
  have back : ∀ n V A, (∀ y ∈ V, 0 ≤ y) → (∀ y ∈ A, 0 ≤ y) →
      cf p (fun A s => act A (st s)) (b A) (n+1) V
        = ∑ s, p s * cf p (fun A s => act A (st s)) (b (act A ((st s).image Neg.neg))) n V := by
    intro n
    induction n with
    | zero =>
      intro V A hV hA
      simp only [cf]
      rw [b1, zero_add]
      apply Finset.sum_congr rfl
      intro s _
      rw [swap V A hV hA]
    | succ n ih =>
      intro V A hV hA
      rw [cf, b1, zero_add]
      simp_rw [ih _ A (pos _ _) hA]
      simp_rw [cf, b1, zero_add, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro s' _
      ring
  induction n generalizing V A with
  | zero => simp only [cf]; rw [bb]
  | succ n ih =>
    rw [back n V A hV hA, cf, ← bb, b1, zero_add]
    apply Finset.sum_congr rfl
    intro s _
    rw [ih V _ hV (pos _ _)]

theorem good_neg {D : ℕ} {st : σ → Finset ℤ} {tp : σ → ℤ} (hg : Good D st tp) :
    ∃ tp', Good D (fun s => (st s).image Neg.neg) tp' := by
  refine ⟨fun s => ((st s).image Neg.neg).max' ⟨-tp s, Finset.mem_image_of_mem _ (hg.mem s)⟩, ?_, ?_, ?_, ?_⟩
  · intro s; exact Finset.max'_mem _ _
  · intro s a ha; exact Finset.le_max' _ _ ha
  · intro s a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    have := hg.hi s b hb; omega
  · intro s a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    have := hg.lo s b hb; omega

theorem bar_alg {D L : ℕ} {st : σ → Finset ℤ} {tp : σ → ℤ} (hg : Good D st tp)
    (hL : 0 < L) (hdiv : ∀ v, 1 ≤ v → v ≤ D → v ∣ L) (r : Set ℤ) (R : ℕ)
    (hr0 : ∀ y ∈ r, 0 ≤ y) (hrR : ∀ y ∈ r, y ≤ R) : XX p st (bar L r) ∈ AA := by
  classical
  obtain ⟨tp', hg'⟩ := good_neg hg
  have hV0 : ∀ y ∈ bar L r, 0 ≤ y := by
    rintro y ⟨x, hx, k, rfl⟩
    have := hr0 x hx
    positivity
  let N := D * L
  let acc : ℕ × Finset (Fin (N+1)) → PowerSeries ℚ := fun ω =>
    if ∃ t ∈ ω.2, ((ω.1 : ℤ) - ((t : ℕ) : ℤ)) ∈ bar L r then 1 else 0
  let b' : Set ℤ → Set ℤ → PowerSeries ℚ := fun V A => if (V ∩ A).Nonempty then 1 else 0
  have e1 : XX p st (bar L r) = Sol p (fun A s => act A ((st s).image Neg.neg)) (b' (bar L r)) {0} := by
    ext n
    simp only [XX, Sol, coeff_mk]
    have hd := dual p st n (bar L r) {0} hV0 (by intro y hy; exact (show y = 0 from hy).ge)
      (fun A V => if (V ∩ A).Nonempty then 1 else 0) b'
      (by intro V A h; simp [b', h]) (by intro V A h; simp only [b', if_neg h, and_self])
    rw [← hd]
    congr 1
    funext V
    simp
  have e2 : Sol p (fun A s => act A ((st s).image Neg.neg)) (b' (bar L r)) {0}
      = Sol p (wst N (fun s => (st s).image Neg.neg) tp') acc (0, {0}) := by
    apply rel_uniq p (fun A s => act A ((st s).image Neg.neg))
      (wst N (fun s => (st s).image Neg.neg) tp') _ _ (Rel D N)
      (fun x y h s => rel_step hg' x y h s) _ _ _ (rel_init D N)
    intro A ω hR
    refine ⟨b' (bar L r) A, sol_eq _ _ _ _, ?_⟩
    have : b' (bar L r) A = acc ω := by
      have hiff : (bar L r ∩ A).Nonempty ↔ ∃ t ∈ ω.2, ((ω.1 : ℤ) - ((t : ℕ) : ℤ)) ∈ bar L r := by
        rcases hR with ⟨h1, h2⟩ | ⟨H, hT⟩
        · rw [h1, h2]; simp
        · constructor
          · rintro ⟨y, ⟨x, hx, k, hk⟩, hy⟩
            obtain ⟨j, h1, h2, h3⟩ := up_k hL hdiv H hy (ω.1 + 1)
            have hy0 := (H.2 y hy).1
            have hle := H.le h2
            have h3' : (ω.1 : ℤ) ≤ y + j * L + D * L := by
              rcases h3 with rfl | h3
              · exfalso
                have hL' : (1:ℤ) ≤ L := by exact_mod_cast hL
                push_cast at hle
                nlinarith
              · exact h3
            have hc : ((((ω.1 : ℤ) - (y + j * L)).toNat : ℕ) : ℤ) = ω.1 - (y + j * L) :=
              Int.toNat_of_nonneg (by linarith)
            have hlt : ((ω.1 : ℤ) - (y + j * L)).toNat < N + 1 := by
              have : ((((ω.1 : ℤ) - (y + j * L)).toNat : ℕ) : ℤ) ≤ ((D * L : ℕ) : ℤ) := by
                rw [hc]; push_cast; linarith
              have := Int.ofNat_le.1 this
              change _ < D * L + 1
              omega
            refine ⟨⟨_, hlt⟩, ?_, ?_⟩
            · rw [hT]; simp only [hc]; rw [sub_sub_cancel]; exact h2
            · simp only [hc]; rw [sub_sub_cancel]
              exact ⟨x, hx, k + j, by rw [hk]; push_cast; ring⟩
          · rintro ⟨t, ht, h1⟩
            exact ⟨_, h1, (hT t).1 ht⟩
      simp only [b', acc, hiff]
    rw [this]; exact sol_eq _ _ _ _
  rw [e1, e2]
  have hP : N + D + 1 ≤ L * (N + D + 1 + R) := by nlinarith
  apply ocwin p hg' acc _ (L * (N + D + 1 + R)) hP
  · intro h T hh
    have hiff : (∃ t ∈ T, (((h + L * (N + D + 1 + R) : ℕ) : ℤ) - ((t : ℕ) : ℤ)) ∈ bar L r) ↔
        ∃ t ∈ T, ((h : ℤ) - ((t : ℕ) : ℤ)) ∈ bar L r := by
      apply exists_congr
      intro t
      apply and_congr_right
      intro _
      have ht := t.2
      have hh2 : N + D + 1 + R ≤ h := le_trans (Nat.le_mul_of_pos_left _ hL) hh
      have hL' : (0:ℤ) < L := by exact_mod_cast hL
      constructor
      · rintro ⟨x, hx, k, hk⟩
        have h1 := hrR x hx
        have h2 : (L : ℤ) * ((N + D + 1 + R : ℕ) : ℤ) ≤ L * k := by
          push_cast at hk ⊢
          have : x ≤ h - ((t:ℕ):ℤ) := by omega
          linarith
        have h3 := Int.ofNat_le.1 (le_of_mul_le_mul_left h2 hL')
        refine ⟨x, hx, k - (N + D + 1 + R), ?_⟩
        rw [Nat.cast_sub h3]
        push_cast at hk ⊢
        linarith
      · rintro ⟨x, hx, k, hk⟩
        refine ⟨x, hx, k + (N + D + 1 + R), ?_⟩
        push_cast at hk ⊢
        linarith
    simp only [acc, hiff]
  · intro ω
    simp only [acc]
    split_ifs
    · exact one_mem _
    · exact zero_mem _

theorem XX_alg {D : ℕ} {st : σ → Finset ℤ} {tp : σ → ℤ} (hg : Good D st tp) : XX p st {0} ∈ AA := by
  classical
  let L := D.factorial
  have hL : 0 < L := Nat.factorial_pos D
  have hdiv : ∀ v, 1 ≤ v → v ≤ D → v ∣ L := fun v h1 h2 => Nat.dvd_factorial h1 h2
  have hX : ∀ A, XX p st A = (if (0:ℤ) ∈ A then 1 else 0) + X * ∑ s, C (p s) * XX p st (act A (st s)) :=
    fun A => sol_eq p _ _ A
  let K := D * L + D
  let N := K
  let d : Set ℤ → PowerSeries ℚ := fun A => XX p st A - XX p st (bar L A)
  let B : Set ℤ → PowerSeries ℚ := fun A => (if (0:ℤ) ∈ A then 1 else 0) - XX p st (bar L A)
    + X * ∑ s, C (p s) * XX p st (bar L (act A (st s)))
  let dec : ℕ × Finset (Fin (N+1)) → Set ℤ := fun ω =>
    {y | 0 ≤ y ∧ ∃ t ∈ ω.2, y = (ω.1 : ℤ) - ((t : ℕ) : ℤ)}
  let β : ℕ × Finset (Fin (N+1)) → PowerSeries ℚ := fun ω => if ω.1 < K then B (dec ω) else 0
  have hdB : ∀ A, d A = B A + X * ∑ s, C (p s) * d (act A (st s)) := by
    intro A
    simp only [d, B]
    rw [hX A]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  have e : d {0} = Sol p (wst N st tp) β (0, {0}) := by
    apply rel_uniq p (fun A s => act A (st s)) (wst N st tp) _ _ (Rel D N)
      (fun x y h s => rel_step hg x y h s) _ _ _ (rel_init D N)
    intro A ω hR
    refine ⟨B A, hdB A, ?_⟩
    have : B A = β ω := by
      simp only [β]
      have hBempty : B ∅ = 0 := by
        have := hdB ∅
        have hd0 : d ∅ = 0 := by simp only [d, bar_empty, sub_self]
        simp only [act_empty, hd0, mul_zero, Finset.sum_const_zero, add_zero] at this
        exact this.symm
      rcases hR with ⟨h1, h2⟩ | ⟨H, hT⟩
      · have : dec ω = ∅ := by
          ext y; simp [dec, h2]
        rw [this, h1, hBempty]; simp
      · split_ifs with hlt
        · congr 1
          ext y
          constructor
          · intro hy
            have h0 := (H.2 y hy).1
            have h1 := H.le hy
            have hc : ((((ω.1 : ℤ) - y).toNat : ℕ) : ℤ) = ω.1 - y := Int.toNat_of_nonneg (by linarith)
            refine ⟨h0, ⟨((ω.1 : ℤ) - y).toNat, by omega⟩, ?_, ?_⟩
            · rw [hT]; simp only [hc]; rw [sub_sub_cancel]; exact hy
            · simp only [hc]; ring
          · rintro ⟨_, t, ht, rfl⟩
            exact (hT t).1 ht
        · have hb0 : (0:ℤ) ∈ A ↔ (0:ℤ) ∈ bar L A := by
            constructor
            · intro h; exact ⟨0, h, 0, by simp⟩
            · rintro ⟨x, hx, k, hk⟩
              have h0 := (H.2 x hx).1
              have h1 : (0:ℤ) ≤ k * L := by positivity
              have : x = 0 := by linarith
              rwa [this] at hx
          simp only [B]
          rw [hX (bar L A)]
          simp_rw [act_bar hg hL hdiv H (not_lt.1 hlt), hb0]
          ring
    rw [this]; exact sol_eq _ _ _ _
  have hfin : XX p st {0} = d {0} + XX p st (bar L {0}) := by simp only [d]; ring
  rw [hfin, e]
  refine add_mem ?_ (bar_alg p hg hL hdiv {0} 0 (by intro y hy; exact (show y = 0 from hy).ge)
    (by intro y hy; exact (show y = 0 from hy).le))
  apply ocwin p hg β _ (N + D + 1) (le_refl _)
  · intro h T hh
    simp only [β]
    rw [if_neg (by omega), if_neg (by omega)]
  · intro ω
    simp only [β]
    split_ifs with hlt
    · have h1 : ∀ y ∈ dec ω, 0 ≤ y := fun y hy => hy.1
      have h2 : ∀ y ∈ dec ω, y ≤ (ω.1 : ℕ) := by
        rintro y ⟨_, t, _, rfl⟩; omega
      simp only [B]
      refine add_mem (sub_mem ?_ (bar_alg p hg hL hdiv _ _ h1 h2)) (mul_mem X_mem
        (Subalgebra.sum_mem _ (fun s _ => mul_mem (C_mem _) ?_)))
      · split_ifs
        · exact one_mem _
        · exact zero_mem _
      · apply bar_alg p hg hL hdiv _ (ω.1 + D) (fun y hy => hy.1)
        rintro y ⟨_, x, hx, a, ha, rfl⟩
        have := h2 x hx
        have := hg.hi s a ha
        push_cast; omega
    · exact zero_mem _

end W

section Link
variable {σ : Type} [Fintype σ] (p : σ → ℚ) (st : σ → Finset ℤ)

def EE (n : ℕ) (A : Set ℤ) (w : Fin n → σ) : Prop :=
  ∃ x ∈ A, ∃ v : Fin n → ℤ, (∀ i, v i ∈ st (w i)) ∧
    (∀ k : ℕ, 0 ≤ x + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), v i) ∧ x + ∑ i, v i = 0

theorem fsum {n : ℕ} (v : Fin (n+1) → ℤ) (k : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (n+1) => i.val < k+1), v i
      = v 0 + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), v i.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
  simp

theorem EE_succ (n : ℕ) (A : Set ℤ) (hA : ∀ y ∈ A, 0 ≤ y) (s : σ) (w : Fin n → σ) :
    EE st (n+1) A (Fin.cons s w : Fin (n+1) → σ) ↔ EE st n (act A (st s)) w := by
  constructor
  · rintro ⟨x, hx, v, h1, h2, h3⟩
    refine ⟨x + v 0, ⟨?_, x, hx, v 0, ?_, rfl⟩, fun i => v i.succ, ?_, ?_, ?_⟩
    · have := h2 (0+1)
      rw [fsum] at this
      simpa using this
    · simpa using h1 0
    · intro i; simpa using h1 i.succ
    · intro k
      have := h2 (k+1)
      rw [fsum] at this
      linarith
    · rw [Fin.sum_univ_succ] at h3
      linarith
  · rintro ⟨y, ⟨h0, x, hx, a, ha, rfl⟩, v, h1, h2, h3⟩
    refine ⟨x, hx, (Fin.cons a v : Fin (n+1) → ℤ), ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using h1 j
    · intro k
      cases k with
      | zero => simpa using hA x hx
      | succ k =>
        rw [fsum]
        have := h2 k
        simp only [Fin.cons_zero, Fin.cons_succ]
        linarith
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      linarith

def consE (n : ℕ) : σ × (Fin n → σ) ≃ (Fin (n+1) → σ) where
  toFun q := Fin.cons q.1 q.2
  invFun w := (w 0, Fin.tail w)
  left_inv q := by simp
  right_inv w := by simp

open Classical in
theorem cf_link (n : ℕ) : ∀ A : Set ℤ, (∀ y ∈ A, 0 ≤ y) →
    cf p (fun A s => act A (st s)) (fun A => if (0:ℤ) ∈ A then 1 else 0) n A
      = ∑ w : Fin n → σ, if EE st n A w then ∏ i, p (w i) else 0 := by
  induction n with
  | zero =>
    intro A _
    have : ∀ w : Fin 0 → σ, EE st 0 A w ↔ (0:ℤ) ∈ A := by
      intro w
      constructor
      · rintro ⟨x, hx, v, _, _, h⟩
        have : x = 0 := by simpa using h
        rwa [this] at hx
      · intro h
        exact ⟨0, h, Fin.elim0, fun i => i.elim0, by simp, by simp⟩
    simp only [this, cf]
    by_cases h : (0:ℤ) ∈ A <;> simp [h]
  | succ n ih =>
    intro A hA
    rw [← Fintype.sum_equiv (consE n) (fun q => if EE st n (act A (st q.1)) q.2 then
      p q.1 * ∏ i, p (q.2 i) else 0) _ ?_, Fintype.sum_prod_type, cf]
    · have h0 : coeff (n+1) (if (0:ℤ) ∈ A then (1 : PowerSeries ℚ) else 0) = 0 := by
        split_ifs
        · rw [coeff_one]; simp
        · simp
      rw [h0, zero_add]
      apply Finset.sum_congr rfl
      intro s _
      rw [ih _ (fun y hy => hy.1), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      simp only [mul_ite, mul_zero]
    · rintro ⟨s, w⟩
      change _ = if EE st (n+1) A (Fin.cons s w : Fin (n+1) → σ) then
        ∏ i, p ((Fin.cons s w : Fin (n+1) → σ) i) else 0
      simp only [EE_succ st n A hA s w, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

end Link

end OMA.P_arxiv_2311_03234_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_03234_c2.main := by
  classical
  intro S p hne _
  let st : S → Finset ℤ := fun s => s.1
  let tp : S → ℤ := fun s => s.1.max' (hne s.1 s.2)
  let D : ℕ := 2 * ∑ s ∈ S, ∑ a ∈ s, a.natAbs
  have hD : ∀ s : S, ∀ a ∈ st s, 2 * a.natAbs ≤ D := by
    intro s a ha
    have h1 : a.natAbs ≤ ∑ a ∈ s.1, a.natAbs :=
      Finset.single_le_sum (f := fun a : ℤ => a.natAbs) (fun _ _ => Nat.zero_le _) ha
    have h2 : ∑ a ∈ s.1, a.natAbs ≤ ∑ s ∈ S, ∑ a ∈ s, a.natAbs :=
      Finset.single_le_sum (f := fun s : Finset ℤ => ∑ a ∈ s, a.natAbs) (fun _ _ => Nat.zero_le _) s.2
    exact Nat.mul_le_mul_left 2 (h1.trans h2)
  have hg : OMA.P_arxiv_2311_03234_c2.Good D st tp :=
    ⟨fun s => Finset.max'_mem _ _, fun s a ha => Finset.le_max' _ _ ha,
      fun s a ha => by have := hD s a ha; omega, fun s a ha => by have := hD s a ha; omega⟩
  have key := OMA.P_arxiv_2311_03234_c2.XX_alg (fun s : S => p s.1) hg
  have e : (PowerSeries.mk (excursionWeight S p) : PowerSeries ℚ)
      = OMA.P_arxiv_2311_03234_c2.XX (fun s : S => p s.1) st {0} := by
    ext n
    have h := OMA.P_arxiv_2311_03234_c2.cf_link (fun s : S => p s.1) st n {0}
      (by intro y hy; exact (show y = 0 from hy).ge)
    simp only [OMA.P_arxiv_2311_03234_c2.XX, OMA.P_arxiv_2311_03234_c2.Sol, PowerSeries.coeff_mk]
    rw [h]
    unfold excursionWeight
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    have hiff : IsNExcursion (fun i => (w i : Finset ℤ)) ↔
        OMA.P_arxiv_2311_03234_c2.EE st n {0} w := by
      constructor
      · rintro ⟨v, h1, h2, h3⟩
        exact ⟨0, rfl, v, h1, by simpa using h2, by simpa using h3⟩
      · rintro ⟨x, hx, v, h1, h2, h3⟩
        have hx0 : x = 0 := hx
        subst hx0
        exact ⟨v, h1, by simpa using h2, by simpa using h3⟩
    simp only [hiff]
  rw [e]
  exact key
