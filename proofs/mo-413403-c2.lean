import OMAStatements.S_mo_413403_c2
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open OMA.S_mo_413403_c2
open MeasureTheory Set

namespace OMA.P_mo_413403_c2

lemma moments {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} {w : X → ℂ} (hw : Integrable w ν)
    (v : C(X, ℂ)) (hv : Function.Injective v) (hs : star v = v)
    (hm : ∀ n : ℕ, (∫ x, v x ^ n * w x ∂ν) = 0)
    (k : C(X, ℂ)) : (∫ x, k x * w x ∂ν) = 0 := by
  have bound (p : C(X, ℂ)) : ∀ᵐ x ∂ν, ‖p x‖ ≤ ‖p‖ :=
    Filter.Eventually.of_forall (p.norm_coe_le_norm)
  have int (p : C(X, ℂ)) : Integrable (fun x => p x * w x) ν :=
    hw.bdd_mul p.continuous.aestronglyMeasurable (bound p)
  let L : C(X, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun p => ∫ x, p x * w x ∂ν
      map_add' := fun p q => by
        simpa only [ContinuousMap.add_apply, add_mul] using integral_add (int p) (int q)
      map_smul' := fun c p => by
        simpa only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
          using integral_const_mul c (fun x => p x * w x) }
  let T := L.mkContinuous (∫ x, ‖w x‖ ∂ν) (fun p => by
    change ‖∫ x, p x * w x ∂ν‖ ≤ _
    rw [mul_comm, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hw.norm.const_mul ‖p‖)
      (Filter.Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (p.norm_coe_le_norm x) (norm_nonneg _)))
  let S := StarAlgebra.adjoin ℂ ({v} : Set C(X, ℂ))
  have hS : S.SeparatesPoints := by
    intro x y hxy
    exact ⟨v, ⟨v, StarAlgebra.subset_adjoin ℂ _ (mem_singleton v), rfl⟩, fun h => hxy (hv h)⟩
  have span_le : S.toSubalgebra.toSubmodule ≤ T.toLinearMap.ker := by
    change (StarAlgebra.adjoin ℂ _).toSubalgebra.toSubmodule ≤ _
    rw [StarAlgebra.adjoin_eq_span, Set.star_singleton, hs, union_self,
      ← Submonoid.powers_eq_closure, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    simpa [T, L, ContinuousMap.pow_apply] using hm n
  have hclose : closure (S : Set C(X, ℂ)) ⊆ {p | T p = 0} :=
    closure_minimal (fun _ hp => span_le hp) (isClosed_eq T.continuous continuous_const)
  apply hclose
  change k ∈ S.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hS]
  exact StarSubalgebra.mem_top

lemma shift (lo hi : ℝ) (μ : Measure ℝ) (f : ℝ → ℂ) (hf : IntegrableOn f (Icc lo hi) μ)
    (g : ℂ → ℂ) (hg : Continuous g) (hzero : ∀ t ∈ Icc lo hi, g t ≠ 0)
    (d : ℝ) (u : ℝ → ℝ) (hu : Continuous u) (hinj : InjOn u (Icc lo hi))
    (r : ℝ) (hr : r ≠ 0) (hur : ∀ t, u (t - d) = r * u t)
    (b : ℂ) (hb : b ≠ 0) (hgb : ∀ t : ℝ, g (t - (d : ℂ)) = b * (u t : ℂ) * g t)
    (hn : ∀ n : ℕ, (∫ t in Icc lo hi, g ((t : ℂ) - n * (d : ℂ)) * f t ∂μ) = 0)
    (z : ℂ) : (∫ t in Icc lo hi, g ((t : ℂ) - z) * f t ∂μ) = 0 := by
  let X := Icc lo hi
  letI : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  let ν : Measure X := μ.comap Subtype.val
  let G : C(X, ℂ) := ⟨fun t => g (t.val : ℂ), hg.comp (Complex.continuous_ofReal.comp continuous_subtype_val)⟩
  let v : C(X, ℂ) := ⟨fun t => (u t.val : ℂ),
    Complex.continuous_ofReal.comp (hu.comp continuous_subtype_val)⟩
  let w : X → ℂ := fun t => G t * f t.val
  have hν : Integrable (fun t : X => f t.val) ν :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hf
  have hw : Integrable w ν := hν.bdd_mul G.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall G.norm_coe_le_norm)
  have factors (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧
      ∀ t : ℝ, g ((t : ℂ) - n * (d : ℂ)) = c * (u t : ℂ)^n * g t := by
    induction n with
    | zero => exact ⟨1, one_ne_zero, fun t => by simp⟩
    | succ n ih =>
      obtain ⟨c, hc, H⟩ := ih
      refine ⟨c * (r : ℂ)^n * b, mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ (by exact_mod_cast hr))) hb, fun t => ?_⟩
      rw [Nat.cast_succ, show (t : ℂ) - (↑n + 1) * (d : ℂ) = ↑(t - d) - ↑n * ↑d by push_cast; ring,
        H, hur, Complex.ofReal_mul, mul_pow, Complex.ofReal_sub, hgb, pow_succ]
      ring
  have hm (n : ℕ) : (∫ t, v t ^ n * w t ∂ν) = 0 := by
    obtain ⟨c, hc, H⟩ := factors n
    have e := hn n
    rw [← integral_subtype_comap measurableSet_Icc] at e
    change (∫ t : X, g ((t.val : ℂ) - ↑n * ↑d) * f t.val ∂ν) = 0 at e
    simp only [H, mul_assoc] at e
    rw [integral_const_mul] at e
    exact (mul_eq_zero.mp e).resolve_left hc
  let k : C(X, ℂ) := ⟨fun t => g ((t.val : ℂ) - z) / G t,
    (hg.comp ((Complex.continuous_ofReal.comp continuous_subtype_val).sub continuous_const)).div
      G.continuous (fun t => hzero t.val t.property)⟩
  have hk := moments hw v (fun x y h => Subtype.ext (hinj x.property y.property
    (Complex.ofReal_injective h))) (by ext t; simp [v]) hm k
  rw [← integral_subtype_comap measurableSet_Icc]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun t : X => ?_)) hk
  change g ((t.val : ℂ) - z) * f t.val = (g ((t.val : ℂ) - z) / G t) * (G t * f t.val)
  rw [← mul_assoc, div_mul_cancel₀ _ (show G t ≠ 0 from hzero t.val t.property)]

end OMA.P_mo_413403_c2

open OMA.P_mo_413403_c2

theorem OMA.solution : type_of% @OMA.S_mo_413403_c2.main := by
  refine ⟨shift, ?_⟩
  intro lo hi μ f hf A d B h hA hd hh hn hp
  let u : ℝ → ℝ := fun t => Real.exp ((-2 * A * d) * t)
  let r := Real.exp ((2 * A * d) * d)
  let b := Complex.exp ((A : ℂ) * (d : ℂ)^2 - B * (d : ℂ))
  refine shift lo hi μ f hf (quadraticKernel A B h)
    (by unfold quadraticKernel; fun_prop) (fun t ht => mul_ne_zero (Complex.exp_ne_zero _) (hn t ht))
    d u (by unfold u; fun_prop) (fun x hx y hy e => ?_) r (Real.exp_ne_zero _)
    (fun t => ?_) b (Complex.exp_ne_zero _) (fun t => ?_)
  · exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hA) hd) (Real.exp_injective e)
  · dsimp [u, r]
    rw [← Real.exp_add]
    congr 1
    ring
  · simp only [quadraticKernel, hp, u, b, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [mul_assoc, ← mul_assoc (Complex.exp _) (Complex.exp _) (Complex.exp _ * _),
      ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
