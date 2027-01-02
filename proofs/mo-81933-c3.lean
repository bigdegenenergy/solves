import OMAStatements.S_mo_81933_c3

/-!
Proof of `OMA.S_mo_81933_c3.main`.

The complex-analytic Bernstein bound for algebraic polynomials in `cos((x + 1) * π / 2)`
(establishing the `α ≥ 1` Markov inequalities and density in `C([-1, 1], ℝ)`) is adapted
from `mo-81933-c2`. We additionally prove:
1. `explicitU n = V n` via the Chebyshev cosine recurrence, showing that the explicit
   constructive cosine-basis subspaces `explicitU` satisfy `IsMarkovFamily explicitU α`
   for all `α ≥ 1`.
2. Impossibility for `0 < α < 1` via point-evaluation kernels on `n` midpoint nodes in `(-1, 1)`
   and the Mean Value Theorem, yielding `1 ≤ B 1 * (n + 1)^α / n` for all `n ≥ 1`.
-/

open OMA.S_mo_81933_c3 Polynomial Set Metric
open scoped Real

noncomputable section

namespace OMA.P_mo_81933_c3

/-! Part 1: Explicit cosine family for `α ≥ 1` (Bernstein estimate adapted from `mo-81933-c2`) -/

def θ (x : ℝ) := (x + 1) * (π / 2)
def g : E := ⟨fun x => Real.cos (θ x), by unfold θ; fun_prop⟩
def L := (aeval g : ℝ[X] →ₐ[ℝ] E).toLinearMap
def V (n : ℕ) := (degreeLT ℝ (n + 1)).map L

lemma onto (t : ℝ) (ht : t ∈ J) : ∃ x : ↥J, g x = t := by
  obtain ⟨y, ⟨hy, hy'⟩, rfl⟩ := Real.surjOn_cos ht
  have hp := Real.pi_pos
  refine ⟨⟨y * 2 / π - 1, ?_⟩, ?_⟩
  · constructor
    · linarith [div_nonneg (show 0 ≤ y * 2 by linarith) hp.le]
    · linarith [(div_le_iff₀ hp).2 (show y * 2 ≤ 2 * π by linarith)]
  · change Real.cos ((y * 2 / π - 1 + 1) * (π / 2)) = _
    congr 1
    field_simp
    ring

lemma inj : Function.Injective L := by
  intro p q h
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).mono
  intro t ht
  obtain ⟨x, rfl⟩ := onto t ht
  change p.eval (g x) = q.eval (g x)
  simpa [L] using congrArg (fun f : E => f x) h

lemma dims (n : ℕ) : FiniteDimensional ℝ (V n) ∧ Module.finrank ℝ (V n) = n + 1 := by
  let e := ((degreeLT ℝ (n + 1)).equivMapOfInjective L inj).symm.trans
    (degreeLTEquiv ℝ (n + 1))
  exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective, by
    simpa [V] using! e.finrank_eq⟩

lemma dense_V : Dense (⋃ n, (V n : Set E)) := by
  have sep : (aeval g : ℝ[X] →ₐ[ℝ] E).range.SeparatesPoints := by
    intro x y h
    refine ⟨g, ⟨g, ⟨X, aeval_X g⟩, rfl⟩, ?_⟩
    intro he
    have ht (u : ↥J) : θ u ∈ Icc 0 π := by
      obtain ⟨hu, hv⟩ := u.property
      unfold θ
      constructor <;> nlinarith [Real.pi_pos]
    have he' := Real.injOn_cos (ht x) (ht y) he
    exact h (Subtype.ext (by
      unfold θ at he'
      linarith [mul_right_cancel₀ (show π / 2 ≠ 0 by positivity) he']))
  intro f
  apply closure_mono _ (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
    (aeval g : ℝ[X] →ₐ[ℝ] E).range sep f : f ∈ closure (↑(aeval g : ℝ[X] →ₐ[ℝ] E).range : Set E))
  rintro _ ⟨p, rfl⟩
  refine mem_iUnion.mpr ⟨p.natDegree, p, mem_degreeLT.mpr ?_, rfl⟩
  exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self p.natDegree)

variable {N : ℕ}

def P (a : Fin N → ℝ) (z : ℂ) := ∑ i, (a i : ℂ) * z ^ (i : ℕ)
def Q (a : Fin N → ℝ) (w : ℂ) :=
  ∑ i, (a i : ℂ) * ((w ^ 2 + 1) / 2) ^ (i : ℕ) * w ^ (N - (i : ℕ))

lemma identityQ (a : Fin N → ℝ) {w : ℂ} (hw : w ≠ 0) :
    Q a w = P a ((w + w⁻¹) / 2) * w ^ N := by
  unfold P Q
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (w ^ 2 + 1) / 2 = (w + w⁻¹) / 2 * w by field_simp, mul_pow,
    mul_assoc (a i : ℂ) _ _ |>.symm, mul_assoc, ← pow_add, Nat.add_sub_of_le i.isLt.le]

lemma disk (a : Fin N → ℝ) (M : ℝ) (h : ∀ t ∈ J, ‖P a t‖ ≤ M)
    {w : ℂ} (hw : w ≠ 0) (hw' : ‖w‖ ≤ 1) :
    ‖P a ((w + w⁻¹) / 2)‖ * ‖w‖ ^ N ≤ M := by
  rw [← norm_pow, ← norm_mul, ← identityQ a hw]
  have hd : Differentiable ℂ (Q a) := by unfold Q; fun_prop
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0 : ℂ)) (r := 1)) hd.diffContOnCl
  · rw [frontier_ball 0 (by norm_num : (1 : ℝ) ≠ 0)]
    intro u hu
    have hu' : ‖u‖ = 1 := by simpa using hu
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu']; norm_num)
    rw [identityQ a hu0, norm_mul, norm_pow, hu', one_pow, mul_one,
      Complex.inv_eq_conj hu', show (u + (starRingEnd ℂ) u) / 2 = (u.re : ℂ) by
        rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring]
    exact h _ (abs_le.mp ((Complex.abs_re_le_norm u).trans_eq hu'))
  · rw [closure_ball 0 (by norm_num : (1 : ℝ) ≠ 0)]
    simpa using hw'

lemma growth (a : Fin N → ℝ) (M : ℝ) (h : ∀ t ∈ J, ‖P a t‖ ≤ M)
    (u : ℂ) (hu : |u.re| * N ≤ π / 2) :
    ‖P a ((Complex.exp u + Complex.exp (-u)) / 2)‖ ≤ Real.exp (π / 2) * M := by
  have aux (v : ℂ) (hv : v.re ≤ 0) (hl : -(π / 2) ≤ (N : ℝ) * v.re) :
      ‖P a ((Complex.exp v + Complex.exp (-v)) / 2)‖ ≤ Real.exp (π / 2) * M := by
    have d := disk a M h (Complex.exp_ne_zero v)
      (by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hv)
    rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Complex.exp_neg] at d
    rw [mul_comm (Real.exp _), ← div_inv_eq_mul, le_div_iff₀ (by positivity),
      ← Real.exp_neg]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) (norm_nonneg _)) d
  rcases le_total u.re 0 with h1 | h1
  · exact aux u h1 (by rw [abs_of_nonpos h1] at hu; nlinarith)
  · rw [add_comm]
    simpa only [neg_neg] using aux (-u) (by simpa) (by
      rw [abs_of_nonneg h1] at hu
      rw [Complex.neg_re]
      nlinarith)

def F (a : Fin N → ℝ) (z : ℂ) := P a (Complex.cos ((z + 1) * (π / 2 : ℂ)))

lemma circle (a : Fin N → ℝ) (M : ℝ) (h : ∀ t ∈ J, ‖P a t‖ ≤ M)
    (hN : 0 < (N : ℝ)) (x : ℝ) (z : ℂ) (hz : z ∈ sphere (x : ℂ) (N : ℝ)⁻¹) :
    ‖F a z‖ ≤ Real.exp (π / 2) * M := by
  unfold F Complex.cos
  rw [neg_mul]
  apply growth a M h
  have him := Complex.abs_im_le_norm (z - (x : ℂ))
  rw [mem_sphere_iff_norm.mp hz, Complex.sub_im, Complex.ofReal_im, sub_zero] at him
  simp [Complex.mul_re, Complex.mul_im, abs_mul, abs_of_pos (show 0 < π / 2 by positivity)]
  calc
    _ ≤ ((N : ℝ)⁻¹ * (π / 2)) * N := by
      gcongr
    _ = _ := by field_simp

lemma realDerivs (f : ℂ → ℂ) (hf : Differentiable ℂ f) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => (f x).re) = fun x : ℝ => (iteratedDeriv k f x).re := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    have hd : Differentiable ℂ (iteratedDeriv k f) :=
      ContDiff.differentiable_iteratedDeriv' k hf.contDiff
    exact (hd (x : ℂ)).hasDerivAt.real_of_complex.deriv

lemma castP (p : ℝ[X]) (hp : p ∈ degreeLT ℝ N) (t : ℝ) :
    P (degreeLTEquiv ℝ N ⟨p, hp⟩) t = ((p.eval t : ℝ) : ℂ) := by
  rw [eval_eq_sum_degreeLTEquiv hp]
  simp [P]

lemma Freal (p : ℝ[X]) (hp : p ∈ degreeLT ℝ N) (x : ↥J) :
    F (degreeLTEquiv ℝ N ⟨p, hp⟩) x.val = (L p x : ℂ) := by
  rw [show L p x = p.eval (g x) by simp [L], ← castP p hp]
  simp [F, g, θ]

lemma isMarkovFamily_V (α : ℝ) (hα : 1 ≤ α) : IsMarkovFamily V α := by
  refine ⟨dims, fun n => Submodule.map_mono (degreeLT_mono (Nat.le_succ _)), dense_V,
    fun k => (k.factorial : ℝ) * Real.exp (π / 2), fun k => by positivity, ?_⟩
  intro n p hp
  obtain ⟨q, hq, rfl⟩ := hp
  let a := degreeLTEquiv ℝ (n + 1) ⟨q, hq⟩
  have hd : Differentiable ℂ (F a) := by unfold F P; fun_prop
  have hc : ContDiff ℝ ⊤ (fun x : ℝ => (F a x).re) :=
    ContDiff.real_of_complex hd.contDiff
  refine ⟨fun x => (F a x).re, fun x => ?_, (hc.of_le le_top).contDiffOn, ?_⟩
  · change (F (degreeLTEquiv ℝ (n + 1) ⟨q, hq⟩) x.val).re = _
    rw [Freal, Complex.ofReal_re]
  have hm : ∀ t ∈ J, ‖P a t‖ ≤ ‖L q‖ := by
    intro t ht
    obtain ⟨x, rfl⟩ := onto t ht
    unfold a
    rw [castP, Complex.norm_real]
    simpa [L] using (L q).norm_coe_le_norm x
  intro k x hx
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1))
    (hd.contDiff.real_of_complex.contDiffAt) hx, realDerivs _ hd]
  have hn : 0 < (↑(n + 1) : ℝ) := by positivity
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (inv_pos.mpr hn) hd.diffContOnCl (circle a _ hm hn x)
  refine (Complex.abs_re_le_norm _).trans (hb.trans ?_)
  rw [inv_pow, div_inv_eq_mul]
  have hpow : (↑(n + 1) : ℝ) ^ k ≤ (↑(n + 1) : ℝ) ^ (α * (k : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by simp)
      (le_mul_of_one_le_left (by positivity) hα)
  calc
    _ = (k.factorial : ℝ) * Real.exp (π / 2) * (↑(n + 1) : ℝ) ^ k * ‖L q‖ := by ring
    _ ≤ _ := by gcongr

/-! Part 2: Equivalence `explicitU = V` via cosine recurrence -/

lemma cosineBasis_recurrence (m : ℕ) :
    cosineBasis (m + 2) + cosineBasis m = (2 : ℝ) • (g * cosineBasis (m + 1)) := by
  ext x
  change Real.cos (((m + 2 : ℕ) : ℝ) * ((x : ℝ) + 1) * (π / 2)) +
      Real.cos ((m : ℝ) * ((x : ℝ) + 1) * (π / 2)) =
    2 * (Real.cos (((x : ℝ) + 1) * (π / 2)) *
      Real.cos (((m + 1 : ℕ) : ℝ) * ((x : ℝ) + 1) * (π / 2)))
  have h1 : ((m + 2 : ℕ) : ℝ) * ((x : ℝ) + 1) * (π / 2) =
      ((m + 1 : ℕ) : ℝ) * ((x : ℝ) + 1) * (π / 2) + ((x : ℝ) + 1) * (π / 2) := by
    push_cast; ring
  have h2 : (m : ℝ) * ((x : ℝ) + 1) * (π / 2) =
      ((m + 1 : ℕ) : ℝ) * ((x : ℝ) + 1) * (π / 2) - ((x : ℝ) + 1) * (π / 2) := by
    push_cast; ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring

lemma cosineBasis_mem_V (m : ℕ) : cosineBasis m ∈ V m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      refine ⟨1, mem_degreeLT.mpr ?_, ?_⟩
      · simp
      · ext x; simp [L, cosineBasis]
    | 1 =>
      refine ⟨X, mem_degreeLT.mpr ?_, ?_⟩
      · simp
      · ext x; simp [L, cosineBasis, g, θ]
    | m + 2 =>
      obtain ⟨q1, hq1, hLq1⟩ := ih (m + 1) (by omega)
      obtain ⟨q0, hq0, hLq0⟩ := ih m (by omega)
      refine ⟨(2 : ℝ[X]) * X * q1 - q0, ?_, ?_⟩
      · have hq1' : q1.degree < ((m + 2 : ℕ) : WithBot ℕ) := mem_degreeLT.mp hq1
        have hq0'' : q0.degree < ((m + 1 : ℕ) : WithBot ℕ) := mem_degreeLT.mp hq0
        apply mem_degreeLT.mpr
        have h2X : ((2 : ℝ[X]) * X).degree ≤ 1 := by
          calc ((2 : ℝ[X]) * X).degree ≤ (2 : ℝ[X]).degree + X.degree := degree_mul_le _ _
            _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
            _ = 1 := by norm_num
        have hmul : ((2 : ℝ[X]) * X * q1).degree < ((m + 3 : ℕ) : WithBot ℕ) := by
          calc ((2 : ℝ[X]) * X * q1).degree
              ≤ ((2 : ℝ[X]) * X).degree + q1.degree := degree_mul_le _ _
            _ ≤ 1 + q1.degree := add_le_add h2X le_rfl
            _ < 1 + ((m + 2 : ℕ) : WithBot ℕ) := WithBot.add_lt_add_left (by simp) hq1'
            _ = ((m + 3 : ℕ) : WithBot ℕ) := by norm_cast; omega
        have hq0' : q0.degree < ((m + 3 : ℕ) : WithBot ℕ) :=
          lt_trans hq0'' (by exact_mod_cast (show m + 1 < m + 3 by omega))
        exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hmul hq0')
      · have hsub : cosineBasis (m + 2) = (2 : ℝ) • (g * cosineBasis (m + 1)) - cosineBasis m :=
          eq_sub_of_add_eq (cosineBasis_recurrence m)
        rw [hsub, ← hLq1, ← hLq0]
        ext x
        simp [L]
        ring

lemma explicitU_le_V (n : ℕ) : explicitU n ≤ V n := by
  rw [explicitU, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  exact Submodule.map_mono (degreeLT_mono (Nat.succ_le_of_lt m.isLt)) (cosineBasis_mem_V m.1)

lemma explicitU_mono {a b : ℕ} (h : a ≤ b) : explicitU a ≤ explicitU b := by
  rw [explicitU, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  exact Submodule.subset_span ⟨⟨m.1, lt_of_lt_of_le m.isLt (Nat.add_le_add_right h 1)⟩, rfl⟩

lemma mul_g_mem_explicitU {n : ℕ} {p : E} (hp : p ∈ explicitU n) : g * p ∈ explicitU (n + 1) := by
  refine Submodule.span_induction (p := fun p _ => g * p ∈ explicitU (n + 1)) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨⟨m, hm⟩, rfl⟩
    cases m with
    | zero =>
      have h0 : g * cosineBasis 0 = cosineBasis 1 := by
        ext x; simp [g, cosineBasis, θ]
      rw [h0]
      exact Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
    | succ k =>
      have hrec := cosineBasis_recurrence k
      have h1 : g * cosineBasis (k + 1) = (1 / 2 : ℝ) • (cosineBasis (k + 2) + cosineBasis k) := by
        rw [hrec, smul_smul]; norm_num
      rw [h1]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
      · exact Submodule.subset_span ⟨⟨k + 2, by omega⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ a hx

lemma L_X_pow_mem_explicitU (m : ℕ) : L (X ^ m) ∈ explicitU m := by
  induction m with
  | zero =>
    have h0 : L (X ^ 0) = cosineBasis 0 := by ext x; simp [L, cosineBasis]
    rw [h0]
    exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
  | succ m ih =>
    have h1 : L (X ^ (m + 1)) = g * L (X ^ m) := by
      ext x; simp [L, pow_succ, mul_comm]
    rw [h1]
    exact mul_g_mem_explicitU ih

lemma V_le_explicitU (n : ℕ) : V n ≤ explicitU n := by
  rintro _ ⟨q, hq, rfl⟩
  have hlt : q.natDegree < n + 1 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hq' : q.degree < ((n + 1 : ℕ) : WithBot ℕ) := mem_degreeLT.mp hq
      rw [degree_eq_natDegree hq0] at hq'
      exact_mod_cast hq'
  rw [Polynomial.as_sum_range' q (n + 1) hlt, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul]
  exact Submodule.smul_mem _ _ (explicitU_mono (Nat.lt_succ_iff.mp hi) (L_X_pow_mem_explicitU i))

lemma explicitU_eq_V : explicitU = V := by
  funext n
  exact le_antisymm (explicitU_le_V n) (V_le_explicitU n)

lemma isMarkovFamily_explicitU (α : ℝ) (hα : 1 ≤ α) : IsMarkovFamily explicitU α := by
  rw [explicitU_eq_V]
  exact isMarkovFamily_V α hα

/-! Part 3: Impossibility for `0 < α < 1` via midpoint evaluations and MVT -/

def samplePt (n : ℕ) (hn : 1 ≤ n) (i : Fin n) : ↥J :=
  ⟨-1 + (2 * (i.1 : ℝ) + 1) / (n : ℝ), by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hi_le : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
    constructor
    · have h1 : 0 ≤ (2 * (i.1 : ℝ) + 1) / (n : ℝ) := by positivity
      linarith
    · have h2 : (2 * (i.1 : ℝ) + 1) / (n : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hn_pos]
        linarith
      linarith⟩

lemma samplePt_mem_Ioo (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    (samplePt n hn i : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hi_le : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  constructor
  · change -1 < -1 + (2 * (i.1 : ℝ) + 1) / (n : ℝ)
    have h1 : 0 < (2 * (i.1 : ℝ) + 1) / (n : ℝ) := by positivity
    linarith
  · change -1 + (2 * (i.1 : ℝ) + 1) / (n : ℝ) < 1
    have h2 : (2 * (i.1 : ℝ) + 1) / (n : ℝ) < 2 := by
      rw [div_lt_iff₀ hn_pos]
      linarith
    linarith

lemma exists_close_samplePt (n : ℕ) (hn : 1 ≤ n) (y : ↥J) :
    ∃ i : Fin n, |(y : ℝ) - (samplePt n hn i : ℝ)| ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let t : ℝ := ((y : ℝ) + 1) / 2 * (n : ℝ)
  have ht0 : 0 ≤ t := by
    have hy1 : -1 ≤ (y : ℝ) := y.2.1
    dsimp [t]
    nlinarith
  have htn : t ≤ (n : ℝ) := by
    have hy2 : (y : ℝ) ≤ 1 := y.2.2
    dsimp [t]
    nlinarith
  by_cases hteq : t = (n : ℝ)
  · refine ⟨⟨n - 1, by omega⟩, ?_⟩
    have hy1 : (y : ℝ) = 1 := by
      dsimp [t] at hteq
      nlinarith
    have hsub : (y : ℝ) - (samplePt n hn ⟨n - 1, by omega⟩ : ℝ) = 1 / (n : ℝ) := by
      simp only [samplePt, hy1]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn]; simp
      rw [hcast]
      field_simp
      ring
    rw [hsub, abs_of_pos (by positivity)]
  · have htlt : t < (n : ℝ) := lt_of_le_of_ne htn hteq
    let k : ℕ := Nat.floor t
    have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht0
    have ht_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
    have hk_lt : k < n := by
      have : (k : ℝ) < (n : ℝ) := lt_of_le_of_lt hk_le htlt
      exact_mod_cast this
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    rw [abs_le]
    have hlo : (2 * (k : ℝ)) / (n : ℝ) ≤ (y : ℝ) + 1 := by
      rw [div_le_iff₀ hn_pos]
      dsimp [t] at hk_le
      linarith
    have hhi : (y : ℝ) + 1 ≤ (2 * (k : ℝ) + 2) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      dsimp [t] at ht_lt
      linarith
    change -(1 / (n : ℝ)) ≤ (y : ℝ) - (-1 + (2 * (k : ℝ) + 1) / (n : ℝ)) ∧
      (y : ℝ) - (-1 + (2 * (k : ℝ) + 1) / (n : ℝ)) ≤ 1 / (n : ℝ)
    have hsplit1 : (2 * (k : ℝ) + 1) / (n : ℝ) - 1 / (n : ℝ) = (2 * (k : ℝ)) / (n : ℝ) := by
      ring
    have hsplit2 : (2 * (k : ℝ) + 1) / (n : ℝ) + 1 / (n : ℝ) = (2 * (k : ℝ) + 2) / (n : ℝ) := by
      ring
    constructor <;> linarith

lemma markov_lower_bound {U : ℕ → Submodule ℝ E} {α : ℝ} (hU : IsMarkovFamily U α) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → 1 ≤ C * ((↑(n + 1) : ℝ) ^ α) * (1 / (n : ℝ)) := by
  rcases hU with ⟨hdim, _, _, B, hBpos, hbound⟩
  refine ⟨B 1, hBpos 1, ?_⟩
  intro n hn
  have : FiniteDimensional ℝ (U n) := (hdim n).1
  let ev : U n →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun p i => p.1 (samplePt n hn i)
      map_add' := fun p q => by ext i; rfl
      map_smul' := fun c p => by ext i; rfl }
  have hnotinj : ¬ Function.Injective ev := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [(hdim n).2, Module.finrank_fin_fun] at hle
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨p1, p2, heq, hne⟩ := hnotinj
  let p : U n := p1 - p2
  have hp_ne : p.1 ≠ 0 := fun h0 => hne (sub_eq_zero.mp (Subtype.ext h0))
  have hp_norm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
  have hp_zero : ∀ i : Fin n, p.1 (samplePt n hn i) = 0 := fun i => by
    have hfi : p1.1 (samplePt n hn i) = p2.1 (samplePt n hn i) := congrFun heq i
    change p1.1 (samplePt n hn i) - p2.1 (samplePt n hn i) = 0
    linarith
  have : Nonempty ↥J := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨y, _, hy_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_abs.comp p.1.continuous).continuousOn
  have hy_norm : |p.1 y| = ‖p.1‖ := by
    refine le_antisymm ?_ ?_
    · simpa [Real.norm_eq_abs] using p.1.norm_coe_le_norm y
    · rw [ContinuousMap.norm_le _ (abs_nonneg _)]
      intro z
      simpa [Real.norm_eq_abs] using hy_max (Set.mem_univ z)
  obtain ⟨i, hi_close⟩ := exists_close_samplePt n hn y
  obtain ⟨f, hf_eq, hf_smooth, hf_bound⟩ := hbound n p.1 p.2
  have hf_diff : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      DifferentiableAt ℝ f z ∧ deriv f z = iteratedDerivWithin 1 f J z := by
    intro z hz
    have hnhds : J ∈ nhds z := Icc_mem_nhds hz.1 hz.2
    have hda : DifferentiableAt ℝ f z :=
      (hf_smooth.differentiableOn (by simp)).differentiableAt hnhds
    refine ⟨hda, ?_⟩
    rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds hnhds]
  set a : ℝ := (samplePt n hn i : ℝ)
  set b : ℝ := (y : ℝ)
  have ha_ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := samplePt_mem_Ioo n hn i
  have hfa : f a = 0 := by
    rw [hf_eq (samplePt n hn i), hp_zero i]
  have hfb : |f b| = ‖p.1‖ := by
    rw [hf_eq y, hy_norm]
  have hab_ne : a ≠ b := by
    intro heq_ab
    have : ‖p.1‖ = 0 := by rw [← hfb, ← heq_ab, hfa, abs_zero]
    linarith
  have hderiv_bound : ∀ c ∈ Set.Ioo (-1 : ℝ) 1,
      |deriv f c| ≤ B 1 * ((↑(n + 1) : ℝ) ^ α) * ‖p.1‖ := by
    intro c hc
    rw [(hf_diff c hc).2]
    have h1 := hf_bound 1 c (Set.Ioo_subset_Icc_self hc)
    simpa using h1
  have hB1 : 0 < B 1 := hBpos 1
  have hbound_nonneg : 0 ≤ B 1 * ((↑(n + 1) : ℝ) ^ α) * ‖p.1‖ :=
    mul_nonneg (mul_nonneg hB1.le (by positivity)) (norm_nonneg _)
  have hmain_ineq : ‖p.1‖ ≤ B 1 * ((↑(n + 1) : ℝ) ^ α) * ‖p.1‖ * (1 / (n : ℝ)) := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · have hIcc : Set.Icc a b ⊆ J := fun z hz => ⟨le_trans ha_ioo.1.le hz.1, le_trans hz.2 y.2.2⟩
      have hIoo : Set.Ioo a b ⊆ Set.Ioo (-1 : ℝ) 1 :=
        fun z hz => ⟨lt_trans ha_ioo.1 hz.1, lt_of_lt_of_le hz.2 y.2.2⟩
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt
        (hf_smooth.continuousOn.mono hIcc)
        (fun z hz => (hf_diff z (hIoo hz)).1.differentiableWithinAt)
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      have hmul : f b = deriv f c * (b - a) := by
        rw [hslope, hfa, sub_zero, div_mul_cancel₀ _ hba]
      calc ‖p.1‖ = |f b| := hfb.symm
        _ = |deriv f c| * |b - a| := by rw [hmul, abs_mul]
        _ ≤ (B 1 * ((↑(n + 1) : ℝ) ^ α) * ‖p.1‖) * (1 / (n : ℝ)) :=
            mul_le_mul (hderiv_bound c (hIoo hc)) hi_close (abs_nonneg _) hbound_nonneg
    · have hIcc : Set.Icc b a ⊆ J := fun z hz => ⟨le_trans y.2.1 hz.1, le_trans hz.2 ha_ioo.2.le⟩
      have hIoo : Set.Ioo b a ⊆ Set.Ioo (-1 : ℝ) 1 :=
        fun z hz => ⟨lt_of_le_of_lt y.2.1 hz.1, lt_trans hz.2 ha_ioo.2⟩
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hgt
        (hf_smooth.continuousOn.mono hIcc)
        (fun z hz => (hf_diff z (hIoo hz)).1.differentiableWithinAt)
      have hab : a - b ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
      have hmul : -f b = deriv f c * (a - b) := by
        rw [hslope, hfa, zero_sub, div_mul_cancel₀ _ hab]
      have hab_close : |a - b| ≤ 1 / (n : ℝ) := by
        rw [abs_sub_comm]; exact hi_close
      calc ‖p.1‖ = |-f b| := by rw [abs_neg, hfb]
        _ = |deriv f c| * |a - b| := by rw [hmul, abs_mul]
        _ ≤ (B 1 * ((↑(n + 1) : ℝ) ^ α) * ‖p.1‖) * (1 / (n : ℝ)) :=
            mul_le_mul (hderiv_bound c (hIoo hc)) hab_close (abs_nonneg _) hbound_nonneg
  have hrew : B 1 * ((↑(n + 1) : ℝ) ^ α) * ‖p.1‖ * (1 / (n : ℝ)) =
      (B 1 * ((↑(n + 1) : ℝ) ^ α) * (1 / (n : ℝ))) * ‖p.1‖ := by ring
  rw [hrew] at hmain_ineq
  exact le_of_mul_le_mul_right (by simpa using hmain_ineq) hp_norm_pos

lemma one_le_of_hasMarkov {α : ℝ} (hα_pos : 0 < α)
    (h : ∃ U : ℕ → Submodule ℝ E, IsMarkovFamily U α) : 1 ≤ α := by
  by_contra hlt
  push Not at hlt
  obtain ⟨U, hU⟩ := h
  obtain ⟨C, hCpos, hlb⟩ := markov_lower_bound hU
  let M : ℝ := max 1 (C * (2 : ℝ) ^ α)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMC : C * (2 : ℝ) ^ α ≤ M := le_max_right _ _
  have h1α : 0 < 1 - α := sub_pos.mpr hlt
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (M ^ (1 / (1 - α)))
  have hMpow_ge1 : 1 ≤ M ^ (1 / (1 - α)) :=
    Real.one_le_rpow hM1 (by positivity)
  have hn1_real : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt hMpow_ge1 hn_gt
  have hn1 : 1 ≤ n := by
    have : 1 < n := by exact_mod_cast hn1_real
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hM_lt : M < (n : ℝ) ^ (1 - α) := by
    calc M = M ^ ((1 / (1 - α)) * (1 - α)) := by
            rw [one_div_mul_cancel (ne_of_gt h1α), Real.rpow_one]
      _ = (M ^ (1 / (1 - α))) ^ (1 - α) := by
            rw [Real.rpow_mul (by linarith)]
      _ < (n : ℝ) ^ (1 - α) :=
            Real.rpow_lt_rpow (by positivity) hn_gt h1α
  have hsub : (n : ℝ) ^ (1 - α) = (n : ℝ) / (n : ℝ) ^ α := by
    rw [Real.rpow_sub hn_pos, Real.rpow_one]
  rw [hsub] at hM_lt
  have hM_prod : M * ((n : ℝ) ^ α) / (n : ℝ) < 1 := by
    rw [div_lt_one hn_pos]
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos hn_pos α)).mp hM_lt
  have hn_plus_le : ((↑(n + 1) : ℝ) ^ α) ≤ (2 : ℝ) ^ α * (n : ℝ) ^ α := by
    rw [← Real.mul_rpow (by positivity) hn_pos.le]
    refine Real.rpow_le_rpow (by positivity) ?_ hα_pos.le
    push_cast
    linarith
  have hcontra : C * ((↑(n + 1) : ℝ) ^ α) * (1 / (n : ℝ)) < 1 := by
    calc C * ((↑(n + 1) : ℝ) ^ α) * (1 / (n : ℝ))
        ≤ C * ((2 : ℝ) ^ α * (n : ℝ) ^ α) * (1 / (n : ℝ)) := by gcongr
      _ = (C * (2 : ℝ) ^ α) * ((n : ℝ) ^ α) / (n : ℝ) := by ring
      _ ≤ M * ((n : ℝ) ^ α) / (n : ℝ) := by gcongr
      _ < 1 := hM_prod
  linarith [hlb n hn1]

end OMA.P_mo_81933_c3

theorem OMA.solution : type_of% @OMA.S_mo_81933_c3.main := by
  refine ⟨?_, OMA.P_mo_81933_c3.isMarkovFamily_explicitU⟩
  intro α hα
  exact ⟨OMA.P_mo_81933_c3.one_le_of_hasMarkov hα,
    fun h1 => ⟨explicitU, OMA.P_mo_81933_c3.isMarkovFamily_explicitU α h1⟩⟩

end
