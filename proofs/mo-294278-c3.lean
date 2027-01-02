import OMAStatements.S_mo_294278_c3

/-!
Uniform proof of the alcoved polytope conjecture, the polar dual root polytope
projection lemma, and the exact root-theoretic formula for `M_Φ` from
MathOverflow 294278 (https://mathoverflow.net/questions/294278).

The rank-one orthogonal projection lemmas (`flipRoot`, `flip_dot`, `flip_twice`,
`coeff`, `coeff_pos`, `eigen`, `proj`, `proj_dot`, `product_nonneg`) are adapted
from `mo-294278-c2`.
-/

namespace OMA.P_mo_294278_c3
open OMA.S_mo_294278_c3
open scoped RealInnerProductSpace Pointwise

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! Section 1: Rank-one orthogonal projection machinery (adapted from `mo-294278-c2`) -/

noncomputable def flipRoot (a z : E) : E := z - pairing z a • a

lemma pairing_eq_inner_coroot (x a : E) : pairing x a = ⟪x, coroot a⟫ := by
  rw [pairing, coroot, real_inner_smul_right]
  ring

lemma pairing_self {a : E} (ha : a ≠ 0) : pairing a a = 2 := by
  rw [pairing, mul_div_cancel_right₀ _ (real_inner_self_pos.mpr ha).ne']

lemma flip_self {a : E} (ha : a ≠ 0) : flipRoot a a = -a := by
  rw [flipRoot, pairing_self ha, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]

lemma flip_dot {a : E} (ha : a ≠ 0) (z : E) :
    ⟪flipRoot a z, a⟫ = -⟪z, a⟫ := by
  have h : ⟪a, a⟫ ≠ 0 := (real_inner_self_pos.mpr ha).ne'
  rw [flipRoot, inner_sub_left, real_inner_smul_left, pairing, div_mul_cancel₀ _ h]
  ring

lemma flip_inner {a : E} (ha : a ≠ 0) (x y : E) :
    ⟪flipRoot a x, flipRoot a y⟫ = ⟪x, y⟫ := by
  have h : ⟪a, a⟫ ≠ 0 := (real_inner_self_pos.mpr ha).ne'
  simp only [flipRoot, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, pairing]
  rw [real_inner_comm y a]
  field_simp [h]
  ring

lemma flip_twice {a : E} (ha : a ≠ 0) (z : E) :
    flipRoot a (flipRoot a z) = z := by
  have h : pairing (flipRoot a z) a = -pairing z a := by
    unfold pairing
    rw [flip_dot ha, mul_neg, neg_div]
  change flipRoot a z - pairing (flipRoot a z) a • a = z
  rw [h, neg_smul, sub_neg_eq_add, flipRoot, sub_add_cancel]

noncomputable def coeff (S : Finset E) (a : E) : ℝ :=
  ∑ z ∈ S, ⟪z, a⟫ ^ 2 / ⟪a, a⟫

lemma coeff_pos {S : Finset E} {a : E} (ha : a ≠ 0) (haS : a ∈ S) : 0 < coeff S a := by
  have h := real_inner_self_pos.mpr ha
  exact Finset.sum_pos' (fun z _ => div_nonneg (sq_nonneg _) h.le)
    ⟨a, haS, div_pos (pow_pos h _) h⟩

lemma eigen {S : Finset E} {a : E} (ha : a ≠ 0) (hs : ∀ z ∈ S, flipRoot a z ∈ S) (x : E) :
    ∑ z ∈ S, ⟪x, z⟫ * ⟪z, a⟫ = coeff S a * ⟪x, a⟫ := by
  let f := fun z : E => ⟪x, z⟫ * ⟪z, a⟫
  have reindex : ∑ z ∈ S, f (flipRoot a z) = ∑ z ∈ S, f z :=
    Finset.sum_nbij' (flipRoot a) (flipRoot a) hs hs
      (fun z _ => flip_twice ha z) (fun z _ => flip_twice ha z) (fun _ _ => rfl)
  have h : ∑ z ∈ S, (f z + f (flipRoot a z)) = 2 * (coeff S a * ⟪x, a⟫) := by
    rw [coeff, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp [f]
    rw [flip_dot ha, flipRoot, inner_sub_right, real_inner_smul_right, pairing]
    ring
  rw [Finset.sum_add_distrib, reindex] at h
  change ∑ z ∈ S, f z = _
  linarith

noncomputable def proj (S : Finset E) (x : E) : E :=
  ∑ z ∈ S, (⟪x, z⟫ / coeff S z) • z

lemma proj_dot {S : Finset E} (hn : ∀ z ∈ S, z ≠ 0)
    (hs : ∀ a ∈ S, ∀ z ∈ S, flipRoot a z ∈ S) (x : E) {a : E} (ha : a ∈ S) :
    ⟪proj S x, a⟫ = ⟪x, a⟫ := by
  have ev := fun z hz => eigen (hn z hz) (hs z hz)
  apply mul_left_cancel₀ (coeff_pos (hn a ha) ha).ne'
  rw [proj, sum_inner, Finset.mul_sum, ← ev a ha x]
  refine Finset.sum_congr rfl fun z hz => ?_
  have eq : coeff S a * ⟪z, a⟫ = coeff S z * ⟪z, a⟫ := by
    rw [← ev a ha z, real_inner_comm a z, ← ev z hz a]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [real_inner_comm w z, real_inner_comm a w, mul_comm]
  rw [real_inner_smul_left, mul_left_comm, eq, ← mul_assoc,
    div_mul_cancel₀ _ (coeff_pos (hn z hz) hz).ne']

lemma proj_mem_span {S : Finset E} (x : E) : proj S x ∈ Submodule.span ℝ (S : Set E) :=
  Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ha)

lemma proj_ortho {S : Finset E} (hn : ∀ z ∈ S, z ≠ 0)
    (hs : ∀ a ∈ S, ∀ z ∈ S, flipRoot a z ∈ S) (x : E)
    {y : E} (hy : y ∈ Submodule.span ℝ (S : Set E)) :
    ⟪x - proj S x, y⟫ = 0 := by
  induction hy using Submodule.span_induction with
  | mem a ha =>
    rw [inner_sub_left, proj_dot hn hs x ha, sub_self]
  | zero => simp
  | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
  | smul r a _ ha => rw [real_inner_smul_right, ha, mul_zero]

lemma product_nonneg {x u a : E} (hi : ∃ k : ℤ, pairing x a = k)
    (hm : |pairing u a| ≤ 1) (ha : a ≠ 0) : 0 ≤ ⟪x, a⟫ * ⟪x + u, a⟫ := by
  obtain ⟨k, hk⟩ := hi
  have h := real_inner_self_pos.mpr ha
  have hu : -1 ≤ pairing u a ∧ pairing u a ≤ 1 := abs_le.mp hm
  unfold pairing at hk hu
  have hx := (div_eq_iff h.ne').mp hk
  have hl := (le_div_iff₀ h).mp hu.1
  have hr := (div_le_iff₀ h).mp hu.2
  rw [inner_add_left]
  rcases lt_trichotomy k 0 with neg | zero | pos
  · have kn : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have := mul_le_mul_of_nonneg_right kn h.le
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · rw [zero, Int.cast_zero, zero_mul] at hx
    rw [show ⟪x, a⟫ = 0 by linarith, zero_mul]
  · have kp : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have := mul_le_mul_of_nonneg_right kp h.le
    exact mul_nonneg (by linarith) (by linarith)

lemma neg_pairing_le_proj_bound {S : Finset E}
    (hn : ∀ z ∈ S, z ≠ 0) (hs : ∀ a ∈ S, ∀ z ∈ S, flipRoot a z ∈ S)
    {u : E} (hu : u ∈ Submodule.span ℝ (S : Set E))
    (hm : ∀ a ∈ S, |pairing u a| ≤ 1)
    {x : E} (hx : x ≠ 0) (hi : ∀ a ∈ S, ∃ k : ℤ, pairing x a = k) :
    -pairing u x ≤ 2 * ⟪proj S x, proj S x⟫ / ⟪x, x⟫ := by
  have hproj : 0 ≤ ⟪proj S x, x + u⟫ := by
    rw [proj, sum_inner]
    refine Finset.sum_nonneg fun a ha => ?_
    rw [real_inner_smul_left, real_inner_comm (x + u) a, div_mul_eq_mul_div]
    exact div_nonneg (product_nonneg (hi a ha) (hm a ha) (hn a ha))
      (coeff_pos (hn a ha) ha).le
  have ho_u : ⟪x - proj S x, u⟫ = 0 := proj_ortho hn hs x hu
  have ho_p : ⟪x - proj S x, proj S x⟫ = 0 := proj_ortho hn hs x (proj_mem_span x)
  have hxx : ⟪x - proj S x, x - proj S x⟫ = ⟪x, x⟫ - ⟪proj S x, proj S x⟫ := by
    rw [inner_sub_right, ho_p, sub_zero, inner_sub_left, real_inner_comm x (proj S x)]
    have hpx : ⟪x, proj S x⟫ = ⟪proj S x, proj S x⟫ := by
      rw [inner_sub_left] at ho_p
      linarith
    linarith
  have hge : ⟪x, x⟫ - ⟪proj S x, proj S x⟫ ≤ ⟪x, x + u⟫ := by
    have h1 : ⟪x - proj S x, x + u⟫ = ⟪x - proj S x, x - proj S x⟫ := by
      rw [inner_add_right, ho_u, add_zero, inner_sub_right, ho_p, sub_zero]
    rw [inner_sub_left] at h1
    linarith
  rw [inner_add_right, real_inner_comm u x] at hge
  have hpos := real_inner_self_pos.mpr hx
  unfold pairing
  rw [← neg_div, div_le_div_iff_of_pos_right hpos]
  linarith

lemma abs_pairing_le_proj_bound {S : Finset E}
    (hn : ∀ z ∈ S, z ≠ 0) (hs : ∀ a ∈ S, ∀ z ∈ S, flipRoot a z ∈ S)
    {u : E} (hu : u ∈ Submodule.span ℝ (S : Set E))
    (hm : ∀ a ∈ S, |pairing u a| ≤ 1)
    {x : E} (hx : x ≠ 0) (hi : ∀ a ∈ S, ∃ k : ℤ, pairing x a = k) :
    |pairing u x| ≤ 2 * ⟪proj S x, proj S x⟫ / ⟪x, x⟫ := by
  rw [abs_le]
  constructor
  · have := neg_pairing_le_proj_bound hn hs hu hm hx hi
    linarith
  · have hm_neg : ∀ a ∈ S, |pairing (-u) a| ≤ 1 := by
      intro a ha
      have he : pairing (-u) a = -pairing u a := by
        simp [pairing, inner_neg_left, neg_div]
      rw [he, abs_neg]
      exact hm a ha
    have hneg := neg_pairing_le_proj_bound hn hs (Submodule.neg_mem _ hu) hm_neg hx hi
    have he : pairing (-u) x = -pairing u x := by
      simp [pairing, inner_neg_left, neg_div]
    rw [he, neg_neg] at hneg
    exact hneg

lemma proj_bound_lt_two {S : Finset E}
    (hn : ∀ z ∈ S, z ≠ 0) (hs : ∀ a ∈ S, ∀ z ∈ S, flipRoot a z ∈ S)
    {x : E} (hx : x ≠ 0) (hxU : x ∉ Submodule.span ℝ (S : Set E)) :
    2 * ⟪proj S x, proj S x⟫ / ⟪x, x⟫ < 2 := by
  have hpos := real_inner_self_pos.mpr hx
  have ho_p : ⟪x - proj S x, proj S x⟫ = 0 := proj_ortho hn hs x (proj_mem_span x)
  have hr : 0 < ⟪x - proj S x, x - proj S x⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (fun e => hxU (e.symm ▸ proj_mem_span x)))
  have hxx : ⟪x - proj S x, x - proj S x⟫ = ⟪x, x⟫ - ⟪proj S x, proj S x⟫ := by
    rw [inner_sub_right, ho_p, sub_zero, inner_sub_left, real_inner_comm x (proj S x)]
    have hpx : ⟪x, proj S x⟫ = ⟪proj S x, proj S x⟫ := by
      rw [inner_sub_left] at ho_p
      linarith
    linarith
  rw [div_lt_iff₀ hpos]
  linarith

/-! Section 2: Alcoved polytope conjecture and polar dual projection lemma -/

theorem part1 [FiniteDimensional ℝ E] (R : Finset E) (H : CrystRootSystem R)
    (X : Set E) (hXR : X ⊆ (R : Set E)) :
    let U : Submodule ℝ E := Submodule.span ℝ X
    let R' : Set E := (R : Set E) ∩ (U : Set E)
    alcovedPolytope R' ⊆ interior ((2 : ℝ) • alcovedPolytope (R : Set E)) ∧
    (X.Nonempty → ∃ κ : ℝ, 1 ≤ κ ∧ κ < 2 ∧
      alcovedPolytope R' ⊆ κ • alcovedPolytope (R : Set E) ∧
      (fun x => (Submodule.orthogonalProjection U x : E)) ''
        convexHull ℝ (coroot '' (R : Set E)) ⊆
        κ • convexHull ℝ (coroot '' R')) := by
  classical
  intro U R'
  let S : Finset E := R.filter (· ∈ U)
  have hSR' : (S : Set E) = R' := by
    ext x
    simp [S, R']
  have hspanS : Submodule.span ℝ (S : Set E) = U := by
    apply le_antisymm
    · rw [Submodule.span_le, hSR']
      exact Set.inter_subset_right
    · exact Submodule.span_mono (fun x hx => by
        rw [hSR']
        exact ⟨hXR hx, Submodule.subset_span hx⟩)
  have hn : ∀ a ∈ S, a ≠ 0 := fun a ha => H.nonzero a (Finset.mem_filter.mp ha).1
  have hs : ∀ a ∈ S, ∀ z ∈ S, flipRoot a z ∈ S := by
    intro a ha z hz
    obtain ⟨ar, au⟩ := Finset.mem_filter.mp ha
    obtain ⟨zr, zu⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨H.reflect a ar z zr, U.sub_mem zu (U.smul_mem _ au)⟩
  let outs : Finset E := R.filter (· ∉ U)
  let vals : Finset ℝ := insert (1 : ℝ) (outs.image (fun x => 2 * ⟪proj S x, proj S x⟫ / ⟪x, x⟫))
  let κ : ℝ := vals.max' (Finset.insert_nonempty _ _)
  have hκ1 : 1 ≤ κ := Finset.le_max' vals 1 (Finset.mem_insert_self _ _)
  have hκ2 : κ < 2 := by
    rw [Finset.max'_lt_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · norm_num
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hxR, hxU⟩ := Finset.mem_filter.mp hx
      exact proj_bound_lt_two hn hs (H.nonzero x hxR) (hspanS.symm ▸ hxU)
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hbound : ∀ v ∈ alcovedPolytope R', ∀ a ∈ R, |pairing v a| ≤ κ := by
    intro v hv a ha
    have hvU : v ∈ Submodule.span ℝ (S : Set E) := by
      rw [hSR']
      exact hv.1
    have hvm : ∀ c ∈ S, |pairing v c| ≤ 1 := fun c hc => hv.2 c (hSR' ▸ hc)
    by_cases haU : a ∈ U
    · exact (hvm a (Finset.mem_filter.mpr ⟨ha, haU⟩)).trans hκ1
    · have hle := abs_pairing_le_proj_bound hn hs hvU hvm (H.nonzero a ha)
        (fun c hc => H.integral c (Finset.mem_filter.mp hc).1 a ha)
      refine hle.trans (Finset.le_max' vals _ (Finset.mem_insert_of_mem ?_))
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, haU⟩)
  have hpoly_sub : alcovedPolytope R' ⊆ κ • alcovedPolytope (R : Set E) := by
    intro v hv
    refine ⟨κ⁻¹ • v, ⟨?_, ?_⟩, smul_inv_smul₀ hκ_pos.ne' v⟩
    · rw [H.span_eq_top]
      trivial
    · intro a ha
      have he : pairing (κ⁻¹ • v) a = κ⁻¹ * pairing v a := by
        simp [pairing, real_inner_smul_left]
        ring
      rw [he, abs_mul, abs_of_pos (inv_pos.mpr hκ_pos)]
      exact (mul_le_mul_of_nonneg_left (hbound v hv a ha) (inv_nonneg.mpr hκ_pos.le)).trans
        (by rw [inv_mul_cancel₀ hκ_pos.ne'])
  constructor
  · let O : Set E := {v : E | ∀ a ∈ R, |pairing v a| < 2}
    have hO_open : IsOpen O := by
      have hEq : O = ⋂ a ∈ R, {v : E | |pairing v a| < 2} := by
        ext v; simp [O]
      rw [hEq]
      refine (R.finite_toSet).isOpen_biInter fun a _ => ?_
      have hcont : Continuous (fun v : E => |pairing v a|) := by
        unfold pairing
        fun_prop
      exact isOpen_lt hcont continuous_const
    have hO_sub : O ⊆ (2 : ℝ) • alcovedPolytope (R : Set E) := by
      intro v hv
      refine ⟨(2 : ℝ)⁻¹ • v, ⟨?_, ?_⟩, smul_inv_smul₀ (by norm_num) v⟩
      · rw [H.span_eq_top]
        trivial
      · intro a ha
        have he : pairing ((2 : ℝ)⁻¹ • v) a = (2 : ℝ)⁻¹ * pairing v a := by
          simp [pairing, real_inner_smul_left]
          ring
        rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
        linarith [hv a ha]
    exact fun v hv => interior_maximal hO_sub hO_open (fun a ha => lt_of_le_of_lt (hbound v hv a ha) hκ2)
  · intro hX
    refine ⟨κ, hκ1, hκ2, hpoly_sub, ?_⟩
    let K : Set E := κ • convexHull ℝ (coroot '' R')
    have hK_conv : Convex ℝ K := (convex_convexHull ℝ _).smul κ
    have hK_compact : IsCompact K := by
      have hfin : (coroot '' R').Finite := (S.finite_toSet.image coroot).subset (by rw [hSR'])
      exact (hfin.isCompact_convexHull ℝ).smul κ
    have hK_closed : IsClosed K := hK_compact.isClosed
    have hK_subU : K ⊆ (U : Set E) := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := hy
      refine U.smul_mem κ ?_
      have hsub : coroot '' R' ⊆ (U : Set E) := by
        rintro _ ⟨a, ha, rfl⟩
        exact U.smul_mem _ ha.2
      exact convexHull_min hsub U.convex hz
    have h0K : (0 : E) ∈ K := by
      obtain ⟨x₀, hx₀⟩ := hX
      have hx₀S : x₀ ∈ S := Finset.mem_filter.mpr ⟨hXR hx₀, Submodule.subset_span hx₀⟩
      have hnegS : -x₀ ∈ S := by
        rw [← flip_self (hn x₀ hx₀S)]
        exact hs x₀ hx₀S x₀ hx₀S
      have h1 : coroot x₀ ∈ convexHull ℝ (coroot '' R') :=
        subset_convexHull ℝ _ ⟨x₀, hSR' ▸ hx₀S, rfl⟩
      have h2 : coroot (-x₀) ∈ convexHull ℝ (coroot '' R') :=
        subset_convexHull ℝ _ ⟨-x₀, hSR' ▸ hnegS, rfl⟩
      have hcor : coroot (-x₀) = -coroot x₀ := by
        simp [coroot]
      have h0c : (0 : E) ∈ convexHull ℝ (coroot '' R') := by
        have hcomb := (convex_convexHull ℝ _ ) h1 h2
          (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
        rw [hcor, smul_neg, add_neg_cancel] at hcomb
        exact hcomb
      exact ⟨0, h0c, smul_zero κ⟩
    let πL : E →ₗ[ℝ] E := U.subtype.comp (Submodule.orthogonalProjection U).toLinearMap
    have hsub_gen : ∀ b ∈ R, πL (coroot b) ∈ K := by
      intro b hb
      by_contra hpK
      obtain ⟨φ, t, hφK, hφp⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hpK
      let w₀ : E := (InnerProductSpace.toDual ℝ E).symm φ
      let w : E := (Submodule.orthogonalProjection U w₀ : E)
      have hwU : w ∈ U := (Submodule.orthogonalProjection U w₀).2
      have hφ_eq : ∀ y ∈ U, φ y = ⟪w, y⟫ := by
        intro y hy
        have h1 : φ y = ⟪w₀, y⟫ := (InnerProductSpace.toDual_symm_apply (y := φ) (x := y)).symm
        have h2 : ⟪w₀ - w, y⟫ = 0 := U.starProjection_inner_eq_zero w₀ y hy
        rw [inner_sub_left] at h2
        linarith
      have ht_pos : 0 < t := by
        have := hφK 0 h0K
        rw [hφ_eq 0 U.zero_mem, inner_zero_right] at this
        exact this
      let v : E := (κ / t) • w
      have hvU : v ∈ Submodule.span ℝ R' := by
        rw [← hSR', hspanS]
        exact U.smul_mem _ hwU
      have hv_alc : v ∈ alcovedPolytope R' := by
        refine ⟨hvU, fun a ha => ?_⟩
        have haS : a ∈ S := Finset.mem_coe.mp (hSR'.symm ▸ ha)
        have hnegS : -a ∈ S := by
          rw [← flip_self (hn a haS)]
          exact hs a haS a haS
        have hka : κ • coroot a ∈ K := ⟨coroot a, subset_convexHull ℝ _ ⟨a, ha, rfl⟩, rfl⟩
        have hkna : -(κ • coroot a) ∈ K := by
          refine ⟨coroot (-a), subset_convexHull ℝ _ ⟨-a, hSR' ▸ hnegS, rfl⟩, ?_⟩
          simp [coroot]
        have h1 : ⟪w, κ • coroot a⟫ < t := by
          rw [← hφ_eq _ (hK_subU hka)]
          exact hφK _ hka
        have h2 : -⟪w, κ • coroot a⟫ < t := by
          rw [← inner_neg_right, ← hφ_eq _ (hK_subU hkna)]
          exact hφK _ hkna
        have habs : |⟪w, κ • coroot a⟫| < t := abs_lt.mpr ⟨by linarith, h1⟩
        have hpair : pairing v a = ⟪w, κ • coroot a⟫ / t := by
          rw [pairing_eq_inner_coroot, real_inner_smul_left, real_inner_smul_right]
          ring
        rw [hpair, abs_div, abs_of_pos ht_pos]
        exact (div_lt_one ht_pos).mpr habs |>.le
      have hvb : pairing v b ≤ κ := (le_abs_self _).trans (hbound v hv_alc b hb)
      have hvp : κ < pairing v b := by
        have hpU : πL (coroot b) ∈ U := (Submodule.orthogonalProjection U (coroot b)).2
        have h_orth : ⟪coroot b - πL (coroot b), v⟫ = 0 :=
          U.starProjection_inner_eq_zero (coroot b) v (hspanS ▸ hSR'.symm ▸ hvU)
        have h_eq : ⟪v, coroot b⟫ = ⟪v, πL (coroot b)⟫ := by
          rw [inner_sub_left] at h_orth
          linarith [real_inner_comm v (coroot b), real_inner_comm v (πL (coroot b))]
        rw [pairing_eq_inner_coroot, h_eq, real_inner_smul_left]
        have hwp : t < ⟪w, πL (coroot b)⟫ := by
          rw [← hφ_eq _ hpU]
          exact hφp
        have := mul_lt_mul_of_pos_left hwp (div_pos hκ_pos ht_pos)
        rwa [div_mul_cancel₀ _ ht_pos.ne'] at this
      linarith
    rintro _ ⟨y, hy, rfl⟩
    change πL y ∈ K
    have hpre : convexHull ℝ (coroot '' (R : Set E)) ⊆ πL ⁻¹' K := by
      refine convexHull_min ?_ (hK_conv.linear_preimage πL)
      rintro _ ⟨b, hb, rfl⟩
      exact hsub_gen b hb
    exact hpre hy

/-! Section 3: RootData basics, fundamental weights, and Weyl norm invariance -/

section Part2

variable {n : ℕ} {R : Finset E} {b : Module.Basis (Fin n) ℝ E}

lemma b_ne_zero (H : RootData R b) (i : Fin n) : b i ≠ 0 :=
  H.nonzero (b i) (H.simple i)

lemma neg_mem_R (H : RootData R b) {a : E} (ha : a ∈ R) : -a ∈ R := by
  rw [← flip_self (H.nonzero a ha)]
  exact H.reflect a ha a ha

lemma simple_inner_nonpos (H : RootData R b) {i j : Fin n} (hij : i ≠ j) :
    ⟪b i, b j⟫ ≤ 0 := by
  by_contra hlt
  have hlt' : 0 < ⟪b i, b j⟫ := lt_of_not_ge hlt
  have hpos : 0 < pairing (b i) (b j) :=
    div_pos (by linarith) (real_inner_self_pos.mpr (b_ne_zero H j))
  obtain ⟨k, hk⟩ := H.integral (b j) (H.simple j) (b i) (H.simple i)
  have hk_pos : (1 : ℝ) ≤ k := by
    have hk0 : (0 : ℤ) < k := by
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  have hr : flipRoot (b j) (b i) ∈ R := H.reflect (b j) (H.simple j) (b i) (H.simple i)
  have hci : b.repr (flipRoot (b j) (b i)) i = 1 := by
    simp [flipRoot, Finsupp.single_apply, hij.symm]
  have hcj : b.repr (flipRoot (b j) (b i)) j = -pairing (b i) (b j) := by
    simp [flipRoot, Finsupp.single_apply, hij]
  rcases H.signs _ hr with hp | hn
  · linarith [hp j]
  · linarith [hn i]

lemma pairing_simple_nonpos (H : RootData R b) {i j : Fin n} (hij : i ≠ j) :
    pairing (b i) (b j) ≤ 0 := by
  unfold pairing
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [simple_inner_nonpos H hij])
    real_inner_self_nonneg

lemma inner_sq_lt_mul (H : RootData R b) {i j : Fin n} (hij : i ≠ j) :
    ⟪b i, b j⟫ ^ 2 < ⟪b i, b i⟫ * ⟪b j, b j⟫ := by
  have hj_pos : 0 < ⟪b j, b j⟫ := real_inner_self_pos.mpr (b_ne_zero H j)
  let t : ℝ := ⟪b i, b j⟫ / ⟪b j, b j⟫
  have hne : b i - t • b j ≠ 0 := by
    intro heq
    have h0 : b.repr (b i - t • b j) i = 0 := by rw [heq, map_zero]; rfl
    simp [Finsupp.single_apply, hij.symm] at h0
  have hpos : 0 < ⟪b i - t • b j, b i - t • b j⟫ := real_inner_self_pos.mpr hne
  have hexp : ⟪b i - t • b j, b i - t • b j⟫ = ⟪b i, b i⟫ - ⟪b i, b j⟫ ^ 2 / ⟪b j, b j⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (b j) (b i), t]
    field_simp [hj_pos.ne']
    ring
  rw [hexp, sub_pos, div_lt_iff₀ hj_pos] at hpos
  exact hpos

lemma pairing_simple_prod_lt_four (H : RootData R b) {i j : Fin n} (hij : i ≠ j) :
    pairing (b i) (b j) * pairing (b j) (b i) < 4 := by
  have hi_pos : 0 < ⟪b i, b i⟫ := real_inner_self_pos.mpr (b_ne_zero H i)
  have hj_pos : 0 < ⟪b j, b j⟫ := real_inner_self_pos.mpr (b_ne_zero H j)
  have hlt := inner_sq_lt_mul H hij
  unfold pairing
  rw [real_inner_comm (b i) (b j)]
  have hmul : 2 * ⟪b i, b j⟫ / ⟪b j, b j⟫ * (2 * ⟪b i, b j⟫ / ⟪b i, b i⟫) =
      4 * ⟪b i, b j⟫ ^ 2 / (⟪b i, b i⟫ * ⟪b j, b j⟫) := by ring
  rw [hmul, div_lt_iff₀ (mul_pos hi_pos hj_pos)]
  linarith

lemma pairing_mul_norm (i j : Fin n) (H : RootData R b) :
    pairing (b i) (b j) * ⟪b j, b j⟫ = pairing (b j) (b i) * ⟪b i, b i⟫ := by
  have hi : ⟪b i, b i⟫ ≠ 0 := (real_inner_self_pos.mpr (b_ne_zero H i)).ne'
  have hj : ⟪b j, b j⟫ ≠ 0 := (real_inner_self_pos.mpr (b_ne_zero H j)).ne'
  unfold pairing
  rw [div_mul_cancel₀ _ hj, div_mul_cancel₀ _ hi, real_inner_comm]

lemma pairing_simple_cases (H : RootData R b) {i j : Fin n} (hij : i ≠ j) :
    (pairing (b i) (b j) = 0 ∧ pairing (b j) (b i) = 0) ∨
    (pairing (b i) (b j) = -1 ∧ pairing (b j) (b i) = -1) ∨
    (pairing (b i) (b j) = -1 ∧ pairing (b j) (b i) = -2) ∨
    (pairing (b i) (b j) = -2 ∧ pairing (b j) (b i) = -1) ∨
    (pairing (b i) (b j) = -1 ∧ pairing (b j) (b i) = -3) ∨
    (pairing (b i) (b j) = -3 ∧ pairing (b j) (b i) = -1) := by
  obtain ⟨k, hk⟩ := H.integral (b j) (H.simple j) (b i) (H.simple i)
  obtain ⟨l, hl⟩ := H.integral (b i) (H.simple i) (b j) (H.simple j)
  have hk0 : k ≤ 0 := by
    have : (k : ℝ) ≤ 0 := hk ▸ pairing_simple_nonpos H hij
    exact_mod_cast this
  have hl0 : l ≤ 0 := by
    have : (l : ℝ) ≤ 0 := hl ▸ pairing_simple_nonpos H hij.symm
    exact_mod_cast this
  have hprod : k * l < 4 := by
    have h1 : ((k * l : ℤ) : ℝ) < 4 := by
      push_cast
      rw [← hk, ← hl]
      exact pairing_simple_prod_lt_four H hij
    exact_mod_cast h1
  have hzero : k = 0 ↔ l = 0 := by
    have hm := pairing_mul_norm i j H
    rw [hk, hl] at hm
    have hi : 0 < ⟪b i, b i⟫ := real_inner_self_pos.mpr (b_ne_zero H i)
    have hj : 0 < ⟪b j, b j⟫ := real_inner_self_pos.mpr (b_ne_zero H j)
    constructor
    · intro hk0'
      rw [hk0', Int.cast_zero, zero_mul] at hm
      have hl' : (l : ℝ) = 0 := (mul_eq_zero.mp hm.symm).resolve_right hi.ne'
      exact_mod_cast hl'
    · intro hl0'
      rw [hl0', Int.cast_zero, zero_mul] at hm
      have hk' : (k : ℝ) = 0 := (mul_eq_zero.mp hm).resolve_right hj.ne'
      exact_mod_cast hk'
  have hcases : (k = 0 ∧ l = 0) ∨ (k = -1 ∧ l = -1) ∨ (k = -1 ∧ l = -2) ∨
      (k = -2 ∧ l = -1) ∨ (k = -1 ∧ l = -3) ∨ (k = -3 ∧ l = -1) := by
    by_cases hk' : k = 0
    · left; exact ⟨hk', hzero.mp hk'⟩
    · have hl' : l ≠ 0 := fun h => hk' (hzero.mpr h)
      have hk1 : k ≤ -1 := by omega
      have hl1 : l ≤ -1 := by omega
      have hk4 : -3 ≤ k := by nlinarith
      have hl4 : -3 ≤ l := by nlinarith
      have hkl : k * l ≤ 3 := by omega
      interval_cases k <;> interval_cases l <;> omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; simp [hk, hl]
  · right; left; simp [hk, hl]
  · right; right; left; simp [hk, hl]
  · right; right; right; left; simp [hk, hl]
  · right; right; right; right; left; simp [hk, hl]
  · right; right; right; right; right; simp [hk, hl]

lemma inner_fundWeight [FiniteDimensional ℝ E] (i j : Fin n) :
    ⟪fundWeight b j, b i⟫ = if i = j then ⟪b j, b j⟫ / 2 else 0 := by
  unfold fundWeight
  have h := InnerProductSpace.toDual_symm_apply
    (y := (((⟪b j, b j⟫ / 2) • b.coord j).toContinuousLinearMap)) (x := b i)
  rw [h]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij; ring
  · ring

lemma fundWeight_ne_zero [FiniteDimensional ℝ E] (H : RootData R b) (j : Fin n) :
    fundWeight b j ≠ 0 := by
  intro h0
  have h := inner_fundWeight (b := b) j j
  rw [h0, inner_zero_left, if_pos rfl] at h
  linarith [real_inner_self_pos.mpr (b_ne_zero H j)]

lemma mem_span_compl_iff (j : Fin n) (x : E) :
    x ∈ Submodule.span ℝ (b '' {i : Fin n | i ≠ j}) ↔ b.repr x j = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      have hi' : i ≠ j := hi
      simp [Finsupp.single_apply, hi']
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul r y _ hy => simp [hy]
  · intro hx
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hx]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hij, rfl⟩)

lemma mem_span_set_iff (I : Set (Fin n)) (x : E) :
    x ∈ Submodule.span ℝ (b '' I) ↔ ∀ i, i ∉ I → b.repr x i = 0 := by
  constructor
  · intro hx i hi
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, hk, rfl⟩ := hy
      have hki : k ≠ i := fun e => hi (e ▸ hk)
      simp [Finsupp.single_apply, hki]
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul r y _ hy => simp [hy]
  · intro hx
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ I
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · simp [hx i hi]

lemma parabolic_root_props (H : RootData R b) (I : Set (Fin n)) (S : Finset E)
    (hS : ∀ a, a ∈ S ↔ a ∈ R ∧ a ∈ Submodule.span ℝ (b '' I)) :
    Submodule.span ℝ (S : Set E) = Submodule.span ℝ (b '' I) ∧
    (∀ a ∈ S, a ≠ 0) ∧
    (∀ a ∈ S, ∀ z ∈ S, flipRoot a z ∈ S) := by
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      intro a ha
      exact ((hS a).mp (Finset.mem_coe.mp ha)).2
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact Submodule.subset_span (Finset.mem_coe.mpr ((hS (b i)).mpr ⟨H.simple i, Submodule.subset_span ⟨i, hi, rfl⟩⟩))
  · intro a ha
    exact H.nonzero a ((hS a).mp ha).1
  · intro a ha z hz
    obtain ⟨ar, au⟩ := (hS a).mp ha
    obtain ⟨zr, zu⟩ := (hS z).mp hz
    exact (hS _).mpr ⟨H.reflect a ar z zr, Submodule.sub_mem _ zu (Submodule.smul_mem _ _ au)⟩

lemma nodeConstant_eq_proj [FiniteDimensional ℝ E] (H : RootData R b) (j : Fin n)
    (S : Finset E) (hS : ∀ a, a ∈ S ↔ a ∈ R ∧ a ∈ Submodule.span ℝ (b '' {i : Fin n | i ≠ j})) :
    nodeConstant b j = 2 * ⟪proj S (b j), proj S (b j)⟫ / ⟪b j, b j⟫ := by
  let U := Submodule.span ℝ (b '' {i : Fin n | i ≠ j})
  obtain ⟨hspan, hn, hs⟩ := parabolic_root_props H {i : Fin n | i ≠ j} S hS
  let p := proj S (b j)
  let r := b j - p
  have hpU : p ∈ U := by change p ∈ Submodule.span ℝ (b '' {i : Fin n | i ≠ j}); rw [← hspan]; exact proj_mem_span (b j)
  have hro : ∀ y ∈ U, ⟪r, y⟫ = 0 := fun y hy => proj_ortho hn hs (b j) (by rw [hspan]; exact hy)
  have hbj_pos : 0 < ⟪b j, b j⟫ := real_inner_self_pos.mpr (b_ne_zero H j)
  have hω_pos : 0 < ⟪fundWeight b j, fundWeight b j⟫ :=
    real_inner_self_pos.mpr (fundWeight_ne_zero H j)
  have hωbj : ⟪fundWeight b j, b j⟫ = ⟪b j, b j⟫ / 2 := by
    rw [inner_fundWeight, if_pos rfl]
  let c : ℝ := ⟪r, b j⟫ / ⟪fundWeight b j, b j⟫
  have hr_eq : r = c • fundWeight b j := by
    have hz : ∀ i : Fin n, ⟪r - c • fundWeight b j, b i⟫ = 0 := by
      intro i
      rw [inner_sub_left, real_inner_smul_left]
      by_cases hij : i = j
      · rw [hij]
        rw [div_mul_cancel₀ _ (by rw [hωbj]; linarith : ⟪fundWeight b j, b j⟫ ≠ 0), sub_self]
      · rw [hro (b i) (Submodule.subset_span ⟨i, hij, rfl⟩),
          inner_fundWeight, if_neg hij, mul_zero, sub_zero]
    have hzz : ⟪r - c • fundWeight b j, r - c • fundWeight b j⟫ = 0 := by
      have h1 : ⟪r - c • fundWeight b j, r - c • fundWeight b j⟫ =
          ∑ i : Fin n, b.repr (r - c • fundWeight b j) i * ⟪r - c • fundWeight b j, b i⟫ := by
        have h2 : ∑ i : Fin n, b.repr (r - c • fundWeight b j) i * ⟪r - c • fundWeight b j, b i⟫ =
            ∑ i : Fin n, ⟪r - c • fundWeight b j, b.repr (r - c • fundWeight b j) i • b i⟫ :=
          Finset.sum_congr rfl fun i _ => (real_inner_smul_right _ _ _).symm
        rw [h2, ← inner_sum, b.sum_repr]
      rw [h1]
      exact Finset.sum_eq_zero fun i _ => by rw [hz i, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzz)
  have hrr_eq_rbj : ⟪r, r⟫ = ⟪r, b j⟫ := by
    change ⟪r, b j - p⟫ = ⟪r, b j⟫
    rw [inner_sub_right, hro p hpU, sub_zero]
  have hr_ne : r ≠ 0 := by
    intro h0
    have hbjU : b j ∈ U := by
      have : b j = p := sub_eq_zero.mp h0
      rw [this]; exact hpU
    have h1 := (mem_span_compl_iff (b := b) j (b j)).mp hbjU
    simp at h1
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hr_eq
    exact hr_ne hr_eq
  have hrr1 : ⟪r, r⟫ = c * (⟪b j, b j⟫ / 2) := by
    rw [hrr_eq_rbj, hr_eq, real_inner_smul_left, hωbj]
  have hrr2 : ⟪r, r⟫ = c ^ 2 * ⟪fundWeight b j, fundWeight b j⟫ := by
    rw [hr_eq, real_inner_smul_left, real_inner_smul_right]
    ring
  have hc_val : c = (⟪b j, b j⟫ / 2) / ⟪fundWeight b j, fundWeight b j⟫ := by
    rw [eq_div_iff hω_pos.ne']
    apply mul_left_cancel₀ hc_ne
    nlinarith
  have hrr_val : ⟪r, r⟫ = ⟪b j, b j⟫ ^ 2 / (4 * ⟪fundWeight b j, fundWeight b j⟫) := by
    rw [hrr1, hc_val]
    ring
  have hpp : ⟪p, p⟫ = ⟪b j, b j⟫ - ⟪r, r⟫ := by
    have h1 : ⟪r, r⟫ = ⟪b j, b j⟫ - ⟪p, b j⟫ := by
      rw [hrr_eq_rbj]
      change ⟪b j - p, b j⟫ = _
      rw [inner_sub_left]
    have h2 : ⟪p, b j⟫ = ⟪p, p⟫ := by
      have := hro p hpU
      change ⟪b j - p, p⟫ = 0 at this
      rw [inner_sub_left] at this
      linarith [real_inner_comm (b j) p]
    linarith
  unfold nodeConstant
  rw [hpp, hrr_val]
  field_simp [hbj_pos.ne', hω_pos.ne']
  ring

lemma nodeConstant_nonneg [FiniteDimensional ℝ E] (H : RootData R b) (j : Fin n) :
    0 ≤ nodeConstant b j := by
  classical
  let S := R.filter (· ∈ Submodule.span ℝ (b '' {i : Fin n | i ≠ j}))
  rw [nodeConstant_eq_proj H j S (fun _ => Finset.mem_filter)]
  exact div_nonneg (mul_nonneg (by norm_num) real_inner_self_nonneg)
    (real_inner_self_pos.mpr (b_ne_zero H j)).le

lemma nodeConstant_lt_two [FiniteDimensional ℝ E] (H : RootData R b) (j : Fin n) :
    nodeConstant b j < 2 := by
  unfold nodeConstant
  have h1 : 0 < ⟪b j, b j⟫ := real_inner_self_pos.mpr (b_ne_zero H j)
  have h2 : 0 < ⟪fundWeight b j, fundWeight b j⟫ :=
    real_inner_self_pos.mpr (fundWeight_ne_zero H j)
  have hpos : 0 < ⟪b j, b j⟫ / (2 * ⟪fundWeight b j, fundWeight b j⟫) := by positivity
  linarith

lemma nodeConstant_ge_of_mem [FiniteDimensional ℝ E] (H : RootData R b) (j : Fin n)
    {v : E} (hv : v ∈ Submodule.span ℝ (b '' {i : Fin n | i ≠ j})) (hv0 : v ≠ 0) :
    2 * ⟪v, b j⟫ ^ 2 / (⟪v, v⟫ * ⟪b j, b j⟫) ≤ nodeConstant b j := by
  classical
  let U := Submodule.span ℝ (b '' {i : Fin n | i ≠ j})
  let S := R.filter (· ∈ U)
  rw [nodeConstant_eq_proj H j S (fun _ => Finset.mem_filter)]
  obtain ⟨hspan, hn, hs⟩ := parabolic_root_props H {i : Fin n | i ≠ j} S (fun _ => Finset.mem_filter)
  let p := proj S (b j)
  have hvo : ⟪b j - p, v⟫ = 0 := proj_ortho hn hs (b j) (hspan.symm ▸ hv)
  have hvp : ⟪v, b j⟫ = ⟪v, p⟫ := by
    rw [inner_sub_left] at hvo
    linarith [real_inner_comm v (b j), real_inner_comm v p]
  have hvv : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr hv0
  have hbj : 0 < ⟪b j, b j⟫ := real_inner_self_pos.mpr (b_ne_zero H j)
  have hcs : ⟪v, p⟫ ^ 2 ≤ ⟪v, v⟫ * ⟪p, p⟫ := by
    let t := ⟪v, p⟫ / ⟪v, v⟫
    have h0 : 0 ≤ ⟪p - t • v, p - t • v⟫ := real_inner_self_nonneg
    have hexp : ⟪p - t • v, p - t • v⟫ = ⟪p, p⟫ - ⟪v, p⟫ ^ 2 / ⟪v, v⟫ := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm v p, t]
      field_simp [hvv.ne']
      ring
    rw [hexp, sub_nonneg, div_le_iff₀ hvv] at h0
    linarith
  rw [hvp, div_le_div_iff₀ (mul_pos hvv hbj) hbj]
  nlinarith

lemma neg_pairing_le_nodeConstant [FiniteDimensional ℝ E] (H : RootData R b)
    {I : Set (Fin n)} {u : E} {j : Fin n} (hjI : j ∉ I)
    (hu : u ∈ Submodule.span ℝ (b '' I))
    (hm : ∀ a ∈ R, a ∈ Submodule.span ℝ (b '' I) →
      (∀ i, 0 ≤ b.repr a i) → pairing u a = 0 ∨ pairing u a = 1) :
    -pairing u (b j) ≤ nodeConstant b j := by
  classical
  let U := Submodule.span ℝ (b '' I)
  let S := R.filter (· ∈ U)
  obtain ⟨hspan, hn, hs⟩ := parabolic_root_props H I S (fun _ => Finset.mem_filter)
  have habs : ∀ a ∈ S, |pairing u a| ≤ 1 := by
    intro a ha
    obtain ⟨ar, au⟩ := Finset.mem_filter.mp ha
    rcases H.signs a ar with hp | hp
    · rcases hm a ar au hp with h | h <;> rw [h] <;> norm_num
    · have hneg := neg_mem_R H ar
      have hpos : ∀ i, 0 ≤ b.repr (-a) i := fun i => by simp [hp i]
      have h := hm (-a) hneg (U.neg_mem au) hpos
      have he : pairing u (-a) = -pairing u a := by simp [pairing, inner_neg_right, neg_div]
      rw [he] at h
      rcases h with h | h
      · rw [show pairing u a = 0 by linarith]; norm_num
      · rw [show pairing u a = -1 by linarith]; norm_num
  have hle1 := neg_pairing_le_proj_bound hn hs (hspan.symm ▸ hu) habs (b_ne_zero H j)
    (fun a ha => H.integral a (Finset.mem_filter.mp ha).1 (b j) (H.simple j))
  by_cases hp0 : proj S (b j) = 0
  · rw [hp0, inner_zero_left, mul_zero, zero_div] at hle1
    exact hle1.trans (nodeConstant_nonneg H j)
  · have hpU : proj S (b j) ∈ Submodule.span ℝ (b '' {i : Fin n | i ≠ j}) := by
      have hsub : I ⊆ {i : Fin n | i ≠ j} := fun i hi e => hjI (e ▸ hi)
      exact Submodule.span_mono (Set.image_mono hsub) (hspan ▸ proj_mem_span (b j))
    have hdot : ⟪proj S (b j), b j⟫ = ⟪proj S (b j), proj S (b j)⟫ := by
      have ho := proj_ortho hn hs (b j) (proj_mem_span (b j))
      rw [inner_sub_left] at ho
      linarith [real_inner_comm (b j) (proj S (b j))]
    have hge := nodeConstant_ge_of_mem H j hpU hp0
    have hpp_pos : 0 < ⟪proj S (b j), proj S (b j)⟫ := real_inner_self_pos.mpr hp0
    have hbj_pos : 0 < ⟪b j, b j⟫ := real_inner_self_pos.mpr (b_ne_zero H j)
    have heq : 2 * ⟪proj S (b j), b j⟫ ^ 2 / (⟪proj S (b j), proj S (b j)⟫ * ⟪b j, b j⟫) =
        2 * ⟪proj S (b j), proj S (b j)⟫ / ⟪b j, b j⟫ := by
      rw [hdot]
      field_simp [hpp_pos.ne', hbj_pos.ne']
    linarith

lemma short_mem_minusPairings [FiniteDimensional ℝ E] (H : RootData R b) {j : Fin n}
    (hshort : IsShortSimple R b j) :
    nodeConstant b j ∈ minusPairings R b := by
  classical
  let I : Set (Fin n) := {i : Fin n | i ≠ j}
  let U := Submodule.span ℝ (b '' I)
  let S := R.filter (· ∈ U)
  obtain ⟨hspan, hn, hs⟩ := parabolic_root_props H I S (fun _ => Finset.mem_filter)
  let u : E := -proj S (b j)
  have hpU : proj S (b j) ∈ U := by change proj S (b j) ∈ Submodule.span ℝ (b '' I); rw [← hspan]; exact proj_mem_span (b j)
  refine ⟨I, u, j, U.neg_mem hpU, ?_, ?_⟩
  · intro a ha haU hpos
    have hpa : pairing u a = -pairing (b j) a := by
      have ho : ⟪b j - proj S (b j), a⟫ = 0 := proj_ortho hn hs (b j) (hspan.symm ▸ haU)
      rw [inner_sub_left] at ho
      have hdot : ⟪u, a⟫ = -⟪b j, a⟫ := by
        change ⟪-proj S (b j), a⟫ = -⟪b j, a⟫
        rw [inner_neg_left]
        linarith
      unfold pairing
      rw [hdot, mul_neg, neg_div]
    have hle0 : ⟪b j, a⟫ ≤ 0 := by
      rw [← b.sum_repr a, inner_sum]
      refine Finset.sum_nonpos fun i _ => ?_
      rw [real_inner_smul_right]
      by_cases hij : i = j
      · rw [hij]
        have h0 : b.repr a j = 0 := (mem_span_compl_iff (b := b) j a).mp haU
        rw [h0, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (hpos i) (simple_inner_nonpos H (Ne.symm hij))
    have hple0 : pairing (b j) a ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) real_inner_self_nonneg
    have hpge : -1 ≤ pairing (b j) a := hshort a ha haU hpos
    obtain ⟨k, hk⟩ := H.integral a ha (b j) (H.simple j)
    have hk0 : k ≤ 0 := by
      have : (k : ℝ) ≤ 0 := hk ▸ hple0
      exact_mod_cast this
    have hk1 : -1 ≤ k := by
      have : (-1 : ℝ) ≤ k := hk ▸ hpge
      exact_mod_cast this
    have hcases : k = 0 ∨ k = -1 := by omega
    rw [hpa, hk]
    rcases hcases with rfl | rfl
    · left; norm_num
    · right; norm_num
  · rw [nodeConstant_eq_proj H j S (fun _ => Finset.mem_filter)]
    have ho : ⟪b j - proj S (b j), proj S (b j)⟫ = 0 :=
      proj_ortho hn hs (b j) (proj_mem_span (b j))
    rw [inner_sub_left] at ho
    have hdot : ⟪u, b j⟫ = -⟪proj S (b j), proj S (b j)⟫ := by
      change ⟪-proj S (b j), b j⟫ = _
      rw [inner_neg_left]
      linarith [real_inner_comm (b j) (proj S (b j))]
    unfold pairing
    rw [hdot, mul_neg, neg_div, neg_neg]

def adj (b : Module.Basis (Fin n) ℝ E) (i j : Fin n) : Prop :=
  i ≠ j ∧ ⟪b i, b j⟫ ≠ 0

lemma adj_symm {i j : Fin n} (h : adj b i j) : adj b j i :=
  ⟨h.1.symm, fun h0 => h.2 (by rw [real_inner_comm]; exact h0)⟩

def sameComp (b : Module.Basis (Fin n) ℝ E) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (adj b)

lemma sameComp_symm {i j : Fin n} (h : sameComp b i j) : sameComp b j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih => exact Relation.ReflTransGen.head (adj_symm hadj) ih

lemma sameComp_trans {i j k : Fin n} (h1 : sameComp b i j) (h2 : sameComp b j k) :
    sameComp b i k :=
  Relation.ReflTransGen.trans h1 h2

lemma exists_simple_same_norm_and_comp_pos (H : RootData R b) :
    ∀ (m : ℕ) (a : E), a ∈ R → (∀ i, 0 ≤ b.repr a i) →
      (R.filter (fun r => ∑ i, b.repr r i < ∑ i, b.repr a i)).card ≤ m →
      ∃ k : Fin n, ⟪a, a⟫ = ⟪b k, b k⟫ ∧ ∀ i, b.repr a i ≠ 0 → sameComp b i k := by
  classical
  intro m
  induction m with
  | zero =>
    intro a ha hpos hcard
    by_cases hsimp : ∃ k, a = b k
    · obtain ⟨k, rfl⟩ := hsimp
      refine ⟨k, rfl, fun i hi => ?_⟩
      simp [Finsupp.single_apply] at hi
      subst hi
      exact Relation.ReflTransGen.refl
    · exfalso
      have haa : 0 < ⟪a, a⟫ := real_inner_self_pos.mpr (H.nonzero a ha)
      have hsum : ∑ i, b.repr a i * ⟪b i, a⟫ = ⟪a, a⟫ := by
        have h1 : ∑ i, b.repr a i * ⟪b i, a⟫ = ∑ i, ⟪b.repr a i • b i, a⟫ :=
          Finset.sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).symm
        rw [h1, ← sum_inner, b.sum_repr a]
      have hex : ∃ i₀, 0 < b.repr a i₀ ∧ 0 < ⟪b i₀, a⟫ := by
        by_contra hall
        have hall' : ∀ i, 0 < b.repr a i → ⟪b i, a⟫ ≤ 0 := fun i hi =>
          le_of_not_gt fun hgt => hall ⟨i, hi, hgt⟩
        have hle : ∑ i, b.repr a i * ⟪b i, a⟫ ≤ 0 := by
          refine Finset.sum_nonpos fun i _ => ?_
          rcases eq_or_lt_of_le (hpos i) with h0 | hgt
          · rw [← h0, zero_mul]
          · exact mul_nonpos_of_nonneg_of_nonpos (hpos i) (hall' i hgt)
        linarith
      obtain ⟨i₀, hci₀, hdot⟩ := hex
      have hpair_pos : 0 < pairing a (b i₀) := by
        unfold pairing
        rw [real_inner_comm]
        exact div_pos (by linarith) (real_inner_self_pos.mpr (b_ne_zero H i₀))
      obtain ⟨k, hk⟩ := H.integral (b i₀) (H.simple i₀) a ha
      have hk1 : (1 : ℝ) ≤ pairing a (b i₀) := by
        have hk0 : (0 : ℤ) < k := by
          have : (0 : ℝ) < k := hk ▸ hpair_pos
          exact_mod_cast this
        rw [hk]
        exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      let a' := flipRoot (b i₀) a
      have ha'R : a' ∈ R := H.reflect (b i₀) (H.simple i₀) a ha
      have hht : ∑ i, b.repr a' i < ∑ i, b.repr a i := by
        have hsub : ∑ i, b.repr a' i = (∑ i, b.repr a i) - pairing a (b i₀) := by
          simp [a', flipRoot, Finset.sum_sub_distrib, Finsupp.single_apply]
        linarith
      have hmem : a' ∈ R.filter (fun r => ∑ i, b.repr r i < ∑ i, b.repr a i) :=
        Finset.mem_filter.mpr ⟨ha'R, hht⟩
      have hpos_card : 0 < (R.filter (fun r => ∑ i, b.repr r i < ∑ i, b.repr a i)).card :=
        Finset.card_pos.mpr ⟨a', hmem⟩
      omega
  | succ m ih =>
    intro a ha hpos hcard
    by_cases hsimp : ∃ k, a = b k
    · obtain ⟨k, rfl⟩ := hsimp
      refine ⟨k, rfl, fun i hi => ?_⟩
      simp [Finsupp.single_apply] at hi
      subst hi
      exact Relation.ReflTransGen.refl
    · have haa : 0 < ⟪a, a⟫ := real_inner_self_pos.mpr (H.nonzero a ha)
      have hsum : ∑ i, b.repr a i * ⟪b i, a⟫ = ⟪a, a⟫ := by
        have h1 : ∑ i, b.repr a i * ⟪b i, a⟫ = ∑ i, ⟪b.repr a i • b i, a⟫ :=
          Finset.sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).symm
        rw [h1, ← sum_inner, b.sum_repr a]
      have hex : ∃ i₀, 0 < b.repr a i₀ ∧ 0 < ⟪b i₀, a⟫ := by
        by_contra hall
        have hall' : ∀ i, 0 < b.repr a i → ⟪b i, a⟫ ≤ 0 := fun i hi =>
          le_of_not_gt fun hgt => hall ⟨i, hi, hgt⟩
        have hle : ∑ i, b.repr a i * ⟪b i, a⟫ ≤ 0 := by
          refine Finset.sum_nonpos fun i _ => ?_
          rcases eq_or_lt_of_le (hpos i) with h0 | hgt
          · rw [← h0, zero_mul]
          · exact mul_nonpos_of_nonneg_of_nonpos (hpos i) (hall' i hgt)
        linarith
      obtain ⟨i₀, hci₀, hdot⟩ := hex
      have hpair_pos : 0 < pairing a (b i₀) := by
        unfold pairing
        rw [real_inner_comm]
        exact div_pos (by linarith) (real_inner_self_pos.mpr (b_ne_zero H i₀))
      obtain ⟨kv, hkv⟩ := H.integral (b i₀) (H.simple i₀) a ha
      have hk1 : (1 : ℝ) ≤ pairing a (b i₀) := by
        have hk0 : (0 : ℤ) < kv := by
          have : (0 : ℝ) < kv := hkv ▸ hpair_pos
          exact_mod_cast this
        rw [hkv]
        exact_mod_cast (show (1 : ℤ) ≤ kv by omega)
      let a' := flipRoot (b i₀) a
      have ha'R : a' ∈ R := H.reflect (b i₀) (H.simple i₀) a ha
      have hother : ∃ i₁, i₁ ≠ i₀ ∧ 0 < b.repr a i₁ := by
        by_contra hno
        have hno' : ∀ i₁, i₁ ≠ i₀ → b.repr a i₁ ≤ 0 := fun i₁ hi₁ =>
          le_of_not_gt fun hgt => hno ⟨i₁, hi₁, hgt⟩
        have ha_eq : a = (b.repr a i₀) • b i₀ := by
          conv_lhs => rw [← b.sum_repr a]
          rw [Finset.sum_eq_single i₀]
          · intro i _ hi
            have h0 : b.repr a i = 0 := le_antisymm (hno' i hi) (hpos i)
            rw [h0, zero_smul]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        have ht := H.reduced (b i₀) (H.simple i₀) (b.repr a i₀) (ha_eq ▸ ha)
        rcases ht with h1 | hm1
        · exact hsimp ⟨i₀, by rw [ha_eq, h1, one_smul]⟩
        · linarith
      obtain ⟨i₁, hi₁_ne, hi₁_pos⟩ := hother
      have ha'pos : ∀ i, 0 ≤ b.repr a' i := by
        rcases H.signs a' ha'R with hp | hn
        · exact hp
        · exfalso
          have hci₁ : b.repr a' i₁ = b.repr a i₁ := by
            simp [a', flipRoot, hi₁_ne.symm]
          linarith [hn i₁]
      have hht : ∑ i, b.repr a' i < ∑ i, b.repr a i := by
        have hsub : ∑ i, b.repr a' i = (∑ i, b.repr a i) - pairing a (b i₀) := by
          simp [a', flipRoot, Finset.sum_sub_distrib, Finsupp.single_apply]
        linarith
      have hcard' : (R.filter (fun r => ∑ i, b.repr r i < ∑ i, b.repr a' i)).card ≤ m := by
        have hss : R.filter (fun r => ∑ i, b.repr r i < ∑ i, b.repr a' i) ⊂
            R.filter (fun r => ∑ i, b.repr r i < ∑ i, b.repr a i) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨a', Finset.mem_filter.mpr ⟨ha'R, hht⟩, ?_⟩
            simp
          · intro r hr
            obtain ⟨hrR, hrlt⟩ := Finset.mem_filter.mp hr
            exact Finset.mem_filter.mpr ⟨hrR, hrlt.trans hht⟩
        have hlt := Finset.card_lt_card hss
        omega
      obtain ⟨k, hnorm', hcomp'⟩ := ih a' ha'R ha'pos hcard'
      refine ⟨k, ?_, ?_⟩
      · rw [← flip_inner (b_ne_zero H i₀) a a]
        exact hnorm'
      · intro i hi
        by_cases hii₀ : i = i₀
        · rw [hii₀]
          have hneg : ⟪a', b i₀⟫ < 0 := by
            rw [flip_dot (b_ne_zero H i₀) a, real_inner_comm]
            linarith
          have hex_j : ∃ j, b.repr a' j ≠ 0 ∧ j ≠ i₀ ∧ ⟪b j, b i₀⟫ ≠ 0 := by
            by_contra hno
            have hno' : ∀ j, b.repr a' j ≠ 0 → j ≠ i₀ → ⟪b j, b i₀⟫ = 0 := fun j hj0 hji =>
              by_contra fun hdot' => hno ⟨j, hj0, hji, hdot'⟩
            have hge : 0 ≤ ⟪a', b i₀⟫ := by
              rw [← b.sum_repr a', sum_inner]
              refine Finset.sum_nonneg fun j _ => ?_
              rw [real_inner_smul_left]
              by_cases hji : j = i₀
              · rw [hji]; exact mul_nonneg (ha'pos i₀) real_inner_self_nonneg
              · by_cases h0 : b.repr a' j = 0
                · rw [h0, zero_mul]
                · rw [hno' j h0 hji, mul_zero]
            linarith
          obtain ⟨j, hj0, hji, hjdot⟩ := hex_j
          exact Relation.ReflTransGen.head ⟨hji.symm, by rwa [real_inner_comm]⟩ (hcomp' j hj0)
        · have hci : b.repr a' i = b.repr a i := by
            simp [a', flipRoot, Ne.symm hii₀]
          exact hcomp' i (hci ▸ hi)

lemma exists_simple_same_norm_and_comp (H : RootData R b) {a : E} (ha : a ∈ R) :
    ∃ k : Fin n, ⟪a, a⟫ = ⟪b k, b k⟫ ∧ ∀ i, b.repr a i ≠ 0 → sameComp b i k := by
  classical
  rcases H.signs a ha with hp | hn
  · exact exists_simple_same_norm_and_comp_pos H R.card a ha hp (Finset.card_filter_le _ _)
  · have hneg : -a ∈ R := neg_mem_R H ha
    have hpos : ∀ i, 0 ≤ b.repr (-a) i := fun i => by simp [hn i]
    obtain ⟨k, hnorm, hcomp⟩ :=
      exists_simple_same_norm_and_comp_pos H R.card (-a) hneg hpos (Finset.card_filter_le _ _)
    refine ⟨k, ?_, fun i hi => hcomp i (by simpa using hi)⟩
    simpa [inner_neg_left, inner_neg_right] using hnorm

lemma isShortSimple_of_min_norm (H : RootData R b) {j : Fin n}
    (hmin : ∀ k, sameComp b j k → ⟪b j, b j⟫ ≤ ⟪b k, b k⟫) :
    IsShortSimple R b j := by
  intro a ha haU _
  obtain ⟨k, hnorm, hcomp⟩ := exists_simple_same_norm_and_comp H ha
  by_cases hdot : ⟪b j, a⟫ = 0
  · unfold pairing; rw [hdot]; norm_num
  · have hsame : sameComp b j k := by
      have hex : ∃ i, b.repr a i ≠ 0 ∧ ⟪b j, b i⟫ ≠ 0 := by
        by_contra hno
        have hno' : ∀ i, b.repr a i ≠ 0 → ⟪b j, b i⟫ = 0 := fun i hi0 =>
          by_contra fun hd => hno ⟨i, hi0, hd⟩
        apply hdot
        rw [← b.sum_repr a, inner_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [real_inner_smul_right]
        by_cases h0 : b.repr a i = 0
        · rw [h0, zero_mul]
        · rw [hno' i h0, mul_zero]
      obtain ⟨i, hi0, hidot⟩ := hex
      have hij : j ≠ i := by
        intro e
        subst e
        exact hi0 ((mem_span_compl_iff (b := b) j a).mp haU)
      exact Relation.ReflTransGen.head ⟨hij, hidot⟩ (hcomp i hi0)
    have hle : ⟪b j, b j⟫ ≤ ⟪a, a⟫ := hnorm ▸ hmin k hsame
    have hne_prop : ∀ t : ℝ, b j - t • a ≠ 0 := by
      intro t ht
      have hbjU : b j ∈ Submodule.span ℝ (b '' {i : Fin n | i ≠ j}) := by
        have : b j = t • a := sub_eq_zero.mp ht
        rw [this]
        exact Submodule.smul_mem _ t haU
      have h1 := (mem_span_compl_iff (b := b) j (b j)).mp hbjU
      simp at h1
    have ha_pos : 0 < ⟪a, a⟫ := real_inner_self_pos.mpr (H.nonzero a ha)
    have hbj_pos : 0 < ⟪b j, b j⟫ := real_inner_self_pos.mpr (b_ne_zero H j)
    have hcs : ⟪b j, a⟫ ^ 2 < ⟪b j, b j⟫ * ⟪a, a⟫ := by
      let t := ⟪b j, a⟫ / ⟪a, a⟫
      have h0 : 0 < ⟪b j - t • a, b j - t • a⟫ := real_inner_self_pos.mpr (hne_prop t)
      have hexp : ⟪b j - t • a, b j - t • a⟫ = ⟪b j, b j⟫ - ⟪b j, a⟫ ^ 2 / ⟪a, a⟫ := by
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm a (b j), t]
        field_simp [ha_pos.ne']
        ring
      rw [hexp, sub_pos, div_lt_iff₀ ha_pos] at h0
      exact h0
    have hsq : pairing (b j) a ^ 2 < 4 := by
      unfold pairing
      have h1 : (2 * ⟪b j, a⟫ / ⟪a, a⟫) ^ 2 = 4 * ⟪b j, a⟫ ^ 2 / (⟪a, a⟫ * ⟪a, a⟫) := by ring
      rw [h1, div_lt_iff₀ (mul_pos ha_pos ha_pos)]
      nlinarith
    obtain ⟨kv, hkv⟩ := H.integral a ha (b j) (H.simple j)
    have hkv2 : kv ^ 2 < 4 := by
      have : ((kv ^ 2 : ℤ) : ℝ) < 4 := by
        push_cast; rw [← hkv]; exact hsq
      exact_mod_cast this
    have hkvge : -1 ≤ kv := by nlinarith
    rw [hkv]
    exact_mod_cast hkvge

lemma exists_shortSimple_in_comp (H : RootData R b) (j : Fin n) :
    ∃ k : Fin n, sameComp b j k ∧ IsShortSimple R b k := by
  classical
  let C : Finset (Fin n) := Finset.univ.filter (fun k => sameComp b j k)
  have hC : C.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Relation.ReflTransGen.refl⟩⟩
  obtain ⟨k, hkC, hkmin⟩ := Finset.exists_min_image C (fun i => ⟪b i, b i⟫) hC
  have hjk : sameComp b j k := (Finset.mem_filter.mp hkC).2
  refine ⟨k, hjk, isShortSimple_of_min_norm H fun l hkl => ?_⟩
  exact hkmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, sameComp_trans hjk hkl⟩)

lemma isShortSimple_of_all_eq_norm (H : RootData R b) {j : Fin n}
    (heq : ∀ p q, sameComp b j p → adj b p q → ⟪b p, b p⟫ = ⟪b q, b q⟫) :
    IsShortSimple R b j := by
  refine isShortSimple_of_min_norm H fun k hjk => ?_
  have hnorm : ⟪b j, b j⟫ = ⟪b k, b k⟫ := by
    induction hjk with
    | refl => rfl
    | @tail p q hjp hpq ih => exact ih.trans (heq p q hjp hpq)
  linarith

/-! Section 4: Non-simply-laced Dynkin component classification and sharp bounds -/

noncomputable def edgeWeight (b : Module.Basis (Fin n) ℝ E) (i j : Fin n) : ℝ :=
  pairing (b i) (b j) * pairing (b j) (b i)

noncomputable def uvec (b : Module.Basis (Fin n) ℝ E) (i : Fin n) : E :=
  (Real.sqrt ⟪b i, b i⟫)⁻¹ • b i

lemma inner_uvec_self (H : RootData R b) (i : Fin n) :
    ⟪uvec b i, uvec b i⟫ = 1 := by
  have hpos : 0 < ⟪b i, b i⟫ := real_inner_self_pos.mpr (b_ne_zero H i)
  have hs : Real.sqrt ⟪b i, b i⟫ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  unfold uvec
  rw [real_inner_smul_left, real_inner_smul_right]
  have hsq : Real.sqrt ⟪b i, b i⟫ * Real.sqrt ⟪b i, b i⟫ = ⟪b i, b i⟫ :=
    Real.mul_self_sqrt hpos.le
  field_simp [hs]
  linarith

lemma inner_uvec_nonpos (H : RootData R b) {i j : Fin n} (hij : i ≠ j) :
    ⟪uvec b i, uvec b j⟫ ≤ 0 := by
  unfold uvec
  rw [real_inner_smul_left, real_inner_smul_right]
  have hi : 0 ≤ (Real.sqrt ⟪b i, b i⟫)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hj : 0 ≤ (Real.sqrt ⟪b j, b j⟫)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  exact mul_nonpos_of_nonneg_of_nonpos hi (mul_nonpos_of_nonneg_of_nonpos hj (simple_inner_nonpos H hij))

lemma inner_uvec_sq (H : RootData R b) {i j : Fin n} :
    4 * ⟪uvec b i, uvec b j⟫ ^ 2 = edgeWeight b i j := by
  have hi : 0 < ⟪b i, b i⟫ := real_inner_self_pos.mpr (b_ne_zero H i)
  have hj : 0 < ⟪b j, b j⟫ := real_inner_self_pos.mpr (b_ne_zero H j)
  have hsi : Real.sqrt ⟪b i, b i⟫ ^ 2 = ⟪b i, b i⟫ := Real.sq_sqrt hi.le
  have hsj : Real.sqrt ⟪b j, b j⟫ ^ 2 = ⟪b j, b j⟫ := Real.sq_sqrt hj.le
  unfold uvec edgeWeight pairing
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (b i) (b j)]
  have h1 : 4 * ((Real.sqrt ⟪b i, b i⟫)⁻¹ * ((Real.sqrt ⟪b j, b j⟫)⁻¹ * ⟪b i, b j⟫)) ^ 2 =
      4 * ⟪b i, b j⟫ ^ 2 / (Real.sqrt ⟪b i, b i⟫ ^ 2 * Real.sqrt ⟪b j, b j⟫ ^ 2) := by ring
  rw [h1, hsi, hsj]
  ring

lemma edgeWeight_eq_iff_adj (H : RootData R b) {i j : Fin n} (hij : i ≠ j) :
    adj b i j ↔ edgeWeight b i j = 1 ∨ edgeWeight b i j = 2 ∨ edgeWeight b i j = 3 := by
  unfold adj edgeWeight
  rcases pairing_simple_cases H hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hdot : ⟪b i, b j⟫ = 0 := by
      unfold pairing at h1
      have hj : ⟪b j, b j⟫ ≠ 0 := (real_inner_self_pos.mpr (b_ne_zero H j)).ne'
      have := (div_eq_zero_iff.mp h1).resolve_right hj
      linarith
    simp [h1, h2, hdot]
  · have hdot : ⟪b i, b j⟫ ≠ 0 := by
      intro hd; unfold pairing at h1; rw [hd] at h1; norm_num at h1
    simp [hij, hdot, h1, h2]
  · have hdot : ⟪b i, b j⟫ ≠ 0 := by
      intro hd; unfold pairing at h1; rw [hd] at h1; norm_num at h1
    simp [hij, hdot, h1, h2]
  · have hdot : ⟪b i, b j⟫ ≠ 0 := by
      intro hd; unfold pairing at h1; rw [hd] at h1; norm_num at h1
    simp [hij, hdot, h1, h2]
  · have hdot : ⟪b i, b j⟫ ≠ 0 := by
      intro hd; unfold pairing at h1; rw [hd] at h1; norm_num at h1
    simp [hij, hdot, h1, h2]
  · have hdot : ⟪b i, b j⟫ ≠ 0 := by
      intro hd; unfold pairing at h1; rw [hd] at h1; norm_num at h1
    simp [hij, hdot, h1, h2]

lemma inner_uvec_of_edgeWeight (H : RootData R b) {i j : Fin n} (hij : i ≠ j) {c : ℝ}
    (hc : 0 ≤ c) (he : edgeWeight b i j = c) :
    ⟪uvec b i, uvec b j⟫ = -Real.sqrt c / 2 := by
  have hsq : (2 * ⟪uvec b i, uvec b j⟫) ^ 2 = Real.sqrt c ^ 2 := by
    rw [Real.sq_sqrt hc, ← he, ← inner_uvec_sq H]
    ring
  have hle : 2 * ⟪uvec b i, uvec b j⟫ ≤ 0 := by linarith [inner_uvec_nonpos H hij]
  have hge : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  nlinarith

lemma inner_uvec_le_neg_half (H : RootData R b) {i j : Fin n} (h : adj b i j) :
    ⟪uvec b i, uvec b j⟫ ≤ -1 / 2 := by
  have hcases := (edgeWeight_eq_iff_adj H h.1).mp h
  rcases hcases with he | he | he
  · rw [inner_uvec_of_edgeWeight H h.1 (by norm_num) he]; norm_num
  · rw [inner_uvec_of_edgeWeight H h.1 (by norm_num) he]
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  · rw [inner_uvec_of_edgeWeight H h.1 (by norm_num) he]
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith

lemma uvec_lincomb_pos (H : RootData R b) {f : Fin n → ℝ} (hf : ∃ i, f i ≠ 0) :
    0 < ⟪∑ i, f i • uvec b i, ∑ i, f i • uvec b i⟫ := by
  refine real_inner_self_pos.mpr fun h0 => ?_
  obtain ⟨i₀, hi₀⟩ := hf
  have hrepr : b.repr (∑ i, f i • uvec b i) i₀ = 0 := by rw [h0, map_zero]; rfl
  simp only [map_sum, map_smul, uvec, Finsupp.coe_finset_sum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hrepr
  have hs : (Real.sqrt ⟪b i₀, b i₀⟫)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (real_inner_self_pos.mpr (b_ne_zero H i₀))).ne'
  exact absurd (mul_eq_zero.mp hrepr) (not_or.mpr ⟨hi₀, hs⟩)

lemma chain_norm_le_one (H : RootData R b) :
    ∀ (k : ℕ) (p : Fin k → Fin n), 0 < k → Function.Injective p →
      (∀ r : ℕ, (hr : r + 1 < k) → adj b (p ⟨r, by omega⟩) (p ⟨r + 1, hr⟩)) →
      ⟪∑ r : Fin k, uvec b (p r), ∑ r : Fin k, uvec b (p r)⟫ ≤ 1 := by
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ m ih =>
    intro p _ hinj hadj
    by_cases hm : m = 0
    · subst hm
      rw [Fin.sum_univ_one, inner_uvec_self H]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      let p' : Fin m → Fin n := fun r => p r.castSucc
      have hinj' : Function.Injective p' := fun x y hxy => Fin.castSucc_inj.mp (hinj hxy)
      have hadj' : ∀ r : ℕ, (hr : r + 1 < m) → adj b (p' ⟨r, by omega⟩) (p' ⟨r + 1, hr⟩) :=
        fun r hr => hadj r (by omega)
      have hih := ih p' hm_pos hinj' hadj'
      let vk := ∑ r : Fin m, uvec b (p' r)
      let w := uvec b (p (Fin.last m))
      have hsum : ∑ r : Fin (m + 1), uvec b (p r) = vk + w := Fin.sum_univ_castSucc _
      have hvw : ⟪vk, w⟫ ≤ -1 / 2 := by
        rw [sum_inner]
        have hlast_mem : (⟨m - 1, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ hlast_mem]
        have h1 : ⟪uvec b (p' ⟨m - 1, by omega⟩), w⟫ ≤ -1 / 2 := by
          have ha := hadj (m - 1) (by omega)
          have heq1 : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
            ext; dsimp [Fin.last]; omega
          rw [heq1] at ha
          exact inner_uvec_le_neg_half H ha
        have h2 : ∑ x ∈ Finset.univ.erase ⟨m - 1, by omega⟩, ⟪uvec b (p' x), w⟫ ≤ 0 := by
          refine Finset.sum_nonpos fun r _ => ?_
          exact inner_uvec_nonpos H (fun e => by
            have hval := congrArg Fin.val (hinj e)
            have hlt : r.castSucc.val < m := r.isLt
            simp [Fin.last] at hval
            omega)
        linarith
      rw [hsum, inner_add_left, inner_add_right, inner_add_right, real_inner_comm vk w,
        inner_uvec_self H]
      linarith

lemma chain_no_adj_q0 (H : RootData R b) {k : ℕ} (p : Fin k → Fin n) (hk : 0 < k)
    (hinj : Function.Injective p)
    (hadj : ∀ r : ℕ, (hr : r + 1 < k) → adj b (p ⟨r, by omega⟩) (p ⟨r + 1, hr⟩))
    {q₀ : Fin n} (hq0_ne : ∀ r, p r ≠ q₀) (hdouble : edgeWeight b (p ⟨0, hk⟩) q₀ = 2)
    {r : Fin k} (hr0 : r.val ≠ 0) : ¬ adj b (p r) q₀ := by
  intro hadj_r
  let v := ∑ i : Fin k, uvec b (p i)
  have hvv : ⟪v, v⟫ ≤ 1 := chain_norm_le_one H k p hk hinj hadj
  have hvq : ⟪v, uvec b q₀⟫ ≤ -Real.sqrt 2 / 2 - 1 / 2 := by
    rw [sum_inner]
    have h0_ne_r : (⟨0, hk⟩ : Fin k) ≠ r := by
      intro e; exact hr0 (by rw [← e])
    have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin k => ⟪uvec b (p i), uvec b q₀⟫) (Finset.mem_univ ⟨0, hk⟩)
    have hr_mem : r ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k) := Finset.mem_erase.mpr ⟨h0_ne_r.symm, Finset.mem_univ r⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase ⟨0, hk⟩) (fun i : Fin k => ⟪uvec b (p i), uvec b q₀⟫) hr_mem
    have hd0 : ⟪uvec b (p ⟨0, hk⟩), uvec b q₀⟫ = -Real.sqrt 2 / 2 :=
      inner_uvec_of_edgeWeight H (hq0_ne ⟨0, hk⟩) (by norm_num) hdouble
    have hdr : ⟪uvec b (p r), uvec b q₀⟫ ≤ -1 / 2 := inner_uvec_le_neg_half H hadj_r
    have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, hk⟩).erase r, ⟪uvec b (p i), uvec b q₀⟫ ≤ 0 :=
      Finset.sum_nonpos fun i _ => inner_uvec_nonpos H (hq0_ne i)
    linarith
  have hnonneg : 0 ≤ ⟪v + uvec b q₀, v + uvec b q₀⟫ := real_inner_self_nonneg
  have hexp : ⟪v + uvec b q₀, v + uvec b q₀⟫ = ⟪v, v⟫ + 2 * ⟪v, uvec b q₀⟫ + 1 := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (uvec b q₀) v,
      inner_uvec_self H]
    ring
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma chain_no_other_double (H : RootData R b) {k : ℕ} (p : Fin k → Fin n) (hk : 0 < k)
    (hinj : Function.Injective p)
    (hadj : ∀ r : ℕ, (hr : r + 1 < k) → adj b (p ⟨r, by omega⟩) (p ⟨r + 1, hr⟩))
    {q₀ : Fin n} (hq0_ne : ∀ r, p r ≠ q₀) (hdouble : edgeWeight b (p ⟨0, hk⟩) q₀ = 2)
    (r : Fin k) {x : Fin n} (hx_p : ∀ i, p i ≠ x) (hx_q : x ≠ q₀) :
    edgeWeight b (p r) x ≠ 2 := by
  classical
  intro hx2
  let v := ∑ i : Fin k, uvec b (p i)
  have hvv : ⟪v, v⟫ ≤ 1 := chain_norm_le_one H k p hk hinj hadj
  have hvq : ⟪v, uvec b q₀⟫ ≤ -Real.sqrt 2 / 2 := by
    rw [sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hk⟩ : Fin k))]
    have h0 := inner_uvec_of_edgeWeight H (hq0_ne ⟨0, hk⟩) (by norm_num) hdouble
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), ⟪uvec b (p i), uvec b q₀⟫ ≤ 0 :=
      Finset.sum_nonpos fun i _ => inner_uvec_nonpos H (hq0_ne i)
    linarith
  have hvx : ⟪v, uvec b x⟫ ≤ -Real.sqrt 2 / 2 := by
    rw [sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have h0 := inner_uvec_of_edgeWeight H (hx_p r) (by norm_num) hx2
    have hrest : ∑ i ∈ Finset.univ.erase r, ⟪uvec b (p i), uvec b x⟫ ≤ 0 :=
      Finset.sum_nonpos fun i _ => inner_uvec_nonpos H (hx_p i)
    linarith
  have hqx : ⟪uvec b q₀, uvec b x⟫ ≤ 0 := inner_uvec_nonpos H hx_q.symm
  let f : Fin n → ℝ := fun t =>
    if t = q₀ then 1 else if t = x then 1 else if t ∈ Set.range p then Real.sqrt 2 else 0
  have hsum_f : ∑ t : Fin n, f t • uvec b t = Real.sqrt 2 • v + uvec b q₀ + uvec b x := by
    have hvp : ∑ t : Fin n, (if t ∈ Set.range p then Real.sqrt 2 else 0) • uvec b t = Real.sqrt 2 • v := by
      rw [Finset.smul_sum]
      have hfilt : ∑ t : Fin n, (if t ∈ Set.range p then Real.sqrt 2 else 0) • uvec b t =
          ∑ t ∈ Finset.univ.image p, Real.sqrt 2 • uvec b t := by
        simp only [ite_smul, zero_smul]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun t ht => rfl)
        ext t
        simp [Finset.mem_image]
      rw [hfilt, Finset.sum_image (fun a _ c _ h => hinj h)]
    have hf_split : ∀ t : Fin n, f t • uvec b t =
        (if t ∈ Set.range p then Real.sqrt 2 else 0) • uvec b t +
        (if t = q₀ then (1 : ℝ) else 0) • uvec b t +
        (if t = x then (1 : ℝ) else 0) • uvec b t := by
      intro t
      dsimp [f]
      by_cases h1 : t = q₀
      · rw [h1]
        have hnotp : q₀ ∉ Set.range p := by rintro ⟨i, hi⟩; exact hq0_ne i hi
        simp only [eq_self_iff_true, if_true, if_false, hx_q.symm, hnotp, zero_smul, one_smul, zero_add, add_zero]
      · by_cases h2 : t = x
        · rw [h2]
          have hnotp : x ∉ Set.range p := by rintro ⟨i, hi⟩; exact hx_p i hi
          simp only [eq_self_iff_true, if_true, if_false, hx_q, hnotp, zero_smul, one_smul, zero_add, add_zero]
        · simp only [if_false, h1, h2, zero_smul, add_zero]
    simp_rw [hf_split, Finset.sum_add_distrib]
    rw [hvp]
    simp
  have hpos : 0 < ⟪Real.sqrt 2 • v + uvec b q₀ + uvec b x,
      Real.sqrt 2 • v + uvec b q₀ + uvec b x⟫ := by
    rw [← hsum_f]
    exact uvec_lincomb_pos H ⟨q₀, by simp [f]⟩
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hexp : ⟪Real.sqrt 2 • v + uvec b q₀ + uvec b x,
      Real.sqrt 2 • v + uvec b q₀ + uvec b x⟫ =
      2 * ⟪v, v⟫ + 2 + 2 * Real.sqrt 2 * ⟪v, uvec b q₀⟫ +
      2 * Real.sqrt 2 * ⟪v, uvec b x⟫ + 2 * ⟪uvec b q₀, uvec b x⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_uvec_self H]
    rw [real_inner_comm (uvec b q₀) v, real_inner_comm (uvec b x) v,
      real_inner_comm (uvec b x) (uvec b q₀)]
    nlinarith
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

lemma chain_no_branch (H : RootData R b) {k : ℕ} (p : Fin k → Fin n) (hk : 0 < k)
    (hinj : Function.Injective p)
    (hadj : ∀ r : ℕ, (hr : r + 1 < k) → adj b (p ⟨r, by omega⟩) (p ⟨r + 1, hr⟩))
    {q₀ : Fin n} (hq0_ne : ∀ r, p r ≠ q₀) (hdouble : edgeWeight b (p ⟨0, hk⟩) q₀ = 2)
    (r : Fin k) {x y : Fin n} (hx_p : ∀ i, p i ≠ x) (hy_p : ∀ i, p i ≠ y)
    (hx_q : x ≠ q₀) (hy_q : y ≠ q₀) (hxy : x ≠ y) :
    ¬ (adj b (p r) x ∧ adj b (p r) y) := by
  classical
  rintro ⟨hax, hay⟩
  let v := ∑ i : Fin k, uvec b (p i)
  have hvv : ⟪v, v⟫ ≤ 1 := chain_norm_le_one H k p hk hinj hadj
  have hvq : ⟪v, uvec b q₀⟫ ≤ -Real.sqrt 2 / 2 := by
    rw [sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hk⟩ : Fin k))]
    have h0 := inner_uvec_of_edgeWeight H (hq0_ne ⟨0, hk⟩) (by norm_num) hdouble
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), ⟪uvec b (p i), uvec b q₀⟫ ≤ 0 :=
      Finset.sum_nonpos fun i _ => inner_uvec_nonpos H (hq0_ne i)
    linarith
  have hvx : ⟪v, uvec b x⟫ ≤ -1 / 2 := by
    rw [sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have h0 := inner_uvec_le_neg_half H hax
    have hrest : ∑ i ∈ Finset.univ.erase r, ⟪uvec b (p i), uvec b x⟫ ≤ 0 :=
      Finset.sum_nonpos fun i _ => inner_uvec_nonpos H (hx_p i)
    linarith
  have hvy : ⟪v, uvec b y⟫ ≤ -1 / 2 := by
    rw [sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have h0 := inner_uvec_le_neg_half H hay
    have hrest : ∑ i ∈ Finset.univ.erase r, ⟪uvec b (p i), uvec b y⟫ ≤ 0 :=
      Finset.sum_nonpos fun i _ => inner_uvec_nonpos H (hy_p i)
    linarith
  have hqx : ⟪uvec b q₀, uvec b x⟫ ≤ 0 := inner_uvec_nonpos H hx_q.symm
  have hqy : ⟪uvec b q₀, uvec b y⟫ ≤ 0 := inner_uvec_nonpos H hy_q.symm
  have hxy_d : ⟪uvec b x, uvec b y⟫ ≤ 0 := inner_uvec_nonpos H hxy
  let f : Fin n → ℝ := fun t =>
    if t = q₀ then Real.sqrt 2 else if t = x then 1 else if t = y then 1 else
      if t ∈ Set.range p then 2 else 0
  have hsum_f : ∑ t : Fin n, f t • uvec b t =
      (2 : ℝ) • v + Real.sqrt 2 • uvec b q₀ + uvec b x + uvec b y := by
    have hvp : ∑ t : Fin n, (if t ∈ Set.range p then (2 : ℝ) else 0) • uvec b t = (2 : ℝ) • v := by
      rw [Finset.smul_sum]
      have hfilt : ∑ t : Fin n, (if t ∈ Set.range p then (2 : ℝ) else 0) • uvec b t =
          ∑ t ∈ Finset.univ.image p, (2 : ℝ) • uvec b t := by
        simp only [ite_smul, zero_smul]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun t ht => rfl)
        ext t
        simp [Finset.mem_image]
      rw [hfilt, Finset.sum_image (fun a _ c _ h => hinj h)]
    have hf_split : ∀ t : Fin n, f t • uvec b t =
        (if t ∈ Set.range p then (2 : ℝ) else 0) • uvec b t +
        (if t = q₀ then Real.sqrt 2 else 0) • uvec b t +
        (if t = x then (1 : ℝ) else 0) • uvec b t +
        (if t = y then (1 : ℝ) else 0) • uvec b t := by
      intro t
      dsimp [f]
      by_cases h1 : t = q₀
      · rw [h1]
        have hnotp : q₀ ∉ Set.range p := by rintro ⟨i, hi⟩; exact hq0_ne i hi
        simp only [eq_self_iff_true, if_true, if_false, hx_q.symm, hy_q.symm, hnotp, zero_smul, one_smul, zero_add, add_zero]
      · by_cases h2 : t = x
        · rw [h2]
          have hnotp : x ∉ Set.range p := by rintro ⟨i, hi⟩; exact hx_p i hi
          simp only [eq_self_iff_true, if_true, if_false, hx_q, hxy, hnotp, zero_smul, one_smul, zero_add, add_zero]
        · by_cases h3 : t = y
          · rw [h3]
            have hnotp : y ∉ Set.range p := by rintro ⟨i, hi⟩; exact hy_p i hi
            simp only [eq_self_iff_true, if_true, if_false, hy_q, hxy.symm, hnotp, zero_smul, one_smul, zero_add, add_zero]
          · simp only [if_false, h1, h2, h3, zero_smul, add_zero]
    simp_rw [hf_split, Finset.sum_add_distrib]
    rw [hvp]
    simp
  have hpos : 0 < ⟪(2 : ℝ) • v + Real.sqrt 2 • uvec b q₀ + uvec b x + uvec b y,
      (2 : ℝ) • v + Real.sqrt 2 • uvec b q₀ + uvec b x + uvec b y⟫ := by
    rw [← hsum_f]
    exact uvec_lincomb_pos H ⟨x, by simp [f, hx_q]⟩
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hexp : ⟪(2 : ℝ) • v + Real.sqrt 2 • uvec b q₀ + uvec b x + uvec b y,
      (2 : ℝ) • v + Real.sqrt 2 • uvec b q₀ + uvec b x + uvec b y⟫ =
      4 * ⟪v, v⟫ + 4 + 4 * Real.sqrt 2 * ⟪v, uvec b q₀⟫ + 4 * ⟪v, uvec b x⟫ +
      4 * ⟪v, uvec b y⟫ + 2 * Real.sqrt 2 * ⟪uvec b q₀, uvec b x⟫ +
      2 * Real.sqrt 2 * ⟪uvec b q₀, uvec b y⟫ + 2 * ⟪uvec b x, uvec b y⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_uvec_self H]
    rw [real_inner_comm (uvec b q₀) v, real_inner_comm (uvec b x) v,
      real_inner_comm (uvec b y) v, real_inner_comm (uvec b x) (uvec b q₀),
      real_inner_comm (uvec b y) (uvec b q₀), real_inner_comm (uvec b y) (uvec b x)]
    nlinarith
  nlinarith

lemma chain_no_chord (H : RootData R b) {k : ℕ} (p : Fin k → Fin n)
    (hinj : Function.Injective p)
    (hadj : ∀ r : ℕ, (hr : r + 1 < k) → adj b (p ⟨r, by omega⟩) (p ⟨r + 1, hr⟩))
    {r s : Fin k} (hrs : r.val + 2 ≤ s.val) : ¬ adj b (p r) (p s) := by
  classical
  intro hchord
  let m := s.val
  have hm_pos : 0 < m := by omega
  let p' : Fin m → Fin n := fun i => p ⟨i.val, by omega⟩
  have hinj' : Function.Injective p' := fun x y hxy => by
    have := hinj hxy
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hadj' : ∀ i : ℕ, (hi : i + 1 < m) → adj b (p' ⟨i, by omega⟩) (p' ⟨i + 1, hi⟩) :=
    fun i hi => hadj i (by omega)
  let vk := ∑ i : Fin m, uvec b (p' i)
  have hvk : ⟪vk, vk⟫ ≤ 1 := chain_norm_le_one H m p' hm_pos hinj' hadj'
  let w := uvec b (p s)
  have hvw : ⟪vk, w⟫ ≤ -1 := by
    rw [sum_inner]
    let i1 : Fin m := ⟨m - 1, by omega⟩
    let i2 : Fin m := ⟨r.val, by omega⟩
    have hi12 : i1 ≠ i2 := by intro e; have := congrArg Fin.val e; dsimp [i1, i2, m] at this; omega
    have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin m => ⟪uvec b (p' i), w⟫) (Finset.mem_univ i1)
    have h2 := Finset.add_sum_erase (Finset.univ.erase i1) (fun i : Fin m => ⟪uvec b (p' i), w⟫)
      (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i2⟩)
    have hd1 : ⟪uvec b (p' i1), w⟫ ≤ -1 / 2 := by
      have ha := hadj (m - 1) (by omega)
      have heq : (⟨m - 1 + 1, by omega⟩ : Fin k) = s := by ext; dsimp [m]; omega
      rw [heq] at ha
      exact inner_uvec_le_neg_half H ha
    have hd2 : ⟪uvec b (p' i2), w⟫ ≤ -1 / 2 := inner_uvec_le_neg_half H hchord
    have hrest : ∑ i ∈ (Finset.univ.erase i1).erase i2, ⟪uvec b (p' i), w⟫ ≤ 0 :=
      Finset.sum_nonpos fun i _ => inner_uvec_nonpos H (fun e => by
        have := congrArg Fin.val (hinj e)
        dsimp at this; omega)
    linarith
  let f : Fin n → ℝ := fun t =>
    if t ∈ Set.range (fun i : Fin (m + 1) => p ⟨i.val, by omega⟩) then 1 else 0
  have hsum_f : ∑ t : Fin n, f t • uvec b t = vk + w := by
    let p'' : Fin (m + 1) → Fin n := fun i => p ⟨i.val, by omega⟩
    have hinj'' : Function.Injective p'' := fun x y hxy =>
      Fin.ext (by simpa using congrArg Fin.val (hinj hxy))
    have hfilt : ∑ t : Fin n, f t • uvec b t = ∑ t ∈ Finset.univ.image p'', uvec b t := by
      simp only [f, ite_smul, one_smul, zero_smul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun t ht => rfl)
      ext t
      simp [Finset.mem_image, p'']
    rw [hfilt, Finset.sum_image (fun a _ c _ h => hinj'' h), Fin.sum_univ_castSucc]
    congr 1
  have hpos : 0 < ⟪vk + w, vk + w⟫ := by
    rw [← hsum_f]
    exact uvec_lincomb_pos H ⟨p s, by
      have : p s ∈ Set.range (fun i : Fin (m + 1) => p ⟨i.val, by omega⟩) :=
        ⟨⟨m, by omega⟩, rfl⟩
      simp only [f, this, if_true]; norm_num⟩
  have hexp : ⟪vk + w, vk + w⟫ = ⟪vk, vk⟫ + 2 * ⟪vk, w⟫ + 1 := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm vk w, inner_uvec_self H]
    ring
  linarith

lemma exists_maximal_chain (H : RootData R b) {p₀ q₀ : Fin n}
    (hpq_ne : p₀ ≠ q₀) (hdouble : edgeWeight b p₀ q₀ = 2) :
    ∀ (m k : ℕ) (p : Fin k → Fin n) (hk : 0 < k), n - k ≤ m →
      Function.Injective p → p ⟨0, hk⟩ = p₀ → (∀ r, p r ≠ q₀) →
      (∀ r : ℕ, (hr : r + 1 < k) → adj b (p ⟨r, by omega⟩) (p ⟨r + 1, hr⟩)) →
      ∃ (a : ℕ) (P : Fin a → Fin n) (ha : 0 < a), Function.Injective P ∧
        P ⟨0, ha⟩ = p₀ ∧ (∀ r, P r ≠ q₀) ∧
        (∀ r : ℕ, (hr : r + 1 < a) → adj b (P ⟨r, by omega⟩) (P ⟨r + 1, hr⟩)) ∧
        (∀ r : Fin a, ∀ x : Fin n, adj b (P r) x → x ∈ Set.range P ∨ x = q₀) := by
  intro m
  induction m with
  | zero =>
    intro k p hk hnk hinj hp0 hq0 hadj
    refine ⟨k, p, hk, hinj, hp0, hq0, hadj, fun r x hax => ?_⟩
    by_contra hnot
    have hx_p : ∀ i, p i ≠ x := fun i e => hnot (Or.inl ⟨i, e⟩)
    have hx_q : x ≠ q₀ := fun e => hnot (Or.inr e)
    let p' : Fin (k + 1) → Fin n := Fin.snoc p x
    have hinj' : Function.Injective p' := by
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
        dsimp [p'] at hij; rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd hij.symm (hx_p j')
      · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
        · dsimp [p'] at hij; rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact absurd hij (hx_p i')
        · dsimp [p'] at hij; rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hinj hij)
    have hcard := Fintype.card_le_of_injective p' hinj'
    simp at hcard
    omega
  | succ m ih =>
    intro k p hk hnk hinj hp0 hq0 hadj
    by_cases hext : ∃ x : Fin n, (∀ i, p i ≠ x) ∧ x ≠ q₀ ∧ adj b (p ⟨k - 1, by omega⟩) x
    · obtain ⟨x, hx_p, hx_q, hax⟩ := hext
      let p' : Fin (k + 1) → Fin n := Fin.snoc p x
      have hinj' : Function.Injective p' := by
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
          dsimp [p'] at hij; rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact absurd hij.symm (hx_p j')
        · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
          · dsimp [p'] at hij; rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
            exact absurd hij (hx_p i')
          · dsimp [p'] at hij; rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
            exact congrArg Fin.castSucc (hinj hij)
      have hcard := Fintype.card_le_of_injective p' hinj'
      simp at hcard
      have hp'0 : p' ⟨0, by omega⟩ = p₀ := by
        have : (⟨0, by omega⟩ : Fin (k + 1)) = (⟨0, hk⟩ : Fin k).castSucc := rfl
        dsimp only [p']; rw [this, Fin.snoc_castSucc, hp0]
      have hq'0 : ∀ r, p' r ≠ q₀ := fun r =>
        Fin.lastCases (by simpa [p'] using hx_q) (fun r' => by simpa [p'] using hq0 r') r
      have hadj' : ∀ r : ℕ, (hr : r + 1 < k + 1) → adj b (p' ⟨r, by omega⟩) (p' ⟨r + 1, hr⟩) := by
        intro r hr
        by_cases hlt : r + 1 < k
        · have h1 : (⟨r, by omega⟩ : Fin (k + 1)) = (⟨r, by omega⟩ : Fin k).castSucc := rfl
          have h2 : (⟨r + 1, hr⟩ : Fin (k + 1)) = (⟨r + 1, hlt⟩ : Fin k).castSucc := rfl
          dsimp only [p']; rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hadj r hlt
        · have hr_eq : r = k - 1 := by omega
          have h1 : (⟨r, by omega⟩ : Fin (k + 1)) = (⟨k - 1, by omega⟩ : Fin k).castSucc := by
            ext; dsimp; omega
          have h2 : (⟨r + 1, hr⟩ : Fin (k + 1)) = Fin.last k := by
            ext; dsimp [Fin.last]; omega
          dsimp only [p']; rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
          exact hax
      exact ih (k + 1) p' (by omega) (by omega) hinj' hp'0 hq'0 hadj'
    · refine ⟨k, p, hk, hinj, hp0, hq0, hadj, fun r x hax => ?_⟩
      by_contra hnot
      have hx_p : ∀ i, p i ≠ x := fun i e => hnot (Or.inl ⟨i, e⟩)
      have hx_q : x ≠ q₀ := fun e => hnot (Or.inr e)
      by_cases hlast : r.val = k - 1
      · have hreq : r = ⟨k - 1, by omega⟩ := Fin.ext hlast
        exact hext ⟨x, hx_p, hx_q, hreq ▸ hax⟩
      · have hr_lt : r.val + 1 < k := by omega
        let k' := r.val + 1
        let p_pre : Fin k' → Fin n := fun i => p ⟨i.val, by omega⟩
        have hinj_pre : Function.Injective p_pre := fun i j hij =>
          Fin.ext (by simpa using congrArg Fin.val (hinj hij))
        have hadj_pre : ∀ i : ℕ, (hi : i + 1 < k') → adj b (p_pre ⟨i, by omega⟩) (p_pre ⟨i + 1, hi⟩) :=
          fun i hi => hadj i (by omega)
        have hq0_pre : ∀ i, p_pre i ≠ q₀ := fun i => hq0 _
        have hd_pre : edgeWeight b (p_pre ⟨0, by omega⟩) q₀ = 2 := by
          change edgeWeight b (p ⟨0, hk⟩) q₀ = 2; rw [hp0]; exact hdouble
        let y := p ⟨r.val + 1, hr_lt⟩
        have hy_pre : ∀ i : Fin k', p_pre i ≠ y := fun i e => by
          have := congrArg Fin.val (hinj e)
          dsimp [k'] at this; omega
        have hx_pre : ∀ i : Fin k', p_pre i ≠ x := fun i => hx_p _
        have hxy : x ≠ y := fun e => hx_p ⟨r.val + 1, hr_lt⟩ e.symm
        exact chain_no_branch H p_pre (by omega) hinj_pre hadj_pre hq0_pre hd_pre
          ⟨r.val, by omega⟩ hx_pre hy_pre hx_q (hq0 _) hxy ⟨hax, hadj r.val hr_lt⟩

lemma weighted_chain_norm (H : RootData R b) {a : ℕ} (P : Fin a → Fin n)
    (h_adj : ∀ r s : Fin a, adj b (P r) (P s) ↔ r.val + 1 = s.val ∨ s.val + 1 = r.val)
    (h_single : ∀ r : ℕ, (hr : r + 1 < a) → edgeWeight b (P ⟨r, by omega⟩) (P ⟨r + 1, hr⟩) = 1)
    (hinj : Function.Injective P) :
    let v := ∑ r : Fin a, ((a - r.val : ℕ) : ℝ) • uvec b (P r)
    ⟪v, v⟫ = (a : ℝ) * ((a : ℝ) + 1) / 2 := by
  intro v
  have hdot : ∀ s : Fin a, ⟪v, uvec b (P s)⟫ = if s.val = 0 then ((a : ℝ) + 1) / 2 else 0 := by
    intro s
    have hsum : ⟪v, uvec b (P s)⟫ = ∑ r : Fin a, ((a - r.val : ℕ) : ℝ) * ⟪uvec b (P r), uvec b (P s)⟫ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [real_inner_smul_left]
    rw [hsum]
    have hterm : ∀ r : Fin a, ⟪uvec b (P r), uvec b (P s)⟫ =
        if r = s then 1 else if r.val + 1 = s.val ∨ s.val + 1 = r.val then -1 / 2 else 0 := by
      intro r
      by_cases hrs : r = s
      · subst hrs; rw [if_pos rfl, inner_uvec_self H]
      · rw [if_neg hrs]
        have hne : P r ≠ P s := fun e => hrs (hinj e)
        by_cases ha : r.val + 1 = s.val ∨ s.val + 1 = r.val
        · rw [if_pos ha]
          rcases ha with h1 | h2
          · have he := h_single r.val (by omega)
            have hreq : (⟨r.val, by omega⟩ : Fin a) = r := rfl
            have hseq : (⟨r.val + 1, by omega⟩ : Fin a) = s := Fin.ext h1
            rw [hreq, hseq] at he
            rw [inner_uvec_of_edgeWeight H hne (by norm_num) he]; norm_num
          · have he := h_single s.val (by omega)
            have hseq : (⟨s.val, by omega⟩ : Fin a) = s := rfl
            have hreq : (⟨s.val + 1, by omega⟩ : Fin a) = r := Fin.ext h2
            rw [hseq, hreq] at he
            rw [real_inner_comm, inner_uvec_of_edgeWeight H hne.symm (by norm_num) he]; norm_num
        · rw [if_neg ha]
          have hna : ¬ adj b (P r) (P s) := fun h => ha ((h_adj r s).mp h)
          have hdot0 : ⟪b (P r), b (P s)⟫ = 0 := by
            by_contra hd; exact hna ⟨hne, hd⟩
          unfold uvec
          rw [real_inner_smul_left, real_inner_smul_right, hdot0, mul_zero, mul_zero]
    simp_rw [hterm]
    by_cases hs0 : s.val = 0
    · rw [if_pos hs0]
      by_cases ha1 : a = 1
      · subst ha1
        have hs_eq : s = ⟨0, by omega⟩ := Fin.ext hs0
        rw [hs_eq]; simp
      · have h1lt : 1 < a := by omega
        let s1 : Fin a := ⟨1, h1lt⟩
        have hs_ne : s ≠ s1 := fun e => by have := congrArg Fin.val e; dsimp [s1] at this; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hs_ne.symm, Finset.mem_univ s1⟩)]
        have hrest : ∑ r ∈ (Finset.univ.erase s).erase s1,
            ((a - r.val : ℕ) : ℝ) * (if r = s then 1 else if r.val + 1 = s.val ∨ s.val + 1 = r.val then -1 / 2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr1 : r ≠ s1 := (Finset.mem_erase.mp hr).1
          have hrs : r ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have hna : ¬ (r.val + 1 = s.val ∨ s.val + 1 = r.val) := by
            rintro (h | h)
            · omega
            · exact hr1 (Fin.ext (by dsimp [s1]; omega))
          simp [hrs, hna]
        rw [hrest, add_zero]
        have hsub1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ a)]; norm_num
        simp only [if_true, hs_ne.symm, if_false, hs0, s1, Nat.sub_zero, hsub1]
        norm_num; try ring
    · rw [if_neg hs0]
      let sp : Fin a := ⟨s.val - 1, by omega⟩
      have hsp_ne : sp ≠ s := fun e => by have := congrArg Fin.val e; dsimp [sp] at this; omega
      by_cases hslast : s.val + 1 < a
      · let sn : Fin a := ⟨s.val + 1, hslast⟩
        have hsn_ne : sn ≠ s := fun e => by have := congrArg Fin.val e; dsimp [sn] at this; omega
        have hsn_sp : sn ≠ sp := fun e => by have := congrArg Fin.val e; dsimp [sn, sp] at this; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsp_ne, Finset.mem_univ sp⟩)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsn_sp, Finset.mem_erase.mpr ⟨hsn_ne, Finset.mem_univ sn⟩⟩)]
        have hrest : ∑ r ∈ ((Finset.univ.erase s).erase sp).erase sn,
            ((a - r.val : ℕ) : ℝ) * (if r = s then 1 else if r.val + 1 = s.val ∨ s.val + 1 = r.val then -1 / 2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrn : r ≠ sn := (Finset.mem_erase.mp hr).1
          have hrp : r ≠ sp := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have hrs : r ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
          have hna : ¬ (r.val + 1 = s.val ∨ s.val + 1 = r.val) := by
            rintro (h | h)
            · exact hrp (Fin.ext (by dsimp [sp]; omega))
            · exact hrn (Fin.ext (by dsimp [sn]; omega))
          simp [hrs, hna]
        rw [hrest, add_zero]
        have c1 : sp.val + 1 = s.val ∨ s.val + 1 = sp.val := Or.inl (by dsimp [sp]; omega)
        have c2 : sn.val + 1 = s.val ∨ s.val + 1 = sn.val := Or.inr rfl
        simp only [if_true, hsp_ne, hsn_ne, if_false, c1, c2]
        have h1 : ((a - s.val : ℕ) : ℝ) = (a : ℝ) - s.val := by rw [Nat.cast_sub (by omega)]
        have h2 : ((a - sp.val : ℕ) : ℝ) = (a : ℝ) - s.val + 1 := by
          dsimp [sp]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ s.val)]; push_cast; ring
        have h3 : ((a - sn.val : ℕ) : ℝ) = (a : ℝ) - s.val - 1 := by
          dsimp [sn]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [h1, h2, h3]; try ring
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsp_ne, Finset.mem_univ sp⟩)]
        have hrest : ∑ r ∈ (Finset.univ.erase s).erase sp,
            ((a - r.val : ℕ) : ℝ) * (if r = s then 1 else if r.val + 1 = s.val ∨ s.val + 1 = r.val then -1 / 2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrp : r ≠ sp := (Finset.mem_erase.mp hr).1
          have hrs : r ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have hna : ¬ (r.val + 1 = s.val ∨ s.val + 1 = r.val) := by
            rintro (h | h)
            · exact hrp (Fin.ext (by dsimp [sp]; omega))
            · omega
          simp [hrs, hna]
        rw [hrest, add_zero]
        simp only [if_true, hsp_ne, if_false]
        rw [if_pos (Or.inl (by dsimp [sp]; omega))]
        have hseq : s.val = a - 1 := by omega
        have h1 : a - s.val = 1 := by omega
        have h2 : a - sp.val = 2 := by dsimp [sp]; omega
        rw [h1, h2]; norm_num
  have hv_inner : ⟪v, v⟫ = ∑ s : Fin a, ((a - s.val : ℕ) : ℝ) * ⟪v, uvec b (P s)⟫ := by
    conv_lhs => rw [show v = ∑ s : Fin a, ((a - s.val : ℕ) : ℝ) • uvec b (P s) from rfl]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [real_inner_smul_right]
  rw [hv_inner]
  simp_rw [hdot]
  by_cases ha0 : a = 0
  · subst ha0; simp
  · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin a)]
    · simp; ring
    · intro s _ hs
      have hne : s.val ≠ 0 := fun e => hs (Fin.ext e)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma chain_minuscule_bound (H : RootData R b)
    {I : Set (Fin n)} {u : E} (hu : u ∈ Submodule.span ℝ (b '' I))
    (hm : ∀ a ∈ R, a ∈ Submodule.span ℝ (b '' I) →
      (∀ i, 0 ≤ b.repr a i) → pairing u a = 0 ∨ pairing u a = 1)
    {k : ℕ} (hk : 0 < k) (v : Fin k → Fin n) (hinj : Function.Injective v)
    (hvI : ∀ i : Fin k, v i ∈ I)
    (hnorm : ∀ i : Fin k, ⟪b (v i), b (v i)⟫ = ⟪b (v ⟨0, hk⟩), b (v ⟨0, hk⟩)⟫)
    (hadj_in : ∀ i j : Fin k, adj b (v i) (v j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (hno_out : ∀ i : Fin k, ∀ t ∈ I, t ∉ Set.range v → ⟪b t, b (v i)⟫ = 0) :
    b.repr u (v ⟨0, hk⟩) ≤ (k : ℝ) / ((k : ℝ) + 1) := by
  have hL_pos : 0 < ⟪b (v ⟨0, hk⟩), b (v ⟨0, hk⟩)⟫ := real_inner_self_pos.mpr (b_ne_zero H _)
  have hpair_adj : ∀ i j : Fin k, i.val + 1 = j.val ∨ j.val + 1 = i.val →
      pairing (b (v i)) (b (v j)) = -1 := by
    intro i j hij
    have hne : v i ≠ v j := fun e => by have := congrArg Fin.val (hinj e); omega
    have ha : adj b (v i) (v j) := (hadj_in i j).mpr hij
    have hmn := pairing_mul_norm (v i) (v j) H
    rw [hnorm i, hnorm j] at hmn
    have heq : pairing (b (v i)) (b (v j)) = pairing (b (v j)) (b (v i)) :=
      mul_right_cancel₀ hL_pos.ne' hmn
    rcases pairing_simple_cases H hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; exact ha.2 (by unfold pairing at h1; linarith [(div_eq_zero_iff.mp h1).resolve_right (by rw [hnorm j]; exact hL_pos.ne')])
    · exact h1
    · linarith
    · linarith
    · linarith
    · linarith
  have hroot_sum : ∀ m : ℕ, (hm_le : m ≤ k) → 0 < m →
      (∑ i : Fin m, b (v ⟨i.val, by omega⟩)) ∈ R ∧
      ⟪∑ i : Fin m, b (v ⟨i.val, by omega⟩), ∑ i : Fin m, b (v ⟨i.val, by omega⟩)⟫ =
        ⟪b (v ⟨0, hk⟩), b (v ⟨0, hk⟩)⟫ := by
    intro m
    induction m with
    | zero => intro _ h0; omega
    | succ m' ih =>
      intro hm_le _
      by_cases hm0 : m' = 0
      · subst hm0
        simp [Fin.sum_univ_one, H.simple]
      · obtain ⟨hr', hn'⟩ := ih (by omega) (by omega)
        let prev := ∑ i : Fin m', b (v ⟨i.val, by omega⟩)
        let cur := b (v ⟨m', by omega⟩)
        have hpair : pairing prev cur = -1 := by
          unfold pairing
          rw [sum_inner]
          have hlast : (⟨m' - 1, by omega⟩ : Fin m') ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ hlast]
          have hrest : ∑ i ∈ Finset.univ.erase (⟨m' - 1, by omega⟩ : Fin m'),
              ⟪b (v ⟨i.val, by omega⟩), cur⟫ = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hine : i ≠ ⟨m' - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
            have hna : ¬ adj b (v ⟨i.val, by omega⟩) (v ⟨m', by omega⟩) := by
              rw [hadj_in]; intro h; rcases h with h | h
              · exact hine (Fin.ext (by dsimp at h ⊢; omega))
              · dsimp at h; omega
            have hne : v ⟨i.val, by omega⟩ ≠ v ⟨m', by omega⟩ := fun e => by
              have := congrArg Fin.val (hinj e); dsimp at this; omega
            by_contra hd; exact hna ⟨hne, hd⟩
          rw [hrest, add_zero]
          exact hpair_adj ⟨m' - 1, by omega⟩ ⟨m', by omega⟩ (Or.inl (by dsimp; omega))
        have hflip : flipRoot cur prev = ∑ i : Fin (m' + 1), b (v ⟨i.val, by omega⟩) := by
          rw [flipRoot, hpair, neg_one_smul, sub_neg_eq_add, Fin.sum_univ_castSucc]
          rfl
        refine ⟨hflip ▸ H.reflect cur (H.simple _) prev hr', ?_⟩
        rw [← hflip, flip_inner (b_ne_zero H _), hn']
  obtain ⟨hγR, hγnorm⟩ := hroot_sum k (le_refl k) hk
  let γ := ∑ i : Fin k, b (v i)
  have hγU : γ ∈ Submodule.span ℝ (b '' I) :=
    Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨v i, hvI i, rfl⟩
  have hγpos : ∀ t : Fin n, 0 ≤ b.repr γ t := by
    intro t
    simp only [γ, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hγ_le : pairing u γ ≤ 1 := by
    rcases hm γ hγR hγU hγpos with h | h <;> linarith
  have hsum_w : ∑ i : Fin k, pairing u (b (v i)) = pairing u γ := by
    unfold pairing
    rw [hγnorm, inner_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hnorm i]
  have hw_nonneg : ∀ i : Fin k, 0 ≤ pairing u (b (v i)) := by
    intro i
    have hiU : b (v i) ∈ Submodule.span ℝ (b '' I) := Submodule.subset_span ⟨v i, hvI i, rfl⟩
    have hipos : ∀ t : Fin n, 0 ≤ b.repr (b (v i)) t := fun t => by
      simp [Finsupp.single_apply]; split_ifs <;> norm_num
    rcases hm (b (v i)) (H.simple _) hiU hipos with h | h <;> linarith
  have hpair_u : ∀ s : Fin k, pairing u (b (v s)) =
      ∑ r : Fin k, b.repr u (v r) * pairing (b (v r)) (b (v s)) := by
    intro s
    unfold pairing
    conv_lhs => rw [← b.sum_repr u]
    rw [sum_inner, Finset.mul_sum, Finset.sum_div]
    have hsplit : ∑ t : Fin n, 2 * ⟪b.repr u t • b t, b (v s)⟫ / ⟪b (v s), b (v s)⟫ =
        ∑ t ∈ Finset.univ.image v, 2 * ⟪b.repr u t • b t, b (v s)⟫ / ⟪b (v s), b (v s)⟫ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
      have ht_not : t ∉ Set.range v := by
        rintro ⟨r, rfl⟩; exact ht (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
      by_cases htI : t ∈ I
      · rw [real_inner_smul_left, hno_out s t htI ht_not, mul_zero, mul_zero, zero_div]
      · have h0 : b.repr u t = 0 := (mem_span_set_iff (b := b) I u).mp hu t htI
        rw [h0, zero_smul, inner_zero_left, mul_zero, zero_div]
    rw [hsplit, Finset.sum_image (fun x _ y _ h => hinj h)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [real_inner_smul_left]; ring
  have htel : ∑ s : Fin k, ((k - s.val : ℕ) : ℝ) * pairing u (b (v s)) =
      ((k : ℝ) + 1) * b.repr u (v ⟨0, hk⟩) := by
    simp_rw [hpair_u, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoeff : ∀ r : Fin k,
        ∑ s : Fin k, ((k - s.val : ℕ) : ℝ) * (b.repr u (v r) * pairing (b (v r)) (b (v s))) =
        b.repr u (v r) * (if r.val = 0 then (k : ℝ) + 1 else 0) := by
      intro r
      have hfactor : ∑ s : Fin k, ((k - s.val : ℕ) : ℝ) * (b.repr u (v r) * pairing (b (v r)) (b (v s))) =
          b.repr u (v r) * ∑ s : Fin k, ((k - s.val : ℕ) : ℝ) * pairing (b (v r)) (b (v s)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [hfactor]
      congr 1
      have hp_val : ∀ s : Fin k, pairing (b (v r)) (b (v s)) =
          if s = r then 2 else if r.val + 1 = s.val ∨ s.val + 1 = r.val then -1 else 0 := by
        intro s
        by_cases hsr : s = r
        · subst hsr; rw [if_pos rfl, pairing_self (b_ne_zero H _)]
        · rw [if_neg hsr]
          by_cases ha : r.val + 1 = s.val ∨ s.val + 1 = r.val
          · rw [if_pos ha]; exact hpair_adj r s ha
          · rw [if_neg ha]
            have hna : ¬ adj b (v r) (v s) := fun h => ha ((hadj_in r s).mp h)
            have hne : v r ≠ v s := fun e => hsr (hinj e).symm
            have hdot0 : ⟪b (v r), b (v s)⟫ = 0 := by by_contra hd; exact hna ⟨hne, hd⟩
            unfold pairing; rw [hdot0]; ring
      simp_rw [hp_val]
      by_cases hr0 : r.val = 0
      · rw [if_pos hr0]
        by_cases hk1 : k = 1
        · subst hk1
          have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0
          rw [hreq, Fin.sum_univ_one]; norm_num
        · let r1 : Fin k := ⟨1, by omega⟩
          have hr_ne : r ≠ r1 := fun e => by have := congrArg Fin.val e; dsimp [r1] at this; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr_ne.symm, Finset.mem_univ r1⟩)]
          have hrest : ∑ s ∈ (Finset.univ.erase r).erase r1,
              ((k - s.val : ℕ) : ℝ) * (if s = r then 2 else if r.val + 1 = s.val ∨ s.val + 1 = r.val then -1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun s hs => ?_
            have hs1 : s ≠ r1 := (Finset.mem_erase.mp hs).1
            have hsr : s ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
            have hna : ¬ (r.val + 1 = s.val ∨ s.val + 1 = r.val) := by
              rintro (h | h)
              · exact hs1 (Fin.ext (by dsimp [r1]; omega))
              · omega
            simp [hsr, hna]
          rw [hrest, add_zero]
          simp only [if_true, hr_ne.symm, if_false, hr0, r1, Nat.sub_zero, Nat.cast_sub (by omega : 1 ≤ k)]
          norm_num; try ring
      · rw [if_neg hr0]
        let rp : Fin k := ⟨r.val - 1, by omega⟩
        have hrp_ne : rp ≠ r := fun e => by have := congrArg Fin.val e; dsimp [rp] at this; omega
        by_cases hrlast : r.val + 1 < k
        · let rn : Fin k := ⟨r.val + 1, hrlast⟩
          have hrn_ne : rn ≠ r := fun e => by have := congrArg Fin.val e; dsimp [rn] at this; omega
          have hrn_rp : rn ≠ rp := fun e => by have := congrArg Fin.val e; dsimp [rn, rp] at this; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrp_ne, Finset.mem_univ rp⟩)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrn_rp, Finset.mem_erase.mpr ⟨hrn_ne, Finset.mem_univ rn⟩⟩)]
          have hrest : ∑ s ∈ ((Finset.univ.erase r).erase rp).erase rn,
              ((k - s.val : ℕ) : ℝ) * (if s = r then 2 else if r.val + 1 = s.val ∨ s.val + 1 = r.val then -1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun s hs => ?_
            have hsn : s ≠ rn := (Finset.mem_erase.mp hs).1
            have hsp : s ≠ rp := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
            have hsr : s ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2).1
            have hna : ¬ (r.val + 1 = s.val ∨ s.val + 1 = r.val) := by
              rintro (h | h)
              · exact hsn (Fin.ext (by dsimp [rn]; omega))
              · exact hsp (Fin.ext (by dsimp [rp]; omega))
            simp [hsr, hna]
          rw [hrest, add_zero]
          have c1 : r.val + 1 = rp.val ∨ rp.val + 1 = r.val := Or.inr (by dsimp [rp]; omega)
          have c2 : r.val + 1 = rn.val ∨ rn.val + 1 = r.val := Or.inl rfl
          simp only [if_true, hrp_ne, hrn_ne, if_false, c1, c2]
          have h1 : ((k - r.val : ℕ) : ℝ) = (k : ℝ) - r.val := by rw [Nat.cast_sub (by omega)]
          have h2 : ((k - rp.val : ℕ) : ℝ) = (k : ℝ) - r.val + 1 := by
            dsimp [rp]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ r.val)]; push_cast; ring
          have h3 : ((k - rn.val : ℕ) : ℝ) = (k : ℝ) - r.val - 1 := by
            dsimp [rn]; rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [h1, h2, h3]; try ring
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrp_ne, Finset.mem_univ rp⟩)]
          have hrest : ∑ s ∈ (Finset.univ.erase r).erase rp,
              ((k - s.val : ℕ) : ℝ) * (if s = r then 2 else if r.val + 1 = s.val ∨ s.val + 1 = r.val then -1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun s hs => ?_
            have hsp : s ≠ rp := (Finset.mem_erase.mp hs).1
            have hsr : s ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
            have hna : ¬ (r.val + 1 = s.val ∨ s.val + 1 = r.val) := by
              rintro (h | h)
              · omega
              · exact hsp (Fin.ext (by dsimp [rp]; omega))
            simp [hsr, hna]
          rw [hrest, add_zero]
          simp only [if_true, hrp_ne, if_false]
          rw [if_pos (Or.inr (by dsimp [rp]; omega))]
          have h1 : k - r.val = 1 := by omega
          have h2 : k - rp.val = 2 := by dsimp [rp]; omega
          rw [h1, h2]; norm_num
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
    · simp [mul_comm]
    · intro r _ hr
      have hne : r.val ≠ 0 := fun e => hr (Fin.ext e)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle : ((k : ℝ) + 1) * b.repr u (v ⟨0, hk⟩) ≤ (k : ℝ) := by
    rw [← htel]
    calc ∑ s : Fin k, ((k - s.val : ℕ) : ℝ) * pairing u (b (v s))
        ≤ ∑ s : Fin k, (k : ℝ) * pairing u (b (v s)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k s.val) (hw_nonneg s)
      _ = (k : ℝ) * ∑ s : Fin k, pairing u (b (v s)) := by rw [← Finset.mul_sum]
      _ = (k : ℝ) * pairing u γ := by rw [hsum_w]
      _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hγ_le (Nat.cast_nonneg k)
      _ = (k : ℝ) := mul_one _
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hk1_pos]
  linarith


lemma max_minusPairing_le_short_G2 [FiniteDimensional ℝ E] (H : RootData R b)
    {I : Set (Fin n)} {u : E} {j : Fin n} (hjI : j ∉ I) (hjs : ¬ IsShortSimple R b j)
    (hu : u ∈ Submodule.span ℝ (b '' I))
    (hm : ∀ a ∈ R, a ∈ Submodule.span ℝ (b '' I) →
      (∀ i, 0 ≤ b.repr a i) → pairing u a = 0 ∨ pairing u a = 1)
    (htriple : ∃ p₀ q₀ : Fin n, sameComp b j p₀ ∧ adj b p₀ q₀ ∧ edgeWeight b p₀ q₀ = 3) :
    ∃ k : Fin n, IsShortSimple R b k ∧ -pairing u (b j) ≤ nodeConstant b k := by
  classical
  obtain ⟨p₀, q₀, hjp₀, hadj₀, he3⟩ := htriple
  -- No third vertex can attach to p₀ or q₀.
  have hno3 : ∀ x : Fin n, x ≠ p₀ → x ≠ q₀ → ¬ adj b p₀ x ∧ ¬ adj b q₀ x := by
    intro x hxp hxq
    have aux : ∀ a₁ a₂ : Fin n, a₁ ≠ a₂ → edgeWeight b a₁ a₂ = 3 →
        x ≠ a₁ → x ≠ a₂ → ¬ adj b a₁ x := by
      intro a₁ a₂ ha12 ha3 hxa1 hxa2 hax
      have hd12 : ⟪uvec b a₁, uvec b a₂⟫ = -Real.sqrt 3 / 2 :=
        inner_uvec_of_edgeWeight H ha12 (by norm_num) ha3
      have hd1x : ⟪uvec b a₁, uvec b x⟫ ≤ -1 / 2 := inner_uvec_le_neg_half H hax
      have hd2x : ⟪uvec b a₂, uvec b x⟫ ≤ 0 := inner_uvec_nonpos H hxa2.symm
      let f : Fin n → ℝ := fun t =>
        if t = a₁ then 2 else if t = a₂ then Real.sqrt 3 else if t = x then 1 else 0
      have hsf : ∑ t : Fin n, f t • uvec b t =
          (2 : ℝ) • uvec b a₁ + Real.sqrt 3 • uvec b a₂ + uvec b x := by
        have hf_sp : ∀ t : Fin n, f t • uvec b t =
            (if t = a₁ then (2 : ℝ) else 0) • uvec b t +
            (if t = a₂ then Real.sqrt 3 else 0) • uvec b t +
            (if t = x then (1 : ℝ) else 0) • uvec b t := by
          intro t; dsimp [f]
          by_cases h1 : t = a₁
          · rw [h1]; simp [ha12, hxa1.symm]
          · by_cases h2 : t = a₂
            · rw [h2]; simp [ha12.symm, hxa2.symm]
            · by_cases h3 : t = x
              · rw [h3]; simp [hxa1, hxa2]
              · simp [h1, h2, h3]
        simp_rw [hf_sp, Finset.sum_add_distrib]
        simp
      have hpos : 0 < ⟪(2 : ℝ) • uvec b a₁ + Real.sqrt 3 • uvec b a₂ + uvec b x,
          (2 : ℝ) • uvec b a₁ + Real.sqrt 3 • uvec b a₂ + uvec b x⟫ := by
        rw [← hsf]
        exact uvec_lincomb_pos H ⟨a₁, by simp [f]⟩
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hexp : ⟪(2 : ℝ) • uvec b a₁ + Real.sqrt 3 • uvec b a₂ + uvec b x,
          (2 : ℝ) • uvec b a₁ + Real.sqrt 3 • uvec b a₂ + uvec b x⟫ =
          8 + 4 * Real.sqrt 3 * ⟪uvec b a₁, uvec b a₂⟫ + 4 * ⟪uvec b a₁, uvec b x⟫ +
          2 * Real.sqrt 3 * ⟪uvec b a₂, uvec b x⟫ := by
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          inner_uvec_self H]
        rw [real_inner_comm (uvec b a₂) (uvec b a₁), real_inner_comm (uvec b x) (uvec b a₁),
          real_inner_comm (uvec b x) (uvec b a₂)]
        nlinarith
      nlinarith
    exact ⟨aux p₀ q₀ hadj₀.1 he3 hxp hxq,
      aux q₀ p₀ hadj₀.1.symm (by unfold edgeWeight at he3 ⊢; linarith) hxq hxp⟩
  have hcomp_eq : ∀ k : Fin n, sameComp b p₀ k → k = p₀ ∨ k = q₀ := by
    intro k hk
    induction hk with
    | refl => exact Or.inl rfl
    | @tail x y _ hxy ih =>
      rcases ih with rfl | rfl
      · by_cases hyq : y = q₀
        · exact Or.inr hyq
        · exfalso; exact (hno3 y hxy.1.symm hyq).1 hxy
      · by_cases hyp : y = p₀
        · exact Or.inl hyp
        · exfalso; exact (hno3 y hyp hxy.1.symm).2 hxy
  -- Orient: s is short, l is long.
  have hpair3 : (pairing (b p₀) (b q₀) = -1 ∧ pairing (b q₀) (b p₀) = -3) ∨
      (pairing (b p₀) (b q₀) = -3 ∧ pairing (b q₀) (b p₀) = -1) := by
    rcases pairing_simple_cases H hadj₀.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (unfold edgeWeight at he3; rw [h1, h2] at he3; try norm_num at he3)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hex_orient : ∃ s l : Fin n, s ≠ l ∧ pairing (b s) (b l) = -1 ∧ pairing (b l) (b s) = -3 ∧
      (∀ k, sameComp b s k → k = s ∨ k = l) ∧ (j = s ∨ j = l) := by
    have hj_in := hcomp_eq j (sameComp_symm hjp₀)
    rcases hpair3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨p₀, q₀, hadj₀.1, h1, h2, hcomp_eq, hj_in⟩
    · refine ⟨q₀, p₀, hadj₀.1.symm, h2, h1, ?_, hj_in.symm⟩
      intro k hk
      exact (hcomp_eq k (Relation.ReflTransGen.head hadj₀ hk)).symm
  obtain ⟨s, l, hsl, hpsl, hpls, hcomp_s, hj_sl⟩ := hex_orient
  have hnorm3 : ⟪b l, b l⟫ = 3 * ⟪b s, b s⟫ := by
    have hm := pairing_mul_norm s l H
    rw [hpsl, hpls] at hm; linarith
  have hs_short : IsShortSimple R b s := by
    refine isShortSimple_of_min_norm H fun k hk => ?_
    rcases hcomp_s k hk with rfl | rfl
    · exact le_rfl
    · linarith [real_inner_self_pos.mpr (b_ne_zero H s)]
  have hjl : j = l := by
    rcases hj_sl with rfl | rfl
    · exact absurd hs_short hjs
    · rfl
  subst hjl
  have hnc_ge : (3 : ℝ) / 2 ≤ nodeConstant b s := by
    have hge := nodeConstant_ge_of_mem H s (Submodule.subset_span ⟨j, hsl.symm, rfl⟩) (b_ne_zero H j)
    have hdot : ⟪b j, b s⟫ = -3 / 2 * ⟪b s, b s⟫ := by
      have hs0 : ⟪b s, b s⟫ ≠ 0 := (real_inner_self_pos.mpr (b_ne_zero H s)).ne'
      have h1 : 2 * ⟪b j, b s⟫ / ⟪b s, b s⟫ = -3 := hpls
      rw [div_eq_iff hs0] at h1; linarith
    have hspos : 0 < ⟪b s, b s⟫ := real_inner_self_pos.mpr (b_ne_zero H s)
    have heval : 2 * ⟪b j, b s⟫ ^ 2 / (⟪b j, b j⟫ * ⟪b s, b s⟫) = 3 / 2 := by
      rw [hdot, hnorm3]; field_simp [hspos.ne']; try ring
    linarith
  have hpair_u_l : -pairing u (b j) ≤ 1 / 2 := by
    have hbl_ne : ∀ t : Fin n, t ≠ j → t ≠ s → ⟪b t, b j⟫ = 0 := by
      intro t htl hts
      by_contra hd
      have ha : adj b j t := ⟨htl.symm, by rwa [real_inner_comm]⟩
      have hst : sameComp b s t :=
        Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨hsl, by
          intro hd0; unfold pairing at hpsl; rw [hd0] at hpsl; norm_num at hpsl⟩)
          (Relation.ReflTransGen.single ha)
      rcases hcomp_s t hst with rfl | rfl
      · exact hts rfl
      · exact htl rfl
    have hpu : pairing u (b j) = b.repr u s * (-1) := by
      unfold pairing
      conv_lhs => rw [← b.sum_repr u]
      rw [sum_inner, Finset.mul_sum, Finset.sum_div, Finset.sum_eq_single s]
      · rw [real_inner_smul_left]
        have : 2 * (b.repr u s * ⟪b s, b j⟫) / ⟪b j, b j⟫ = b.repr u s * pairing (b s) (b j) := by
          unfold pairing; ring
        rw [this, hpsl]
      · intro t _ hts
        by_cases htl : t = j
        · rw [htl]
          have h0 : b.repr u j = 0 := (mem_span_set_iff (b := b) I u).mp hu j hjI
          rw [h0, zero_smul, inner_zero_left, mul_zero, zero_div]
        · rw [real_inner_smul_left, hbl_ne t htl hts, mul_zero, mul_zero, zero_div]
      · intro h; exact absurd (Finset.mem_univ s) h
    by_cases hsI : s ∈ I
    · have hpus : pairing u (b s) = 2 * b.repr u s := by
        unfold pairing
        conv_lhs => rw [← b.sum_repr u]
        rw [sum_inner, Finset.mul_sum, Finset.sum_div, Finset.sum_eq_single s]
        · rw [real_inner_smul_left]
          have hs0 : ⟪b s, b s⟫ ≠ 0 := (real_inner_self_pos.mpr (b_ne_zero H s)).ne'
          field_simp [hs0]
        · intro t _ hts
          by_cases htl : t = j
          · rw [htl]
            have h0 : b.repr u j = 0 := (mem_span_set_iff (b := b) I u).mp hu j hjI
            rw [h0, zero_smul, inner_zero_left, mul_zero, zero_div]
          · have hdot0 : ⟪b t, b s⟫ = 0 := by
              by_contra hd
              rcases hcomp_s t (Relation.ReflTransGen.single ⟨hts.symm, by rwa [real_inner_comm]⟩) with rfl | rfl
              · exact hts rfl
              · exact htl rfl
            rw [real_inner_smul_left, hdot0, mul_zero, mul_zero, zero_div]
        · intro h; exact absurd (Finset.mem_univ s) h
      have hsU : b s ∈ Submodule.span ℝ (b '' I) := Submodule.subset_span ⟨s, hsI, rfl⟩
      have hspos : ∀ i, 0 ≤ b.repr (b s) i := fun i => by
        simp [Finsupp.single_apply]; split_ifs <;> norm_num
      rcases hm (b s) (H.simple s) hsU hspos with h | h <;> linarith
    · have h0 : b.repr u s = 0 := (mem_span_set_iff (b := b) I u).mp hu s hsI
      linarith
  exact ⟨s, hs_short, by linarith⟩

structure DoubleComp (H : RootData R b) (j : Fin n) where
  p₀ : Fin n
  q₀ : Fin n
  hadj₀ : adj b p₀ q₀
  hp0q0 : pairing (b p₀) (b q₀) = -2
  hq0p0 : pairing (b q₀) (b p₀) = -1
  a : ℕ
  P : Fin a → Fin n
  ha_pos : 0 < a
  hP_inj : Function.Injective P
  hP0 : P ⟨0, ha_pos⟩ = p₀
  hP_neq : ∀ r, P r ≠ q₀
  hP_adj : ∀ r : ℕ, (hr : r + 1 < a) → adj b (P ⟨r, by omega⟩) (P ⟨r + 1, hr⟩)
  hP_adj_iff : ∀ r s : Fin a, adj b (P r) (P s) ↔ r.val + 1 = s.val ∨ s.val + 1 = r.val
  hP_single : ∀ r : ℕ, (hr : r + 1 < a) → edgeWeight b (P ⟨r, by omega⟩) (P ⟨r + 1, hr⟩) = 1
  bl : ℕ
  Q : Fin bl → Fin n
  hbl_pos : 0 < bl
  hQ_inj : Function.Injective Q
  hQ0 : Q ⟨0, hbl_pos⟩ = q₀
  hQ_nep : ∀ s, Q s ≠ p₀
  hQ_adj : ∀ r : ℕ, (hr : r + 1 < bl) → adj b (Q ⟨r, by omega⟩) (Q ⟨r + 1, hr⟩)
  hQ_adj_iff : ∀ r s : Fin bl, adj b (Q r) (Q s) ↔ r.val + 1 = s.val ∨ s.val + 1 = r.val
  hQ_single : ∀ r : ℕ, (hr : r + 1 < bl) → edgeWeight b (Q ⟨r, by omega⟩) (Q ⟨r + 1, hr⟩) = 1
  hPQ_disj : ∀ r s, P r ≠ Q s
  hPQ_adj : ∀ r s, adj b (P r) (Q s) → r.val = 0 ∧ s.val = 0
  hp0_norm : ⟪b p₀, b p₀⟫ = 2 * ⟪b q₀, b q₀⟫
  hP_norm : ∀ r, ⟪b (P r), b (P r)⟫ = 2 * ⟪b q₀, b q₀⟫
  hQ_norm : ∀ s, ⟪b (Q s), b (Q s)⟫ = ⟪b q₀, b q₀⟫
  hq0_short : IsShortSimple R b q₀
  r₀ : Fin a
  hj_eq : j = P r₀
  hab_bound : (a - 1) * (bl - 1) < 2
  hout_P : ∀ r t, t ∉ Set.range P → t ∉ Set.range Q → ⟪b t, b (P r)⟫ = 0
  hout_Q : ∀ s t, t ∉ Set.range P → t ∉ Set.range Q → ⟪b t, b (Q s)⟫ = 0

lemma exists_doubleComp (H : RootData R b) {j : Fin n} (hjs : ¬ IsShortSimple R b j)
    (hex_edge : ∃ p₀ q₀ : Fin n, sameComp b j p₀ ∧ adj b p₀ q₀ ∧ ⟪b p₀, b p₀⟫ ≠ ⟪b q₀, b q₀⟫)
    (htriple : ¬ ∃ p₀ q₀ : Fin n, sameComp b j p₀ ∧ adj b p₀ q₀ ∧ edgeWeight b p₀ q₀ = 3) :
    Nonempty (DoubleComp H j) := by
  classical
  have hex_double : ∃ p₀ q₀ : Fin n, sameComp b j p₀ ∧ adj b p₀ q₀ ∧
      pairing (b p₀) (b q₀) = -2 ∧ pairing (b q₀) (b p₀) = -1 := by
    obtain ⟨x, y, hjx, hxy, hnorm_ne⟩ := hex_edge
    rcases pairing_simple_cases H hxy.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso
      have : ⟪b x, b y⟫ = 0 := by
        unfold pairing at h1; linarith [(div_eq_zero_iff.mp h1).resolve_right (real_inner_self_pos.mpr (b_ne_zero H y)).ne']
      exact hxy.2 this
    · exfalso
      have hm := pairing_mul_norm x y H
      rw [h1, h2] at hm; exact hnorm_ne (by linarith)
    · exact ⟨y, x, sameComp_trans hjx (Relation.ReflTransGen.single hxy), adj_symm hxy, h2, h1⟩
    · exact ⟨x, y, hjx, hxy, h1, h2⟩
    · exfalso; exact htriple ⟨x, y, hjx, hxy, by unfold edgeWeight; rw [h1, h2]; norm_num⟩
    · exfalso; exact htriple ⟨x, y, hjx, hxy, by unfold edgeWeight; rw [h1, h2]; norm_num⟩
  obtain ⟨p₀, q₀, hjp₀, hadj₀, hp0q0, hq0p0⟩ := hex_double
  have he2_pq : edgeWeight b p₀ q₀ = 2 := by unfold edgeWeight; rw [hp0q0, hq0p0]; norm_num
  have he2_qp : edgeWeight b q₀ p₀ = 2 := by unfold edgeWeight; rw [hp0q0, hq0p0]; norm_num
  -- Build maximal chains P (from p₀ avoiding q₀) and Q (from q₀ avoiding p₀).
  obtain ⟨a, P, ha_pos, hP_inj, hP0, hP_neq, hP_adj, hP_max⟩ :=
    exists_maximal_chain H hadj₀.1 he2_pq n 1 (fun _ => p₀) (by omega) (by omega)
      (fun x y _ => Subsingleton.elim x y) rfl (fun _ => hadj₀.1) (fun _ h => by omega)
  obtain ⟨bl, Q, hbl_pos, hQ_inj, hQ0, hQ_nep, hQ_adj, hQ_max⟩ :=
    exists_maximal_chain H hadj₀.1.symm he2_qp n 1 (fun _ => q₀) (by omega) (by omega)
      (fun x y _ => Subsingleton.elim x y) rfl (fun _ => hadj₀.1.symm) (fun _ h => by omega)
  -- P and Q are disjoint.
  have hPQ_disj : ∀ r : Fin a, ∀ s : Fin bl, P r ≠ Q s := by
    by_contra hnot
    have hex_r : ∃ r : ℕ, ∃ hr : r < a, ∃ s : Fin bl, P ⟨r, hr⟩ = Q s := by
      by_contra hno
      exact hnot fun r s hrs => hno ⟨r.val, r.isLt, s, hrs⟩
    let r0 := Nat.find hex_r
    have hr0_spec := Nat.find_spec hex_r
    obtain ⟨hr0_lt, s0, hPQs⟩ := hr0_spec
    have hr0_pos : 0 < r0 := by
      by_contra h0
      have hr00 : r0 = 0 := by omega
      have heq0 : P ⟨0, ha_pos⟩ = Q s0 := by
        dsimp [r0] at hr00
        convert hPQs using 2; ext; exact hr00.symm
      rw [hP0] at heq0
      exact hQ_nep s0 heq0.symm
    have hs0_pos : 0 < s0.val := by
      by_contra h0
      have hs00 : s0 = ⟨0, hbl_pos⟩ := Fin.ext (show s0.val = 0 by omega)
      rw [hs00, hQ0] at hPQs
      exact hP_neq _ hPQs
    let P_pre : Fin r0 → Fin n := fun i => P ⟨i.val, by omega⟩
    let Q_pre : Fin s0.val → Fin n := fun i => Q ⟨i.val, by omega⟩
    have hP_pre_inj : Function.Injective P_pre := fun x y hxy =>
      Fin.ext (by simpa using congrArg Fin.val (hP_inj hxy))
    have hQ_pre_inj : Function.Injective Q_pre := fun x y hxy =>
      Fin.ext (by simpa using congrArg Fin.val (hQ_inj hxy))
    have hpre_disj : ∀ i : Fin r0, ∀ k : Fin s0.val, P_pre i ≠ Q_pre k := fun i k e =>
      Nat.find_min hex_r i.isLt ⟨by omega, ⟨k.val, by omega⟩, e⟩
    let vP := ∑ i : Fin r0, uvec b (P_pre i)
    let vQ := ∑ i : Fin s0.val, uvec b (Q_pre i)
    let w := uvec b (P ⟨r0, hr0_lt⟩)
    have hvP : ⟪vP, vP⟫ ≤ 1 :=
      chain_norm_le_one H r0 P_pre hr0_pos hP_pre_inj (fun r hr => hP_adj r (by omega))
    have hvQ : ⟪vQ, vQ⟫ ≤ 1 :=
      chain_norm_le_one H s0.val Q_pre hs0_pos hQ_pre_inj (fun r hr => hQ_adj r (by omega))
    have hvPvQ : ⟪vP, vQ⟫ ≤ -Real.sqrt 2 / 2 := by
      rw [sum_inner]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hr0_pos⟩ : Fin r0))]
      have h0 : ⟪uvec b (P_pre ⟨0, hr0_pos⟩), vQ⟫ ≤ -Real.sqrt 2 / 2 := by
        rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hs0_pos⟩ : Fin s0.val))]
        have h00 : ⟪uvec b (P_pre ⟨0, hr0_pos⟩), uvec b (Q_pre ⟨0, hs0_pos⟩)⟫ = -Real.sqrt 2 / 2 := by
          have e1 : P_pre ⟨0, hr0_pos⟩ = p₀ := hP0
          have e2 : Q_pre ⟨0, hs0_pos⟩ = q₀ := hQ0
          rw [e1, e2]
          exact inner_uvec_of_edgeWeight H hadj₀.1 (by norm_num) he2_pq
        have hrest : ∑ k ∈ Finset.univ.erase (⟨0, hs0_pos⟩ : Fin s0.val),
            ⟪uvec b (P_pre ⟨0, hr0_pos⟩), uvec b (Q_pre k)⟫ ≤ 0 :=
          Finset.sum_nonpos fun k _ => inner_uvec_nonpos H (hpre_disj _ k)
        linarith
      have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hr0_pos⟩ : Fin r0), ⟪uvec b (P_pre i), vQ⟫ ≤ 0 :=
        Finset.sum_nonpos fun i _ => by
          rw [inner_sum]
          exact Finset.sum_nonpos fun k _ => inner_uvec_nonpos H (hpre_disj i k)
      linarith
    have hvPw : ⟪vP, w⟫ ≤ -1 / 2 := by
      rw [sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨r0 - 1, by omega⟩ : Fin r0))]
      have h1 : ⟪uvec b (P_pre ⟨r0 - 1, by omega⟩), w⟫ ≤ -1 / 2 := by
        have ha := hP_adj (r0 - 1) (by omega)
        have e1 : (⟨r0 - 1 + 1, by omega⟩ : Fin a) = ⟨r0, hr0_lt⟩ := by ext; dsimp; omega
        rw [e1] at ha
        exact inner_uvec_le_neg_half H ha
      have hrest : ∑ i ∈ Finset.univ.erase (⟨r0 - 1, by omega⟩ : Fin r0), ⟪uvec b (P_pre i), w⟫ ≤ 0 :=
        Finset.sum_nonpos fun i _ => inner_uvec_nonpos H (fun e => by
          have := congrArg Fin.val (hP_inj e); dsimp [P_pre] at this; omega)
      linarith
    have hvQw : ⟪vQ, w⟫ ≤ -1 / 2 := by
      rw [sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨s0.val - 1, by omega⟩ : Fin s0.val))]
      have h1 : ⟪uvec b (Q_pre ⟨s0.val - 1, by omega⟩), w⟫ ≤ -1 / 2 := by
        have ha := hQ_adj (s0.val - 1) (by omega)
        have e1 : (⟨s0.val - 1 + 1, by omega⟩ : Fin bl) = s0 := by ext; dsimp; omega
        rw [e1, ← hPQs] at ha
        exact inner_uvec_le_neg_half H ha
      have hrest : ∑ i ∈ Finset.univ.erase (⟨s0.val - 1, by omega⟩ : Fin s0.val), ⟪uvec b (Q_pre i), w⟫ ≤ 0 :=
        Finset.sum_nonpos fun i _ => inner_uvec_nonpos H (fun e => by
          rw [hPQs] at e
          have := congrArg Fin.val (hQ_inj e); dsimp [Q_pre] at this; omega)
      linarith
    have hnn : 0 ≤ ⟪vP + vQ + w, vP + vQ + w⟫ := real_inner_self_nonneg
    have hexp : ⟪vP + vQ + w, vP + vQ + w⟫ =
        ⟪vP, vP⟫ + ⟪vQ, vQ⟫ + 1 + 2 * ⟪vP, vQ⟫ + 2 * ⟪vP, w⟫ + 2 * ⟪vQ, w⟫ := by
      simp only [inner_add_left, inner_add_right]
      have hww : ⟪w, w⟫ = 1 := inner_uvec_self H _
      rw [hww, real_inner_comm vQ vP, real_inner_comm w vP, real_inner_comm w vQ]
      ring
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  -- No edge between P and Q except (P 0, Q 0).
  have hPQ_adj : ∀ r : Fin a, ∀ s : Fin bl, adj b (P r) (Q s) → r.val = 0 ∧ s.val = 0 := by
    intro r s hrs
    by_contra hne0
    let vP := ∑ i : Fin (r.val + 1), uvec b (P ⟨i.val, by omega⟩)
    let vQ := ∑ i : Fin (s.val + 1), uvec b (Q ⟨i.val, by omega⟩)
    have hvP : ⟪vP, vP⟫ ≤ 1 := chain_norm_le_one H (r.val + 1) (fun i => P ⟨i.val, by omega⟩)
      (by omega) (fun x y hxy => Fin.ext (by simpa using congrArg Fin.val (hP_inj hxy)))
      (fun i hi => hP_adj i (by omega))
    have hvQ : ⟪vQ, vQ⟫ ≤ 1 := chain_norm_le_one H (s.val + 1) (fun i => Q ⟨i.val, by omega⟩)
      (by omega) (fun x y hxy => Fin.ext (by simpa using congrArg Fin.val (hQ_inj hxy)))
      (fun i hi => hQ_adj i (by omega))
    have hvPvQ : ⟪vP, vQ⟫ ≤ -Real.sqrt 2 / 2 - 1 / 2 := by
      rw [sum_inner]
      have h1' : ∑ x : Fin (r.val + 1), ⟪uvec b (P ⟨x.val, by omega⟩), vQ⟫ =
          ∑ x : Fin (r.val + 1), ∑ y : Fin (s.val + 1), ⟪uvec b (P ⟨x.val, by omega⟩), uvec b (Q ⟨y.val, by omega⟩)⟫ :=
        Finset.sum_congr rfl fun x _ => inner_sum _ _ _
      rw [h1', ← Finset.sum_product', Finset.univ_product_univ]
      let p00 : Fin (r.val + 1) × Fin (s.val + 1) := (⟨0, by omega⟩, ⟨0, by omega⟩)
      let prs : Fin (r.val + 1) × Fin (s.val + 1) := (⟨r.val, by omega⟩, ⟨s.val, by omega⟩)
      have hne_pair : p00 ≠ prs := by
        intro e
        have h1 := congrArg (fun z => z.1.val) e
        have h2 := congrArg (fun z => z.2.val) e
        dsimp [p00, prs] at h1 h2
        exact hne0 ⟨h1.symm, h2.symm⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p00)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_pair.symm, Finset.mem_univ prs⟩)]
      have h1 : ⟪uvec b (P ⟨0, by omega⟩), uvec b (Q ⟨0, by omega⟩)⟫ = -Real.sqrt 2 / 2 := by
        have e1 : P ⟨0, by omega⟩ = p₀ := hP0
        have e2 : Q ⟨0, by omega⟩ = q₀ := hQ0
        rw [e1, e2]; exact inner_uvec_of_edgeWeight H hadj₀.1 (by norm_num) he2_pq
      have h2 : ⟪uvec b (P ⟨r.val, by omega⟩), uvec b (Q ⟨s.val, by omega⟩)⟫ ≤ -1 / 2 :=
        inner_uvec_le_neg_half H hrs
      have hrest : ∑ x ∈ (Finset.univ.erase p00).erase prs,
          ⟪uvec b (P ⟨x.1.val, by omega⟩), uvec b (Q ⟨x.2.val, by omega⟩)⟫ ≤ 0 :=
        Finset.sum_nonpos fun x _ => inner_uvec_nonpos H (hPQ_disj _ _)
      linarith
    have hnn : 0 ≤ ⟪vP + vQ, vP + vQ⟫ := real_inner_self_nonneg
    have hexp : ⟪vP + vQ, vP + vQ⟫ = ⟪vP, vP⟫ + ⟪vQ, vQ⟫ + 2 * ⟪vP, vQ⟫ := by
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm vQ vP]; ring
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  -- Component of p₀ is precisely range P ∪ range Q.
  have hcomp_PQ : ∀ k : Fin n, sameComp b p₀ k → k ∈ Set.range P ∨ k ∈ Set.range Q := by
    intro k hk
    induction hk with
    | refl => exact Or.inl ⟨⟨0, ha_pos⟩, hP0⟩
    | @tail x y _ hxy ih =>
      rcases ih with ⟨r, rfl⟩ | ⟨s, rfl⟩
      · rcases hP_max r y hxy with hyP | rfl
        · exact Or.inl hyP
        · exact Or.inr ⟨⟨0, hbl_pos⟩, hQ0⟩
      · rcases hQ_max s y hxy with hyQ | rfl
        · exact Or.inr hyQ
        · exact Or.inl ⟨⟨0, ha_pos⟩, hP0⟩
  -- Exact adjacency inside P and inside Q, and all edges inside P, Q have edgeWeight 1.
  have hP_adj_iff : ∀ r s : Fin a, adj b (P r) (P s) ↔ r.val + 1 = s.val ∨ s.val + 1 = r.val := by
    intro r s
    constructor
    · intro ha
      by_contra hne
      have hlt_or : r.val + 2 ≤ s.val ∨ s.val + 2 ≤ r.val := by
        have hrne : r.val ≠ s.val := fun e => ha.1 (congrArg P (Fin.ext e))
        omega
      rcases hlt_or with h1 | h2
      · exact chain_no_chord H P hP_inj hP_adj h1 ha
      · exact chain_no_chord H P hP_inj hP_adj h2 (adj_symm ha)
    · rintro (h1 | h2)
      · have ha := hP_adj r.val (by omega)
        convert ha using 2; exact Fin.ext h1.symm
      · have ha := hP_adj s.val (by omega)
        exact adj_symm (by convert ha using 2; exact Fin.ext h2.symm)
  have hQ_adj_iff : ∀ r s : Fin bl, adj b (Q r) (Q s) ↔ r.val + 1 = s.val ∨ s.val + 1 = r.val := by
    intro r s
    constructor
    · intro ha
      by_contra hne
      have hlt_or : r.val + 2 ≤ s.val ∨ s.val + 2 ≤ r.val := by
        have hrne : r.val ≠ s.val := fun e => ha.1 (congrArg Q (Fin.ext e))
        omega
      rcases hlt_or with h1 | h2
      · exact chain_no_chord H Q hQ_inj hQ_adj h1 ha
      · exact chain_no_chord H Q hQ_inj hQ_adj h2 (adj_symm ha)
    · rintro (h1 | h2)
      · have ha := hQ_adj r.val (by omega)
        convert ha using 2; exact Fin.ext h1.symm
      · have ha := hQ_adj s.val (by omega)
        exact adj_symm (by convert ha using 2; exact Fin.ext h2.symm)
  have hP_single : ∀ r : ℕ, (hr : r + 1 < a) → edgeWeight b (P ⟨r, by omega⟩) (P ⟨r + 1, hr⟩) = 1 := by
    intro r hr
    have ha := hP_adj r hr
    have hcases := (edgeWeight_eq_iff_adj H ha.1).mp ha
    rcases hcases with h1 | h2 | h3
    · exact h1
    · exfalso
      let P_pre : Fin (r + 1) → Fin n := fun i => P ⟨i.val, by omega⟩
      have hpre_inj : Function.Injective P_pre := fun x y hxy =>
        Fin.ext (by simpa using congrArg Fin.val (hP_inj hxy))
      exact chain_no_other_double H P_pre (by omega) hpre_inj (fun i hi => hP_adj i (by omega))
        (fun i => hP_neq _) (by change edgeWeight b (P ⟨0, ha_pos⟩) q₀ = 2; rw [hP0]; exact he2_pq)
        ⟨r, by omega⟩ (fun i e => by have := congrArg Fin.val (hP_inj e); dsimp [P_pre] at this; omega)
        (hP_neq _) h2
    · exfalso
      have hjp : sameComp b j (P ⟨r, by omega⟩) := by
        have : sameComp b p₀ (P ⟨r, by omega⟩) := by
          clear ha h3
          induction r with
          | zero => rw [hP0]; exact Relation.ReflTransGen.refl
          | succ m ihm =>
            exact Relation.ReflTransGen.tail (ihm (by omega)) (hP_adj m (by omega))
        exact sameComp_trans hjp₀ this
      exact htriple ⟨P ⟨r, by omega⟩, P ⟨r + 1, hr⟩, hjp, ha, h3⟩
  have hQ_single : ∀ r : ℕ, (hr : r + 1 < bl) → edgeWeight b (Q ⟨r, by omega⟩) (Q ⟨r + 1, hr⟩) = 1 := by
    intro r hr
    have ha := hQ_adj r hr
    have hcases := (edgeWeight_eq_iff_adj H ha.1).mp ha
    rcases hcases with h1 | h2 | h3
    · exact h1
    · exfalso
      let Q_pre : Fin (r + 1) → Fin n := fun i => Q ⟨i.val, by omega⟩
      have hpre_inj : Function.Injective Q_pre := fun x y hxy =>
        Fin.ext (by simpa using congrArg Fin.val (hQ_inj hxy))
      exact chain_no_other_double H Q_pre (by omega) hpre_inj (fun i hi => hQ_adj i (by omega))
        (fun i => hQ_nep _) (by change edgeWeight b (Q ⟨0, hbl_pos⟩) p₀ = 2; rw [hQ0]; exact he2_qp)
        ⟨r, by omega⟩ (fun i e => by have := congrArg Fin.val (hQ_inj e); dsimp [Q_pre] at this; omega)
        (hQ_nep _) h2
    · exfalso
      have hjq : sameComp b j (Q ⟨r, by omega⟩) := by
        have : sameComp b q₀ (Q ⟨r, by omega⟩) := by
          clear ha h3
          induction r with
          | zero => rw [hQ0]; exact Relation.ReflTransGen.refl
          | succ m ihm =>
            exact Relation.ReflTransGen.tail (ihm (by omega)) (hQ_adj m (by omega))
        exact sameComp_trans (sameComp_trans hjp₀ (Relation.ReflTransGen.single hadj₀)) this
      exact htriple ⟨Q ⟨r, by omega⟩, Q ⟨r + 1, hr⟩, hjq, ha, h3⟩
  -- Norms on P and Q: L = ⟪b q₀, b q₀⟫, ⟪b (P r), b (P r)⟫ = 2 * L, ⟪b (Q s), b (Q s)⟫ = L.
  let L := ⟪b q₀, b q₀⟫
  have hL_pos : 0 < L := real_inner_self_pos.mpr (b_ne_zero H q₀)
  have hp0_norm : ⟪b p₀, b p₀⟫ = 2 * L := by
    have hm := pairing_mul_norm p₀ q₀ H
    rw [hp0q0, hq0p0] at hm; linarith
  have hP_norm : ∀ r : Fin a, ⟪b (P r), b (P r)⟫ = 2 * L := by
    intro ⟨r, hr⟩
    induction r with
    | zero => rw [show (⟨0, hr⟩ : Fin a) = ⟨0, ha_pos⟩ from rfl, hP0, hp0_norm]
    | succ m ihm =>
      have he1 := hP_single m hr
      have hne := (hP_adj m hr).1
      have hpeq : pairing (b (P ⟨m, by omega⟩)) (b (P ⟨m + 1, hr⟩)) = -1 ∧
          pairing (b (P ⟨m + 1, hr⟩)) (b (P ⟨m, by omega⟩)) = -1 := by
        rcases pairing_simple_cases H hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (unfold edgeWeight at he1; rw [h1, h2] at he1; try norm_num at he1)
        exact ⟨h1, h2⟩
      have hm := pairing_mul_norm (P ⟨m, by omega⟩) (P ⟨m + 1, hr⟩) H
      rw [hpeq.1, hpeq.2] at hm
      linarith [ihm (by omega)]
  have hQ_norm : ∀ s : Fin bl, ⟪b (Q s), b (Q s)⟫ = L := by
    intro ⟨s, hs⟩
    induction s with
    | zero => rw [show (⟨0, hs⟩ : Fin bl) = ⟨0, hbl_pos⟩ from rfl, hQ0]
    | succ m ihm =>
      have he1 := hQ_single m hs
      have hne := (hQ_adj m hs).1
      have hpeq : pairing (b (Q ⟨m, by omega⟩)) (b (Q ⟨m + 1, hs⟩)) = -1 ∧
          pairing (b (Q ⟨m + 1, hs⟩)) (b (Q ⟨m, by omega⟩)) = -1 := by
        rcases pairing_simple_cases H hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (unfold edgeWeight at he1; rw [h1, h2] at he1; try norm_num at he1)
        exact ⟨h1, h2⟩
      have hm := pairing_mul_norm (Q ⟨m, by omega⟩) (Q ⟨m + 1, hs⟩) H
      rw [hpeq.1, hpeq.2] at hm
      linarith [ihm (by omega)]
  -- q₀ is short-simple!
  have hq0_short : IsShortSimple R b q₀ := by
    refine isShortSimple_of_min_norm H fun k hk => ?_
    have hk_p : sameComp b p₀ k := Relation.ReflTransGen.head hadj₀ hk
    rcases hcomp_PQ k hk_p with ⟨r, rfl⟩ | ⟨s, rfl⟩
    · rw [hP_norm r]; linarith
    · rw [hQ_norm s]
  -- Since j is not short-simple, j = P r₀ for some r₀ : Fin a!
  have hj_in_P : ∃ r₀ : Fin a, j = P r₀ := by
    rcases hcomp_PQ j (sameComp_symm hjp₀) with ⟨r₀, hr₀⟩ | ⟨s₀, hs₀⟩
    · exact ⟨r₀, hr₀.symm⟩
    · exfalso
      apply hjs
      refine isShortSimple_of_min_norm H fun k hk => ?_
      have hk_p : sameComp b p₀ k := sameComp_trans (sameComp_symm hjp₀) hk
      rw [← hs₀, hQ_norm s₀]
      rcases hcomp_PQ k hk_p with ⟨r, rfl⟩ | ⟨s, rfl⟩
      · rw [hP_norm r]; linarith
      · rw [hQ_norm s]
  obtain ⟨r₀, hj_eq⟩ := hj_in_P
  -- Cauchy-Schwarz gives (a - 1) * (bl - 1) < 2.
  have hab_bound : (a - 1) * (bl - 1) < 2 := by
    let v := ∑ r : Fin a, ((a - r.val : ℕ) : ℝ) • uvec b (P r)
    let w := ∑ s : Fin bl, ((bl - s.val : ℕ) : ℝ) • uvec b (Q s)
    have hvv : ⟪v, v⟫ = (a : ℝ) * ((a : ℝ) + 1) / 2 :=
      weighted_chain_norm H P hP_adj_iff hP_single hP_inj
    have hww : ⟪w, w⟫ = (bl : ℝ) * ((bl : ℝ) + 1) / 2 :=
      weighted_chain_norm H Q hQ_adj_iff hQ_single hQ_inj
    have hvw : ⟪v, w⟫ = (a : ℝ) * (bl : ℝ) * (-Real.sqrt 2 / 2) := by
      rw [sum_inner]
      have h1' : ∑ r : Fin a, ⟪((a - r.val : ℕ) : ℝ) • uvec b (P r), w⟫ =
          ∑ r : Fin a, ((a - r.val : ℕ) : ℝ) * ∑ s : Fin bl, ((bl - s.val : ℕ) : ℝ) * ⟪uvec b (P r), uvec b (Q s)⟫ :=
        Finset.sum_congr rfl fun r _ => by
          rw [real_inner_smul_left, inner_sum]
          congr 1; exact Finset.sum_congr rfl fun s _ => real_inner_smul_right _ _ _
      rw [h1']
      rw [Finset.sum_eq_single (⟨0, ha_pos⟩ : Fin a)]
      · rw [Finset.sum_eq_single (⟨0, hbl_pos⟩ : Fin bl)]
        · simp only [Nat.sub_zero, hP0, hQ0]
          rw [inner_uvec_of_edgeWeight H hadj₀.1 (by norm_num) he2_pq]
          ring
        · intro s _ hs
          have hs0 : s.val ≠ 0 := fun e => hs (Fin.ext e)
          have hna : ¬ adj b (P ⟨0, ha_pos⟩) (Q s) := fun h => hs0 (hPQ_adj _ s h).2
          have hd0 : ⟪b (P ⟨0, ha_pos⟩), b (Q s)⟫ = 0 := by by_contra hd; exact hna ⟨hPQ_disj _ s, hd⟩
          unfold uvec; rw [real_inner_smul_left, real_inner_smul_right, hd0]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr
        have hr0 : r.val ≠ 0 := fun e => hr (Fin.ext e)
        have h0 : ∑ s : Fin bl, ((bl - s.val : ℕ) : ℝ) * ⟪uvec b (P r), uvec b (Q s)⟫ = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          have hna : ¬ adj b (P r) (Q s) := fun h => hr0 (hPQ_adj r s h).1
          have hd0 : ⟪b (P r), b (Q s)⟫ = 0 := by by_contra hd; exact hna ⟨hPQ_disj r s, hd⟩
          unfold uvec; rw [real_inner_smul_left, real_inner_smul_right, hd0]; ring
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hvw_lt : ⟪v, w⟫ ^ 2 < ⟪v, v⟫ * ⟪w, w⟫ := by
      have hww_pos : 0 < ⟪w, w⟫ := by rw [hww]; positivity
      let t := ⟪v, w⟫ / ⟪w, w⟫
      have hne : v - t • w ≠ 0 := by
        intro h0
        have hr0' : b.repr (v - t • w) p₀ = 0 := by rw [h0, map_zero]; rfl
        have hv_p0 : b.repr v p₀ = (a : ℝ) * (Real.sqrt ⟪b p₀, b p₀⟫)⁻¹ := by
          simp only [v, map_sum, map_smul, uvec, Finsupp.coe_finset_sum, Finsupp.coe_smul,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
            Finsupp.single_apply]
          rw [Finset.sum_eq_single (⟨0, ha_pos⟩ : Fin a)]
          · simp [hP0]
          · intro r _ hr
            have hne' : P r ≠ p₀ := fun e => hr (hP_inj (e.trans hP0.symm))
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        have hw_p0 : b.repr w p₀ = 0 := by
          simp only [w, map_sum, map_smul, uvec, Finsupp.coe_finset_sum, Finsupp.coe_smul,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
            Finsupp.single_apply]
          exact Finset.sum_eq_zero fun s _ => by simp [hQ_nep s]
        rw [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, hv_p0, hw_p0, mul_zero, sub_zero] at hr0'
        have ha_r : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hs_r : (Real.sqrt ⟪b p₀, b p₀⟫)⁻¹ ≠ 0 :=
          inv_ne_zero (Real.sqrt_pos.mpr (real_inner_self_pos.mpr (b_ne_zero H p₀))).ne'
        exact absurd (mul_eq_zero.mp hr0') (not_or.mpr ⟨ha_r, hs_r⟩)
      have hpos := real_inner_self_pos.mpr hne
      have hexp : ⟪v - t • w, v - t • w⟫ = ⟪v, v⟫ - ⟪v, w⟫ ^ 2 / ⟪w, w⟫ := by
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm w v, t]
        field_simp [hww_pos.ne']
        ring
      rw [hexp, sub_pos, div_lt_iff₀ hww_pos] at hpos
      exact hpos
    rw [hvv, hww, hvw] at hvw_lt
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have ha_r : (0 : ℝ) < a := Nat.cast_pos.mpr ha_pos
    have hbl_r : (0 : ℝ) < bl := Nat.cast_pos.mpr hbl_pos
    have hlt_real : 2 * (a : ℝ) * (bl : ℝ) < ((a : ℝ) + 1) * ((bl : ℝ) + 1) := by
      have h1 : ((a : ℝ) * (bl : ℝ) * (-Real.sqrt 2 / 2)) ^ 2 = (a : ℝ) ^ 2 * (bl : ℝ) ^ 2 / 2 := by
        have : (-Real.sqrt 2 / 2) ^ 2 = Real.sqrt 2 ^ 2 / 4 := by ring
        rw [mul_pow, this, hsq2]; ring
      rw [h1] at hvw_lt
      nlinarith
    have hlt_nat : 2 * a * bl < (a + 1) * (bl + 1) := by exact_mod_cast hlt_real
    zify [ha_pos, hbl_pos] at hlt_nat ⊢
    nlinarith
  -- Helper: outside the component (range P ∪ range Q), every simple root is orthogonal to P r and Q s.
  have hout_P : ∀ r : Fin a, ∀ t : Fin n, t ∉ Set.range P → t ∉ Set.range Q → ⟪b t, b (P r)⟫ = 0 := by
    intro r t htP htQ
    by_contra hd
    have hne : P r ≠ t := fun e => htP ⟨r, e⟩
    rcases hP_max r t ⟨hne, by rwa [real_inner_comm]⟩ with h1 | h2
    · exact htP h1
    · exact htQ ⟨⟨0, hbl_pos⟩, hQ0.trans h2.symm⟩
  have hout_Q : ∀ s : Fin bl, ∀ t : Fin n, t ∉ Set.range P → t ∉ Set.range Q → ⟪b t, b (Q s)⟫ = 0 := by
    intro s t htP htQ
    by_contra hd
    have hne : Q s ≠ t := fun e => htQ ⟨s, e⟩
    rcases hQ_max s t ⟨hne, by rwa [real_inner_comm]⟩ with h1 | h2
    · exact htQ h1
    · exact htP ⟨⟨0, ha_pos⟩, hP0.trans h2.symm⟩
  exact ⟨{
    p₀ := p₀, q₀ := q₀, hadj₀ := hadj₀, hp0q0 := hp0q0, hq0p0 := hq0p0,
    a := a, P := P, ha_pos := ha_pos, hP_inj := hP_inj, hP0 := hP0, hP_neq := hP_neq,
    hP_adj := hP_adj, hP_adj_iff := hP_adj_iff, hP_single := hP_single,
    bl := bl, Q := Q, hbl_pos := hbl_pos, hQ_inj := hQ_inj, hQ0 := hQ0, hQ_nep := hQ_nep,
    hQ_adj := hQ_adj, hQ_adj_iff := hQ_adj_iff, hQ_single := hQ_single,
    hPQ_disj := hPQ_disj, hPQ_adj := hPQ_adj, hp0_norm := hp0_norm, hP_norm := hP_norm,
    hQ_norm := hQ_norm, hq0_short := hq0_short, r₀ := r₀, hj_eq := hj_eq,
    hab_bound := hab_bound, hout_P := hout_P, hout_Q := hout_Q
  }⟩

lemma doubleComp_P_run_bound (H : RootData R b) {j : Fin n} (dc : DoubleComp H j)
    {I : Set (Fin n)} {u : E} (hu : u ∈ Submodule.span ℝ (b '' I))
    (hm : ∀ a ∈ R, a ∈ Submodule.span ℝ (b '' I) →
      (∀ i, 0 ≤ b.repr a i) → pairing u a = 0 ∨ pairing u a = 1)
    (start : ℕ) (hstart : start < dc.a)
    (hq_out : start = 0 → dc.q₀ ∉ I)
    (hprev_out : ∀ hprev : 0 < start, dc.P ⟨start - 1, by omega⟩ ∉ I) :
    b.repr u (dc.P ⟨start, hstart⟩) ≤
      ((dc.a - start : ℕ) : ℝ) / (((dc.a - start : ℕ) : ℝ) + 1) := by
  classical
  rcases dc with ⟨p₀, q₀, hadj₀, hp0q0, hq0p0, a, P, ha_pos, hP_inj, hP0, hP_neq, hP_adj,
    hP_adj_iff, hP_single, bl, Q, hbl_pos, hQ_inj, hQ0, hQ_nep, hQ_adj, hQ_adj_iff, hQ_single,
    hPQ_disj, hPQ_adj, hp0_norm, hP_norm, hQ_norm, hq0_short, r₀, hj_eq, hab_bound, hout_P, hout_Q⟩
  dsimp only at *
  change start < a at hstart
  change start = 0 → q₀ ∉ I at hq_out
  let L := ⟪b q₀, b q₀⟫
  have hL_pos : 0 < L := real_inner_self_pos.mpr (b_ne_zero H q₀)

  have hP_chain_bound : ∀ (start len : ℕ) (hlen : 0 < len) (hlim : start + len ≤ a),
      (∀ t : Fin len, P ⟨start + t.val, by omega⟩ ∈ I) →
      (start = 0 → q₀ ∉ I) →
      (∀ (hprev : 0 < start), P ⟨start - 1, by omega⟩ ∉ I) →
      (∀ (hnext : start + len < a), P ⟨start + len, hnext⟩ ∉ I) →
      b.repr u (P ⟨start, by omega⟩) ≤ (len : ℝ) / ((len : ℝ) + 1) := by
    intro start len hlen hlim hin hq_out hprev_out hnext_out
    let v : Fin len → Fin n := fun t => P ⟨start + t.val, by omega⟩
    have hvinj : Function.Injective v := fun x y hxy =>
      Fin.ext (by have := congrArg Fin.val (hP_inj hxy); dsimp at this; omega)
    have hv_eq := chain_minuscule_bound H hu hm hlen v hvinj hin
      (fun i => by rw [hP_norm, hP_norm])
      (fun i j => by rw [hP_adj_iff]; dsimp; omega)
      (fun i t htI ht_not => by
        by_cases htP : t ∈ Set.range P
        · obtain ⟨r, rfl⟩ := htP
          by_contra hd
          have hne : P ⟨start + i.val, by omega⟩ ≠ P r := fun e => ht_not ⟨i, e⟩
          have ha := (hP_adj_iff ⟨start + i.val, by omega⟩ r).mp ⟨hne, by rwa [real_inner_comm]⟩
          rcases ha with h1 | h2
          · by_cases hlt : start + i.val + 1 < start + len
            · exact ht_not ⟨⟨i.val + 1, by omega⟩, congrArg P (Fin.ext (by dsimp at h1 ⊢; omega))⟩
            · dsimp at h1
              have hr_eq : r = ⟨start + len, by omega⟩ := Fin.ext (by dsimp; omega)
              exact hnext_out (by omega) (hr_eq ▸ htI)
          · by_cases hgt : start ≤ r.val
            · dsimp at h2; exact ht_not ⟨⟨r.val - start, by omega⟩, congrArg P (Fin.ext (by dsimp; omega))⟩
            · dsimp at h2
              have hr_eq : r = ⟨start - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              exact hprev_out (by omega) (hr_eq ▸ htI)
        · by_cases htQ : t ∈ Set.range Q
          · obtain ⟨s, rfl⟩ := htQ
            by_contra hd
            have ha := hPQ_adj ⟨start + i.val, by omega⟩ s ⟨hPQ_disj _ _, by rwa [real_inner_comm]⟩
            have hst0 : start = 0 := by dsimp at ha; omega
            have hs0 : s = ⟨0, hbl_pos⟩ := Fin.ext ha.2
            rw [hs0, hQ0] at htI
            exact hq_out hst0 htI
          · exact hout_P _ t htP htQ)
    simpa [v] using hv_eq

  have hP_run_bound : ∀ (start : ℕ) (hstart : start < a),
      (start = 0 → q₀ ∉ I) → (∀ hprev : 0 < start, P ⟨start - 1, by omega⟩ ∉ I) →
      b.repr u (P ⟨start, hstart⟩) ≤ ((a - start : ℕ) : ℝ) / (((a - start : ℕ) : ℝ) + 1) := by
    intro start hstart hq_out hprev_out
    by_cases hsI : P ⟨start, hstart⟩ ∈ I
    · have hex_stop : ∃ (len : ℕ) (_ : 0 < len) (hlen_le : start + len ≤ a),
          (∀ t : Fin len, P ⟨start + t.val, by omega⟩ ∈ I) ∧
          (∀ hnext : start + len < a, P ⟨start + len, hnext⟩ ∉ I) := by
        have hex_out : ∃ k : ℕ, start + k = a ∨ ∃ hk : start + k < a, P ⟨start + k, hk⟩ ∉ I :=
          ⟨a - start, Or.inl (by omega)⟩
        let len := Nat.find hex_out
        have hlen_spec := Nat.find_spec hex_out
        have hlen_pos : 0 < len := by
          by_contra h0
          have h0' : Nat.find hex_out = 0 := by dsimp [len] at h0; omega
          rw [h0', Nat.add_zero] at hlen_spec
          rcases hlen_spec with h | ⟨_, h⟩
          · omega
          · exact h hsI
        have hlen_le : start + len ≤ a := by
          rcases hlen_spec with h | ⟨hk, _⟩ <;> omega
        refine ⟨len, hlen_pos, hlen_le, fun t => ?_, fun hnext => ?_⟩
        · by_contra hnot
          have htlt : t.val < len := t.isLt
          have hst_lt : start + t.val < _ := Nat.lt_of_lt_of_le (Nat.add_lt_add_left htlt start) hlen_le
          exact Nat.find_min hex_out htlt (Or.inr ⟨hst_lt, hnot⟩)
        · rcases hlen_spec with h | ⟨_, h⟩
          · omega
          · exact h
      obtain ⟨len, hlen_pos, hlen_le, hin, hnext⟩ := hex_stop
      have hb1 := hP_chain_bound start len hlen_pos hlen_le hin hq_out hprev_out hnext
      have hmono : (len : ℝ) / ((len : ℝ) + 1) ≤ ((a - start : ℕ) : ℝ) / (((a - start : ℕ) : ℝ) + 1) := by
        have hle_n : (len : ℝ) ≤ ((a - start : ℕ) : ℝ) := by exact_mod_cast (show len ≤ a - start by omega)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact hb1.trans hmono
    · have h0 : b.repr u (P ⟨start, hstart⟩) = 0 := (mem_span_set_iff (b := b) I u).mp hu _ hsI
      rw [h0]; positivity
  exact hP_run_bound start hstart hq_out hprev_out

lemma doubleComp_Q_run_bound (H : RootData R b) {j : Fin n} (dc : DoubleComp H j)
    {I : Set (Fin n)} {u : E} (hu : u ∈ Submodule.span ℝ (b '' I))
    (hm : ∀ a ∈ R, a ∈ Submodule.span ℝ (b '' I) →
      (∀ i, 0 ≤ b.repr a i) → pairing u a = 0 ∨ pairing u a = 1)
    (start : ℕ) (hstart : start < dc.bl)
    (hp_out : start = 0 → dc.p₀ ∉ I)
    (hprev_out : ∀ hprev : 0 < start, dc.Q ⟨start - 1, by omega⟩ ∉ I) :
    b.repr u (dc.Q ⟨start, hstart⟩) ≤
      ((dc.bl - start : ℕ) : ℝ) / (((dc.bl - start : ℕ) : ℝ) + 1) := by
  classical
  rcases dc with ⟨p₀, q₀, hadj₀, hp0q0, hq0p0, a, P, ha_pos, hP_inj, hP0, hP_neq, hP_adj,
    hP_adj_iff, hP_single, bl, Q, hbl_pos, hQ_inj, hQ0, hQ_nep, hQ_adj, hQ_adj_iff, hQ_single,
    hPQ_disj, hPQ_adj, hp0_norm, hP_norm, hQ_norm, hq0_short, r₀, hj_eq, hab_bound, hout_P, hout_Q⟩
  dsimp only at *
  change start < bl at hstart
  change start = 0 → p₀ ∉ I at hp_out
  let L := ⟪b q₀, b q₀⟫
  have hL_pos : 0 < L := real_inner_self_pos.mpr (b_ne_zero H q₀)

  have hQ_chain_bound : ∀ (start len : ℕ) (hlen : 0 < len) (hlim : start + len ≤ bl),
      (∀ t : Fin len, Q ⟨start + t.val, by omega⟩ ∈ I) →
      (start = 0 → p₀ ∉ I) →
      (∀ (hprev : 0 < start), Q ⟨start - 1, by omega⟩ ∉ I) →
      (∀ (hnext : start + len < bl), Q ⟨start + len, hnext⟩ ∉ I) →
      b.repr u (Q ⟨start, by omega⟩) ≤ (len : ℝ) / ((len : ℝ) + 1) := by
    intro start len hlen hlim hin hp_out hprev_out hnext_out
    let v : Fin len → Fin n := fun t => Q ⟨start + t.val, by omega⟩
    have hvinj : Function.Injective v := fun x y hxy =>
      Fin.ext (by have := congrArg Fin.val (hQ_inj hxy); dsimp at this; omega)
    have hv_eq := chain_minuscule_bound H hu hm hlen v hvinj hin
      (fun i => by rw [hQ_norm, hQ_norm])
      (fun i j => by rw [hQ_adj_iff]; dsimp; omega)
      (fun i t htI ht_not => by
        by_cases htQ : t ∈ Set.range Q
        · obtain ⟨s, rfl⟩ := htQ
          by_contra hd
          have hne : Q ⟨start + i.val, by omega⟩ ≠ Q s := fun e => ht_not ⟨i, e⟩
          have ha := (hQ_adj_iff ⟨start + i.val, by omega⟩ s).mp ⟨hne, by rwa [real_inner_comm]⟩
          rcases ha with h1 | h2
          · by_cases hlt : start + i.val + 1 < start + len
            · exact ht_not ⟨⟨i.val + 1, by omega⟩, congrArg Q (Fin.ext (by dsimp at h1 ⊢; omega))⟩
            · dsimp at h1
              have hs_eq : s = ⟨start + len, by omega⟩ := Fin.ext (by dsimp; omega)
              exact hnext_out (by omega) (hs_eq ▸ htI)
          · by_cases hgt : start ≤ s.val
            · dsimp at h2; exact ht_not ⟨⟨s.val - start, by omega⟩, congrArg Q (Fin.ext (by dsimp; omega))⟩
            · dsimp at h2
              have hs_eq : s = ⟨start - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              exact hprev_out (by omega) (hs_eq ▸ htI)
        · by_cases htP : t ∈ Set.range P
          · obtain ⟨r, rfl⟩ := htP
            by_contra hd
            have ha := hPQ_adj r ⟨start + i.val, by omega⟩ ⟨hPQ_disj _ _, hd⟩
            have hst0 : start = 0 := by dsimp at ha; omega
            have hr0 : r = ⟨0, ha_pos⟩ := Fin.ext ha.1
            rw [hr0, hP0] at htI
            exact hp_out hst0 htI
          · exact hout_Q _ t htP htQ)
    simpa [v] using hv_eq

  have hQ_run_bound : ∀ (start : ℕ) (hstart : start < bl),
      (start = 0 → p₀ ∉ I) → (∀ hprev : 0 < start, Q ⟨start - 1, by omega⟩ ∉ I) →
      b.repr u (Q ⟨start, hstart⟩) ≤ ((bl - start : ℕ) : ℝ) / (((bl - start : ℕ) : ℝ) + 1) := by
    intro start hstart hp_out hprev_out
    by_cases hsI : Q ⟨start, hstart⟩ ∈ I
    · have hex_stop : ∃ (len : ℕ) (_ : 0 < len) (hlen_le : start + len ≤ bl),
          (∀ t : Fin len, Q ⟨start + t.val, by omega⟩ ∈ I) ∧
          (∀ hnext : start + len < bl, Q ⟨start + len, hnext⟩ ∉ I) := by
        have hex_out : ∃ k : ℕ, start + k = bl ∨ ∃ hk : start + k < bl, Q ⟨start + k, hk⟩ ∉ I :=
          ⟨bl - start, Or.inl (by omega)⟩
        let len := Nat.find hex_out
        have hlen_spec := Nat.find_spec hex_out
        have hlen_pos : 0 < len := by
          by_contra h0
          have h0' : Nat.find hex_out = 0 := by dsimp [len] at h0; omega
          rw [h0', Nat.add_zero] at hlen_spec
          rcases hlen_spec with h | ⟨_, h⟩
          · omega
          · exact h hsI
        have hlen_le : start + len ≤ bl := by
          rcases hlen_spec with h | ⟨hk, _⟩ <;> omega
        refine ⟨len, hlen_pos, hlen_le, fun t => ?_, fun hnext => ?_⟩
        · by_contra hnot
          have htlt : t.val < len := t.isLt
          have hst_lt : start + t.val < _ := Nat.lt_of_lt_of_le (Nat.add_lt_add_left htlt start) hlen_le
          exact Nat.find_min hex_out htlt (Or.inr ⟨hst_lt, hnot⟩)
        · rcases hlen_spec with h | ⟨_, h⟩
          · omega
          · exact h
      obtain ⟨len, hlen_pos, hlen_le, hin, hnext⟩ := hex_stop
      have hb1 := hQ_chain_bound start len hlen_pos hlen_le hin hp_out hprev_out hnext
      have hmono : (len : ℝ) / ((len : ℝ) + 1) ≤ ((bl - start : ℕ) : ℝ) / (((bl - start : ℕ) : ℝ) + 1) := by
        have hle_n : (len : ℝ) ≤ ((bl - start : ℕ) : ℝ) := by exact_mod_cast (show len ≤ bl - start by omega)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact hb1.trans hmono
    · have h0 : b.repr u (Q ⟨start, hstart⟩) = 0 := (mem_span_set_iff (b := b) I u).mp hu _ hsI
      rw [h0]; positivity
  exact hQ_run_bound start hstart hp_out hprev_out

lemma doubleComp_neg_pair_P (H : RootData R b) {j : Fin n} (dc : DoubleComp H j)
    {I : Set (Fin n)} {u : E} (hjI : j ∉ I) (hu : u ∈ Submodule.span ℝ (b '' I)) :
    -pairing u (b (dc.P dc.r₀)) =
      (if h1 : dc.r₀.val + 1 < dc.a then b.repr u (dc.P ⟨dc.r₀.val + 1, h1⟩) else 0) +
      (if h2 : 0 < dc.r₀.val then b.repr u (dc.P ⟨dc.r₀.val - 1, by omega⟩) else b.repr u dc.q₀) := by
  classical
  rcases dc with ⟨p₀, q₀, hadj₀, hp0q0, hq0p0, a, P, ha_pos, hP_inj, hP0, hP_neq, hP_adj,
    hP_adj_iff, hP_single, bl, Q, hbl_pos, hQ_inj, hQ0, hQ_nep, hQ_adj, hQ_adj_iff, hQ_single,
    hPQ_disj, hPQ_adj, hp0_norm, hP_norm, hQ_norm, hq0_short, r₀, hj_eq, hab_bound, hout_P, hout_Q⟩
  dsimp only at *
  let L := ⟪b q₀, b q₀⟫
  have hL_pos : 0 < L := real_inner_self_pos.mpr (b_ne_zero H q₀)

  have hneg_pair_P : -pairing u (b (P r₀)) =
      (if h1 : r₀.val + 1 < a then b.repr u (P ⟨r₀.val + 1, h1⟩) else 0) +
      (if h2 : 0 < r₀.val then b.repr u (P ⟨r₀.val - 1, by omega⟩) else b.repr u q₀) := by
    have hjI' : P r₀ ∉ I := hj_eq ▸ hjI
    have hpair_eq : pairing u (b (P r₀)) =
        ∑ t : Fin n, b.repr u t * pairing (b t) (b (P r₀)) := by
      unfold pairing
      conv_lhs => rw [← b.sum_repr u]
      rw [sum_inner, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [real_inner_smul_left]; ring
    rw [hpair_eq]
    have hterm_zero : ∀ t : Fin n,
        (∀ h1 : r₀.val + 1 < a, t ≠ P ⟨r₀.val + 1, h1⟩) →
        (∀ h2 : 0 < r₀.val, t ≠ P ⟨r₀.val - 1, by omega⟩) →
        (r₀.val = 0 → t ≠ q₀) →
        b.repr u t * pairing (b t) (b (P r₀)) = 0 := by
      intro t ht1 ht2 htq
      by_cases hteq : t = P r₀
      · subst hteq
        rw [(mem_span_set_iff (b := b) I u).mp hu _ hjI', zero_mul]
      · have hdot0 : ⟪b t, b (P r₀)⟫ = 0 := by
          by_cases htP : t ∈ Set.range P
          · obtain ⟨r, rfl⟩ := htP
            by_contra hd
            rcases (hP_adj_iff r r₀).mp ⟨hteq, hd⟩ with h1 | h2
            · exact ht2 (by omega) (congrArg P (Fin.ext (show r.val = r₀.val - 1 by omega)))
            · exact ht1 (by omega) (congrArg P (Fin.ext (show r.val = r₀.val + 1 by omega)))
          · by_cases htQ : t ∈ Set.range Q
            · obtain ⟨s, rfl⟩ := htQ
              by_contra hd
              have ha := hPQ_adj r₀ s ⟨hPQ_disj _ _, by rwa [real_inner_comm]⟩
              have hs0 : s = ⟨0, hbl_pos⟩ := Fin.ext ha.2
              exact htq ha.1 (by rw [hs0, hQ0])
            · exact hout_P r₀ t htP htQ
        unfold pairing; rw [hdot0]; ring
    have hpair_P_adj : ∀ r : Fin a, r.val + 1 = r₀.val ∨ r₀.val + 1 = r.val →
        pairing (b (P r)) (b (P r₀)) = -1 := by
      intro r hrr
      have hne : P r ≠ P r₀ := fun e => by have := congrArg Fin.val (hP_inj e); omega
      have ha : adj b (P r) (P r₀) := (hP_adj_iff r r₀).mpr hrr
      have hmn := pairing_mul_norm (P r) (P r₀) H
      rw [hP_norm r, hP_norm r₀] at hmn
      have heq : pairing (b (P r)) (b (P r₀)) = pairing (b (P r₀)) (b (P r)) :=
        mul_right_cancel₀ (by linarith) hmn
      rcases pairing_simple_cases H hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; exact ha.2 (by unfold pairing at h1; linarith [(div_eq_zero_iff.mp h1).resolve_right (by rw [hP_norm r₀]; linarith)])
      · exact h1
      · linarith
      · linarith
      · linarith
      · linarith
    split_ifs with h1 h2 h2
    · let x1 := P ⟨r₀.val + 1, h1⟩
      let x2 := P ⟨r₀.val - 1, by omega⟩
      have hx12 : x1 ≠ x2 := fun e => by have := congrArg Fin.val (hP_inj e); dsimp at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x1)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hx12.symm, Finset.mem_univ x2⟩)]
      have hrest : ∑ t ∈ (Finset.univ.erase x1).erase x2, b.repr u t * pairing (b t) (b (P r₀)) = 0 :=
        Finset.sum_eq_zero fun t ht => hterm_zero t
          (fun _ => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1)
          (fun _ => (Finset.mem_erase.mp ht).1)
          (fun h0 => by omega)
      rw [hrest, add_zero, hpair_P_adj ⟨r₀.val + 1, h1⟩ (Or.inr rfl),
        hpair_P_adj ⟨r₀.val - 1, by omega⟩ (Or.inl (by dsimp; omega))]
      ring
    · let x1 := P ⟨r₀.val + 1, h1⟩
      have hr00 : r₀ = ⟨0, ha_pos⟩ := Fin.ext (show r₀.val = 0 by omega)
      have hx1q : x1 ≠ q₀ := hP_neq _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x1)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hx1q.symm, Finset.mem_univ q₀⟩)]
      have hrest : ∑ t ∈ (Finset.univ.erase x1).erase q₀, b.repr u t * pairing (b t) (b (P r₀)) = 0 :=
        Finset.sum_eq_zero fun t ht => hterm_zero t
          (fun _ => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1)
          (fun h => by omega)
          (fun _ => (Finset.mem_erase.mp ht).1)
      rw [hrest, add_zero, hpair_P_adj ⟨r₀.val + 1, h1⟩ (Or.inr rfl)]
      have hqp : pairing (b q₀) (b (P r₀)) = -1 := by rw [hr00, hP0]; exact hq0p0
      rw [hqp]; ring
    · let x2 := P ⟨r₀.val - 1, by omega⟩
      rw [Finset.sum_eq_single x2]
      · rw [hpair_P_adj ⟨r₀.val - 1, by omega⟩ (Or.inl (by dsimp; omega))]; ring
      · intro t _ htx2
        exact hterm_zero t (fun h => absurd h h1) (fun _ => htx2) (fun h => by omega)
      · intro h; exact absurd (Finset.mem_univ x2) h
    · have hr00 : r₀ = ⟨0, ha_pos⟩ := Fin.ext (by omega)
      rw [Finset.sum_eq_single q₀]
      · have hqp : pairing (b q₀) (b (P r₀)) = -1 := by rw [hr00, hP0]; exact hq0p0
        rw [hqp]; ring
      · intro t _ htq
        exact hterm_zero t (fun h => absurd h h1) (fun h => absurd h h2) (fun _ => htq)
      · intro h; exact absurd (Finset.mem_univ q₀) h
  exact hneg_pair_P

lemma doubleComp_case_Cm [FiniteDimensional ℝ E] (H : RootData R b) {j : Fin n} (dc : DoubleComp H j)
    {I : Set (Fin n)} {u : E} (hjI : j ∉ I) (hu : u ∈ Submodule.span ℝ (b '' I))
    (hm : ∀ a ∈ R, a ∈ Submodule.span ℝ (b '' I) →
      (∀ i, 0 ≤ b.repr a i) → pairing u a = 0 ∨ pairing u a = 1)
    (ha1 : dc.a = 1) :
    ∃ k : Fin n, IsShortSimple R b k ∧ -pairing u (b j) ≤ nodeConstant b k := by
  classical
  have hneg_pair_P := doubleComp_neg_pair_P H dc hjI hu
  have hQ_run_bound := doubleComp_Q_run_bound H dc hu hm
  rcases dc with ⟨p₀, q₀, hadj₀, hp0q0, hq0p0, a, P, ha_pos, hP_inj, hP0, hP_neq, hP_adj,
    hP_adj_iff, hP_single, bl, Q, hbl_pos, hQ_inj, hQ0, hQ_nep, hQ_adj, hQ_adj_iff, hQ_single,
    hPQ_disj, hPQ_adj, hp0_norm, hP_norm, hQ_norm, hq0_short, r₀, hj_eq, hab_bound, hout_P, hout_Q⟩
  dsimp only at *
  change a = 1 at ha1
  let L := ⟪b q₀, b q₀⟫
  have hL_pos : 0 < L := real_inner_self_pos.mpr (b_ne_zero H q₀)

  refine ⟨q₀, hq0_short, ?_⟩
  have hnc_ge : (1 : ℝ) ≤ nodeConstant b q₀ := by
    have hge := nodeConstant_ge_of_mem H q₀ (Submodule.subset_span ⟨p₀, hadj₀.1, rfl⟩) (b_ne_zero H p₀)
    have hdot : ⟪b p₀, b q₀⟫ = -L := by
      unfold pairing at hp0q0
      have := (div_eq_iff hL_pos.ne').mp hp0q0; linarith
    have heval : 2 * ⟪b p₀, b q₀⟫ ^ 2 / (⟪b p₀, b p₀⟫ * ⟪b q₀, b q₀⟫) = 1 := by
      rw [hdot, hp0_norm]; change 2 * (-L) ^ 2 / (2 * L * L) = 1
      field_simp [hL_pos.ne']; try ring
    linarith
  have hr00 : r₀.val = 0 := by omega
  rw [hj_eq, hneg_pair_P]
  rw [dif_neg (by omega), dif_neg (by omega), zero_add]
  have hp0_notI : p₀ ∉ I := by
    have : P r₀ = p₀ := by rw [show r₀ = ⟨0, ha_pos⟩ from Fin.ext hr00, hP0]
    rw [← this, ← hj_eq]; exact hjI
  have hbq := hQ_run_bound 0 hbl_pos (fun _ => hp0_notI) (fun h => by omega)
  rw [hQ0] at hbq
  have hlt1 : ((bl - 0 : ℕ) : ℝ) / (((bl - 0 : ℕ) : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  linarith

lemma doubleComp_case_F4 [FiniteDimensional ℝ E] (H : RootData R b) {j : Fin n} (dc : DoubleComp H j)
    {I : Set (Fin n)} {u : E} (hjI : j ∉ I) (hu : u ∈ Submodule.span ℝ (b '' I))
    (hm : ∀ a ∈ R, a ∈ Submodule.span ℝ (b '' I) →
      (∀ i, 0 ≤ b.repr a i) → pairing u a = 0 ∨ pairing u a = 1)
    (ha2 : dc.a = 2) (hbl2 : dc.bl = 2) :
    ∃ k : Fin n, IsShortSimple R b k ∧ -pairing u (b j) ≤ nodeConstant b k := by
  classical
  have hneg_pair_P := doubleComp_neg_pair_P H dc hjI hu
  have hP_run_bound := doubleComp_P_run_bound H dc hu hm
  have hQ_run_bound := doubleComp_Q_run_bound H dc hu hm
  rcases dc with ⟨p₀, q₀, hadj₀, hp0q0, hq0p0, a, P, ha_pos, hP_inj, hP0, hP_neq, hP_adj,
    hP_adj_iff, hP_single, bl, Q, hbl_pos, hQ_inj, hQ0, hQ_nep, hQ_adj, hQ_adj_iff, hQ_single,
    hPQ_disj, hPQ_adj, hp0_norm, hP_norm, hQ_norm, hq0_short, r₀, hj_eq, hab_bound, hout_P, hout_Q⟩
  dsimp only at *
  change a = 2 at ha2; change bl = 2 at hbl2
  let L := ⟪b q₀, b q₀⟫
  have hL_pos : 0 < L := real_inner_self_pos.mpr (b_ne_zero H q₀)

  refine ⟨q₀, hq0_short, ?_⟩
  have hnc_ge : (11 : ℝ) / 6 ≤ nodeConstant b q₀ := by
    let p1 := P ⟨1, by omega⟩
    let q1 := Q ⟨1, by omega⟩
    let w : E := (1 / 3 : ℝ) • b p1 + (2 / 3 : ℝ) • b p₀ + (1 / 2 : ℝ) • b q1
    have hwU : w ∈ Submodule.span ℝ (b '' {i : Fin n | i ≠ q₀}) := by
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p1, hP_neq _, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p₀, hadj₀.1, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q1, fun e => by
          have := hQ_inj (e.trans hQ0.symm); simp at this, rfl⟩)
    have h_p1p1 : ⟪b p1, b p1⟫ = 2 * L := hP_norm ⟨1, by omega⟩
    have h_q1q1 : ⟪b q1, b q1⟫ = L := hQ_norm ⟨1, by omega⟩
    have h_p0q0 : ⟪b p₀, b q₀⟫ = -L := by
      unfold pairing at hp0q0; linarith [(div_eq_iff hL_pos.ne').mp hp0q0]
    have h_p1q0 : ⟪b p1, b q₀⟫ = 0 := by
      by_contra hd
      have ha := hPQ_adj ⟨1, by omega⟩ ⟨0, hbl_pos⟩ ⟨hPQ_disj _ _, by rw [hQ0]; exact hd⟩
      simp at ha
    have h_p1q1 : ⟪b p1, b q1⟫ = 0 := by
      by_contra hd
      have ha := hPQ_adj ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨hPQ_disj _ _, hd⟩
      simp at ha
    have h_p0q1 : ⟪b p₀, b q1⟫ = 0 := by
      by_contra hd
      have ha := hPQ_adj ⟨0, ha_pos⟩ ⟨1, by omega⟩ ⟨hPQ_disj _ _, by rw [hP0]; exact hd⟩
      simp at ha
    have h_p1p0 : ⟪b p1, b p₀⟫ = -L := by
      have he := hP_single 0 (by omega)
      have hne : P ⟨0, by omega⟩ ≠ P ⟨1, by omega⟩ := (hP_adj 0 (by omega)).1
      have hpair : pairing (b p₀) (b p1) = -1 := by
        rcases pairing_simple_cases H hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (unfold edgeWeight at he; rw [h1, h2] at he; try norm_num at he)
        rw [← hP0]; exact h1
      unfold pairing at hpair
      have := (div_eq_iff (by rw [h_p1p1]; linarith : ⟪b p1, b p1⟫ ≠ 0)).mp hpair
      rw [h_p1p1, real_inner_comm (b p1) (b p₀)] at this; linarith
    have h_q1q0 : ⟪b q1, b q₀⟫ = -L / 2 := by
      have he := hQ_single 0 (by omega)
      have hne : Q ⟨0, by omega⟩ ≠ Q ⟨1, by omega⟩ := (hQ_adj 0 (by omega)).1
      have hpair : pairing (b q₀) (b q1) = -1 := by
        rcases pairing_simple_cases H hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (unfold edgeWeight at he; rw [h1, h2] at he; try norm_num at he)
        rw [← hQ0]; exact h1
      unfold pairing at hpair
      have := (div_eq_iff (by rw [h_q1q1]; linarith : ⟪b q1, b q1⟫ ≠ 0)).mp hpair
      rw [h_q1q1, real_inner_comm (b q1) (b q₀)] at this; linarith
    have h_wq0 : ⟪w, b q₀⟫ = -11 / 12 * L := by
      simp only [w, inner_add_left, real_inner_smul_left, h_p1q0, h_p0q0, h_q1q0]
      ring
    have h_ww : ⟪w, w⟫ = 11 / 12 * L := by
      simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h_p1p1, hp0_norm, h_q1q1, h_p1p0, h_p1q1, h_p0q1,
        real_inner_comm (b p1) (b p₀), real_inner_comm (b p1) (b q1),
        real_inner_comm (b p₀) (b q1)]
      ring
    have hw0 : w ≠ 0 := fun h => by rw [h, inner_zero_left] at h_ww; linarith
    have hge := nodeConstant_ge_of_mem H q₀ hwU hw0
    have heval : 2 * ⟪w, b q₀⟫ ^ 2 / (⟪w, w⟫ * ⟪b q₀, b q₀⟫) = 11 / 6 := by
      rw [h_wq0, h_ww]; change 2 * (-11 / 12 * L) ^ 2 / (11 / 12 * L * L) = 11 / 6
      field_simp [hL_pos.ne']; try ring
    linarith
  -- Check the two long nodes r₀ = 0 (p₀) and r₀ = 1 (p₁).
  by_cases hr00 : r₀.val = 0
  · rw [hj_eq, hneg_pair_P]
    have h1' : r₀.val + 1 < a := by omega
    have h2' : ¬ (0 < r₀.val) := by omega
    rw [dif_pos h1', dif_neg h2']
    have hp0_notI : p₀ ∉ I := by
      have : P r₀ = p₀ := by rw [show r₀ = ⟨0, ha_pos⟩ from Fin.ext hr00, hP0]
      rw [← this, ← hj_eq]; exact hjI
    have hbP1 := hP_run_bound 1 (by omega) (fun h => by omega) (fun _ => by
      change P ⟨0, ha_pos⟩ ∉ I; rwa [hP0])
    have hbQ0 := hQ_run_bound 0 hbl_pos (fun _ => hp0_notI) (fun h => by omega)
    rw [hQ0] at hbQ0
    have h1 : ((a - 1 : ℕ) : ℝ) / (((a - 1 : ℕ) : ℝ) + 1) = 1 / 2 := by rw [ha2]; norm_num
    have h2 : ((bl - 0 : ℕ) : ℝ) / (((bl - 0 : ℕ) : ℝ) + 1) = 2 / 3 := by rw [hbl2]; norm_num
    have e1 : P ⟨r₀.val + 1, h1'⟩ = P ⟨1, by omega⟩ := congrArg P (Fin.ext (by dsimp; omega))
    rw [e1]; linarith
  · -- r₀ = 1 (p₁): bound via nodeConstant b p₁ = 3 / 2 ≤ 11 / 6, or directly via ω_{p1}!
    -- Even simpler: compute nodeConstant b (P r₀) ≤ 3 / 2 directly from fundWeight!
    have hr01 : r₀ = ⟨1, by omega⟩ := Fin.ext (show r₀.val = 1 by omega)
    have hle_nc := neg_pairing_le_nodeConstant H hjI hu hm
    -- Show ⟪fundWeight b j, fundWeight b j⟫ ≤ 2 * L (in fact = 2 * L), giving nodeConstant b j = 3 / 2!
    -- Actually construct ω_j explicitly: ω_j = 2*b p₁ + 3*b p₀ + 4*b q₀ + 2*b q₁!
    -- Wait: we only need ⟪fundWeight b j, fundWeight b j⟫ = 2 * L!
    let p1 := P ⟨1, by omega⟩
    let q1 := Q ⟨1, by omega⟩
    have hjp1 : j = p1 := by rw [hj_eq, hr01]
    have h_p1p1 : ⟪b p1, b p1⟫ = 2 * L := hP_norm ⟨1, by omega⟩
    have h_q1q1 : ⟪b q1, b q1⟫ = L := hQ_norm ⟨1, by omega⟩
    have h_p0q0 : ⟪b p₀, b q₀⟫ = -L := by
      unfold pairing at hp0q0; linarith [(div_eq_iff hL_pos.ne').mp hp0q0]
    have h_p1q0 : ⟪b p1, b q₀⟫ = 0 := by
      by_contra hd
      have ha := hPQ_adj ⟨1, by omega⟩ ⟨0, hbl_pos⟩ ⟨hPQ_disj _ _, by rw [hQ0]; exact hd⟩
      simp at ha
    have h_p1q1 : ⟪b p1, b q1⟫ = 0 := by
      by_contra hd
      have ha := hPQ_adj ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨hPQ_disj _ _, hd⟩
      simp at ha
    have h_p0q1 : ⟪b p₀, b q1⟫ = 0 := by
      by_contra hd
      have ha := hPQ_adj ⟨0, ha_pos⟩ ⟨1, by omega⟩ ⟨hPQ_disj _ _, by rw [hP0]; exact hd⟩
      simp at ha
    have h_p1p0 : ⟪b p1, b p₀⟫ = -L := by
      have he := hP_single 0 (by omega)
      have hne : P ⟨0, by omega⟩ ≠ P ⟨1, by omega⟩ := (hP_adj 0 (by omega)).1
      have hpair : pairing (b p₀) (b p1) = -1 := by
        rcases pairing_simple_cases H hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (unfold edgeWeight at he; rw [h1, h2] at he; try norm_num at he)
        rw [← hP0]; exact h1
      unfold pairing at hpair
      have := (div_eq_iff (by rw [h_p1p1]; linarith : ⟪b p1, b p1⟫ ≠ 0)).mp hpair
      rw [h_p1p1, real_inner_comm (b p1) (b p₀)] at this; linarith
    have h_q1q0 : ⟪b q1, b q₀⟫ = -L / 2 := by
      have he := hQ_single 0 (by omega)
      have hne : Q ⟨0, by omega⟩ ≠ Q ⟨1, by omega⟩ := (hQ_adj 0 (by omega)).1
      have hpair : pairing (b q₀) (b q1) = -1 := by
        rcases pairing_simple_cases H hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (unfold edgeWeight at he; rw [h1, h2] at he; try norm_num at he)
        rw [← hQ0]; exact h1
      unfold pairing at hpair
      have := (div_eq_iff (by rw [h_q1q1]; linarith : ⟪b q1, b q1⟫ ≠ 0)).mp hpair
      rw [h_q1q1, real_inner_comm (b q1) (b q₀)] at this; linarith
    let ω1 : E := (2 : ℝ) • b p1 + (3 : ℝ) • b p₀ + (4 : ℝ) • b q₀ + (2 : ℝ) • b q1
    have hω1_eq : fundWeight b p1 = ω1 := by
      have hz : ∀ t : Fin n, ⟪fundWeight b p1 - ω1, b t⟫ = 0 := by
        intro t
        rw [inner_sub_left, inner_fundWeight]
        by_cases ht1 : t = p1
        · rw [ht1]
          simp only [ω1, inner_add_left, real_inner_smul_left, if_true, h_p1p1, h_p1p0,
            h_p1q0, h_p1q1, real_inner_comm (b p1) (b p₀), real_inner_comm (b p1) (b q₀),
            real_inner_comm (b p1) (b q1)]
          ring
        · by_cases ht0 : t = p₀
          · rw [ht0]
            have hne1 : p₀ ≠ p1 := fun e => ht1 (ht0.trans e)
            simp only [ω1, inner_add_left, real_inner_smul_left, hne1, if_false, hp0_norm,
              h_p1p0, h_p0q0, h_p0q1, real_inner_comm (b p₀) (b q₀),
              real_inner_comm (b p₀) (b q1)]
            ring
          · by_cases hq0' : t = q₀
            · rw [hq0']
              have hne1 : q₀ ≠ p1 := fun e => ht1 (hq0'.trans e)
              simp only [ω1, inner_add_left, real_inner_smul_left, hne1, if_false,
                h_p1q0, h_p0q0, h_q1q0]
              change 0 - (2 * 0 + 3 * -L + 4 * L + 2 * (-L / 2)) = 0
              ring
            · by_cases hq1' : t = q1
              · rw [hq1']
                have hne1 : q1 ≠ p1 := fun e => ht1 (hq1'.trans e)
                simp only [ω1, inner_add_left, real_inner_smul_left, hne1, if_false,
                  h_p1q1, h_p0q1, h_q1q0, h_q1q1, real_inner_comm (b q1) (b q₀)]
                ring
              · have htP : t ∉ Set.range P := by
                  rintro ⟨⟨r, hr⟩, rfl⟩
                  have : r = 0 ∨ r = 1 := by omega
                  rcases this with rfl | rfl
                  · exact ht0 hP0
                  · exact ht1 rfl
                have htQ : t ∉ Set.range Q := by
                  rintro ⟨⟨s, hs⟩, rfl⟩
                  have : s = 0 ∨ s = 1 := by omega
                  rcases this with rfl | rfl
                  · exact hq0' hQ0
                  · exact hq1' rfl
                have d1 : ⟪b p1, b t⟫ = 0 := by rw [real_inner_comm]; exact hout_P ⟨1, by omega⟩ t htP htQ
                have d2 : ⟪b p₀, b t⟫ = 0 := by rw [real_inner_comm, ← hP0]; exact hout_P ⟨0, ha_pos⟩ t htP htQ
                have d3 : ⟪b q₀, b t⟫ = 0 := by rw [real_inner_comm, ← hQ0]; exact hout_Q ⟨0, hbl_pos⟩ t htP htQ
                have d4 : ⟪b q1, b t⟫ = 0 := by rw [real_inner_comm]; exact hout_Q ⟨1, by omega⟩ t htP htQ
                simp [ω1, inner_add_left, real_inner_smul_left, ht1, d1, d2, d3, d4]
      have hzz : ⟪fundWeight b p1 - ω1, fundWeight b p1 - ω1⟫ = 0 := by
        have h1 : ⟪fundWeight b p1 - ω1, fundWeight b p1 - ω1⟫ =
            ∑ t : Fin n, b.repr (fundWeight b p1 - ω1) t * ⟪fundWeight b p1 - ω1, b t⟫ := by
          have h2 : ∑ t : Fin n, b.repr (fundWeight b p1 - ω1) t * ⟪fundWeight b p1 - ω1, b t⟫ =
              ∑ t : Fin n, ⟪fundWeight b p1 - ω1, b.repr (fundWeight b p1 - ω1) t • b t⟫ :=
            Finset.sum_congr rfl fun t _ => (real_inner_smul_right _ _ _).symm
          rw [h2, ← inner_sum, b.sum_repr]
        rw [h1]
        exact Finset.sum_eq_zero fun t _ => by rw [hz t, mul_zero]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hzz)
    have hω1_norm : ⟪ω1, ω1⟫ = 2 * L := by
      have h1 : ⟪ω1, b p1⟫ = L := by rw [← hω1_eq, inner_fundWeight, if_pos rfl, h_p1p1]; ring
      have h2 : ⟪ω1, b p₀⟫ = 0 := by
        rw [← hω1_eq, inner_fundWeight, if_neg (fun e => by have := hP_inj (hP0.trans e); simp at this)]
      have h3 : ⟪ω1, b q₀⟫ = 0 := by
        rw [← hω1_eq, inner_fundWeight, if_neg (hP_neq _).symm]
      have h4 : ⟪ω1, b q1⟫ = 0 := by
        rw [← hω1_eq, inner_fundWeight, if_neg (hPQ_disj _ _).symm]
      calc ⟪ω1, ω1⟫ = ⟪ω1, (2 : ℝ) • b p1 + (3 : ℝ) • b p₀ + (4 : ℝ) • b q₀ + (2 : ℝ) • b q1⟫ := rfl
        _ = 2 * ⟪ω1, b p1⟫ + 3 * ⟪ω1, b p₀⟫ + 4 * ⟪ω1, b q₀⟫ + 2 * ⟪ω1, b q1⟫ := by
            simp only [inner_add_right, real_inner_smul_right]
        _ = 2 * L := by rw [h1, h2, h3, h4]; ring
    have hnc_p1 : nodeConstant b p1 = 3 / 2 := by
      unfold nodeConstant
      rw [hω1_eq, hω1_norm, h_p1p1]
      field_simp [hL_pos.ne']; try ring
    rw [hjp1] at hle_nc ⊢
    linarith

lemma doubleComp_Bm_nc_ge [FiniteDimensional ℝ E] (H : RootData R b) {j : Fin n} (dc : DoubleComp H j)
    (hbl1 : dc.bl = 1) (ha2 : 2 ≤ dc.a) :
    2 - 2 / ((dc.a : ℝ) + 1) ≤ nodeConstant b dc.q₀ := by
  classical
  rcases dc with ⟨p₀, q₀, hadj₀, hp0q0, hq0p0, a, P, ha_pos, hP_inj, hP0, hP_neq, hP_adj,
    hP_adj_iff, hP_single, bl, Q, hbl_pos, hQ_inj, hQ0, hQ_nep, hQ_adj, hQ_adj_iff, hQ_single,
    hPQ_disj, hPQ_adj, hp0_norm, hP_norm, hQ_norm, hq0_short, r₀, hj_eq, hab_bound, hout_P, hout_Q⟩
  dsimp only at *
  change bl = 1 at hbl1; change 2 ≤ a at ha2
  let L := ⟪b q₀, b q₀⟫
  have hL_pos : 0 < L := real_inner_self_pos.mpr (b_ne_zero H q₀)

  have hnc_ge : 2 - 2 / ((a : ℝ) + 1) ≤ nodeConstant b q₀ := by
    let w : E := ∑ r : Fin a, (((a - r.val : ℕ) : ℝ) / ((a : ℝ) + 1)) • b (P r)
    have hwU : w ∈ Submodule.span ℝ (b '' {i : Fin n | i ≠ q₀}) :=
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨P r, hP_neq r, rfl⟩)
    have hP_dot : ∀ r s : Fin a, ⟪b (P r), b (P s)⟫ =
        if r = s then 2 * L else if r.val + 1 = s.val ∨ s.val + 1 = r.val then -L else 0 := by
      intro r s
      by_cases hrs : r = s
      · subst hrs; rw [if_pos rfl, hP_norm r]
      · rw [if_neg hrs]
        by_cases ha : r.val + 1 = s.val ∨ s.val + 1 = r.val
        · rw [if_pos ha]
          have hne : P r ≠ P s := fun e => hrs (hP_inj e)
          have hadj_rs : adj b (P r) (P s) := (hP_adj_iff r s).mpr ha
          have hmn := pairing_mul_norm (P r) (P s) H
          rw [hP_norm r, hP_norm s] at hmn
          have heq : pairing (b (P r)) (b (P s)) = pairing (b (P s)) (b (P r)) :=
            mul_right_cancel₀ (by linarith) hmn
          have hp1 : pairing (b (P r)) (b (P s)) = -1 := by
            rcases pairing_simple_cases H hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exfalso; exact hadj_rs.2 (by unfold pairing at h1; linarith [(div_eq_zero_iff.mp h1).resolve_right (by rw [hP_norm s]; linarith)])
            · exact h1
            · linarith
            · linarith
            · linarith
            · linarith
          unfold pairing at hp1
          have := (div_eq_iff (by rw [hP_norm s]; linarith : ⟪b (P s), b (P s)⟫ ≠ 0)).mp hp1
          rw [hP_norm s] at this; linarith
        · rw [if_neg ha]
          have hna : ¬ adj b (P r) (P s) := fun h => ha ((hP_adj_iff r s).mp h)
          have hne : P r ≠ P s := fun e => hrs (hP_inj e)
          by_contra hd; exact hna ⟨hne, hd⟩
    have hw_dot : ∀ s : Fin a, ⟪w, b (P s)⟫ = if s.val = 0 then L else 0 := by
      intro s
      rw [sum_inner]
      simp_rw [real_inner_smul_left, hP_dot]
      by_cases hs0 : s.val = 0
      · rw [if_pos hs0]
        let s1 : Fin a := ⟨1, by omega⟩
        have hs_ne : s ≠ s1 := fun e => by have := congrArg Fin.val e; dsimp [s1] at this; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hs_ne.symm, Finset.mem_univ s1⟩)]
        have hrest : ∑ r ∈ (Finset.univ.erase s).erase s1,
            (((a - r.val : ℕ) : ℝ) / ((a : ℝ) + 1)) * (if r = s then 2 * L else if r.val + 1 = s.val ∨ s.val + 1 = r.val then -L else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr1 : r ≠ s1 := (Finset.mem_erase.mp hr).1
          have hrs : r ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have hna : ¬ (r.val + 1 = s.val ∨ s.val + 1 = r.val) := by
            rintro (h | h)
            · omega
            · exact hr1 (Fin.ext (by dsimp [s1]; omega))
          simp [hrs, hna]
        rw [hrest, add_zero]
        simp only [if_true, hs_ne.symm, if_false, hs0, s1, Nat.sub_zero, Nat.cast_sub (by omega : 1 ≤ a)]
        norm_num
        have ha1_ne : ((a : ℝ) + 1) ≠ 0 := by positivity
        field_simp [ha1_ne]; try ring
      · rw [if_neg hs0]
        let sp : Fin a := ⟨s.val - 1, by omega⟩
        have hsp_ne : sp ≠ s := fun e => by have := congrArg Fin.val e; dsimp [sp] at this; omega
        by_cases hslast : s.val + 1 < a
        · let sn : Fin a := ⟨s.val + 1, hslast⟩
          have hsn_ne : sn ≠ s := fun e => by have := congrArg Fin.val e; dsimp [sn] at this; omega
          have hsn_sp : sn ≠ sp := fun e => by have := congrArg Fin.val e; dsimp [sn, sp] at this; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsp_ne, Finset.mem_univ sp⟩)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsn_sp, Finset.mem_erase.mpr ⟨hsn_ne, Finset.mem_univ sn⟩⟩)]
          have hrest : ∑ r ∈ ((Finset.univ.erase s).erase sp).erase sn,
              (((a - r.val : ℕ) : ℝ) / ((a : ℝ) + 1)) * (if r = s then 2 * L else if r.val + 1 = s.val ∨ s.val + 1 = r.val then -L else 0) = 0 := by
            refine Finset.sum_eq_zero fun r hr => ?_
            have hrn : r ≠ sn := (Finset.mem_erase.mp hr).1
            have hrp : r ≠ sp := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            have hrs : r ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
            have hna : ¬ (r.val + 1 = s.val ∨ s.val + 1 = r.val) := by
              rintro (h | h)
              · exact hrp (Fin.ext (by dsimp [sp]; omega))
              · exact hrn (Fin.ext (by dsimp [sn]; omega))
            simp [hrs, hna]
          rw [hrest, add_zero]
          have c1 : sp.val + 1 = s.val ∨ s.val + 1 = sp.val := Or.inl (by dsimp [sp]; omega)
          have c2 : sn.val + 1 = s.val ∨ s.val + 1 = sn.val := Or.inr rfl
          simp only [if_true, hsp_ne, hsn_ne, if_false, c1, c2]
          have h1 : ((a - s.val : ℕ) : ℝ) = (a : ℝ) - s.val := by rw [Nat.cast_sub (by omega)]
          have h2 : ((a - sp.val : ℕ) : ℝ) = (a : ℝ) - s.val + 1 := by
            dsimp [sp]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ s.val)]; push_cast; ring
          have h3 : ((a - sn.val : ℕ) : ℝ) = (a : ℝ) - s.val - 1 := by
            dsimp [sn]; rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [h1, h2, h3]; try ring
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsp_ne, Finset.mem_univ sp⟩)]
          have hrest : ∑ r ∈ (Finset.univ.erase s).erase sp,
              (((a - r.val : ℕ) : ℝ) / ((a : ℝ) + 1)) * (if r = s then 2 * L else if r.val + 1 = s.val ∨ s.val + 1 = r.val then -L else 0) = 0 := by
            refine Finset.sum_eq_zero fun r hr => ?_
            have hrp : r ≠ sp := (Finset.mem_erase.mp hr).1
            have hrs : r ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            have hna : ¬ (r.val + 1 = s.val ∨ s.val + 1 = r.val) := by
              rintro (h | h)
              · exact hrp (Fin.ext (by dsimp [sp]; omega))
              · omega
            simp [hrs, hna]
          rw [hrest, add_zero]
          simp only [if_true, hsp_ne, if_false]
          rw [if_pos (Or.inl (by dsimp [sp]; omega))]
          have h1 : a - s.val = 1 := by omega
          have h2 : a - sp.val = 2 := by dsimp [sp]; omega
          rw [h1, h2]; push_cast; ring
    have hww : ⟪w, w⟫ = (a : ℝ) / ((a : ℝ) + 1) * L := by
      have h1 : ⟪w, w⟫ = ∑ s : Fin a, (((a - s.val : ℕ) : ℝ) / ((a : ℝ) + 1)) * ⟪w, b (P s)⟫ := by
        have h2 : ∑ s : Fin a, (((a - s.val : ℕ) : ℝ) / ((a : ℝ) + 1)) * ⟪w, b (P s)⟫ =
            ∑ s : Fin a, ⟪w, (((a - s.val : ℕ) : ℝ) / ((a : ℝ) + 1)) • b (P s)⟫ :=
          Finset.sum_congr rfl fun s _ => (real_inner_smul_right _ _ _).symm
        rw [h2, ← inner_sum]
      rw [h1]
      simp_rw [hw_dot]
      rw [Finset.sum_eq_single (⟨0, ha_pos⟩ : Fin a)]
      · simp
      · intro s _ hs; have : s.val ≠ 0 := fun e => hs (Fin.ext e); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hwq0 : ⟪w, b q₀⟫ = -((a : ℝ) / ((a : ℝ) + 1)) * L := by
      rw [sum_inner]
      simp_rw [real_inner_smul_left]
      rw [Finset.sum_eq_single (⟨0, ha_pos⟩ : Fin a)]
      · simp only [Nat.sub_zero, hP0]
        have hdot : ⟪b p₀, b q₀⟫ = -L := by
          unfold pairing at hp0q0; linarith [(div_eq_iff hL_pos.ne').mp hp0q0]
        rw [hdot]; ring
      · intro r _ hr
        have hr0 : r.val ≠ 0 := fun e => hr (Fin.ext e)
        have hd0 : ⟪b (P r), b q₀⟫ = 0 := by
          by_contra hd
          have ha := hPQ_adj r ⟨0, hbl_pos⟩ ⟨hPQ_disj _ _, by rw [hQ0]; exact hd⟩
          exact hr0 ha.1
        rw [hd0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hw0 : w ≠ 0 := fun h => by
      rw [h, inner_zero_left] at hww
      have : 0 < (a : ℝ) / ((a : ℝ) + 1) * L := by positivity
      linarith
    have hge := nodeConstant_ge_of_mem H q₀ hwU hw0
    have heval : 2 * ⟪w, b q₀⟫ ^ 2 / (⟪w, w⟫ * ⟪b q₀, b q₀⟫) = 2 - 2 / ((a : ℝ) + 1) := by
      rw [hwq0, hww]
      change 2 * (-((a : ℝ) / ((a : ℝ) + 1)) * L) ^ 2 / ((a : ℝ) / ((a : ℝ) + 1) * L * L) = _
      have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have ha1_ne : ((a : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hL_pos.ne', ha_ne, ha1_ne]; try ring
    linarith
  exact hnc_ge

lemma doubleComp_Bm_all_in (H : RootData R b) {j : Fin n} (dc : DoubleComp H j)
    {I : Set (Fin n)} {u : E} (hjI : j ∉ I) (hu : u ∈ Submodule.span ℝ (b '' I))
    (hm : ∀ a ∈ R, a ∈ Submodule.span ℝ (b '' I) →
      (∀ i, 0 ≤ b.repr a i) → pairing u a = 0 ∨ pairing u a = 1)
    (hbl1 : dc.bl = 1) (hr0_pos : 0 < dc.r₀.val)
    (hall_in : dc.q₀ ∈ I ∧ ∀ t : Fin dc.r₀.val, dc.P ⟨t.val, by omega⟩ ∈ I) :
    b.repr u (dc.P ⟨dc.r₀.val - 1, by omega⟩) ≤ 1 / 2 := by
  classical
  rcases dc with ⟨p₀, q₀, hadj₀, hp0q0, hq0p0, a, P, ha_pos, hP_inj, hP0, hP_neq, hP_adj,
    hP_adj_iff, hP_single, bl, Q, hbl_pos, hQ_inj, hQ0, hQ_nep, hQ_adj, hQ_adj_iff, hQ_single,
    hPQ_disj, hPQ_adj, hp0_norm, hP_norm, hQ_norm, hq0_short, r₀, hj_eq, hab_bound, hout_P, hout_Q⟩
  dsimp only at *
  change bl = 1 at hbl1
  change 0 < r₀.val at hr0_pos
  let L := ⟪b q₀, b q₀⟫
  have hL_pos : 0 < L := real_inner_self_pos.mpr (b_ne_zero H q₀)

  obtain ⟨hqI, hPtI⟩ := hall_in
  -- Build the short positive root β = b q₀ + ∑ t < r₀, b (P t) ∈ R with norm² L!
  have hbeta : ∀ m : ℕ, (hm_le : m ≤ r₀.val) →
      (b q₀ + ∑ t : Fin m, b (P ⟨t.val, by omega⟩)) ∈ R ∧
      ⟪b q₀ + ∑ t : Fin m, b (P ⟨t.val, by omega⟩),
        b q₀ + ∑ t : Fin m, b (P ⟨t.val, by omega⟩)⟫ = L := by
    intro m
    induction m with
    | zero =>
      intro _; simp [H.simple, L]
    | succ m' ih =>
      intro hm_le
      obtain ⟨hβR, hβN⟩ := ih (by omega)
      let prev := b q₀ + ∑ t : Fin m', b (P ⟨t.val, by omega⟩)
      let cur := b (P ⟨m', by omega⟩)
      have hpair : pairing prev cur = -1 := by
        by_cases hm0 : m' = 0
        · subst hm0
          have hp : prev = b q₀ := by simp [prev]
          have hc : cur = b p₀ := by dsimp [cur]; rw [show (⟨0, by omega⟩ : Fin a) = ⟨0, ha_pos⟩ from rfl, hP0]
          rw [hp, hc]; exact hq0p0
        · unfold pairing
          rw [inner_add_left, sum_inner]
          have hq0_cur : ⟪b q₀, cur⟫ = 0 := by
            by_contra hd
            have ha := hPQ_adj ⟨m', by omega⟩ ⟨0, hbl_pos⟩ ⟨hPQ_disj _ _, by rw [hQ0, real_inner_comm]; exact hd⟩
            simp at ha; omega
          rw [hq0_cur, zero_add]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m' - 1, by omega⟩ : Fin m'))]
          have hrest : ∑ t ∈ Finset.univ.erase (⟨m' - 1, by omega⟩ : Fin m'),
              ⟪b (P ⟨t.val, by omega⟩), cur⟫ = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            have hne : t ≠ ⟨m' - 1, by omega⟩ := (Finset.mem_erase.mp ht).1
            have hna : ¬ adj b (P ⟨t.val, by omega⟩) (P ⟨m', by omega⟩) := by
              rw [hP_adj_iff]; rintro (h | h)
              · exact hne (Fin.ext (by dsimp at h ⊢; omega))
              · dsimp at h; omega
            have hneP : P ⟨t.val, by omega⟩ ≠ P ⟨m', by omega⟩ := fun e => by
              have := congrArg Fin.val (hP_inj e); dsimp at this; omega
            by_contra hd; exact hna ⟨hneP, hd⟩
          rw [hrest, add_zero]
          have he1 := hP_single (m' - 1) (by omega)
          have hneP := (hP_adj (m' - 1) (by omega)).1
          have hpeq : pairing (b (P ⟨m' - 1, by omega⟩)) (b (P ⟨m' - 1 + 1, by omega⟩)) = -1 := by
            rcases pairing_simple_cases H hneP with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              (unfold edgeWeight at he1; rw [h1, h2] at he1; try norm_num at he1)
            exact h1
          have heq_idx : (⟨m' - 1 + 1, by omega⟩ : Fin a) = ⟨m', by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq_idx] at hpeq
          exact hpeq
      have hflip : flipRoot cur prev = b q₀ + ∑ t : Fin (m' + 1), b (P ⟨t.val, by omega⟩) := by
        rw [flipRoot, hpair, neg_one_smul, sub_neg_eq_add, Fin.sum_univ_castSucc]
        dsimp [prev, cur]; abel
      refine ⟨hflip ▸ H.reflect cur (H.simple _) prev hβR, ?_⟩
      rw [← hflip, flip_inner (b_ne_zero H _), hβN]
  obtain ⟨hβR, hβN⟩ := hbeta r₀.val (le_refl _)
  let β := b q₀ + ∑ t : Fin r₀.val, b (P ⟨t.val, by omega⟩)
  have hβU : β ∈ Submodule.span ℝ (b '' I) :=
    Submodule.add_mem _ (Submodule.subset_span ⟨q₀, hqI, rfl⟩)
      (Submodule.sum_mem _ fun t _ => Submodule.subset_span ⟨P ⟨t.val, by omega⟩, hPtI t, rfl⟩)
  have hβpos : ∀ i : Fin n, 0 ≤ b.repr β i := by
    intro i
    simp only [β, map_add, map_sum, Finsupp.coe_add, Finsupp.coe_finset_sum, Pi.add_apply,
      Finset.sum_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact add_nonneg (by split_ifs <;> norm_num)
      (Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num)
  have hβ_le : pairing u β ≤ 1 := by
    rcases hm β hβR hβU hβpos with h | h <;> linarith
  have hβ_expand : pairing u β = pairing u (b q₀) + 2 * ∑ t : Fin r₀.val, pairing u (b (P ⟨t.val, by omega⟩)) := by
    unfold pairing
    rw [hβN, inner_add_right, inner_sum, mul_add, add_div, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hP_norm ⟨t.val, by omega⟩]; ring
  have hq_01 : pairing u (b q₀) = 0 ∨ pairing u (b q₀) = 1 :=
    hm (b q₀) (H.simple q₀) (Submodule.subset_span ⟨q₀, hqI, rfl⟩)
      (fun i => by simp [Finsupp.single_apply]; split_ifs <;> norm_num)
  have hP_01 : ∀ t : Fin r₀.val, pairing u (b (P ⟨t.val, by omega⟩)) = 0 ∨
      pairing u (b (P ⟨t.val, by omega⟩)) = 1 := fun t =>
    hm (b (P ⟨t.val, by omega⟩)) (H.simple _) (Submodule.subset_span ⟨_, hPtI t, rfl⟩)
      (fun i => by simp [Finsupp.single_apply]; split_ifs <;> norm_num)
  have hP_zero : ∀ t : Fin r₀.val, pairing u (b (P ⟨t.val, by omega⟩)) = 0 := by
    intro t
    rcases hP_01 t with h0 | h1
    · exact h0
    · exfalso
      have hsum_ge : 1 ≤ ∑ s : Fin r₀.val, pairing u (b (P ⟨s.val, by omega⟩)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), h1]
        have hrest : 0 ≤ ∑ s ∈ Finset.univ.erase t, pairing u (b (P ⟨s.val, by omega⟩)) :=
          Finset.sum_nonneg fun s _ => by rcases hP_01 s with h | h <;> linarith
        linarith
      have hq_nn : 0 ≤ pairing u (b q₀) := by rcases hq_01 with h | h <;> linarith
      linarith
  -- Solve the linear system along P (r₀ - 1), ..., P 0, q₀ to get b.repr u (P (r₀ - 1)) ≤ 1/2!
  have hpair_Pt : ∀ t : Fin r₀.val,
      pairing u (b (P ⟨t.val, by omega⟩)) =
      2 * b.repr u (P ⟨t.val, by omega⟩) -
      (if ht : t.val + 1 < r₀.val then b.repr u (P ⟨t.val + 1, by omega⟩) else 0) -
      (if ht0 : 0 < t.val then b.repr u (P ⟨t.val - 1, by omega⟩) else b.repr u q₀) := by
    intro t
    have hsum_p : pairing u (b (P ⟨t.val, by omega⟩)) =
        ∑ s : Fin n, b.repr u s * pairing (b s) (b (P ⟨t.val, by omega⟩)) := by
      unfold pairing
      conv_lhs => rw [← b.sum_repr u]
      rw [sum_inner, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by rw [real_inner_smul_left]; ring
    rw [hsum_p]
    have hpair_adjP : ∀ r : Fin a, r.val + 1 = t.val ∨ t.val + 1 = r.val →
        pairing (b (P r)) (b (P ⟨t.val, by omega⟩)) = -1 := by
      intro r hrt
      have hne : P r ≠ P ⟨t.val, by omega⟩ := fun e => by have := congrArg Fin.val (hP_inj e); dsimp at this; omega
      have ha : adj b (P r) (P ⟨t.val, by omega⟩) := (hP_adj_iff r ⟨t.val, by omega⟩).mpr hrt
      have hmn := pairing_mul_norm (P r) (P ⟨t.val, by omega⟩) H
      rw [hP_norm r, hP_norm _] at hmn
      have heq := mul_right_cancel₀ (by linarith : 2 * L ≠ 0) hmn
      rcases pairing_simple_cases H hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; exact ha.2 (by unfold pairing at h1; linarith [(div_eq_zero_iff.mp h1).resolve_right (by rw [hP_norm]; linarith)])
      · exact h1
      · linarith
      · linarith
      · linarith
      · linarith
    have hterm0 : ∀ s : Fin n, s ≠ P ⟨t.val, by omega⟩ →
        (∀ ht : t.val + 1 < r₀.val, s ≠ P ⟨t.val + 1, by omega⟩) →
        (∀ ht0 : 0 < t.val, s ≠ P ⟨t.val - 1, by omega⟩) →
        (t.val = 0 → s ≠ q₀) →
        b.repr u s * pairing (b s) (b (P ⟨t.val, by omega⟩)) = 0 := by
      intro s hne_self hne_up hne_dn hne_q
      by_cases hsP : s ∈ Set.range P
      · obtain ⟨r, rfl⟩ := hsP
        by_cases had : adj b (P r) (P ⟨t.val, by omega⟩)
        · rcases (hP_adj_iff r ⟨t.val, by omega⟩).mp had with h1 | h2
          · dsimp at h1; exact absurd (congrArg P (Fin.ext (by dsimp; omega))) (hne_dn (by omega))
          · by_cases hlt : t.val + 1 < r₀.val
            · exact absurd (congrArg P (Fin.ext (by dsimp at h2 ⊢; omega))) (hne_up hlt)
            · have hr_eq : r = r₀ := Fin.ext (by dsimp at h2 ⊢; omega)
              rw [hr_eq, (mem_span_set_iff (b := b) I u).mp hu _ (hj_eq ▸ hjI), zero_mul]
        · have hd0 : ⟪b (P r), b (P ⟨t.val, by omega⟩)⟫ = 0 := by
            by_contra hd; exact had ⟨hne_self, hd⟩
          unfold pairing; rw [hd0]; ring
      · by_cases hsQ : s ∈ Set.range Q
        · obtain ⟨q_idx, rfl⟩ := hsQ
          have hq0_eq : q_idx = ⟨0, hbl_pos⟩ := Fin.ext (by omega)
          by_cases ht0 : t.val = 0
          · exact absurd (by rw [hq0_eq, hQ0]) (hne_q ht0)
          · rw [hq0_eq, hQ0]
            have hd0 : ⟪b q₀, b (P ⟨t.val, by omega⟩)⟫ = 0 := by
              by_contra hd
              have ha := hPQ_adj ⟨t.val, by omega⟩ ⟨0, hbl_pos⟩ ⟨hPQ_disj _ _, by rw [hQ0, real_inner_comm]; exact hd⟩
              exact ht0 ha.1
            unfold pairing; rw [hd0]; ring
        · unfold pairing; rw [hout_P _ s hsP hsQ]; ring
    let x0 := P ⟨t.val, by omega⟩
    split_ifs with ht ht0 ht0
    · let x1 := P ⟨t.val + 1, by omega⟩
      let x2 := P ⟨t.val - 1, by omega⟩
      have h01 : x0 ≠ x1 := fun e => by have := congrArg Fin.val (hP_inj e); dsimp at this; omega
      have h02 : x0 ≠ x2 := fun e => by have := congrArg Fin.val (hP_inj e); dsimp at this; omega
      have h12 : x1 ≠ x2 := fun e => by have := congrArg Fin.val (hP_inj e); dsimp at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ x1⟩)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ x2⟩⟩)]
      have hrest : ∑ s ∈ ((Finset.univ.erase x0).erase x1).erase x2,
          b.repr u s * pairing (b s) (b x0) = 0 :=
        Finset.sum_eq_zero fun s hs => hterm0 s
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2).1
          (fun _ => (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1)
          (fun _ => (Finset.mem_erase.mp hs).1)
          (fun h => by omega)
      rw [hrest, add_zero, pairing_self (b_ne_zero H _),
        hpair_adjP ⟨t.val + 1, by omega⟩ (Or.inr rfl),
        hpair_adjP ⟨t.val - 1, by omega⟩ (Or.inl (by dsimp; omega))]
      ring
    · let x1 := P ⟨t.val + 1, by omega⟩
      have h01 : x0 ≠ x1 := fun e => by have := congrArg Fin.val (hP_inj e); dsimp at this; omega
      have h0q : x0 ≠ q₀ := hP_neq _
      have h1q : x1 ≠ q₀ := hP_neq _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ x1⟩)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h1q.symm, Finset.mem_erase.mpr ⟨h0q.symm, Finset.mem_univ q₀⟩⟩)]
      have hrest : ∑ s ∈ ((Finset.univ.erase x0).erase x1).erase q₀,
          b.repr u s * pairing (b s) (b x0) = 0 :=
        Finset.sum_eq_zero fun s hs => hterm0 s
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).2).1
          (fun _ => (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1)
          (fun h => by omega)
          (fun _ => (Finset.mem_erase.mp hs).1)
      have hx0p0 : P ⟨t.val, by omega⟩ = p₀ := by rw [show (⟨t.val, by omega⟩ : Fin a) = ⟨0, ha_pos⟩ from Fin.ext (show t.val = 0 by omega), hP0]
      rw [hrest, add_zero, pairing_self (b_ne_zero H _),
        hpair_adjP ⟨t.val + 1, by omega⟩ (Or.inr rfl)]
      dsimp only [x0, x1]; rw [hx0p0, hq0p0]
      ring
    · let x2 := P ⟨t.val - 1, by omega⟩
      have h02 : x0 ≠ x2 := fun e => by have := congrArg Fin.val (hP_inj e); dsimp at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ x2⟩)]
      have hrest : ∑ s ∈ (Finset.univ.erase x0).erase x2,
          b.repr u s * pairing (b s) (b x0) = 0 :=
        Finset.sum_eq_zero fun s hs => hterm0 s
          (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
          (fun h => absurd h ht)
          (fun _ => (Finset.mem_erase.mp hs).1)
          (fun h => by omega)
      rw [hrest, add_zero, pairing_self (b_ne_zero H _),
        hpair_adjP ⟨t.val - 1, by omega⟩ (Or.inl (by dsimp; omega))]
      ring
    · have h0q : x0 ≠ q₀ := hP_neq _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0q.symm, Finset.mem_univ q₀⟩)]
      have hrest : ∑ s ∈ (Finset.univ.erase x0).erase q₀,
          b.repr u s * pairing (b s) (b x0) = 0 :=
        Finset.sum_eq_zero fun s hs => hterm0 s
          (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
          (fun h => absurd h ht)
          (fun h => absurd h ht0)
          (fun _ => (Finset.mem_erase.mp hs).1)
      have hx0p0 : P ⟨t.val, by omega⟩ = p₀ := by rw [show (⟨t.val, by omega⟩ : Fin a) = ⟨0, ha_pos⟩ from Fin.ext (show t.val = 0 by omega), hP0]
      rw [hrest, add_zero, pairing_self (b_ne_zero H _)]
      dsimp only [x0]; rw [hx0p0, hq0p0]
      ring
  have hpair_q0 : pairing u (b q₀) = 2 * b.repr u q₀ - 2 * b.repr u p₀ := by
    unfold pairing
    conv_lhs => rw [← b.sum_repr u]
    rw [sum_inner, Finset.mul_sum, Finset.sum_div]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hadj₀.1, Finset.mem_univ p₀⟩)]
    have hrest : ∑ s ∈ (Finset.univ.erase q₀).erase p₀,
        2 * ⟪b.repr u s • b s, b q₀⟫ / ⟪b q₀, b q₀⟫ = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hsp : s ≠ p₀ := (Finset.mem_erase.mp hs).1
      have hsq : s ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      have hd0 : ⟪b s, b q₀⟫ = 0 := by
        by_cases hsP : s ∈ Set.range P
        · obtain ⟨r, rfl⟩ := hsP
          by_contra hd
          have ha := hPQ_adj r ⟨0, hbl_pos⟩ ⟨hPQ_disj _ _, by rw [hQ0]; exact hd⟩
          exact hsp (by rw [show r = ⟨0, ha_pos⟩ from Fin.ext ha.1, hP0])
        · by_cases hsQ : s ∈ Set.range Q
          · obtain ⟨q_idx, rfl⟩ := hsQ
            have hq0_eq : q_idx = ⟨0, hbl_pos⟩ := Fin.ext (by omega)
            exact absurd (by rw [hq0_eq, hQ0]) hsq
          · rw [← hQ0]; exact hout_Q ⟨0, hbl_pos⟩ s hsP hsQ
      rw [real_inner_smul_left, hd0, mul_zero, mul_zero, zero_div]
    rw [hrest, add_zero, real_inner_smul_left, real_inner_smul_left]
    have hdot : ⟪b p₀, b q₀⟫ = -L := by
      unfold pairing at hp0q0; linarith [(div_eq_iff hL_pos.ne').mp hp0q0]
    rw [hdot]; change 2 * (b.repr u q₀ * L) / L + 2 * (b.repr u p₀ * -L) / L = _
    field_simp [hL_pos.ne']; try ring
  -- Induction from r₀ - 1 down to 0: c_{r₀ - 1 - k} = (k + 1) * c_{r₀ - 1}.
  let ctop := b.repr u (P ⟨r₀.val - 1, by omega⟩)
  have hlin : ∀ k : ℕ, (hk : k < r₀.val) →
      b.repr u (P ⟨r₀.val - 1 - k, by omega⟩) = ((k : ℝ) + 1) * ctop := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      match k with
      | 0 => simp [ctop]
      | 1 =>
        have h0 := hP_zero ⟨r₀.val - 1, by omega⟩
        rw [hpair_Pt ⟨r₀.val - 1, by omega⟩] at h0
        rw [dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)] at h0
        have e1 : r₀.val - 1 - 1 = r₀.val - 1 - 1 := rfl
        dsimp [ctop] at h0 ⊢; push_cast; linarith
      | k' + 2 =>
        have h0 := hP_zero ⟨r₀.val - 1 - (k' + 1), by omega⟩
        rw [hpair_Pt ⟨r₀.val - 1 - (k' + 1), by omega⟩] at h0
        rw [dif_pos (by dsimp; omega), dif_pos (by dsimp; omega)] at h0
        have hih1 := ih (k' + 1) (by omega) (by omega)
        have hih0 := ih k' (by omega) (by omega)
        have e1 : (⟨r₀.val - 1 - (k' + 1) + 1, by omega⟩ : Fin a) = ⟨r₀.val - 1 - k', by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have e2 : (⟨r₀.val - 1 - (k' + 1) - 1, by omega⟩ : Fin a) = ⟨r₀.val - 1 - (k' + 2), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [e1, e2] at h0
        push_cast at hih1 hih0 ⊢
        linarith
  have hc0 : b.repr u p₀ = (r₀.val : ℝ) * ctop := by
    have h := hlin (r₀.val - 1) (by omega)
    have e1 : (⟨r₀.val - 1 - (r₀.val - 1), by omega⟩ : Fin a) = ⟨0, ha_pos⟩ := Fin.ext (by dsimp; omega)
    rw [e1, hP0, Nat.cast_sub (by omega : 1 ≤ r₀.val)] at h
    push_cast at h; linarith
  have hcq : b.repr u q₀ = ((r₀.val : ℝ) + 1) * ctop := by
    have h0 := hP_zero ⟨0, by omega⟩
    rw [hpair_Pt ⟨0, by omega⟩] at h0
    have hnot0 : ¬ (0 < (0 : ℕ)) := by omega
    dsimp only at h0
    rw [dif_neg hnot0] at h0
    by_cases hr1 : 1 < r₀.val
    · have h01 : (0 : ℕ) + 1 < r₀.val := by omega
      rw [dif_pos h01] at h0
      have hc1 := hlin (r₀.val - 2) (by omega)
      have e1 : (⟨r₀.val - 1 - (r₀.val - 2), by omega⟩ : Fin a) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [e1, Nat.cast_sub (by omega : 2 ≤ r₀.val)] at hc1
      have e0 : (⟨0, by omega⟩ : Fin a) = ⟨0, ha_pos⟩ := rfl
      rw [e0, hP0] at h0
      push_cast at hc1
      ring_nf at hc1 h0 ⊢; linarith
    · have hnot01 : ¬ ((0 : ℕ) + 1 < r₀.val) := by omega
      rw [dif_neg hnot01] at h0
      have e0 : (⟨0, by omega⟩ : Fin a) = ⟨0, ha_pos⟩ := rfl
      rw [e0, hP0] at h0
      have hr_eq : (r₀.val : ℝ) = 1 := by exact_mod_cast (show r₀.val = 1 by omega)
      rw [hr_eq] at hc0 ⊢; linarith
  have hctop_le : ctop ≤ 1 / 2 := by
    have hq1 : pairing u (b q₀) ≤ 1 := by rcases hq_01 with h | h <;> linarith
    rw [hpair_q0, hc0, hcq] at hq1
    ring_nf at hq1; linarith
  exact hctop_le

lemma doubleComp_case_Bm [FiniteDimensional ℝ E] (H : RootData R b) {j : Fin n} (dc : DoubleComp H j)
    {I : Set (Fin n)} {u : E} (hjI : j ∉ I) (hu : u ∈ Submodule.span ℝ (b '' I))
    (hm : ∀ a ∈ R, a ∈ Submodule.span ℝ (b '' I) →
      (∀ i, 0 ≤ b.repr a i) → pairing u a = 0 ∨ pairing u a = 1)
    (hbl1 : dc.bl = 1) (ha2 : 2 ≤ dc.a) :
    ∃ k : Fin n, IsShortSimple R b k ∧ -pairing u (b j) ≤ nodeConstant b k := by
  classical
  have hnc_ge := doubleComp_Bm_nc_ge H dc hbl1 ha2
  have hneg_pair_P := doubleComp_neg_pair_P H dc hjI hu
  have hP_run_bound := doubleComp_P_run_bound H dc hu hm
  have h_all_in := fun hr0p hall => doubleComp_Bm_all_in H dc hjI hu hm hbl1 hr0p hall
  rcases dc with ⟨p₀, q₀, hadj₀, hp0q0, hq0p0, a, P, ha_pos, hP_inj, hP0, hP_neq, hP_adj,
    hP_adj_iff, hP_single, bl, Q, hbl_pos, hQ_inj, hQ0, hQ_nep, hQ_adj, hQ_adj_iff, hQ_single,
    hPQ_disj, hPQ_adj, hp0_norm, hP_norm, hQ_norm, hq0_short, r₀, hj_eq, hab_bound, hout_P, hout_Q⟩
  dsimp only at *
  change bl = 1 at hbl1; change 2 ≤ a at ha2
  let L := ⟪b q₀, b q₀⟫
  have hL_pos : 0 < L := real_inner_self_pos.mpr (b_ne_zero H q₀)

  refine ⟨q₀, hq0_short, ?_⟩
  rw [hj_eq, hneg_pair_P]
  have hleft_bound : (if h1 : r₀.val + 1 < a then b.repr u (P ⟨r₀.val + 1, h1⟩) else 0) ≤
      ((a - 1 - r₀.val : ℕ) : ℝ) / (((a - 1 - r₀.val : ℕ) : ℝ) + 1) := by
    split_ifs with h1
    · have hb1 := hP_run_bound (r₀.val + 1) h1 (fun h => by omega) (fun _ => by
        have : (⟨r₀.val + 1 - 1, by omega⟩ : Fin a) = r₀ := Fin.ext (Nat.add_sub_cancel r₀.val 1)
        rw [this, ← hj_eq]; exact hjI)
      have heq : a - (r₀.val + 1) = a - 1 - r₀.val := by omega
      simpa [heq] using hb1
    · positivity
  by_cases hr00 : r₀.val = 0
  · have hr0_not_pos : ¬ (0 < r₀.val) := by omega
    rw [dif_neg hr0_not_pos]
    have hq0_bound : b.repr u q₀ ≤ 1 / 2 := by
      by_cases hqI : q₀ ∈ I
      · have hpuq : pairing u (b q₀) = 2 * b.repr u q₀ := by
          unfold pairing
          conv_lhs => rw [← b.sum_repr u]
          rw [sum_inner, Finset.mul_sum, Finset.sum_div, Finset.sum_eq_single q₀]
          · rw [real_inner_smul_left]
            change 2 * (b.repr u q₀ * L) / L = 2 * b.repr u q₀
            field_simp [hL_pos.ne']
          · intro t _ htq
            by_cases htp : t = p₀
            · have hp0_notI : t ∉ I := by
                have : P r₀ = t := by rw [show r₀ = ⟨0, ha_pos⟩ from Fin.ext hr00, hP0, ← htp]
                rw [← this, ← hj_eq]; exact hjI
              rw [(mem_span_set_iff (b := b) I u).mp hu _ hp0_notI, zero_smul, inner_zero_left, mul_zero, zero_div]
            · have hd0 : ⟪b t, b q₀⟫ = 0 := by
                by_cases htP : t ∈ Set.range P
                · obtain ⟨r, rfl⟩ := htP
                  by_contra hd
                  have ha := hPQ_adj r ⟨0, hbl_pos⟩ ⟨hPQ_disj _ _, by rw [hQ0]; exact hd⟩
                  exact htp (by rw [show r = ⟨0, ha_pos⟩ from Fin.ext ha.1, hP0])
                · by_cases htQ : t ∈ Set.range Q
                  · obtain ⟨s, rfl⟩ := htQ
                    have hs0 : s = ⟨0, hbl_pos⟩ := Fin.ext (by omega)
                    exact absurd (by rw [hs0, hQ0]) htq
                  · rw [← hQ0]; exact hout_Q ⟨0, hbl_pos⟩ t htP htQ
              rw [real_inner_smul_left, hd0, mul_zero, mul_zero, zero_div]
          · intro h; exact absurd (Finset.mem_univ q₀) h
        have hqU : b q₀ ∈ Submodule.span ℝ (b '' I) := Submodule.subset_span ⟨q₀, hqI, rfl⟩
        have hqpos : ∀ i, 0 ≤ b.repr (b q₀) i := fun i => by
          simp [Finsupp.single_apply]; split_ifs <;> norm_num
        rcases hm (b q₀) (H.simple q₀) hqU hqpos with h | h <;> linarith
      · rw [(mem_span_set_iff (b := b) I u).mp hu _ hqI]; norm_num
    have hleft' : ((a - 1 - r₀.val : ℕ) : ℝ) / (((a - 1 - r₀.val : ℕ) : ℝ) + 1) =
        ((a : ℝ) - 1) / (a : ℝ) := by
      rw [hr00, Nat.sub_zero, Nat.cast_sub (by omega : 1 ≤ a)]; push_cast; ring
    have hcmp : ((a : ℝ) - 1) / (a : ℝ) + 1 / 2 ≤ 2 - 2 / ((a : ℝ) + 1) := by
      have ha_pos' : (0 : ℝ) < a := by positivity
      have ha1_pos' : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have hge2 : (2 : ℝ) ≤ a := by exact_mod_cast ha2
      have hdiff : 2 - 2 / ((a : ℝ) + 1) - (((a : ℝ) - 1) / (a : ℝ) + 1 / 2) =
          ((a : ℝ) ^ 2 - (a : ℝ) + 2) / (2 * (a : ℝ) * ((a : ℝ) + 1)) := by
        field_simp [ha_pos'.ne', ha1_pos'.ne']; try ring
      have hnum : 0 ≤ ((a : ℝ) ^ 2 - (a : ℝ) + 2) / (2 * (a : ℝ) * ((a : ℝ) + 1)) := by
        apply div_nonneg (by nlinarith) (by positivity)
      linarith
    linarith
  · have hr0_pos : 0 < r₀.val := by omega
    rw [dif_pos hr0_pos]
    by_cases hall_in : q₀ ∈ I ∧ ∀ t : Fin r₀.val, P ⟨t.val, by omega⟩ ∈ I
    · have hctop_le : b.repr u (P ⟨r₀.val - 1, by omega⟩) ≤ 1 / 2 := h_all_in (by omega) hall_in
      have hleft_le : ((a - 1 - r₀.val : ℕ) : ℝ) / (((a - 1 - r₀.val : ℕ) : ℝ) + 1) ≤
          ((a : ℝ) - 1) / (a : ℝ) := by
        have hle_n : ((a - 1 - r₀.val : ℕ) : ℝ) ≤ (a : ℝ) - 1 := by
          have h1 : ((a - 1 - r₀.val : ℕ) : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show a - 1 - r₀.val ≤ a - 1 by omega)
          rw [Nat.cast_sub (by omega : 1 ≤ a)] at h1
          push_cast at h1; linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hcmp : ((a : ℝ) - 1) / (a : ℝ) + 1 / 2 ≤ 2 - 2 / ((a : ℝ) + 1) := by
        have ha_pos' : (0 : ℝ) < a := by positivity
        have ha1_pos' : (0 : ℝ) < (a : ℝ) + 1 := by positivity
        have hge2 : (2 : ℝ) ≤ a := by exact_mod_cast ha2
        have hdiff : 2 - 2 / ((a : ℝ) + 1) - (((a : ℝ) - 1) / (a : ℝ) + 1 / 2) =
            ((a : ℝ) ^ 2 - (a : ℝ) + 2) / (2 * (a : ℝ) * ((a : ℝ) + 1)) := by
          field_simp [ha_pos'.ne', ha1_pos'.ne']; try ring
        have hnum : 0 ≤ ((a : ℝ) ^ 2 - (a : ℝ) + 2) / (2 * (a : ℝ) * ((a : ℝ) + 1)) := by
          apply div_nonneg (by nlinarith) (by positivity)
        linarith
      linarith
    ·
        -- So the contiguous run going DOWN from P (r₀ - 1) in I has length len ≤ r₀.val and does not reach q₀!
        have hright_bound : b.repr u (P ⟨r₀.val - 1, by omega⟩) ≤
            (r₀.val : ℝ) / ((r₀.val : ℝ) + 1) := by
          by_cases hlastI : P ⟨r₀.val - 1, by omega⟩ ∈ I
          · -- Find the smallest k ≥ 1 such that either k = r₀.val (and q₀ ∉ I) or P (r₀ - 1 - k) ∉ I.
            have hex_stop : ∃ k : ℕ, 0 < k ∧ k ≤ r₀.val ∧
                (∀ t : Fin k, P ⟨r₀.val - 1 - t.val, by omega⟩ ∈ I) ∧
                (k = r₀.val → q₀ ∉ I) ∧
                (∀ hlt : k < r₀.val, P ⟨r₀.val - 1 - k, by omega⟩ ∉ I) := by
              by_cases hallP : ∀ t : Fin r₀.val, P ⟨t.val, by omega⟩ ∈ I
              · have hq_notI : q₀ ∉ I := fun hq => hall_in ⟨hq, hallP⟩
                refine ⟨r₀.val, by omega, le_refl _, fun t => hallP ⟨r₀.val - 1 - t.val, by omega⟩,
                  fun _ => hq_notI, fun h => by omega⟩
              · have hex_out : ∃ k : ℕ, ∃ hk : k < r₀.val, P ⟨r₀.val - 1 - k, by omega⟩ ∉ I := by
                  by_contra hno
                  apply hallP; intro t
                  by_contra hnot
                  exact hno ⟨r₀.val - 1 - t.val, by omega,
                    (congrArg (fun x : Fin a => P x ∉ I) (Fin.ext (show r₀.val - 1 - (r₀.val - 1 - t.val) = t.val by omega))).mpr hnot⟩
                let k := Nat.find hex_out
                obtain ⟨hk_lt, hk_out⟩ := Nat.find_spec hex_out
                have hk_pos : 0 < k := by
                  by_contra h0
                  have hk0 : Nat.find hex_out = 0 := by dsimp [k] at h0; omega
                  have hk_out' : P ⟨r₀.val - 1, by omega⟩ ∉ I :=
                    (congrArg (fun x : Fin a => P x ∉ I) (Fin.ext (show r₀.val - 1 - Nat.find hex_out = r₀.val - 1 by omega))).mp hk_out
                  exact hk_out' hlastI
                refine ⟨k, hk_pos, by omega, fun t => ?_, fun h => by omega, fun _ => hk_out⟩
                by_contra hnot
                exact Nat.find_min hex_out t.isLt ⟨by omega, hnot⟩
            obtain ⟨k, hk_pos, hk_le, hkin, hq_out, hnext_out⟩ := hex_stop
            let v : Fin k → Fin n := fun t => P ⟨r₀.val - 1 - t.val, by omega⟩
            have hvinj : Function.Injective v := fun x y hxy =>
              Fin.ext (by have := congrArg Fin.val (hP_inj hxy); dsimp at this; omega)
            have hb1 := chain_minuscule_bound H hu hm hk_pos v hvinj hkin
              (fun i => by rw [hP_norm, hP_norm])
              (fun i j => by rw [hP_adj_iff]; dsimp; omega)
              (fun i t htI ht_not => by
                by_cases htP : t ∈ Set.range P
                · obtain ⟨r, rfl⟩ := htP
                  by_contra hd
                  have hne : P ⟨r₀.val - 1 - i.val, by omega⟩ ≠ P r := fun e => ht_not ⟨i, e⟩
                  rcases (hP_adj_iff ⟨r₀.val - 1 - i.val, by omega⟩ r).mp ⟨hne, by rwa [real_inner_comm]⟩ with h1 | h2
                  · by_cases hi0 : i.val = 0
                    · have hr_eq : r = r₀ := Fin.ext (by dsimp at h1 ⊢; omega)
                      exact (hj_eq ▸ hjI) (hr_eq ▸ htI)
                    · exact ht_not ⟨⟨i.val - 1, by omega⟩, congrArg P (Fin.ext (by dsimp at h1 ⊢; omega))⟩
                  · by_cases hilt : i.val + 1 < k
                    · exact ht_not ⟨⟨i.val + 1, hilt⟩, congrArg P (Fin.ext (by dsimp at h2 ⊢; omega))⟩
                    · have hr_eq : r = ⟨r₀.val - 1 - k, by omega⟩ := Fin.ext (by dsimp at h2 ⊢; omega)
                      dsimp at h2
                      exact hnext_out (by omega) (hr_eq ▸ htI)
                · by_cases htQ : t ∈ Set.range Q
                  · obtain ⟨s, rfl⟩ := htQ
                    by_contra hd
                    have ha := hPQ_adj ⟨r₀.val - 1 - i.val, by omega⟩ s ⟨hPQ_disj _ _, by rwa [real_inner_comm]⟩
                    have hk_eq : k = r₀.val := by dsimp at ha; omega
                    have hs0 : s = ⟨0, hbl_pos⟩ := Fin.ext ha.2
                    rw [hs0, hQ0] at htI
                    exact hq_out hk_eq htI
                  · exact hout_P _ t htP htQ)
            have hmono : (k : ℝ) / ((k : ℝ) + 1) ≤ (r₀.val : ℝ) / ((r₀.val : ℝ) + 1) := by
              have hle_r : (k : ℝ) ≤ (r₀.val : ℝ) := by exact_mod_cast hk_le
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            simpa [v] using hb1.trans hmono
          · rw [(mem_span_set_iff (b := b) I u).mp hu _ hlastI]; positivity
        -- Sum ≤ 2 - 1/(a - r₀) - 1/(r₀ + 1) ≤ 2 - 4/(a + 1) ≤ 2 - 2/(a + 1)!
        have hsum_cmp : ((a - 1 - r₀.val : ℕ) : ℝ) / (((a - 1 - r₀.val : ℕ) : ℝ) + 1) +
            (r₀.val : ℝ) / ((r₀.val : ℝ) + 1) ≤ 2 - 2 / ((a : ℝ) + 1) := by
          let x : ℝ := ((a - 1 - r₀.val : ℕ) : ℝ) + 1
          let y : ℝ := (r₀.val : ℝ) + 1
          have hx : 0 < x := by positivity
          have hy : 0 < y := by positivity
          have hxy : x + y = (a : ℝ) + 1 := by
            dsimp [x, y]
            rw [Nat.cast_sub (by omega : r₀.val ≤ a - 1), Nat.cast_sub (by omega : 1 ≤ a)]
            push_cast; ring
          have h1 : ((a - 1 - r₀.val : ℕ) : ℝ) / x = 1 - 1 / x := by
            dsimp [x]; field_simp [hx.ne']; try ring
          have h2 : (r₀.val : ℝ) / y = 1 - 1 / y := by
            dsimp [y]; field_simp [hy.ne']; try ring
          have hamhm : 4 / (x + y) ≤ 1 / x + 1 / y := by
            rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ (by linarith) (mul_pos hx hy)]
            nlinarith [sq_nonneg (x - y)]
          have h24 : 2 / ((a : ℝ) + 1) ≤ 4 / ((a : ℝ) + 1) := by
            rw [div_le_div_iff_of_pos_right (by positivity)]; norm_num
          rw [h1, h2, ← hxy] at *
          linarith
        linarith

lemma max_minusPairing_le_short [FiniteDimensional ℝ E] (H : RootData R b)
    {I : Set (Fin n)} {u : E} {j : Fin n}
    (hu : u ∈ Submodule.span ℝ (b '' I))
    (hm : ∀ a ∈ R, a ∈ Submodule.span ℝ (b '' I) →
      (∀ i, 0 ≤ b.repr a i) → pairing u a = 0 ∨ pairing u a = 1) :
    ∃ k : Fin n, IsShortSimple R b k ∧ -pairing u (b j) ≤ nodeConstant b k := by
  classical
  by_cases hjI : j ∈ I
  · obtain ⟨k, _, hkshort⟩ := exists_shortSimple_in_comp H j
    have hjU : b j ∈ Submodule.span ℝ (b '' I) := Submodule.subset_span ⟨j, hjI, rfl⟩
    have hjpos : ∀ i, 0 ≤ b.repr (b j) i := fun i => by
      simp [Finsupp.single_apply]; split_ifs <;> norm_num
    have hnonpos : -pairing u (b j) ≤ 0 := by
      rcases hm (b j) (H.simple j) hjU hjpos with h | h <;> linarith
    exact ⟨k, hkshort, hnonpos.trans (nodeConstant_nonneg H k)⟩
  by_cases hjs : IsShortSimple R b j
  · exact ⟨j, hjs, neg_pairing_le_nodeConstant H hjI hu hm⟩
  have hex_edge : ∃ p₀ q₀ : Fin n, sameComp b j p₀ ∧ adj b p₀ q₀ ∧ ⟪b p₀, b p₀⟫ ≠ ⟪b q₀, b q₀⟫ := by
    by_contra hno
    have hall : ∀ p q, sameComp b j p → adj b p q → ⟪b p, b p⟫ = ⟪b q, b q⟫ := fun p q hjp hpq =>
      by_contra fun hne => hno ⟨p, q, hjp, hpq, hne⟩
    exact hjs (isShortSimple_of_all_eq_norm H hall)
  by_cases htriple : ∃ p₀ q₀ : Fin n, sameComp b j p₀ ∧ adj b p₀ q₀ ∧ edgeWeight b p₀ q₀ = 3
  · exact max_minusPairing_le_short_G2 H hjI hjs hu hm htriple
  · obtain ⟨dc⟩ := exists_doubleComp H hjs hex_edge htriple
    have hcases_ab : dc.a = 1 ∨ (dc.a = 2 ∧ dc.bl = 2) ∨ (dc.bl = 1 ∧ 2 ≤ dc.a) := by
      have ha_pos := dc.ha_pos
      have hbl_pos := dc.hbl_pos
      have hab_bound := dc.hab_bound
      by_cases ha1 : dc.a = 1
      · exact Or.inl ha1
      · by_cases hbl1 : dc.bl = 1
        · exact Or.inr (Or.inr ⟨hbl1, by omega⟩)
        · right; left
          have : dc.a - 1 ≥ 1 := by omega
          have : dc.bl - 1 ≥ 1 := by omega
          have : (dc.a - 1) * (dc.bl - 1) = 1 := by nlinarith
          have ha2 : dc.a - 1 = 1 := by nlinarith
          have hb2 : dc.bl - 1 = 1 := by nlinarith
          omega
    rcases hcases_ab with ha1 | ⟨ha2, hbl2⟩ | ⟨hbl1, ha2⟩
    · exact doubleComp_case_Cm H dc hjI hu hm ha1
    · exact doubleComp_case_F4 H dc hjI hu hm ha2 hbl2
    · exact doubleComp_case_Bm H dc hjI hu hm hbl1 ha2

theorem part2 [FiniteDimensional ℝ E] (n : ℕ) (R : Finset E) (b : Module.Basis (Fin n) ℝ E)
    (hn : 0 < n) (H : RootData R b) :
    ∃ M : ℝ,
      M < 2 ∧
      IsGreatest (minusPairings R b) M ∧
      IsGreatest {c : ℝ | ∃ j : Fin n, IsShortSimple R b j ∧ c = nodeConstant b j} M := by
  classical
  let J : Finset (Fin n) := Finset.univ.filter (fun j => IsShortSimple R b j)
  have hJ_ne : J.Nonempty := by
    obtain ⟨k, _, hk⟩ := exists_shortSimple_in_comp H ⟨0, hn⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨j₀, hj₀J, hj₀max⟩ := Finset.exists_max_image J (fun j => nodeConstant b j) hJ_ne
  have hj₀short : IsShortSimple R b j₀ := (Finset.mem_filter.mp hj₀J).2
  let M : ℝ := nodeConstant b j₀
  refine ⟨M, nodeConstant_lt_two H j₀, ?_, ?_⟩
  · refine ⟨short_mem_minusPairings H hj₀short, ?_⟩
    rintro r ⟨I, u, j, hu, hm, rfl⟩
    obtain ⟨k, hkshort, hle⟩ := max_minusPairing_le_short H hu hm
    exact hle.trans (hj₀max k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkshort⟩))
  · refine ⟨⟨j₀, hj₀short, rfl⟩, ?_⟩
    rintro c ⟨j, hjshort, rfl⟩
    exact hj₀max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjshort⟩)

end Part2

end OMA.P_mo_294278_c3

theorem OMA.solution : type_of% @OMA.S_mo_294278_c3.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ _ R H X hXR
    exact OMA.P_mo_294278_c3.part1 R H X hXR
  · intro E _ _ _ n R b hn H
    exact OMA.P_mo_294278_c3.part2 n R b hn H
