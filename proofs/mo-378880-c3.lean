import OMAStatements.S_mo_378880_c3
import Mathlib

/-!
Proof of `OMA.S_mo_378880_c3.main`.

Reused from `mo-378880-c2`: the projective-equivalence and simplex-section machinery
(`face_image`, `combEquiv_of`, `proj_seg`, `T`, `Sec`, `sec_eq`, `sec_eq_hull`, `pyr`,
`sec_face`, `vert_affineIndependent`, `u_eq`, `P_even`, `P_odd`, `K_face`, `apex_notMem`),
upgraded here to explicit face-poset order isomorphisms.

New results proved here:
1. Face-lattice classification of `stdSimplex`, Cartesian products `K ×ˢ L`, and balanced sections
   `T cA cB`, with exact affine dimension `finrank (vectorSpan ℝ (Tface cA cB A B)) = |A| + |B| - 2`
   and exact `f`-vector counts `f_k(K m δ) + 2 * C(m + 1, k + 2) = C(2 * m + 2, k + 2)`.
2. General pyramid face-lattice isomorphism `{F // IsFace K F} × Bool ≃o {G // IsFace Q G}`,
   giving the dimension, extreme points, `f`-vector, and dual face poset of `P (2 * m + 1)` as
   well as the face poset of `pyrSet (freeSumSimplex m)`.
3. Exact extreme-point characterization `(P n).extremePoints ℝ = listedPts n` and the
   perpendicular-foot identity from the apex of `P (2 * m + 1)` to `affineSpan ℝ (base m)`.
4. Face-lattice classification of `freeSumSimplex m`, yielding `CombDual (P (2 * m)) (freeSumSimplex m)`
   and `CombDual (P (2 * m + 1)) (pyrSet (freeSumSimplex m))`, together with the geometric
   polar-duality identity `zeroSumPolar m (centeredSimplex m ×ˢ centeredSimplex m) = (-(m + 1)) • freeSumSimplex m`.
-/

open Set

open OMA.S_mo_378880_c3

namespace OMA.P_mo_378880_c3

universe u v

section General

variable {E : Type u} {E' : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

theorem face_image {K : Set E} {K' : Set E'} (φ : E → E') (ψ : E' → E)
    (hK' : Convex ℝ K')
    (hφ : ∀ x ∈ K, φ x ∈ K') (hψ : ∀ y ∈ K', ψ y ∈ K)
    (h1 : ∀ x ∈ K, ψ (φ x) = x) (h2 : ∀ y ∈ K', φ (ψ y) = y)
    (sψ : ∀ x ∈ K', ∀ y ∈ K', ∀ z ∈ openSegment ℝ x y, ψ z ∈ openSegment ℝ (ψ x) (ψ y))
    {F : Set E} (hF : IsFace K F) : IsFace K' (φ '' F) := by
  obtain ⟨hc, hsub, hext⟩ := hF
  refine ⟨?_, ?_, ?_⟩
  · rw [convex_iff_openSegment_subset]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
    have hxK := hsub hx
    have hyK := hsub hy
    have hzK' : z ∈ K' := hK'.openSegment_subset (hφ x hxK) (hφ y hyK) hz
    have hs := sψ _ (hφ x hxK) _ (hφ y hyK) z hz
    rw [h1 x hxK, h1 y hyK] at hs
    exact ⟨ψ z, hc.openSegment_subset hx hy hs, h2 z hzK'⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hφ x (hsub hx)
  · intro x hx y hy z hz hzs
    obtain ⟨w, hw, rfl⟩ := hz
    have hs := sψ x hx y hy _ hzs
    rw [h1 w (hsub hw)] at hs
    exact ⟨ψ x, hext (hψ x hx) (hψ y hy) hw hs, h2 x hx⟩

def combEquivIso_of {K : Set E} {K' : Set E'} (φ : E → E') (ψ : E' → E)
    (hK : Convex ℝ K) (hK' : Convex ℝ K')
    (hφ : ∀ x ∈ K, φ x ∈ K') (hψ : ∀ y ∈ K', ψ y ∈ K)
    (h1 : ∀ x ∈ K, ψ (φ x) = x) (h2 : ∀ y ∈ K', φ (ψ y) = y)
    (sφ : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ openSegment ℝ x y, φ z ∈ openSegment ℝ (φ x) (φ y))
    (sψ : ∀ x ∈ K', ∀ y ∈ K', ∀ z ∈ openSegment ℝ x y, ψ z ∈ openSegment ℝ (ψ x) (ψ y)) :
    {F : Set E // IsFace K F} ≃o {G : Set E' // IsFace K' G} where
  toFun F := ⟨φ '' F.1, face_image φ ψ hK' hφ hψ h1 h2 sψ F.2⟩
  invFun G := ⟨ψ '' G.1, face_image ψ φ hK hψ hφ h2 h1 sφ G.2⟩
  left_inv := by
    rintro ⟨F, hF⟩
    apply Subtype.ext
    show ψ '' (φ '' F) = F
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [h1 y (hF.2.subset hy)]
      exact hy
    · intro hx
      exact ⟨φ x, ⟨x, hx, rfl⟩, h1 x (hF.2.subset hx)⟩
  right_inv := by
    rintro ⟨G, hG⟩
    apply Subtype.ext
    show φ '' (ψ '' G) = G
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [h2 y (hG.2.subset hy)]
      exact hy
    · intro hx
      exact ⟨ψ x, ⟨x, hx, rfl⟩, h2 x (hG.2.subset hx)⟩
  map_rel_iff' := by
    rintro ⟨F, hF⟩ ⟨F', hF'⟩
    show φ '' F ⊆ φ '' F' ↔ F ⊆ F'
    constructor
    · intro hsub x hx
      obtain ⟨y, hy, hxy⟩ := hsub ⟨x, hx, rfl⟩
      have : x = y := by
        rw [← h1 x (hF.2.subset hx), ← h1 y (hF'.2.subset hy), hxy]
      rw [this]
      exact hy
    · exact fun hsub => Set.image_mono hsub

theorem CombEquiv.symm {K : Set E} {K' : Set E'} (h : CombEquiv K K') : CombEquiv K' K :=
  h.elim fun e => ⟨e.symm⟩

theorem CombEquiv.trans {E'' : Type*} [AddCommGroup E''] [Module ℝ E''] {K : Set E} {K' : Set E'}
    {K'' : Set E''} (h : CombEquiv K K') (h' : CombEquiv K' K'') : CombEquiv K K'' :=
  h.elim fun e => h'.elim fun e' => ⟨e.trans e'⟩

noncomputable def linear_faceIso (L : E →ₗ[ℝ] E') {K : Set E} (hK : Convex ℝ K)
    (hinj : Set.InjOn L K) :
    {F : Set E // IsFace K F} ≃o {G : Set E' // IsFace (L '' K) G} := by
  classical
  have hl : ∀ x ∈ K, Function.invFunOn L K (L x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  refine combEquivIso_of L (Function.invFunOn L K) hK (hK.linear_image L)
    (fun x hx => ⟨x, hx, rfl⟩) ?_ hl ?_ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [hl x hx]
    exact hx
  · rintro _ ⟨x, hx, rfl⟩
    rw [hl x hx]
  · rintro x - y - _ ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a, b, ha, hb, hab, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨a, b, ha, hb, hab, rfl⟩
    have hz : a • x + b • y ∈ K := hK hx hy ha.le hb.le hab
    have : a • L x + b • L y = L (a • x + b • y) := by simp
    rw [this, hl x hx, hl y hy, hl _ hz]
    exact ⟨a, b, ha, hb, hab, rfl⟩

theorem proj_seg (N : E → E') (ℓ : E → ℝ)
    (hN : ∀ (a b : ℝ) (x y : E), N (a • x + b • y) = a • N x + b • N y)
    (hℓ : ∀ (a b : ℝ) (x y : E), ℓ (a • x + b • y) = a * ℓ x + b * ℓ y)
    {x y z : E} (hx : 0 < ℓ x) (hy : 0 < ℓ y) (hz : z ∈ openSegment ℝ x y) :
    (ℓ z)⁻¹ • N z ∈ openSegment ℝ ((ℓ x)⁻¹ • N x) ((ℓ y)⁻¹ • N y) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [hN, hℓ]
  have hpos : 0 < a * ℓ x + b * ℓ y := by positivity
  refine ⟨a * ℓ x / (a * ℓ x + b * ℓ y), b * ℓ y / (a * ℓ x + b * ℓ y), by positivity,
    by positivity, ?_, ?_⟩
  · field_simp
  · rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2 <;> field_simp

theorem mem_extremePoints_iff_isFace_singleton {K : Set E} {x : E} :
    x ∈ K.extremePoints ℝ ↔ IsFace K {x} := by
  constructor
  · intro hx
    refine ⟨convex_singleton x, singleton_subset_iff.2 hx.1, ?_⟩
    intro y hy z hz w hw hseg
    rw [mem_singleton_iff] at hw ⊢
    subst hw
    exact hx.2 hy hz hseg
  · rintro ⟨-, hsub, hext⟩
    refine ⟨singleton_subset_iff.1 hsub, ?_⟩
    intro y hy z hz hseg
    exact mem_singleton_iff.1 (hext hy hz (mem_singleton x) hseg)

theorem vectorSpan_linear_image (L : E →ₗ[ℝ] E') (S : Set E) :
    vectorSpan ℝ (L '' S) = Submodule.map L (vectorSpan ℝ S) := by
  rw [vectorSpan_def, vectorSpan_def, LinearMap.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨L x, ⟨x, hx, rfl⟩, L y, ⟨y, hy, rfl⟩, by simp⟩

theorem finrank_vectorSpan_linear_image (L : E →ₗ[ℝ] E') {S : Set E}
    (hinj : ∀ v ∈ vectorSpan ℝ S, L v = 0 → v = 0) :
    Module.finrank ℝ (vectorSpan ℝ (L '' S)) = Module.finrank ℝ (vectorSpan ℝ S) := by
  rw [vectorSpan_linear_image]
  have hker : LinearMap.ker (L.domRestrict (vectorSpan ℝ S)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ h0
    exact Subtype.ext (hinj v hv h0)
  have hrange : LinearMap.range (L.domRestrict (vectorSpan ℝ S)) = Submodule.map L (vectorSpan ℝ S) := by
    ext w
    simp
  rw [← hrange]
  exact (LinearEquiv.ofInjective (L.domRestrict (vectorSpan ℝ S))
    (LinearMap.ker_eq_bot.1 hker)).finrank_eq.symm

theorem vectorSpan_convexHull_eq (S : Set E) :
    vectorSpan ℝ (convexHull ℝ S) = vectorSpan ℝ S := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [← direction_affineSpan ℝ S]
    exact AffineSubspace.vsub_mem_direction
      (convexHull_subset_affineSpan S hx) (convexHull_subset_affineSpan S hy)
  · exact vectorSpan_mono ℝ (subset_convexHull ℝ S)

theorem vectorSpan_insert_eq {F : Set E} {v x0 : E} (hx0 : x0 ∈ F) :
    vectorSpan ℝ (insert v F) = vectorSpan ℝ F ⊔ Submodule.span ℝ {v - x0} := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb]; simp
    · rw [ha]
      dsimp only
      have h1 : v - x0 ∈ vectorSpan ℝ F ⊔ Submodule.span ℝ {v - x0} :=
        Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _))
      have h2 : x0 - b ∈ vectorSpan ℝ F ⊔ Submodule.span ℝ {v - x0} :=
        Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hx0 hb)
      have heq : v -ᵥ b = (v - x0) + (x0 - b) := by simp [vsub_eq_sub]
      rw [heq]
      exact Submodule.add_mem _ h1 h2
    · rw [hb]
      dsimp only
      have h1 : a - x0 ∈ vectorSpan ℝ F ⊔ Submodule.span ℝ {v - x0} :=
        Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ ha hx0)
      have h2 : v - x0 ∈ vectorSpan ℝ F ⊔ Submodule.span ℝ {v - x0} :=
        Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _))
      have heq : a -ᵥ v = (a - x0) - (v - x0) := by simp [vsub_eq_sub]
      rw [heq]
      exact Submodule.sub_mem _ h1 h2
    · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ ha hb)
  · refine sup_le (vectorSpan_mono ℝ (subset_insert v F)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact vsub_mem_vectorSpan ℝ (mem_insert v F) (mem_insert_of_mem v hx0)

end General

section SimplexFaces

variable {ι : Type*} [Fintype ι]

def simplexFace (A : Finset ι) : Set (ι → ℝ) :=
  {x | x ∈ stdSimplex ℝ ι ∧ ∀ i ∉ A, x i = 0}

theorem simplexFace_isFace (A : Finset ι) : IsFace (stdSimplex ℝ ι) (simplexFace A) := by
  refine ⟨?_, fun x hx => hx.1, ?_⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨convex_stdSimplex ℝ ι hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
    simp [hx.2 i hi, hy.2 i hi]
  · rintro x hx y hy _ ⟨hz, hz0⟩ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hx, fun i hi => ?_⟩
    have h0 := hz0 i hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    have hax : 0 ≤ a * x i := mul_nonneg ha.le (hx.1 i)
    have hby : 0 ≤ b * y i := mul_nonneg hb.le (hy.1 i)
    have : a * x i = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ha.ne'
    · exact h

theorem simplexFace_nonempty_iff (A : Finset ι) : (simplexFace A).Nonempty ↔ A.Nonempty := by
  classical
  constructor
  · rintro ⟨x, hx, hx0⟩
    by_contra hA
    rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    have : ∑ i : ι, x i = 0 := Finset.sum_eq_zero fun i _ => hx0 i (Finset.notMem_empty i)
    linarith [hx.2]
  · rintro ⟨i, hi⟩
    refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, fun j hj => ?_⟩
    have hne : j ≠ i := fun h => hj (h ▸ hi)
    simp [Pi.single_apply, hne]

theorem simplexFace_subset_iff {A B : Finset ι} : simplexFace A ⊆ simplexFace B ↔ A ⊆ B := by
  classical
  constructor
  · intro hsub i hi
    have hmem : Pi.single i (1 : ℝ) ∈ simplexFace A :=
      ⟨single_mem_stdSimplex ℝ i, fun j hj => by
        have hne : j ≠ i := fun h => hj (h ▸ hi)
        simp [Pi.single_apply, hne]⟩
    have hB := (hsub hmem).2
    by_contra hiB
    have := hB i hiB
    simp at this
  · intro hAB x hx
    exact ⟨hx.1, fun i hi => hx.2 i (fun hiA => hi (hAB hiA))⟩

theorem eq_simplexFace_of_isFace {F : Set (ι → ℝ)} (hF : IsFace (stdSimplex ℝ ι) F) :
    ∃ A : Finset ι, F = simplexFace A := by
  classical
  let A : Finset ι := Finset.univ.filter fun i => ∃ x ∈ F, 0 < x i
  have hsingle : ∀ i ∈ A, Pi.single i (1 : ℝ) ∈ F := by
    intro i hi
    obtain ⟨x, hxF, hxi⟩ := (Finset.mem_filter.1 hi).2
    have hxS : x ∈ stdSimplex ℝ ι := hF.2.subset hxF
    have hle : x i ≤ 1 := by
      have := Finset.single_le_sum (fun j _ => hxS.1 j) (Finset.mem_univ i)
      linarith [hxS.2]
    rcases hle.lt_or_eq with hlt | heq
    · let y : ι → ℝ := fun j => if j = i then 0 else x j / (1 - x i)
      have h1 : 0 < 1 - x i := by linarith
      have hyS : y ∈ stdSimplex ℝ ι := by
        refine ⟨fun j => ?_, ?_⟩
        · dsimp only [y]
          split_ifs
          · exact le_rfl
          · exact div_nonneg (hxS.1 j) h1.le
        · have e : ∑ j : ι, y j = (∑ j ∈ Finset.univ.erase i, x j) / (1 - x i) := by
            rw [Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hyi : y i = 0 := by simp [y]
            rw [hyi, zero_add]
            exact Finset.sum_congr rfl fun j hj => by
              have hne : j ≠ i := Finset.ne_of_mem_erase hj
              simp [y, hne]
          rw [e]
          have hsum : ∑ j ∈ Finset.univ.erase i, x j = 1 - x i := by
            have := Finset.add_sum_erase _ x (Finset.mem_univ i)
            linarith [hxS.2]
          rw [hsum, div_self h1.ne']
      have hseg : x ∈ openSegment ℝ (Pi.single i (1 : ℝ)) y := by
        refine ⟨x i, 1 - x i, hxi, h1, by ring, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji; simp [y]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, if_neg hji,
            mul_zero, zero_add, y]
          exact mul_div_cancel₀ (x j) h1.ne'
      exact hF.2.2 (single_mem_stdSimplex ℝ i) hyS hxF hseg
    · have hxeq : x = Pi.single i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [heq]
        · simp only [Pi.single_apply, if_neg hji]
          have hsum : x i + x j ≤ 1 := by
            have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
            have hle' := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hxS.1 k)
            rw [Finset.sum_pair (Ne.symm hji)] at hle'
            linarith [hxS.2]
          linarith [hxS.1 j]
      rw [← hxeq]
      exact hxF
  refine ⟨A, Subset.antisymm ?_ ?_⟩
  · intro x hx
    refine ⟨hF.2.subset hx, fun i hi => ?_⟩
    have hnn := (hF.2.subset hx).1 i
    have hnot : ¬ (0 < x i) := fun hpos => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, x, hx, hpos⟩)
    linarith
  · rintro x ⟨hxS, hx0⟩
    have hsumA : ∑ i ∈ A, x i = 1 := by
      rw [← hxS.2]
      exact Finset.sum_subset (Finset.subset_univ A) fun i _ hi => hx0 i hi
    have hxeq : x = ∑ i ∈ A, x i • Pi.single i (1 : ℝ) := by
      ext j
      rw [Finset.sum_apply]
      by_cases hj : j ∈ A
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [Pi.single_apply, Ne.symm hij]
        · intro h; exact absurd hj h
      · rw [hx0 j hj]
        symm
        exact Finset.sum_eq_zero fun i hi => by
          have hne : j ≠ i := fun h => hj (h ▸ hi)
          simp [Pi.single_apply, hne]
    rw [hxeq]
    exact hF.1.sum_mem (fun i _ => hxS.1 i) hsumA (fun i hi => hsingle i hi)

theorem simplexFace_singleton [DecidableEq ι] (i : ι) :
    simplexFace ({i} : Finset ι) = {Pi.single i (1 : ℝ)} := by
  ext x
  constructor
  · rintro ⟨hx, hx0⟩
    rw [mem_singleton_iff]
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same]
      have hsum : ∑ k : ι, x k = x j := by
        rw [Finset.sum_eq_single j]
        · intro k _ hkj
          exact hx0 k (by simp [hkj])
        · intro h; exact absurd (Finset.mem_univ j) h
      linarith [hx.2]
    · simp [Pi.single_apply, hji, hx0 j (by simp [hji])]
  · rintro rfl
    refine ⟨single_mem_stdSimplex ℝ i, fun j hj => ?_⟩
    have hji : j ≠ i := by simpa using hj
    simp [Pi.single_apply, hji]

end SimplexFaces

section ProdFaces

variable {E : Type u} {E' : Type v} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

theorem isFace_prod {K : Set E} {L : Set E'} {F1 : Set E} {F2 : Set E'}
    (h1 : IsFace K F1) (h2 : IsFace L F2) : IsFace (K ×ˢ L) (F1 ×ˢ F2) := by
  refine ⟨h1.1.prod h2.1, prod_mono h1.2.subset h2.2.subset, ?_⟩
  rintro ⟨x1, x2⟩ ⟨hx1, hx2⟩ ⟨y1, y2⟩ ⟨hy1, hy2⟩ ⟨z1, z2⟩ ⟨hz1, hz2⟩ ⟨a, b, ha, hb, hab, heq⟩
  have h1' : a • x1 + b • y1 = z1 := congrArg Prod.fst heq
  have h2' : a • x2 + b • y2 = z2 := congrArg Prod.snd heq
  exact ⟨h1.2.2 hx1 hy1 hz1 ⟨a, b, ha, hb, hab, h1'⟩,
    h2.2.2 hx2 hy2 hz2 ⟨a, b, ha, hb, hab, h2'⟩⟩

theorem isFace_prod_decomp {K : Set E} {L : Set E'} {F : Set (E × E')}
    (hF : IsFace (K ×ˢ L) F) (hne : F.Nonempty) :
    ∃ F1 F2, IsFace K F1 ∧ IsFace L F2 ∧ F1.Nonempty ∧ F2.Nonempty ∧ F = F1 ×ˢ F2 := by
  let F1 := Prod.fst '' F
  let F2 := Prod.snd '' F
  have hne1 : F1.Nonempty := hne.image _
  have hne2 : F2.Nonempty := hne.image _
  have heq : F = F1 ×ˢ F2 := by
    apply Subset.antisymm
    · intro p hp
      exact ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    · rintro ⟨x, y⟩ ⟨⟨⟨x1, y1⟩, hp1, hx1⟩, ⟨⟨x2, y2⟩, hp2, hy2⟩⟩
      dsimp only at hx1 hy2
      subst x y
      have hmid : (1 / 2 : ℝ) • (x1, y1) + (1 / 2 : ℝ) • (x2, y2) ∈ F :=
        hF.1 hp1 hp2 (by norm_num) (by norm_num) (by norm_num)
      have hseg : (1 / 2 : ℝ) • (x1, y1) + (1 / 2 : ℝ) • (x2, y2) ∈
          openSegment ℝ (x1, y2) (x2, y1) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext <;> simp <;> abel
      have hxy : (x1, y2) ∈ K ×ˢ L := ⟨(hF.2.subset hp1).1, (hF.2.subset hp2).2⟩
      have hx2y1 : (x2, y1) ∈ K ×ˢ L := ⟨(hF.2.subset hp2).1, (hF.2.subset hp1).2⟩
      exact hF.2.2 hxy hx2y1 hmid hseg
  refine ⟨F1, F2, ?_, ?_, hne1, hne2, heq⟩
  · refine ⟨hF.1.linear_image (LinearMap.fst ℝ E E'), ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩; exact (hF.2.subset hp).1
    · intro x hx y hy z hz ⟨a, b, ha, hb, hab, hseg⟩
      obtain ⟨w, hw⟩ := hne2
      have hwL : w ∈ L := by
        obtain ⟨p, hp, rfl⟩ := hw; exact (hF.2.subset hp).2
      have hzw : (z, w) ∈ F := heq ▸ ⟨hz, hw⟩
      have hseg' : (z, w) ∈ openSegment ℝ (x, w) (y, w) := by
        refine ⟨a, b, ha, hb, hab, ?_⟩
        ext
        · exact hseg
        · show a • w + b • w = w
          rw [← add_smul, hab, one_smul]
      have hxw : (x, w) ∈ F := hF.2.2 ⟨hx, hwL⟩ ⟨hy, hwL⟩ hzw hseg'
      exact ⟨(x, w), hxw, rfl⟩
  · refine ⟨hF.1.linear_image (LinearMap.snd ℝ E E'), ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩; exact (hF.2.subset hp).2
    · intro x hx y hy z hz ⟨a, b, ha, hb, hab, hseg⟩
      obtain ⟨w, hw⟩ := hne1
      have hwK : w ∈ K := by
        obtain ⟨p, hp, rfl⟩ := hw; exact (hF.2.subset hp).1
      have hwz : (w, z) ∈ F := heq ▸ ⟨hw, hz⟩
      have hseg' : (w, z) ∈ openSegment ℝ (w, x) (w, y) := by
        refine ⟨a, b, ha, hb, hab, ?_⟩
        ext
        · show a • w + b • w = w
          rw [← add_smul, hab, one_smul]
        · exact hseg
      have hwx : (w, x) ∈ F := hF.2.2 ⟨hwK, hx⟩ ⟨hwK, hy⟩ hwz hseg'
      exact ⟨(w, x), hwx, rfl⟩

end ProdFaces

section Prod

variable {α : Type*} {β : Type*} [Fintype α] [Fintype β] (cA : α → ℝ) (cB : β → ℝ)

def T : Set (α ⊕ β → ℝ) :=
  {μ | μ ∈ stdSimplex ℝ (α ⊕ β) ∧
    ∑ a, cA a * μ (Sum.inl a) = ∑ b, cB b * μ (Sum.inr b)}

def sA (μ : α ⊕ β → ℝ) : ℝ := ∑ a, cA a * μ (Sum.inl a)

def NA (μ : α ⊕ β → ℝ) : (α → ℝ) × (β → ℝ) :=
  (fun a => cA a * μ (Sum.inl a), fun b => cB b * μ (Sum.inr b))

noncomputable def dB (w : (α → ℝ) × (β → ℝ)) : ℝ := ∑ a, w.1 a / cA a + ∑ b, w.2 b / cB b

noncomputable def NB (w : (α → ℝ) × (β → ℝ)) : α ⊕ β → ℝ :=
  Sum.elim (fun a => w.1 a / cA a) (fun b => w.2 b / cB b)

noncomputable def φT (μ : α ⊕ β → ℝ) : (α → ℝ) × (β → ℝ) := (sA cA μ)⁻¹ • NA cA cB μ

noncomputable def ψT (w : (α → ℝ) × (β → ℝ)) : α ⊕ β → ℝ := (dB cA cB w)⁻¹ • NB cA cB w

def Tface (A : Finset α) (B : Finset β) : Set (α ⊕ β → ℝ) :=
  {μ ∈ T cA cB | (∀ a ∉ A, μ (Sum.inl a) = 0) ∧ (∀ b ∉ B, μ (Sum.inr b) = 0)}

def Tdir (A : Finset α) (B : Finset β) : Submodule ℝ (α ⊕ β → ℝ) where
  carrier := {v | (∀ a ∉ A, v (Sum.inl a) = 0) ∧ (∀ b ∉ B, v (Sum.inr b) = 0) ∧
    (∑ i, v i = 0) ∧ (∑ a, cA a * v (Sum.inl a) = ∑ b, cB b * v (Sum.inr b))}
  add_mem' := by
    rintro u v ⟨huA, huB, hu0, hue⟩ ⟨hvA, hvB, hv0, hve⟩
    refine ⟨fun a ha => by simp [huA a ha, hvA a ha],
      fun b hb => by simp [huB b hb, hvB b hb], ?_, ?_⟩
    · show ∑ i, (u i + v i) = 0
      rw [Finset.sum_add_distrib, hu0, hv0, add_zero]
    · show ∑ a, cA a * (u (Sum.inl a) + v (Sum.inl a)) =
          ∑ b, cB b * (u (Sum.inr b) + v (Sum.inr b))
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hue, hve]
  zero_mem' := by simp
  smul_mem' := by
    rintro r v ⟨hvA, hvB, hv0, hve⟩
    refine ⟨fun a ha => by simp [hvA a ha], fun b hb => by simp [hvB b hb], ?_, ?_⟩
    · show ∑ i, r * v i = 0
      rw [← Finset.mul_sum, hv0, mul_zero]
    · show ∑ a, cA a * (r * v (Sum.inl a)) = ∑ b, cB b * (r * v (Sum.inr b))
      have e1 : ∀ a, cA a * (r * v (Sum.inl a)) = r * (cA a * v (Sum.inl a)) := fun _ => by ring
      have e2 : ∀ b, cB b * (r * v (Sum.inr b)) = r * (cB b * v (Sum.inr b)) := fun _ => by ring
      simp_rw [e1, e2, ← Finset.mul_sum]
      rw [hve]

variable {cA cB}

theorem T_convex : Convex ℝ (T cA cB) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex ℝ _ hx.1 hy.1 ha hb hab, ?_⟩
  have e1 : ∑ i, cA i * (a • x + b • y) (Sum.inl i)
      = a * ∑ i, cA i * x (Sum.inl i) + b * ∑ i, cA i * y (Sum.inl i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  have e2 : ∑ i, cB i * (a • x + b • y) (Sum.inr i)
      = a * ∑ i, cB i * x (Sum.inr i) + b * ∑ i, cB i * y (Sum.inr i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  show ∑ i, cA i * (a • x + b • y) (Sum.inl i) = ∑ i, cB i * (a • x + b • y) (Sum.inr i)
  rw [e1, e2, hx.2, hy.2]

theorem sA_pos (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b) {μ : α ⊕ β → ℝ} (hμ : μ ∈ T cA cB) :
    0 < sA cA μ := by
  obtain ⟨⟨h0, h1⟩, heq⟩ := hμ
  have hnn : 0 ≤ sA cA μ := Finset.sum_nonneg fun a _ => mul_nonneg (hA a).le (h0 _)
  rcases hnn.lt_or_eq with h | h
  · exact h
  exfalso
  have hz : ∑ a, cA a * μ (Sum.inl a) = 0 := h.symm
  have hz' : ∑ b, cB b * μ (Sum.inr b) = 0 := by rw [← heq]; exact hz
  have ha : ∀ a, μ (Sum.inl a) = 0 := by
    intro a
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (hA a).le (h0 (Sum.inl a)))).1 hz a (Finset.mem_univ a)
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (hA a).ne'
    · exact h'
  have hb : ∀ b, μ (Sum.inr b) = 0 := by
    intro b
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => mul_nonneg (hB b).le (h0 (Sum.inr b)))).1 hz' b (Finset.mem_univ b)
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (hB b).ne'
    · exact h'
  rw [Fintype.sum_sum_type] at h1
  simp [ha, hb] at h1

theorem dB_pos (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b) {w : (α → ℝ) × (β → ℝ)}
    (hw : w ∈ stdSimplex ℝ α ×ˢ stdSimplex ℝ β) : 0 < dB cA cB w := by
  obtain ⟨⟨h0, h1⟩, ⟨h0', -⟩⟩ := hw
  have h2 : 0 ≤ ∑ b, w.2 b / cB b := Finset.sum_nonneg fun b _ => div_nonneg (h0' b) (hB b).le
  have h3 : 0 < ∑ a, w.1 a / cA a := by
    have hnn : 0 ≤ ∑ a, w.1 a / cA a := Finset.sum_nonneg fun a _ => div_nonneg (h0 a) (hA a).le
    rcases hnn.lt_or_eq with h | h
    · exact h
    exfalso
    have ha : ∀ a, w.1 a = 0 := by
      intro a
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => div_nonneg (h0 a) (hA a).le)).1 h.symm a (Finset.mem_univ a)
      rcases div_eq_zero_iff.1 this with h' | h'
      · exact h'
      · exact absurd h' (hA a).ne'
    simp [ha] at h1
  unfold dB
  linarith

theorem φT_mem (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b) {μ : α ⊕ β → ℝ} (hμ : μ ∈ T cA cB) :
    φT cA cB μ ∈ stdSimplex ℝ α ×ˢ stdSimplex ℝ β := by
  have hs := sA_pos hA hB hμ
  obtain ⟨⟨h0, -⟩, heq⟩ := hμ
  refine ⟨⟨fun a => ?_, ?_⟩, ⟨fun b => ?_, ?_⟩⟩
  · show 0 ≤ (sA cA μ)⁻¹ * (cA a * μ (Sum.inl a))
    exact mul_nonneg (inv_nonneg.2 hs.le) (mul_nonneg (hA a).le (h0 _))
  · show ∑ a, (sA cA μ)⁻¹ * (cA a * μ (Sum.inl a)) = 1
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  · show 0 ≤ (sA cA μ)⁻¹ * (cB b * μ (Sum.inr b))
    exact mul_nonneg (inv_nonneg.2 hs.le) (mul_nonneg (hB b).le (h0 _))
  · show ∑ b, (sA cA μ)⁻¹ * (cB b * μ (Sum.inr b)) = 1
    rw [← Finset.mul_sum, ← heq]
    exact inv_mul_cancel₀ hs.ne'

theorem sA_ψT (hA : ∀ a, 0 < cA a) {w : (α → ℝ) × (β → ℝ)}
    (hw : w ∈ stdSimplex ℝ α ×ˢ stdSimplex ℝ β) :
    sA cA (ψT cA cB w) = (dB cA cB w)⁻¹ := by
  obtain ⟨⟨-, h1⟩, -⟩ := hw
  show ∑ a, cA a * ((dB cA cB w)⁻¹ * (w.1 a / cA a)) = _
  have : ∀ a, cA a * ((dB cA cB w)⁻¹ * (w.1 a / cA a)) = (dB cA cB w)⁻¹ * w.1 a := by
    intro a
    have := (hA a).ne'
    field_simp
  simp_rw [this]
  rw [← Finset.mul_sum, h1, mul_one]

theorem ψT_mem (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b) {w : (α → ℝ) × (β → ℝ)}
    (hw : w ∈ stdSimplex ℝ α ×ˢ stdSimplex ℝ β) : ψT cA cB w ∈ T cA cB := by
  have hd := dB_pos hA hB hw
  have hs := sA_ψT (cB := cB) hA hw
  obtain ⟨⟨h0, -⟩, ⟨h0', h1'⟩⟩ := hw
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (a | b)
    · show 0 ≤ (dB cA cB w)⁻¹ * (w.1 a / cA a)
      exact mul_nonneg (inv_nonneg.2 hd.le) (div_nonneg (h0 a) (hA a).le)
    · show 0 ≤ (dB cA cB w)⁻¹ * (w.2 b / cB b)
      exact mul_nonneg (inv_nonneg.2 hd.le) (div_nonneg (h0' b) (hB b).le)
  · rw [Fintype.sum_sum_type]
    show ∑ a, (dB cA cB w)⁻¹ * (w.1 a / cA a) + ∑ b, (dB cA cB w)⁻¹ * (w.2 b / cB b) = 1
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    exact inv_mul_cancel₀ hd.ne'
  · show sA cA (ψT cA cB w) = ∑ b, cB b * ((dB cA cB w)⁻¹ * (w.2 b / cB b))
    rw [hs]
    have : ∀ b, cB b * ((dB cA cB w)⁻¹ * (w.2 b / cB b)) = (dB cA cB w)⁻¹ * w.2 b := by
      intro b
      have := (hB b).ne'
      field_simp
    simp_rw [this]
    rw [← Finset.mul_sum, h1', mul_one]

theorem dB_φT (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b) {μ : α ⊕ β → ℝ} (hμ : μ ∈ T cA cB) :
    dB cA cB (φT cA cB μ) = (sA cA μ)⁻¹ := by
  obtain ⟨⟨-, h1⟩, -⟩ := hμ
  show ∑ a, (sA cA μ)⁻¹ * (cA a * μ (Sum.inl a)) / cA a
    + ∑ b, (sA cA μ)⁻¹ * (cB b * μ (Sum.inr b)) / cB b = _
  have e1 : ∀ a, (sA cA μ)⁻¹ * (cA a * μ (Sum.inl a)) / cA a = (sA cA μ)⁻¹ * μ (Sum.inl a) := by
    intro a
    have := (hA a).ne'
    field_simp
  have e2 : ∀ b, (sA cA μ)⁻¹ * (cB b * μ (Sum.inr b)) / cB b = (sA cA μ)⁻¹ * μ (Sum.inr b) := by
    intro b
    have := (hB b).ne'
    field_simp
  simp_rw [e1, e2]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Fintype.sum_sum_type, h1, mul_one]

theorem ψT_φT (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b) {μ : α ⊕ β → ℝ} (hμ : μ ∈ T cA cB) :
    ψT cA cB (φT cA cB μ) = μ := by
  have hs := sA_pos hA hB hμ
  unfold ψT
  rw [dB_φT hA hB hμ]
  ext i
  rcases i with a | b
  · show (sA cA μ)⁻¹⁻¹ * ((sA cA μ)⁻¹ * (cA a * μ (Sum.inl a)) / cA a) = _
    have := (hA a).ne'
    field_simp
  · show (sA cA μ)⁻¹⁻¹ * ((sA cA μ)⁻¹ * (cB b * μ (Sum.inr b)) / cB b) = _
    have := (hB b).ne'
    field_simp

theorem φT_ψT (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b) {w : (α → ℝ) × (β → ℝ)}
    (hw : w ∈ stdSimplex ℝ α ×ˢ stdSimplex ℝ β) :
    φT cA cB (ψT cA cB w) = w := by
  have hd := dB_pos hA hB hw
  unfold φT
  rw [sA_ψT hA hw]
  ext i
  · show (dB cA cB w)⁻¹⁻¹ * (cA i * ((dB cA cB w)⁻¹ * (w.1 i / cA i))) = _
    have := (hA i).ne'
    field_simp
  · show (dB cA cB w)⁻¹⁻¹ * (cB i * ((dB cA cB w)⁻¹ * (w.2 i / cB i))) = _
    have := (hB i).ne'
    field_simp

noncomputable def T_faceIso (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b) :
    {F : Set (α ⊕ β → ℝ) // IsFace (T cA cB) F} ≃o
      {G : Set ((α → ℝ) × (β → ℝ)) // IsFace (stdSimplex ℝ α ×ˢ stdSimplex ℝ β) G} := by
  have hNA : ∀ (a b : ℝ) (x y : α ⊕ β → ℝ),
      NA cA cB (a • x + b • y) = a • NA cA cB x + b • NA cA cB y := by
    intro a b x y
    ext i <;> simp [NA] <;> ring
  have hsA : ∀ (a b : ℝ) (x y : α ⊕ β → ℝ),
      sA cA (a • x + b • y) = a * sA cA x + b * sA cA y := by
    intro a b x y
    unfold sA
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  have hNB : ∀ (a b : ℝ) (x y : (α → ℝ) × (β → ℝ)),
      NB cA cB (a • x + b • y) = a • NB cA cB x + b • NB cA cB y := by
    intro a b x y
    ext i
    rcases i with i | i <;> simp [NB] <;> ring
  have hdB : ∀ (a b : ℝ) (x y : (α → ℝ) × (β → ℝ)),
      dB cA cB (a • x + b • y) = a * dB cA cB x + b * dB cA cB y := by
    intro a b x y
    unfold dB
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have e1 : ∑ i, (a • x + b • y).1 i / cA i = ∑ i, a * (x.1 i / cA i) + ∑ i, b * (y.1 i / cA i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    have e2 : ∑ i, (a • x + b • y).2 i / cB i = ∑ i, a * (x.2 i / cB i) + ∑ i, b * (y.2 i / cB i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    rw [e1, e2]
    ring
  refine combEquivIso_of (φT cA cB) (ψT cA cB)
    T_convex ((convex_stdSimplex ℝ α).prod (convex_stdSimplex ℝ β))
    (fun _ h => φT_mem hA hB h) (fun _ h => ψT_mem hA hB h)
    (fun _ h => ψT_φT hA hB h) (fun _ h => φT_ψT hA hB h) ?_ ?_
  · intro x hx y hy z hz
    exact proj_seg (NA cA cB) (sA cA) hNA hsA (sA_pos hA hB hx) (sA_pos hA hB hy) hz
  · intro x hx y hy z hz
    exact proj_seg (NB cA cB) (dB cA cB) hNB hdB (dB_pos hA hB hx) (dB_pos hA hB hy) hz

theorem T_combEquiv (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b) :
    CombEquiv (T cA cB) (stdSimplex ℝ α ×ˢ stdSimplex ℝ β) :=
  ⟨T_faceIso hA hB⟩

theorem ψT_image_simplexFace (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b)
    (A : Finset α) (B : Finset β) :
    ψT cA cB '' (simplexFace A ×ˢ simplexFace B) = Tface cA cB A B := by
  ext μ
  constructor
  · rintro ⟨w, ⟨⟨hw1, hw10⟩, ⟨hw2, hw20⟩⟩, rfl⟩
    refine ⟨ψT_mem hA hB ⟨hw1, hw2⟩, fun a ha => ?_, fun b hb => ?_⟩
    · show (dB cA cB w)⁻¹ * (w.1 a / cA a) = 0
      rw [hw10 a ha]; simp
    · show (dB cA cB w)⁻¹ * (w.2 b / cB b) = 0
      rw [hw20 b hb]; simp
  · rintro ⟨hμT, hμA, hμB⟩
    refine ⟨φT cA cB μ, ⟨⟨(φT_mem hA hB hμT).1, fun a ha => ?_⟩,
      ⟨(φT_mem hA hB hμT).2, fun b hb => ?_⟩⟩, ψT_φT hA hB hμT⟩
    · show (sA cA μ)⁻¹ * (cA a * μ (Sum.inl a)) = 0
      rw [hμA a ha]; simp
    · show (sA cA μ)⁻¹ * (cB b * μ (Sum.inr b)) = 0
      rw [hμB b hb]; simp

theorem Tface_isFace (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b) (A : Finset α) (B : Finset β) :
    IsFace (T cA cB) (Tface cA cB A B) := by
  rw [← ψT_image_simplexFace hA hB A B]
  exact ((T_faceIso hA hB).symm ⟨simplexFace A ×ˢ simplexFace B,
    isFace_prod (simplexFace_isFace A) (simplexFace_isFace B)⟩).2

theorem Tface_nonempty_iff (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b)
    (A : Finset α) (B : Finset β) :
    (Tface cA cB A B).Nonempty ↔ A.Nonempty ∧ B.Nonempty := by
  rw [← ψT_image_simplexFace hA hB A B, image_nonempty, prod_nonempty_iff,
    simplexFace_nonempty_iff, simplexFace_nonempty_iff]

theorem Tface_eq_of_isFace (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b)
    {F : Set (α ⊕ β → ℝ)} (hF : IsFace (T cA cB) F) (hne : F.Nonempty) :
    ∃ A : Finset α, ∃ B : Finset β, A.Nonempty ∧ B.Nonempty ∧ F = Tface cA cB A B := by
  let G := (T_faceIso hA hB) ⟨F, hF⟩
  have hGne : G.1.Nonempty := hne.image _
  obtain ⟨F1, F2, hF1, hF2, hne1, hne2, hGeq⟩ := isFace_prod_decomp G.2 hGne
  obtain ⟨A, rfl⟩ := eq_simplexFace_of_isFace hF1
  obtain ⟨B, rfl⟩ := eq_simplexFace_of_isFace hF2
  refine ⟨A, B, (simplexFace_nonempty_iff A).1 hne1, (simplexFace_nonempty_iff B).1 hne2, ?_⟩
  have hinv := congrArg Subtype.val ((T_faceIso hA hB).left_inv ⟨F, hF⟩)
  change ψT cA cB '' G.1 = F at hinv
  rw [hGeq, ψT_image_simplexFace hA hB A B] at hinv
  exact hinv.symm

theorem Tface_eq_iff (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b)
    {A A' : Finset α} {B B' : Finset β}
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hA'ne : A'.Nonempty) (hB'ne : B'.Nonempty) :
    Tface cA cB A B = Tface cA cB A' B' ↔ A = A' ∧ B = B' := by
  constructor
  · intro heq
    have hG : simplexFace A ×ˢ simplexFace B = simplexFace A' ×ˢ simplexFace B' := by
      have h1 : φT cA cB '' Tface cA cB A B = simplexFace A ×ˢ simplexFace B := by
        have := congrArg Subtype.val ((T_faceIso hA hB).right_inv
          ⟨simplexFace A ×ˢ simplexFace B, isFace_prod (simplexFace_isFace A) (simplexFace_isFace B)⟩)
        simpa [T_faceIso, combEquivIso_of, ψT_image_simplexFace hA hB A B] using this
      have h2 : φT cA cB '' Tface cA cB A' B' = simplexFace A' ×ˢ simplexFace B' := by
        have := congrArg Subtype.val ((T_faceIso hA hB).right_inv
          ⟨simplexFace A' ×ˢ simplexFace B', isFace_prod (simplexFace_isFace A') (simplexFace_isFace B')⟩)
        simpa [T_faceIso, combEquivIso_of, ψT_image_simplexFace hA hB A' B'] using this
      rw [← h1, heq, h2]
    have hsub1 : simplexFace A ⊆ simplexFace A' ∧ simplexFace B ⊆ simplexFace B' := by
      have hprod : simplexFace A ×ˢ simplexFace B ⊆ simplexFace A' ×ˢ simplexFace B' := hG.subset
      have h1ne := (simplexFace_nonempty_iff A).2 hAne
      have h2ne := (simplexFace_nonempty_iff B).2 hBne
      exact ⟨fun x hx => (hprod (show (x, h2ne.some) ∈ simplexFace A ×ˢ simplexFace B from ⟨hx, h2ne.some_mem⟩)).1,
        fun y hy => (hprod (show (h1ne.some, y) ∈ simplexFace A ×ˢ simplexFace B from ⟨h1ne.some_mem, hy⟩)).2⟩
    have hsub2 : simplexFace A' ⊆ simplexFace A ∧ simplexFace B' ⊆ simplexFace B := by
      have hprod : simplexFace A' ×ˢ simplexFace B' ⊆ simplexFace A ×ˢ simplexFace B := hG.symm.subset
      have h1ne := (simplexFace_nonempty_iff A').2 hA'ne
      have h2ne := (simplexFace_nonempty_iff B').2 hB'ne
      exact ⟨fun x hx => (hprod (show (x, h2ne.some) ∈ simplexFace A' ×ˢ simplexFace B' from ⟨hx, h2ne.some_mem⟩)).1,
        fun y hy => (hprod (show (h1ne.some, y) ∈ simplexFace A' ×ˢ simplexFace B' from ⟨h1ne.some_mem, hy⟩)).2⟩
    exact ⟨Finset.Subset.antisymm (simplexFace_subset_iff.1 hsub1.1) (simplexFace_subset_iff.1 hsub2.1),
      Finset.Subset.antisymm (simplexFace_subset_iff.1 hsub1.2) (simplexFace_subset_iff.1 hsub2.2)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem vectorSpan_Tface_eq (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b)
    {A : Finset α} {B : Finset β} (hAne : A.Nonempty) (hBne : B.Nonempty) :
    vectorSpan ℝ (Tface cA cB A B) = Tdir cA cB A B := by
  classical
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨μ, ⟨⟨⟨-, hμ1⟩, hμeq⟩, hμA, hμB⟩, ν, ⟨⟨⟨-, hν1⟩, hνeq⟩, hνA, hνB⟩, rfl⟩
    refine ⟨fun a ha => ?_, fun b hb => ?_, ?_, ?_⟩
    · show μ (Sum.inl a) - ν (Sum.inl a) = 0
      rw [hμA a ha, hνA a ha, sub_self]
    · show μ (Sum.inr b) - ν (Sum.inr b) = 0
      rw [hμB b hb, hνB b hb, sub_self]
    · show ∑ i, (μ i - ν i) = 0
      rw [Finset.sum_sub_distrib, hμ1, hν1, sub_self]
    · show ∑ a, cA a * (μ (Sum.inl a) - ν (Sum.inl a)) =
          ∑ b, cB b * (μ (Sum.inr b) - ν (Sum.inr b))
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hμeq, hνeq]
  · intro v hv
    let w0 : (α → ℝ) × (β → ℝ) :=
      (fun a => if a ∈ A then (A.card : ℝ)⁻¹ else 0,
       fun b => if b ∈ B then (B.card : ℝ)⁻¹ else 0)
    have hApos : (0 : ℝ) < A.card := Nat.cast_pos.2 hAne.card_pos
    have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.2 hBne.card_pos
    have hw0 : w0 ∈ simplexFace A ×ˢ simplexFace B := by
      refine ⟨⟨⟨fun a => ?_, ?_⟩, fun a ha => ?_⟩, ⟨⟨fun b => ?_, ?_⟩, fun b hb => ?_⟩⟩
      · dsimp only [w0]; split_ifs <;> positivity
      · dsimp only [w0]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ hApos.ne'
      · dsimp only [w0]; rw [if_neg ha]
      · dsimp only [w0]; split_ifs <;> positivity
      · dsimp only [w0]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ hBpos.ne'
      · dsimp only [w0]; rw [if_neg hb]
    let μ0 : α ⊕ β → ℝ := ψT cA cB w0
    have hμ0 : μ0 ∈ Tface cA cB A B := by
      rw [← ψT_image_simplexFace hA hB A B]
      exact ⟨w0, hw0, rfl⟩
    have hd0 : 0 < dB cA cB w0 := dB_pos hA hB ⟨hw0.1.1, hw0.2.1⟩
    let S : Finset (α ⊕ β) := A.image Sum.inl ∪ B.image Sum.inr
    have hSne : S.Nonempty := (hAne.image Sum.inl).mono Finset.subset_union_left
    have hμ0pos : ∀ i ∈ S, 0 < μ0 i := by
      intro i hi
      rcases Finset.mem_union.1 hi with h1 | h2
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
        show 0 < (dB cA cB w0)⁻¹ * (w0.1 a / cA a)
        have hwa : w0.1 a = (A.card : ℝ)⁻¹ := if_pos ha
        rw [hwa]
        have := hA a
        positivity
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h2
        show 0 < (dB cA cB w0)⁻¹ * (w0.2 b / cB b)
        have hwb : w0.2 b = (B.card : ℝ)⁻¹ := if_pos hb
        rw [hwb]
        have := hB b
        positivity
    let m0 : ℝ := S.inf' hSne μ0
    have hm0 : 0 < m0 := (Finset.lt_inf'_iff hSne).2 hμ0pos
    let M : ℝ := 1 + ∑ i : α ⊕ β, |v i|
    have hM : 0 < M := by
      have : 0 ≤ ∑ i : α ⊕ β, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    let ε : ℝ := m0 / M
    have hε : 0 < ε := div_pos hm0 hM
    have hμ1 : μ0 + ε • v ∈ Tface cA cB A B := by
      obtain ⟨⟨⟨-, hμ0_sum⟩, hμ0_eq⟩, hμ0A, hμ0B⟩ := hμ0
      obtain ⟨hvA, hvB, hv0, hveq⟩ := hv
      refine ⟨⟨⟨fun i => ?_, ?_⟩, ?_⟩, fun a ha => ?_, fun b hb => ?_⟩
      · show 0 ≤ μ0 i + ε * v i
        by_cases hiS : i ∈ S
        · have hle_m : m0 ≤ μ0 i := Finset.inf'_le μ0 hiS
          have hle_M : |v i| ≤ M := by
            have h1 : |v i| ≤ ∑ j : α ⊕ β, |v j| :=
              Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
            linarith
          have hbound : ε * |v i| ≤ m0 := by
            dsimp only [ε]
            rw [div_mul_eq_mul_div, div_le_iff₀ hM]
            exact mul_le_mul_of_nonneg_left hle_M hm0.le
          have hneg : -(ε * |v i|) ≤ ε * v i := by
            have := neg_abs_le (v i)
            nlinarith
          linarith
        · rcases i with a | b
          · have ha : a ∉ A := fun ha => hiS (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
            rw [hμ0A a ha, hvA a ha]; simp
          · have hb : b ∉ B := fun hb => hiS (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
            rw [hμ0B b hb, hvB b hb]; simp
      · show ∑ i, (μ0 i + ε * v i) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμ0_sum, hv0, mul_zero, add_zero]
      · show ∑ a, cA a * (μ0 (Sum.inl a) + ε * v (Sum.inl a)) =
            ∑ b, cB b * (μ0 (Sum.inr b) + ε * v (Sum.inr b))
        have e1 : ∀ a, cA a * (μ0 (Sum.inl a) + ε * v (Sum.inl a)) =
            cA a * μ0 (Sum.inl a) + ε * (cA a * v (Sum.inl a)) := fun _ => by ring
        have e2 : ∀ b, cB b * (μ0 (Sum.inr b) + ε * v (Sum.inr b)) =
            cB b * μ0 (Sum.inr b) + ε * (cB b * v (Sum.inr b)) := fun _ => by ring
        simp_rw [e1, e2, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hμ0_eq, hveq]
      · show μ0 (Sum.inl a) + ε * v (Sum.inl a) = 0
        rw [hμ0A a ha, hvA a ha]; simp
      · show μ0 (Sum.inr b) + ε * v (Sum.inr b) = 0
        rw [hμ0B b hb, hvB b hb]; simp
    have hεv : ε • v ∈ vectorSpan ℝ (Tface cA cB A B) := by
      have := vsub_mem_vectorSpan ℝ hμ1 hμ0
      simpa [vsub_eq_sub] using this
    have hv' := Submodule.smul_mem _ ε⁻¹ hεv
    rwa [inv_smul_smul₀ hε.ne'] at hv'

theorem finrank_Tdir (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b)
    {A : Finset α} {B : Finset β} (hAne : A.Nonempty) (hBne : B.Nonempty) :
    Module.finrank ℝ (Tdir cA cB A B) = A.card + B.card - 2 := by
  classical
  let EAB := ({a // a ∈ A} ⊕ {b // b ∈ B}) → ℝ
  let Φ : EAB →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun u => (∑ i, u i,
        (∑ a : {a // a ∈ A}, cA a.1 * u (Sum.inl a)) -
          (∑ b : {b // b ∈ B}, cB b.1 * u (Sum.inr b)))
      map_add' := by
        intro u v
        ext
        · show ∑ i, (u i + v i) = ∑ i, u i + ∑ i, v i
          exact Finset.sum_add_distrib
        · show (∑ a : {a // a ∈ A}, cA a.1 * (u (Sum.inl a) + v (Sum.inl a))) -
              (∑ b : {b // b ∈ B}, cB b.1 * (u (Sum.inr b) + v (Sum.inr b))) =
              ((∑ a : {a // a ∈ A}, cA a.1 * u (Sum.inl a)) -
                ∑ b : {b // b ∈ B}, cB b.1 * u (Sum.inr b)) +
              ((∑ a : {a // a ∈ A}, cA a.1 * v (Sum.inl a)) -
                ∑ b : {b // b ∈ B}, cB b.1 * v (Sum.inr b))
          simp_rw [mul_add, Finset.sum_add_distrib]
          ring
      map_smul' := by
        intro r u
        ext
        · show ∑ i, r * u i = r * ∑ i, u i
          rw [← Finset.mul_sum]
        · show (∑ a : {a // a ∈ A}, cA a.1 * (r * u (Sum.inl a))) -
              (∑ b : {b // b ∈ B}, cB b.1 * (r * u (Sum.inr b))) =
              r * ((∑ a : {a // a ∈ A}, cA a.1 * u (Sum.inl a)) -
                ∑ b : {b // b ∈ B}, cB b.1 * u (Sum.inr b))
          have e1 : ∀ a : {a // a ∈ A}, cA a.1 * (r * u (Sum.inl a)) = r * (cA a.1 * u (Sum.inl a)) :=
            fun _ => by ring
          have e2 : ∀ b : {b // b ∈ B}, cB b.1 * (r * u (Sum.inr b)) = r * (cB b.1 * u (Sum.inr b)) :=
            fun _ => by ring
          simp_rw [e1, e2, ← Finset.mul_sum]
          ring }
  have hsurj : Function.Surjective Φ := by
    rintro ⟨r, s⟩
    obtain ⟨a0, ha0⟩ := hAne
    obtain ⟨b0, hb0⟩ := hBne
    have hden : cA a0 + cB b0 ≠ 0 := (add_pos (hA a0) (hB b0)).ne'
    let x : ℝ := (cB b0 * r + s) / (cA a0 + cB b0)
    let y : ℝ := (cA a0 * r - s) / (cA a0 + cB b0)
    let u : EAB := fun i =>
      if i = Sum.inl ⟨a0, ha0⟩ then x else if i = Sum.inr ⟨b0, hb0⟩ then y else 0
    refine ⟨u, ?_⟩
    ext
    · show ∑ i, u i = r
      rw [Fintype.sum_sum_type]
      have hs1 : ∑ a : {a // a ∈ A}, u (Sum.inl a) = x := by
        rw [Finset.sum_eq_single ⟨a0, ha0⟩]
        · simp [u]
        · intro a _ hne
          have h1 : (Sum.inl a : {a // a ∈ A} ⊕ {b // b ∈ B}) ≠ Sum.inl ⟨a0, ha0⟩ :=
            fun h => hne (Sum.inl.inj h)
          simp [u, h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : ∑ b : {b // b ∈ B}, u (Sum.inr b) = y := by
        rw [Finset.sum_eq_single ⟨b0, hb0⟩]
        · simp [u]
        · intro b _ hne
          have h1 : (Sum.inr b : {a // a ∈ A} ⊕ {b // b ∈ B}) ≠ Sum.inr ⟨b0, hb0⟩ :=
            fun h => hne (Sum.inr.inj h)
          simp [u, h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs1, hs2]
      dsimp only [x, y]
      field_simp
      ring
    · show (∑ a : {a // a ∈ A}, cA a.1 * u (Sum.inl a)) -
          (∑ b : {b // b ∈ B}, cB b.1 * u (Sum.inr b)) = s
      have e1 : ∑ a : {a // a ∈ A}, cA a.1 * u (Sum.inl a) = cA a0 * x := by
        rw [Finset.sum_eq_single ⟨a0, ha0⟩]
        · simp [u]
        · intro a _ hne
          have h1 : (Sum.inl a : {a // a ∈ A} ⊕ {b // b ∈ B}) ≠ Sum.inl ⟨a0, ha0⟩ :=
            fun h => hne (Sum.inl.inj h)
          simp [u, h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      have e2 : ∑ b : {b // b ∈ B}, cB b.1 * u (Sum.inr b) = cB b0 * y := by
        rw [Finset.sum_eq_single ⟨b0, hb0⟩]
        · simp [u]
        · intro b _ hne
          have h1 : (Sum.inr b : {a // a ∈ A} ⊕ {b // b ∈ B}) ≠ Sum.inr ⟨b0, hb0⟩ :=
            fun h => hne (Sum.inr.inj h)
          simp [u, h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [e1, e2]
      dsimp only [x, y]
      field_simp
      ring
  let extFn : EAB → α ⊕ β → ℝ := fun u i =>
    match i with
    | Sum.inl a => if h : a ∈ A then u (Sum.inl ⟨a, h⟩) else 0
    | Sum.inr b => if h : b ∈ B then u (Sum.inr ⟨b, h⟩) else 0
  let resFn : (α ⊕ β → ℝ) → EAB := fun v i =>
    match i with
    | Sum.inl a => v (Sum.inl a.1)
    | Sum.inr b => v (Sum.inr b.1)
  have hkerEquiv : LinearMap.ker Φ ≃ₗ[ℝ] Tdir cA cB A B :=
    { toFun := fun ⟨u, hu⟩ => ⟨extFn u, by
        rw [LinearMap.mem_ker, Prod.ext_iff] at hu
        obtain ⟨hu1, hu2⟩ := hu
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_zero, Prod.snd_zero] at hu1 hu2
        refine ⟨fun a ha => by simp [extFn, ha], fun b hb => by simp [extFn, hb], ?_, ?_⟩
        · rw [Fintype.sum_sum_type]
          rw [Fintype.sum_sum_type] at hu1
          have h1 : ∑ a : α, extFn u (Sum.inl a) = ∑ a : {a // a ∈ A}, u (Sum.inl a) := by
            rw [← Finset.sum_subset (Finset.subset_univ A) (fun a _ ha => by simp [extFn, ha]),
              ← Finset.sum_coe_sort A]
            exact Finset.sum_congr rfl fun a _ => dif_pos a.2
          have h2 : ∑ b : β, extFn u (Sum.inr b) = ∑ b : {b // b ∈ B}, u (Sum.inr b) := by
            rw [← Finset.sum_subset (Finset.subset_univ B) (fun b _ hb => by simp [extFn, hb]),
              ← Finset.sum_coe_sort B]
            exact Finset.sum_congr rfl fun b _ => dif_pos b.2
          rw [h1, h2, hu1]
        · have h1 : ∑ a : α, cA a * extFn u (Sum.inl a) = ∑ a : {a // a ∈ A}, cA a.1 * u (Sum.inl a) := by
            rw [← Finset.sum_subset (Finset.subset_univ A) (fun a _ ha => by simp [extFn, ha]),
              ← Finset.sum_coe_sort A]
            exact Finset.sum_congr rfl fun a _ => by simp [extFn, a.2]
          have h2 : ∑ b : β, cB b * extFn u (Sum.inr b) = ∑ b : {b // b ∈ B}, cB b.1 * u (Sum.inr b) := by
            rw [← Finset.sum_subset (Finset.subset_univ B) (fun b _ hb => by simp [extFn, hb]),
              ← Finset.sum_coe_sort B]
            exact Finset.sum_congr rfl fun b _ => by simp [extFn, b.2]
          rw [h1, h2]
          linarith⟩
      invFun := fun ⟨v, hv⟩ => ⟨resFn v, by
        obtain ⟨hvA, hvB, hv0, hveq⟩ := hv
        rw [LinearMap.mem_ker, Prod.ext_iff]
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_zero, Prod.snd_zero]
        have h1 : ∑ a : {a // a ∈ A}, resFn v (Sum.inl a) = ∑ a : α, v (Sum.inl a) := by
          dsimp only [resFn]
          rw [Finset.sum_coe_sort A (fun a => v (Sum.inl a))]
          exact Finset.sum_subset (Finset.subset_univ A) fun a _ ha => hvA a ha
        have h2 : ∑ b : {b // b ∈ B}, resFn v (Sum.inr b) = ∑ b : β, v (Sum.inr b) := by
          dsimp only [resFn]
          rw [Finset.sum_coe_sort B (fun b => v (Sum.inr b))]
          exact Finset.sum_subset (Finset.subset_univ B) fun b _ hb => hvB b hb
        have h3 : ∑ a : {a // a ∈ A}, cA a.1 * resFn v (Sum.inl a) = ∑ a : α, cA a * v (Sum.inl a) := by
          dsimp only [resFn]
          rw [Finset.sum_coe_sort A (fun a => cA a * v (Sum.inl a))]
          exact Finset.sum_subset (Finset.subset_univ A) fun a _ ha => by rw [hvA a ha, mul_zero]
        have h4 : ∑ b : {b // b ∈ B}, cB b.1 * resFn v (Sum.inr b) = ∑ b : β, cB b * v (Sum.inr b) := by
          dsimp only [resFn]
          rw [Finset.sum_coe_sort B (fun b => cB b * v (Sum.inr b))]
          exact Finset.sum_subset (Finset.subset_univ B) fun b _ hb => by rw [hvB b hb, mul_zero]
        constructor
        · rw [Fintype.sum_sum_type, h1, h2, ← Fintype.sum_sum_type, hv0]
        · rw [h3, h4, hveq, sub_self]⟩
      map_add' := by
        rintro ⟨u, -⟩ ⟨w, -⟩
        apply Subtype.ext
        funext i
        rcases i with a | b
        · show extFn (u + w) (Sum.inl a) = extFn u (Sum.inl a) + extFn w (Sum.inl a)
          dsimp only [extFn]
          split_ifs
          · rfl
          · simp
        · show extFn (u + w) (Sum.inr b) = extFn u (Sum.inr b) + extFn w (Sum.inr b)
          dsimp only [extFn]
          split_ifs
          · rfl
          · simp
      map_smul' := by
        rintro r ⟨u, -⟩
        apply Subtype.ext
        funext i
        rcases i with a | b
        · show extFn (r • u) (Sum.inl a) = r * extFn u (Sum.inl a)
          dsimp only [extFn]
          split_ifs
          · rfl
          · simp
        · show extFn (r • u) (Sum.inr b) = r * extFn u (Sum.inr b)
          dsimp only [extFn]
          split_ifs
          · rfl
          · simp
      left_inv := by
        rintro ⟨u, -⟩
        apply Subtype.ext
        funext i
        rcases i with ⟨a, ha⟩ | ⟨b, hb⟩
        · simp [resFn, extFn, ha]
        · simp [resFn, extFn, hb]
      right_inv := by
        rintro ⟨v, hv⟩
        apply Subtype.ext
        funext i
        rcases i with a | b
        · dsimp only [extFn, resFn]
          split_ifs with ha
          · rfl
          · exact (hv.1 a ha).symm
        · dsimp only [extFn, resFn]
          split_ifs with hb
          · rfl
          · exact (hv.2.1 b hb).symm }
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hrange : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.2 hsurj
  rw [hrange, finrank_top] at hrk
  have hdim_cod : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  have hdim_dom : Module.finrank ℝ EAB = A.card + B.card := by
    simp [EAB, Module.finrank_pi, Fintype.card_sum, Fintype.card_coe]
  rw [hdim_cod, hdim_dom] at hrk
  rw [← hkerEquiv.finrank_eq]
  omega

theorem finrank_vectorSpan_Tface (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b)
    {A : Finset α} {B : Finset β} (hAne : A.Nonempty) (hBne : B.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (Tface cA cB A B)) = A.card + B.card - 2 := by
  rw [vectorSpan_Tface_eq hA hB hAne hBne, finrank_Tdir hA hB hAne hBne]

end Prod

section Sect

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

theorem lc_image_stdSimplex {ι : Type*} [Fintype ι] (v : ι → E) :
    Fintype.linearCombination ℝ v '' stdSimplex ℝ ι = convexHull ℝ (range v) := by
  classical
  apply Subset.antisymm
  · rintro _ ⟨μ, hμ, rfl⟩
    rw [Fintype.linearCombination_apply]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hμ.1 i) hμ.2
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  · apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
      rw [Fintype.linearCombination_apply]
      simp [Pi.single_apply]
    · exact (convex_stdSimplex ℝ ι).linear_image _

variable {α : Type*} {β : Type*} [Fintype α] [Fintype β] {cA : α → ℝ} {cB : β → ℝ}
variable (vA : α → E) (vB : β → E) (h : E →ₗ[ℝ] ℝ)

def Sec : Set E := convexHull ℝ (range (Sum.elim vA vB)) ∩ {x | h x = 0}

variable {vA vB h}

theorem h_lc (hhA : ∀ a, h (vA a) = cA a) (hhB : ∀ b, h (vB b) = -cB b) (μ : α ⊕ β → ℝ) :
    h (Fintype.linearCombination ℝ (Sum.elim vA vB) μ)
      = ∑ a, cA a * μ (Sum.inl a) - ∑ b, cB b * μ (Sum.inr b) := by
  rw [Fintype.linearCombination_apply, map_sum, Fintype.sum_sum_type, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by simp [hhA]; ring
  · exact Finset.sum_congr rfl fun b _ => by simp [hhB]; ring

theorem sec_eq (hhA : ∀ a, h (vA a) = cA a) (hhB : ∀ b, h (vB b) = -cB b) :
    Sec vA vB h = Fintype.linearCombination ℝ (Sum.elim vA vB) '' T cA cB := by
  unfold Sec
  rw [← lc_image_stdSimplex]
  ext x
  constructor
  · rintro ⟨⟨μ, hμ, rfl⟩, hx⟩
    refine ⟨μ, ⟨hμ, ?_⟩, rfl⟩
    have : h (Fintype.linearCombination ℝ (Sum.elim vA vB) μ) = 0 := hx
    rw [h_lc hhA hhB] at this
    linarith
  · rintro ⟨μ, ⟨hμ, heq⟩, rfl⟩
    refine ⟨⟨μ, hμ, rfl⟩, ?_⟩
    show h (Fintype.linearCombination ℝ (Sum.elim vA vB) μ) = 0
    rw [h_lc hhA hhB, heq, sub_self]

omit [Fintype α] [Fintype β] in
theorem sec_convex : Convex ℝ (Sec vA vB h) := by
  refine (convex_convexHull ℝ _).inter ?_
  intro x hx y hy a b _ _ _
  have hx' : h x = 0 := hx
  have hy' : h y = 0 := hy
  show h (a • x + b • y) = 0
  simp [hx', hy']

theorem lc_injOn_T (hind : AffineIndependent ℝ (Sum.elim vA vB)) :
    Set.InjOn (Fintype.linearCombination ℝ (Sum.elim vA vB)) (T cA cB) := by
  intro μ hμ ν hν heq
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq] at hind
  apply hind μ ν hμ.1.2 hν.1.2
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ.1.2,
    Finset.affineCombination_eq_linear_combination _ _ _ hν.1.2]
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply] at heq
  exact heq

theorem lc_inj_zeroSum (hind : AffineIndependent ℝ (Sum.elim vA vB))
    {v : α ⊕ β → ℝ} (hv0 : ∑ i, v i = 0)
    (h0 : Fintype.linearCombination ℝ (Sum.elim vA vB) v = 0) : v = 0 := by
  classical
  by_cases hne : Nonempty (α ⊕ β)
  · obtain ⟨i0⟩ := hne
    rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq] at hind
    let w1 : α ⊕ β → ℝ := Pi.single i0 1 + v
    let w2 : α ⊕ β → ℝ := Pi.single i0 1
    have h1 : ∑ i, w1 i = 1 := by
      simp [w1, Finset.sum_add_distrib, hv0]
    have h2 : ∑ i, w2 i = 1 := by simp [w2]
    have heq : Finset.univ.affineCombination ℝ (Sum.elim vA vB) w1 =
        Finset.univ.affineCombination ℝ (Sum.elim vA vB) w2 := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ h1,
        Finset.affineCombination_eq_linear_combination _ _ _ h2]
      rw [Fintype.linearCombination_apply] at h0
      have : ∑ i, w1 i • Sum.elim vA vB i =
          (∑ i, w2 i • Sum.elim vA vB i) + ∑ i, v i • Sum.elim vA vB i := by
        simp only [w1, w2, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [this, h0, add_zero]
    have hw := hind w1 w2 h1 h2 heq
    funext i
    have hi := congrFun hw i
    simp only [w1, w2, Pi.add_apply] at hi
    show v i = 0
    linarith
  · funext i
    exact (hne ⟨i⟩).elim

def faceIsoCast {K K' : Set E} (h : K = K') :
    {F : Set E // IsFace K F} ≃o {G : Set E // IsFace K' G} where
  toFun F := ⟨F.1, h ▸ F.2⟩
  invFun G := ⟨G.1, h.symm ▸ G.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl
  map_rel_iff' := Iff.rfl

noncomputable def sec_faceIso (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b)
    (hhA : ∀ a, h (vA a) = cA a) (hhB : ∀ b, h (vB b) = -cB b)
    (hind : AffineIndependent ℝ (Sum.elim vA vB)) :
    {F : Set E // IsFace (Sec vA vB h) F} ≃o
      {G : Set ((α → ℝ) × (β → ℝ)) // IsFace (stdSimplex ℝ α ×ˢ stdSimplex ℝ β) G} :=
  (faceIsoCast (sec_eq hhA hhB)).trans
    ((linear_faceIso (Fintype.linearCombination ℝ (Sum.elim vA vB)) T_convex
      (lc_injOn_T hind)).symm.trans (T_faceIso hA hB))

theorem sec_combEquiv (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b)
    (hhA : ∀ a, h (vA a) = cA a) (hhB : ∀ b, h (vB b) = -cB b)
    (hind : AffineIndependent ℝ (Sum.elim vA vB)) :
    CombEquiv (Sec vA vB h) (stdSimplex ℝ α ×ˢ stdSimplex ℝ β) :=
  ⟨sec_faceIso hA hB hhA hhB hind⟩

theorem sec_eq_hull (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b)
    (hhA : ∀ a, h (vA a) = cA a) (hhB : ∀ b, h (vB b) = -cB b) :
    Sec vA vB h = convexHull ℝ (range fun p : α × β =>
      (cB p.2 / (cA p.1 + cB p.2)) • vA p.1 + (cA p.1 / (cA p.1 + cB p.2)) • vB p.2) := by
  apply Subset.antisymm
  · rw [sec_eq hhA hhB]
    rintro _ ⟨μ, hμ, rfl⟩
    have hs := sA_pos hA hB hμ
    obtain ⟨⟨h0, h1⟩, heq⟩ := hμ
    set s : ℝ := sA cA μ with hsdef
    have hsA : ∑ a, cA a * μ (Sum.inl a) = s := rfl
    have hsB : ∑ b, cB b * μ (Sum.inr b) = s := heq.symm
    rw [Fintype.sum_sum_type] at h1
    have key : Fintype.linearCombination ℝ (Sum.elim vA vB) μ
        = ∑ p : α × β, (μ (Sum.inl p.1) * μ (Sum.inr p.2) * (cA p.1 + cB p.2) / s) •
          ((cB p.2 / (cA p.1 + cB p.2)) • vA p.1 + (cA p.1 / (cA p.1 + cB p.2)) • vB p.2) := by
      have e : ∀ p : α × β, (μ (Sum.inl p.1) * μ (Sum.inr p.2) * (cA p.1 + cB p.2) / s) •
          ((cB p.2 / (cA p.1 + cB p.2)) • vA p.1 + (cA p.1 / (cA p.1 + cB p.2)) • vB p.2)
          = (μ (Sum.inl p.1) / s * (cB p.2 * μ (Sum.inr p.2))) • vA p.1
            + (μ (Sum.inr p.2) / s * (cA p.1 * μ (Sum.inl p.1))) • vB p.2 := by
        intro p
        have h3 : cA p.1 + cB p.2 ≠ 0 := (add_pos (hA p.1) (hB p.2)).ne'
        rw [smul_add, smul_smul, smul_smul]
        congr 2 <;> field_simp
      simp_rw [e]
      rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
      simp_rw [← Finset.sum_smul, ← Finset.mul_sum, hsA, hsB]
      rw [Fintype.linearCombination_apply, Fintype.sum_sum_type]
      congr 1
      · exact Finset.sum_congr rfl fun a _ => by congr 1; field_simp
      · exact Finset.sum_congr rfl fun b _ => by congr 1; field_simp
    rw [key]
    refine (convex_convexHull ℝ _).sum_mem (fun p _ => ?_) ?_
      (fun p _ => subset_convexHull ℝ _ ⟨p, rfl⟩)
    · exact div_nonneg (mul_nonneg (mul_nonneg (h0 _) (h0 _)) (add_pos (hA _) (hB _)).le) hs.le
    · have e : ∀ p : α × β, μ (Sum.inl p.1) * μ (Sum.inr p.2) * (cA p.1 + cB p.2) / s
          = (cA p.1 * μ (Sum.inl p.1)) * μ (Sum.inr p.2) / s
            + μ (Sum.inl p.1) * (cB p.2 * μ (Sum.inr p.2)) / s := fun _ => by ring
      simp_rw [e]
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, hsA, hsB]
      field_simp
      linarith
  · apply convexHull_min _ sec_convex
    rintro _ ⟨p, rfl⟩
    have h3 : cA p.1 + cB p.2 ≠ 0 := (add_pos (hA p.1) (hB p.2)).ne'
    refine ⟨?_, ?_⟩
    · have hx : vA p.1 ∈ convexHull ℝ (range (Sum.elim vA vB)) :=
        subset_convexHull ℝ _ ⟨Sum.inl p.1, rfl⟩
      have hy : vB p.2 ∈ convexHull ℝ (range (Sum.elim vA vB)) :=
        subset_convexHull ℝ _ ⟨Sum.inr p.2, rfl⟩
      refine convex_convexHull ℝ _ hx hy
        (div_nonneg (hB _).le (add_pos (hA _) (hB _)).le)
        (div_nonneg (hA _).le (add_pos (hA _) (hB _)).le) ?_
      field_simp
      ring
    · show h _ = 0
      simp only [map_add, map_smul, hhA, hhB, smul_eq_mul]
      field_simp
      ring

theorem sec_extremePoints (hA : ∀ a, 0 < cA a) (hB : ∀ b, 0 < cB b)
    (hhA : ∀ a, h (vA a) = cA a) (hhB : ∀ b, h (vB b) = -cB b)
    (hind : AffineIndependent ℝ (Sum.elim vA vB)) :
    (Sec vA vB h).extremePoints ℝ = range fun p : α × β =>
      (cB p.2 / (cA p.1 + cB p.2)) • vA p.1 + (cA p.1 / (cA p.1 + cB p.2)) • vB p.2 := by
  classical
  let L := Fintype.linearCombination ℝ (Sum.elim vA vB)
  have hsec := sec_eq hhA hhB
  have hψ_single : ∀ a : α, ∀ b : β,
      L (ψT cA cB (Pi.single a (1 : ℝ), Pi.single b (1 : ℝ))) =
        (cB b / (cA a + cB b)) • vA a + (cA a / (cA a + cB b)) • vB b := by
    intro a b
    have hpa := hA a
    have hpb := hB b
    have hsum_pos : 0 < cA a + cB b := add_pos hpa hpb
    have hd : dB cA cB (Pi.single a (1 : ℝ), Pi.single b (1 : ℝ)) = (cA a)⁻¹ + (cB b)⁻¹ := by
      unfold dB
      have e1 : ∑ a' : α, (Pi.single a (1 : ℝ) : α → ℝ) a' / cA a' = (cA a)⁻¹ := by
        rw [Finset.sum_eq_single a]
        · simp [one_div]
        · intro a' _ hne; simp [Pi.single_apply, hne]
        · intro h; exact absurd (Finset.mem_univ a) h
      have e2 : ∑ b' : β, (Pi.single b (1 : ℝ) : β → ℝ) b' / cB b' = (cB b)⁻¹ := by
        rw [Finset.sum_eq_single b]
        · simp [one_div]
        · intro b' _ hne; simp [Pi.single_apply, hne]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [e1, e2]
    rw [Fintype.linearCombination_apply, Fintype.sum_sum_type]
    have e1 : ∑ a' : α, ψT cA cB (Pi.single a (1 : ℝ), Pi.single b (1 : ℝ)) (Sum.inl a') • vA a' =
        (cB b / (cA a + cB b)) • vA a := by
      rw [Finset.sum_eq_single a]
      · congr 1
        show (dB cA cB (Pi.single a (1 : ℝ), Pi.single b (1 : ℝ)))⁻¹ *
            ((Pi.single a (1 : ℝ) : α → ℝ) a / cA a) = _
        rw [hd]
        simp only [Pi.single_eq_same]
        have hpa' := hpa.ne'
        have hpb' := hpb.ne'
        have hs' := hsum_pos.ne'
        field_simp
        ring
      · intro a' _ hne
        have h0 : ψT cA cB (Pi.single a (1 : ℝ), Pi.single b (1 : ℝ)) (Sum.inl a') = 0 := by
          show (dB cA cB (Pi.single a (1 : ℝ), Pi.single b (1 : ℝ)))⁻¹ *
              ((Pi.single a (1 : ℝ) : α → ℝ) a' / cA a') = 0
          simp [Pi.single_apply, hne]
        rw [h0, zero_smul]
      · intro h; exact absurd (Finset.mem_univ a) h
    have e2 : ∑ b' : β, ψT cA cB (Pi.single a (1 : ℝ), Pi.single b (1 : ℝ)) (Sum.inr b') • vB b' =
        (cA a / (cA a + cB b)) • vB b := by
      rw [Finset.sum_eq_single b]
      · congr 1
        show (dB cA cB (Pi.single a (1 : ℝ), Pi.single b (1 : ℝ)))⁻¹ *
            ((Pi.single b (1 : ℝ) : β → ℝ) b / cB b) = _
        rw [hd]
        simp only [Pi.single_eq_same]
        have hpa' := hpa.ne'
        have hpb' := hpb.ne'
        have hs' := hsum_pos.ne'
        field_simp
        ring
      · intro b' _ hne
        have h0 : ψT cA cB (Pi.single a (1 : ℝ), Pi.single b (1 : ℝ)) (Sum.inr b') = 0 := by
          show (dB cA cB (Pi.single a (1 : ℝ), Pi.single b (1 : ℝ)))⁻¹ *
              ((Pi.single b (1 : ℝ) : β → ℝ) b' / cB b') = 0
          simp [Pi.single_apply, hne]
        rw [h0, zero_smul]
      · intro h; exact absurd (Finset.mem_univ b) h
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [e1, e2]
  ext x
  rw [mem_extremePoints_iff_isFace_singleton]
  constructor
  · intro hx
    rw [hsec] at hx
    let eL := linear_faceIso L (T_convex (cA := cA) (cB := cB)) (lc_injOn_T hind)
    let F := eL.symm ⟨{x}, hx⟩
    have hFL : L '' F.1 = {x} := congrArg Subtype.val (eL.right_inv ⟨{x}, hx⟩)
    have hFne : F.1.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, image_empty] at hFL
      exact (singleton_nonempty x).ne_empty hFL.symm
    obtain ⟨A, B, hAne, hBne, hFeq⟩ := Tface_eq_of_isFace hA hB F.2 hFne
    have hdimF : Module.finrank ℝ (vectorSpan ℝ F.1) = 0 := by
      have hinj : ∀ v ∈ vectorSpan ℝ F.1, L v = 0 → v = 0 := by
        intro v hv hLv
        rw [hFeq, vectorSpan_Tface_eq hA hB hAne hBne] at hv
        exact lc_inj_zeroSum hind hv.2.2.1 hLv
      rw [← finrank_vectorSpan_linear_image L hinj, hFL]
      simp [vectorSpan_singleton]
    rw [hFeq, finrank_vectorSpan_Tface hA hB hAne hBne] at hdimF
    have hA1 : A.card = 1 := by
      have := hAne.card_pos; have := hBne.card_pos; omega
    have hB1 : B.card = 1 := by
      have := hAne.card_pos; have := hBne.card_pos; omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA1
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hB1
    have hmemF : ψT cA cB (Pi.single a (1 : ℝ), Pi.single b (1 : ℝ)) ∈ F.1 := by
      rw [hFeq, ← ψT_image_simplexFace hA hB {a} {b}, simplexFace_singleton, simplexFace_singleton]
      exact ⟨(Pi.single a 1, Pi.single b 1), ⟨rfl, rfl⟩, rfl⟩
    have hLx : L (ψT cA cB (Pi.single a (1 : ℝ), Pi.single b (1 : ℝ))) = x := by
      have : L (ψT cA cB (Pi.single a (1 : ℝ), Pi.single b (1 : ℝ))) ∈ ({x} : Set E) := by
        rw [← hFL]; exact ⟨_, hmemF, rfl⟩
      exact mem_singleton_iff.1 this
    exact ⟨(a, b), (hψ_single a b).symm.trans hLx⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    dsimp only
    rw [← hψ_single a b, hsec]
    let eL := linear_faceIso L (T_convex (cA := cA) (cB := cB)) (lc_injOn_T hind)
    have hTface := Tface_isFace hA hB {a} {b}
    have hTeq : Tface cA cB {a} {b} = {ψT cA cB (Pi.single a (1 : ℝ), Pi.single b (1 : ℝ))} := by
      rw [← ψT_image_simplexFace hA hB {a} {b}, simplexFace_singleton, simplexFace_singleton,
        singleton_prod_singleton, image_singleton]
    rw [hTeq] at hTface
    have hLface := (eL ⟨_, hTface⟩).2
    simpa [eL, linear_faceIso, combEquivIso_of, image_singleton] using hLface

omit [Fintype α] [Fintype β] in
theorem pyr [Nonempty α] (v0 : E) (hv0 : h v0 = 0) :
    convexHull ℝ (insert v0 (range (Sum.elim vA vB))) ∩ {x | h x = 0}
      = convexHull ℝ (insert v0 (Sec vA vB h)) := by
  apply Subset.antisymm
  · rintro x ⟨hx, hx0⟩
    have hx0' : h x = 0 := hx0
    have hne : (range (Sum.elim vA vB)).Nonempty := ⟨_, ⟨Sum.inl (Classical.arbitrary α), rfl⟩⟩
    rw [convexHull_insert hne, mem_convexJoin] at hx
    obtain ⟨_, rfl, y, hy, p, q, hp, hq, hpq, rfl⟩ := hx
    simp only [map_add, map_smul, hv0, smul_eq_mul, mul_zero, zero_add, mul_eq_zero] at hx0'
    rcases hx0' with hq0 | hy0
    · subst hq0
      have hp1 : p = 1 := by linarith
      subst hp1
      simp only [one_smul, zero_smul, add_zero]
      exact subset_convexHull ℝ _ (mem_insert _ _)
    · exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (mem_insert _ _))
        (subset_convexHull ℝ _ (mem_insert_of_mem _ (show y ∈ Sec vA vB h from ⟨hy, hy0⟩))) hp hq hpq
  · apply convexHull_min
    · rintro x (rfl | ⟨hx, hx0⟩)
      · exact ⟨subset_convexHull ℝ _ (mem_insert _ _), hv0⟩
      · exact ⟨convexHull_mono (subset_insert _ _) hx, hx0⟩
    · refine (convex_convexHull ℝ _).inter ?_
      intro x hx y hy a b _ _ _
      have hx' : h x = 0 := hx
      have hy' : h y = 0 := hy
      show h (a • x + b • y) = 0
      simp [hx', hy']

omit [Fintype α] [Fintype β] in
theorem sec_face [Nonempty α] (v0 : E) (g : E →ₗ[ℝ] ℝ) (hg0 : 0 < g v0)
    (hgA : ∀ a, g (vA a) = 0) (hgB : ∀ b, g (vB b) = 0) :
    IsFace (convexHull ℝ (insert v0 (range (Sum.elim vA vB))) ∩ {x | h x = 0})
      (Sec vA vB h) := by
  have hR : ∀ y ∈ convexHull ℝ (range (Sum.elim vA vB)), g y = 0 := by
    intro y hy
    have hsub : convexHull ℝ (range (Sum.elim vA vB)) ⊆ {y | g y = 0} := by
      apply convexHull_min
      · rintro _ ⟨i, rfl⟩
        rcases i with a | b
        · exact hgA a
        · exact hgB b
      · intro x hx y hy a b _ _ _
        have hx' : g x = 0 := hx
        have hy' : g y = 0 := hy
        show g (a • x + b • y) = 0
        simp [hx', hy']
    exact hsub hy
  have hne : (range (Sum.elim vA vB)).Nonempty := ⟨_, ⟨Sum.inl (Classical.arbitrary α), rfl⟩⟩
  have hdec : ∀ x ∈ convexHull ℝ (insert v0 (range (Sum.elim vA vB))),
      0 ≤ g x ∧ (g x = 0 → x ∈ convexHull ℝ (range (Sum.elim vA vB))) := by
    intro x hx
    rw [convexHull_insert hne, mem_convexJoin] at hx
    obtain ⟨w, hw, y, hy, p, q, hp, hq, hpq, rfl⟩ := hx
    rw [mem_singleton_iff.1 hw]
    have hgy := hR y hy
    have e : g (p • v0 + q • y) = p * g v0 := by simp [hgy]
    rw [e]
    refine ⟨mul_nonneg hp hg0.le, fun h0 => ?_⟩
    have hp0 : p = 0 := by
      rcases mul_eq_zero.1 h0 with h' | h'
      · exact h'
      · exact absurd h' hg0.ne'
    subst hp0
    have hq1 : q = 1 := by linarith
    subst hq1
    simpa using hy
  refine ⟨sec_convex, ⟨?_, ?_⟩⟩
  · rintro x ⟨hx, hx0⟩
    exact ⟨convexHull_mono (subset_insert _ _) hx, hx0⟩
  · rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩ z ⟨hz, hz0⟩ ⟨a, b, ha, hb, hab, rfl⟩
    have hgz := hR _ hz
    have e : g (a • x + b • y) = a * g x + b * g y := by simp
    rw [e] at hgz
    have h1 := (hdec x hx).1
    have h2 := (hdec y hy).1
    have h3 : a * g x = 0 := by
      linarith [mul_nonneg ha.le h1, mul_nonneg hb.le h2]
    have hgx : g x = 0 := by
      rcases mul_eq_zero.1 h3 with h' | h'
      · exact absurd h' ha.ne'
      · exact h'
    exact ⟨(hdec x hx).2 hgx, hx0⟩

end Sect

section PyramidFaces

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

theorem exists_sep_functional {K : Set E} {v : E} (hKne : K.Nonempty) (hv : v ∉ affineSpan ℝ K) :
    ∃ (g : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ x ∈ K, g x = c) ∧ g v = c + 1 := by
  obtain ⟨x0, hx0⟩ := hKne
  let W : Submodule ℝ E := vectorSpan ℝ K
  let w : E := v - x0
  have hwW : w ∉ W := by
    intro hmem
    apply hv
    have hx0_span : x0 ∈ affineSpan ℝ K := subset_affineSpan ℝ K hx0
    have : v = w +ᵥ x0 := by simp [w]
    rw [this]
    exact AffineSubspace.vadd_mem_of_mem_direction (by rwa [direction_affineSpan]) hx0_span
  have hw0 : w ≠ 0 := fun h => hwW (h ▸ W.zero_mem)
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (W ⊔ Submodule.span ℝ {w})
  have hdisj : Disjoint (W ⊔ U) (Submodule.span ℝ {w}) := by
    rw [Submodule.disjoint_def]
    intro z hz1 hz2
    obtain ⟨a, ha, u, hu, rfl⟩ := Submodule.mem_sup.1 hz1
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hz2
    have hu_in : u ∈ (W ⊔ Submodule.span ℝ {w}) ⊓ U := by
      refine ⟨?_, hu⟩
      have heq : u = t • w - a := by
        have : a + u = t • w := ht.symm
        exact eq_sub_of_add_eq' this
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.smul_mem _ t
        (Submodule.subset_span (mem_singleton w)))) (Submodule.mem_sup_left ha)
    rw [hU.inf_eq_bot, Submodule.mem_bot] at hu_in
    subst hu_in
    rw [add_zero] at ht ⊢
    have htw : t • w ∈ W := ht ▸ ha
    by_cases ht0 : t = 0
    · rw [← ht, ht0, zero_smul]
    · exfalso
      apply hwW
      have := Submodule.smul_mem W t⁻¹ htw
      rwa [inv_smul_smul₀ ht0] at this
  have hcompl : IsCompl (Submodule.span ℝ {w}) (W ⊔ U) := by
    refine ⟨hdisj.symm, ?_⟩
    rw [codisjoint_iff, ← sup_assoc, sup_comm (Submodule.span ℝ {w}) W, hU.sup_eq_top]
  let g : E →ₗ[ℝ] ℝ :=
    (LinearEquiv.toSpanNonzeroSingleton ℝ E w hw0).symm.toLinearMap.comp
      (Submodule.linearProjOfIsCompl (Submodule.span ℝ {w}) (W ⊔ U) hcompl)
  have hgW : ∀ y ∈ W, g y = 0 := by
    intro y hy
    change (LinearEquiv.toSpanNonzeroSingleton ℝ E w hw0).symm
      (Submodule.linearProjOfIsCompl _ _ hcompl y) = 0
    have h0 : Submodule.linearProjOfIsCompl (Submodule.span ℝ {w}) (W ⊔ U) hcompl y = 0 :=
      Submodule.linearProjOfIsCompl_apply_right hcompl ⟨y, Submodule.mem_sup_left hy⟩
    rw [h0, map_zero]
  have hgw : g w = 1 := by
    change (LinearEquiv.toSpanNonzeroSingleton ℝ E w hw0).symm
      (Submodule.linearProjOfIsCompl _ _ hcompl w) = 1
    have hw_mem : w ∈ Submodule.span ℝ {w} := Submodule.subset_span (mem_singleton w)
    have h1 : Submodule.linearProjOfIsCompl (Submodule.span ℝ {w}) (W ⊔ U) hcompl w = ⟨w, hw_mem⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hcompl ⟨w, hw_mem⟩
    rw [h1]
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (one_smul ℝ w).symm
  refine ⟨g, g x0, fun x hx => ?_, ?_⟩
  · have hdiff : x - x0 ∈ W := vsub_mem_vectorSpan ℝ hx hx0
    have := hgW (x - x0) hdiff
    rw [map_sub] at this
    linarith
  · have : v = x0 + w := by simp [w]
    rw [this, map_add, hgw]

theorem pyr_mem_iff {K : Set E} {v : E} (hK : Convex ℝ K) (hKne : K.Nonempty) :
    ∀ x, x ∈ convexHull ℝ (insert v K) ↔
      ∃ y ∈ K, ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧ p • v + q • y = x := by
  intro x
  rw [convexHull_insert hKne, hK.convexHull_eq, mem_convexJoin]
  constructor
  · rintro ⟨_, rfl, y, hy, p, q, hp, hq, hpq, rfl⟩
    exact ⟨y, hy, p, q, hp, hq, hpq, rfl⟩
  · rintro ⟨y, hy, p, q, hp, hq, hpq, rfl⟩
    exact ⟨v, rfl, y, hy, p, q, hp, hq, hpq, rfl⟩

theorem pyr_inter_base {K F : Set E} {v : E} (hF : Convex ℝ F) (hFK : F ⊆ K)
    (hv : v ∉ affineSpan ℝ K) :
    convexHull ℝ (insert v F) ∩ K = F := by
  apply Subset.antisymm
  · rintro x ⟨hx, hxK⟩
    by_cases hFne : F.Nonempty
    · obtain ⟨y, hy, p, q, hp, hq, hpq, rfl⟩ := (pyr_mem_iff hF hFne x).1 hx
      by_cases hp0 : p = 0
      · subst hp0
        have hq1 : q = 1 := by linarith
        subst hq1
        simpa using hy
      · exfalso
        apply hv
        have hyK : y ∈ affineSpan ℝ K := subset_affineSpan ℝ K (hFK hy)
        have hxK' : p • v + q • y ∈ affineSpan ℝ K := subset_affineSpan ℝ K hxK
        have hcomb : AffineMap.lineMap y (p • v + q • y) p⁻¹ ∈ affineSpan ℝ K := by
          rw [AffineMap.lineMap_apply]
          exact AffineSubspace.vadd_mem_of_mem_direction
            (Submodule.smul_mem _ p⁻¹ (AffineSubspace.vsub_mem_direction hxK' hyK)) hyK
        have heq : AffineMap.lineMap y (p • v + q • y) p⁻¹ = v := by
          rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub, smul_add, smul_smul,
            smul_smul, inv_mul_cancel₀ hp0, one_smul]
          have : (p⁻¹ * q) • y - p⁻¹ • y + y = ((p⁻¹ * q - p⁻¹ + 1) : ℝ) • y := by
            rw [add_smul, sub_smul, one_smul]
          have hcoeff : p⁻¹ * q - p⁻¹ + 1 = 0 := by
            have : q = 1 - p := by linarith
            rw [this]
            field_simp
            ring
          calc
            v + (p⁻¹ * q) • y - p⁻¹ • y + y = v + ((p⁻¹ * q) • y - p⁻¹ • y + y) := by abel
            _ = v + ((p⁻¹ * q - p⁻¹ + 1) : ℝ) • y := by rw [this]
            _ = v := by rw [hcoeff, zero_smul, add_zero]
        rwa [heq] at hcomb
    · rw [not_nonempty_iff_eq_empty] at hFne
      subst hFne
      rw [insert_empty_eq, convexHull_singleton, mem_singleton_iff] at hx
      subst hx
      exact absurd (subset_affineSpan ℝ K hxK) hv
  · intro x hx
    exact ⟨subset_convexHull ℝ _ (mem_insert_of_mem v hx), hFK hx⟩

theorem isFace_pyr_base {K F : Set E} {v : E} (hK : Convex ℝ K) (hKne : K.Nonempty)
    (hv : v ∉ affineSpan ℝ K) (hF : IsFace K F) :
    IsFace (convexHull ℝ (insert v K)) F := by
  obtain ⟨g, c, hgK, hgv⟩ := exists_sep_functional hKne hv
  have hg_pyr : ∀ x ∈ convexHull ℝ (insert v K), c ≤ g x ∧ (g x = c → x ∈ K) := by
    intro x hx
    obtain ⟨y, hy, p, q, hp, hq, hpq, rfl⟩ := (pyr_mem_iff hK hKne x).1 hx
    have hgx : g (p • v + q • y) = c + p := by
      rw [map_add, map_smul, map_smul, hgv, hgK y hy, smul_eq_mul, smul_eq_mul]
      calc p * (c + 1) + q * c = (p + q) * c + p := by ring
      _ = c + p := by rw [hpq, one_mul]
    rw [hgx]
    refine ⟨by linarith, fun hp0 => ?_⟩
    have hp' : p = 0 := by linarith
    subst hp'
    have hq1 : q = 1 := by linarith
    subst hq1
    simpa using hy
  refine ⟨hF.1, hF.2.subset.trans (fun x hx => subset_convexHull ℝ _ (mem_insert_of_mem v hx)), ?_⟩
  rintro x hx y hy z hz ⟨a, b, ha, hb, hab, rfl⟩
  have hgz : g (a • x + b • y) = c := hgK _ (hF.2.subset hz)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hgz
  have hgx := (hg_pyr x hx).1
  have hgy := (hg_pyr y hy).1
  have hsum0 : a * (g x - c) + b * (g y - c) = 0 := by
    calc a * (g x - c) + b * (g y - c) = (a * g x + b * g y) - (a + b) * c := by ring
    _ = 0 := by rw [hgz, hab, one_mul, sub_self]
  have hax0 : a * (g x - c) = 0 := by
    linarith [mul_nonneg ha.le (sub_nonneg.2 hgx), mul_nonneg hb.le (sub_nonneg.2 hgy)]
  have hby0 : b * (g y - c) = 0 := by linarith
  have hgx_eq : g x = c := by
    rcases mul_eq_zero.1 hax0 with h | h
    · exact absurd h ha.ne'
    · linarith
  have hgy_eq : g y = c := by
    rcases mul_eq_zero.1 hby0 with h | h
    · exact absurd h hb.ne'
    · linarith
  exact hF.2.2 ((hg_pyr x hx).2 hgx_eq) ((hg_pyr y hy).2 hgy_eq) hz ⟨a, b, ha, hb, hab, rfl⟩

theorem isFace_pyr_cone {K F : Set E} {v : E} (hK : Convex ℝ K) (hKne : K.Nonempty)
    (hv : v ∉ affineSpan ℝ K) (hF : IsFace K F) :
    IsFace (convexHull ℝ (insert v K)) (convexHull ℝ (insert v F)) := by
  obtain ⟨g, c, hgK, hgv⟩ := exists_sep_functional hKne hv
  refine ⟨convex_convexHull ℝ _, convexHull_mono (insert_subset_insert hF.2.subset), ?_⟩
  rintro x hx y hy z hz ⟨a, b, ha, hb, hab, rfl⟩
  obtain ⟨u1, hu1, p1, q1, hp1, hq1, hpq1, rfl⟩ := (pyr_mem_iff hK hKne x).1 hx
  obtain ⟨u2, hu2, p2, q2, hp2, hq2, hpq2, rfl⟩ := (pyr_mem_iff hK hKne y).1 hy
  by_cases hq1_0 : q1 = 0
  · subst hq1_0
    have hp1_1 : p1 = 1 := by linarith
    subst hp1_1
    simpa using subset_convexHull ℝ (insert v F) (mem_insert v F)
  · have hq1_pos : 0 < q1 := lt_of_le_of_ne hq1 (Ne.symm hq1_0)
    have haq_pos : 0 < a * q1 + b * q2 := by positivity
    let p := a * p1 + b * p2
    let q := a * q1 + b * q2
    let u := (a * q1 / q) • u1 + (b * q2 / q) • u2
    have hpq : p + q = 1 := by dsimp only [p, q]; nlinarith
    have huK : u ∈ K := hK hu1 hu2 (by positivity) (by positivity) (by dsimp only [q]; field_simp)
    have hzeq : a • (p1 • v + q1 • u1) + b • (p2 • v + q2 • u2) = p • v + q • u := by
      dsimp only [p, q, u]
      rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        smul_smul, smul_smul, add_smul,
        mul_div_cancel₀ _ haq_pos.ne', mul_div_cancel₀ _ haq_pos.ne']
      abel
    have hFne : F.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, insert_empty_eq, convexHull_singleton, mem_singleton_iff] at hz
      have hgz := congrArg g hz
      rw [hzeq, map_add, map_smul, map_smul, hgv, hgK u huK, smul_eq_mul, smul_eq_mul] at hgz
      have hgz' : p * (c + 1) + q * c = (p + q) * c + p := by ring
      rw [hgz', hpq, one_mul] at hgz
      have hq_pos : 0 < q := haq_pos
      linarith
    obtain ⟨u', hu'F, p', q', hp', hq', hpq', hz'⟩ := (pyr_mem_iff hF.1 hFne _).1 hz
    have hgp : g (p • v + q • u) = c + p := by
      rw [map_add, map_smul, map_smul, hgv, hgK u huK, smul_eq_mul, smul_eq_mul]
      calc p * (c + 1) + q * c = (p + q) * c + p := by ring
      _ = c + p := by rw [hpq, one_mul]
    have hgp' : g (p' • v + q' • u') = c + p' := by
      rw [map_add, map_smul, map_smul, hgv, hgK u' (hF.2.subset hu'F), smul_eq_mul, smul_eq_mul]
      calc p' * (c + 1) + q' * c = (p' + q') * c + p' := by ring
      _ = c + p' := by rw [hpq', one_mul]
    have hpp' : p = p' := by
      have := congrArg g (hz'.trans hzeq)
      linarith
    have hqq' : q = q' := by linarith
    have huu' : u = u' := by
      have h1 : q • u = q • u' := by
        have h2 : p • v + q • u = p • v + q • u' := by
          rw [← hzeq, ← hz', hpp', hqq']
        exact add_left_cancel h2
      have hq_ne : q ≠ 0 := haq_pos.ne'
      have h3 := congrArg (q⁻¹ • ·) h1
      rwa [inv_smul_smul₀ hq_ne, inv_smul_smul₀ hq_ne] at h3
    have huF : u ∈ F := huu' ▸ hu'F
    have hu1F : u1 ∈ F := by
      by_cases hq2_0 : q2 = 0
      · have : u = u1 := by
          dsimp only [u, q]
          rw [hq2_0, mul_zero, add_zero, zero_div, zero_smul, add_zero,
            div_self (mul_pos ha hq1_pos).ne', one_smul]
        exact this ▸ huF
      · have hq2_pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm hq2_0)
        have hseg : u ∈ openSegment ℝ u1 u2 :=
          ⟨a * q1 / q, b * q2 / q, by positivity, by positivity,
            by dsimp only [q]; field_simp, rfl⟩
        exact hF.2.2 hu1 hu2 huF hseg
    exact (pyr_mem_iff hF.1 hFne _).2 ⟨u1, hu1F, p1, q1, hp1, hq1, hpq1, rfl⟩

noncomputable def pyrFaceIso {K : Set E} {v : E} (hK : Convex ℝ K) (hKne : K.Nonempty)
    (hv : v ∉ affineSpan ℝ K) :
    {F : Set E // IsFace K F} × Bool ≃o {G : Set E // IsFace (convexHull ℝ (insert v K)) G} where
  toFun p :=
    if p.2 then ⟨convexHull ℝ (insert v p.1.1), isFace_pyr_cone hK hKne hv p.1.2⟩
    else ⟨p.1.1, isFace_pyr_base hK hKne hv p.1.2⟩
  invFun G := by
    classical
    refine (⟨G.1 ∩ K, ?_⟩, decide (v ∈ G.1))
    refine ⟨G.2.1.inter hK, inter_subset_right, ?_⟩
    rintro x hx y hy z ⟨hzG, -⟩ hseg
    exact ⟨G.2.2.2 (subset_convexHull ℝ _ (mem_insert_of_mem v hx))
      (subset_convexHull ℝ _ (mem_insert_of_mem v hy)) hzG hseg, hx⟩
  left_inv := by
    classical
    rintro ⟨⟨F, hF⟩, b⟩
    cases b
    · simp only [Bool.false_eq_true, if_false]
      have hvF : v ∉ F := fun h => hv (subset_affineSpan ℝ K (hF.2.subset h))
      ext1
      · apply Subtype.ext
        exact inter_eq_left.2 hF.2.subset
      · simp [hvF]
    · simp only [if_true]
      have hvF : v ∈ convexHull ℝ (insert v F) := subset_convexHull ℝ _ (mem_insert v F)
      ext1
      · apply Subtype.ext
        exact pyr_inter_base hF.1 hF.2.subset hv
      · simp [hvF]
  right_inv := by
    classical
    rintro ⟨G, hG⟩
    apply Subtype.ext
    by_cases hvG : v ∈ G
    · simp only [hvG, decide_true, ↓reduceIte]
      apply Subset.antisymm
      · exact convexHull_min (insert_subset hvG inter_subset_left) hG.1
      · intro x hx
        obtain ⟨y, hy, p, q, hp, hq, hpq, rfl⟩ := (pyr_mem_iff hK hKne x).1 (hG.2.subset hx)
        by_cases hp0 : p = 0
        · subst hp0
          have hq1 : q = 1 := by linarith
          subst hq1
          simp only [zero_smul, one_smul, zero_add] at hx ⊢
          exact subset_convexHull ℝ _ (mem_insert_of_mem v ⟨hx, hy⟩)
        · by_cases hq0 : q = 0
          · subst hq0
            have hp1 : p = 1 := by linarith
            subst hp1
            simp only [one_smul, zero_smul, add_zero]
            exact subset_convexHull ℝ _ (mem_insert v _)
          · have hseg : p • v + q • y ∈ openSegment ℝ y v :=
              ⟨q, p, lt_of_le_of_ne hq (Ne.symm hq0), lt_of_le_of_ne hp (Ne.symm hp0),
                by linarith, add_comm _ _⟩
            have hyG : y ∈ G := hG.2.2 (subset_convexHull ℝ _ (mem_insert_of_mem v hy))
              (subset_convexHull ℝ _ (mem_insert v K)) hx hseg
            exact convex_convexHull ℝ _ (subset_convexHull ℝ (insert v (G ∩ K)) (mem_insert v _))
              (subset_convexHull ℝ (insert v (G ∩ K)) (mem_insert_of_mem v ⟨hyG, hy⟩)) hp hq hpq
    · simp only [hvG, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply Subset.antisymm inter_subset_left
      intro x hx
      refine ⟨hx, ?_⟩
      obtain ⟨y, hy, p, q, hp, hq, hpq, rfl⟩ := (pyr_mem_iff hK hKne x).1 (hG.2.subset hx)
      by_cases hp0 : p = 0
      · subst hp0
        have hq1 : q = 1 := by linarith
        subst hq1
        simpa using hy
      · exfalso
        by_cases hq0 : q = 0
        · subst hq0
          have hp1 : p = 1 := by linarith
          subst hp1
          simp only [one_smul, zero_smul, add_zero] at hx
          exact hvG hx
        · have hseg : p • v + q • y ∈ openSegment ℝ v y :=
            ⟨p, q, lt_of_le_of_ne hp (Ne.symm hp0), lt_of_le_of_ne hq (Ne.symm hq0), hpq, rfl⟩
          exact hvG (hG.2.2 (subset_convexHull ℝ _ (mem_insert v K))
            (subset_convexHull ℝ _ (mem_insert_of_mem v hy)) hx hseg)
  map_rel_iff' := by
    rintro ⟨⟨F1, hF1⟩, b1⟩ ⟨⟨F2, hF2⟩, b2⟩
    cases b1 <;> cases b2
    · simp
    · change F1 ⊆ convexHull ℝ (insert v F2) ↔ F1 ⊆ F2 ∧ false ≤ true
      rw [and_iff_left (Bool.false_le true)]
      constructor
      · intro hsub x hx
        have := pyr_inter_base hF2.1 hF2.2.subset hv
        rw [← this]
        exact ⟨hsub hx, hF1.2.subset hx⟩
      · intro hsub x hx
        exact subset_convexHull ℝ _ (mem_insert_of_mem v (hsub hx))
    · change convexHull ℝ (insert v F1) ⊆ F2 ↔ F1 ⊆ F2 ∧ true ≤ false
      refine ⟨fun hsub => False.elim (hv (subset_affineSpan ℝ K
        (hF2.2.subset (hsub (subset_convexHull ℝ _ (mem_insert v F1)))))),
        fun ⟨_, h⟩ => Bool.noConfusion (le_antisymm h (Bool.false_le true))⟩
    · change convexHull ℝ (insert v F1) ⊆ convexHull ℝ (insert v F2) ↔ F1 ⊆ F2 ∧ true ≤ true
      rw [and_iff_left (le_refl true)]
      constructor
      · intro hsub x hx
        have := pyr_inter_base hF2.1 hF2.2.subset hv
        rw [← this]
        exact ⟨hsub (subset_convexHull ℝ _ (mem_insert_of_mem v hx)), hF1.2.subset hx⟩
      · intro hsub
        exact convexHull_mono (insert_subset_insert hsub)

theorem finrank_vectorSpan_pyr_cone [FiniteDimensional ℝ E] {K F : Set E} {v : E}
    (hFK : F ⊆ K) (hFne : F.Nonempty) (hv : v ∉ affineSpan ℝ K) :
    Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (insert v F))) =
      Module.finrank ℝ (vectorSpan ℝ F) + 1 := by
  obtain ⟨x0, hx0⟩ := hFne
  rw [vectorSpan_convexHull_eq, vectorSpan_insert_eq hx0]
  have hw0 : v - x0 ≠ 0 := by
    intro h0
    have hveq : v = x0 := sub_eq_zero.1 h0
    exact hv (hveq ▸ subset_affineSpan ℝ K (hFK hx0))
  have hdisj : vectorSpan ℝ F ⊓ Submodule.span ℝ {v - x0} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z ⟨hz1, hz2⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz2
    by_cases ht : t = 0
    · simp [ht]
    · exfalso
      apply hv
      have hmem : v - x0 ∈ vectorSpan ℝ K :=
        vectorSpan_mono ℝ hFK (by simpa [inv_smul_smul₀ ht] using Submodule.smul_mem _ t⁻¹ hz1)
      have hx0K : x0 ∈ affineSpan ℝ K := subset_affineSpan ℝ K (hFK hx0)
      have : v = (v - x0) +ᵥ x0 := by simp
      rw [this]
      exact AffineSubspace.vadd_mem_of_mem_direction (by rwa [direction_affineSpan]) hx0K
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ F) (Submodule.span ℝ {v - x0})
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hw0] at hsum
  exact hsum

theorem extremePoints_pyr {K : Set E} {v : E} (hK : Convex ℝ K) (hKne : K.Nonempty)
    (hv : v ∉ affineSpan ℝ K) :
    (convexHull ℝ (insert v K)).extremePoints ℝ = insert v (K.extremePoints ℝ) := by
  ext x
  rw [mem_extremePoints_iff_isFace_singleton, mem_insert_iff, mem_extremePoints_iff_isFace_singleton]
  constructor
  · intro hx
    let e := pyrFaceIso hK hKne hv
    obtain ⟨⟨⟨F, hF⟩, b⟩, hFb⟩ := e.surjective ⟨{x}, hx⟩
    have hFb' := congrArg Subtype.val hFb
    cases b
    · change F = {x} at hFb'
      right
      rwa [← hFb']
    · change convexHull ℝ (insert v F) = {x} at hFb'
      left
      have hv_in : v ∈ ({x} : Set E) := hFb' ▸ subset_convexHull ℝ _ (mem_insert v F)
      exact (mem_singleton_iff.1 hv_in).symm
  · rintro (rfl | hx)
    · have hcone := isFace_pyr_cone hK hKne hv (F := ∅) ⟨convex_empty, empty_subset K, fun _ _ _ _ _ h => h.elim⟩
      simpa [insert_empty_eq, convexHull_singleton] using hcone
    · exact isFace_pyr_base hK hKne hv hx

theorem facesOfDim_pyr_zero [FiniteDimensional ℝ E] {K : Set E} {v : E}
    (hK : Convex ℝ K) (hKne : K.Nonempty) (hv : v ∉ affineSpan ℝ K) :
    facesOfDim (convexHull ℝ (insert v K)) 0 = insert {v} (facesOfDim K 0) ∧
      {v} ∉ facesOfDim K 0 := by
  refine ⟨?_, ?_⟩
  · ext F
    constructor
    · rintro ⟨hF, hFne, hdim⟩
      let e := pyrFaceIso hK hKne hv
      obtain ⟨⟨⟨F0, hF0⟩, b⟩, hFb⟩ := e.surjective ⟨F, hF⟩
      have hFb' := congrArg Subtype.val hFb
      cases b
      · change F0 = F at hFb'
        subst hFb'
        exact mem_insert_of_mem _ ⟨hF0, hFne, hdim⟩
      · change convexHull ℝ (insert v F0) = F at hFb'
        subst hFb'
        by_cases hF0ne : F0.Nonempty
        · exfalso
          have := finrank_vectorSpan_pyr_cone hF0.2.subset hF0ne hv
          omega
        · rw [not_nonempty_iff_eq_empty] at hF0ne
          subst hF0ne
          simp [insert_empty_eq, convexHull_singleton]
    · rintro (rfl | ⟨hF, hFne, hdim⟩)
      · have hcone := isFace_pyr_cone hK hKne hv (F := ∅)
          ⟨convex_empty, empty_subset K, fun _ _ _ _ _ h => h.elim⟩
        simpa [facesOfDim, insert_empty_eq, convexHull_singleton, vectorSpan_singleton] using hcone
      · exact ⟨isFace_pyr_base hK hKne hv hF, hFne, hdim⟩
  · rintro ⟨hF, -, -⟩
    exact hv (subset_affineSpan ℝ K (hF.2.subset (mem_singleton v)))

theorem facesOfDim_pyr_succ [FiniteDimensional ℝ E] {K : Set E} {v : E}
    (hK : Convex ℝ K) (hKne : K.Nonempty) (hv : v ∉ affineSpan ℝ K) (k : ℕ) :
    facesOfDim (convexHull ℝ (insert v K)) (k + 1) =
      facesOfDim K (k + 1) ∪ (fun F => convexHull ℝ (insert v F)) '' facesOfDim K k ∧
    Disjoint (facesOfDim K (k + 1)) ((fun F => convexHull ℝ (insert v F)) '' facesOfDim K k) ∧
    Set.InjOn (fun F => convexHull ℝ (insert v F)) (facesOfDim K k) := by
  refine ⟨?_, ?_, ?_⟩
  · ext F
    constructor
    · rintro ⟨hF, hFne, hdim⟩
      let e := pyrFaceIso hK hKne hv
      obtain ⟨⟨⟨F0, hF0⟩, b⟩, hFb⟩ := e.surjective ⟨F, hF⟩
      have hFb' := congrArg Subtype.val hFb
      cases b
      · change F0 = F at hFb'
        subst hFb'
        exact Or.inl ⟨hF0, hFne, hdim⟩
      · change convexHull ℝ (insert v F0) = F at hFb'
        subst hFb'
        by_cases hF0ne : F0.Nonempty
        · have hdim' := finrank_vectorSpan_pyr_cone hF0.2.subset hF0ne hv
          have hk : Module.finrank ℝ (vectorSpan ℝ F0) = k := by omega
          exact Or.inr ⟨F0, ⟨hF0, hF0ne, hk⟩, rfl⟩
        · exfalso
          rw [not_nonempty_iff_eq_empty] at hF0ne
          subst hF0ne
          rw [insert_empty_eq, convexHull_singleton, vectorSpan_singleton, finrank_bot] at hdim
          omega
    · rintro (⟨hF, hFne, hdim⟩ | ⟨F0, ⟨hF0, hF0ne, hdim0⟩, rfl⟩)
      · exact ⟨isFace_pyr_base hK hKne hv hF, hFne, hdim⟩
      · refine ⟨isFace_pyr_cone hK hKne hv hF0, ⟨v, subset_convexHull ℝ _ (mem_insert v F0)⟩, ?_⟩
        rw [finrank_vectorSpan_pyr_cone hF0.2.subset hF0ne hv, hdim0]
  · rw [Set.disjoint_left]
    rintro F ⟨hF, -, -⟩ ⟨F0, -, rfl⟩
    exact hv (subset_affineSpan ℝ K (hF.2.subset (subset_convexHull ℝ _ (mem_insert v F0))))
  · rintro F1 ⟨hF1, -, -⟩ F2 ⟨hF2, -, -⟩ heq
    dsimp only at heq
    have h1 := pyr_inter_base hF1.1 hF1.2.subset hv
    have h2 := pyr_inter_base hF2.1 hF2.2.subset hv
    rw [← h1, heq, h2]

end PyramidFaces

section FreeSumDual

noncomputable def uL (m : ℕ) (i : Fin (m + 1)) : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  (cVert m i, 0)

noncomputable def uR (m : ℕ) (j : Fin (m + 1)) : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
  (0, cVert m j)

theorem sum_cVert (m : ℕ) (i : Fin (m + 1)) : ∑ k : Fin (m + 1), cVert m i k = 0 := by
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have e : ∀ k : Fin (m + 1), cVert m i k = (if k = i then (1 : ℝ) else 0) - 1 / ((m : ℝ) + 1) := by
    intro k; unfold cVert; split_ifs <;> ring
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem sum_cVert_over_i (m : ℕ) : ∑ i : Fin (m + 1), cVert m i = 0 := by
  ext k
  rw [Finset.sum_apply, Pi.zero_apply]
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have e : ∀ i : Fin (m + 1), cVert m i k = (if i = k then (1 : ℝ) else 0) - 1 / ((m : ℝ) + 1) := by
    intro i; unfold cVert
    by_cases h : k = i
    · subst h; simp
    · have h' : i ≠ k := Ne.symm h
      simp [h, h']
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem dot_cVert {m : ℕ} {y : Fin (m + 1) → ℝ} (hy : ∑ k, y k = 0) (i : Fin (m + 1)) :
    ∑ k : Fin (m + 1), y k * cVert m i k = y i := by
  have e : ∀ k : Fin (m + 1),
      y k * cVert m i k = (if k = i then y k else 0) - (1 / ((m : ℝ) + 1)) * y k := by
    intro k; unfold cVert; split_ifs <;> ring
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ← Finset.mul_sum, hy, mul_zero, sub_zero]

theorem freeSumSimplex_eq_lc (m : ℕ) :
    freeSumSimplex m = Fintype.linearCombination ℝ (Sum.elim (uL m) (uR m)) ''
      stdSimplex ℝ (Fin (m + 1) ⊕ Fin (m + 1)) := by
  rw [lc_image_stdSimplex]
  unfold freeSumSimplex uL uR
  congr 1
  ext p
  simp only [mem_range, mem_union, Sum.exists, Sum.elim_inl, Sum.elim_inr]

theorem zero_mem_freeSumSimplex (m : ℕ) :
    ((0 : Fin (m + 1) → ℝ), (0 : Fin (m + 1) → ℝ)) ∈ freeSumSimplex m := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsum : ∑ i : Fin (m + 1), ((m : ℝ) + 1)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ hm.ne'
  have hcomb : ∑ i : Fin (m + 1), ((m : ℝ) + 1)⁻¹ • uL m i = (0, 0) := by
    ext k
    · simp only [Prod.fst_sum, Prod.smul_fst, uL, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ← Finset.mul_sum, Pi.zero_apply]
      have h0 := congrFun (sum_cVert_over_i m) k
      simp only [Finset.sum_apply, Pi.zero_apply] at h0
      rw [h0, mul_zero]
    · simp [uL, Prod.snd_sum]
  rw [← hcomb]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ => inv_nonneg.2 hm.le) hsum (fun i _ => ?_)
  exact subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)

noncomputable def freeSumFace (m : ℕ) (A B : Finset (Fin (m + 1))) :
    Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  convexHull ℝ (uL m '' (A : Set (Fin (m + 1))) ∪ uR m '' (B : Set (Fin (m + 1))))

noncomputable def sepFunc (m : ℕ) (A B : Finset (Fin (m + 1))) :
    ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) →ₗ[ℝ] ℝ :=
  let y : Fin (m + 1) → ℝ := fun i =>
    if i ∈ A then 1 else -((A.card : ℝ) / ((m : ℝ) + 1 - A.card))
  let z : Fin (m + 1) → ℝ := fun j =>
    if j ∈ B then 1 else -((B.card : ℝ) / ((m : ℝ) + 1 - B.card))
  { toFun := fun w => (∑ k, y k * w.1 k) + (∑ k, z k * w.2 k)
    map_add' := by
      intro w1 w2
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    map_smul' := by
      intro r w
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have e1 : ∀ k, y k * (r * w.1 k) = r * (y k * w.1 k) := fun _ => by ring
      have e2 : ∀ k, z k * (r * w.2 k) = r * (z k * w.2 k) := fun _ => by ring
      simp_rw [e1, e2, ← Finset.mul_sum]
      ring }

theorem sepFunc_eval (m : ℕ) {A B : Finset (Fin (m + 1))}
    (hA : A ≠ Finset.univ) (hB : B ≠ Finset.univ) :
    (∀ i : Fin (m + 1), sepFunc m A B (uL m i) =
        if i ∈ A then 1 else -((A.card : ℝ) / ((m : ℝ) + 1 - A.card))) ∧
    (∀ j : Fin (m + 1), sepFunc m A B (uR m j) =
        if j ∈ B then 1 else -((B.card : ℝ) / ((m : ℝ) + 1 - B.card))) ∧
    (∀ i ∉ A, sepFunc m A B (uL m i) < 1) ∧
    (∀ j ∉ B, sepFunc m A B (uR m j) < 1) := by
  have hAcard : A.card < m + 1 := by
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hA)
    simpa using hlt
  have hBcard : B.card < m + 1 := by
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hB)
    simpa using hlt
  have hAden : (0 : ℝ) < (m : ℝ) + 1 - A.card := by
    have : (A.card : ℝ) < (m : ℝ) + 1 := by exact_mod_cast hAcard
    linarith
  have hBden : (0 : ℝ) < (m : ℝ) + 1 - B.card := by
    have : (B.card : ℝ) < (m : ℝ) + 1 := by exact_mod_cast hBcard
    linarith
  let y : Fin (m + 1) → ℝ := fun i =>
    if i ∈ A then 1 else -((A.card : ℝ) / ((m : ℝ) + 1 - A.card))
  let z : Fin (m + 1) → ℝ := fun j =>
    if j ∈ B then 1 else -((B.card : ℝ) / ((m : ℝ) + 1 - B.card))
  have hy_sum : ∑ k : Fin (m + 1), y k = 0 := by
    have hcompl : (Finset.univ.filter fun k : Fin (m + 1) => k ∉ A).card = m + 1 - A.card := by
      have : Finset.univ.filter (fun k : Fin (m + 1) => k ∉ A) = Finset.univ \ A := by
        ext k; simp
      rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hsplit : ∑ k : Fin (m + 1), y k =
        (∑ k ∈ Finset.univ.filter (fun k => k ∈ A), y k) +
        (∑ k ∈ Finset.univ.filter (fun k => k ∉ A), y k) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k ∈ A) y).symm
    rw [hsplit]
    have h1 : ∑ k ∈ Finset.univ.filter (fun k => k ∈ A), y k = (A.card : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun k hk => by
        simp [y, (Finset.mem_filter.1 hk).2])]
      simp
    have h2 : ∑ k ∈ Finset.univ.filter (fun k => k ∉ A), y k =
        -((m + 1 - A.card : ℕ) : ℝ) * ((A.card : ℝ) / ((m : ℝ) + 1 - A.card)) := by
      rw [Finset.sum_congr rfl (g := fun _ => -((A.card : ℝ) / ((m : ℝ) + 1 - A.card)))
        (fun k hk => by simp [y, (Finset.mem_filter.1 hk).2])]
      rw [Finset.sum_const, hcompl, nsmul_eq_mul]
      ring
    rw [h1, h2, Nat.cast_sub hAcard.le]
    push_cast
    field_simp [hAden.ne']
    ring
  have hz_sum : ∑ k : Fin (m + 1), z k = 0 := by
    have hcompl : (Finset.univ.filter fun k : Fin (m + 1) => k ∉ B).card = m + 1 - B.card := by
      have : Finset.univ.filter (fun k : Fin (m + 1) => k ∉ B) = Finset.univ \ B := by
        ext k; simp
      rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hsplit : ∑ k : Fin (m + 1), z k =
        (∑ k ∈ Finset.univ.filter (fun k => k ∈ B), z k) +
        (∑ k ∈ Finset.univ.filter (fun k => k ∉ B), z k) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k ∈ B) z).symm
    rw [hsplit]
    have h1 : ∑ k ∈ Finset.univ.filter (fun k => k ∈ B), z k = (B.card : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun k hk => by
        simp [z, (Finset.mem_filter.1 hk).2])]
      simp
    have h2 : ∑ k ∈ Finset.univ.filter (fun k => k ∉ B), z k =
        -((m + 1 - B.card : ℕ) : ℝ) * ((B.card : ℝ) / ((m : ℝ) + 1 - B.card)) := by
      rw [Finset.sum_congr rfl (g := fun _ => -((B.card : ℝ) / ((m : ℝ) + 1 - B.card)))
        (fun k hk => by simp [z, (Finset.mem_filter.1 hk).2])]
      rw [Finset.sum_const, hcompl, nsmul_eq_mul]
      ring
    rw [h1, h2, Nat.cast_sub hBcard.le]
    push_cast
    field_simp [hBden.ne']
    ring
  have hL : ∀ i, sepFunc m A B (uL m i) = y i := by
    intro i
    change (∑ k, y k * cVert m i k) + (∑ k, z k * 0) = y i
    simp [dot_cVert hy_sum]
  have hR : ∀ j, sepFunc m A B (uR m j) = z j := by
    intro j
    change (∑ k, y k * 0) + (∑ k, z k * cVert m j k) = z j
    simp [dot_cVert hz_sum]
  refine ⟨hL, hR, fun i hi => ?_, fun j hj => ?_⟩
  · rw [hL i]
    dsimp only [y]
    rw [if_neg hi]
    have : 0 ≤ (A.card : ℝ) / ((m : ℝ) + 1 - A.card) := div_nonneg (Nat.cast_nonneg _) hAden.le
    linarith
  · rw [hR j]
    dsimp only [z]
    rw [if_neg hj]
    have : 0 ≤ (B.card : ℝ) / ((m : ℝ) + 1 - B.card) := div_nonneg (Nat.cast_nonneg _) hBden.le
    linarith

theorem freeSumFace_eq_exposed (m : ℕ) {A B : Finset (Fin (m + 1))}
    (hA : A ≠ Finset.univ) (hB : B ≠ Finset.univ) :
    (∀ w ∈ freeSumSimplex m, sepFunc m A B w ≤ 1) ∧
    freeSumFace m A B = {w ∈ freeSumSimplex m | sepFunc m A B w = 1} := by
  obtain ⟨hL, hR, hLlt, hRlt⟩ := sepFunc_eval m hA hB
  have hle_gen : ∀ s : Fin (m + 1) ⊕ Fin (m + 1),
      sepFunc m A B (Sum.elim (uL m) (uR m) s) ≤ 1 := by
    rintro (i | j)
    · by_cases hi : i ∈ A
      · rw [Sum.elim_inl, hL i, if_pos hi]
      · exact (hLlt i hi).le
    · by_cases hj : j ∈ B
      · rw [Sum.elim_inr, hR j, if_pos hj]
      · exact (hRlt j hj).le
  have hle : ∀ w ∈ freeSumSimplex m, sepFunc m A B w ≤ 1 := by
    intro w hw
    rw [freeSumSimplex_eq_lc] at hw
    obtain ⟨μ, hμ, rfl⟩ := hw
    rw [Fintype.linearCombination_apply, map_sum]
    calc
      ∑ s, sepFunc m A B (μ s • Sum.elim (uL m) (uR m) s)
        = ∑ s, μ s * sepFunc m A B (Sum.elim (uL m) (uR m) s) := by
          exact Finset.sum_congr rfl fun s _ => by simp
      _ ≤ ∑ s, μ s * 1 := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hle_gen s) (hμ.1 s)
      _ = 1 := by simp [hμ.2]
  refine ⟨hle, Subset.antisymm ?_ ?_⟩
  · apply convexHull_min
    · rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩), by rw [hL i, if_pos (Finset.mem_coe.1 hi)]⟩
      · exact ⟨subset_convexHull ℝ _ (Or.inr ⟨j, rfl⟩), by rw [hR j, if_pos (Finset.mem_coe.1 hj)]⟩
    · refine (convex_convexHull ℝ _).inter ?_
      intro x hx y hy a b _ _ hab
      change sepFunc m A B (a • x + b • y) = 1
      have hx' : sepFunc m A B x = 1 := hx
      have hy' : sepFunc m A B y = 1 := hy
      simp [hx', hy', hab]
  · rintro w ⟨hw, hw1⟩
    rw [freeSumSimplex_eq_lc] at hw
    obtain ⟨μ, hμ, rfl⟩ := hw
    have hdiff : ∑ s, μ s * (1 - sepFunc m A B (Sum.elim (uL m) (uR m) s)) = 0 := by
      have e : ∀ s, μ s * (1 - sepFunc m A B (Sum.elim (uL m) (uR m) s)) =
          μ s - sepFunc m A B (μ s • Sum.elim (uL m) (uR m) s) := fun s => by simp; ring
      simp_rw [e, Finset.sum_sub_distrib, hμ.2, ← map_sum, ← Fintype.linearCombination_apply]
      linarith [show sepFunc m A B (Fintype.linearCombination ℝ (Sum.elim (uL m) (uR m)) μ) = 1 from hw1]
    have hzero : ∀ s, μ s * (1 - sepFunc m A B (Sum.elim (uL m) (uR m) s)) = 0 := fun s =>
      (Finset.sum_eq_zero_iff_of_nonneg fun s' _ =>
        mul_nonneg (hμ.1 s') (sub_nonneg.2 (hle_gen s'))).1 hdiff s (Finset.mem_univ s)
    let supp : Finset (Fin (m + 1) ⊕ Fin (m + 1)) :=
      Finset.univ.filter fun s => 0 < μ s
    have hsupp_sum : ∑ s ∈ supp, μ s = 1 := by
      rw [← hμ.2]
      exact Finset.sum_subset (Finset.subset_univ supp) fun s _ hs => by
        have hnot : ¬ (0 < μ s) := fun hpos => hs (Finset.mem_filter.2 ⟨Finset.mem_univ s, hpos⟩)
        linarith [hμ.1 s]
    have hsupp_eq : Fintype.linearCombination ℝ (Sum.elim (uL m) (uR m)) μ =
        ∑ s ∈ supp, μ s • Sum.elim (uL m) (uR m) s := by
      rw [Fintype.linearCombination_apply]
      symm
      exact Finset.sum_subset (Finset.subset_univ supp) fun s _ hs => by
        have hnot : ¬ (0 < μ s) := fun hpos => hs (Finset.mem_filter.2 ⟨Finset.mem_univ s, hpos⟩)
        have h0 : μ s = 0 := by linarith [hμ.1 s]
        rw [h0, zero_smul]
    rw [hsupp_eq]
    refine (convex_convexHull ℝ _).sum_mem (fun s _ => hμ.1 s) hsupp_sum (fun s hs => ?_)
    have hpos : 0 < μ s := (Finset.mem_filter.1 hs).2
    have h1 : sepFunc m A B (Sum.elim (uL m) (uR m) s) = 1 := by
      rcases mul_eq_zero.1 (hzero s) with h | h
      · exact absurd h hpos.ne'
      · linarith
    rcases s with i | j
    · have hiA : i ∈ A := by
        by_contra hni
        simp only [Sum.elim_inl] at h1
        linarith [hLlt i hni]
      exact subset_convexHull ℝ _ (Or.inl ⟨i, hiA, rfl⟩)
    · have hjB : j ∈ B := by
        by_contra hnj
        simp only [Sum.elim_inr] at h1
        linarith [hRlt j hnj]
      exact subset_convexHull ℝ _ (Or.inr ⟨j, hjB, rfl⟩)

theorem freeSumFace_isFace (m : ℕ) {A B : Finset (Fin (m + 1))}
    (hA : A ≠ Finset.univ) (hB : B ≠ Finset.univ) :
    IsFace (freeSumSimplex m) (freeSumFace m A B) := by
  obtain ⟨hle, heq⟩ := freeSumFace_eq_exposed m hA hB
  rw [heq]
  refine ⟨?_, fun _ hw => hw.1, ?_⟩
  · refine (convex_convexHull ℝ _).inter ?_
    intro x hx y hy a b _ _ hab
    change sepFunc m A B (a • x + b • y) = 1
    have hx' : sepFunc m A B x = 1 := hx
    have hy' : sepFunc m A B y = 1 := hy
    simp [hx', hy', hab]
  · rintro x hx y hy _ ⟨-, hz1⟩ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hx, ?_⟩
    have hxle := hle x hx
    have hyle := hle y hy
    have hz' : a * sepFunc m A B x + b * sepFunc m A B y = 1 := by
      simpa using hz1
    nlinarith

theorem freeSumFace_ne_full (m : ℕ) {A B : Finset (Fin (m + 1))}
    (hA : A ≠ Finset.univ) (hB : B ≠ Finset.univ) :
    freeSumFace m A B ≠ freeSumSimplex m := by
  obtain ⟨-, heq⟩ := freeSumFace_eq_exposed m hA hB
  obtain ⟨-, -, hLlt, -⟩ := sepFunc_eval m hA hB
  have hex : ∃ i : Fin (m + 1), i ∉ A := by
    by_contra h
    push Not at h
    exact hA (Finset.eq_univ_of_forall h)
  obtain ⟨i, hi⟩ := hex
  intro hfull
  have hmem : uL m i ∈ freeSumFace m A B := hfull ▸ subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)
  rw [heq] at hmem
  linarith [hLlt i hi, show sepFunc m A B (uL m i) = 1 from hmem.2]

theorem freeSumFace_subset_iff (m : ℕ) {A B A' B' : Finset (Fin (m + 1))}
    (hA' : A' ≠ Finset.univ) (hB' : B' ≠ Finset.univ) :
    freeSumFace m A B ⊆ freeSumFace m A' B' ↔ A ⊆ A' ∧ B ⊆ B' := by
  constructor
  · intro hsub
    obtain ⟨-, heq'⟩ := freeSumFace_eq_exposed m hA' hB'
    obtain ⟨-, -, hLlt', hRlt'⟩ := sepFunc_eval m hA' hB'
    constructor
    · intro i hi
      have hmem : uL m i ∈ freeSumFace m A' B' := hsub (subset_convexHull ℝ _ (Or.inl ⟨i, hi, rfl⟩))
      rw [heq'] at hmem
      by_contra hni
      linarith [hLlt' i hni, show sepFunc m A B (uL m i) = sepFunc m A B (uL m i) from rfl,
        show sepFunc m A' B' (uL m i) = 1 from hmem.2]
    · intro j hj
      have hmem : uR m j ∈ freeSumFace m A' B' := hsub (subset_convexHull ℝ _ (Or.inr ⟨j, hj, rfl⟩))
      rw [heq'] at hmem
      by_contra hnj
      linarith [hRlt' j hnj, show sepFunc m A' B' (uR m j) = 1 from hmem.2]
  · rintro ⟨hAA', hBB'⟩
    exact convexHull_mono (union_subset_union (image_mono (Finset.coe_subset.2 hAA'))
      (image_mono (Finset.coe_subset.2 hBB')))

theorem freeSum_eq_of_zero_mem {m : ℕ} {G : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))}
    (hG : IsFace (freeSumSimplex m) G)
    (h0 : ((0 : Fin (m + 1) → ℝ), (0 : Fin (m + 1) → ℝ)) ∈ G) :
    G = freeSumSimplex m := by
  apply Subset.antisymm hG.2.subset
  apply convexHull_min _ hG.1
  by_cases hm0 : m = 0
  · subst hm0
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · have hi : cVert 0 i = 0 := by
        ext k; fin_cases i; fin_cases k; simp [cVert]
      simpa [uL, hi] using h0
    · have hj : cVert 0 j = 0 := by
        ext k; fin_cases j; fin_cases k; simp [cVert]
      simpa [uR, hj] using h0
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm0)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · let w' := ∑ i' ∈ Finset.univ.erase i, (m : ℝ)⁻¹ • uL m i'
      have hcard : (Finset.univ.erase i : Finset (Fin (m + 1))).card = m := by
        simp [Finset.card_erase_of_mem]
      have hw'_mem : w' ∈ freeSumSimplex m := by
        refine (convex_convexHull ℝ _).sum_mem (fun _ _ => inv_nonneg.2 hm_pos.le) ?_
          (fun i' _ => subset_convexHull ℝ _ (Or.inl ⟨i', rfl⟩))
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
      have hseg : ((0 : Fin (m + 1) → ℝ), (0 : Fin (m + 1) → ℝ)) ∈ openSegment ℝ (uL m i) w' := by
        refine ⟨((m : ℝ) + 1)⁻¹, (m : ℝ) / ((m : ℝ) + 1), by positivity, by positivity,
          by field_simp; ring, ?_⟩
        ext k
        · simp only [Prod.fst_add, Prod.smul_fst, uL, w', Prod.fst_sum, Finset.sum_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          rw [Finset.mul_sum]
          have e1 : ∀ i' ∈ Finset.univ.erase i,
              (m : ℝ) / ((m : ℝ) + 1) * ((m : ℝ)⁻¹ * cVert m i' k) =
                ((m : ℝ) + 1)⁻¹ * cVert m i' k := fun _ _ => by field_simp
          rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, ← mul_add,
            Finset.add_sum_erase Finset.univ (fun i' => cVert m i' k) (Finset.mem_univ i)]
          have h0' := congrFun (sum_cVert_over_i m) k
          simp only [Finset.sum_apply, Pi.zero_apply] at h0'
          rw [h0', mul_zero]
        · simp [uL, w', Prod.snd_sum]
      exact hG.2.2 (subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)) hw'_mem h0 hseg
    · let w' := ∑ j' ∈ Finset.univ.erase j, (m : ℝ)⁻¹ • uR m j'
      have hcard : (Finset.univ.erase j : Finset (Fin (m + 1))).card = m := by
        simp [Finset.card_erase_of_mem]
      have hw'_mem : w' ∈ freeSumSimplex m := by
        refine (convex_convexHull ℝ _).sum_mem (fun _ _ => inv_nonneg.2 hm_pos.le) ?_
          (fun j' _ => subset_convexHull ℝ _ (Or.inr ⟨j', rfl⟩))
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
      have hseg : ((0 : Fin (m + 1) → ℝ), (0 : Fin (m + 1) → ℝ)) ∈ openSegment ℝ (uR m j) w' := by
        refine ⟨((m : ℝ) + 1)⁻¹, (m : ℝ) / ((m : ℝ) + 1), by positivity, by positivity,
          by field_simp; ring, ?_⟩
        ext k
        · simp [uR, w', Prod.fst_sum]
        · simp only [Prod.snd_add, Prod.smul_snd, uR, w', Prod.snd_sum, Finset.sum_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          rw [Finset.mul_sum]
          have e1 : ∀ j' ∈ Finset.univ.erase j,
              (m : ℝ) / ((m : ℝ) + 1) * ((m : ℝ)⁻¹ * cVert m j' k) =
                ((m : ℝ) + 1)⁻¹ * cVert m j' k := fun _ _ => by field_simp
          rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, ← mul_add,
            Finset.add_sum_erase Finset.univ (fun j' => cVert m j' k) (Finset.mem_univ j)]
          have h0' := congrFun (sum_cVert_over_i m) k
          simp only [Finset.sum_apply, Pi.zero_apply] at h0'
          rw [h0', mul_zero]
      exact hG.2.2 (subset_convexHull ℝ _ (Or.inr ⟨j, rfl⟩)) hw'_mem h0 hseg

theorem freeSum_face_classify {m : ℕ} {G : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))}
    (hG : IsFace (freeSumSimplex m) G) :
    G = freeSumSimplex m ∨
      ∃ A B : Finset (Fin (m + 1)), A ≠ Finset.univ ∧ B ≠ Finset.univ ∧ G = freeSumFace m A B := by
  classical
  let A : Finset (Fin (m + 1)) := Finset.univ.filter fun i => uL m i ∈ G
  let B : Finset (Fin (m + 1)) := Finset.univ.filter fun j => uR m j ∈ G
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  by_cases hA : A = Finset.univ
  · left
    have hall : ∀ i : Fin (m + 1), uL m i ∈ G := fun i => by
      have : i ∈ A := hA.symm ▸ Finset.mem_univ i
      exact (Finset.mem_filter.1 this).2
    have h0 : ((0 : Fin (m + 1) → ℝ), (0 : Fin (m + 1) → ℝ)) ∈ G := by
      have hsum : ∑ i : Fin (m + 1), ((m : ℝ) + 1)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; exact mul_inv_cancel₀ hm1.ne'
      have hcomb : ∑ i : Fin (m + 1), ((m : ℝ) + 1)⁻¹ • uL m i = (0, 0) := by
        ext k
        · simp only [Prod.fst_sum, Prod.smul_fst, uL, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            ← Finset.mul_sum, Pi.zero_apply]
          have h0' := congrFun (sum_cVert_over_i m) k
          simp only [Finset.sum_apply, Pi.zero_apply] at h0'
          rw [h0', mul_zero]
        · simp [uL, Prod.snd_sum]
      rw [← hcomb]
      exact hG.1.sum_mem (fun _ _ => inv_nonneg.2 hm1.le) hsum (fun i _ => hall i)
    exact freeSum_eq_of_zero_mem hG h0
  · by_cases hB : B = Finset.univ
    · left
      have hall : ∀ j : Fin (m + 1), uR m j ∈ G := fun j => by
        have : j ∈ B := hB.symm ▸ Finset.mem_univ j
        exact (Finset.mem_filter.1 this).2
      have h0 : ((0 : Fin (m + 1) → ℝ), (0 : Fin (m + 1) → ℝ)) ∈ G := by
        have hsum : ∑ j : Fin (m + 1), ((m : ℝ) + 1)⁻¹ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; exact mul_inv_cancel₀ hm1.ne'
        have hcomb : ∑ j : Fin (m + 1), ((m : ℝ) + 1)⁻¹ • uR m j = (0, 0) := by
          ext k
          · simp [uR, Prod.fst_sum]
          · simp only [Prod.snd_sum, Prod.smul_snd, uR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              ← Finset.mul_sum, Pi.zero_apply]
            have h0' := congrFun (sum_cVert_over_i m) k
            simp only [Finset.sum_apply, Pi.zero_apply] at h0'
            rw [h0', mul_zero]
        rw [← hcomb]
        exact hG.1.sum_mem (fun _ _ => inv_nonneg.2 hm1.le) hsum (fun j _ => hall j)
      exact freeSum_eq_of_zero_mem hG h0
    · right
      refine ⟨A, B, hA, hB, Subset.antisymm ?_ ?_⟩
      · intro w hwG
        have hwF : w ∈ freeSumSimplex m := hG.2.subset hwG
        rw [freeSumSimplex_eq_lc] at hwF
        obtain ⟨μ, hμ, rfl⟩ := hwF
        have hgen_mem : ∀ s : Fin (m + 1) ⊕ Fin (m + 1), 0 < μ s →
            Sum.elim (uL m) (uR m) s ∈ G := by
          intro s hpos
          have hle : μ s ≤ 1 := by
            have := Finset.single_le_sum (fun t _ => hμ.1 t) (Finset.mem_univ s)
            linarith [hμ.2]
          rcases hle.lt_or_eq with hlt | heq
          · have h1 : 0 < 1 - μ s := by linarith
            let w' := ∑ t ∈ Finset.univ.erase s, (μ t / (1 - μ s)) • Sum.elim (uL m) (uR m) t
            have hsum_er : ∑ t ∈ Finset.univ.erase s, μ t = 1 - μ s := by
              have := Finset.add_sum_erase _ μ (Finset.mem_univ s)
              linarith [hμ.2]
            have hw'_mem : w' ∈ freeSumSimplex m := by
              refine (convex_convexHull ℝ _).sum_mem
                (fun t _ => div_nonneg (hμ.1 t) h1.le) ?_ (fun t _ => ?_)
              · rw [← Finset.sum_div, hsum_er, div_self h1.ne']
              · rcases t with i | j
                · exact subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)
                · exact subset_convexHull ℝ _ (Or.inr ⟨j, rfl⟩)
            have hseg : Fintype.linearCombination ℝ (Sum.elim (uL m) (uR m)) μ ∈
                openSegment ℝ (Sum.elim (uL m) (uR m) s) w' := by
              refine ⟨μ s, 1 - μ s, hpos, h1, by ring, ?_⟩
              rw [Fintype.linearCombination_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
              congr 1
              dsimp only [w']
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun t _ => by
                rw [smul_smul, mul_div_cancel₀ _ h1.ne']
            have hgen_in : Sum.elim (uL m) (uR m) s ∈ freeSumSimplex m := by
              rcases s with i | j
              · exact subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)
              · exact subset_convexHull ℝ _ (Or.inr ⟨j, rfl⟩)
            exact hG.2.2 hgen_in hw'_mem hwG hseg
          · have hrest : ∀ t ≠ s, μ t = 0 := by
              intro t hts
              have hle' : μ s + μ t ≤ 1 := by
                have hsub : ({s, t} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
                have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => hμ.1 r)
                rw [Finset.sum_pair hts.symm] at this
                linarith [hμ.2]
              linarith [hμ.1 t]
            have hweq : Fintype.linearCombination ℝ (Sum.elim (uL m) (uR m)) μ =
                Sum.elim (uL m) (uR m) s := by
              rw [Fintype.linearCombination_apply, Finset.sum_eq_single s]
              · rw [heq, one_smul]
              · intro t _ hts; rw [hrest t hts, zero_smul]
              · intro h; exact absurd (Finset.mem_univ s) h
            exact hweq ▸ hwG
        let supp : Finset (Fin (m + 1) ⊕ Fin (m + 1)) := Finset.univ.filter fun s => 0 < μ s
        have hsupp_sum : ∑ s ∈ supp, μ s = 1 := by
          rw [← hμ.2]
          exact Finset.sum_subset (Finset.subset_univ supp) fun s _ hs => by
            have hnot : ¬ (0 < μ s) := fun h => hs (Finset.mem_filter.2 ⟨Finset.mem_univ s, h⟩)
            linarith [hμ.1 s]
        have hsupp_eq : Fintype.linearCombination ℝ (Sum.elim (uL m) (uR m)) μ =
            ∑ s ∈ supp, μ s • Sum.elim (uL m) (uR m) s := by
          rw [Fintype.linearCombination_apply]
          symm
          exact Finset.sum_subset (Finset.subset_univ supp) fun s _ hs => by
            have hnot : ¬ (0 < μ s) := fun h => hs (Finset.mem_filter.2 ⟨Finset.mem_univ s, h⟩)
            have h0 : μ s = 0 := by linarith [hμ.1 s]
            rw [h0, zero_smul]
        rw [hsupp_eq]
        refine (convex_convexHull ℝ _).sum_mem (fun s _ => hμ.1 s) hsupp_sum (fun s hs => ?_)
        have hmemG := hgen_mem s (Finset.mem_filter.1 hs).2
        rcases s with i | j
        · exact subset_convexHull ℝ _ (Or.inl ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hmemG⟩, rfl⟩)
        · exact subset_convexHull ℝ _ (Or.inr ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hmemG⟩, rfl⟩)
      · apply convexHull_min _ hG.1
        rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact (Finset.mem_filter.1 hi).2
        · exact (Finset.mem_filter.1 hj).2

noncomputable def prodSimplex_dualIso_freeSum (m : ℕ) :
    {F : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) //
        IsFace (stdSimplex ℝ (Fin (m + 1)) ×ˢ stdSimplex ℝ (Fin (m + 1))) F} ≃o
      OrderDual {G : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) //
        IsFace (freeSumSimplex m) G} := by
  classical
  let toF : {F : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) //
      IsFace (stdSimplex ℝ (Fin (m + 1)) ×ˢ stdSimplex ℝ (Fin (m + 1))) F} →
      OrderDual {G : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) //
        IsFace (freeSumSimplex m) G} := fun F =>
    if hne : F.1.Nonempty then
      let A : Finset (Fin (m + 1)) := Finset.univ.filter fun i => ∃ p ∈ F.1, 0 < p.1 i
      let B : Finset (Fin (m + 1)) := Finset.univ.filter fun j => ∃ p ∈ F.1, 0 < p.2 j
      have hAc : Finset.univ \ A ≠ Finset.univ := by
        obtain ⟨p, hp⟩ := hne
        have hp1 : p.1 ∈ stdSimplex ℝ (Fin (m + 1)) := (F.2.2.subset hp).1
        have hex : ∃ i, 0 < p.1 i := by
          by_contra h
          push Not at h
          have : ∑ i, p.1 i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hp1.1 i)
          linarith [hp1.2]
        obtain ⟨i, hi⟩ := hex
        intro heq
        have hiA : i ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ i, p, hp, hi⟩
        have : i ∈ Finset.univ \ A := heq.symm ▸ Finset.mem_univ i
        exact (Finset.mem_sdiff.1 this).2 hiA
      have hBc : Finset.univ \ B ≠ Finset.univ := by
        obtain ⟨p, hp⟩ := hne
        have hp2 : p.2 ∈ stdSimplex ℝ (Fin (m + 1)) := (F.2.2.subset hp).2
        have hex : ∃ j, 0 < p.2 j := by
          by_contra h
          push Not at h
          have : ∑ j, p.2 j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hp2.1 j)
          linarith [hp2.2]
        obtain ⟨j, hj⟩ := hex
        intro heq
        have hjB : j ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ j, p, hp, hj⟩
        have : j ∈ Finset.univ \ B := heq.symm ▸ Finset.mem_univ j
        exact (Finset.mem_sdiff.1 this).2 hjB
      OrderDual.toDual ⟨freeSumFace m (Finset.univ \ A) (Finset.univ \ B),
        freeSumFace_isFace m hAc hBc⟩
    else
      OrderDual.toDual ⟨freeSumSimplex m, convex_convexHull ℝ _, ⟨Subset.rfl, fun _ hx _ _ _ _ _ => hx⟩⟩
  have htoF_prod : ∀ (A B : Finset (Fin (m + 1))) (hAne : A.Nonempty) (hBne : B.Nonempty),
      toF ⟨simplexFace A ×ˢ simplexFace B, isFace_prod (simplexFace_isFace A) (simplexFace_isFace B)⟩ =
        OrderDual.toDual ⟨freeSumFace m (Finset.univ \ A) (Finset.univ \ B),
          freeSumFace_isFace m (by
            obtain ⟨a, ha⟩ := hAne
            intro heq; exact (Finset.mem_sdiff.1 (heq.symm ▸ Finset.mem_univ a)).2 ha)
            (by
            obtain ⟨b, hb⟩ := hBne
            intro heq; exact (Finset.mem_sdiff.1 (heq.symm ▸ Finset.mem_univ b)).2 hb)⟩ := by
    intro A B hAne hBne
    have hne : (simplexFace A ×ˢ simplexFace B).Nonempty :=
      ((simplexFace_nonempty_iff A).2 hAne).prod ((simplexFace_nonempty_iff B).2 hBne)
    dsimp only [toF]
    rw [dif_pos hne]
    apply congrArg OrderDual.toDual
    apply Subtype.ext
    have hAeq : Finset.univ.filter (fun i => ∃ p ∈ simplexFace A ×ˢ simplexFace B, 0 < p.1 i) = A := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, ⟨⟨-, hpA⟩, -⟩, hpos⟩
        by_contra hni
        linarith [hpA i hni]
      · intro hi
        obtain ⟨q, hq⟩ := (simplexFace_nonempty_iff B).2 hBne
        refine ⟨(Pi.single i 1, q), ⟨⟨single_mem_stdSimplex ℝ i, fun k hk => ?_⟩, hq⟩, by simp⟩
        have hki : k ≠ i := fun h => hk (h ▸ hi)
        simp [hki]
    have hBeq : Finset.univ.filter (fun j => ∃ p ∈ simplexFace A ×ˢ simplexFace B, 0 < p.2 j) = B := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, ⟨-, ⟨-, hpB⟩⟩, hpos⟩
        by_contra hnj
        linarith [hpB j hnj]
      · intro hj
        obtain ⟨q, hq⟩ := (simplexFace_nonempty_iff A).2 hAne
        refine ⟨(q, Pi.single j 1), ⟨hq, ⟨single_mem_stdSimplex ℝ j, fun k hk => ?_⟩⟩, by simp⟩
        have hkj : k ≠ j := fun h => hk (h ▸ hj)
        simp [hkj]
    show freeSumFace m
        (Finset.univ \ Finset.univ.filter (fun i => ∃ p ∈ simplexFace A ×ˢ simplexFace B, 0 < p.1 i))
        (Finset.univ \ Finset.univ.filter (fun j => ∃ p ∈ simplexFace A ×ˢ simplexFace B, 0 < p.2 j)) =
      freeSumFace m (Finset.univ \ A) (Finset.univ \ B)
    rw [hAeq, hBeq]
  have htoF_empty : toF ⟨∅, convex_empty, empty_subset _, fun _ _ _ _ _ h => h.elim⟩ =
      OrderDual.toDual ⟨freeSumSimplex m, convex_convexHull ℝ _, ⟨Subset.rfl, fun _ hx _ _ _ _ _ => hx⟩⟩ := by
    dsimp only [toF]
    rw [dif_neg Set.not_nonempty_empty]
  have hsurj : Function.Surjective toF := by
    intro G'
    let G := OrderDual.ofDual G'
    rcases freeSum_face_classify G.2 with hfull | ⟨A', B', hA', hB', hGeq⟩
    · refine ⟨⟨∅, convex_empty, empty_subset _, fun _ _ _ _ _ h => h.elim⟩, ?_⟩
      rw [htoF_empty]
      apply OrderDual.ofDual.injective
      apply Subtype.ext
      exact hfull.symm
    · let A := Finset.univ \ A'
      let B := Finset.univ \ B'
      have hAne : A.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        exact hA' (Finset.eq_univ_of_forall fun i => by
          by_contra hni
          have : i ∈ A := Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hni⟩
          rw [h] at this; exact Finset.notMem_empty i this)
      have hBne : B.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        exact hB' (Finset.eq_univ_of_forall fun j => by
          by_contra hnj
          have : j ∈ B := Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hnj⟩
          rw [h] at this; exact Finset.notMem_empty j this)
      refine ⟨⟨simplexFace A ×ˢ simplexFace B, isFace_prod (simplexFace_isFace A) (simplexFace_isFace B)⟩, ?_⟩
      rw [htoF_prod A B hAne hBne]
      apply OrderDual.ofDual.injective
      apply Subtype.ext
      have hAA : Finset.univ \ A = A' := by
        ext i; simp [A]
      have hBB : Finset.univ \ B = B' := by
        ext j; simp [B]
      show freeSumFace m (Finset.univ \ A) (Finset.univ \ B) = G.1
      rw [hAA, hBB, hGeq]
  have hrel : ∀ F1 F2, toF F1 ≤ toF F2 ↔ F1 ≤ F2 := by
    rintro ⟨F1, hF1⟩ ⟨F2, hF2⟩
    by_cases h1 : F1.Nonempty
    · obtain ⟨F1a, F1b, h1a, h1b, h1ane, h1bne, rfl⟩ := isFace_prod_decomp hF1 h1
      obtain ⟨A1, rfl⟩ := eq_simplexFace_of_isFace h1a
      obtain ⟨B1, rfl⟩ := eq_simplexFace_of_isFace h1b
      have hA1ne := (simplexFace_nonempty_iff A1).1 h1ane
      have hB1ne := (simplexFace_nonempty_iff B1).1 h1bne
      rw [htoF_prod A1 B1 hA1ne hB1ne]
      by_cases h2 : F2.Nonempty
      · obtain ⟨F2a, F2b, h2a, h2b, h2ane, h2bne, rfl⟩ := isFace_prod_decomp hF2 h2
        obtain ⟨A2, rfl⟩ := eq_simplexFace_of_isFace h2a
        obtain ⟨B2, rfl⟩ := eq_simplexFace_of_isFace h2b
        have hA2ne := (simplexFace_nonempty_iff A2).1 h2ane
        have hB2ne := (simplexFace_nonempty_iff B2).1 h2bne
        rw [htoF_prod A2 B2 hA2ne hB2ne]
        have hA1c : Finset.univ \ A1 ≠ Finset.univ := by
          obtain ⟨a, ha⟩ := hA1ne
          intro heq; exact (Finset.mem_sdiff.1 (heq.symm ▸ Finset.mem_univ a)).2 ha
        have hB1c : Finset.univ \ B1 ≠ Finset.univ := by
          obtain ⟨b, hb⟩ := hB1ne
          intro heq; exact (Finset.mem_sdiff.1 (heq.symm ▸ Finset.mem_univ b)).2 hb
        change freeSumFace m (Finset.univ \ A2) (Finset.univ \ B2) ⊆
            freeSumFace m (Finset.univ \ A1) (Finset.univ \ B1) ↔
            simplexFace A1 ×ˢ simplexFace B1 ⊆ simplexFace A2 ×ˢ simplexFace B2
        rw [freeSumFace_subset_iff m hA1c hB1c]
        constructor
        · rintro ⟨hA, hB⟩
          have hA' : A1 ⊆ A2 := fun a ha => by
            by_contra hna
            exact (Finset.mem_sdiff.1 (hA (Finset.mem_sdiff.2 ⟨Finset.mem_univ a, hna⟩))).2 ha
          have hB' : B1 ⊆ B2 := fun b hb => by
            by_contra hnb
            exact (Finset.mem_sdiff.1 (hB (Finset.mem_sdiff.2 ⟨Finset.mem_univ b, hnb⟩))).2 hb
          exact prod_mono (simplexFace_subset_iff.2 hA') (simplexFace_subset_iff.2 hB')
        · intro hsub
          have hA' : A1 ⊆ A2 := simplexFace_subset_iff.1
            (fun x hx => (hsub (show (x, h1bne.some) ∈ simplexFace A1 ×ˢ simplexFace B1 from ⟨hx, h1bne.some_mem⟩)).1)
          have hB' : B1 ⊆ B2 := simplexFace_subset_iff.1
            (fun y hy => (hsub (show (h1ane.some, y) ∈ simplexFace A1 ×ˢ simplexFace B1 from ⟨h1ane.some_mem, hy⟩)).2)
          exact ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl hA',
            Finset.sdiff_subset_sdiff Finset.Subset.rfl hB'⟩
      · rw [not_nonempty_iff_eq_empty] at h2
        subst h2
        rw [htoF_empty]
        have hA1c : Finset.univ \ A1 ≠ Finset.univ := by
          obtain ⟨a, ha⟩ := hA1ne
          intro heq; exact (Finset.mem_sdiff.1 (heq.symm ▸ Finset.mem_univ a)).2 ha
        have hB1c : Finset.univ \ B1 ≠ Finset.univ := by
          obtain ⟨b, hb⟩ := hB1ne
          intro heq; exact (Finset.mem_sdiff.1 (heq.symm ▸ Finset.mem_univ b)).2 hb
        change freeSumSimplex m ⊆ freeSumFace m (Finset.univ \ A1) (Finset.univ \ B1) ↔
            simplexFace A1 ×ˢ simplexFace B1 ⊆ ∅
        constructor
        · intro hsub
          exfalso
          exact freeSumFace_ne_full m hA1c hB1c
            (Subset.antisymm (freeSumFace_isFace m hA1c hB1c).2.subset hsub)
        · intro hsub
          exfalso
          exact h1.ne_empty (subset_empty_iff.1 hsub)
    · rw [not_nonempty_iff_eq_empty] at h1
      subst h1
      rw [htoF_empty]
      have h1' : (⟨∅, hF1⟩ : {F : Set _ // IsFace _ F}) ≤ ⟨F2, hF2⟩ := empty_subset F2
      have h2' : OrderDual.toDual ⟨freeSumSimplex m, convex_convexHull ℝ _, ⟨Subset.rfl, fun _ hx _ _ _ _ _ => hx⟩⟩ ≤
          toF ⟨F2, hF2⟩ := (OrderDual.ofDual (toF ⟨F2, hF2⟩)).2.2.subset
      exact ⟨fun _ => h1', fun _ => h2'⟩
  have hinj : Function.Injective toF := fun F1 F2 h =>
    le_antisymm ((hrel F1 F2).1 h.le) ((hrel F2 F1).1 h.ge)
  exact { Equiv.ofBijective toF ⟨hinj, hsurj⟩ with map_rel_iff' := hrel _ _ }

theorem zeroSumPolar_eq (m : ℕ) :
    zeroSumPolar m (centeredSimplex m ×ˢ centeredSimplex m) =
      (fun p => (-((m : ℝ) + 1)) • p) '' freeSumSimplex m := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  apply Subset.antisymm
  · rintro ⟨y, z⟩ ⟨hy0, hz0, hle⟩
    have hpair : ∀ i j : Fin (m + 1), y i + z j ≤ 1 := by
      intro i j
      have hmem : (cVert m i, cVert m j) ∈ centeredSimplex m ×ˢ centeredSimplex m :=
        ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, subset_convexHull ℝ _ ⟨j, rfl⟩⟩
      have h := hle (cVert m i, cVert m j) hmem
      rwa [dot_cVert hy0 i, dot_cVert hz0 j] at h
    let b : ℝ := Finset.univ.sup' Finset.univ_nonempty z
    have hzb : ∀ j : Fin (m + 1), z j ≤ b := fun j => Finset.le_sup' z (Finset.mem_univ j)
    have hyb : ∀ i : Fin (m + 1), y i + b ≤ 1 := by
      intro i
      have : b ≤ 1 - y i := Finset.sup'_le _ _ fun j _ => by linarith [hpair i j]
      linarith
    let μ : Fin (m + 1) ⊕ Fin (m + 1) → ℝ :=
      Sum.elim (fun i => (1 - b - y i) / ((m : ℝ) + 1)) (fun j => (b - z j) / ((m : ℝ) + 1))
    have hμ : μ ∈ stdSimplex ℝ (Fin (m + 1) ⊕ Fin (m + 1)) := by
      refine ⟨?_, ?_⟩
      · rintro (i | j)
        · exact div_nonneg (by linarith [hyb i]) hm1.le
        · exact div_nonneg (by linarith [hzb j]) hm1.le
      · rw [Fintype.sum_sum_type]
        simp only [μ, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_div, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hy0, hz0, sub_zero]
        push_cast
        field_simp [hm1.ne']
        ring
    let q := Fintype.linearCombination ℝ (Sum.elim (uL m) (uR m)) μ
    have hq_mem : q ∈ freeSumSimplex m := by
      rw [freeSumSimplex_eq_lc]
      exact ⟨μ, hμ, rfl⟩
    refine ⟨q, hq_mem, ?_⟩
    have hq1 : ∀ k : Fin (m + 1), q.1 k = -(((m : ℝ) + 1)⁻¹) * y k := by
      intro k
      dsimp only [q]
      rw [Fintype.linearCombination_apply, Fintype.sum_sum_type]
      simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, uL, uR, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
        μ, Sum.elim_inl, Sum.elim_inr]
      have e : ∀ i : Fin (m + 1),
          (1 - b - y i) / ((m : ℝ) + 1) * cVert m i k =
            ((m : ℝ) + 1)⁻¹ * ((if i = k then 1 - b - y i else 0) -
              ((m : ℝ) + 1)⁻¹ * (1 - b - y i)) := by
        intro i
        unfold cVert
        by_cases hki : k = i
        · subst hki; simp; ring
        · have hik : i ≠ k := Ne.symm hki
          simp [hki, hik]; ring
      simp_rw [e, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hy0, sub_zero]
      push_cast
      field_simp [hm1.ne']
      ring
    have hq2 : ∀ k : Fin (m + 1), q.2 k = -(((m : ℝ) + 1)⁻¹) * z k := by
      intro k
      dsimp only [q]
      rw [Fintype.linearCombination_apply, Fintype.sum_sum_type]
      simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, uL, uR, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
        μ, Sum.elim_inl, Sum.elim_inr]
      have e : ∀ j : Fin (m + 1),
          (b - z j) / ((m : ℝ) + 1) * cVert m j k =
            ((m : ℝ) + 1)⁻¹ * ((if j = k then b - z j else 0) -
              ((m : ℝ) + 1)⁻¹ * (b - z j)) := by
        intro j
        unfold cVert
        by_cases hkj : k = j
        · subst hkj; simp; ring
        · have hjk : j ≠ k := Ne.symm hkj
          simp [hkj, hjk]; ring
      simp_rw [e, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hz0, sub_zero]
      push_cast
      field_simp [hm1.ne']
      ring
    ext k
    · show (-((m : ℝ) + 1)) * q.1 k = y k
      rw [hq1 k]; field_simp [hm1.ne']
    · show (-((m : ℝ) + 1)) * q.2 k = z k
      rw [hq2 k]; field_simp [hm1.ne']
  · have hconv_pol : Convex ℝ (zeroSumPolar m (centeredSimplex m ×ˢ centeredSimplex m)) := by
      intro p1 hp1 p2 hp2 a b ha hb hab
      refine ⟨?_, ?_, ?_⟩
      · show ∑ k, (a * p1.1 k + b * p2.1 k) = 0
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1.1, hp2.1]; ring
      · show ∑ k, (a * p1.2 k + b * p2.2 k) = 0
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1.2.1, hp2.2.1]; ring
      · intro q hq
        have h1 := hp1.2.2 q hq
        have h2 := hp2.2.2 q hq
        have e1 : ∑ k, (a * p1.1 k + b * p2.1 k) * q.1 k =
            a * (∑ k, p1.1 k * q.1 k) + b * (∑ k, p2.1 k * q.1 k) := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        have e2 : ∑ k, (a * p1.2 k + b * p2.2 k) * q.2 k =
            a * (∑ k, p1.2 k * q.2 k) + b * (∑ k, p2.2 k * q.2 k) := by
          simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        show (∑ k, (a * p1.1 k + b * p2.1 k) * q.1 k) +
            (∑ k, (a * p1.2 k + b * p2.2 k) * q.2 k) ≤ 1
        rw [e1, e2]
        nlinarith
    have hdot_le : ∀ i : Fin (m + 1), ∀ x ∈ centeredSimplex m,
        ∑ k, (-((m : ℝ) + 1) * cVert m i k) * x k ≤ 1 := by
      intro i x hx
      have hsub : centeredSimplex m ⊆ {x | ∑ k, (-((m : ℝ) + 1) * cVert m i k) * x k ≤ 1} := by
        apply convexHull_min
        · rintro _ ⟨i', rfl⟩
          change ∑ k, (-((m : ℝ) + 1) * cVert m i k) * cVert m i' k ≤ 1
          have hsum0 : ∑ k, (-((m : ℝ) + 1) * cVert m i k) = 0 := by
            rw [← Finset.mul_sum, sum_cVert, mul_zero]
          rw [dot_cVert hsum0 i']
          unfold cVert
          split_ifs
          · field_simp [hm1.ne']; linarith
          · field_simp [hm1.ne']; linarith
        · intro x1 hx1 x2 hx2 a b ha hb hab
          change ∑ k, (-((m : ℝ) + 1) * cVert m i k) * (a * x1 k + b * x2 k) ≤ 1
          have e : ∀ k, (-((m : ℝ) + 1) * cVert m i k) * (a * x1 k + b * x2 k) =
              a * ((-((m : ℝ) + 1) * cVert m i k) * x1 k) +
              b * ((-((m : ℝ) + 1) * cVert m i k) * x2 k) := fun _ => by ring
          simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 : ∑ k, (-((m : ℝ) + 1) * cVert m i k) * x1 k ≤ 1 := hx1
          have h2 : ∑ k, (-((m : ℝ) + 1) * cVert m i k) * x2 k ≤ 1 := hx2
          nlinarith
      exact hsub hx
    rintro _ ⟨q, hq, rfl⟩
    have hsub : freeSumSimplex m ⊆
        {q | (-((m : ℝ) + 1)) • q ∈ zeroSumPolar m (centeredSimplex m ×ˢ centeredSimplex m)} := by
      apply convexHull_min
      · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · refine ⟨?_, ?_, ?_⟩
          · show ∑ k, (-((m : ℝ) + 1)) * cVert m i k = 0
            rw [← Finset.mul_sum, sum_cVert, mul_zero]
          · simp
          · rintro ⟨x, y⟩ ⟨hx, -⟩
            show (∑ k, (-((m : ℝ) + 1) * cVert m i k) * x k) + (∑ k, (-((m : ℝ) + 1) * 0) * y k) ≤ 1
            simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
            exact hdot_le i x hx
        · refine ⟨?_, ?_, ?_⟩
          · simp
          · show ∑ k, (-((m : ℝ) + 1)) * cVert m j k = 0
            rw [← Finset.mul_sum, sum_cVert, mul_zero]
          · rintro ⟨x, y⟩ ⟨-, hy⟩
            show (∑ k, (-((m : ℝ) + 1) * 0) * x k) + (∑ k, (-((m : ℝ) + 1) * cVert m j k) * y k) ≤ 1
            simp only [mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
            exact hdot_le j y hy
      · intro x hx y hy a b ha hb hab
        show (-((m : ℝ) + 1)) • (a • x + b • y) ∈
          zeroSumPolar m (centeredSimplex m ×ˢ centeredSimplex m)
        rw [smul_add, smul_comm (-((m : ℝ) + 1)) a x, smul_comm (-((m : ℝ) + 1)) b y]
        exact hconv_pol hx hy ha hb hab
    exact hsub hq

end FreeSumDual

section Concrete

def hsum (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ k, LinearMap.proj k

theorem hsum_apply (n : ℕ) (x : Fin (n + 1) → ℝ) : hsum n x = ∑ k, x k := by
  simp [hsum]

theorem sum_range_step (N i : ℕ) (hi : i ≤ N) :
    ∑ k ∈ Finset.range N, (if k < i then (-1 : ℝ) else 1) = N - 2 * i := by
  induction N with
  | zero =>
    have : i = 0 := by omega
    simp [this]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge i (N + 1) with hlt | hge
    · rw [ih (by omega)]
      have hN : ¬ N < i := by omega
      simp only [hN, if_false]
      push_cast
      ring
    · have hi' : i = N + 1 := by omega
      subst hi'
      have e : ∑ k ∈ Finset.range N, (if k < N + 1 then (-1 : ℝ) else 1) = -N := by
        rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℝ)) (fun k hk => by
          rw [if_pos (by have := Finset.mem_range.1 hk; omega)])]
        simp
      rw [e]
      simp only [Nat.lt_succ_self, if_true]
      push_cast
      ring

theorem hsum_vert (n : ℕ) (i : Fin (n + 2)) : hsum n (vert n i) = (n : ℝ) + 1 - 2 * (i : ℕ) := by
  rw [hsum_apply]
  unfold vert
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < (i : ℕ) then (-1 : ℝ) else 1) (n + 1),
    sum_range_step _ _ (by omega)]
  push_cast
  ring

theorem vert_affineIndependent (n : ℕ) : AffineIndependent ℝ (vert n) := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro w1 w2 h1 h2 heq
  rw [Finset.affineCombination_eq_linear_combination _ _ _ h1,
    Finset.affineCombination_eq_linear_combination _ _ _ h2] at heq
  set d : Fin (n + 2) → ℝ := fun i => w1 i - w2 i with hd
  have hd0 : ∑ i, d i = 0 := by simp [hd, Finset.sum_sub_distrib, h1, h2]
  have hdk : ∀ k : Fin (n + 1), ∑ i, d i * vert n i k = 0 := by
    intro k
    have := congrFun heq k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [hd, sub_mul, Finset.sum_sub_distrib]
    linarith
  have hpref : ∀ j : ℕ, ∑ i : Fin (n + 2), (if (i : ℕ) ≤ j then d i else 0) = 0 := by
    intro j
    by_cases hj : j < n + 1
    · have e : ∀ i : Fin (n + 2),
          d i * vert n i ⟨j, hj⟩ = 2 * (if (i : ℕ) ≤ j then d i else 0) - d i := by
        intro i
        unfold vert
        by_cases hij : j < (i : ℕ)
        · have : ¬ (i : ℕ) ≤ j := by omega
          simp [hij, this]
        · have : (i : ℕ) ≤ j := by omega
          simp [hij, this]
          ring
      have := hdk ⟨j, hj⟩
      simp_rw [e] at this
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd0] at this
      linarith
    · rw [← hd0]
      exact Finset.sum_congr rfl fun i _ => by
        rw [if_pos (by have := i.2; omega)]
  funext i
  have hi : d i = 0 := by
    have e : d i = ∑ i' : Fin (n + 2), (if (i' : ℕ) ≤ (i : ℕ) then d i' else 0)
        - (if (i : ℕ) = 0 then 0
            else ∑ i' : Fin (n + 2), (if (i' : ℕ) ≤ (i : ℕ) - 1 then d i' else 0)) := by
      by_cases hi0 : (i : ℕ) = 0
      · rw [if_pos hi0, sub_zero, Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          have : (b : ℕ) ≠ (i : ℕ) := fun h => hb (Fin.ext h)
          rw [if_neg (by omega)]
        · intro h
          exact absurd (Finset.mem_univ i) h
      · rw [if_neg hi0, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · have : ¬ (i : ℕ) ≤ (i : ℕ) - 1 := by omega
          simp [this]
        · intro b _ hb
          have hne : (b : ℕ) ≠ (i : ℕ) := fun h => hb (Fin.ext h)
          by_cases hbi : (b : ℕ) ≤ (i : ℕ)
          · have : (b : ℕ) ≤ (i : ℕ) - 1 := by omega
            simp [hbi, this]
          · have : ¬ (b : ℕ) ≤ (i : ℕ) - 1 := by omega
            simp [hbi, this]
        · intro h
          exact absurd (Finset.mem_univ i) h
    rw [e, hpref, hpref]
    simp
  have : w1 i - w2 i = 0 := hi
  linarith

def emb (m δ : ℕ) : Fin (m + 1) ⊕ Fin (m + 1) → Fin (2 * m + δ + 2) :=
  Sum.elim (fun a => ⟨a, by omega⟩) (fun b => ⟨m + 1 + δ + b, by omega⟩)

theorem emb_injective (m δ : ℕ) : Function.Injective (emb m δ) := by
  rintro (a | b) (a' | b') hab <;> simp [emb, Fin.ext_iff] at hab ⊢ <;> omega

def vA (m δ : ℕ) (a : Fin (m + 1)) : Fin (2 * m + δ + 1) → ℝ := vert (2 * m + δ) (emb m δ (Sum.inl a))

def vB (m δ : ℕ) (b : Fin (m + 1)) : Fin (2 * m + δ + 1) → ℝ := vert (2 * m + δ) (emb m δ (Sum.inr b))

def cA (m δ : ℕ) (a : Fin (m + 1)) : ℝ := 2 * (m : ℝ) + δ + 1 - 2 * (a : ℕ)

def cB (m δ : ℕ) (b : Fin (m + 1)) : ℝ := 2 * ((b : ℕ) : ℝ) + 1 + δ

theorem cA_pos (m δ : ℕ) (a : Fin (m + 1)) : 0 < cA m δ a := by
  have h1 : ((a : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 a.2
  have h2 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  unfold cA
  linarith

theorem cB_pos (m δ : ℕ) (b : Fin (m + 1)) : 0 < cB m δ b := by
  have h1 : (0 : ℝ) ≤ ((b : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  unfold cB
  linarith

theorem hvA (m δ : ℕ) (a : Fin (m + 1)) : hsum (2 * m + δ) (vA m δ a) = cA m δ a := by
  unfold vA cA
  rw [hsum_vert]
  simp [emb]

theorem hvB (m δ : ℕ) (b : Fin (m + 1)) : hsum (2 * m + δ) (vB m δ b) = -cB m δ b := by
  unfold vB cB
  rw [hsum_vert]
  simp [emb]
  ring

theorem elim_eq (m δ : ℕ) : Sum.elim (vA m δ) (vB m δ) = vert (2 * m + δ) ∘ emb m δ := by
  funext i
  rcases i with a | b <;> rfl

theorem elim_affineIndependent (m δ : ℕ) : AffineIndependent ℝ (Sum.elim (vA m δ) (vB m δ)) := by
  rw [elim_eq]
  exact (vert_affineIndependent _).comp_embedding ⟨emb m δ, emb_injective m δ⟩

def K (m δ : ℕ) : Set (Fin (2 * m + δ + 1) → ℝ) := Sec (vA m δ) (vB m δ) (hsum (2 * m + δ))

def Sq (m : ℕ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  stdSimplex ℝ (Fin (m + 1)) ×ˢ stdSimplex ℝ (Fin (m + 1))

noncomputable def K_faceIso (m δ : ℕ) :
    {F : Set (Fin (2 * m + δ + 1) → ℝ) // IsFace (K m δ) F} ≃o
      {G : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) // IsFace (Sq m) G} :=
  sec_faceIso (cA_pos m δ) (cB_pos m δ) (hvA m δ) (hvB m δ) (elim_affineIndependent m δ)

theorem K_combEquiv (m δ : ℕ) : CombEquiv (K m δ) (Sq m) := ⟨K_faceIso m δ⟩

theorem u_eq (m δ : ℕ) (a b : Fin (m + 1)) :
    (cB m δ b / (cA m δ a + cB m δ b)) • vA m δ a + (cA m δ a / (cA m δ a + cB m δ b)) • vB m δ b
      = pt (2 * m + δ) a (m - b) := by
  have hb : (b : ℕ) ≤ m := Nat.lt_succ_iff.1 b.2
  have ha : (a : ℕ) ≤ m := Nat.lt_succ_iff.1 a.2
  have hpa := cA_pos m δ a
  have hpb := cB_pos m δ b
  have h3 : cA m δ a + cB m δ b ≠ 0 := (add_pos hpa hpb).ne'
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vA, vB, vert, pt, emb, Sum.elim_inl,
    Sum.elim_inr]
  by_cases h1 : (k : ℕ) < (a : ℕ)
  · have h2 : (k : ℕ) < m + 1 + δ + (b : ℕ) := by omega
    rw [if_pos h1, if_pos h2, if_pos h1]
    field_simp
    ring
  · by_cases h2 : (k : ℕ) < m + 1 + δ + (b : ℕ)
    · have h2' : (k : ℕ) < 2 * m + δ + 1 - (m - (b : ℕ)) := by omega
      rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2']
      have hc : ((m - (b : ℕ) : ℕ) : ℝ) = (m : ℝ) - (b : ℕ) := Nat.cast_sub hb
      rw [hc]
      unfold cA cB at *
      push_cast
      have h4 : (2 : ℝ) * m + δ + 1 - a - (m - b) ≠ 0 := by
        have h1 : ((a : ℕ) : ℝ) ≤ m := by exact_mod_cast ha
        have h2 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
        have h5 : (0 : ℝ) ≤ ((b : ℕ) : ℝ) := Nat.cast_nonneg _
        intro h
        linarith
      field_simp
      ring
    · have h2' : ¬ (k : ℕ) < 2 * m + δ + 1 - (m - (b : ℕ)) := by omega
      rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2']
      field_simp
      ring

def S0 (m δ : ℕ) : Set (Fin (2 * m + δ + 1) → ℝ) :=
  {x | ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ x = pt (2 * m + δ) i j}

theorem range_u_eq_S0 (m δ : ℕ) :
    (range fun p : Fin (m + 1) × Fin (m + 1) =>
      (cB m δ p.2 / (cA m δ p.1 + cB m δ p.2)) • vA m δ p.1 +
        (cA m δ p.1 / (cA m δ p.1 + cB m δ p.2)) • vB m δ p.2) = S0 m δ := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, m - p.2, Nat.lt_succ_iff.1 p.1.2, Nat.sub_le _ _, u_eq m δ p.1 p.2⟩
  · rintro ⟨i, j, hi, hj, rfl⟩
    refine ⟨(⟨i, by omega⟩, ⟨m - j, by omega⟩),
      (u_eq m δ ⟨i, by omega⟩ ⟨m - j, by omega⟩).trans ?_⟩
    show pt (2 * m + δ) i (m - (m - j)) = pt (2 * m + δ) i j
    congr 1
    omega

theorem K_eq_hull (m δ : ℕ) : K m δ = convexHull ℝ (S0 m δ) := by
  unfold K
  rw [sec_eq_hull (cA_pos m δ) (cB_pos m δ) (hvA m δ) (hvB m δ), range_u_eq_S0]

theorem K_extremePoints (m δ : ℕ) : (K m δ).extremePoints ℝ = S0 m δ := by
  unfold K
  rw [sec_extremePoints (cA_pos m δ) (cB_pos m δ) (hvA m δ) (hvB m δ) (elim_affineIndependent m δ),
    range_u_eq_S0]

theorem K_nonempty (m δ : ℕ) : (K m δ).Nonempty := by
  rw [K_eq_hull]
  exact ⟨pt (2 * m + δ) 0 0, subset_convexHull ℝ _ ⟨0, 0, Nat.zero_le _, Nat.zero_le _, rfl⟩⟩

theorem K_finrank (m δ : ℕ) : Module.finrank ℝ (vectorSpan ℝ (K m δ)) = 2 * m := by
  let L := Fintype.linearCombination ℝ (Sum.elim (vA m δ) (vB m δ))
  have hKeq : K m δ = L '' Tface (cA m δ) (cB m δ) Finset.univ Finset.univ := by
    have hT : Tface (cA m δ) (cB m δ) Finset.univ Finset.univ = T (cA m δ) (cB m δ) := by
      ext μ; simp [Tface]
    rw [hT]
    exact sec_eq (hvA m δ) (hvB m δ)
  rw [hKeq]
  have hinj : ∀ v ∈ vectorSpan ℝ (Tface (cA m δ) (cB m δ) Finset.univ Finset.univ),
      L v = 0 → v = 0 := by
    intro v hv hLv
    rw [vectorSpan_Tface_eq (cA_pos m δ) (cB_pos m δ) Finset.univ_nonempty Finset.univ_nonempty] at hv
    exact lc_inj_zeroSum (elim_affineIndependent m δ) hv.2.2.1 hLv
  rw [finrank_vectorSpan_linear_image L hinj,
    finrank_vectorSpan_Tface (cA_pos m δ) (cB_pos m δ) Finset.univ_nonempty Finset.univ_nonempty]
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

theorem K_facesOfDim_card (m δ k : ℕ) :
    (facesOfDim (K m δ) k).encard + (2 * Nat.choose (m + 1) (k + 2) : ℕ) =
      (Nat.choose (2 * m + 2) (k + 2) : ℕ) := by
  classical
  let L := Fintype.linearCombination ℝ (Sum.elim (vA m δ) (vB m δ))
  have hKeq : K m δ = L '' T (cA m δ) (cB m δ) := sec_eq (hvA m δ) (hvB m δ)
  let leftP : Finset (Fin (m + 1) ⊕ Fin (m + 1)) → Finset (Fin (m + 1)) :=
    fun S => Finset.univ.filter fun a => Sum.inl a ∈ S
  let rightP : Finset (Fin (m + 1) ⊕ Fin (m + 1)) → Finset (Fin (m + 1)) :=
    fun S => Finset.univ.filter fun b => Sum.inr b ∈ S
  have hcard_split : ∀ S : Finset (Fin (m + 1) ⊕ Fin (m + 1)),
      S.card = (leftP S).card + (rightP S).card := by
    intro S
    have hdisj : Disjoint ((leftP S).image Sum.inl) ((rightP S).image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx1
      obtain ⟨b, -, h⟩ := Finset.mem_image.1 hx2
      nomatch h
    have hunion : S = (leftP S).image Sum.inl ∪ (rightP S).image Sum.inr := by
      ext s
      rcases s with a | b <;> simp [leftP, rightP]
    calc
      S.card = ((leftP S).image Sum.inl ∪ (rightP S).image Sum.inr).card := by rw [← hunion]
      _ = ((leftP S).image Sum.inl).card + ((rightP S).image Sum.inr).card :=
        Finset.card_union_of_disjoint hdisj
      _ = (leftP S).card + (rightP S).card := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
  let P_all : Finset (Finset (Fin (m + 1) ⊕ Fin (m + 1))) :=
    (Finset.univ : Finset (Fin (m + 1) ⊕ Fin (m + 1))).powersetCard (k + 2)
  let P_good := P_all.filter fun S => (leftP S).Nonempty ∧ (rightP S).Nonempty
  let P_leftOnly := P_all.filter fun S => ¬ (rightP S).Nonempty
  let P_rightOnly := P_all.filter fun S => ¬ (leftP S).Nonempty
  have hLR_disj : Disjoint P_leftOnly P_rightOnly := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    have hcard : S.card = k + 2 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h1).1).2
    have hr : (rightP S).card = 0 := Finset.card_eq_zero.2
      (Finset.not_nonempty_iff_eq_empty.1 (Finset.mem_filter.1 h1).2)
    have hl : (leftP S).card = 0 := Finset.card_eq_zero.2
      (Finset.not_nonempty_iff_eq_empty.1 (Finset.mem_filter.1 h2).2)
    have := hcard_split S
    omega
  have hG_disj : Disjoint P_good (P_leftOnly ∪ P_rightOnly) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    obtain ⟨hl, hr⟩ := (Finset.mem_filter.1 h1).2
    rcases Finset.mem_union.1 h2 with h2' | h2'
    · exact (Finset.mem_filter.1 h2').2 hr
    · exact (Finset.mem_filter.1 h2').2 hl
  have hP_union : P_good ∪ (P_leftOnly ∪ P_rightOnly) = P_all := by
    ext S
    simp only [Finset.mem_union, P_good, P_leftOnly, P_rightOnly, Finset.mem_filter]
    tauto
  have hP_all_card : P_all.card = Nat.choose (2 * m + 2) (k + 2) := by
    dsimp only [P_all]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    congr 1; omega
  have hP_left_card : P_leftOnly.card = Nat.choose (m + 1) (k + 2) := by
    let Q := (Finset.univ : Finset (Fin (m + 1))).powersetCard (k + 2)
    have hbij : P_leftOnly = Q.image (fun A => A.image Sum.inl) := by
      ext S
      constructor
      · intro hS
        obtain ⟨hSp, hnr⟩ := Finset.mem_filter.1 hS
        rw [Finset.mem_powersetCard] at hSp
        have hr0 : rightP S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hnr
        have hSeq : S = (leftP S).image Sum.inl := by
          ext s
          rcases s with a | b
          · simp [leftP]
          · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
            intro hb
            have : b ∈ rightP S := Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩
            rw [hr0] at this; exact Finset.notMem_empty b this
        have hlc : (leftP S).card = k + 2 := by
          have := hcard_split S
          rw [hr0, Finset.card_empty, add_zero] at this
          omega
        exact Finset.mem_image.2 ⟨leftP S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hlc⟩, hSeq.symm⟩
      · intro hS
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hS
        rw [Finset.mem_powersetCard] at hA
        refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective _ Sum.inl_injective, hA.2]
        · rintro ⟨b, hb⟩
          have hb' := (Finset.mem_filter.1 hb).2
          obtain ⟨a, -, h⟩ := Finset.mem_image.1 hb'
          nomatch h
    rw [hbij, Finset.card_image_of_injective]
    · dsimp only [Q]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro A1 A2 h
      ext a
      have := Finset.ext_iff.1 h (Sum.inl a)
      simpa using this
  have hP_right_card : P_rightOnly.card = Nat.choose (m + 1) (k + 2) := by
    let Q := (Finset.univ : Finset (Fin (m + 1))).powersetCard (k + 2)
    have hbij : P_rightOnly = Q.image (fun B => B.image Sum.inr) := by
      ext S
      constructor
      · intro hS
        obtain ⟨hSp, hnl⟩ := Finset.mem_filter.1 hS
        rw [Finset.mem_powersetCard] at hSp
        have hl0 : leftP S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hnl
        have hSeq : S = (rightP S).image Sum.inr := by
          ext s
          rcases s with a | b
          · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
            intro ha
            have : a ∈ leftP S := Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩
            rw [hl0] at this; exact Finset.notMem_empty a this
          · simp [rightP]
        have hrc : (rightP S).card = k + 2 := by
          have := hcard_split S
          rw [hl0, Finset.card_empty, zero_add] at this
          omega
        exact Finset.mem_image.2 ⟨rightP S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hrc⟩, hSeq.symm⟩
      · intro hS
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hS
        rw [Finset.mem_powersetCard] at hB
        refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective _ Sum.inr_injective, hB.2]
        · rintro ⟨a, ha⟩
          have ha' := (Finset.mem_filter.1 ha).2
          obtain ⟨b, -, h⟩ := Finset.mem_image.1 ha'
          nomatch h
    rw [hbij, Finset.card_image_of_injective]
    · dsimp only [Q]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro B1 B2 h
      ext b
      have := Finset.ext_iff.1 h (Sum.inr b)
      simpa using this
  have hP_good_eq : P_good.card + 2 * Nat.choose (m + 1) (k + 2) = Nat.choose (2 * m + 2) (k + 2) := by
    have h1 : P_good.card + (P_leftOnly ∪ P_rightOnly).card = P_all.card := by
      rw [← Finset.card_union_of_disjoint hG_disj, hP_union]
    rw [Finset.card_union_of_disjoint hLR_disj, hP_left_card, hP_right_card, hP_all_card] at h1
    omega
  let f : Finset (Fin (m + 1) ⊕ Fin (m + 1)) → Set (Fin (2 * m + δ + 1) → ℝ) :=
    fun S => L '' Tface (cA m δ) (cB m δ) (leftP S) (rightP S)
  have hfaces_eq : facesOfDim (K m δ) k = (P_good.image f : Set (Set (Fin (2 * m + δ + 1) → ℝ))) := by
    ext F
    simp only [Finset.coe_image, mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨hF, hFne, hdim⟩
      rw [hKeq] at hF
      let eL := linear_faceIso L (T_convex (cA := cA m δ) (cB := cB m δ))
        (lc_injOn_T (elim_affineIndependent m δ))
      let F0 := eL.symm ⟨F, hF⟩
      have hF0L : L '' F0.1 = F := congrArg Subtype.val (eL.right_inv ⟨F, hF⟩)
      have hF0ne : F0.1.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        rw [h, image_empty] at hF0L
        exact hFne.ne_empty hF0L.symm
      obtain ⟨A, B, hAne, hBne, hF0eq⟩ := Tface_eq_of_isFace (cA_pos m δ) (cB_pos m δ) F0.2 hF0ne
      have hinj : ∀ v ∈ vectorSpan ℝ F0.1, L v = 0 → v = 0 := by
        intro v hv hLv
        rw [hF0eq, vectorSpan_Tface_eq (cA_pos m δ) (cB_pos m δ) hAne hBne] at hv
        exact lc_inj_zeroSum (elim_affineIndependent m δ) hv.2.2.1 hLv
      have hdim0 : A.card + B.card - 2 = k := by
        rw [← finrank_vectorSpan_Tface (cA_pos m δ) (cB_pos m δ) hAne hBne, ← hF0eq,
          ← finrank_vectorSpan_linear_image L hinj, hF0L, hdim]
      let S := A.image Sum.inl ∪ B.image Sum.inr
      have hleftS : leftP S = A := by ext a; simp [leftP, S]
      have hrightS : rightP S = B := by ext b; simp [rightP, S]
      have hScard : S.card = k + 2 := by
        rw [hcard_split S, hleftS, hrightS]
        have := hAne.card_pos; have := hBne.card_pos; omega
      refine ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, hScard⟩,
        hleftS ▸ hAne, hrightS ▸ hBne⟩, ?_⟩
      dsimp only [f]
      rw [hleftS, hrightS, ← hF0eq, hF0L]
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨hSp, hAne, hBne⟩ := Finset.mem_filter.1 hS
      have hScard : S.card = k + 2 := (Finset.mem_powersetCard.1 hSp).2
      have hTface := Tface_isFace (cA_pos m δ) (cB_pos m δ) (leftP S) (rightP S)
      have hTne : (Tface (cA m δ) (cB m δ) (leftP S) (rightP S)).Nonempty :=
        (Tface_nonempty_iff (cA_pos m δ) (cB_pos m δ) _ _).2 ⟨hAne, hBne⟩
      refine ⟨?_, hTne.image L, ?_⟩
      · rw [hKeq]
        let eL := linear_faceIso L (T_convex (cA := cA m δ) (cB := cB m δ))
          (lc_injOn_T (elim_affineIndependent m δ))
        exact (eL ⟨_, hTface⟩).2
      · have hinj : ∀ v ∈ vectorSpan ℝ (Tface (cA m δ) (cB m δ) (leftP S) (rightP S)),
            L v = 0 → v = 0 := by
          intro v hv hLv
          rw [vectorSpan_Tface_eq (cA_pos m δ) (cB_pos m δ) hAne hBne] at hv
          exact lc_inj_zeroSum (elim_affineIndependent m δ) hv.2.2.1 hLv
        rw [finrank_vectorSpan_linear_image L hinj,
          finrank_vectorSpan_Tface (cA_pos m δ) (cB_pos m δ) hAne hBne]
        have := hcard_split S
        omega
  have hf_inj : Set.InjOn f (P_good : Set (Finset (Fin (m + 1) ⊕ Fin (m + 1)))) := by
    intro S1 hS1 S2 hS2 heq
    obtain ⟨-, hA1, hB1⟩ := Finset.mem_filter.1 hS1
    obtain ⟨-, hA2, hB2⟩ := Finset.mem_filter.1 hS2
    have hTeq : Tface (cA m δ) (cB m δ) (leftP S1) (rightP S1) =
        Tface (cA m δ) (cB m δ) (leftP S2) (rightP S2) := by
      let eL := linear_faceIso L (T_convex (cA := cA m δ) (cB := cB m δ))
        (lc_injOn_T (elim_affineIndependent m δ))
      have h1 : eL ⟨Tface (cA m δ) (cB m δ) (leftP S1) (rightP S1),
          Tface_isFace (cA_pos m δ) (cB_pos m δ) _ _⟩ =
        eL ⟨Tface (cA m δ) (cB m δ) (leftP S2) (rightP S2),
          Tface_isFace (cA_pos m δ) (cB_pos m δ) _ _⟩ := Subtype.ext heq
      exact congrArg Subtype.val (eL.injective h1)
    obtain ⟨hAeq, hBeq⟩ := (Tface_eq_iff (cA_pos m δ) (cB_pos m δ) hA1 hB1 hA2 hB2).1 hTeq
    ext s
    rcases s with a | b
    · have := Finset.ext_iff.1 hAeq a; simpa [leftP] using this
    · have := Finset.ext_iff.1 hBeq b; simpa [rightP] using this
  rw [hfaces_eq, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hf_inj]
  exact_mod_cast hP_good_eq

theorem range_even (m : ℕ) : range (Sum.elim (vA m 0) (vB m 0)) = range (vert (2 * m)) := by
  rw [elim_eq]
  apply Subset.antisymm
  · rintro _ ⟨i, rfl⟩
    exact ⟨emb m 0 i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    by_cases hi : (i : ℕ) ≤ m
    · exact ⟨Sum.inl ⟨i, by omega⟩, rfl⟩
    · refine ⟨Sum.inr ⟨(i : ℕ) - m - 1, by have := i.2; omega⟩, ?_⟩
      show vert (2 * m) (emb m 0 _) = _
      congr 1
      apply Fin.ext
      simp [emb]
      omega

theorem P_even (m : ℕ) : P (2 * m) = K m 0 := by
  unfold P K Sec
  rw [range_even]
  congr 1
  ext x
  show _ ↔ hsum (2 * m) x = 0
  rw [hsum_apply]
  rfl

def zmid (m : ℕ) : Fin (2 * m + 1 + 2) := ⟨m + 1, by omega⟩

theorem range_odd (m : ℕ) :
    insert (vert (2 * m + 1) (zmid m)) (range (Sum.elim (vA m 1) (vB m 1)))
      = range (vert (2 * m + 1)) := by
  rw [elim_eq]
  apply Subset.antisymm
  · rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact ⟨emb m 1 i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    by_cases hi : (i : ℕ) ≤ m
    · exact mem_insert_of_mem _ ⟨Sum.inl ⟨i, by omega⟩, rfl⟩
    · by_cases hi' : (i : ℕ) = m + 1
      · have : i = zmid m := Fin.ext hi'
        rw [this]
        exact mem_insert _ _
      · refine mem_insert_of_mem _ ⟨Sum.inr ⟨(i : ℕ) - m - 2, by have := i.2; omega⟩, ?_⟩
        show vert (2 * m + 1) (emb m 1 _) = _
        congr 1
        apply Fin.ext
        simp [emb]
        omega

theorem apex_eq (m : ℕ) : pt (2 * m + 1) (m + 1) (m + 1) = vert (2 * m + 1) (zmid m) := by
  funext k
  unfold pt vert zmid
  by_cases h1 : (k : ℕ) < m + 1
  · simp [h1]
  · have h2 : ¬ (k : ℕ) < 2 * m + 1 + 1 - (m + 1) := by omega
    show (if (k : ℕ) < m + 1 then (-1 : ℝ) else if (k : ℕ) < 2 * m + 1 + 1 - (m + 1) then _ else 1)
      = if (k : ℕ) < m + 1 then (-1 : ℝ) else 1
    rw [if_neg h1, if_neg h2, if_neg h1]

theorem hsum_zmid (m : ℕ) : hsum (2 * m + 1) (vert (2 * m + 1) (zmid m)) = 0 := by
  rw [hsum_vert]
  simp [zmid]
  ring

theorem P_odd_eq (m : ℕ) :
    P (2 * m + 1) = convexHull ℝ (insert (vert (2 * m + 1) (zmid m))
      (range (Sum.elim (vA m 1) (vB m 1)))) ∩ {x | hsum (2 * m + 1) x = 0} := by
  rw [range_odd]
  unfold P
  congr 1
  ext x
  show _ ↔ hsum (2 * m + 1) x = 0
  rw [hsum_apply]
  rfl

theorem P_odd (m : ℕ) :
    P (2 * m + 1) = convexHull ℝ (insert (pt (2 * m + 1) (m + 1) (m + 1)) (K m 1)) := by
  rw [P_odd_eq, apex_eq]
  exact pyr _ (hsum_zmid m)

theorem K_face (m : ℕ) : IsFace (P (2 * m + 1)) (K m 1) := by
  rw [P_odd_eq]
  have hm1 : m + 1 < 2 * m + 1 + 1 := by omega
  have hm0 : m < 2 * m + 1 + 1 := by omega
  refine sec_face (vert (2 * m + 1) (zmid m))
    (LinearMap.proj ⟨m + 1, hm1⟩ - LinearMap.proj ⟨m, hm0⟩ :
      (Fin (2 * m + 1 + 1) → ℝ) →ₗ[ℝ] ℝ) ?_ ?_ ?_
  · simp [vert, zmid]
  · intro a
    have ha := a.2
    have h1 : ¬ m + 1 < (a : ℕ) := by omega
    have h2 : ¬ m < (a : ℕ) := by omega
    simp [vA, vert, emb, h1, h2]
  · intro b
    have h1 : m + 1 < m + 1 + 1 + (b : ℕ) := by omega
    have h2 : m < m + 1 + 1 + (b : ℕ) := by omega
    simp [vB, vert, emb, h1, h2]

theorem apex_notMem (m : ℕ) : pt (2 * m + 1) (m + 1) (m + 1) ∉ affineSpan ℝ (K m 1) := by
  rw [apex_eq]
  intro hmem
  have hK : K m 1 ⊆ (affineSpan ℝ (vert (2 * m + 1) '' (univ \ {zmid m})) : Set _) := by
    intro x hx
    have hx' : x ∈ convexHull ℝ (range (Sum.elim (vA m 1) (vB m 1))) := hx.1
    rw [elim_eq] at hx'
    refine affineSpan_mono ℝ ?_ (convexHull_subset_affineSpan _ hx')
    rintro _ ⟨i, rfl⟩
    refine ⟨emb m 1 i, ⟨mem_univ _, ?_⟩, rfl⟩
    intro hi
    have hi' : ((emb m 1 i : Fin (2 * m + 1 + 2)) : ℕ) = m + 1 := congrArg Fin.val hi
    rcases i with a | b
    · have := a.2
      simp [emb] at hi'
      omega
    · simp [emb] at hi'
      omega
  exact (vert_affineIndependent (2 * m + 1)).notMem_affineSpan_sdiff (zmid m) univ
    (affineSpan_le.2 hK hmem)

theorem base_eq (m : ℕ) : base m = K m 1 := (K_eq_hull m 1).symm

theorem perp_foot (m : ℕ) :
    pt (2 * m + 1) m m ∈ base m ∧
    ∀ y ∈ affineSpan ℝ (base m),
      ∑ k : Fin (2 * m + 1 + 1),
        (pt (2 * m + 1) (m + 1) (m + 1) k - pt (2 * m + 1) m m k) *
          (y k - pt (2 * m + 1) m m k) = 0 := by
  refine ⟨subset_convexHull ℝ _ ⟨m, m, le_rfl, le_rfl, rfl⟩, ?_⟩
  have hm0 : m < 2 * m + 1 + 1 := by omega
  have hm1 : m + 1 < 2 * m + 1 + 1 := by omega
  let k0 : Fin (2 * m + 1 + 1) := ⟨m, hm0⟩
  let k1 : Fin (2 * m + 1 + 1) := ⟨m + 1, hm1⟩
  have hk01 : k0 ≠ k1 := by
    intro h
    have := congrArg Fin.val h
    dsimp only [k0, k1] at this
    omega
  have hmid_eq : ∀ y ∈ affineSpan ℝ (base m), y k1 = y k0 := by
    let g : (Fin (2 * m + 1 + 1) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => x k1 - x k0
        map_add' := fun x y => by simp; ring
        map_smul' := fun r x => by simp; ring }
    have hsub : base m ⊆ (LinearMap.ker g : Set (Fin (2 * m + 1 + 1) → ℝ)) := by
      unfold base
      apply convexHull_min _ (LinearMap.ker g).convex
      rintro _ ⟨i, j, hi, hj, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      show pt (2 * m + 1) i j k1 - pt (2 * m + 1) i j k0 = 0
      unfold pt
      have h1 : ¬ (k1 : ℕ) < i := by dsimp only [k1]; omega
      have h2 : (k1 : ℕ) < 2 * m + 1 + 1 - j := by dsimp only [k1]; omega
      have h3 : ¬ (k0 : ℕ) < i := by dsimp only [k0]; omega
      have h4 : (k0 : ℕ) < 2 * m + 1 + 1 - j := by dsimp only [k0]; omega
      simp [h1, h2, h3, h4]
    have hspan : affineSpan ℝ (base m) ≤ (LinearMap.ker g).toAffineSubspace :=
      affineSpan_le.2 hsub
    intro y hy
    have hker : y ∈ LinearMap.ker g := hspan hy
    rw [LinearMap.mem_ker] at hker
    have : y k1 - y k0 = 0 := hker
    linarith
  have hdiff : ∀ k : Fin (2 * m + 1 + 1),
      pt (2 * m + 1) (m + 1) (m + 1) k - pt (2 * m + 1) m m k =
        if k = k0 then -1 else if k = k1 then 1 else 0 := by
    intro k
    unfold pt
    by_cases hlt : (k : ℕ) < m
    · have hk0 : k ≠ k0 := fun h => by subst h; dsimp only [k0] at hlt; omega
      have hk1 : k ≠ k1 := fun h => by subst h; dsimp only [k1] at hlt; omega
      have hlt1 : (k : ℕ) < m + 1 := by omega
      simp [hlt, hlt1, hk0, hk1]
    · by_cases heq0 : (k : ℕ) = m
      · have hk0 : k = k0 := Fin.ext heq0
        have h1 : (k : ℕ) < m + 1 := by omega
        have h2 : ¬ (k : ℕ) < m := by omega
        have h3 : (k : ℕ) < 2 * m + 1 + 1 - m := by omega
        rw [if_pos h1, if_neg h2, if_pos h3, if_pos hk0]
        simp
      · by_cases heq1 : (k : ℕ) = m + 1
        · have hk1 : k = k1 := Fin.ext heq1
          have hk0 : k ≠ k0 := by rw [hk1]; exact hk01.symm
          have h1 : ¬ (k : ℕ) < m + 1 := by omega
          have h2 : ¬ (k : ℕ) < 2 * m + 1 + 1 - (m + 1) := by omega
          have h3 : ¬ (k : ℕ) < m := by omega
          have h4 : (k : ℕ) < 2 * m + 1 + 1 - m := by omega
          rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_neg hk0, if_pos hk1]
          simp
        · have hk0 : k ≠ k0 := fun h => heq0 (congrArg Fin.val h)
          have hk1 : k ≠ k1 := fun h => heq1 (congrArg Fin.val h)
          have h1 : ¬ (k : ℕ) < m + 1 := by omega
          have h2 : ¬ (k : ℕ) < 2 * m + 1 + 1 - (m + 1) := by omega
          have h3 : ¬ (k : ℕ) < m := by omega
          have h4 : ¬ (k : ℕ) < 2 * m + 1 + 1 - m := by omega
          rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg hk0, if_neg hk1]
          ring
  have hpt0 : pt (2 * m + 1) m m k0 = 0 ∧ pt (2 * m + 1) m m k1 = 0 := by
    unfold pt
    have h1 : ¬ (k0 : ℕ) < m := by dsimp only [k0]; omega
    have h2 : (k0 : ℕ) < 2 * m + 1 + 1 - m := by dsimp only [k0]; omega
    have h3 : ¬ (k1 : ℕ) < m := by dsimp only [k1]; omega
    have h4 : (k1 : ℕ) < 2 * m + 1 + 1 - m := by dsimp only [k1]; omega
    simp [h1, h2, h3, h4]
  intro y hy
  simp_rw [hdiff]
  have hsum : ∑ k : Fin (2 * m + 1 + 1),
      (if k = k0 then (-1 : ℝ) else if k = k1 then 1 else 0) * (y k - pt (2 * m + 1) m m k) =
      (-1) * (y k0 - pt (2 * m + 1) m m k0) + 1 * (y k1 - pt (2 * m + 1) m m k1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hk01.symm, Finset.mem_univ k1⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase k0).erase k1,
        (if k = k0 then (-1 : ℝ) else if k = k1 then 1 else 0) * (y k - pt (2 * m + 1) m m k) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hk1' : k ≠ k1 := Finset.ne_of_mem_erase hk
        have hk0' : k ≠ k0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp [hk0', hk1']
    rw [hrest, add_zero, if_pos rfl, if_neg hk01.symm, if_pos rfl]
  rw [hsum, hpt0.1, hpt0.2, hmid_eq y hy]
  ring

theorem K_convex (m δ : ℕ) : Convex ℝ (K m δ) := sec_convex

theorem P_odd_facesOfDim_zero (m : ℕ) :
    (facesOfDim (P (2 * m + 1)) 0).encard = ((m + 1) ^ 2 + 1 : ℕ) := by
  rw [P_odd]
  obtain ⟨heq, hnot⟩ := facesOfDim_pyr_zero (K_convex m 1) (K_nonempty m 1) (apex_notMem m)
  rw [heq, Set.encard_insert_of_notMem hnot]
  have hK0 := K_facesOfDim_card m 1 0
  have hchoose : 2 * Nat.choose (m + 1) 2 + (m + 1) ^ 2 = Nat.choose (2 * m + 2) 2 := by
    rw [Nat.choose_two_right, Nat.choose_two_right]
    have h1 : (m + 1) * (m + 1 - 1) = (m + 1) * m := by congr 1
    have h2 : (2 * m + 2) * (2 * m + 2 - 1) = 2 * ((m + 1) * (2 * m + 1)) := by
      have : 2 * m + 2 - 1 = 2 * m + 1 := by omega
      rw [this]
      ring
    rw [h1, h2]
    have hd1 : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + r + 1) * r, by ring⟩
      · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
    obtain ⟨t, ht⟩ := hd1
    rw [ht, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
    nlinarith
  have hK0_val : (facesOfDim (K m 1) 0).encard = ((m + 1) ^ 2 : ℕ) := by
    cases h : (facesOfDim (K m 1) 0).encard with
    | top => simp [h] at hK0
    | coe a =>
      rw [h] at hK0
      have hnat : a + 2 * Nat.choose (m + 1) 2 = Nat.choose (2 * m + 2) 2 := by exact_mod_cast hK0
      have ha : a = (m + 1) ^ 2 := by omega
      exact congrArg Nat.cast ha
  rw [hK0_val]
  norm_cast

theorem P_odd_facesOfDim_succ (m k : ℕ) :
    (facesOfDim (P (2 * m + 1)) (k + 1)).encard + (2 * Nat.choose (m + 2) (k + 3) : ℕ) =
      (Nat.choose (2 * m + 3) (k + 3) : ℕ) := by
  rw [P_odd]
  obtain ⟨heq, hdisj, hinj⟩ := facesOfDim_pyr_succ (K_convex m 1) (K_nonempty m 1) (apex_notMem m) k
  rw [heq, Set.encard_union_eq hdisj, hinj.encard_image]
  have h1 := K_facesOfDim_card m 1 (k + 1)
  have h2 := K_facesOfDim_card m 1 k
  have hpas1 : Nat.choose (2 * m + 3) (k + 3) =
      Nat.choose (2 * m + 2) (k + 2) + Nat.choose (2 * m + 2) (k + 3) :=
    Nat.choose_succ_succ (2 * m + 2) (k + 2)
  have hpas2 : Nat.choose (m + 2) (k + 3) =
      Nat.choose (m + 1) (k + 2) + Nat.choose (m + 1) (k + 3) :=
    Nat.choose_succ_succ (m + 1) (k + 2)
  have hsum :
      ((facesOfDim (K m 1) (k + 1)).encard + (2 * Nat.choose (m + 1) (k + 3) : ℕ)) +
      ((facesOfDim (K m 1) k).encard + (2 * Nat.choose (m + 1) (k + 2) : ℕ)) =
      (Nat.choose (2 * m + 2) (k + 3) : ℕ) + (Nat.choose (2 * m + 2) (k + 2) : ℕ) := by
    rw [h1, h2]
  have hlhs :
      ((facesOfDim (K m 1) (k + 1)).encard + (2 * Nat.choose (m + 1) (k + 3) : ℕ)) +
      ((facesOfDim (K m 1) k).encard + (2 * Nat.choose (m + 1) (k + 2) : ℕ)) =
      ((facesOfDim (K m 1) (k + 1)).encard + (facesOfDim (K m 1) k).encard) +
        (2 * Nat.choose (m + 2) (k + 3) : ℕ) := by
    rw [hpas2]
    push_cast
    ring
  have hrhs :
      ((Nat.choose (2 * m + 2) (k + 3) : ℕ) : ℕ∞) + (Nat.choose (2 * m + 2) (k + 2) : ℕ) =
      (Nat.choose (2 * m + 3) (k + 3) : ℕ) := by
    rw [hpas1]
    push_cast
    ring
  rw [← hlhs, hsum, hrhs]

def orderIsoProdCongr {α α' β β' : Type*} [Preorder α] [Preorder α'] [Preorder β] [Preorder β']
    (e1 : α ≃o α') (e2 : β ≃o β') : α × β ≃o α' × β' where
  toFun p := (e1 p.1, e2 p.2)
  invFun q := (e1.symm q.1, e2.symm q.2)
  left_inv := fun ⟨a, b⟩ => Prod.ext (e1.left_inv a) (e2.left_inv b)
  right_inv := fun ⟨a, b⟩ => Prod.ext (e1.right_inv a) (e2.right_inv b)
  map_rel_iff' := fun {_ _} => and_congr e1.map_rel_iff e2.map_rel_iff

theorem pyrSet_freeSum_faceIso (m : ℕ) :
    Nonempty ({F : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) // IsFace (freeSumSimplex m) F} × Bool ≃o
      {G : Set (((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) × ℝ) // IsFace (pyrSet (freeSumSimplex m)) G}) := by
  let emb0 : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) →ₗ[ℝ]
      (((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) × ℝ) := LinearMap.inl ℝ _ ℝ
  have hK'conv : Convex ℝ (emb0 '' freeSumSimplex m) := (convex_convexHull ℝ _).linear_image emb0
  have hK'ne : (emb0 '' freeSumSimplex m).Nonempty :=
    ⟨emb0 (0, 0), ⟨(0, 0), zero_mem_freeSumSimplex m, rfl⟩⟩
  have hv_not : ((0, 0), (1 : ℝ)) ∉ affineSpan ℝ (emb0 '' freeSumSimplex m) := by
    intro hmem
    have hsub : emb0 '' freeSumSimplex m ⊆
        ((LinearMap.ker (LinearMap.snd ℝ ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) ℝ)).toAffineSubspace : Set _) := by
      rintro _ ⟨x, -, rfl⟩
      simp [emb0]
    have hker : ((0, 0), (1 : ℝ)) ∈
        (LinearMap.ker (LinearMap.snd ℝ ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) ℝ)).toAffineSubspace :=
      affineSpan_le.2 hsub hmem
    simp at hker
  have hinj : Set.InjOn emb0 (freeSumSimplex m) := fun x _ y _ h => (Prod.mk.inj h).1
  let e1 := linear_faceIso emb0 (convex_convexHull ℝ _) hinj
  let e2 := pyrFaceIso hK'conv hK'ne hv_not
  let eProd : ({F // IsFace (freeSumSimplex m) F} × Bool) ≃o
      ({F // IsFace (emb0 '' freeSumSimplex m) F} × Bool) :=
    orderIsoProdCongr e1 (OrderIso.refl Bool)
  exact ⟨eProd.trans e2⟩

def orderDualProdBool {α : Type*} [PartialOrder α] :
    OrderDual α × Bool ≃o OrderDual (α × Bool) where
  toFun p := OrderDual.toDual (OrderDual.ofDual p.1, !p.2)
  invFun q := (OrderDual.toDual (OrderDual.ofDual q).1, !(OrderDual.ofDual q).2)
  left_inv := by rintro ⟨a, b⟩; cases b <;> rfl
  right_inv := by
    intro q
    apply OrderDual.ofDual.injective
    show ((OrderDual.ofDual q).1, !!(OrderDual.ofDual q).2) = OrderDual.ofDual q
    cases h : (OrderDual.ofDual q).2 <;> exact Prod.ext rfl (by simp [h])
  map_rel_iff' := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩
    cases b1 <;> cases b2 <;> simp

theorem P_even_combDual (m : ℕ) : CombDual (P (2 * m)) (freeSumSimplex m) := by
  rw [P_even]
  exact ⟨(K_faceIso m 0).trans (prodSimplex_dualIso_freeSum m)⟩

theorem P_odd_combDual (m : ℕ) : CombDual (P (2 * m + 1)) (pyrSet (freeSumSimplex m)) := by
  rw [P_odd]
  let ePyr := pyrFaceIso (K_convex m 1) (K_nonempty m 1) (apex_notMem m)
  let eBase := (K_faceIso m 1).trans (prodSimplex_dualIso_freeSum m)
  obtain ⟨eDualPyr⟩ := pyrSet_freeSum_faceIso m
  exact ⟨ePyr.symm.trans ((orderIsoProdCongr eBase (OrderIso.refl Bool)).trans
    (orderDualProdBool.trans eDualPyr.dual))⟩

end Concrete

end OMA.P_mo_378880_c3

open OMA.P_mo_378880_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_378880_c3.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    rw [P_even]
    exact K_combEquiv m 0
  · intro m
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [base_eq]; exact P_odd m
    · rw [base_eq]; exact K_face m
    · rw [base_eq]; exact apex_notMem m
    · rw [base_eq, P_even]
      exact CombEquiv.trans (K_combEquiv m 1) (CombEquiv.symm (K_combEquiv m 0))
    · exact perp_foot m
  · intro n
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hlist : listedPts (2 * m) = S0 m 0 := by
        ext x
        constructor
        · rintro ⟨i, j, ⟨hi, hj⟩ | ⟨hi, hj⟩, rfl⟩
          · exact ⟨i, j, by omega, by omega, rfl⟩
          · omega
        · rintro ⟨i, j, hi, hj, rfl⟩
          exact ⟨i, j, Or.inl ⟨by omega, by omega⟩, rfl⟩
      rw [P_even, hlist]
      exact ⟨K_eq_hull m 0, K_extremePoints m 0⟩
    · have hlist : listedPts (2 * m + 1) = insert (pt (2 * m + 1) (m + 1) (m + 1)) (S0 m 1) := by
        ext x
        constructor
        · rintro ⟨i, j, ⟨hi, hj⟩ | ⟨hi, hj⟩, rfl⟩
          · exact Or.inr ⟨i, j, by omega, by omega, rfl⟩
          · have hi' : i = m + 1 := by omega
            have hj' : j = m + 1 := by omega
            subst hi' hj'
            exact Or.inl rfl
        · rintro (rfl | ⟨i, j, hi, hj, rfl⟩)
          · exact ⟨m + 1, m + 1, Or.inr ⟨by omega, by omega⟩, rfl⟩
          · exact ⟨i, j, Or.inl ⟨by omega, by omega⟩, rfl⟩
      rw [P_odd, hlist]
      refine ⟨?_, ?_⟩
      · rw [K_eq_hull m 1, insert_eq, convexHull_convexHull_union_right, ← insert_eq]
      · rw [extremePoints_pyr (K_convex m 1) (K_nonempty m 1) (apex_notMem m), K_extremePoints m 1]
  · intro n
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [P_even]; exact K_finrank m 0
    · rw [P_odd, finrank_vectorSpan_pyr_cone Subset.rfl (K_nonempty m 1) (apex_notMem m),
        K_finrank m 1]
  · intro m k
    rw [P_even]
    exact K_facesOfDim_card m 0 k
  · exact P_odd_facesOfDim_zero
  · exact P_odd_facesOfDim_succ
  · exact P_even_combDual
  · exact P_odd_combDual
  · exact zeroSumPolar_eq
