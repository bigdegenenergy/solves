import OMAStatements.S_mo_378422_c3

/-!
Proof of OMA.S_mo_378422_c3.main (MathOverflow 378422).

Sources of reused parts:
- The non-unital example C x C_0(R, C) is adapted from mo-378422.
- The unital classification showing A is *-isomorphic to M_2(C) is adapted from mo-378422-c2
  and generalized to an arbitrary universe Type u.

New parts in this proof:
- Promoting any NonUnitalCStarAlgebra having a two-sided unit to CStarAlgebra.
- Complete classification in the non-unital case via the unitization U = Unitization C A:
  connectedness makes all non-zero projections of A conjugate in U, compactness makes each
  off-diagonal corner (1 - p) A p finite-dimensional, and if (1 - p) A p were non-zero then
  finite-dimensional spectral calculus produces three pairwise orthogonal non-zero projections
  p_1, p_2, p_3 in A whose seven non-empty sums give seven equal corner dimensions forcing
  dim((1 - p) A p) = 0, a contradiction. Hence p is central and unique in A.
- Deductions that neither a C*-algebra with trivial center nor a simple C*-algebra (unital or
  non-unital) other than M_2(C) can have a non-empty compact connected set of non-trivial
  projections.
-/

namespace OMA.P_mo_378422_c3

open OMA.S_mo_378422_c3
open Set Metric Topology Filter
open scoped Ring

universe u

/-! Part 1: Non-unital example `ℂ × C_0(ℝ, ℂ)` (adapted from `mo-378422`) -/

section NonUnitalExample

lemma idem_zero (g : ZeroAtInftyContinuousMap ℝ ℂ) (h : g * g = g) : g = 0 := by
  have hpt : ∀ x, g x = 0 ∨ g x = 1 := by
    intro x
    have hx : g x * g x = g x := by
      have := congrArg (fun k : ZeroAtInftyContinuousMap ℝ ℂ => k x) h
      simpa using this
    have : g x * (g x - 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.1 this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linear_combination h1)
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a, g a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (ZeroAtInftyContinuousMap.ext hall)
  have ha1 : g a = 1 := (hpt a).resolve_left ha
  have hev : ∀ᶠ x in Filter.cocompact ℝ, ‖g x‖ < 1 / 2 := by
    have ht := (ZeroAtInftyContinuousMapClass.zero_at_infty g).norm
    rw [norm_zero] at ht
    exact ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨b, hb⟩ := hev.exists
  have hb0 : g b = 0 := by
    rcases hpt b with h | h
    · exact h
    · rw [h] at hb; norm_num at hb
  have hcont : Continuous (fun x => (g x).re) := Complex.continuous_re.comp g.continuous
  obtain ⟨c, hc⟩ := intermediate_value_univ b a hcont
    (show (1 / 2 : ℝ) ∈ Icc (g b).re (g a).re by rw [hb0, ha1]; norm_num)
  rcases hpt c with h | h <;> simp only [h, Complex.zero_re, Complex.one_re] at hc <;> norm_num at hc

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def g0 : ZeroAtInftyContinuousMap ℝ ℂ where
  toFun x := ((bump x : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp bump.continuous
  zero_at_infty' := (bump.hasCompactSupport.comp_left Complex.ofReal_zero).is_zero_at_infty

lemma g0_ne : g0 ≠ 0 := by
  intro h
  have := congrArg (fun k : ZeroAtInftyContinuousMap ℝ ℂ => k 0) h
  have h1 : bump 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])
  simp [g0, h1] at this

lemma example_P_eq :
    NontrivialProjections (ℂ × ZeroAtInftyContinuousMap ℝ ℂ) = {(1, 0)} := by
  ext ⟨z, g⟩
  simp only [NontrivialProjections, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hproj, hne, -⟩
    have hidem : (z, g) * (z, g) = (z, g) := hproj.isIdempotentElem
    rw [Prod.ext_iff] at hidem
    simp only [Prod.fst_mul, Prod.snd_mul] at hidem
    have hg : g = 0 := idem_zero g hidem.2
    have hz : z * (z - 1) = 0 := by linear_combination hidem.1
    rcases mul_eq_zero.1 hz with h0 | h1
    · exact absurd (by rw [h0, hg]; rfl) hne
    · rw [hg, show z = 1 by linear_combination h1]
  · rintro h
    rw [Prod.ext_iff] at h
    obtain ⟨hz, hg⟩ := h
    simp only at hz hg
    subst hz hg
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [IsIdempotentElem, Prod.ext_iff]; simp
    · rw [IsSelfAdjoint, Prod.ext_iff]; simp
    · intro h; rw [Prod.ext_iff] at h; simp at h
    · intro h
      have := (h (0, g0)).1
      rw [Prod.ext_iff] at this
      simp only [Prod.mk_mul_mk, mul_zero, zero_mul] at this
      exact g0_ne this.2.symm

lemma exists_nonunital_example :
    ∃ (A : Type) (alg : NonUnitalCStarAlgebra A),
      letI : NonUnitalCStarAlgebra A := alg
      let P := NontrivialProjections A
      (¬ Nonempty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)) ∧
        P.Nonempty ∧ IsCompact P ∧ IsConnected P := by
  refine ⟨ℂ × ZeroAtInftyContinuousMap ℝ ℂ, inferInstance, ?_⟩
  dsimp only
  rw [example_P_eq]
  refine ⟨?_, Set.singleton_nonempty _, isCompact_singleton, isConnected_singleton⟩
  rintro ⟨e⟩
  obtain ⟨x, hx⟩ := e.surjective !![0, 1; 0, 0]
  obtain ⟨y, hy⟩ := e.surjective !![0, 0; 1, 0]
  have hx' : e x = !![0, 1; 0, 0] := hx
  have hy' : e y = !![0, 0; 1, 0] := hy
  have hxy : e (x * y) = e (y * x) := by rw [mul_comm]
  rw [map_mul, map_mul, hx', hy'] at hxy
  have := congrFun (congrFun hxy 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

end NonUnitalExample

/-! Part 2: Unital classification in any universe `Type u` (adapted from `mo-378422-c2`) -/

section UnitalCase

variable {A : Type u} [CStarAlgebra A] {p q : A}

def PUnital (A : Type u) [CStarAlgebra A] : Set A :=
  {x | IsStarProjection x ∧ x ≠ 0 ∧ x ≠ 1}

lemma compl_mem (hp : p ∈ PUnital A) : 1 - p ∈ PUnital A :=
  ⟨hp.1.one_sub, sub_ne_zero.mpr hp.2.2.symm, fun h => hp.2.1 (sub_eq_self.mp h)⟩

lemma similar (hc : IsConnected (PUnital A)) (hp : p ∈ PUnital A) (hq : q ∈ PUnital A) :
    IsConj p q := by
  refine hc.2.induction₂ IsConj (fun x hx => ?_) (fun _ _ _ _ _ _ => .trans)
    (fun _ _ _ _ => .symm) hp hq
  have xx : x * x = x := hx.1.isIdempotentElem
  have h : ∀ᶠ y in 𝓝 x, IsUnit (y * x + (1 - y) * (1 - x)) :=
    (by fun_prop : Continuous fun y => y * x + (1 - y) * (1 - x)).tendsto' x 1
      (by simp [xx, hx.1.one_sub.isIdempotentElem.eq]) (Units.nhds 1)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
  have yy : y * y = y := hy'.1.isIdempotentElem
  refine ⟨hy.unit, ?_⟩
  simp only [SemiconjBy, IsUnit.unit_spec, add_mul, mul_add, mul_assoc, xx, sub_mul, one_mul,
    mul_sub, mul_one, yy, sub_self, add_zero, ← mul_assoc y y x]

noncomputable def off (p : A) : Submodule ℂ A :=
  LinearMap.eqLocus (.mulRight ℂ p) .id ⊓ LinearMap.ker (.mulLeft ℂ p)

lemma off_finite (hk : IsCompact (PUnital A)) (hp : p ∈ PUnital A) :
    FiniteDimensional ℂ (off p) := by
  have pp : p * p = p := hp.1.isIdempotentElem
  have sp := hp.1.isSelfAdjoint.star_eq
  have cd : Continuous fun r : A => r * p + (1 - p) := by fun_prop
  obtain ⟨ε, he, he'⟩ := nhds_basis_closedBall.mem_iff.mp
    (cd.tendsto' p 1 (by simp [pp]) (Units.nhds 1))
  let f (r : A) := (1 - p) * r * p * (r * p + (1 - p))⁻¹ʳ
  have cf : ContinuousOn f (insert 0 (insert 1 (PUnital A)) ∩ closedBall p ε) := fun r hr =>
    ((by fun_prop : Continuous fun y => (1 - p) * y * p).continuousAt.mul
      ((NormedRing.inverse_continuousAt (he' hr.2).unit).comp_of_eq cd.continuousAt
        (he' hr.2).unit_spec.symm)).continuousWithinAt
  have hK := (((hk.insert 1).insert 0).inter_right isClosed_closedBall).image_of_continuousOn cf
  let g (x : A) := (p + x) * (1 + star x * x)⁻¹ʳ * star (p + x)
  have cb : Continuous fun x : A => 1 + star x * x := by fun_prop
  have g0 : g 0 = p := by simp [g, sp, pp]
  have cg : Tendsto g (𝓝 0) (𝓝 p) := g0 ▸
    ((by fun_prop : Continuous fun x => p + x).continuousAt.mul
      ((NormedRing.inverse_continuousAt 1).comp_of_eq cb.continuousAt (by simp))).mul
      (by fun_prop : Continuous fun x => star (p + x)).continuousAt
  obtain ⟨δ, hδ, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (cb.tendsto' 0 1 (by simp) (Units.nhds 1))
      (cg (closedBall_mem_nhds p he)))
  have emb : IsClosedEmbedding ((↑) : off p → A) :=
    ((isClosed_eq (continuous_mul_const p) continuous_id).inter
      (isClosed_eq (continuous_const_mul p) continuous_const)).isClosedEmbedding_subtypeVal
  apply FiniteDimensional.of_isCompact_closedBall ℂ hδ (c := (0 : off p))
  refine (emb.isCompact_preimage hK).of_isClosed_subset isClosed_closedBall ?_
  rintro ⟨x, (xp : x * p = x), (px : p * x = 0)⟩ h
  obtain ⟨hu, hr⟩ := sub (a := x) h
  have h' : star x * p = 0 := by simpa [sp] using congrArg star px
  have k : g x * (p + x) = p + x := by
    have e : star (p + x) * (p + x) = (1 + star x * x) * p := by
      simp [add_mul, mul_add, sp, pp, px, h', mul_assoc, xp]
    rw [mul_assoc, e, ← mul_assoc, Ring.inverse_mul_cancel_right _ _ hu, add_mul, pp, xp]
  have hg : IsStarProjection (g x) :=
    ⟨show g x * ((p + x) * _ * _) = g x by rw [← mul_assoc, ← mul_assoc, k],
      ((IsSelfAdjoint.one A).add (.star_mul_self x)).ringInverse.conjugate _⟩
  refine ⟨g x, ⟨by simp [PUnital, hg]; tauto, hr⟩, ?_⟩
  have xx : x * x = 0 := by simpa [mul_assoc, px] using congrArg (· * x) xp.symm
  have a : (1 - p) * (p + x) = x * (p + x) := by
    simp [sub_mul, mul_add, pp, px, xp, xx]
  have : (1 - p) * g x = x * g x := by simp only [g, ← mul_assoc, a]
  have e : (1 - p) * g x * p = x * (g x * p + (1 - p)) := by
    simp [this, mul_add, mul_sub, xp, mul_assoc]
  simp only [f, e]
  exact Ring.mul_inverse_cancel_right _ _ (he' hr)

lemma finite_alg (hk : IsCompact (PUnital A)) (hc : IsConnected (PUnital A)) (hp : p ∈ PUnital A) :
    FiniteDimensional ℂ A := by
  have := off_finite hk hp
  obtain ⟨u, hu⟩ := similar hc hp (compl_mem hp)
  have pp : p * p = p := hp.1.isIdempotentElem
  let F (a b : A) : A →ₗ[ℂ] off p :=
    (.mulLeft ℂ ((1 - p) * a) ∘ₗ .mulRight ℂ (b * p)).codRestrict (off p) fun x =>
      ⟨by simp [mul_assoc, pp], by simp [← mul_assoc, mul_sub, pp]⟩
  apply Module.Finite.of_injective ((F 1 1).prod ((F u 1).prod ((F 1 u).prod (F u u))))
  refine (injective_iff_map_eq_zero _).mpr fun x h => ?_
  have L (z : A) (h : (1 - p) * 1 * z = 0) (h' : (1 - p) * u * z = 0) : z = 0 := by
    rw [mul_one, sub_mul, one_mul, sub_eq_zero] at h
    rwa [← hu.eq, mul_assoc, ← h, u.mul_right_eq_zero] at h'
  have h₁ : x * (1 * p) = 0 := L _ (congrArg (·.1.1) h) (congrArg (·.2.1.1) h)
  have h₂ : x * (u * p) = 0 := L _ (congrArg (·.2.2.1.1) h) (congrArg (·.2.2.2.1) h)
  rw [one_mul] at h₁
  rwa [hu.eq, ← mul_assoc, u.mul_left_eq_zero, mul_sub, mul_one, h₁, sub_zero] at h₂

lemma minimal [FiniteDimensional ℂ A] (hc : IsConnected (PUnital A)) (hp : p ∈ PUnital A)
    (hq : IsStarProjection q) (h0 : q ≠ 0) (h : q * p = q) : q = p := by
  obtain ⟨u, hu⟩ := similar hc ⟨hq, h0, by rintro rfl; rw [one_mul] at h; exact hp.2.2 h⟩ hp
  let R (r : A) := LinearMap.eqLocus (.mulRight ℂ r) (.id : A →ₗ[ℂ] A)
  let F : R p →ₗ[ℂ] R q := (LinearMap.mulRight ℂ (u : A)).restrict fun x (hx : x * p = x) =>
    show x * u * q = x * u by rw [mul_assoc, hu.eq, ← mul_assoc, hx]
  have eq := Submodule.eq_of_le_of_finrank_le
    (show R q ≤ R p from fun x (hx : x * q = x) => show x * p = x by rw [← hx, mul_assoc, h])
    (LinearMap.finrank_le_finrank_of_injective (f := F) fun x y e =>
      Subtype.ext (u.isUnit.mul_left_inj.mp (congrArg Subtype.val e)))
  have pq : p * q = p := show p ∈ R q from eq.symm ▸ (hp.1.isIdempotentElem : p * p = p)
  simpa [hp.1.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, pq] using (congrArg star h).symm

lemma scalar_sa [Nontrivial A] [FiniteDimensional ℂ A]
    (hc : IsConnected (PUnital A)) (hp : p ∈ PUnital A)
    {x : A} (hs : IsSelfAdjoint x) (hx : x * p = x) (hne : x ≠ 0) :
    ∃ t ∈ spectrum ℝ x, t ≠ 0 ∧ x = t • p := by
  have := FiniteDimensional.complexToReal A
  obtain ⟨t, ht, tn⟩ : ∃ t ∈ spectrum ℝ x, t ≠ 0 := by
    by_contra! H
    exact hne (CFC.eq_zero_of_spectrum_subset_zero (R := ℝ) x H)
  have fin : (spectrum ℝ x).Finite :=
    (Module.End.finite_spectrum (Algebra.lmul ℝ A x)).subset fun t ht h =>
      ht (Algebra.lmul_isUnit_iff.mp (by rwa [map_sub, AlgHom.commutes]))
  have cf (f : ℝ → ℝ) := fin.continuousOn f
  let f : ℝ → ℝ := fun z => if z = t then 1 else 0
  let r := cfc f x
  have hr : IsStarProjection r := by
    refine ⟨?_, IsSelfAdjoint.cfc⟩
    show cfc f x * cfc f x = cfc f x
    rw [← cfc_mul f f x (cf _) (cf _)]
    exact cfc_congr fun z _ => by simp [f]
  have rn : r ≠ 0 := fun h => by
    simpa [f] using eqOn_of_cfc_eq_cfc (h.trans (cfc_zero ℝ x).symm) (cf _) (cf _) hs ht
  have rx : r * x = t • r := by
    show cfc f x * x = t • cfc f x
    nth_rw 2 [← cfc_id ℝ x hs]
    rw [← cfc_mul f id x (cf _) (cf _), ← cfc_smul t f x (cf _)]
    exact cfc_congr fun z _ => by simp +contextual [f]
  have rp : r * p = r := smul_right_injective A tn <|
    show t • (r * p) = t • r by rw [← smul_mul_assoc, ← rx, mul_assoc, hx]
  have px : p * x = x := by simpa [hs.star_eq, hp.1.isSelfAdjoint.star_eq] using congrArg star hx
  rw [minimal hc hp hr rn rp, px] at rx
  exact ⟨t, ht, tn, rx⟩

lemma unital_iso_M2 (hne : (PUnital A).Nonempty) (hk : IsCompact (PUnital A))
    (hc : IsConnected (PUnital A)) :
    Nonempty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨p, hp⟩ := hne
  have : Nontrivial A := ⟨p, 0, hp.2.1⟩
  have := finite_alg hk hc hp
  have pp : p * p = p := hp.1.isIdempotentElem
  have sp := hp.1.isSelfAdjoint.star_eq
  have sc (x : A) : p * x * p ∈ ℂ ∙ p := by
    have : Submodule.span ℂ (selfAdjoint A : Set A) ≤ (ℂ ∙ p).comap (.mulLeftRight ℂ (p, p)) :=
      Submodule.span_le.mpr fun y (hy : IsSelfAdjoint y) => show p * y * p ∈ ℂ ∙ p by
        by_cases h : p * y * p = 0
        · simp [h]
        obtain ⟨t, _, _, ht⟩ := scalar_sa hc hp (hy.conjugate_self hp.1.isSelfAdjoint)
          (by simp [mul_assoc, pp]) h
        exact ht ▸ Submodule.smul_of_tower_mem _ t (Submodule.mem_span_singleton_self p)
    exact this (span_selfAdjoint (A := A) ▸ Submodule.mem_top)
  obtain ⟨u, hu⟩ := similar hc hp (compl_mem hp)
  let x := (u : A) * p
  have xp : x * p = x := by simp only [x, mul_assoc, pp]
  have px : p * x = 0 := by
    simp only [x, hu.eq, ← mul_assoc, mul_sub, mul_one, pp, sub_self, zero_mul]
  have xn : star x * x ≠ 0 :=
    mt ((CStarRing.star_mul_self_eq_zero_iff x).trans u.mul_right_eq_zero).mp hp.2.1
  obtain ⟨t, ht, tn, eq⟩ := scalar_sa hc hp (.star_mul_self x) (by rw [mul_assoc, xp]) xn
  let v := (Real.sqrt t)⁻¹ • x
  have vp : v * p = v := by rw [smul_mul_assoc, xp]
  have pv : p * v = 0 := by rw [mul_smul_comm, px, smul_zero]
  have vv : star v * v = p := by
    rw [star_smul, star_trivial, smul_mul_smul_comm, eq, smul_smul, ← mul_inv,
      Real.mul_self_sqrt (spectrum_star_mul_self_nonneg t ht), inv_mul_cancel₀ tn, one_smul]
  have sv : star v * p = 0 := by simpa [sp] using congrArg star pv
  have vvv : v * star v * v = v := by rw [mul_assoc, vv, vp]
  have vv' : v * star v = 1 - p :=
    minimal hc (compl_mem hp) ⟨by rw [IsIdempotentElem, ← mul_assoc, vvv], .mul_star_self v⟩
      (fun h => hp.2.1 (by rw [← vv, (CStarRing.mul_star_self_eq_zero_iff v).mp h, mul_zero]))
      (by rw [mul_sub, mul_one, mul_assoc, sv, mul_zero, sub_zero])
  let e : Fin 2 → A := ![p, v]
  have ep (i) : e i * p = e i := by fin_cases i <;> simp [e, pp, vp]
  have orth (i j) : star (e i) * e j = if i = j then p else 0 := by
    fin_cases i <;> fin_cases j <;> simp [e, pp, sp, sv, pv, vv]
  have total : ∑ i, e i * star (e i) = 1 := by simp [e, sp, pp, vv']
  have orth' (i j x) : star (e i) * (e j * x) = (if i = j then p else 0) * x := by
    rw [← mul_assoc, orth]
  have m4 (i j k l) :
      e i * star (e j) * (e k * star (e l)) = if j = k then e i * star (e l) else 0 := by
    rw [mul_assoc, orth']
    split_ifs
    · rw [← mul_assoc, ep]
    · simp
  let G : Matrix (Fin 2) (Fin 2) ℂ →⋆ₙₐ[ℂ] A :=
    { toFun := fun m => ∑ i, ∑ j, m i j • (e i * star (e j))
      map_smul' := fun z m => by simp [smul_smul]
      map_zero' := by simp
      map_add' := fun m n => by simp [add_smul, Finset.sum_add_distrib]
      map_mul' := fun m n => by
        simp [Matrix.mul_apply, add_mul, mul_add, m4]
        module
      map_star' := fun m => by
        simp
        abel }
  refine ⟨(StarAlgEquiv.ofBijective G
    ⟨(injective_iff_map_eq_zero G).mpr fun m h => Matrix.ext fun i j => ?_, fun y => ?_⟩).symm⟩
  · simpa [-Fin.sum_univ_two, G, Finset.mul_sum, Finset.sum_mul, mul_assoc, orth', orth, pp,
      hp.2.1] using congrArg (star (e i) * · * e j) h
  choose c h using fun x => Submodule.mem_span_singleton.mp (sc x)
  refine ⟨fun i j => c (star (e i) * y * e j), ?_⟩
  have key (i j) : c (star (e i) * y * e j) • (e i * star (e j)) =
      e i * star (e i) * y * (e j * star (e j)) := by
    have pe : p * star (e j) = star (e j) := by simpa [sp] using congrArg star (ep j)
    rw [show e i * star (e j) = e i * p * star (e j) by rw [ep], ← smul_mul_assoc,
      ← mul_smul_comm, h]
    simp only [mul_assoc, pe]
    rw [← mul_assoc _ p, ep]
  simp [-Fin.sum_univ_two, G, key, ← Finset.mul_sum, ← Finset.sum_mul, total]

end UnitalCase

/-! Part 3: Promoting a `NonUnitalCStarAlgebra` with a unit to `CStarAlgebra` -/

section WithUnit

lemma iso_M2_of_hasUnit {A : Type u} [NonUnitalCStarAlgebra A]
    (hu : HasUnit A) (hne : (NontrivialProjections A).Nonempty)
    (hk : IsCompact (NontrivialProjections A))
    (hc : IsConnected (NontrivialProjections A)) :
    Nonempty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨e, he⟩ := hu
  let instRing : Ring A :=
    { (inferInstance : NonUnitalRing A) with
      one := e
      one_mul := fun a => (he a).1
      mul_one := fun a => (he a).2 }
  let instNormedRing : NormedRing A :=
    { toNorm := inferInstance
      toRing := instRing
      toMetricSpace := inferInstance
      dist_eq := dist_eq_norm_neg_add
      norm_mul_le := norm_mul_le }
  let instAlg : Algebra ℂ A :=
    Algebra.ofModule (fun c x y => smul_mul_assoc c x y) (fun c x y => mul_smul_comm c x y)
  let instNormedAlg : NormedAlgebra ℂ A :=
    { toAlgebra := instAlg
      norm_smul_le := norm_smul_le }
  let instCStar : CStarAlgebra A :=
    { toNormedRing := instNormedRing
      toStarRing := inferInstance
      toCompleteSpace := inferInstance
      toCStarRing := inferInstance
      toNormedAlgebra := instNormedAlg
      toStarModule := inferInstance }
  have hP : PUnital A = NontrivialProjections A := by
    ext p
    simp only [PUnital, NontrivialProjections, mem_ofPred_eq]
    refine and_congr_right fun _ => and_congr_right fun _ => not_congr ?_
    constructor
    · rintro rfl a
      exact he a
    · intro hp
      have := (hp e).1
      rwa [(he p).2] at this
  rw [← hP] at hne hk hc
  exact unital_iso_M2 hne hk hc

end WithUnit

/-! Part 4: Non-unital classification via unitization -/

section NonUnitalCase

variable {A : Type u} [NonUnitalCStarAlgebra A]

abbrev U (A : Type u) := Unitization ℂ A

lemma mem_range_inr_iff {x : U A} : (∃ a : A, (a : U A) = x) ↔ x.fst = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact Unitization.fst_inr ℂ a
  · intro h
    refine ⟨x.snd, ?_⟩
    have := Unitization.inl_fst_add_inr_snd_eq x
    rw [h, Unitization.inl_zero, zero_add] at this
    exact this

def nuK (A : Type u) [NonUnitalCStarAlgebra A] : Set (U A) :=
  ((↑) : A → U A) '' NontrivialProjections A

lemma mem_nuK_iff (hnu : ¬ HasUnit A) {x : U A} :
    x ∈ nuK A ↔ x.fst = 0 ∧ IsStarProjection x ∧ x ≠ 0 := by
  constructor
  · rintro ⟨p, ⟨hp, hp0, -⟩, rfl⟩
    exact ⟨Unitization.fst_inr ℂ p, Unitization.isStarProjection_inr_iff.mpr hp,
      fun h => hp0 (Unitization.inr_injective (by simpa using h))⟩
  · rintro ⟨hfst, hproj, hx0⟩
    obtain ⟨p, rfl⟩ := mem_range_inr_iff.mpr hfst
    refine ⟨p, ⟨Unitization.isStarProjection_inr_iff.mp hproj, ?_, fun hu => hnu ⟨p, hu⟩⟩, rfl⟩
    intro hp0
    exact hx0 (by simp [hp0])

lemma nu_similar {x y : U A} (hc : IsConnected (nuK A)) (hx : x ∈ nuK A) (hy : y ∈ nuK A)
    (hnu : ¬ HasUnit A) : IsConj x y := by
  refine hc.2.induction₂ IsConj (fun z hz => ?_) (fun _ _ _ _ _ _ => .trans)
    (fun _ _ _ _ => .symm) hx hy
  have hz' := (mem_nuK_iff hnu).mp hz
  have zz : z * z = z := hz'.2.1.isIdempotentElem
  have h : ∀ᶠ w in 𝓝 z, IsUnit (w * z + (1 - w) * (1 - z)) :=
    (by fun_prop : Continuous fun w => w * z + (1 - w) * (1 - z)).tendsto' z 1
      (by simp [zz, hz'.2.1.one_sub.isIdempotentElem.eq]) (Units.nhds 1)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw'
  have ww : w * w = w := ((mem_nuK_iff hnu).mp hw').2.1.isIdempotentElem
  refine ⟨hw.unit, ?_⟩
  simp only [SemiconjBy, IsUnit.unit_spec, add_mul, mul_add, mul_assoc, zz, sub_mul, one_mul,
    mul_sub, mul_one, ww, sub_self, add_zero, ← mul_assoc w w z]

noncomputable def corner (q r : U A) : Submodule ℝ (U A) where
  carrier := {x : U A | x.fst = 0 ∧ q * x = x ∧ x * r = x}
  add_mem' := fun hx hy =>
    ⟨by simp [hx.1, hy.1], by rw [mul_add, hx.2.1, hy.2.1], by rw [add_mul, hx.2.2, hy.2.2]⟩
  zero_mem' := ⟨by simp, by simp, by simp⟩
  smul_mem' := fun c x hx =>
    ⟨by simp [hx.1], by rw [mul_smul_comm, hx.2.1], by rw [smul_mul_assoc, hx.2.2]⟩

noncomputable def nuOff (p : U A) : Submodule ℂ (U A) where
  carrier := {x : U A | x.fst = 0 ∧ x * p = x ∧ p * x = 0}
  add_mem' := fun hx hy =>
    ⟨by simp [hx.1, hy.1], by rw [add_mul, hx.2.1, hy.2.1], by rw [mul_add, hx.2.2, hy.2.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp, by simp⟩
  smul_mem' := fun c x hx =>
    ⟨by simp [hx.1], by rw [smul_mul_assoc, hx.2.1], by rw [mul_smul_comm, hx.2.2, smul_zero]⟩

noncomputable def nuOffEquivCorner (p : U A) : nuOff p ≃ₗ[ℝ] corner (1 - p) p where
  toFun x := ⟨x.1, x.2.1, by simp [sub_mul, x.2.2.2], x.2.2.1⟩
  invFun y := ⟨y.1, y.2.1, y.2.2.2, by
    have := y.2.2.1
    rw [sub_mul, one_mul, sub_eq_self] at this
    exact this⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma nuOff_finite (hnu : ¬ HasUnit A) (hk : IsCompact (nuK A)) {p : U A} (hp : p ∈ nuK A) :
    FiniteDimensional ℂ (nuOff p) := by
  have hp' := (mem_nuK_iff hnu).mp hp
  have pp : p * p = p := hp'.2.1.isIdempotentElem
  have sp := hp'.2.1.isSelfAdjoint.star_eq
  have cd : Continuous fun r : U A => r * p + (1 - p) := by fun_prop
  obtain ⟨ε, he, he'⟩ := nhds_basis_closedBall.mem_iff.mp
    (cd.tendsto' p 1 (by simp [pp]) (Units.nhds 1))
  let f (r : U A) := (1 - p) * r * p * (r * p + (1 - p))⁻¹ʳ
  have cf : ContinuousOn f (insert 0 (nuK A) ∩ closedBall p ε) := fun r hr =>
    ((by fun_prop : Continuous fun y => (1 - p) * y * p).continuousAt.mul
      ((NormedRing.inverse_continuousAt (he' hr.2).unit).comp_of_eq cd.continuousAt
        (he' hr.2).unit_spec.symm)).continuousWithinAt
  have hK := ((hk.insert 0).inter_right isClosed_closedBall).image_of_continuousOn cf
  let g (x : U A) := (p + x) * (1 + star x * x)⁻¹ʳ * star (p + x)
  have cb : Continuous fun x : U A => 1 + star x * x := by fun_prop
  have g0 : g 0 = p := by simp [g, sp, pp]
  have cg : Tendsto g (𝓝 0) (𝓝 p) := g0 ▸
    ((by fun_prop : Continuous fun x => p + x).continuousAt.mul
      ((NormedRing.inverse_continuousAt 1).comp_of_eq cb.continuousAt (by simp))).mul
      (by fun_prop : Continuous fun x => star (p + x)).continuousAt
  obtain ⟨δ, hδ, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (cb.tendsto' 0 1 (by simp) (Units.nhds 1))
      (cg (closedBall_mem_nhds p he)))
  have emb : IsClosedEmbedding ((↑) : nuOff p → U A) := by
    have hcl : IsClosed (nuOff p : Set (U A)) :=
      (isClosed_eq Unitization.continuous_fst continuous_const).inter
        ((isClosed_eq (continuous_mul_const p) continuous_id).inter
          (isClosed_eq (continuous_const_mul p) continuous_const))
    exact hcl.isClosedEmbedding_subtypeVal
  apply FiniteDimensional.of_isCompact_closedBall ℂ hδ (c := (0 : nuOff p))
  refine (emb.isCompact_preimage hK).of_isClosed_subset isClosed_closedBall ?_
  rintro ⟨x, hx0, (xp : x * p = x), (px : p * x = 0)⟩ h
  obtain ⟨hu, hr⟩ := sub (a := x) h
  have h' : star x * p = 0 := by simpa [sp] using congrArg star px
  have k : g x * (p + x) = p + x := by
    have e : star (p + x) * (p + x) = (1 + star x * x) * p := by
      simp [add_mul, mul_add, sp, pp, px, h', mul_assoc, xp]
    rw [mul_assoc, e, ← mul_assoc, Ring.inverse_mul_cancel_right _ _ hu, add_mul, pp, xp]
  have hg : IsStarProjection (g x) :=
    ⟨show g x * ((p + x) * _ * _) = g x by rw [← mul_assoc, ← mul_assoc, k],
      ((IsSelfAdjoint.one (U A)).add (.star_mul_self x)).ringInverse.conjugate _⟩
  have hgfst : (g x).fst = 0 := by
    simp [g, Unitization.fst_mul, hp'.1, hx0]
  have hgmem : g x ∈ insert 0 (nuK A) := by
    by_cases h0 : g x = 0
    · exact Or.inl h0
    · exact Or.inr ((mem_nuK_iff hnu).mpr ⟨hgfst, hg, h0⟩)
  refine ⟨g x, ⟨hgmem, hr⟩, ?_⟩
  have xx : x * x = 0 := by simpa [mul_assoc, px] using congrArg (· * x) xp.symm
  have a : (1 - p) * (p + x) = x * (p + x) := by
    simp [sub_mul, mul_add, pp, px, xp, xx]
  have : (1 - p) * g x = x * g x := by simp only [g, ← mul_assoc, a]
  have e : (1 - p) * g x * p = x * (g x * p + (1 - p)) := by
    simp [this, mul_add, mul_sub, xp, mul_assoc]
  simp only [f, e]
  exact Ring.mul_inverse_cancel_right _ _ (he' hr)

lemma corner_finrank_eq_of_conj {p q : U A} (h : IsConj p q) :
    Module.finrank ℝ (corner (1 - p) p) = Module.finrank ℝ (corner (1 - q) q) := by
  obtain ⟨u, hu⟩ := h
  let uv : U A := (u : U A)
  let ui : U A := ↑(u⁻¹)
  have huvi : uv * ui = 1 := u.mul_inv
  have huiv : ui * uv = 1 := u.inv_mul
  have hup : uv * p * ui = q := by
    rw [show uv * p = q * uv from hu.eq, mul_assoc, huvi, mul_one]
  have huq : ui * q * uv = p := by
    rw [mul_assoc, show q * uv = uv * p from hu.eq.symm, ← mul_assoc, huiv, one_mul]
  have h1q : ui * q = p * ui := by
    calc ui * q = ui * q * (uv * ui) := by rw [huvi, mul_one]
      _ = (ui * q * uv) * ui := by simp [mul_assoc]
      _ = p * ui := by rw [huq]
  let e : corner (1 - p) p ≃ₗ[ℝ] corner (1 - q) q :=
    { toFun := fun x => ⟨uv * x.1 * ui, by
        refine ⟨by simp [Unitization.fst_mul, x.2.1], ?_, ?_⟩
        · calc (1 - q) * (uv * x.1 * ui)
              = uv * x.1 * ui - (q * uv) * x.1 * ui := by simp [sub_mul, mul_assoc]
            _ = uv * x.1 * ui - (uv * p) * x.1 * ui := by rw [show q * uv = uv * p from hu.eq.symm]
            _ = uv * ((1 - p) * x.1) * ui := by simp [sub_mul, mul_sub, mul_assoc]
            _ = uv * x.1 * ui := by rw [x.2.2.1]
        · calc uv * x.1 * ui * q
              = uv * (x.1 * (ui * q * uv)) * ui := by
                  simp [mul_assoc, huvi]
            _ = uv * (x.1 * p) * ui := by rw [huq]
            _ = uv * x.1 * ui := by rw [x.2.2.2]⟩
      invFun := fun y => ⟨ui * y.1 * uv, by
        refine ⟨by simp [Unitization.fst_mul, y.2.1], ?_, ?_⟩
        · calc (1 - p) * (ui * y.1 * uv)
              = ui * (1 - q) * y.1 * uv := by
                  simp [sub_mul, mul_sub, h1q, mul_assoc]
            _ = ui * ((1 - q) * y.1) * uv := by simp [mul_assoc]
            _ = ui * y.1 * uv := by rw [y.2.2.1]
        · calc ui * y.1 * uv * p
              = ui * (y.1 * (uv * p * ui)) * uv := by
                  simp [mul_assoc, huiv]
            _ = ui * (y.1 * q) * uv := by rw [hup]
            _ = ui * y.1 * uv := by rw [y.2.2.2]⟩
      map_add' := fun x y => Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun c x => Subtype.ext (by simp)
      left_inv := fun x => Subtype.ext (by
        dsimp only
        calc ui * (uv * x.1 * ui) * uv = (ui * uv) * x.1 * (ui * uv) := by simp [mul_assoc]
          _ = x.1 := by rw [huiv, one_mul, mul_one])
      right_inv := fun y => Subtype.ext (by
        dsimp only
        calc uv * (ui * y.1 * uv) * ui = (uv * ui) * y.1 * (uv * ui) := by simp [mul_assoc]
          _ = y.1 := by rw [huvi, one_mul, mul_one]) }
  exact e.finrank_eq

lemma corner_star_finrank {q r : U A} (hq : IsSelfAdjoint q) (hr : IsSelfAdjoint r) :
    Module.finrank ℝ (corner q r) = Module.finrank ℝ (corner r q) := by
  let e : corner q r ≃ₗ[ℝ] corner r q :=
    { toFun := fun x => ⟨star x.1, by
        refine ⟨by simp [Unitization.fst_star, x.2.1], ?_, ?_⟩
        · simpa [hr.star_eq] using congrArg star x.2.2.2
        · simpa [hq.star_eq] using congrArg star x.2.2.1⟩
      invFun := fun y => ⟨star y.1, by
        refine ⟨by simp [Unitization.fst_star, y.2.1], ?_, ?_⟩
        · simpa [hq.star_eq] using congrArg star y.2.2.2
        · simpa [hr.star_eq] using congrArg star y.2.2.1⟩
      map_add' := fun x y => Subtype.ext (star_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext (by simp)
      left_inv := fun x => Subtype.ext (star_star x.1)
      right_inv := fun y => Subtype.ext (star_star y.1) }
  exact e.finrank_eq

noncomputable def corner_add_left_equiv {q₁ q₂ r : U A}
    (hq₁ : q₁ * q₁ = q₁) (hq₂ : q₂ * q₂ = q₂) (h12 : q₁ * q₂ = 0) (h21 : q₂ * q₁ = 0) :
    corner (q₁ + q₂) r ≃ₗ[ℝ] corner q₁ r × corner q₂ r :=
  { toFun := fun x =>
      (⟨q₁ * x.1, by simp [Unitization.fst_mul, x.2.1],
        by rw [← mul_assoc, hq₁], by rw [mul_assoc, x.2.2.2]⟩,
       ⟨q₂ * x.1, by simp [Unitization.fst_mul, x.2.1],
        by rw [← mul_assoc, hq₂], by rw [mul_assoc, x.2.2.2]⟩)
    invFun := fun yz =>
      ⟨yz.1.1 + yz.2.1,
       by simp [yz.1.2.1, yz.2.2.1],
       by
         rw [add_mul, mul_add, mul_add, yz.1.2.2.1, yz.2.2.2.1]
         have h1 : q₁ * yz.2.1 = 0 := by rw [← yz.2.2.2.1, ← mul_assoc, h12, zero_mul]
         have h2 : q₂ * yz.1.1 = 0 := by rw [← yz.1.2.2.1, ← mul_assoc, h21, zero_mul]
         simp [h1, h2],
       by rw [add_mul, yz.1.2.2.2, yz.2.2.2.2]⟩
    map_add' := fun x y => Prod.ext (Subtype.ext (mul_add q₁ x.1 y.1)) (Subtype.ext (mul_add q₂ x.1 y.1))
    map_smul' := fun c x => Prod.ext (Subtype.ext (mul_smul_comm c q₁ x.1)) (Subtype.ext (mul_smul_comm c q₂ x.1))
    left_inv := fun x => Subtype.ext (by dsimp only; rw [← add_mul, x.2.2.1])
    right_inv := fun ⟨y, z⟩ => by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · dsimp only
        rw [mul_add, y.2.2.1]
        have h1 : q₁ * z.1 = 0 := by rw [← z.2.2.1, ← mul_assoc, h12, zero_mul]
        rw [h1, add_zero]
      · dsimp only
        rw [mul_add, z.2.2.1]
        have h2 : q₂ * y.1 = 0 := by rw [← y.2.2.1, ← mul_assoc, h21, zero_mul]
        rw [h2, zero_add] }

noncomputable def corner_add_right_equiv {q r₁ r₂ : U A}
    (hr₁ : r₁ * r₁ = r₁) (hr₂ : r₂ * r₂ = r₂) (h12 : r₁ * r₂ = 0) (h21 : r₂ * r₁ = 0) :
    corner q (r₁ + r₂) ≃ₗ[ℝ] corner q r₁ × corner q r₂ :=
  { toFun := fun x =>
      (⟨x.1 * r₁, by simp [Unitization.fst_mul, x.2.1],
        by rw [← mul_assoc, x.2.2.1], by rw [mul_assoc, hr₁]⟩,
       ⟨x.1 * r₂, by simp [Unitization.fst_mul, x.2.1],
        by rw [← mul_assoc, x.2.2.1], by rw [mul_assoc, hr₂]⟩)
    invFun := fun yz =>
      ⟨yz.1.1 + yz.2.1,
       by simp [yz.1.2.1, yz.2.2.1],
       by rw [mul_add, yz.1.2.2.1, yz.2.2.2.1],
       by
         rw [mul_add, add_mul, add_mul, yz.1.2.2.2, yz.2.2.2.2]
         have h1 : yz.1.1 * r₂ = 0 := by rw [← yz.1.2.2.2, mul_assoc, h12, mul_zero]
         have h2 : yz.2.1 * r₁ = 0 := by rw [← yz.2.2.2.2, mul_assoc, h21, mul_zero]
         simp [h1, h2]⟩
    map_add' := fun x y => Prod.ext (Subtype.ext (add_mul x.1 y.1 r₁)) (Subtype.ext (add_mul x.1 y.1 r₂))
    map_smul' := fun c x => Prod.ext (Subtype.ext (smul_mul_assoc c x.1 r₁)) (Subtype.ext (smul_mul_assoc c x.1 r₂))
    left_inv := fun x => Subtype.ext (by dsimp only; rw [← mul_add, x.2.2.2])
    right_inv := fun ⟨y, z⟩ => by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · dsimp only
        rw [add_mul, y.2.2.2]
        have h2 : z.1 * r₁ = 0 := by rw [← z.2.2.2, mul_assoc, h21, mul_zero]
        rw [h2, add_zero]
      · dsimp only
        rw [add_mul, z.2.2.2]
        have h1 : y.1 * r₂ = 0 := by rw [← y.2.2.2, mul_assoc, h12, mul_zero]
        rw [h1, zero_add] }

lemma corner_add_left_finite {q₁ q₂ r : U A}
    [FiniteDimensional ℝ (corner (q₁ + q₂) r)]
    (hq₁ : q₁ * q₁ = q₁) (hq₂ : q₂ * q₂ = q₂) (h12 : q₁ * q₂ = 0) (h21 : q₂ * q₁ = 0) :
    FiniteDimensional ℝ (corner q₁ r) ∧ FiniteDimensional ℝ (corner q₂ r) := by
  let e := corner_add_left_equiv (r := r) hq₁ hq₂ h12 h21
  have : FiniteDimensional ℝ (corner q₁ r × corner q₂ r) := e.finiteDimensional
  exact ⟨FiniteDimensional.of_injective (LinearMap.inl ℝ (corner q₁ r) (corner q₂ r))
      (fun _ _ h => congrArg Prod.fst h),
    FiniteDimensional.of_injective (LinearMap.inr ℝ (corner q₁ r) (corner q₂ r))
      (fun _ _ h => congrArg Prod.snd h)⟩

lemma corner_add_right_finite {q r₁ r₂ : U A}
    [FiniteDimensional ℝ (corner q (r₁ + r₂))]
    (hr₁ : r₁ * r₁ = r₁) (hr₂ : r₂ * r₂ = r₂) (h12 : r₁ * r₂ = 0) (h21 : r₂ * r₁ = 0) :
    FiniteDimensional ℝ (corner q r₁) ∧ FiniteDimensional ℝ (corner q r₂) := by
  let e := corner_add_right_equiv (q := q) hr₁ hr₂ h12 h21
  have : FiniteDimensional ℝ (corner q r₁ × corner q r₂) := e.finiteDimensional
  exact ⟨FiniteDimensional.of_injective (LinearMap.inl ℝ (corner q r₁) (corner q r₂))
      (fun _ _ h => congrArg Prod.fst h),
    FiniteDimensional.of_injective (LinearMap.inr ℝ (corner q r₁) (corner q r₂))
      (fun _ _ h => congrArg Prod.snd h)⟩

lemma corner_add_left_finrank {q₁ q₂ r : U A}
    [FiniteDimensional ℝ (corner (q₁ + q₂) r)]
    (hq₁ : q₁ * q₁ = q₁) (hq₂ : q₂ * q₂ = q₂) (h12 : q₁ * q₂ = 0) (h21 : q₂ * q₁ = 0) :
    Module.finrank ℝ (corner (q₁ + q₂) r) =
      Module.finrank ℝ (corner q₁ r) + Module.finrank ℝ (corner q₂ r) := by
  let e := corner_add_left_equiv (r := r) hq₁ hq₂ h12 h21
  have ⟨_, _⟩ := corner_add_left_finite (r := r) hq₁ hq₂ h12 h21
  rw [e.finrank_eq, Module.finrank_prod]

lemma corner_add_right_finrank {q r₁ r₂ : U A}
    [FiniteDimensional ℝ (corner q (r₁ + r₂))]
    (hr₁ : r₁ * r₁ = r₁) (hr₂ : r₂ * r₂ = r₂) (h12 : r₁ * r₂ = 0) (h21 : r₂ * r₁ = 0) :
    Module.finrank ℝ (corner q (r₁ + r₂)) =
      Module.finrank ℝ (corner q r₁) + Module.finrank ℝ (corner q r₂) := by
  let e := corner_add_right_equiv (q := q) hr₁ hr₂ h12 h21
  have ⟨_, _⟩ := corner_add_right_finite (q := q) hr₁ hr₂ h12 h21
  rw [e.finrank_eq, Module.finrank_prod]

lemma exists_orth_of_nuOff_ne_zero (hnu : ¬ HasUnit A) (hk : IsCompact (nuK A))
    {p : U A} (hp : p ∈ nuK A) {x : U A} (hx : x ∈ nuOff p) (hx0 : x ≠ 0) :
    ∃ q ∈ nuK A, q * p = 0 ∧ p * q = 0 := by
  have : FiniteDimensional ℂ (nuOff p) := nuOff_finite hnu hk hp
  have : FiniteDimensional ℝ (nuOff p) := FiniteDimensional.complexToReal (nuOff p)
  have hp' := (mem_nuK_iff hnu).mp hp
  have sp := hp'.2.1.isSelfAdjoint.star_eq
  let a : U A := x * star x
  have ha_sa : IsSelfAdjoint a := .mul_star_self x
  have ha_ne : a ≠ 0 := mt (CStarRing.mul_star_self_eq_zero_iff x).mp hx0
  have ha_fst : a.fst = 0 := by simp [a, Unitization.fst_mul, hx.1]
  have hpa : p * a = 0 := by simp [a, ← mul_assoc, hx.2.2]
  have hap : a * p = 0 := by
    have hxp : star x * p = 0 := by simpa [sp] using congrArg star hx.2.2
    simp [a, mul_assoc, hxp]
  let L : Module.End ℝ (nuOff p) :=
    { toFun := fun y => ⟨a * y.1, by
        refine ⟨by simp [Unitization.fst_mul, ha_fst], by rw [mul_assoc, y.2.2.1], ?_⟩
        rw [← mul_assoc, hpa, zero_mul]⟩
      map_add' := fun y z => Subtype.ext (mul_add a y.1 z.1)
      map_smul' := fun c y => Subtype.ext (mul_smul_comm c a y.1) }
  have hL_pow : ∀ (n : ℕ) (y : nuOff p), ((L ^ n) y : U A) = a ^ n * y.1 := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [pow_succ, pow_succ, Module.End.mul_apply, mul_assoc, ih (L y)]
      rfl
  have hL_eval : ∀ (Q : Polynomial ℝ) (y : nuOff p),
      ((Polynomial.aeval L Q) y : U A) = Polynomial.aeval a Q * y.1 := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ ih₁ ih₂ =>
      intro y
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, add_mul, ih₁, ih₂]
    | monomial n r =>
      intro y
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        smul_mul_assoc, one_mul]
      rw [Submodule.coe_smul_of_tower, hL_pow]
  obtain ⟨P, hP_monic, hP_zero⟩ := (Module.End.isIntegral (R := ℝ) (M := nuOff p)).isIntegral L
  have hP_aeval : Polynomial.aeval L P = 0 := hP_zero
  have hPx : Polynomial.aeval a P * x = 0 := by
    have h1 := congrArg Subtype.val (congrArg (fun f : Module.End ℝ (nuOff p) => f ⟨x, hx⟩) hP_aeval)
    rw [hL_eval P ⟨x, hx⟩] at h1
    simpa using h1
  have hP_cfc : cfc P.eval a = Polynomial.aeval a P := cfc_polynomial P a
  have hPaP : cfc (fun z : ℝ => P.eval z * z * P.eval z) a = 0 := by
    have h0 : (cfc P.eval a * x) * star (cfc P.eval a * x) = 0 := by
      rw [hP_cfc, hPx, zero_mul]
    have hstar : star (cfc P.eval a) = cfc P.eval a := IsSelfAdjoint.cfc.star_eq
    have h1 : cfc P.eval a * a * cfc P.eval a = 0 := by
      simpa [a, star_mul, hstar, mul_assoc] using h0
    have hcontP : ContinuousOn P.eval (spectrum ℝ a) := P.continuous.continuousOn
    have hcontId : ContinuousOn (id : ℝ → ℝ) (spectrum ℝ a) := continuous_id.continuousOn
    have hcont1 : ContinuousOn (fun z : ℝ => P.eval z * z) (spectrum ℝ a) := hcontP.mul hcontId
    calc cfc (fun z : ℝ => P.eval z * z * P.eval z) a
        = cfc (fun z : ℝ => P.eval z * id z) a * cfc P.eval a := cfc_mul _ _ a hcont1 hcontP
      _ = cfc P.eval a * cfc id a * cfc P.eval a := by rw [cfc_mul P.eval id a hcontP hcontId]
      _ = cfc P.eval a * a * cfc P.eval a := by rw [cfc_id ℝ a ha_sa]
      _ = 0 := h1
  have hspec_fin : (spectrum ℝ a).Finite := by
    have hsub : spectrum ℝ a ⊆ insert 0 (P.roots.toFinset : Set ℝ) := by
      intro t ht
      have hev := eqOn_of_cfc_eq_cfc (hPaP.trans (cfc_zero ℝ a).symm)
        ((P.continuous.continuousOn.mul continuous_id.continuousOn).mul P.continuous.continuousOn)
        continuousOn_const ha_sa ht
      simp only [Pi.zero_apply, mul_eq_zero] at hev
      rcases hev with (hPt | ht0) | hPt
      · exact Or.inr (by simp [Polynomial.mem_roots hP_monic.ne_zero, hPt])
      · exact Or.inl ht0
      · exact Or.inr (by simp [Polynomial.mem_roots hP_monic.ne_zero, hPt])
    exact (Finset.finite_toSet P.roots.toFinset).insert 0 |>.subset hsub
  obtain ⟨t, ht, tn⟩ : ∃ t ∈ spectrum ℝ a, t ≠ 0 := by
    by_contra! H
    exact ha_ne (CFC.eq_zero_of_spectrum_subset_zero (R := ℝ) a H)
  have cf (f : ℝ → ℝ) := hspec_fin.continuousOn f
  let f : ℝ → ℝ := fun z => if z = t then 1 else 0
  let g : ℝ → ℝ := fun z => if z = t then t⁻¹ else 0
  let q := cfc f a
  have hq_proj : IsStarProjection q := by
    refine ⟨?_, IsSelfAdjoint.cfc⟩
    show cfc f a * cfc f a = cfc f a
    rw [← cfc_mul f f a (cf _) (cf _)]
    exact cfc_congr fun z _ => by simp [f]
  have hq_ne : q ≠ 0 := fun h => by
    simpa [f] using eqOn_of_cfc_eq_cfc (h.trans (cfc_zero ℝ a).symm) (cf _) (cf _) ha_sa ht
  have hq_left : q = a * cfc g a := by
    calc cfc f a
        = cfc (fun z => id z * g z) a :=
          cfc_congr fun z _ => by
            by_cases hz : z = t
            · simp [f, g, hz, mul_inv_cancel₀ tn]
            · simp [f, g, hz]
      _ = cfc id a * cfc g a := cfc_mul id g a (cf _) (cf _)
      _ = a * cfc g a := by rw [cfc_id ℝ a ha_sa]
  have hq_right : q = cfc g a * a := by
    calc cfc f a
        = cfc (fun z => g z * id z) a :=
          cfc_congr fun z _ => by
            by_cases hz : z = t
            · simp [f, g, hz, inv_mul_cancel₀ tn]
            · simp [f, g, hz]
      _ = cfc g a * cfc id a := cfc_mul g id a (cf _) (cf _)
      _ = cfc g a * a := by rw [cfc_id ℝ a ha_sa]
  refine ⟨q, (mem_nuK_iff hnu).mpr ⟨?_, hq_proj, hq_ne⟩, ?_, ?_⟩
  · rw [hq_left, Unitization.fst_mul, ha_fst, zero_mul]
  · rw [hq_right, mul_assoc, hap, mul_zero]
  · rw [hq_left, ← mul_assoc, hpa, zero_mul]

lemma nuK_add_mem (hnu : ¬ HasUnit A) {p q : U A} (hp : p ∈ nuK A) (hq : q ∈ nuK A)
    (hpq : p * q = 0) (hqp : q * p = 0) : p + q ∈ nuK A := by
  have hp' := (mem_nuK_iff hnu).mp hp
  have hq' := (mem_nuK_iff hnu).mp hq
  refine (mem_nuK_iff hnu).mpr ⟨by simp [hp'.1, hq'.1], ⟨?_, hp'.2.1.isSelfAdjoint.add hq'.2.1.isSelfAdjoint⟩, ?_⟩
  · show (p + q) * (p + q) = p + q
    rw [add_mul, mul_add, mul_add, hp'.2.1.isIdempotentElem, hq'.2.1.isIdempotentElem, hpq, hqp]
    simp
  · intro h
    have := congrArg (· * p) h
    simp only [add_mul, hp'.2.1.isIdempotentElem.eq, hqp, add_zero, zero_mul] at this
    exact hp'.2.2 this

lemma nuOff_eq_bot (hnu : ¬ HasUnit A) (hk : IsCompact (nuK A)) (hc : IsConnected (nuK A))
    {p₁ : U A} (hp₁ : p₁ ∈ nuK A) : nuOff p₁ = ⊥ := by
  have hfin1C : FiniteDimensional ℂ (nuOff p₁) := nuOff_finite hnu hk hp₁
  have hfin1R : FiniteDimensional ℝ (nuOff p₁) := FiniteDimensional.complexToReal (nuOff p₁)
  have hfinC : ∀ {p : U A}, p ∈ nuK A → FiniteDimensional ℝ (corner (1 - p) p) := by
    intro p hp
    have : FiniteDimensional ℂ (nuOff p) := nuOff_finite hnu hk hp
    have : FiniteDimensional ℝ (nuOff p) := FiniteDimensional.complexToReal (nuOff p)
    exact (nuOffEquivCorner p).finiteDimensional
  set D := Module.finrank ℝ (corner (1 - p₁) p₁)
  have hD_eq : ∀ {p : U A}, p ∈ nuK A → Module.finrank ℝ (corner (1 - p) p) = D := fun hp =>
    corner_finrank_eq_of_conj (nu_similar hc hp hp₁ hnu)
  by_contra hne_bot
  have hD_pos : 0 < D := by
    have hpos : 0 < Module.finrank ℝ (nuOff p₁) := by
      rw [Module.finrank_pos_iff]
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      exact ⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩
    rwa [(nuOffEquivCorner p₁).finrank_eq] at hpos
  obtain ⟨x₁, hx₁, hx₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨p₂, hp₂, h21, h12⟩ := exists_orth_of_nuOff_ne_zero hnu hk hp₁ hx₁ hx₁0
  have hp12 : p₁ + p₂ ∈ nuK A := nuK_add_mem hnu hp₁ hp₂ h12 h21
  have hne_bot12 : nuOff (p₁ + p₂) ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank ℝ (corner (1 - (p₁ + p₂)) (p₁ + p₂)) = 0 := by
      rw [← (nuOffEquivCorner (p₁ + p₂)).finrank_eq, hbot]
      exact finrank_bot ℝ (U A)
    rw [hD_eq hp12] at h0
    omega
  obtain ⟨x₂, hx₂, hx₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot12
  obtain ⟨p₃, hp₃, h3_12, h12_3⟩ := exists_orth_of_nuOff_ne_zero hnu hk hp12 hx₂ hx₂0
  have hp₁' := (mem_nuK_iff hnu).mp hp₁
  have hp₂' := (mem_nuK_iff hnu).mp hp₂
  have hp₃' := (mem_nuK_iff hnu).mp hp₃
  have e1 : p₁ * p₁ = p₁ := hp₁'.2.1.isIdempotentElem
  have e2 : p₂ * p₂ = p₂ := hp₂'.2.1.isIdempotentElem
  have e3 : p₃ * p₃ = p₃ := hp₃'.2.1.isIdempotentElem
  have h31 : p₃ * p₁ = 0 := by
    calc p₃ * p₁ = p₃ * (p₁ + p₂) * p₁ := by rw [mul_add, add_mul, mul_assoc, e1, mul_assoc, h21, mul_zero, add_zero]
      _ = 0 := by rw [h3_12, zero_mul]
  have h32 : p₃ * p₂ = 0 := by
    calc p₃ * p₂ = p₃ * (p₁ + p₂) * p₂ := by rw [mul_add, add_mul, mul_assoc, h12, mul_zero, zero_add, mul_assoc, e2]
      _ = 0 := by rw [h3_12, zero_mul]
  have h13 : p₁ * p₃ = 0 := by
    simpa [hp₁'.2.1.isSelfAdjoint.star_eq, hp₃'.2.1.isSelfAdjoint.star_eq] using congrArg star h31
  have h23 : p₂ * p₃ = 0 := by
    simpa [hp₂'.2.1.isSelfAdjoint.star_eq, hp₃'.2.1.isSelfAdjoint.star_eq] using congrArg star h32
  have hp13 : p₁ + p₃ ∈ nuK A := nuK_add_mem hnu hp₁ hp₃ h13 h31
  have hp23 : p₂ + p₃ ∈ nuK A := nuK_add_mem hnu hp₂ hp₃ h23 h32
  have hp123 : p₁ + p₂ + p₃ ∈ nuK A := nuK_add_mem hnu hp12 hp₃ h12_3 h3_12
  let s : U A := 1 - (p₁ + p₂ + p₃)
  have hs_id : s * s = s := ((mem_nuK_iff hnu).mp hp123).2.1.one_sub.isIdempotentElem
  have hs1 : s * p₁ = 0 := by simp [s, sub_mul, add_mul, e1, h21, h31]
  have h1s : p₁ * s = 0 := by simp [s, mul_sub, mul_add, e1, h12, h13]
  have hs2 : s * p₂ = 0 := by simp [s, sub_mul, add_mul, e2, h12, h32]
  have h2s : p₂ * s = 0 := by simp [s, mul_sub, mul_add, e2, h21, h23]
  have hs3 : s * p₃ = 0 := by simp [s, sub_mul, add_mul, e3, h13, h23]
  have h3s : p₃ * s = 0 := by simp [s, mul_sub, mul_add, e3, h31, h32]
  have h1p1 : 1 - p₁ = p₂ + p₃ + s := by simp [s]; abel
  have h1p2 : 1 - p₂ = p₁ + p₃ + s := by simp [s]; abel
  have h1p3 : 1 - p₃ = p₁ + p₂ + s := by simp [s]; abel
  have h1p12 : 1 - (p₁ + p₂) = p₃ + s := by simp [s]; abel
  have h1p13 : 1 - (p₁ + p₃) = p₂ + s := by simp [s]; abel
  have h1p23 : 1 - (p₂ + p₃) = p₁ + s := by simp [s]; abel
  have h1p123 : 1 - (p₁ + p₂ + p₃) = s := rfl
  have : FiniteDimensional ℝ (corner (1 - p₁) p₁) := hfinC hp₁
  have : FiniteDimensional ℝ (corner (1 - p₂) p₂) := hfinC hp₂
  have : FiniteDimensional ℝ (corner (1 - p₃) p₃) := hfinC hp₃
  have : FiniteDimensional ℝ (corner (1 - (p₁ + p₂)) (p₁ + p₂)) := hfinC hp12
  have : FiniteDimensional ℝ (corner (1 - (p₁ + p₃)) (p₁ + p₃)) := hfinC hp13
  have : FiniteDimensional ℝ (corner (1 - (p₂ + p₃)) (p₂ + p₃)) := hfinC hp23
  have : FiniteDimensional ℝ (corner (1 - (p₁ + p₂ + p₃)) (p₁ + p₂ + p₃)) := hfinC hp123
  have eq1 : D = Module.finrank ℝ (corner p₂ p₁) + Module.finrank ℝ (corner p₃ p₁) +
      Module.finrank ℝ (corner s p₁) := by
    have hD1 := (hD_eq hp₁).symm
    rw [h1p1] at hD1
    have : FiniteDimensional ℝ (corner (p₂ + p₃ + s) p₁) := by rwa [← h1p1]
    have h23_id : (p₂ + p₃) * (p₂ + p₃) = p₂ + p₃ := by simp [add_mul, mul_add, e2, e3, h23, h32]
    have h23s : (p₂ + p₃) * s = 0 := by simp [add_mul, h2s, h3s]
    have hs23 : s * (p₂ + p₃) = 0 := by simp [mul_add, hs2, hs3]
    rw [corner_add_left_finrank h23_id hs_id h23s hs23] at hD1
    have ⟨_, _⟩ := corner_add_left_finite (r := p₁) h23_id hs_id h23s hs23
    rw [corner_add_left_finrank e2 e3 h23 h32] at hD1
    exact hD1
  have eq2 : D = Module.finrank ℝ (corner p₁ p₂) + Module.finrank ℝ (corner p₃ p₂) +
      Module.finrank ℝ (corner s p₂) := by
    have hD2 := (hD_eq hp₂).symm
    rw [h1p2] at hD2
    have : FiniteDimensional ℝ (corner (p₁ + p₃ + s) p₂) := by rwa [← h1p2]
    have h13_id : (p₁ + p₃) * (p₁ + p₃) = p₁ + p₃ := by simp [add_mul, mul_add, e1, e3, h13, h31]
    have h13s : (p₁ + p₃) * s = 0 := by simp [add_mul, h1s, h3s]
    have hs13 : s * (p₁ + p₃) = 0 := by simp [mul_add, hs1, hs3]
    rw [corner_add_left_finrank h13_id hs_id h13s hs13] at hD2
    have ⟨_, _⟩ := corner_add_left_finite (r := p₂) h13_id hs_id h13s hs13
    rw [corner_add_left_finrank e1 e3 h13 h31] at hD2
    exact hD2
  have eq3 : D = Module.finrank ℝ (corner p₁ p₃) + Module.finrank ℝ (corner p₂ p₃) +
      Module.finrank ℝ (corner s p₃) := by
    have hD3 := (hD_eq hp₃).symm
    rw [h1p3] at hD3
    have : FiniteDimensional ℝ (corner (p₁ + p₂ + s) p₃) := by rwa [← h1p3]
    have h12_id : (p₁ + p₂) * (p₁ + p₂) = p₁ + p₂ := by simp [add_mul, mul_add, e1, e2, h12, h21]
    have h12s : (p₁ + p₂) * s = 0 := by simp [add_mul, h1s, h2s]
    have hs12 : s * (p₁ + p₂) = 0 := by simp [mul_add, hs1, hs2]
    rw [corner_add_left_finrank h12_id hs_id h12s hs12] at hD3
    have ⟨_, _⟩ := corner_add_left_finite (r := p₃) h12_id hs_id h12s hs12
    rw [corner_add_left_finrank e1 e2 h12 h21] at hD3
    exact hD3
  have eq12 : D = Module.finrank ℝ (corner p₃ p₁) + Module.finrank ℝ (corner p₃ p₂) +
      (Module.finrank ℝ (corner s p₁) + Module.finrank ℝ (corner s p₂)) := by
    have hD12 := (hD_eq hp12).symm
    rw [h1p12] at hD12
    have : FiniteDimensional ℝ (corner (p₃ + s) (p₁ + p₂)) := by rwa [← h1p12]
    rw [corner_add_left_finrank e3 hs_id h3s hs3] at hD12
    have ⟨_, _⟩ := corner_add_left_finite (r := p₁ + p₂) e3 hs_id h3s hs3
    rw [corner_add_right_finrank e1 e2 h12 h21, corner_add_right_finrank e1 e2 h12 h21] at hD12
    omega
  have eq13 : D = Module.finrank ℝ (corner p₂ p₁) + Module.finrank ℝ (corner p₂ p₃) +
      (Module.finrank ℝ (corner s p₁) + Module.finrank ℝ (corner s p₃)) := by
    have hD13 := (hD_eq hp13).symm
    rw [h1p13] at hD13
    have : FiniteDimensional ℝ (corner (p₂ + s) (p₁ + p₃)) := by rwa [← h1p13]
    rw [corner_add_left_finrank e2 hs_id h2s hs2] at hD13
    have ⟨_, _⟩ := corner_add_left_finite (r := p₁ + p₃) e2 hs_id h2s hs2
    rw [corner_add_right_finrank e1 e3 h13 h31, corner_add_right_finrank e1 e3 h13 h31] at hD13
    omega
  have eq23 : D = Module.finrank ℝ (corner p₁ p₂) + Module.finrank ℝ (corner p₁ p₃) +
      (Module.finrank ℝ (corner s p₂) + Module.finrank ℝ (corner s p₃)) := by
    have hD23 := (hD_eq hp23).symm
    rw [h1p23] at hD23
    have : FiniteDimensional ℝ (corner (p₁ + s) (p₂ + p₃)) := by rwa [← h1p23]
    rw [corner_add_left_finrank e1 hs_id h1s hs1] at hD23
    have ⟨_, _⟩ := corner_add_left_finite (r := p₂ + p₃) e1 hs_id h1s hs1
    rw [corner_add_right_finrank e2 e3 h23 h32, corner_add_right_finrank e2 e3 h23 h32] at hD23
    omega
  have eq123 : D = Module.finrank ℝ (corner s p₁) + Module.finrank ℝ (corner s p₂) +
      Module.finrank ℝ (corner s p₃) := by
    have hD123 := (hD_eq hp123).symm
    rw [h1p123] at hD123
    have : FiniteDimensional ℝ (corner s (p₁ + p₂ + p₃)) := by rwa [← h1p123]
    have h12_id : (p₁ + p₂) * (p₁ + p₂) = p₁ + p₂ := by simp [add_mul, mul_add, e1, e2, h12, h21]
    rw [corner_add_right_finrank h12_id e3 h12_3 h3_12] at hD123
    have ⟨_, _⟩ := corner_add_right_finite (q := s) h12_id e3 h12_3 h3_12
    rw [corner_add_right_finrank e1 e2 h12 h21] at hD123
    exact hD123
  have sym12 : Module.finrank ℝ (corner p₁ p₂) = Module.finrank ℝ (corner p₂ p₁) :=
    corner_star_finrank hp₁'.2.1.isSelfAdjoint hp₂'.2.1.isSelfAdjoint
  have sym13 : Module.finrank ℝ (corner p₁ p₃) = Module.finrank ℝ (corner p₃ p₁) :=
    corner_star_finrank hp₁'.2.1.isSelfAdjoint hp₃'.2.1.isSelfAdjoint
  have sym23 : Module.finrank ℝ (corner p₂ p₃) = Module.finrank ℝ (corner p₃ p₂) :=
    corner_star_finrank hp₂'.2.1.isSelfAdjoint hp₃'.2.1.isSelfAdjoint
  omega

lemma nonunital_unique_central (hnu : ¬ HasUnit A)
    (hne : (NontrivialProjections A).Nonempty)
    (hk : IsCompact (NontrivialProjections A))
    (hc : IsConnected (NontrivialProjections A)) :
    ∃ p ∈ NontrivialProjections A, NontrivialProjections A = {p} ∧ ∀ a : A, p * a = a * p := by
  have hkK : IsCompact (nuK A) := hk.image Unitization.isometry_inr.continuous
  have hcK : IsConnected (nuK A) := hc.image _ Unitization.isometry_inr.continuous.continuousOn
  obtain ⟨p, hp⟩ := hne
  have hpK : (p : U A) ∈ nuK A := ⟨p, hp, rfl⟩
  have hbot : nuOff (p : U A) = ⊥ := nuOff_eq_bot hnu hkK hcK hpK
  have pp : (p : U A) * (p : U A) = (p : U A) :=
    (Unitization.isStarProjection_inr_iff.mpr hp.1).isIdempotentElem
  have hmul : ∀ a : A, a * p = p * a * p := by
    intro a
    have hmem : (1 - (p : U A)) * (a : U A) * (p : U A) ∈ nuOff (p : U A) := by
      refine ⟨by simp [Unitization.fst_mul], by simp [mul_assoc, pp], ?_⟩
      simp [← mul_assoc, mul_sub, pp]
    rw [hbot, Submodule.mem_bot] at hmem
    have h2 : (a : U A) * (p : U A) = (p : U A) * (a : U A) * (p : U A) := by
      rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at hmem
      exact hmem
    exact Unitization.inr_injective (by simpa only [← Unitization.inr_mul] using h2)
  have hcomm : ∀ a : A, p * a = a * p := by
    intro a
    have h1 := hmul (star a)
    have h2 := congrArg star h1
    simp only [star_mul, hp.1.isSelfAdjoint.star_eq, star_star, mul_assoc] at h2
    rw [← mul_assoc] at h2
    exact h2.trans (hmul a).symm
  have hcommU : ∀ u : U A, u * (p : U A) = (p : U A) * u := by
    intro u
    rw [← Unitization.inl_fst_add_inr_snd_eq u]
    simp only [add_mul, mul_add]
    congr 1
    · rw [Unitization.inl_mul_inr, Unitization.inr_mul_inl]
    · rw [← Unitization.inr_mul, ← Unitization.inr_mul, hcomm u.snd]
  refine ⟨p, hp, ?_, hcomm⟩
  ext q
  simp only [mem_singleton_iff]
  constructor
  · intro hq
    obtain ⟨u, hu⟩ := nu_similar hcK hpK ⟨q, hq, rfl⟩ hnu
    have h1 : (p : U A) * (u : U A) = (q : U A) * (u : U A) := by
      rw [← hcommU u, hu.eq]
    have h2 : (p : U A) = (q : U A) := u.isUnit.mul_left_inj.mp h1
    exact (Unitization.inr_injective h2).symm
  · rintro rfl
    exact hp

end NonUnitalCase

/-! Part 5: Combining all parts -/

lemma classification (A : Type u) [NonUnitalCStarAlgebra A]
    (hne : (NontrivialProjections A).Nonempty)
    (hk : IsCompact (NontrivialProjections A))
    (hc : IsConnected (NontrivialProjections A)) :
    Nonempty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) ∨
      (¬ HasUnit A ∧ ∃ p ∈ NontrivialProjections A,
        NontrivialProjections A = {p} ∧ ∀ a : A, p * a = a * p) := by
  by_cases hu : HasUnit A
  · exact Or.inl (iso_M2_of_hasUnit hu hne hk hc)
  · exact Or.inr ⟨hu, nonunital_unique_central hu hne hk hc⟩

lemma trivial_center_iso_M2 (A : Type u) [NonUnitalCStarAlgebra A]
    (hzc : HasTrivialCenter A)
    (hne : (NontrivialProjections A).Nonempty)
    (hk : IsCompact (NontrivialProjections A))
    (hc : IsConnected (NontrivialProjections A)) :
    Nonempty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := by
  rcases classification A hne hk hc with h | ⟨_, p, hp, -, hcomm⟩
  · exact h
  · obtain ⟨c, hc⟩ := hzc p hcomm
    have hcp : c • p = p := by
      have := hc p
      rw [hp.1.isIdempotentElem.eq] at this
      exact this.symm
    have hc1 : c = 1 := by
      have hsub : (c - 1) • p = 0 := by rw [sub_smul, one_smul, hcp, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | hp0
      · exact sub_eq_zero.mp h0
      · exact absurd hp0 hp.2.1
    subst hc1
    exfalso
    exact hp.2.2 fun a => ⟨by simpa using hc a, by rw [← hcomm a]; simpa using hc a⟩

lemma simple_iso_M2 (A : Type u) [NonUnitalCStarAlgebra A]
    (hsimp : IsSimpleCStarAlgebra A)
    (hne : (NontrivialProjections A).Nonempty)
    (hk : IsCompact (NontrivialProjections A))
    (hc : IsConnected (NontrivialProjections A)) :
    Nonempty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := by
  rcases classification A hne hk hc with h | ⟨_, p, hp, -, hcomm⟩
  · exact h
  · exfalso
    let I : Set A := {a | p * a = a}
    have hI : IsClosedTwoSidedIdeal I := by
      refine ⟨isClosed_eq (continuous_const_mul p) continuous_id, mul_zero p, ?_, ?_, ?_⟩
      · intro x hx y hy
        show p * (x + y) = x + y
        rw [mul_add, hx, hy]
      · intro c x hx
        show p * (c • x) = c • x
        rw [mul_smul_comm, hx]
      · intro a x hx
        refine ⟨?_, ?_⟩
        · show p * (a * x) = a * x
          rw [← mul_assoc, hcomm a, mul_assoc, hx]
        · show p * (x * a) = x * a
          rw [← mul_assoc, hx]
    rcases hsimp.2 I hI with h0 | huniv
    · have hpI : p ∈ I := hp.1.isIdempotentElem
      rw [h0, mem_singleton_iff] at hpI
      exact hp.2.1 hpI
    · refine hp.2.2 fun a => ?_
      have ha : a ∈ I := huniv.symm ▸ mem_univ a
      exact ⟨ha, by rw [← hcomm a]; exact ha⟩

end OMA.P_mo_378422_c3

open OMA.P_mo_378422_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_378422_c3.main :=
  ⟨exists_nonunital_example,
   fun A _ hne hk hc => classification A hne hk hc,
   fun _ _ hne hk hc => unital_iso_M2 hne hk hc,
   fun A _ hzc hne hk hc => trivial_center_iso_M2 A hzc hne hk hc,
   fun A _ hsimp hne hk hc => simple_iso_M2 A hsimp hne hk hc⟩
