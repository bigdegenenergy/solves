import OMAStatements.S_mo_327844_c3

/-!
Proof of `OMA.S_mo_327844_c3.main`.

The groupoid equivalence `SingleObj G ≌ Closure.{u}` adapts the functorial argument from
`mo-327844-c2` to an arbitrary universe `u` via `ULift.{u} (AlgebraicClosure ℚ)`.
The classifying-space and `K(G, 1)` properties are proved by showing that the Milnor join
`EClosure.{u}` is contractible (via the two-stage coordinate-shifting homotopy) and that
the quotient map `EClosure.{u} → space.{u}` is a `G`-quotient covering map, then applying
covering-space monodromy and homotopy/map lifting.
-/

open CategoryTheory OMA.S_mo_327844_c3
open scoped Topology unitInterval

namespace OMA.P_mo_327844_c3

universe u

noncomputable section

-- Section 1: Base algebraic closure in universe `u` and groupoid equivalence `SingleObj G ≌ Closure.{u}`

private def uliftAlgEquiv :
    letI : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
    ULift.{u} (AlgebraicClosure ℚ) ≃ₐ[ℚ] AlgebraicClosure ℚ :=
  letI : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
  { toFun := ULift.down
    invFun := ULift.up
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }

private def base : Closure.{u} :=
  letI : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
  have : IsAlgClosed (ULift.{u} (AlgebraicClosure ℚ)) := by
    apply IsAlgClosed.of_exists_root
    intro p hmon hirr
    have hdeg0 : p.degree ≠ 0 := by
      intro h0
      have hpC := Polynomial.eq_C_of_degree_eq_zero h0
      have hnat : p.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      have hc : p.coeff 0 = 1 := by
        have := hmon.leadingCoeff
        rwa [Polynomial.leadingCoeff, hnat] at this
      rw [hc, map_one] at hpC
      exact hirr.ne_one hpC
    let f : ULift.{u} (AlgebraicClosure ℚ) →+* AlgebraicClosure ℚ := uliftAlgEquiv.{u}.toRingHom
    have hdeg' : (p.map f).degree ≠ 0 := by
      rwa [Polynomial.degree_map_eq_of_injective uliftAlgEquiv.{u}.injective]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map f) hdeg'
    refine ⟨uliftAlgEquiv.{u}.symm r, ?_⟩
    apply uliftAlgEquiv.{u}.injective
    rw [map_zero]
    have hev := Polynomial.eval_map_apply (f := f) (x := uliftAlgEquiv.{u}.symm r) (p := p)
    have hfr : f (uliftAlgEquiv.{u}.symm r) = r := uliftAlgEquiv.{u}.apply_symm_apply r
    rw [hfr, hr] at hev
    exact hev.symm
  have : Algebra.IsAlgebraic ℚ (ULift.{u} (AlgebraicClosure ℚ)) := by
    constructor
    intro x
    have hx : IsAlgebraic ℚ x.down := Algebra.IsAlgebraic.isAlgebraic x.down
    obtain ⟨p, hp0, hpx⟩ := hx
    refine ⟨p, hp0, ?_⟩
    have hmap := Polynomial.aeval_algHom_apply uliftAlgEquiv.{u}.symm.toAlgHom x.down p
    rw [hpx, map_zero] at hmap
    exact hmap
  have : IsAlgClosure ℚ (ULift.{u} (AlgebraicClosure ℚ)) :=
    IsAlgClosure.mk inferInstance inferInstance
  { carrier := ULift.{u} (AlgebraicClosure ℚ) }

private def baseEquiv :
    letI : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
    base.{u}.carrier ≃ₐ[ℚ] AlgebraicClosure ℚ :=
  letI : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
  IsAlgClosure.equiv ℚ base.{u}.carrier (AlgebraicClosure ℚ)

private def inclusion : SingleObj G ⥤ Closure.{u} where
  obj _ := base.{u}
  map g := (baseEquiv.{u}.trans g).trans baseEquiv.{u}.symm
  map_id _ := AlgEquiv.ext fun a => by
    change baseEquiv.{u}.symm ((1 : G) (baseEquiv.{u} a)) = a
    simp
  map_comp {X Y Z} f g := AlgEquiv.ext fun a => by
    let f' : G := f
    let g' : G := g
    change baseEquiv.{u}.symm ((g' * f') (baseEquiv.{u} a)) =
      baseEquiv.{u}.symm (g' (baseEquiv.{u} (baseEquiv.{u}.symm (f' (baseEquiv.{u} a)))))
    simp

private theorem classify : Nonempty (SingleObj G ≌ Closure.{u}) := by
  let _ : inclusion.{u}.Full :=
    ⟨fun {X Y} f =>
      let f' : base.{u}.carrier ≃ₐ[ℚ] base.{u}.carrier := f
      ⟨(baseEquiv.{u}.symm.trans f').trans baseEquiv.{u},
        AlgEquiv.ext fun a => by
          let a' : base.{u}.carrier := a
          change baseEquiv.{u}.symm (baseEquiv.{u} (f' (baseEquiv.{u}.symm (baseEquiv.{u} a')))) =
            f' a'
          rw [baseEquiv.{u}.symm_apply_apply, baseEquiv.{u}.symm_apply_apply]⟩⟩
  let _ : inclusion.{u}.Faithful := ⟨fun {X Y f g} h => AlgEquiv.ext fun a => by
    have ha := congrArg (fun e : base.{u}.carrier ≃ₐ[ℚ] base.{u}.carrier =>
      baseEquiv.{u} (e (baseEquiv.{u}.symm a))) h
    simpa [inclusion] using ha⟩
  let _ : inclusion.{u}.EssSurj := by
    constructor
    intro L
    let f := IsAlgClosure.equiv ℚ base.{u}.carrier L.carrier
    exact ⟨SingleObj.star G, ⟨⟨f, f.symm, AlgEquiv.self_trans_symm f,
      AlgEquiv.symm_trans_self f⟩⟩⟩
  let _ : inclusion.{u}.IsEquivalence := {}
  exact ⟨inclusion.{u}.asEquivalence⟩

-- Section 2: Canonical basepoint `point : Closure.{u} → space.{u}`

private theorem smul_vertex (g : G) (x : FramedClosure.{u}) :
    g • vertex x = vertex (g • x) := by
  apply Subtype.ext
  funext n y
  change (vertex x).1 n (g⁻¹ • y) = (vertex (g • x)).1 n y
  dsimp only [vertex]
  have hiff : (n = 0 ∧ g⁻¹ • y = x) ↔ (n = 0 ∧ y = g • x) := by
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨h1, by rw [← h2, smul_inv_smul]⟩
    · exact ⟨h1, by rw [h2, inv_smul_smul]⟩
  by_cases h : n = 0 ∧ y = g • x
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

private theorem mk_vertex_eq_point (x : FramedClosure.{u}) :
    Quotient.mk (MulAction.orbitRel G EClosure.{u}) (vertex x) = point x.closure := by
  let _ : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
  let e₀ : x.closure.carrier ≃ₐ[ℚ] AlgebraicClosure ℚ :=
    IsAlgClosure.equiv ℚ x.closure.carrier (AlgebraicClosure ℚ)
  let g : G := x.equiv.symm.trans e₀
  have hgx : g • x = ⟨x.closure, e₀⟩ := by
    cases x with
    | mk L e =>
      exact congrArg (FramedClosure.mk L) (by ext a; simp [g])
  apply Quotient.sound
  refine ⟨g⁻¹, ?_⟩
  change g⁻¹ • vertex ⟨x.closure, e₀⟩ = vertex x
  rw [smul_vertex, ← hgx, inv_smul_smul]

private theorem point_injective : Function.Injective point.{u} := by
  intro L₁ L₂ h
  let _ : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
  let x₁ : FramedClosure.{u} := ⟨L₁, IsAlgClosure.equiv ℚ L₁.carrier (AlgebraicClosure ℚ)⟩
  let x₂ : FramedClosure.{u} := ⟨L₂, IsAlgClosure.equiv ℚ L₂.carrier (AlgebraicClosure ℚ)⟩
  obtain ⟨g, hg⟩ := Quotient.exact h
  change g • vertex x₂ = vertex x₁ at hg
  rw [smul_vertex] at hg
  have hval := congrArg (fun f : EClosure.{u} => f.1 0 x₁) hg.symm
  dsimp only [vertex] at hval
  rw [if_pos ⟨rfl, rfl⟩] at hval
  split_ifs at hval with hx
  · exact congrArg FramedClosure.closure hx.2
  · exact absurd hval (by norm_num)

-- Section 3: Quotient covering map `EClosure.{u} → space.{u}`

private abbrev proj : EClosure.{u} → space.{u} :=
  Quotient.mk (MulAction.orbitRel G EClosure.{u})

private theorem continuous_eval_coord (m : ℕ) (x : FramedClosure.{u}) :
    Continuous (fun f : EClosure.{u} => f.1 m x) := by
  have h1 : Continuous (fun g : ℕ → FramedClosure.{u} → ℝ => g m) := continuous_apply m
  have h2 : Continuous (fun h : FramedClosure.{u} → ℝ => h x) := continuous_apply x
  exact (h2.comp h1).comp continuous_subtype_val

private theorem exists_pos (f : EClosure.{u}) : ∃ n x, 0 < f.1 n x := by
  by_contra h
  push Not at h
  have hzero : ∀ p : ℕ × FramedClosure.{u}, f.1 p.1 p.2 = 0 := fun p =>
    le_antisymm (h p.1 p.2) (f.2.2.1 p.1 p.2)
  have hsum : ∑' p : ℕ × FramedClosure.{u}, f.1 p.1 p.2 = 0 := by
    simp [hzero]
  rw [f.2.2.2.1] at hsum
  exact one_ne_zero hsum

private theorem framed_smul_cancel (g : G) (x : FramedClosure.{u}) (h : g • x = x) : g = 1 := by
  cases x with
  | mk L e =>
    change FramedClosure.mk L (e.trans g) = FramedClosure.mk L e at h
    injection h with _ he
    ext a
    have ha := congrArg (fun φ => φ (e.symm a)) he
    simpa using ha

private theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap proj.{u} G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul g := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun n => continuous_pi fun x => ?_
    exact continuous_eval_coord n (g⁻¹ • x)
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint f := by
    obtain ⟨n₀, x₀, hpos⟩ := exists_pos f
    refine ⟨{ f' : EClosure.{u} | 0 < f'.1 n₀ x₀ }, ?_, ?_⟩
    · refine IsOpen.mem_nhds ?_ hpos
      exact isOpen_lt continuous_const (continuous_eval_coord n₀ x₀)
    · rintro g ⟨_, ⟨f₁, hf₁U, rfl⟩, hf₂U⟩
      have h1 : 0 < f₁.1 n₀ x₀ := hf₁U
      have h2 : 0 < f₁.1 n₀ (g⁻¹ • x₀) := hf₂U
      have heq : g⁻¹ • x₀ = x₀ := f₁.2.2.2.2 n₀ (g⁻¹ • x₀) x₀ h2 h1
      have hinv : g⁻¹ = 1 := framed_smul_cancel g⁻¹ x₀ heq
      exact inv_eq_one.mp hinv

-- Section 4: Contractibility of `EClosure.{u}` via Milnor coordinate shifting

private def ι (k i : ℕ) : ℕ :=
  if i < k then i else 2 * i - k + 1

private theorem ι_injective (k : ℕ) : Function.Injective (ι k) := by
  intro i j hij
  dsimp only [ι] at hij
  split_ifs at hij <;> omega

private def shiftFn (k : ℕ) (f : ℕ → FramedClosure.{u} → ℝ)
    (m : ℕ) (x : FramedClosure.{u}) : ℝ :=
  if m < k then f m x
  else if (m + k) % 2 = 1 then f ((m + k - 1) / 2) x
  else 0

private theorem shiftFn_ι (k : ℕ) (f : ℕ → FramedClosure.{u} → ℝ)
    (i : ℕ) (x : FramedClosure.{u}) :
    shiftFn k f (ι k i) x = f i x := by
  by_cases hi : i < k
  · simp [ι, shiftFn, hi]
  · have hm : ¬ (2 * i - k + 1 < k) := by omega
    have hpar : (2 * i - k + 1 + k) % 2 = 1 := by omega
    simp [ι, shiftFn, hi, hm, hpar]
    congr 1
    omega

private theorem shiftFn_eq_of_lt (k : ℕ) (f : ℕ → FramedClosure.{u} → ℝ)
    (m : ℕ) (x : FramedClosure.{u}) (hm : m < k) :
    shiftFn k f m x = f m x := by
  simp [shiftFn, hm]

private theorem shiftFn_disjoint_succ (k : ℕ) (f : ℕ → FramedClosure.{u} → ℝ)
    (m : ℕ) (hm : k ≤ m) :
    (∀ x, shiftFn k f m x = 0) ∨ (∀ x, shiftFn (k + 1) f m x = 0) := by
  by_cases hpar : (m + k) % 2 = 1
  · right
    intro x
    have h1 : ¬ m < k + 1 := by omega
    have h2 : ¬ (m + (k + 1)) % 2 = 1 := by omega
    simp [shiftFn, h1, h2]
  · left
    intro x
    have h1 : ¬ m < k := by omega
    simp [shiftFn, h1, hpar]

private theorem shiftFn_support_finite (k : ℕ) (f : EClosure.{u}) :
    (Function.support (Function.uncurry (shiftFn k f.1))).Finite := by
  refine (f.2.1.image (fun p : ℕ × FramedClosure.{u} => (ι k p.1, p.2))).subset ?_
  rintro ⟨m, x⟩ hmx
  simp only [Function.mem_support, Function.uncurry, ne_eq] at hmx
  by_cases h1 : m < k
  · refine ⟨(m, x), ?_, by simp [ι, h1]⟩
    simpa [Function.mem_support, Function.uncurry, shiftFn, h1] using hmx
  · by_cases h2 : (m + k) % 2 = 1
    · refine ⟨((m + k - 1) / 2, x), ?_, ?_⟩
      · simpa [Function.mem_support, Function.uncurry, shiftFn, h1, h2] using hmx
      · ext
        · dsimp only [ι]
          split_ifs <;> omega
        · rfl
    · exfalso
      exact hmx (by simp [shiftFn, h1, h2])

private theorem shiftFn_nonneg (k : ℕ) (f : EClosure.{u}) (m : ℕ) (x : FramedClosure.{u}) :
    0 ≤ shiftFn k f.1 m x := by
  dsimp only [shiftFn]
  split_ifs
  · exact f.2.2.1 _ _
  · exact f.2.2.1 _ _
  · exact le_rfl

private theorem shiftFn_tsum (k : ℕ) (f : EClosure.{u}) :
    ∑' p : ℕ × FramedClosure.{u}, shiftFn k f.1 p.1 p.2 = 1 := by
  have hinj : Function.Injective (fun p : ℕ × FramedClosure.{u} => (ι k p.1, p.2)) := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (ι_injective k h1) h2
  have htsum : ∑' p : ℕ × FramedClosure.{u}, shiftFn k f.1 p.1 p.2 =
      ∑' p : ℕ × FramedClosure.{u}, f.1 p.1 p.2 := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun p => (ι k p.1.1, p.1.2)) ?_ ?_ ?_
    · rintro ⟨p₁, _⟩ ⟨p₂, _⟩ h
      exact Subtype.ext (hinj h)
    · rintro ⟨m, x⟩ hmx
      simp only [Function.mem_support, ne_eq] at hmx
      by_cases h1 : m < k
      · refine ⟨⟨(m, x), ?_⟩, by simp [ι, h1]⟩
        simpa [Function.mem_support, shiftFn, h1] using hmx
      · by_cases h2 : (m + k) % 2 = 1
        · refine ⟨⟨((m + k - 1) / 2, x), ?_⟩, ?_⟩
          · simpa [Function.mem_support, shiftFn, h1, h2] using hmx
          · ext
            · dsimp only [ι]
              split_ifs <;> omega
            · rfl
        · exfalso
          exact hmx (by simp [shiftFn, h1, h2])
    · rintro ⟨⟨i, x⟩, _⟩
      exact shiftFn_ι k f.1 i x
  exact htsum.trans f.2.2.2.1

private theorem shiftFn_unique (k : ℕ) (f : EClosure.{u}) (m : ℕ)
    (x y : FramedClosure.{u}) (hx : 0 < shiftFn k f.1 m x) (hy : 0 < shiftFn k f.1 m y) :
    x = y := by
  dsimp only [shiftFn] at hx hy
  split_ifs at hx hy
  · exact f.2.2.2.2 m x y hx hy
  · exact f.2.2.2.2 ((m + k - 1) / 2) x y hx hy
  · exact absurd hx (lt_irrefl 0)

private def shiftMap (k : ℕ) (f : EClosure.{u}) : EClosure.{u} :=
  ⟨shiftFn k f.1, shiftFn_support_finite k f, shiftFn_nonneg k f,
    shiftFn_tsum k f, shiftFn_unique k f⟩

private theorem continuous_shiftFn_coord (k m : ℕ) (x : FramedClosure.{u}) :
    Continuous (fun f : EClosure.{u} => shiftFn k f.1 m x) := by
  dsimp only [shiftFn]
  split_ifs
  · exact continuous_eval_coord m x
  · exact continuous_eval_coord ((m + k - 1) / 2) x
  · exact continuous_const

private theorem continuous_shiftMap (k : ℕ) : Continuous (shiftMap.{u} k) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi fun m => continuous_pi fun x => continuous_shiftFn_coord k m x

private def tPt (k : ℕ) : ℝ :=
  1 - 1 / ((k : ℝ) + 1)

private theorem tPt_zero : tPt 0 = 0 := by
  norm_num [tPt]

private theorem tPt_lt_succ (k : ℕ) : tPt k < tPt (k + 1) := by
  dsimp only [tPt]
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (k : ℝ) + 1 < ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hdiv : 1 / (((k + 1 : ℕ) : ℝ) + 1) < 1 / ((k : ℝ) + 1) :=
    one_div_lt_one_div_of_lt h1 h2
  linarith

private theorem tPt_lt_one (k : ℕ) : tPt k < 1 := by
  dsimp only [tPt]
  have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  linarith

private theorem tPt_mono {k l : ℕ} (h : k ≤ l) : tPt k ≤ tPt l := by
  dsimp only [tPt]
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  have hdiv : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le h1 h2
  linarith

private def segParam (k : ℕ) (t : ℝ) : ℝ :=
  (t - tPt k) / (tPt (k + 1) - tPt k)

private theorem segParam_left (k : ℕ) : segParam k (tPt k) = 0 := by
  simp [segParam]

private theorem segParam_right (k : ℕ) : segParam k (tPt (k + 1)) = 1 := by
  dsimp only [segParam]
  exact div_self (sub_ne_zero.mpr (ne_of_gt (tPt_lt_succ k)))

private theorem segParam_mem_Icc {k : ℕ} {t : ℝ} (h1 : tPt k ≤ t) (h2 : t ≤ tPt (k + 1)) :
    0 ≤ segParam k t ∧ segParam k t ≤ 1 := by
  have hden : 0 < tPt (k + 1) - tPt k := sub_pos.mpr (tPt_lt_succ k)
  constructor
  · exact div_nonneg (sub_nonneg.mpr h1) hden.le
  · exact (div_le_one hden).mpr (sub_le_sub_right h2 _)

private def segIndex (t : ℝ) : ℕ :=
  Nat.floor (t / (1 - t))

private theorem tPt_segIndex_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    tPt (segIndex t) ≤ t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hfl : (segIndex t : ℝ) ≤ t / (1 - t) :=
    Nat.floor_le (div_nonneg ht0 h1t.le)
  have hmul : (segIndex t : ℝ) * (1 - t) ≤ t := (le_div_iff₀ h1t).mp hfl
  have hpos : (0 : ℝ) < (segIndex t : ℝ) + 1 := by positivity
  dsimp only [tPt]
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
  nlinarith

private theorem lt_tPt_segIndex_succ {t : ℝ} (ht1 : t < 1) :
    t < tPt (segIndex t + 1) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hfl : t / (1 - t) < (segIndex t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmul : t < ((segIndex t : ℝ) + 1) * (1 - t) := (div_lt_iff₀ h1t).mp hfl
  have hpos : (0 : ℝ) < ((segIndex t + 1 : ℕ) : ℝ) + 1 := by positivity
  dsimp only [tPt]
  rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hpos]
  push_cast
  nlinarith

private theorem segIndex_eq_of_mem {k : ℕ} {t : ℝ}
    (h1 : tPt k ≤ t) (h2 : t < tPt (k + 1)) : segIndex t = k := by
  have ht1 : t < 1 := lt_trans h2 (tPt_lt_one (k + 1))
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  dsimp only [segIndex]
  rw [Nat.floor_eq_iff (div_nonneg (le_trans (tPt_zero ▸ tPt_mono (Nat.zero_le k)) h1) h1t.le)]
  dsimp only [tPt] at h1 h2
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
  constructor
  · rw [le_div_iff₀ h1t]
    have h1' : 1 / ((k : ℝ) + 1) ≥ 1 - t := by linarith
    have h1'' : 1 ≥ (1 - t) * ((k : ℝ) + 1) := (le_div_iff₀ hk1).mp h1'
    nlinarith
  · rw [div_lt_iff₀ h1t]
    have h2' : 1 / (((k + 1 : ℕ) : ℝ) + 1) < 1 - t := by linarith
    have h2'' : 1 < (1 - t) * (((k + 1 : ℕ) : ℝ) + 1) := (div_lt_iff₀ hk2).mp h2'
    push_cast at h2''
    nlinarith

private def pieceFn (k : ℕ) (t : ℝ) (f : ℕ → FramedClosure.{u} → ℝ)
    (m : ℕ) (x : FramedClosure.{u}) : ℝ :=
  (1 - segParam k t) * shiftFn k f m x + segParam k t * shiftFn (k + 1) f m x

private def H1Fn (t : I) (f : EClosure.{u}) (m : ℕ) (x : FramedClosure.{u}) : ℝ :=
  if (t : ℝ) < 1 then pieceFn (segIndex (t : ℝ)) (t : ℝ) f.1 m x else f.1 m x

private theorem H1Fn_eq_pieceFn {k : ℕ} {t : I}
    (h1 : tPt k ≤ (t : ℝ)) (h2 : (t : ℝ) ≤ tPt (k + 1)) (f : EClosure.{u})
    (m : ℕ) (x : FramedClosure.{u}) :
    H1Fn t f m x = pieceFn k (t : ℝ) f.1 m x := by
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_lt h2 (tPt_lt_one (k + 1))
  dsimp only [H1Fn]
  rw [if_pos ht1]
  rcases lt_or_eq_of_le h2 with hlt | heq
  · rw [segIndex_eq_of_mem h1 hlt]
  · rw [heq, segIndex_eq_of_mem le_rfl (tPt_lt_succ (k + 1))]
    simp [pieceFn, segParam_left, segParam_right]

private theorem H1Fn_eq_self_of_ge {t : I} {f : EClosure.{u}} {m : ℕ} {x : FramedClosure.{u}}
    (hm : tPt (m + 1) ≤ (t : ℝ)) :
    H1Fn t f m x = f.1 m x := by
  dsimp only [H1Fn]
  split_ifs with ht1
  · have hk : m + 1 ≤ segIndex (t : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hle : segIndex (t : ℝ) + 1 ≤ m + 1 := hlt
      have h1 : (t : ℝ) < tPt (segIndex (t : ℝ) + 1) := lt_tPt_segIndex_succ ht1
      have h2 : tPt (segIndex (t : ℝ) + 1) ≤ tPt (m + 1) := tPt_mono hle
      linarith
    dsimp only [pieceFn]
    rw [shiftFn_eq_of_lt _ _ _ _ (by omega), shiftFn_eq_of_lt _ _ _ _ (by omega)]
    ring
  · rfl

private theorem H1Fn_mem (t : I) (f : EClosure.{u}) :
    (Function.support (Function.uncurry (H1Fn t f))).Finite ∧
    (∀ m x, 0 ≤ H1Fn t f m x) ∧
    (∑' p : ℕ × FramedClosure.{u}, H1Fn t f p.1 p.2 = 1) ∧
    (∀ m x y, 0 < H1Fn t f m x → 0 < H1Fn t f m y → x = y) := by
  by_cases ht1 : (t : ℝ) < 1
  · set k := segIndex (t : ℝ)
    set s := segParam k (t : ℝ)
    have hEq : H1Fn t f = pieceFn k (t : ℝ) f.1 := by
      funext m x
      simp [H1Fn, ht1, k]
    rw [hEq]
    have hs : 0 ≤ s ∧ s ≤ 1 :=
      segParam_mem_Icc (tPt_segIndex_le t.2.1 ht1) (le_of_lt (lt_tPt_segIndex_succ ht1))
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ((shiftFn_support_finite k f).union (shiftFn_support_finite (k + 1) f)).subset ?_
      rintro ⟨m, x⟩ hmx
      simp only [Function.mem_support, Function.uncurry, pieceFn, ne_eq, Set.mem_union] at hmx ⊢
      by_contra hboth
      push Not at hboth
      exact hmx (by rw [hboth.1, hboth.2]; ring)
    · intro m x
      dsimp only [pieceFn]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (shiftFn_nonneg k f m x))
        (mul_nonneg hs.1 (shiftFn_nonneg (k + 1) f m x))
    · have hsum1 : Summable (fun p : ℕ × FramedClosure.{u} => (1 - s) * shiftFn k f.1 p.1 p.2) :=
        (summable_of_hasFiniteSupport (shiftFn_support_finite k f)).mul_left (1 - s)
      have hsum2 : Summable (fun p : ℕ × FramedClosure.{u} => s * shiftFn (k + 1) f.1 p.1 p.2) :=
        (summable_of_hasFiniteSupport (shiftFn_support_finite (k + 1) f)).mul_left s
      dsimp only [pieceFn]
      rw [Summable.tsum_add hsum1 hsum2, tsum_mul_left, tsum_mul_left,
        shiftFn_tsum k f, shiftFn_tsum (k + 1) f]
      ring
    · intro m x y hx hy
      dsimp only [pieceFn] at hx hy
      by_cases hmk : m < k
      · rw [shiftFn_eq_of_lt k f.1 m x hmk, shiftFn_eq_of_lt (k + 1) f.1 m x (by omega)] at hx
        rw [shiftFn_eq_of_lt k f.1 m y hmk, shiftFn_eq_of_lt (k + 1) f.1 m y (by omega)] at hy
        have hx' : 0 < f.1 m x := by linarith
        have hy' : 0 < f.1 m y := by linarith
        exact f.2.2.2.2 m x y hx' hy'
      · rcases shiftFn_disjoint_succ k f.1 m (Nat.le_of_not_lt hmk) with h0 | h0
        · rw [h0 x, mul_zero, zero_add] at hx
          rw [h0 y, mul_zero, zero_add] at hy
          have hx' : 0 < shiftFn (k + 1) f.1 m x := pos_of_mul_pos_right hx hs.1
          have hy' : 0 < shiftFn (k + 1) f.1 m y := pos_of_mul_pos_right hy hs.1
          exact shiftFn_unique (k + 1) f m x y hx' hy'
        · rw [h0 x, mul_zero, add_zero] at hx
          rw [h0 y, mul_zero, add_zero] at hy
          have hx' : 0 < shiftFn k f.1 m x := pos_of_mul_pos_right hx (sub_nonneg.mpr hs.2)
          have hy' : 0 < shiftFn k f.1 m y := pos_of_mul_pos_right hy (sub_nonneg.mpr hs.2)
          exact shiftFn_unique k f m x y hx' hy'
  · have hEq : H1Fn t f = f.1 := by
      funext m x
      simp [H1Fn, ht1]
    rw [hEq]
    exact f.2

private theorem continuous_H1Fn_coord (m : ℕ) (x : FramedClosure.{u}) :
    Continuous (fun p : I × EClosure.{u} => H1Fn p.1 p.2 m x) := by
  suffices h : ∀ d : ℕ, d ≤ m + 1 →
      ∃ g : I × EClosure.{u} → ℝ, Continuous g ∧
        ∀ p : I × EClosure.{u}, tPt (m + 1 - d) ≤ (p.1 : ℝ) → g p = H1Fn p.1 p.2 m x by
    obtain ⟨g, hg, heq⟩ := h (m + 1) le_rfl
    have heq' : (fun p : I × EClosure.{u} => H1Fn p.1 p.2 m x) = g := by
      funext p
      rw [heq p]
      simp [tPt_zero, p.1.2.1]
    rw [heq']
    exact hg
  intro d hd
  induction d with
  | zero =>
    refine ⟨fun p => p.2.1 m x,
      (continuous_eval_coord m x).comp continuous_snd,
      fun p hp => (H1Fn_eq_self_of_ge hp).symm⟩
  | succ d ih =>
    obtain ⟨g, hg, hgeq⟩ := ih (Nat.le_of_succ_le hd)
    set k := m + 1 - (d + 1)
    have hk : m + 1 - d = k + 1 := by omega
    rw [hk] at hgeq
    let pieceC : I × EClosure.{u} → ℝ := fun p => pieceFn k (p.1 : ℝ) p.2.1 m x
    have hpieceC : Continuous pieceC := by
      have hseg : Continuous (fun p : I × EClosure.{u} => segParam k (p.1 : ℝ)) :=
        ((continuous_subtype_val.comp continuous_fst).sub continuous_const).div_const _
      exact ((continuous_const.sub hseg).mul
          ((continuous_shiftFn_coord k m x).comp continuous_snd)).add
        (hseg.mul ((continuous_shiftFn_coord (k + 1) m x).comp continuous_snd))
    refine ⟨fun p => if (p.1 : ℝ) ≤ tPt (k + 1) then pieceC p else g p, ?_, ?_⟩
    · refine Continuous.if_le hpieceC hg (continuous_subtype_val.comp continuous_fst)
        continuous_const ?_
      intro p hp
      have hlt : tPt k ≤ (p.1 : ℝ) := hp.symm ▸ le_of_lt (tPt_lt_succ k)
      rw [hgeq p (le_of_eq hp.symm), H1Fn_eq_pieceFn hlt (le_of_eq hp) p.2 m x]
    · intro p hp
      dsimp only
      split_ifs with hle
      · exact (H1Fn_eq_pieceFn hp hle p.2 m x).symm
      · exact hgeq p (le_of_not_ge hle)

private def H1 : ContinuousMap.Homotopy
    (⟨shiftMap.{u} 0, continuous_shiftMap 0⟩ : C(EClosure.{u}, EClosure.{u}))
    (ContinuousMap.id EClosure.{u}) where
  toFun p := ⟨H1Fn p.1 p.2, H1Fn_mem p.1 p.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun m => continuous_pi fun x => continuous_H1Fn_coord m x
  map_zero_left f := by
    apply Subtype.ext
    funext m x
    change H1Fn 0 f m x = shiftFn 0 f.1 m x
    have h1 : tPt 0 ≤ ((0 : I) : ℝ) := by
      change tPt 0 ≤ (0 : ℝ)
      rw [tPt_zero]
    have h2 : ((0 : I) : ℝ) ≤ tPt 1 := by
      change (0 : ℝ) ≤ tPt 1
      linarith [tPt_zero, tPt_lt_succ 0]
    rw [H1Fn_eq_pieceFn (k := 0) h1 h2 f m x]
    change pieceFn 0 (0 : ℝ) f.1 m x = shiftFn 0 f.1 m x
    dsimp only [pieceFn, segParam]
    rw [tPt_zero]
    simp
  map_one_left f := by
    apply Subtype.ext
    funext m x
    change H1Fn 1 f m x = f.1 m x
    simp [H1Fn]

private def baseFramed : FramedClosure.{u} :=
  ⟨base.{u}, baseEquiv.{u}⟩

private def e0 : EClosure.{u} :=
  vertex baseFramed.{u}

private theorem H2_mem (t : I) (f : EClosure.{u}) :
    let fn : ℕ → FramedClosure.{u} → ℝ :=
      fun m x => (1 - (t : ℝ)) * e0.{u}.1 m x + (t : ℝ) * shiftFn 0 f.1 m x
    (Function.support (Function.uncurry fn)).Finite ∧
    (∀ m x, 0 ≤ fn m x) ∧
    (∑' p : ℕ × FramedClosure.{u}, fn p.1 p.2 = 1) ∧
    (∀ m x y, 0 < fn m x → 0 < fn m y → x = y) := by
  intro fn
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (e0.{u}.2.1.union (shiftFn_support_finite 0 f)).subset ?_
    rintro ⟨m, x⟩ hmx
    simp only [Function.mem_support, Function.uncurry, fn, ne_eq, Set.mem_union] at hmx ⊢
    by_contra hboth
    push Not at hboth
    exact hmx (by rw [hboth.1, hboth.2]; ring)
  · intro m x
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (e0.{u}.2.2.1 m x))
      (mul_nonneg t.2.1 (shiftFn_nonneg 0 f m x))
  · have hsum1 : Summable (fun p : ℕ × FramedClosure.{u} => (1 - (t : ℝ)) * e0.{u}.1 p.1 p.2) :=
      (summable_of_hasFiniteSupport e0.{u}.2.1).mul_left _
    have hsum2 : Summable (fun p : ℕ × FramedClosure.{u} => (t : ℝ) * shiftFn 0 f.1 p.1 p.2) :=
      (summable_of_hasFiniteSupport (shiftFn_support_finite 0 f)).mul_left _
    dsimp only [fn]
    rw [Summable.tsum_add hsum1 hsum2, tsum_mul_left, tsum_mul_left,
      e0.{u}.2.2.2.1, shiftFn_tsum 0 f]
    ring
  · intro m x y hx hy
    dsimp only [fn] at hx hy
    by_cases hm : m = 0
    · subst hm
      have h0x : shiftFn 0 f.1 0 x = 0 := by simp [shiftFn]
      have h0y : shiftFn 0 f.1 0 y = 0 := by simp [shiftFn]
      rw [h0x, mul_zero, add_zero] at hx
      rw [h0y, mul_zero, add_zero] at hy
      exact e0.{u}.2.2.2.2 0 x y (pos_of_mul_pos_right hx (sub_nonneg.mpr t.2.2))
        (pos_of_mul_pos_right hy (sub_nonneg.mpr t.2.2))
    · have h0x : e0.{u}.1 m x = 0 := by simp [e0, vertex, hm]
      have h0y : e0.{u}.1 m y = 0 := by simp [e0, vertex, hm]
      rw [h0x, mul_zero, zero_add] at hx
      rw [h0y, mul_zero, zero_add] at hy
      exact shiftFn_unique 0 f m x y (pos_of_mul_pos_right hx t.2.1)
        (pos_of_mul_pos_right hy t.2.1)

private def H2 : ContinuousMap.Homotopy
    (ContinuousMap.const EClosure.{u} e0.{u})
    (⟨shiftMap.{u} 0, continuous_shiftMap 0⟩ : C(EClosure.{u}, EClosure.{u})) where
  toFun p := ⟨fun m x => (1 - (p.1 : ℝ)) * e0.{u}.1 m x + (p.1 : ℝ) * shiftFn 0 p.2.1 m x,
    H2_mem p.1 p.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun m => continuous_pi fun x => ?_
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_shiftFn_coord 0 m x).comp continuous_snd))
  map_zero_left f := by
    apply Subtype.ext
    funext m x
    simp
  map_one_left f := by
    apply Subtype.ext
    funext m x
    simp [shiftMap]

private theorem contractible_EClosure : ContractibleSpace EClosure.{u} := by
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨e0.{u}, (ContinuousMap.Homotopic.trans ⟨H2.{u}⟩ ⟨H1.{u}⟩).symm⟩

-- Section 5: Path-connectedness, π₁ ≃* G, and trivial higher homotopy groups πₙ (n ≥ 2)

private theorem pathConnected_space : PathConnectedSpace space.{u} := by
  have : ContractibleSpace EClosure.{u} := contractible_EClosure.{u}
  have : PathConnectedSpace EClosure.{u} := inferInstance
  refine ⟨⟨proj e0.{u}⟩, fun x y => ?_⟩
  obtain ⟨ex, rfl⟩ := Quotient.exists_rep x
  obtain ⟨ey, rfl⟩ := Quotient.exists_rep y
  exact (PathConnectedSpace.joined ex ey).map isQuotientCoveringMap_proj.{u}.continuous

private def mulOppositeEquiv (H : Type*) [Group H] : Hᵐᵒᵖ ≃* H where
  toFun g := g.unop⁻¹
  invFun g := MulOpposite.op g⁻¹
  left_inv g := by simp
  right_inv g := by simp
  map_mul' a b := by simp

private theorem pi1_equiv_G (x : space.{u}) : Nonempty (π_ 1 space.{u} x ≃* G) := by
  have : ContractibleSpace EClosure.{u} := contractible_EClosure.{u}
  have : SimplyConnectedSpace EClosure.{u} := inferInstance
  obtain ⟨e, he⟩ := Quotient.exists_rep x
  let hp := isQuotientCoveringMap_proj.{u}
  exact ⟨(HomotopyGroup.pi1MulEquivFundamentalGroup.trans
    (hp.fundamentalGroupEquiv ⟨e, he⟩)).trans (mulOppositeEquiv G)⟩

private theorem locallyPathConnected_cube (n : ℕ) : LocallyPathConnectedSpace (I^(Fin n)) := by
  let S : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hconv : Convex ℝ S := convex_pi fun _ _ => convex_Icc (0 : ℝ) 1
  have : LocallyPathConnectedSpace S := hconv.locallyPathConnectedSpace
  let e : S ≃ₜ I^(Fin n) :=
    { toFun := fun f i => ⟨f.1 i, f.2 i (Set.mem_univ i)⟩
      invFun := fun f => ⟨fun i => (f i : ℝ), fun i _ => (f i).2⟩
      left_inv := fun f => by ext i; rfl
      right_inv := fun f => by ext i; rfl
      continuous_toFun := continuous_pi fun i =>
        Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)) _ }
  exact e.symm.isOpenEmbedding.locallyPathConnectedSpace

private theorem contractible_cube (n : ℕ) : ContractibleSpace (I^(Fin n)) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨fun _ => 0, ⟨{
    toFun := fun p i =>
      ⟨(1 - (p.1 : ℝ)) * (p.2 i : ℝ),
        mul_nonneg (sub_nonneg.mpr p.1.2.2) (p.2 i).2.1,
        mul_le_one₀ (sub_le_self 1 p.1.2.1) (p.2 i).2.1 (p.2 i).2.2⟩
    continuous_toFun := continuous_pi fun i =>
      Continuous.subtype_mk
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))) _
    map_zero_left := fun y => by ext i; simp
    map_one_left := fun y => by ext i; simp }⟩⟩

private theorem cube_boundary_isPreconnected {n : ℕ} (hn : 2 ≤ n) :
    _root_.IsPreconnected (Cube.boundary (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let z0 : I^(Fin n) := fun _ => 0
  have hz0 : z0 ∈ Cube.boundary (Fin n) := ⟨⟨0, by omega⟩, Or.inl rfl⟩
  have hseg : ∀ (a b : I^(Fin n)) (i : Fin n),
      (a i = 0 ∧ b i = 0 ∨ a i = 1 ∧ b i = 1) →
      JoinedIn (Cube.boundary (Fin n)) a b := by
    intro a b i hi
    refine ⟨{
      toFun := fun t j =>
        ⟨(1 - (t : ℝ)) * (a j : ℝ) + (t : ℝ) * (b j : ℝ),
          add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (a j).2.1)
            (mul_nonneg t.2.1 (b j).2.1),
          by nlinarith [t.2.1, t.2.2, (a j).2.2, (b j).2.2]⟩
      continuous_toFun := continuous_pi fun j =>
        Continuous.subtype_mk
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)) _
      source' := by ext j; simp
      target' := by ext j; simp }, ?_⟩
    intro t
    refine ⟨i, ?_⟩
    rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      ext
      simp [ha, hb]
    · right
      ext
      simp [ha, hb]
  have hpath : IsPathConnected (Cube.boundary (Fin n)) := by
    refine ⟨z0, hz0, ?_⟩
    intro y hy
    obtain ⟨i, hi | hi⟩ := hy
    · exact (hseg y z0 i (Or.inl ⟨hi, rfl⟩)).symm
    · have hex : ∃ j : Fin n, j ≠ i := by
        by_cases h0 : (⟨0, by omega⟩ : Fin n) = i
        · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
          rw [← h0] at h
          have hv := congrArg Fin.val h
          simp at hv
        · exact ⟨⟨0, by omega⟩, h0⟩
      obtain ⟨j, hji⟩ := hex
      let c : I^(Fin n) := Function.update z0 i 1
      have hci : c i = 1 := Function.update_self i 1 z0
      have hcj : c j = 0 := Function.update_of_ne hji 1 z0
      exact (hseg z0 c j (Or.inl ⟨rfl, hcj⟩)).trans (hseg c y i (Or.inr ⟨hci, hi⟩))
  exact hpath.isConnected.isPreconnected

private theorem higher_pi_subsingleton (n : ℕ) (hn : 2 ≤ n) (x : space.{u}) :
    Subsingleton (π_ n space.{u} x) := by
  have : ContractibleSpace EClosure.{u} := contractible_EClosure.{u}
  have : ContractibleSpace (I^(Fin n)) := contractible_cube n
  have : SimplyConnectedSpace (I^(Fin n)) := inferInstance
  have : LocallyPathConnectedSpace (I^(Fin n)) := locallyPathConnected_cube n
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e, he⟩ := Quotient.exists_rep x
  let hp := isQuotientCoveringMap_proj.{u}
  let cov := hp.isCoveringMap
  obtain ⟨eBase, ⟨K⟩⟩ := id_nullhomotopic EClosure.{u}
  refine ⟨fun a b => ?_⟩
  suffices hconst : ∀ q : π_ n space.{u} x, q = ⟦GenLoop.const⟧ by
    rw [hconst a, hconst b]
  intro q
  refine Quotient.inductionOn q fun f => ?_
  apply Quotient.sound
  let z0 : I^(Fin n) := fun _ => 0
  have hz0 : z0 ∈ Cube.boundary (Fin n) := ⟨⟨0, by omega⟩, Or.inl rfl⟩
  have hfz0 : proj e = f.1 z0 := he.trans (f.2 z0 hz0).symm
  obtain ⟨fLift, ⟨hfLift0, hfLiftComp⟩, _⟩ :=
    cov.existsUnique_continuousMap_lifts f.1 z0 e hfz0
  have hfLift_bdry : ∀ y ∈ Cube.boundary (Fin n), fLift y = e := by
    have : PreconnectedSpace (Cube.boundary (Fin n)) :=
      isPreconnected_iff_preconnectedSpace.mp (cube_boundary_isPreconnected hn)
    intro y hy
    have hcomp : ∀ u v : Cube.boundary (Fin n), proj (fLift u.1) = proj (fLift v.1) := by
      intro u v
      have hu : proj (fLift u.1) = f.1 u.1 := congrFun hfLiftComp u.1
      have hv : proj (fLift v.1) = f.1 v.1 := congrFun hfLiftComp v.1
      rw [hu, hv, f.2 u.1 u.2, f.2 v.1 v.2]
    have hconst' := cov.const_of_comp (fLift.continuous.comp continuous_subtype_val) hcomp
      ⟨y, hy⟩ ⟨z0, hz0⟩
    exact hconst'.trans hfLift0
  let r : (Fin n → I) → ℝ := fun y =>
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => |2 * (y i : ℝ) - 1|)
  have hr_cont : Continuous r := by
    refine Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => ?_
    exact ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
      continuous_const).abs
  have hr_le_one : ∀ y : Fin n → I, r y ≤ 1 := by
    intro y
    refine Finset.sup'_le _ _ fun i _ => ?_
    rw [abs_le]
    constructor <;> linarith [(y i).2.1, (y i).2.2]
  have hr_eq_one_of_bdry : ∀ y ∈ Cube.boundary (Fin n), r y = 1 := by
    intro y hy
    refine le_antisymm (hr_le_one y) ?_
    obtain ⟨i, hi | hi⟩ := hy
    · refine le_trans ?_ (Finset.le_sup' (fun j : Fin n => |2 * (y j : ℝ) - 1|) (Finset.mem_univ i))
      simp [hi]
    · refine le_trans ?_ (Finset.le_sup' (fun j : Fin n => |2 * (y j : ℝ) - 1|) (Finset.mem_univ i))
      simp [hi]
      norm_num
  let sFun : I × (Fin n → I) → I := fun p =>
    Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ) * (1 - r p.2))
  have hsFun_cont : Continuous sFun :=
    continuous_projIcc.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.sub (hr_cont.comp continuous_snd)))
  let yFun : I × (Fin n → I) → (Fin n → I) := fun p i =>
    Set.projIcc (0 : ℝ) 1 zero_le_one ((1 : ℝ) / 2 + (1 + (p.1 : ℝ)) * ((p.2 i : ℝ) - 1 / 2))
  have hyFun_cont : Continuous yFun :=
    continuous_pi fun i => continuous_projIcc.comp
      (continuous_const.add
        ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).sub
            continuous_const)))
  have hyFun_bdry : ∀ (t : I) (y : Fin n → I), y ∈ Cube.boundary (Fin n) →
      yFun (t, y) ∈ Cube.boundary (Fin n) := by
    rintro t y ⟨i, hi | hi⟩
    · refine ⟨i, Or.inl ?_⟩
      apply Subtype.ext
      dsimp only [yFun]
      rw [Set.coe_projIcc, hi]
      change max (0 : ℝ) (min 1 ((1 : ℝ) / 2 + (1 + (t : ℝ)) * ((0 : ℝ) - 1 / 2))) = 0
      have hle : (1 : ℝ) / 2 + (1 + (t : ℝ)) * ((0 : ℝ) - 1 / 2) ≤ 0 := by linarith [t.2.1]
      exact max_eq_left (le_trans (min_le_right _ _) hle)
    · refine ⟨i, Or.inr ?_⟩
      apply Subtype.ext
      dsimp only [yFun]
      rw [Set.coe_projIcc, hi]
      change max (0 : ℝ) (min 1 ((1 : ℝ) / 2 + (1 + (t : ℝ)) * ((1 : ℝ) - 1 / 2))) = 1
      have hge : (1 : ℝ) ≤ (1 : ℝ) / 2 + (1 + (t : ℝ)) * ((1 : ℝ) - 1 / 2) := by linarith [t.2.1]
      rw [min_eq_left hge]
      norm_num
  let gMid : C(I^(Fin n), EClosure.{u}) :=
    ⟨fun y => K (sFun (1, y), e),
      K.continuous.comp
        ((hsFun_cont.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)⟩
  have h1 : fLift.HomotopicRel gMid (Cube.boundary (Fin n)) := by
    refine ⟨{
      toFun := fun p => K (sFun p, fLift (yFun p))
      continuous_toFun := K.continuous.comp (hsFun_cont.prodMk (fLift.continuous.comp hyFun_cont))
      map_zero_left := fun y => by
        change K (sFun (0, y), fLift (yFun (0, y))) = fLift y
        have hs0 : sFun (0, y) = 0 := by
          apply Subtype.ext
          simp [sFun]
        have hy0 : yFun (0, y) = y := by
          funext i
          change Set.projIcc (0 : ℝ) 1 zero_le_one
            ((1 : ℝ) / 2 + (1 + (0 : ℝ)) * ((y i : ℝ) - 1 / 2)) = y i
          have hval : (1 : ℝ) / 2 + (1 + (0 : ℝ)) * ((y i : ℝ) - 1 / 2) = (y i : ℝ) := by ring
          rw [hval]
          exact Set.projIcc_of_mem zero_le_one (y i).2
        rw [hs0, hy0, K.apply_zero]
        rfl
      map_one_left := fun y => by
        by_cases hr : r y ≤ 1 / 2
        · have hs1 : sFun (1, y) = 1 := by
            apply Subtype.ext
            dsimp only [sFun]
            rw [Set.coe_projIcc]
            change max (0 : ℝ) (min 1 (2 * (1 : ℝ) * (1 - r y))) = 1
            have hge : (1 : ℝ) ≤ 2 * (1 : ℝ) * (1 - r y) := by linarith
            rw [min_eq_left hge]
            norm_num
          change K (sFun (1, y), fLift (yFun (1, y))) = K (sFun (1, y), e)
          rw [hs1, K.apply_one, K.apply_one]
          rfl
        · push Not at hr
          obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun i : Fin n => |2 * (y i : ℝ) - 1|)
          have hyi : 1 / 2 < |2 * (y i : ℝ) - 1| := by
            rw [← hi]
            exact hr
          have hy1 : yFun (1, y) ∈ Cube.boundary (Fin n) := by
            rcases le_or_gt (2 * (y i : ℝ) - 1) 0 with hneg | hpos
            · rw [abs_of_nonpos hneg] at hyi
              refine ⟨i, Or.inl ?_⟩
              apply Subtype.ext
              dsimp only [yFun]
              rw [Set.coe_projIcc]
              change max (0 : ℝ) (min 1 ((1 : ℝ) / 2 + (1 + (1 : ℝ)) * ((y i : ℝ) - 1 / 2))) = 0
              have hle : (1 : ℝ) / 2 + (1 + (1 : ℝ)) * ((y i : ℝ) - 1 / 2) ≤ 0 := by linarith
              exact max_eq_left (le_trans (min_le_right _ _) hle)
            · rw [abs_of_pos hpos] at hyi
              refine ⟨i, Or.inr ?_⟩
              apply Subtype.ext
              dsimp only [yFun]
              rw [Set.coe_projIcc]
              change max (0 : ℝ) (min 1 ((1 : ℝ) / 2 + (1 + (1 : ℝ)) * ((y i : ℝ) - 1 / 2))) = 1
              have hge : (1 : ℝ) ≤ (1 : ℝ) / 2 + (1 + (1 : ℝ)) * ((y i : ℝ) - 1 / 2) := by linarith
              rw [min_eq_left hge]
              norm_num
          change K (sFun (1, y), fLift (yFun (1, y))) = K (sFun (1, y), e)
          rw [hfLift_bdry _ hy1]
      prop' := fun t y hy => by
        change K (sFun (t, y), fLift (yFun (t, y))) = fLift y
        have hs0 : sFun (t, y) = 0 := by
          apply Subtype.ext
          simp [sFun, hr_eq_one_of_bdry y hy]
        rw [hs0, K.apply_zero]
        exact (hfLift_bdry _ (hyFun_bdry t y hy)).trans (hfLift_bdry y hy).symm }⟩
  have h2 : gMid.HomotopicRel (ContinuousMap.const (I^(Fin n)) e) (Cube.boundary (Fin n)) := by
    refine ⟨{
      toFun := fun p =>
        K (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - (p.1 : ℝ)) * (sFun (1, p.2) : ℝ)), e)
      continuous_toFun :=
        K.continuous.comp
          ((continuous_projIcc.comp
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_subtype_val.comp
                (hsFun_cont.comp (continuous_const.prodMk continuous_snd))))).prodMk
            continuous_const)
      map_zero_left := fun y => by
        change K (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - (0 : ℝ)) * (sFun (1, y) : ℝ)), e) =
          K (sFun (1, y), e)
        have hval : Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - (0 : ℝ)) * (sFun (1, y) : ℝ)) =
            sFun (1, y) := by
          rw [sub_zero, one_mul]
          exact Set.projIcc_of_mem zero_le_one (sFun (1, y)).2
        rw [hval]
      map_one_left := fun y => by
        change K (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - (1 : ℝ)) * (sFun (1, y) : ℝ)), e) = e
        have hval : Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - (1 : ℝ)) * (sFun (1, y) : ℝ)) = 0 := by
          apply Subtype.ext
          simp
        rw [hval, K.apply_zero]
        rfl
      prop' := fun t y hy => by
        change K (Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - (t : ℝ)) * (sFun (1, y) : ℝ)), e) =
          K (sFun (1, y), e)
        have hs0 : sFun (1, y) = 0 := by
          apply Subtype.ext
          simp [sFun, hr_eq_one_of_bdry y hy]
        have hval : Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - (t : ℝ)) * (sFun (1, y) : ℝ)) = 0 := by
          apply Subtype.ext
          simp [hs0]
        rw [hval, hs0] }⟩
  have hLift : fLift.HomotopicRel (ContinuousMap.const (I^(Fin n)) e) (Cube.boundary (Fin n)) :=
    h1.trans h2
  have hProj := hLift.comp_continuousMap (⟨proj, hp.continuous⟩ : C(EClosure.{u}, space.{u}))
  have hleft : (⟨proj, hp.continuous⟩ : C(EClosure.{u}, space.{u})).comp fLift = f.1 := by
    ext y
    exact congrFun hfLiftComp y
  have hright : (⟨proj, hp.continuous⟩ : C(EClosure.{u}, space.{u})).comp
      (ContinuousMap.const (I^(Fin n)) e) = ContinuousMap.const (I^(Fin n)) x := by
    ext y
    exact he
  rw [hleft, hright] at hProj
  exact hProj

end

end OMA.P_mo_327844_c3

theorem OMA.solution : type_of% @OMA.S_mo_327844_c3.main :=
  ⟨OMA.P_mo_327844_c3.classify,
   OMA.P_mo_327844_c3.point_injective,
   OMA.P_mo_327844_c3.mk_vertex_eq_point,
   OMA.P_mo_327844_c3.pathConnected_space,
   OMA.P_mo_327844_c3.pi1_equiv_G,
   OMA.P_mo_327844_c3.higher_pi_subsingleton⟩
