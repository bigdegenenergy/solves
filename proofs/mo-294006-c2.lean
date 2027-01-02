import OMAStatements.S_mo_294006_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_294006_c2
open scoped unitInterval

namespace OMA.P_mo_294006_c2

/-- Clamp a real number into the unit interval `I`. -/
noncomputable def clampI (z : ℝ) : I :=
  ⟨max 0 (min 1 z), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma continuous_clampI : Continuous clampI :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma clampI_of_le_zero {z : ℝ} (hz : z ≤ 0) : clampI z = 0 := by
  ext
  simp [clampI, min_eq_right (hz.trans zero_le_one), max_eq_left hz]

lemma clampI_of_one_le {z : ℝ} (hz : 1 ≤ z) : clampI z = 1 := by
  ext
  simp [clampI, min_eq_left hz]

lemma clampI_of_mem {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : clampI z = ⟨z, h0, h1⟩ := by
  ext
  simp [clampI, min_eq_right h1, max_eq_right h0]

lemma clampI_coe (t : I) : clampI (t : ℝ) = t :=
  clampI_of_mem t.2.1 t.2.2

/-- Scale down into the lower part of `I`: `s ↦ min 1 (s * (1 + r))`. -/
noncomputable def scaleLow (r s : I) : I :=
  clampI ((s : ℝ) * (1 + (r : ℝ)))

/-- Scale up into the upper part of `I`: `s ↦ max 0 (s * (1 + r) - r)`. -/
noncomputable def scaleHigh (r s : I) : I :=
  clampI ((s : ℝ) * (1 + (r : ℝ)) - (r : ℝ))

lemma continuous_scaleLow : Continuous (fun p : I × I => scaleLow p.1 p.2) :=
  continuous_clampI.comp ((continuous_subtype_val.comp continuous_snd).mul
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)))

lemma continuous_scaleHigh : Continuous (fun p : I × I => scaleHigh p.1 p.2) :=
  continuous_clampI.comp (((continuous_subtype_val.comp continuous_snd).mul
    (continuous_const.add (continuous_subtype_val.comp continuous_fst))).sub
    (continuous_subtype_val.comp continuous_fst))

lemma scaleLow_zero_left (s : I) : scaleLow 0 s = s := by
  simp [scaleLow, clampI_coe]

lemma scaleLow_one_left (s : I) : scaleLow 1 s = clampI (2 * (s : ℝ)) := by
  simp [scaleLow]
  ring_nf

lemma scaleLow_zero_right (r : I) : scaleLow r 0 = 0 := by
  simp [scaleLow, clampI_of_le_zero]

lemma scaleLow_one_right (r : I) : scaleLow r 1 = 1 := by
  apply clampI_of_one_le
  simp only [Set.Icc.coe_one, one_mul]
  linarith [r.2.1]

lemma scaleHigh_zero_left (s : I) : scaleHigh 0 s = s := by
  simp [scaleHigh, clampI_coe]

lemma scaleHigh_one_left (s : I) : scaleHigh 1 s = clampI (2 * (s : ℝ) - 1) := by
  simp [scaleHigh]
  ring_nf

lemma scaleHigh_zero_right (r : I) : scaleHigh r 0 = 0 := by
  apply clampI_of_le_zero
  simp only [Set.Icc.coe_zero, zero_mul]
  linarith [r.2.1]

lemma scaleHigh_one_right (r : I) : scaleHigh r 1 = 1 := by
  simp [scaleHigh, clampI_of_one_le]

/-- Helper to build a continuous map into `Fiber X x` from a continuous map into `X`
and a jointly continuous map into `M`. -/
noncomputable def mkFiberMap {M : Type} [TopologicalSpace M] {X : Set M} {x : X}
    {A : Type} [TopologicalSpace A]
    (u : C(A, X)) (G : C(A × I, M))
    (h0 : ∀ a, G (a, 0) = (u a).val)
    (h1 : ∀ a, G (a, 1) = x.val) :
    C(A, Fiber X x) where
  toFun a := ⟨(u a, G.curry a), h0 a, h1 a⟩
  continuous_toFun := (u.continuous.prodMk G.curry.continuous).subtype_mk _

@[simp]
lemma mkFiberMap_fst {M : Type} [TopologicalSpace M] {X : Set M} {x : X}
    {A : Type} [TopologicalSpace A]
    (u : C(A, X)) (G : C(A × I, M))
    (h0 : ∀ a, G (a, 0) = (u a).val)
    (h1 : ∀ a, G (a, 1) = x.val) (a : A) :
    (mkFiberMap u G h0 h1 a).1.1 = u a := rfl

@[simp]
lemma mkFiberMap_snd {M : Type} [TopologicalSpace M] {X : Set M} {x : X}
    {A : Type} [TopologicalSpace A]
    (u : C(A, X)) (G : C(A × I, M))
    (h0 : ∀ a, G (a, 0) = (u a).val)
    (h1 : ∀ a, G (a, 1) = x.val) (a : A) (s : I) :
    (mkFiberMap u G h0 h1 a).1.2 s = G (a, s) := rfl

/-- Projection from the homotopy fiber to `X`. -/
def proj (M : Type) [TopologicalSpace M] (X : Set M) (x : X) : C(Fiber X x, X) :=
  ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The composition `inclusion ∘ proj` is nullhomotopic (to `x.val`). -/
def projNullHomotopy (M : Type) [TopologicalSpace M] (X : Set M) (x : X) :
    ((inclusion X).comp (proj M X x)).Homotopy (ContinuousMap.const (Fiber X x) x.val) where
  toFun p := p.2.1.2 p.1
  continuous_toFun :=
    continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)
  map_zero_left z := z.2.1
  map_one_left z := z.2.2

/-- A map homotopic to a constant map induces the trivial homomorphism on fundamental groups. -/
lemma map_eq_one_of_homotopic_const {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(Y, Z)} {y : Y} {z : Z} (h : f.Homotopic (ContinuousMap.const Y z))
    (a : FundamentalGroup Y y) :
    FundamentalGroup.map f y a = 1 := by
  obtain ⟨F⟩ := h
  let η := FundamentalGroupoidFunctor.homotopicMapsNatIso F
  have hnat := η.naturality a
  have hconst : (FundamentalGroupoid.map (ContinuousMap.const Y z)).map a =
      CategoryTheory.CategoryStruct.id _ := by
    rcases Path.Homotopic.Quotient.mk_surjective a with ⟨p, rfl⟩
    rw [FundamentalGroupoid.map_map, ← Path.Homotopic.Quotient.mk_map]
    have hp : p.map (ContinuousMap.const Y z).continuous = Path.refl z := by
      ext t; rfl
    exact congrArg Path.Homotopic.Quotient.mk hp
  change (FundamentalGroupoid.map f).map a = CategoryTheory.CategoryStruct.id _
  rw [hconst, CategoryTheory.Category.comp_id] at hnat
  exact (CategoryTheory.cancel_mono (η.app _)).mp (by simpa using hnat)

/-- Compatibility of `map (inclusion X)` with `mapOfEq f e`. -/
lemma map_inclusion_mapOfEq_eq_one
    {M : Type} [TopologicalSpace M] {X : Set M} {x : X}
    {Y : Type} [TopologicalSpace Y] {y : Y} {f : C(Y, X)} (e : f y = x)
    {m : M} (hnull : ((inclusion X).comp f).Homotopic (ContinuousMap.const Y m))
    (u : FundamentalGroup Y y) :
    FundamentalGroup.map (inclusion X) x (FundamentalGroup.mapOfEq f e u) = 1 := by
  cases e
  have h1 : FundamentalGroup.map (inclusion X) (f y) (FundamentalGroup.mapOfEq f rfl u) =
      FundamentalGroup.map ((inclusion X).comp f) y u := by
    rw [FundamentalGroup.mapOfEq_apply]
    rcases Path.Homotopic.Quotient.mk_surjective u with ⟨p, rfl⟩
    change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk p) f)
        (inclusion X) =
      Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk p) ((inclusion X).comp f)
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map]
    exact congrArg Path.Homotopic.Quotient.mk (by ext t; rfl)
  rw [h1]
  exact map_eq_one_of_homotopic_const hnull u

/-- Every element in the kernel of `inclusion_*` lifts along `proj_*`. -/
lemma exists_lift_of_map_inclusion_eq_one
    {M : Type} [TopologicalSpace M] {X : Set M} {x : X}
    (a : FundamentalGroup X x)
    (ha : FundamentalGroup.map (inclusion X) x a = 1) :
    ∃ α : RelativePiTwo X x, FundamentalGroup.mapOfEq (proj M X x) rfl α = a := by
  rcases Path.Homotopic.Quotient.mk_surjective a with ⟨p, hp⟩
  have hmap : (⟦p.map (inclusion X).continuous⟧ : Path.Homotopic.Quotient x.val x.val) =
      ⟦Path.refl x.val⟧ := by
    have h1 := ha
    rw [← hp] at h1
    change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk p) (inclusion X) =
      Path.Homotopic.Quotient.mk (Path.refl x.val) at h1
    rw [← Path.Homotopic.Quotient.mk_map] at h1
    exact h1
  obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.mp hmap
  let G : C(I × I, M) := ⟨fun q => H (q.2, q.1),
    H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  let f : C(I, Fiber X x) := mkFiberMap p.toContinuousMap G
    (fun t => H.apply_zero t)
    (fun t => H.apply_one t)
  let αp : Path (base X x) (base X x) :=
    { toFun := f
      continuous_toFun := f.continuous
      source' := by
        apply Subtype.ext
        apply Prod.ext
        · exact p.source
        · ext s
          exact (H.prop' s 0 (Or.inl rfl)).trans (by change (p 0).val = x.val; rw [p.source])
      target' := by
        apply Subtype.ext
        apply Prod.ext
        · exact p.target
        · ext s
          exact (H.prop' s 1 (Or.inr rfl)).trans (by change (p 1).val = x.val; rw [p.target]) }
  refine ⟨FundamentalGroup.fromPath ⟦αp⟧, ?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk αp) (proj M X x) = a
  rw [← hp, ← Path.Homotopic.Quotient.mk_map]
  exact congrArg Path.Homotopic.Quotient.mk (by ext t; rfl)

/-- Given a pointed map `f : Y → X` with abelian `π₁(Y)` and `inclusion ∘ f` nullhomotopic,
any two elements in the image of `f_*` admit commuting lifts in `RelativePiTwo X x`. -/
lemma exists_comm_lifts_of_nullhomotopic
    {M : Type} [TopologicalSpace M] {X : Set M} {x : X}
    {Y : Type} [TopologicalSpace Y] {y : Y} {f : C(Y, X)} (e : f y = x)
    (hY : ∀ u v : FundamentalGroup Y y, u * v = v * u)
    {m : M} (hnull : ((inclusion X).comp f).Homotopic (ContinuousMap.const Y m))
    {a b : FundamentalGroup X x}
    (ha : a ∈ (FundamentalGroup.mapOfEq f e).range)
    (hb : b ∈ (FundamentalGroup.mapOfEq f e).range) :
    ∃ α' β' : RelativePiTwo X x,
      α' * β' = β' * α' ∧
      FundamentalGroup.mapOfEq (proj M X x) rfl α' = a ∧
      FundamentalGroup.mapOfEq (proj M X x) rfl β' = b := by
  obtain ⟨H⟩ := hnull
  let G : C(Y × I, M) :=
    ⟨fun q =>
      if (q.2 : ℝ) ≤ 1 / 2 then
        H (clampI (2 * (q.2 : ℝ)), q.1)
      else
        H (clampI (2 - 2 * (q.2 : ℝ)), y),
    by
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
      · exact H.continuous.comp ((continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).prodMk continuous_fst)
      · exact H.continuous.comp ((continuous_clampI.comp (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))).prodMk continuous_const)
      · intro q hq
        have h1 : clampI (2 * (q.2 : ℝ)) = 1 := by
          rw [show (q.2 : ℝ) = 1 / 2 from hq]; norm_num [clampI_of_one_le]
        have h2 : clampI (2 - 2 * (q.2 : ℝ)) = 1 := by
          rw [show (q.2 : ℝ) = 1 / 2 from hq]; norm_num [clampI_of_one_le]
        rw [h1, h2, H.apply_one, H.apply_one]
        rfl⟩
  let ft : C(Y, Fiber X x) := mkFiberMap f G
    (fun w => by
      change (if (0 : ℝ) ≤ 1 / 2 then H (clampI (2 * 0), w) else _) = (f w).val
      simp [clampI_of_le_zero, H.apply_zero]
      rfl)
    (fun w => by
      change (if (1 : ℝ) ≤ 1 / 2 then _ else H (clampI (2 - 2 * 1), y)) = x.val
      norm_num [clampI_of_le_zero, H.apply_zero, e]
      rfl)
  let S : C(I × I, M) :=
    ⟨fun q => H (clampI ((1 - (q.1 : ℝ)) * min (2 * (q.2 : ℝ)) (2 - 2 * (q.2 : ℝ))), y),
    H.continuous.comp (continuous_clampI.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).min
          (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))) |>.prodMk continuous_const)⟩
  let pathSf : C(I, Fiber X x) := mkFiberMap (ContinuousMap.const I x) S
    (fun r => by
      change H (clampI ((1 - (r : ℝ)) * min (2 * 0) (2 - 2 * 0)), y) = x.val
      norm_num [clampI_of_le_zero, H.apply_zero, e]
      rfl)
    (fun r => by
      change H (clampI ((1 - (r : ℝ)) * min (2 * 1) (2 - 2 * 1)), y) = x.val
      norm_num [clampI_of_le_zero, H.apply_zero, e]
      rfl)
  let pathS : Path (ft y) (base X x) :=
    { toFun := pathSf
      continuous_toFun := pathSf.continuous
      source' := by
        apply Subtype.ext
        apply Prod.ext
        · exact e.symm
        · ext s
          change H (clampI ((1 - (0 : ℝ)) * min (2 * (s : ℝ)) (2 - 2 * (s : ℝ))), y) =
            if (s : ℝ) ≤ 1 / 2 then H (clampI (2 * (s : ℝ)), y) else H (clampI (2 - 2 * (s : ℝ)), y)
          split_ifs with hs
          · have hm : min (2 * (s : ℝ)) (2 - 2 * (s : ℝ)) = 2 * (s : ℝ) :=
              min_eq_left (by linarith)
            simp [hm]
          · have hm : min (2 * (s : ℝ)) (2 - 2 * (s : ℝ)) = 2 - 2 * (s : ℝ) :=
              min_eq_right (by linarith)
            simp [hm]
      target' := by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · ext s
          change H (clampI ((1 - (1 : ℝ)) * min (2 * (s : ℝ)) (2 - 2 * (s : ℝ))), y) = x.val
          norm_num [clampI_of_le_zero, H.apply_zero, e]
          rfl }
  let φ : FundamentalGroup Y y →* FundamentalGroup (Fiber X x) (base X x) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath pathS).toMonoidHom.comp (FundamentalGroup.map ft y)
  have hproj_φ : ∀ u : FundamentalGroup Y y,
      FundamentalGroup.mapOfEq (proj M X x) rfl (φ u) = FundamentalGroup.mapOfEq f e u := by
    intro u
    cases e
    rcases Path.Homotopic.Quotient.mk_surjective u with ⟨p, hp⟩
    rw [← hp, FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
    have hsp : pathS.map (proj M X (f y)).continuous = Path.refl (f y) := by
      ext r; rfl
    have hpf : (p.map ft.continuous).map (proj M X (f y)).continuous = p.map f.continuous := by
      ext t; rfl
    change Path.Homotopic.Quotient.map
        (((Path.Homotopic.Quotient.mk pathS).symm).trans
          ((Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk p) ft).trans
            (Path.Homotopic.Quotient.mk pathS))) (proj M X (f y)) =
      Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk p) f
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map]
    have hpath : ((pathS.symm.trans ((p.map ft.continuous).trans pathS)).map (proj M X (f y)).continuous) =
        (Path.refl (f y)).symm.trans ((p.map f.continuous).trans (Path.refl (f y))) := by
      ext t
      change ((pathS.symm.trans ((p.map ft.continuous).trans pathS)) t).1.1.val =
        (((Path.refl (f y)).symm.trans ((p.map f.continuous).trans (Path.refl (f y)))) t).val
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with ht
      · rfl
      · rw [Path.trans_apply, Path.trans_apply]
        split_ifs <;> rfl
    rw [hpath]
    rw [Path.refl_symm]
    exact Path.Homotopic.Quotient.eq.mpr
      ((Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl _))
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  refine ⟨φ u, φ v, ?_, hproj_φ u, hproj_φ v⟩
  rw [← map_mul, ← map_mul, hY u v]

/-- Every element in `ker(proj_*)` can be represented by a loop with constant first coordinate `x`. -/
lemma exists_const_fst_rep
    {M : Type} [TopologicalSpace M] {X : Set M} {x : X}
    (k : RelativePiTwo X x)
    (hk : FundamentalGroup.mapOfEq (proj M X x) rfl k = 1) :
    ∃ Ω : C(I × I, M),
      (∀ s, Ω (0, s) = x.val) ∧
      (∀ s, Ω (1, s) = x.val) ∧
      (∀ t, Ω (t, 0) = x.val) ∧
      (∀ t, Ω (t, 1) = x.val) ∧
      ∃ q : Path (base X x) (base X x),
        (∀ t, (q t).1.1 = x) ∧
        (∀ t s, (q t).1.2 s = Ω (t, s)) ∧
        k = ⟦q⟧ := by
  rcases Path.Homotopic.Quotient.mk_surjective k with ⟨p, hp⟩
  let v : Path x x := p.map (proj M X x).continuous
  have hv : (⟦v⟧ : Path.Homotopic.Quotient x x) = ⟦Path.refl x⟧ := by
    rw [FundamentalGroup.mapOfEq_apply, ← hp] at hk
    change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk p) (proj M X x) =
      Path.Homotopic.Quotient.mk (Path.refl x) at hk
    rw [← Path.Homotopic.Quotient.mk_map] at hk
    exact hk
  obtain ⟨V⟩ := Path.Homotopic.Quotient.eq.mp hv
  let G1 : C((I × I) × I, M) :=
    ⟨fun q => (p q.1.2).1.2 (scaleHigh q.1.1 q.2),
    continuous_eval.comp (((continuous_snd.comp (continuous_subtype_val.comp
      (p.continuous.comp (continuous_snd.comp continuous_fst))))).prodMk
      (continuous_scaleHigh.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))⟩
  let p_fst : C(I, X) :=
    ⟨fun t => (p t).1.1, continuous_fst.comp (continuous_subtype_val.comp p.continuous)⟩
  let p1_G : C(I × I, M) :=
    ⟨fun q => (p q.1).1.2 (clampI (2 * (q.2 : ℝ) - 1)),
    continuous_eval.comp (((continuous_snd.comp (continuous_subtype_val.comp
      (p.continuous.comp continuous_fst)))).prodMk
      (continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))⟩
  let p1 : Path (base X x) (base X x) :=
    { toFun := mkFiberMap p_fst p1_G
        (fun t => by
          change (p t).1.2 (clampI (2 * 0 - 1)) = (p t).1.1.val
          norm_num [clampI_of_le_zero, (p t).2.1])
        (fun t => by
          change (p t).1.2 (clampI (2 * 1 - 1)) = x.val
          norm_num [clampI_of_one_le, (p t).2.2])
      continuous_toFun := (mkFiberMap _ _ _ _).continuous
      source' := by
        apply Subtype.ext; apply Prod.ext
        · change (p 0).1.1 = x; rw [show p 0 = base X x from p.source]; rfl
        · ext s
          change (p 0).1.2 (clampI (2 * (s : ℝ) - 1)) = x.val
          rw [p.source]; rfl
      target' := by
        apply Subtype.ext; apply Prod.ext
        · change (p 1).1.1 = x; rw [show p 1 = base X x from p.target]; rfl
        · ext s
          change (p 1).1.2 (clampI (2 * (s : ℝ) - 1)) = x.val
          rw [p.target]; rfl }
  have h1 : p.Homotopic p1 := by
    let h1_f : C(I × I, Fiber X x) := mkFiberMap
      ⟨fun ab => (p ab.2).1.1, continuous_fst.comp (continuous_subtype_val.comp (p.continuous.comp continuous_snd))⟩
      G1
      (fun ab => by
        change (p ab.2).1.2 (scaleHigh ab.1 0) = (p ab.2).1.1.val
        rw [scaleHigh_zero_right, (p ab.2).2.1])
      (fun ab => by
        change (p ab.2).1.2 (scaleHigh ab.1 1) = x.val
        rw [scaleHigh_one_right, (p ab.2).2.2])
    refine ⟨{
      toFun := h1_f
      continuous_toFun := h1_f.continuous
      map_zero_left := fun t => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · ext s
          change (p t).1.2 (scaleHigh 0 s) = (p t).1.2 s
          rw [scaleHigh_zero_left]
      map_one_left := fun t => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · ext s
          change (p t).1.2 (scaleHigh 1 s) = (p t).1.2 (clampI (2 * (s : ℝ) - 1))
          rw [scaleHigh_one_left]
      prop' := fun r t ht => by
        rcases ht with rfl | rfl
        · rw [show p.toContinuousMap 0 = base X x from p.source]
          apply Subtype.ext; apply Prod.ext
          · change (p 0).1.1 = x; rw [show p 0 = base X x from p.source]; rfl
          · ext s
            change (p 0).1.2 (scaleHigh r s) = x.val
            rw [p.source]; rfl
        · rw [show p.toContinuousMap 1 = base X x from p.target]
          apply Subtype.ext; apply Prod.ext
          · change (p 1).1.1 = x; rw [show p 1 = base X x from p.target]; rfl
          · ext s
            change (p 1).1.2 (scaleHigh r s) = x.val
            rw [p.target]; rfl }⟩
  let G2 : C((I × I) × I, M) :=
    ⟨fun q =>
      if (q.2 : ℝ) ≤ 1 / 2 then
        (V (clampI ((q.1.1 : ℝ) * (1 - 2 * (q.2 : ℝ))), q.1.2)).val
      else
        (p q.1.2).1.2 (clampI (2 * (q.2 : ℝ) - 1)),
    by
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
      · exact continuous_subtype_val.comp (V.continuous.comp
          ((continuous_clampI.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
            (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))).prodMk
          (continuous_snd.comp continuous_fst)))
      · exact continuous_eval.comp (((continuous_snd.comp (continuous_subtype_val.comp
          (p.continuous.comp (continuous_snd.comp continuous_fst))))).prodMk
          (continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))
      · intro q hq
        have hs : (q.2 : ℝ) = 1 / 2 := hq
        have hz1 : clampI ((q.1.1 : ℝ) * (1 - 2 * (q.2 : ℝ))) = 0 := by
          rw [hs]; norm_num [clampI_of_le_zero]
        have hz2 : clampI (2 * (q.2 : ℝ) - 1) = 0 := by
          rw [hs]; norm_num [clampI_of_le_zero]
        rw [hz1, hz2, V.apply_zero, (p q.1.2).2.1]
        rfl⟩
  let Ω : C(I × I, M) :=
    ⟨fun q => G2 ((1, q.1), q.2), G2.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩
  have hΩ0 : ∀ s, Ω (0, s) = x.val := by
    intro s
    change (if (s : ℝ) ≤ 1 / 2 then (V (clampI (1 * (1 - 2 * (s : ℝ))), 0)).val
      else (p 0).1.2 (clampI (2 * (s : ℝ) - 1))) = x.val
    split_ifs
    · exact congrArg Subtype.val ((V.prop' _ 0 (Or.inl rfl)).trans (show v 0 = x from v.source))
    · rw [p.source]; rfl
  have hΩ1 : ∀ s, Ω (1, s) = x.val := by
    intro s
    change (if (s : ℝ) ≤ 1 / 2 then (V (clampI (1 * (1 - 2 * (s : ℝ))), 1)).val
      else (p 1).1.2 (clampI (2 * (s : ℝ) - 1))) = x.val
    split_ifs
    · exact congrArg Subtype.val ((V.prop' _ 1 (Or.inr rfl)).trans (show v 1 = x from v.target))
    · rw [p.target]; rfl
  have hΩb : ∀ t, Ω (t, 0) = x.val := by
    intro t
    change (if (0 : ℝ) ≤ 1 / 2 then (V (clampI (1 * (1 - 2 * 0)), t)).val else _) = x.val
    norm_num [clampI_of_one_le, V.apply_one]
  have hΩt : ∀ t, Ω (t, 1) = x.val := by
    intro t
    change (if (1 : ℝ) ≤ 1 / 2 then _ else (p t).1.2 (clampI (2 * 1 - 1))) = x.val
    norm_num [clampI_of_one_le, (p t).2.2]
  let q : Path (base X x) (base X x) :=
    { toFun := mkFiberMap (ContinuousMap.const I x) Ω hΩb hΩt
      continuous_toFun := (mkFiberMap _ _ _ _).continuous
      source' := by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · ext s; exact hΩ0 s
      target' := by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · ext s; exact hΩ1 s }
  have h2 : p1.Homotopic q := by
    refine ⟨{
      toFun := fun rt => mkFiberMap V.toContinuousMap G2
        (fun ab => by
          change (if (0 : ℝ) ≤ 1 / 2 then (V (clampI ((ab.1 : ℝ) * (1 - 2 * 0)), ab.2)).val else _) = (V ab).val
          simp [clampI_coe])
        (fun ab => by
          change (if (1 : ℝ) ≤ 1 / 2 then _ else (p ab.2).1.2 (clampI (2 * 1 - 1))) = x.val
          norm_num [clampI_of_one_le, (p ab.2).2.2]) rt
      continuous_toFun := (mkFiberMap _ _ _ _).continuous
      map_zero_left := fun t => by
        apply Subtype.ext; apply Prod.ext
        · exact V.apply_zero t
        · ext s
          change (if (s : ℝ) ≤ 1 / 2 then (V (clampI ((0 : ℝ) * (1 - 2 * (s : ℝ))), t)).val
            else (p t).1.2 (clampI (2 * (s : ℝ) - 1))) = (p t).1.2 (clampI (2 * (s : ℝ) - 1))
          split_ifs with hs
          · have hz : clampI (2 * (s : ℝ) - 1) = 0 := clampI_of_le_zero (by linarith)
            simp [clampI_of_le_zero, V.apply_zero, hz, (p t).2.1]
            rfl
          · rfl
      map_one_left := fun t => by
        apply Subtype.ext; apply Prod.ext
        · exact V.apply_one t
        · ext s; rfl
      prop' := fun r t ht => by
        rcases ht with rfl | rfl
        · rw [show p1.toContinuousMap 0 = base X x from p1.source]
          apply Subtype.ext; apply Prod.ext
          · exact (V.prop' r 0 (Or.inl rfl)).trans (show v 0 = x from v.source)
          · ext s
            change (if (s : ℝ) ≤ 1 / 2 then (V (clampI ((r : ℝ) * (1 - 2 * (s : ℝ))), 0)).val
              else (p 0).1.2 (clampI (2 * (s : ℝ) - 1))) = x.val
            split_ifs
            · exact congrArg Subtype.val ((V.prop' _ 0 (Or.inl rfl)).trans (show v 0 = x from v.source))
            · rw [p.source]; rfl
        · rw [show p1.toContinuousMap 1 = base X x from p1.target]
          apply Subtype.ext; apply Prod.ext
          · exact (V.prop' r 1 (Or.inr rfl)).trans (show v 1 = x from v.target)
          · ext s
            change (if (s : ℝ) ≤ 1 / 2 then (V (clampI ((r : ℝ) * (1 - 2 * (s : ℝ))), 1)).val
              else (p 1).1.2 (clampI (2 * (s : ℝ) - 1))) = x.val
            split_ifs
            · exact congrArg Subtype.val ((V.prop' _ 1 (Or.inr rfl)).trans (show v 1 = x from v.target))
            · rw [p.target]; rfl }⟩
  refine ⟨Ω, hΩ0, hΩ1, hΩb, hΩt, q, fun _ => rfl, fun _ _ => rfl, ?_⟩
  rw [← hp]
  exact Path.Homotopic.Quotient.eq.mpr (h1.trans h2)

/-- Any loop in `Fiber X x` commutes with a loop whose first coordinate is constant `x`. -/
lemma trans_comm_of_const_fst
    {M : Type} [TopologicalSpace M] {X : Set M} {x : X}
    (p : Path (base X x) (base X x))
    (Ω : C(I × I, M))
    (hΩ0 : ∀ s, Ω (0, s) = x.val)
    (hΩ1 : ∀ s, Ω (1, s) = x.val)
    (hΩb : ∀ t, Ω (t, 0) = x.val)
    (hΩt : ∀ t, Ω (t, 1) = x.val)
    (q : Path (base X x) (base X x))
    (hq1 : ∀ t, (q t).1.1 = x)
    (hq2 : ∀ t s, (q t).1.2 s = Ω (t, s)) :
    (p.trans q).Homotopic (q.trans p) := by
  let u : I → X := fun t => (p t).1.1
  have hu_cont : Continuous u := continuous_fst.comp (continuous_subtype_val.comp p.continuous)
  have hu0 : u 0 = x := congrArg (fun z : Fiber X x => z.1.1) p.source
  have hu1 : u 1 = x := congrArg (fun z : Fiber X x => z.1.1) p.target
  let Γ : C(I × I, M) :=
    ⟨fun ab => (p ab.1).1.2 ab.2,
    continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp (p.continuous.comp continuous_fst))).prodMk continuous_snd)⟩
  have hΓ0 : ∀ s, Γ (0, s) = x.val := fun s => by change (p 0).1.2 s = x.val; rw [p.source]; rfl
  have hΓ1 : ∀ s, Γ (1, s) = x.val := fun s => by change (p 1).1.2 s = x.val; rw [p.target]; rfl
  have hΓb : ∀ t, Γ (t, 0) = (u t).val := fun t => (p t).2.1
  have hΓt : ∀ t, Γ (t, 1) = x.val := fun t => (p t).2.2
  -- Homotopy 1: p.trans q ~ mid1
  let mid1_u : C(I, X) := ⟨fun t => u (clampI (2 * (t : ℝ))), hu_cont.comp (continuous_clampI.comp (continuous_const.mul continuous_subtype_val))⟩
  let mid1_G : C(I × I, M) :=
    ⟨fun ts =>
      if (ts.2 : ℝ) ≤ 1 / 2 then
        Γ (clampI (2 * (ts.1 : ℝ)), clampI (2 * (ts.2 : ℝ)))
      else
        Ω (clampI (2 * (ts.1 : ℝ) - 1), clampI (2 * (ts.2 : ℝ) - 1)),
    by
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
      · exact Γ.continuous.comp ((continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk
          (continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
      · exact Ω.continuous.comp ((continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk
          (continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))
      · intro ts hts
        have hs : (ts.2 : ℝ) = 1 / 2 := hts
        have h1 : clampI (2 * (ts.2 : ℝ)) = 1 := by rw [hs]; norm_num [clampI_of_one_le]
        have h2 : clampI (2 * (ts.2 : ℝ) - 1) = 0 := by rw [hs]; norm_num [clampI_of_le_zero]
        rw [h1, h2, hΓt, hΩb]⟩
  let mid1 : Path (base X x) (base X x) :=
    { toFun := mkFiberMap mid1_u mid1_G
        (fun t => by
          change (if (0 : ℝ) ≤ 1 / 2 then Γ (clampI (2 * (t : ℝ)), clampI (2 * 0)) else _) = (u (clampI (2 * (t : ℝ)))).val
          norm_num [clampI_of_le_zero, hΓb])
        (fun t => by
          change (if (1 : ℝ) ≤ 1 / 2 then _ else Ω (clampI (2 * (t : ℝ) - 1), clampI (2 * 1 - 1))) = x.val
          norm_num [clampI_of_one_le, hΩt])
      continuous_toFun := (mkFiberMap _ _ _ _).continuous
      source' := by
        apply Subtype.ext; apply Prod.ext
        · change u (clampI (2 * 0)) = x; norm_num [clampI_of_le_zero, hu0]
        · ext s
          change (if (s : ℝ) ≤ 1 / 2 then Γ (clampI (2 * 0), _) else Ω (clampI (2 * 0 - 1), _)) = x.val
          split_ifs <;> norm_num [clampI_of_le_zero, hΓ0, hΩ0]
      target' := by
        apply Subtype.ext; apply Prod.ext
        · change u (clampI (2 * 1)) = x; norm_num [clampI_of_one_le, hu1]
        · ext s
          change (if (s : ℝ) ≤ 1 / 2 then Γ (clampI (2 * 1), _) else Ω (clampI (2 * 1 - 1), _)) = x.val
          split_ifs <;> norm_num [clampI_of_one_le, hΓ1, hΩ1] }
  let mid2_u : C(I, X) := ⟨fun t => u (clampI (2 * (t : ℝ) - 1)), hu_cont.comp (continuous_clampI.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const))⟩
  let mid2_G : C(I × I, M) :=
    ⟨fun ts =>
      if (ts.2 : ℝ) ≤ 1 / 2 then
        Γ (clampI (2 * (ts.1 : ℝ) - 1), clampI (2 * (ts.2 : ℝ)))
      else
        Ω (clampI (2 * (ts.1 : ℝ)), clampI (2 * (ts.2 : ℝ) - 1)),
    by
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
      · exact Γ.continuous.comp ((continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk
          (continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
      · exact Ω.continuous.comp ((continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk
          (continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))
      · intro ts hts
        have hs : (ts.2 : ℝ) = 1 / 2 := hts
        have h1 : clampI (2 * (ts.2 : ℝ)) = 1 := by rw [hs]; norm_num [clampI_of_one_le]
        have h2 : clampI (2 * (ts.2 : ℝ) - 1) = 0 := by rw [hs]; norm_num [clampI_of_le_zero]
        rw [h1, h2, hΓt, hΩb]⟩
  let mid2 : Path (base X x) (base X x) :=
    { toFun := mkFiberMap mid2_u mid2_G
        (fun t => by
          change (if (0 : ℝ) ≤ 1 / 2 then Γ (clampI (2 * (t : ℝ) - 1), clampI (2 * 0)) else _) = (u (clampI (2 * (t : ℝ) - 1))).val
          norm_num [clampI_of_le_zero, hΓb])
        (fun t => by
          change (if (1 : ℝ) ≤ 1 / 2 then _ else Ω (clampI (2 * (t : ℝ)), clampI (2 * 1 - 1))) = x.val
          norm_num [clampI_of_one_le, hΩt])
      continuous_toFun := (mkFiberMap _ _ _ _).continuous
      source' := by
        apply Subtype.ext; apply Prod.ext
        · change u (clampI (2 * 0 - 1)) = x; norm_num [clampI_of_le_zero, hu0]
        · ext s
          change (if (s : ℝ) ≤ 1 / 2 then Γ (clampI (2 * 0 - 1), _) else Ω (clampI (2 * 0), _)) = x.val
          split_ifs <;> norm_num [clampI_of_le_zero, hΓ0, hΩ0]
      target' := by
        apply Subtype.ext; apply Prod.ext
        · change u (clampI (2 * 1 - 1)) = x; norm_num [clampI_of_one_le, hu1]
        · ext s
          change (if (s : ℝ) ≤ 1 / 2 then Γ (clampI (2 * 1 - 1), _) else Ω (clampI (2 * 1), _)) = x.val
          split_ifs <;> norm_num [clampI_of_one_le, hΓ1, hΩ1] }
  let H1_G : C((I × I) × I, M) :=
    ⟨fun q =>
      if (q.1.2 : ℝ) ≤ 1 / 2 then
        Γ (clampI (2 * (q.1.2 : ℝ)), scaleLow q.1.1 q.2)
      else
        Ω (clampI (2 * (q.1.2 : ℝ) - 1), scaleHigh q.1.1 q.2),
    by
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)) continuous_const ?_
      · exact Γ.continuous.comp ((continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).prodMk
          (continuous_scaleLow.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
      · exact Ω.continuous.comp ((continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub continuous_const)).prodMk
          (continuous_scaleHigh.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
      · intro q hq
        have ht : (q.1.2 : ℝ) = 1 / 2 := hq
        have h1 : clampI (2 * (q.1.2 : ℝ)) = 1 := by rw [ht]; norm_num [clampI_of_one_le]
        have h2 : clampI (2 * (q.1.2 : ℝ) - 1) = 0 := by rw [ht]; norm_num [clampI_of_le_zero]
        rw [h1, h2, hΓ1, hΩ0]⟩
  have h_step1 : (p.trans q).Homotopic mid1 := by
    refine ⟨{
      toFun := mkFiberMap (mid1_u.comp ContinuousMap.snd) H1_G
        (fun ab => by
          change (if (ab.2 : ℝ) ≤ 1 / 2 then Γ (clampI (2 * (ab.2 : ℝ)), scaleLow ab.1 0)
            else Ω (clampI (2 * (ab.2 : ℝ) - 1), scaleHigh ab.1 0)) = (u (clampI (2 * (ab.2 : ℝ)))).val
          split_ifs with ht
          · rw [scaleLow_zero_right, hΓb]
          · rw [scaleHigh_zero_right, hΩb, clampI_of_one_le (by linarith), hu1])
        (fun ab => by
          change (if (ab.2 : ℝ) ≤ 1 / 2 then Γ (clampI (2 * (ab.2 : ℝ)), scaleLow ab.1 1)
            else Ω (clampI (2 * (ab.2 : ℝ) - 1), scaleHigh ab.1 1)) = x.val
          split_ifs
          · rw [scaleLow_one_right, hΓt]
          · rw [scaleHigh_one_right, hΩt])
      continuous_toFun := (mkFiberMap _ _ _ _).continuous
      map_zero_left := fun t => by
        apply Subtype.ext; apply Prod.ext
        · change u (clampI (2 * (t : ℝ))) = ((p.trans q) t).1.1
          rw [Path.trans_apply]
          split_ifs with ht
          · congr 1; ext; simp [clampI, min_eq_right (by linarith [ht] : 2 * (t : ℝ) ≤ 1),
              max_eq_right (by linarith [t.2.1] : 0 ≤ 2 * (t : ℝ))]
          · rw [clampI_of_one_le (by linarith [ht]), hu1, hq1]
        · ext s
          change (if (t : ℝ) ≤ 1 / 2 then Γ (clampI (2 * (t : ℝ)), scaleLow 0 s)
            else Ω (clampI (2 * (t : ℝ) - 1), scaleHigh 0 s)) = ((p.trans q) t).1.2 s
          rw [Path.trans_apply]
          split_ifs with ht
          · rw [scaleLow_zero_left]
            change (p (clampI (2 * (t : ℝ)))).1.2 s = _
            have hc : clampI (2 * (t : ℝ)) = ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith [ht]⟩ :=
              clampI_of_mem (by linarith [t.2.1]) (by linarith [ht])
            rw [hc]
          · rw [scaleHigh_zero_left, hq2]
            have hc : clampI (2 * (t : ℝ) - 1) = ⟨2 * (t : ℝ) - 1, by linarith [ht], by linarith [t.2.2]⟩ :=
              clampI_of_mem (by linarith [ht]) (by linarith [t.2.2])
            rw [hc]
      map_one_left := fun t => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · ext s
          change (if (t : ℝ) ≤ 1 / 2 then Γ (clampI (2 * (t : ℝ)), scaleLow 1 s)
            else Ω (clampI (2 * (t : ℝ) - 1), scaleHigh 1 s)) =
            (if (s : ℝ) ≤ 1 / 2 then Γ (clampI (2 * (t : ℝ)), clampI (2 * (s : ℝ)))
            else Ω (clampI (2 * (t : ℝ) - 1), clampI (2 * (s : ℝ) - 1)))
          by_cases ht : (t : ℝ) ≤ 1 / 2 <;> by_cases hs : (s : ℝ) ≤ 1 / 2
          · simp only [ht, hs, if_true, scaleLow_one_left]
          · have hc : clampI (2 * (s : ℝ)) = 1 := clampI_of_one_le (by linarith)
            have h0 : clampI (2 * (t : ℝ) - 1) = 0 := clampI_of_le_zero (by linarith)
            simp only [ht, hs, if_true, if_false, scaleLow_one_left, hc, h0, hΓt, hΩ0]
          · have hc : clampI (2 * (s : ℝ) - 1) = 0 := clampI_of_le_zero (by linarith)
            have h1 : clampI (2 * (t : ℝ)) = 1 := clampI_of_one_le (by linarith)
            simp only [ht, hs, if_true, if_false, scaleHigh_one_left, hc, h1, hΓ1, hΩb]
          · simp only [ht, hs, if_false, scaleHigh_one_left]
      prop' := fun r t ht => by
        rcases ht with rfl | rfl
        · rw [show (p.trans q).toContinuousMap 0 = base X x from (p.trans q).source]
          apply Subtype.ext; apply Prod.ext
          · change u (clampI (2 * 0)) = x; norm_num [clampI_of_le_zero, hu0]
          · ext s
            change (if (0 : ℝ) ≤ 1 / 2 then Γ (clampI (2 * 0), scaleLow r s) else _) = x.val
            norm_num [clampI_of_le_zero, hΓ0]
        · rw [show (p.trans q).toContinuousMap 1 = base X x from (p.trans q).target]
          apply Subtype.ext; apply Prod.ext
          · change u (clampI (2 * 1)) = x; norm_num [clampI_of_one_le, hu1]
          · ext s
            change (if (1 : ℝ) ≤ 1 / 2 then _ else Ω (clampI (2 * 1 - 1), scaleHigh r s)) = x.val
            norm_num [clampI_of_one_le, hΩ1] }⟩
  let H2_u : C(I × I, X) :=
    ⟨fun rt => u (clampI (2 * (rt.2 : ℝ) - (rt.1 : ℝ))),
    hu_cont.comp (continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
      (continuous_subtype_val.comp continuous_fst)))⟩
  let H2_G : C((I × I) × I, M) :=
    ⟨fun q =>
      if (q.2 : ℝ) ≤ 1 / 2 then
        Γ (clampI (2 * (q.1.2 : ℝ) - (q.1.1 : ℝ)), clampI (2 * (q.2 : ℝ)))
      else
        Ω (clampI (2 * (q.1.2 : ℝ) - (1 - (q.1.1 : ℝ))), clampI (2 * (q.2 : ℝ) - 1)),
    by
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
      · exact Γ.continuous.comp ((continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))).prodMk
          (continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
      · exact Ω.continuous.comp ((continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub
          (continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))).prodMk
          (continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))
      · intro q hq
        have hs : (q.2 : ℝ) = 1 / 2 := hq
        have h1 : clampI (2 * (q.2 : ℝ)) = 1 := by rw [hs]; norm_num [clampI_of_one_le]
        have h2 : clampI (2 * (q.2 : ℝ) - 1) = 0 := by rw [hs]; norm_num [clampI_of_le_zero]
        rw [h1, h2, hΓt, hΩb]⟩
  have h_step2 : mid1.Homotopic mid2 := by
    refine ⟨{
      toFun := mkFiberMap H2_u H2_G
        (fun ab => by
          change (if (0 : ℝ) ≤ 1 / 2 then Γ (clampI (2 * (ab.2 : ℝ) - (ab.1 : ℝ)), clampI (2 * 0)) else _) =
            (u (clampI (2 * (ab.2 : ℝ) - (ab.1 : ℝ)))).val
          norm_num [clampI_of_le_zero, hΓb])
        (fun ab => by
          change (if (1 : ℝ) ≤ 1 / 2 then _ else Ω (clampI (2 * (ab.2 : ℝ) - (1 - (ab.1 : ℝ))), clampI (2 * 1 - 1))) = x.val
          norm_num [clampI_of_one_le, hΩt])
      continuous_toFun := (mkFiberMap _ _ _ _).continuous
      map_zero_left := fun t => by
        apply Subtype.ext; apply Prod.ext
        · change u (clampI (2 * (t : ℝ) - 0)) = u (clampI (2 * (t : ℝ))); simp
        · ext s
          dsimp [H2_G, mid1, mid1_G]
          simp
      map_one_left := fun t => by
        apply Subtype.ext; apply Prod.ext
        · change u (clampI (2 * (t : ℝ) - 1)) = u (clampI (2 * (t : ℝ) - 1)); rfl
        · ext s
          dsimp [H2_G, mid2, mid2_G]
          simp
      prop' := fun r t ht => by
        rcases ht with rfl | rfl
        · rw [show mid1.toContinuousMap 0 = base X x from mid1.source]
          apply Subtype.ext; apply Prod.ext
          · change u (clampI (2 * 0 - (r : ℝ))) = x
            rw [clampI_of_le_zero (by linarith [r.2.1]), hu0]
          · ext s
            change (if (s : ℝ) ≤ 1 / 2 then Γ (clampI (2 * 0 - (r : ℝ)), _) else Ω (clampI (2 * 0 - (1 - (r : ℝ))), _)) = x.val
            split_ifs
            · rw [clampI_of_le_zero (by linarith [r.2.1]), hΓ0]
            · rw [clampI_of_le_zero (by linarith [r.2.2]), hΩ0]
        · rw [show mid1.toContinuousMap 1 = base X x from mid1.target]
          apply Subtype.ext; apply Prod.ext
          · change u (clampI (2 * 1 - (r : ℝ))) = x
            rw [clampI_of_one_le (by linarith [r.2.2]), hu1]
          · ext s
            change (if (s : ℝ) ≤ 1 / 2 then Γ (clampI (2 * 1 - (r : ℝ)), _) else Ω (clampI (2 * 1 - (1 - (r : ℝ))), _)) = x.val
            split_ifs
            · rw [clampI_of_one_le (by linarith [r.2.2]), hΓ1]
            · rw [clampI_of_one_le (by linarith [r.2.1]), hΩ1] }⟩
  let H3_G : C((I × I) × I, M) :=
    ⟨fun q =>
      if (q.1.2 : ℝ) ≤ 1 / 2 then
        Ω (clampI (2 * (q.1.2 : ℝ)), scaleHigh (unitInterval.symm q.1.1) q.2)
      else
        Γ (clampI (2 * (q.1.2 : ℝ) - 1), scaleLow (unitInterval.symm q.1.1) q.2),
    by
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)) continuous_const ?_
      · exact Ω.continuous.comp ((continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).prodMk
          (continuous_scaleHigh.comp ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)))
      · exact Γ.continuous.comp ((continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub continuous_const)).prodMk
          (continuous_scaleLow.comp ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)))
      · intro q hq
        have ht : (q.1.2 : ℝ) = 1 / 2 := hq
        have h1 : clampI (2 * (q.1.2 : ℝ)) = 1 := by rw [ht]; norm_num [clampI_of_one_le]
        have h2 : clampI (2 * (q.1.2 : ℝ) - 1) = 0 := by rw [ht]; norm_num [clampI_of_le_zero]
        rw [h1, h2, hΩ1, hΓ0]⟩
  have h_step3 : mid2.Homotopic (q.trans p) := by
    refine ⟨{
      toFun := mkFiberMap (mid2_u.comp ContinuousMap.snd) H3_G
        (fun ab => by
          change (if (ab.2 : ℝ) ≤ 1 / 2 then Ω (clampI (2 * (ab.2 : ℝ)), scaleHigh (unitInterval.symm ab.1) 0)
            else Γ (clampI (2 * (ab.2 : ℝ) - 1), scaleLow (unitInterval.symm ab.1) 0)) = (u (clampI (2 * (ab.2 : ℝ) - 1))).val
          split_ifs with ht
          · rw [scaleHigh_zero_right, hΩb, clampI_of_le_zero (by linarith), hu0]
          · rw [scaleLow_zero_right, hΓb])
        (fun ab => by
          change (if (ab.2 : ℝ) ≤ 1 / 2 then Ω (clampI (2 * (ab.2 : ℝ)), scaleHigh (unitInterval.symm ab.1) 1)
            else Γ (clampI (2 * (ab.2 : ℝ) - 1), scaleLow (unitInterval.symm ab.1) 1)) = x.val
          split_ifs
          · rw [scaleHigh_one_right, hΩt]
          · rw [scaleLow_one_right, hΓt])
      continuous_toFun := (mkFiberMap _ _ _ _).continuous
      map_zero_left := fun t => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · ext s
          change (if (t : ℝ) ≤ 1 / 2 then Ω (clampI (2 * (t : ℝ)), scaleHigh (unitInterval.symm 0) s)
            else Γ (clampI (2 * (t : ℝ) - 1), scaleLow (unitInterval.symm 0) s)) =
            (if (s : ℝ) ≤ 1 / 2 then Γ (clampI (2 * (t : ℝ) - 1), clampI (2 * (s : ℝ)))
            else Ω (clampI (2 * (t : ℝ)), clampI (2 * (s : ℝ) - 1)))
          rw [unitInterval.symm_zero]
          by_cases ht : (t : ℝ) ≤ 1 / 2 <;> by_cases hs : (s : ℝ) ≤ 1 / 2
          · have hc : clampI (2 * (s : ℝ) - 1) = 0 := clampI_of_le_zero (by linarith)
            have h0 : clampI (2 * (t : ℝ) - 1) = 0 := clampI_of_le_zero (by linarith)
            simp only [ht, hs, if_true, scaleHigh_one_left, hc, h0, hΩb, hΓ0]
          · simp only [ht, hs, if_true, if_false, scaleHigh_one_left]
          · simp only [ht, hs, if_true, if_false, scaleLow_one_left]
          · have hc : clampI (2 * (s : ℝ)) = 1 := clampI_of_one_le (by linarith)
            have h1 : clampI (2 * (t : ℝ)) = 1 := clampI_of_one_le (by linarith)
            simp only [ht, hs, if_false, scaleLow_one_left, hc, h1, hΓt, hΩ1]
      map_one_left := fun t => by
        apply Subtype.ext; apply Prod.ext
        · change u (clampI (2 * (t : ℝ) - 1)) = ((q.trans p) t).1.1
          rw [Path.trans_apply]
          split_ifs with ht
          · rw [clampI_of_le_zero (by linarith [ht]), hu0, hq1]
          · congr 1; ext; simp [clampI, min_eq_right (by linarith [t.2.2] : 2 * (t : ℝ) - 1 ≤ 1),
              max_eq_right (by linarith [ht] : 0 ≤ 2 * (t : ℝ) - 1)]
        · ext s
          change (if (t : ℝ) ≤ 1 / 2 then Ω (clampI (2 * (t : ℝ)), scaleHigh (unitInterval.symm 1) s)
            else Γ (clampI (2 * (t : ℝ) - 1), scaleLow (unitInterval.symm 1) s)) = ((q.trans p) t).1.2 s
          rw [unitInterval.symm_one, Path.trans_apply]
          split_ifs with ht
          · rw [scaleHigh_zero_left, hq2]
            have hc : clampI (2 * (t : ℝ)) = ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith [ht]⟩ :=
              clampI_of_mem (by linarith [t.2.1]) (by linarith [ht])
            rw [hc]
          · rw [scaleLow_zero_left]
            change (p (clampI (2 * (t : ℝ) - 1))).1.2 s = _
            have hc : clampI (2 * (t : ℝ) - 1) = ⟨2 * (t : ℝ) - 1, by linarith [ht], by linarith [t.2.2]⟩ :=
              clampI_of_mem (by linarith [ht]) (by linarith [t.2.2])
            rw [hc]
      prop' := fun r t ht => by
        rcases ht with rfl | rfl
        · rw [show mid2.toContinuousMap 0 = base X x from mid2.source]
          apply Subtype.ext; apply Prod.ext
          · change u (clampI (2 * 0 - 1)) = x; norm_num [clampI_of_le_zero, hu0]
          · ext s
            change (if (0 : ℝ) ≤ 1 / 2 then Ω (clampI (2 * 0), scaleHigh _ s) else _) = x.val
            norm_num [clampI_of_le_zero, hΩ0]
        · rw [show mid2.toContinuousMap 1 = base X x from mid2.target]
          apply Subtype.ext; apply Prod.ext
          · change u (clampI (2 * 1 - 1)) = x; norm_num [clampI_of_one_le, hu1]
          · ext s
            change (if (1 : ℝ) ≤ 1 / 2 then _ else Γ (clampI (2 * 1 - 1), scaleLow _ s)) = x.val
            norm_num [clampI_of_one_le, hΓ1] }⟩
  exact h_step1.trans (h_step2.trans h_step3)

/-- The kernel of `proj_*` lies in the center of `RelativePiTwo X x`. -/
lemma comm_of_mem_ker_proj
    {M : Type} [TopologicalSpace M] {X : Set M} {x : X}
    (α k : RelativePiTwo X x)
    (hk : FundamentalGroup.mapOfEq (proj M X x) rfl k = 1) :
    α * k = k * α := by
  obtain ⟨Ω, hΩ0, hΩ1, hΩb, hΩt, q, hq1, hq2, rfl⟩ := exists_const_fst_rep k hk
  rcases Path.Homotopic.Quotient.mk_surjective α with ⟨p, rfl⟩
  change (⟦q.trans p⟧ : Path.Homotopic.Quotient (base X x) (base X x)) = ⟦p.trans q⟧
  exact (Path.Homotopic.Quotient.eq.mpr (trans_comm_of_const_fst p Ω hΩ0 hΩ1 hΩb hΩt q hq1 hq2)).symm

end OMA.P_mo_294006_c2

theorem OMA.solution : type_of% @OMA.S_mo_294006_c2.main := by
  intro M _ X x
  have hiff : (∀ a b : RelativePiTwo X x, a * b = b * a) ↔ PairCondition X x := by
    constructor
    · intro hab a b ha hb
      obtain ⟨α, hα⟩ := OMA.P_mo_294006_c2.exists_lift_of_map_inclusion_eq_one a ha
      obtain ⟨β, hβ⟩ := OMA.P_mo_294006_c2.exists_lift_of_map_inclusion_eq_one b hb
      refine ⟨Fiber X x, inferInstance, base X x, OMA.P_mo_294006_c2.proj M X x, rfl, hab,
        ⟨x.val, ⟨OMA.P_mo_294006_c2.projNullHomotopy M X x⟩⟩, ⟨α, hα⟩, ⟨β, hβ⟩⟩
    · intro hpair α β
      have hpa : FundamentalGroup.map (inclusion X) x
          (FundamentalGroup.mapOfEq (OMA.P_mo_294006_c2.proj M X x) rfl α) = 1 :=
        OMA.P_mo_294006_c2.map_inclusion_mapOfEq_eq_one rfl
          ⟨OMA.P_mo_294006_c2.projNullHomotopy M X x⟩ α
      have hpb : FundamentalGroup.map (inclusion X) x
          (FundamentalGroup.mapOfEq (OMA.P_mo_294006_c2.proj M X x) rfl β) = 1 :=
        OMA.P_mo_294006_c2.map_inclusion_mapOfEq_eq_one rfl
          ⟨OMA.P_mo_294006_c2.projNullHomotopy M X x⟩ β
      obtain ⟨Y, htop, y, f, e, hY, ⟨m, hnull⟩, ha, hb⟩ := hpair _ _ hpa hpb
      obtain ⟨α', β', hcomm, hα', hβ'⟩ :=
        @OMA.P_mo_294006_c2.exists_comm_lifts_of_nullhomotopic M _ X x Y htop y f e hY m hnull _ _ ha hb
      set k := α * α'⁻¹
      set l := β * β'⁻¹
      have hk : FundamentalGroup.mapOfEq (OMA.P_mo_294006_c2.proj M X x) rfl k = 1 := by
        rw [show k = α * α'⁻¹ from rfl, map_mul, map_inv, hα', mul_inv_cancel]
      have hl : FundamentalGroup.mapOfEq (OMA.P_mo_294006_c2.proj M X x) rfl l = 1 := by
        rw [show l = β * β'⁻¹ from rfl, map_mul, map_inv, hβ', mul_inv_cancel]
      have hαeq : α = k * α' := by
        change α = (α * α'⁻¹) * α'
        group
      have hβeq : β = l * β' := by
        change β = (β * β'⁻¹) * β'
        group
      rw [hαeq, hβeq]
      calc (k * α') * (l * β')
          = k * (α' * l) * β' := by group
        _ = k * (l * α') * β' := by rw [OMA.P_mo_294006_c2.comm_of_mem_ker_proj α' l hl]
        _ = k * l * (α' * β') := by group
        _ = k * l * (β' * α') := by rw [hcomm]
        _ = (l * k) * (β' * α') := by rw [OMA.P_mo_294006_c2.comm_of_mem_ker_proj k l hl]
        _ = l * (k * β') * α' := by group
        _ = l * (β' * k) * α' := by rw [OMA.P_mo_294006_c2.comm_of_mem_ker_proj β' k hk]
        _ = (l * β') * (k * α') := by group
  refine ⟨hiff, ?_⟩
  intro ⟨m, hnull⟩
  rw [hiff]
  constructor
  · intro hpair a b
    have ha : FundamentalGroup.map (inclusion X) x a = 1 :=
      OMA.P_mo_294006_c2.map_eq_one_of_homotopic_const hnull a
    have hb : FundamentalGroup.map (inclusion X) x b = 1 :=
      OMA.P_mo_294006_c2.map_eq_one_of_homotopic_const hnull b
    obtain ⟨Y, htop, y, f, e, hY, _, ⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hpair a b ha hb
    rw [← map_mul, ← map_mul, hY u v]
  · intro hX a b _ _
    refine ⟨X, inferInstance, x, ContinuousMap.id X, ContinuousMap.id_apply x, hX, ⟨m, hnull⟩, ⟨a, ?_⟩, ⟨b, ?_⟩⟩
    · rw [FundamentalGroup.mapOfEq_apply]
      rcases Path.Homotopic.Quotient.mk_surjective a with ⟨p, rfl⟩
      change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk p) (ContinuousMap.id X) =
        Path.Homotopic.Quotient.mk p
      rw [← Path.Homotopic.Quotient.mk_map]
      exact congrArg Path.Homotopic.Quotient.mk (by ext t; rfl)
    · rw [FundamentalGroup.mapOfEq_apply]
      rcases Path.Homotopic.Quotient.mk_surjective b with ⟨p, rfl⟩
      change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk p) (ContinuousMap.id X) =
        Path.Homotopic.Quotient.mk p
      rw [← Path.Homotopic.Quotient.mk_map]
      exact congrArg Path.Homotopic.Quotient.mk (by ext t; rfl)
