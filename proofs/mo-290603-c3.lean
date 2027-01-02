import OMAStatements.S_mo_290603_c3

namespace OMA.P_mo_290603_c3

open OMA.S_mo_290603_c3

noncomputable section

private lemma eq_sum_single {n : ℕ} (v : MonoidAlgebra ℂ (G n)) :
    v = ∑ σ : G n, MonoidAlgebra.single σ (v.coeff σ) := by
  ext τ
  simp [MonoidAlgebra.coeff_sum]

private def aug {n : ℕ} (e : MonoidAlgebra ℂ (G n)) : ℂ :=
  ∑ g : G n, e.coeff g

private lemma aug_zero {n : ℕ} : aug (0 : MonoidAlgebra ℂ (G n)) = 0 := by
  simp [aug]

private lemma aug_add {n : ℕ} (e₁ e₂ : MonoidAlgebra ℂ (G n)) :
    aug (e₁ + e₂) = aug e₁ + aug e₂ := by
  simp [aug, Finset.sum_add_distrib]

private lemma aug_smul {n : ℕ} (c : ℂ) (e : MonoidAlgebra ℂ (G n)) :
    aug (c • e) = c * aug e := by
  simp [aug, Finset.mul_sum]

private lemma aug_sum {n : ℕ} {α : Type*} (s : Finset α) (f : α → MonoidAlgebra ℂ (G n)) :
    aug (∑ a ∈ s, f a) = ∑ a ∈ s, aug (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aug_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, aug_add, ih]

private lemma aug_single {n : ℕ} (σ : G n) (c : ℂ) :
    aug (MonoidAlgebra.single σ c) = c := by
  simp [aug]

private lemma aug_mul {n : ℕ} (e₁ e₂ : MonoidAlgebra ℂ (G n)) :
    aug (e₁ * e₂) = aug e₁ * aug e₂ := by
  conv_lhs => rw [eq_sum_single e₁, eq_sum_single e₂]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
  rw [aug_sum]
  simp_rw [aug_sum, aug_single]
  rw [← Finset.sum_mul_sum]
  rfl

private lemma mem_V_iff {n : ℕ} {v : MonoidAlgebra ℂ (G n)} :
    v ∈ V n ↔ ∀ σ : G n, v.coeff σ ≠ 0 → isDerangement σ := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨σ, hσ, rfl⟩ τ hτ
      have hEq : σ = τ := by
        by_contra hne
        exact hτ (by simp [hne])
      exact hEq ▸ hσ
    · intro σ hσ
      exact absurd (by simp) hσ
    · intro x y _ _ hx hy σ hσ
      by_contra h
      have hx0 : x.coeff σ = 0 := by_contra fun hne => h (hx σ hne)
      have hy0 : y.coeff σ = 0 := by_contra fun hne => h (hy σ hne)
      exact hσ (by simp [hx0, hy0])
    · intro c x _ hx σ hσ
      by_contra h
      have hx0 : x.coeff σ = 0 := by_contra fun hne => h (hx σ hne)
      exact hσ (by simp [hx0])
  · intro hv
    rw [eq_sum_single v]
    refine Submodule.sum_mem _ fun σ _ => ?_
    by_cases h0 : v.coeff σ = 0
    · simp [h0]
    · have hmem : MonoidAlgebra.single σ (1 : ℂ) ∈ V n :=
        Submodule.subset_span ⟨σ, hv σ h0, rfl⟩
      have hsmul := Submodule.smul_mem (V n) (v.coeff σ) hmem
      simpa [MonoidAlgebra.smul_single] using hsmul

private lemma mem_VClass_iff {n : ℕ} {d : G n} {v : MonoidAlgebra ℂ (G n)} :
    v ∈ VClass d ↔ ∀ σ : G n, v.coeff σ ≠ 0 → isDerangement σ ∧ IsConj σ d := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨σ, hσ, rfl⟩ τ hτ
      have hEq : σ = τ := by
        by_contra hne
        exact hτ (by simp [hne])
      exact hEq ▸ hσ
    · intro σ hσ
      exact absurd (by simp) hσ
    · intro x y _ _ hx hy σ hσ
      by_contra h
      have hx0 : x.coeff σ = 0 := by_contra fun hne => h (hx σ hne)
      have hy0 : y.coeff σ = 0 := by_contra fun hne => h (hy σ hne)
      exact hσ (by simp [hx0, hy0])
    · intro c x _ hx σ hσ
      by_contra h
      have hx0 : x.coeff σ = 0 := by_contra fun hne => h (hx σ hne)
      exact hσ (by simp [hx0])
  · intro hv
    rw [eq_sum_single v]
    refine Submodule.sum_mem _ fun σ _ => ?_
    by_cases h0 : v.coeff σ = 0
    · simp [h0]
    · have hmem : MonoidAlgebra.single σ (1 : ℂ) ∈ VClass d :=
        Submodule.subset_span ⟨σ, hv σ h0, rfl⟩
      have hsmul := Submodule.smul_mem (VClass d) (v.coeff σ) hmem
      simpa [MonoidAlgebra.smul_single] using hsmul

private lemma conjAct_single {n : ℕ} (g σ : G n) (c : ℂ) :
    conjAct g (MonoidAlgebra.single σ c) = MonoidAlgebra.single (g * σ * g⁻¹) c := by
  simp [conjAct, MonoidAlgebra.single_mul_single]

private lemma conjAct_zero {n : ℕ} (g : G n) :
    conjAct g (0 : MonoidAlgebra ℂ (G n)) = 0 := by
  simp [conjAct]

private lemma conjAct_add {n : ℕ} (g : G n) (u v : MonoidAlgebra ℂ (G n)) :
    conjAct g (u + v) = conjAct g u + conjAct g v := by
  simp [conjAct, mul_add, add_mul]

private lemma conjAct_sub {n : ℕ} (g : G n) (u v : MonoidAlgebra ℂ (G n)) :
    conjAct g (u - v) = conjAct g u - conjAct g v := by
  simp [conjAct, mul_sub, sub_mul]

private lemma conjAct_smul {n : ℕ} (g : G n) (c : ℂ) (v : MonoidAlgebra ℂ (G n)) :
    conjAct g (c • v) = c • conjAct g v := by
  simp [conjAct, mul_smul_comm, smul_mul_assoc]

private lemma conjAct_sum {n : ℕ} {α : Type*} (g : G n) (s : Finset α)
    (f : α → MonoidAlgebra ℂ (G n)) :
    conjAct g (∑ a ∈ s, f a) = ∑ a ∈ s, conjAct g (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conjAct_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, conjAct_add, ih]

private lemma coeff_conjAct {n : ℕ} (g : G n) (v : MonoidAlgebra ℂ (G n)) (σ : G n) :
    (conjAct g v).coeff σ = v.coeff (g⁻¹ * σ * g) := by
  conv_lhs => rw [eq_sum_single v]
  rw [conjAct_sum]
  simp_rw [conjAct_single]
  rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_eq_single (g⁻¹ * σ * g)]
  · simp [mul_assoc]
  · intro τ _ hne
    have hneq : g * τ * g⁻¹ ≠ σ := by
      intro h
      apply hne
      calc
        τ = g⁻¹ * (g * τ * g⁻¹) * g := by group
        _ = g⁻¹ * σ * g := by rw [h]
    simp [hneq]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma conjActV_zero {n : ℕ} (g : G n) : conjActV g (0 : V n) = 0 := by
  apply Subtype.ext
  exact conjAct_zero g

private lemma conjActV_add {n : ℕ} (g : G n) (u v : V n) :
    conjActV g (u + v) = conjActV g u + conjActV g v := by
  apply Subtype.ext
  exact conjAct_add g u.1 v.1

private lemma conjActV_smul {n : ℕ} (g : G n) (c : ℂ) (v : V n) :
    conjActV g (c • v) = c • conjActV g v := by
  apply Subtype.ext
  exact conjAct_smul g c v.1

private lemma conjActV_sum {n : ℕ} {α : Type*} (g : G n) (s : Finset α) (f : α → V n) :
    conjActV g (∑ a ∈ s, f a) = ∑ a ∈ s, conjActV g (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conjActV_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, conjActV_add, ih]

private lemma conjApplyV_zero {n : ℕ} (e : MonoidAlgebra ℂ (G n)) :
    conjApplyV e (0 : V n) = 0 := by
  simp [conjApplyV, conjActV_zero]

private lemma conjApplyV_add {n : ℕ} (e : MonoidAlgebra ℂ (G n)) (u v : V n) :
    conjApplyV e (u + v) = conjApplyV e u + conjApplyV e v := by
  simp [conjApplyV, conjActV_add, smul_add, Finset.sum_add_distrib]

private lemma conjApplyV_smul {n : ℕ} (e : MonoidAlgebra ℂ (G n)) (c : ℂ) (v : V n) :
    conjApplyV e (c • v) = c • conjApplyV e v := by
  simp only [conjApplyV, conjActV_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun g _ => smul_comm _ _ _

private lemma conjApplyV_fixed {n : ℕ} (e : MonoidAlgebra ℂ (G n)) (v : V n)
    (hv : ∀ g : G n, conjActV g v = v) :
    conjApplyV e v = aug e • v := by
  simp [conjApplyV, hv, aug, Finset.sum_smul]

private def classSumFun {n : ℕ} (d : G n) (v : MonoidAlgebra ℂ (G n)) : ℂ :=
  by
    classical
    exact ∑ σ ∈ Finset.univ.filter (fun σ : G n => IsConj σ d), v.coeff σ

private lemma classSumFun_add {n : ℕ} (d : G n) (u v : MonoidAlgebra ℂ (G n)) :
    classSumFun d (u + v) = classSumFun d u + classSumFun d v := by
  classical
  simp [classSumFun, Finset.sum_add_distrib]

private lemma classSumFun_smul {n : ℕ} (d : G n) (c : ℂ) (v : MonoidAlgebra ℂ (G n)) :
    classSumFun d (c • v) = c * classSumFun d v := by
  classical
  simp [classSumFun, Finset.mul_sum]

private lemma classSumFun_sum {n : ℕ} {α : Type*} (d : G n) (s : Finset α)
    (f : α → MonoidAlgebra ℂ (G n)) :
    classSumFun d (∑ a ∈ s, f a) = ∑ a ∈ s, classSumFun d (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [classSumFun]
  | insert a s ha ih => simp [Finset.sum_insert ha, classSumFun_add, ih]

private lemma isConj_conj_iff {n : ℕ} (g σ d : G n) :
    IsConj (g⁻¹ * σ * g) d ↔ IsConj σ d := by
  have h1 : IsConj (g⁻¹ * σ * g) σ := by
    rw [isConj_iff]
    exact ⟨g, by group⟩
  exact ⟨fun h => h1.symm.trans h, fun h => h1.trans h⟩

private lemma classSumFun_conjAct {n : ℕ} (d g : G n) (v : MonoidAlgebra ℂ (G n)) :
    classSumFun d (conjAct g v) = classSumFun d v := by
  classical
  unfold classSumFun
  simp_rw [coeff_conjAct]
  let e : G n ≃ G n :=
    { toFun := fun σ => g⁻¹ * σ * g
      invFun := fun τ => g * τ * g⁻¹
      left_inv := fun σ => by group
      right_inv := fun τ => by group }
  refine Finset.sum_equiv e ?_ ?_
  · intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]
    exact (isConj_conj_iff g σ d).symm
  · intro σ _
    rfl

private lemma classSumFun_conjApplyV {n : ℕ} (d : G n) (e : MonoidAlgebra ℂ (G n)) (v : V n) :
    classSumFun d (conjApplyV e v).1 = aug e * classSumFun d v.1 := by
  have hcoe : (conjApplyV e v).1 = ∑ g : G n, e.coeff g • conjAct g v.1 := by
    simp [conjApplyV, conjActV]
  rw [hcoe, classSumFun_sum]
  simp_rw [classSumFun_smul, classSumFun_conjAct, ← Finset.sum_mul]
  rfl

private lemma fixed_coeff_eq_of_isConj {n : ℕ} (v : V n) (hv : ∀ g : G n, conjActV g v = v)
    {σ d : G n} (h : IsConj σ d) :
    v.1.coeff σ = v.1.coeff d := by
  rw [isConj_iff] at h
  obtain ⟨g, hg⟩ := h
  have hact := congrArg (fun x : V n => x.1.coeff σ) (hv g⁻¹)
  rw [show (conjActV g⁻¹ v).1 = conjAct g⁻¹ v.1 from rfl, coeff_conjAct, inv_inv, hg] at hact
  exact hact.symm

private lemma classSumFun_ne_zero_of_fixed {n : ℕ} (v : V n)
    (hv : ∀ g : G n, conjActV g v = v) (hne : v ≠ 0) :
    ∃ d : G n, classSumFun d v.1 ≠ 0 := by
  classical
  have h1 : v.1 ≠ 0 := fun h => hne (Subtype.ext h)
  have hex : ∃ d : G n, v.1.coeff d ≠ 0 := by
    by_contra! hall
    apply h1
    ext d
    exact hall d
  obtain ⟨d, hd⟩ := hex
  refine ⟨d, ?_⟩
  unfold classSumFun
  have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : G n => IsConj σ d), v.1.coeff σ = v.1.coeff d := by
    intro σ hσ
    exact fixed_coeff_eq_of_isConj v hv (Finset.mem_filter.mp hσ).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hmem : d ∈ Finset.univ.filter (fun σ : G n => IsConj σ d) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ d, IsConj.refl d⟩
  have hpos : 0 < (Finset.univ.filter (fun σ : G n => IsConj σ d)).card :=
    Finset.card_pos.mpr ⟨d, hmem⟩
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') hd

private lemma aug_ne_zero_of_fixed_gen {n : ℕ} (b : V n) (e : MonoidAlgebra ℂ (G n))
    (hfix : ∀ g : G n, conjActV g b = b) (hb : b ≠ 0)
    (hgen : (∃ v : V n, conjApplyV e v = b) ∨ conjApplyV e b ≠ 0) :
    aug e ≠ 0 := by
  rcases hgen with ⟨v, hv⟩ | hne
  · obtain ⟨d, hd⟩ := classSumFun_ne_zero_of_fixed b hfix hb
    intro h0
    apply hd
    rw [← hv, classSumFun_conjApplyV, h0, zero_mul]
  · rw [conjApplyV_fixed e b hfix] at hne
    intro h0
    rw [h0, zero_smul] at hne
    exact hne rfl

private def classSum {n : ℕ} (d : G n) (hd : isDerangement d) : V n :=
  by
    classical
    refine ⟨∑ σ ∈ Finset.univ.filter (fun σ : G n => IsConj σ d),
      MonoidAlgebra.single σ (1 : ℂ), ?_⟩
    rw [mem_V_iff]
    intro σ hσ
    rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hσ
    have hmem : σ ∈ Finset.univ.filter (fun τ : G n => IsConj τ d) := by
      by_contra hnot
      apply hσ
      refine Finset.sum_eq_zero fun τ hτ => ?_
      have hne : τ ≠ σ := fun heq => hnot (heq ▸ hτ)
      simp [hne]
    have hconj : IsConj σ d := (Finset.mem_filter.mp hmem).2
    rw [isConj_iff] at hconj
    obtain ⟨g, hg⟩ := hconj
    intro a ha
    apply hd (g a)
    have h1 := congrArg (fun p : G n => p (g a)) hg
    simp [Equiv.Perm.mul_apply, ha] at h1
    exact h1.symm

private lemma classSum_coeff {n : ℕ} (d : G n) (hd : isDerangement d) (σ : G n) :
    (classSum d hd).1.coeff σ = if IsConj σ d then 1 else 0 := by
  classical
  change (∑ τ ∈ Finset.univ.filter (fun τ : G n => IsConj τ d),
    MonoidAlgebra.single τ (1 : ℂ)).coeff σ = _
  rw [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : IsConj σ d
  · rw [if_pos h, Finset.sum_eq_single σ]
    · simp
    · intro τ _ hne
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, h⟩) hnot
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    have hne : τ ≠ σ := fun heq => h (heq ▸ (Finset.mem_filter.mp hτ).2)
    simp [hne]

private lemma classSum_fixed {n : ℕ} (d : G n) (hd : isDerangement d) (g : G n) :
    conjActV g (classSum d hd) = classSum d hd := by
  apply Subtype.ext
  ext σ
  change (conjAct g (classSum d hd).1).coeff σ = (classSum d hd).1.coeff σ
  rw [coeff_conjAct, classSum_coeff, classSum_coeff]
  simp only [isConj_conj_iff]

private lemma classSum_ne_zero {n : ℕ} (d : G n) (hd : isDerangement d) :
    classSum d hd ≠ 0 := by
  intro h0
  have hc := congrArg (fun x : V n => x.1.coeff d) h0
  rw [classSum_coeff, if_pos (IsConj.refl d)] at hc
  simp at hc

private lemma aug_classSum_ne_zero {n : ℕ} (d : G n) (hd : isDerangement d) :
    aug (classSum d hd).1 ≠ 0 := by
  classical
  have haug : aug (classSum d hd).1 =
      ((Finset.univ.filter (fun σ : G n => IsConj σ d)).card : ℂ) := by
    simp [aug, classSum_coeff]
  rw [haug]
  have hmem : d ∈ Finset.univ.filter (fun σ : G n => IsConj σ d) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ d, IsConj.refl d⟩
  exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨d, hmem⟩).ne'

private lemma eq_smul_classSum_of_fixed {n : ℕ} (d : G n) (hd : isDerangement d) (v : V n)
    (hmem : v.1 ∈ VClass d) (hfix : ∀ g : G n, conjActV g v = v) :
    v = (v.1.coeff d) • classSum d hd := by
  apply Subtype.ext
  ext σ
  simp only [Submodule.coe_smul_of_tower, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul, classSum_coeff]
  by_cases h : IsConj σ d
  · rw [if_pos h, mul_one]
    exact fixed_coeff_eq_of_isConj v hfix h
  · rw [if_neg h, mul_zero]
    by_contra hne
    exact h ((mem_VClass_iff.mp hmem) σ hne).2

private def projBlock {n : ℕ} {ι κ : Type} (b : Module.Basis ι ℂ (V n)) (block : ι → κ)
    (k : κ) (v : V n) : V n :=
  by
    classical
    exact ∑ i ∈ (b.repr v).support.filter (fun i => block i = k), (b.repr v i) • b i

private lemma projBlock_mem {n : ℕ} {ι κ : Type} (b : Module.Basis ι ℂ (V n)) (block : ι → κ)
    (k : κ) (v : V n) :
    projBlock b block k v ∈ Submodule.span ℂ (b '' {i | block i = k}) := by
  classical
  unfold projBlock
  refine Submodule.sum_mem _ fun i hi => ?_
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)

open Classical in
private lemma repr_projBlock {n : ℕ} {ι κ : Type} (b : Module.Basis ι ℂ (V n)) (block : ι → κ)
    (k : κ) (v : V n) (i : ι) :
    b.repr (projBlock b block k v) i = if block i = k then b.repr v i else 0 := by
  unfold projBlock
  rw [map_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hbk : block i = k
  · rw [if_pos hbk]
    by_cases hmem : i ∈ (b.repr v).support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hmem, hbk⟩) hnot
    · have hv0 : b.repr v i = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hv0]
      refine Finset.sum_eq_zero fun j hj => ?_
      by_cases hji : j = i
      · subst hji
        exact absurd (Finset.mem_filter.mp hj).1 hmem
      · simp [hji]
  · rw [if_neg hbk]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => hbk (h ▸ (Finset.mem_filter.mp hj).2)
    simp [hji]

private lemma sum_projBlock {n : ℕ} {ι κ : Type} (b : Module.Basis ι ℂ (V n)) (block : ι → κ)
    (v : V n) :
    ∑ k ∈ (letI := Classical.decEq κ; (b.repr v).support.image block), projBlock b block k v = v := by
  classical
  unfold projBlock
  rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem block hi)]
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr v

private lemma repr_eq_zero_of_mem_block {n : ℕ} {ι κ : Type} (b : Module.Basis ι ℂ (V n))
    (block : ι → κ) {k : κ} {u : V n}
    (hu : u ∈ Submodule.span ℂ (b '' {i | block i = k})) {i : ι} (hi : block i ≠ k) :
    b.repr u i = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨j, hj, rfl⟩
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [Module.Basis.repr_self, Finsupp.single_apply, hji]
  · simp
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro c x _ hx
    simp [hx]

private lemma conjActV_projBlock {n : ℕ} {ι κ : Type} (b : Module.Basis ι ℂ (V n)) (block : ι → κ)
    (hstab : ∀ k, IsStable (Submodule.span ℂ (b '' {i | block i = k})))
    (g : G n) (k₀ : κ) (v : V n) :
    conjActV g (projBlock b block k₀ v) = projBlock b block k₀ (conjActV g v) := by
  classical
  let S : Finset κ := insert k₀ ((b.repr v).support.image block)
  have hsum : ∑ k ∈ S, projBlock b block k v = v := by
    by_cases hk0 : k₀ ∈ (b.repr v).support.image block
    · simp only [S, Finset.insert_eq_of_mem hk0]
      exact sum_projBlock b block v
    · rw [Finset.sum_insert hk0, sum_projBlock b block v]
      have h0 : projBlock b block k₀ v = 0 := by
        apply b.repr.injective
        ext i
        rw [repr_projBlock, map_zero, Finsupp.zero_apply]
        by_cases hbi : block i = k₀
        · rw [if_pos hbi]
          by_contra hne
          exact hk0 (Finset.mem_image.mpr ⟨i, Finsupp.mem_support_iff.mpr hne, hbi⟩)
        · rw [if_neg hbi]
      rw [h0, zero_add]
  apply b.repr.injective
  ext i
  rw [repr_projBlock]
  have hmem : conjActV g (projBlock b block k₀ v) ∈ Submodule.span ℂ (b '' {i | block i = k₀}) :=
    hstab k₀ g _ (projBlock_mem b block k₀ v)
  by_cases hbi : block i = k₀
  · rw [if_pos hbi]
    have hact : conjActV g v = ∑ k ∈ S, conjActV g (projBlock b block k v) := by
      rw [← conjActV_sum, hsum]
    rw [hact, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single k₀]
    · intro k _ hne
      exact repr_eq_zero_of_mem_block b block
        (hstab k g _ (projBlock_mem b block k v)) (by rw [hbi]; exact Ne.symm hne)
    · intro hnot
      exact absurd (Finset.mem_insert_self k₀ _) hnot
  · rw [if_neg hbi]
    exact repr_eq_zero_of_mem_block b block hmem hbi

private lemma exists_basis_in_fixed_block {n : ℕ} {ι κ : Type} (b : Module.Basis ι ℂ (V n))
    (block : ι → κ)
    (hirr : ∀ k, IsIrreducible (Submodule.span ℂ (b '' {i | block i = k})))
    {k : κ} {v : V n} (hfix : ∀ g : G n, conjActV g v = v)
    (hne : projBlock b block k v ≠ 0) :
    ∃ i : ι, block i = k ∧ ∃ c : ℂ, c ≠ 0 ∧ b i = c • projBlock b block k v := by
  let W := Submodule.span ℂ (b '' {i | block i = k})
  let u := projBlock b block k v
  have huW : u ∈ W := projBlock_mem b block k v
  have hufix : ∀ g : G n, conjActV g u = u := fun g => by
    rw [conjActV_projBlock b block (fun k' => (hirr k').2.1) g k v, hfix g]
  let U : Submodule ℂ (V n) := Submodule.span ℂ {u}
  have hUW : U ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huW)
  have hUstab : IsStable U := by
    intro g x hx
    rw [Submodule.mem_span_singleton] at hx ⊢
    obtain ⟨c, rfl⟩ := hx
    exact ⟨c, by rw [conjActV_smul, hufix g]⟩
  have hUne : U ≠ ⊥ := by
    intro hbot
    apply hne
    have : u ∈ (⊥ : Submodule ℂ (V n)) := hbot ▸ Submodule.subset_span (Set.mem_singleton u)
    simpa using this
  have hUeq : U = W := ((hirr k).2.2 U hUW hUstab).resolve_left hUne
  have hnonempty : ∃ i : ι, block i = k := by
    by_contra! hemp
    apply (hirr k).1
    have hset : b '' {i | block i = k} = ∅ := by
      ext x
      simp [hemp]
    simp [hset]
  obtain ⟨i, hi⟩ := hnonempty
  have hbi : b i ∈ U := hUeq.symm ▸ Submodule.subset_span ⟨i, hi, rfl⟩
  rw [Submodule.mem_span_singleton] at hbi
  obtain ⟨c, hc⟩ := hbi
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    exact b.ne_zero i hc.symm
  exact ⟨i, hi, c, hc0, hc.symm⟩

private lemma exists_cycle_trivial_basis {n : ℕ} {ι κ : Type} (b : Module.Basis ι ℂ (V n))
    (block : ι → κ) (rep : κ → G n)
    (hblocks : ∀ k, isDerangement (rep k) ∧
      IsIrreducible (Submodule.span ℂ (b '' {i | block i = k})) ∧
      ∀ v ∈ Submodule.span ℂ (b '' {i | block i = k}),
        (v : MonoidAlgebra ℂ (G n)) ∈ VClass (rep k))
    (d : G n) (hd : isDerangement d) :
    ∃ i : ι, IsConj (rep (block i)) d ∧ ∃ c : ℂ, c ≠ 0 ∧ b i = c • classSum d hd := by
  classical
  let cd := classSum d hd
  have hsum := sum_projBlock b block cd
  have hcoeff : (∑ k ∈ (b.repr cd).support.image block, (projBlock b block k cd).1.coeff d) = 1 := by
    have h1 : (∑ k ∈ (b.repr cd).support.image block, projBlock b block k cd).1.coeff d = 1 := by
      rw [hsum, classSum_coeff, if_pos (IsConj.refl d)]
    simpa [Submodule.coe_sum, MonoidAlgebra.coeff_sum] using h1
  have hexk : ∃ k ∈ (b.repr cd).support.image block, (projBlock b block k cd).1.coeff d ≠ 0 := by
    by_contra! hall
    have h0 : (∑ k ∈ (b.repr cd).support.image block, (projBlock b block k cd).1.coeff d) = 0 :=
      Finset.sum_eq_zero hall
    rw [hcoeff] at h0
    exact one_ne_zero h0
  obtain ⟨k, _, hkcoeff⟩ := hexk
  have hkne : projBlock b block k cd ≠ 0 := by
    intro h0
    apply hkcoeff
    simp [h0]
  have huVClass : (projBlock b block k cd).1 ∈ VClass (rep k) :=
    (hblocks k).2.2 _ (projBlock_mem b block k cd)
  have hconj : IsConj d (rep k) := (mem_VClass_iff.mp huVClass d hkcoeff).2
  have huVClass_d : (projBlock b block k cd).1 ∈ VClass d := by
    rw [mem_VClass_iff]
    intro σ hσ
    have hmem := mem_VClass_iff.mp huVClass σ hσ
    exact ⟨hmem.1, hmem.2.trans hconj.symm⟩
  have hufix : ∀ g : G n, conjActV g (projBlock b block k cd) = projBlock b block k cd := fun g => by
    rw [conjActV_projBlock b block (fun k' => (hblocks k').2.1.2.1) g k cd, classSum_fixed]
  have huEq : projBlock b block k cd = ((projBlock b block k cd).1.coeff d) • cd :=
    eq_smul_classSum_of_fixed d hd _ huVClass_d hufix
  obtain ⟨i, hi, c, hc0, hbi⟩ := exists_basis_in_fixed_block b block
    (fun k' => (hblocks k').2.1) (classSum_fixed d hd) hkne
  refine ⟨i, ?_, c * (projBlock b block k cd).1.coeff d, mul_ne_zero hc0 hkcoeff, ?_⟩
  · rw [hi]
    exact hconj.symm
  · rw [hbi]
    conv_lhs => rw [huEq]
    rw [smul_smul]

private def der1 (n : ℕ) (hn : 4 ≤ n) : G n where
  toFun i := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    ext
    dsimp
    by_cases h : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt h]
      have h1 : i.1 + 1 + n - 1 = i.1 + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · have hi : i.1 = n - 1 := by omega
      have h1 : i.1 + 1 = n := by omega
      rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega), hi]
  right_inv i := by
    ext
    dsimp
    by_cases h : i.1 = 0
    · rw [h, zero_add]
      have hm : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have h1 : n - 1 + 1 = n := by omega
      rw [h1, Nat.mod_self]
    · have h1 : i.1 + n - 1 = (i.1 - 1) + n := by omega
      rw [h1, Nat.add_mod_right]
      have hm : (i.1 - 1) % n = i.1 - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have h2 : i.1 - 1 + 1 = i.1 := by omega
      rw [h2, Nat.mod_eq_of_lt i.2]

private lemma isDerangement_der1 (n : ℕ) (hn : 4 ≤ n) : isDerangement (der1 n hn) := by
  intro a ha
  have hval := congrArg Fin.val ha
  dsimp [der1] at hval
  by_cases h : a.1 + 1 < n
  · rw [Nat.mod_eq_of_lt h] at hval
    omega
  · have h1 : a.1 + 1 = n := by omega
    rw [h1, Nat.mod_self] at hval
    omega

private lemma der1_sq_no_fixed (n : ℕ) (hn : 4 ≤ n) (a : Fin n) :
    (der1 n hn * der1 n hn) a ≠ a := by
  intro ha
  have hval := congrArg Fin.val ha
  dsimp [der1, Equiv.Perm.mul_apply] at hval
  by_cases h1 : a.1 + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at hval
    by_cases h2 : a.1 + 2 < n
    · have h3 : a.1 + 1 + 1 = a.1 + 2 := by omega
      rw [h3, Nat.mod_eq_of_lt h2] at hval
      omega
    · have h3 : a.1 + 1 + 1 = n := by omega
      rw [h3, Nat.mod_self] at hval
      omega
  · have h2 : a.1 + 1 = n := by omega
    rw [h2, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hval
    omega

private def der2 (n : ℕ) (hn : 4 ≤ n) : G n where
  toFun i :=
    if i.1 = 0 then ⟨1, by omega⟩
    else if i.1 = 1 then ⟨0, by omega⟩
    else if h : i.1 + 1 < n then ⟨i.1 + 1, h⟩
    else ⟨2, by omega⟩
  invFun i :=
    if i.1 = 0 then ⟨1, by omega⟩
    else if i.1 = 1 then ⟨0, by omega⟩
    else if i.1 = 2 then ⟨n - 1, by omega⟩
    else ⟨i.1 - 1, by omega⟩
  left_inv i := by
    rcases i with ⟨k, hk⟩
    ext
    dsimp only
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases h1 : k = 1
      · subst h1; simp
      · by_cases h2 : k + 1 < n
        · simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte, Fin.val_mk]
          have hne2 : k + 1 ≠ 2 := by omega
          simp [h0, hne2]
        · simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte, Fin.val_mk]
          have hne0 : (2 : ℕ) ≠ 0 := by omega
          have hne1 : (2 : ℕ) ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceIte, Fin.val_mk]
          omega
  right_inv i := by
    rcases i with ⟨k, hk⟩
    ext
    dsimp only
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases h1 : k = 1
      · subst h1; simp
      · by_cases h2 : k = 2
        · subst h2
          have hne0' : (2 : ℕ) ≠ 0 := by omega
          have hne1' : (2 : ℕ) ≠ 1 := by omega
          simp only [hne0', hne1', ↓reduceIte, Fin.val_mk]
          have hne0 : n - 1 ≠ 0 := by omega
          have hne1 : n - 1 ≠ 1 := by omega
          have hnot : ¬ (n - 1 + 1 < n) := by omega
          simp [hne0, hne1, hnot]
        · simp only [h0, h1, h2, ↓reduceIte, Fin.val_mk]
          have hne0 : k - 1 ≠ 0 := by omega
          have hne1 : k - 1 ≠ 1 := by omega
          have hlt : k - 1 + 1 < n := by omega
          simp only [hne0, hne1, hlt, ↓reduceIte, ↓reduceDIte, Fin.val_mk]
          omega

private lemma isDerangement_der2 (n : ℕ) (hn : 4 ≤ n) : isDerangement (der2 n hn) := by
  rintro ⟨k, hk⟩ ha
  have hval := congrArg Fin.val ha
  dsimp only [der2, Equiv.coe_fn_mk] at hval
  by_cases h0 : k = 0
  · subst h0; simp at hval
  · by_cases h1 : k = 1
    · subst h1; simp at hval
    · by_cases h2 : k + 1 < n
      · simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte, Fin.val_mk] at hval
        omega
      · simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte, Fin.val_mk] at hval
        omega

private lemma der2_sq_zero (n : ℕ) (hn : 4 ≤ n) :
    (der2 n hn * der2 n hn) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  ext
  simp [der2, Equiv.Perm.mul_apply]

private lemma not_isConj_der1_der2 (n : ℕ) (hn : 4 ≤ n) :
    ¬ IsConj (der1 n hn) (der2 n hn) := by
  intro h
  rw [isConj_iff] at h
  obtain ⟨g, hg⟩ := h
  have hsq : g * (der1 n hn * der1 n hn) * g⁻¹ = der2 n hn * der2 n hn := by
    calc
      g * (der1 n hn * der1 n hn) * g⁻¹ = (g * der1 n hn * g⁻¹) * (g * der1 n hn * g⁻¹) := by group
      _ = der2 n hn * der2 n hn := by rw [hg]
  have h0 := congrArg (fun p : G n => p ⟨0, by omega⟩) hsq
  rw [der2_sq_zero n hn] at h0
  have hfix : (der1 n hn * der1 n hn) (g⁻¹ ⟨0, by omega⟩) = g⁻¹ ⟨0, by omega⟩ := by
    apply g.injective
    simpa [Equiv.Perm.mul_apply] using h0
  exact der1_sq_no_fixed n hn (g⁻¹ ⟨0, by omega⟩) hfix

private lemma not_weakGen_of_ge_four {n : ℕ} (hn : 4 ≤ n) :
    ¬ HasWeakGeneratorOrthogonalBasis n := by
  classical
  rintro ⟨ι, κ, b, block, e, hirr, horth, hgen⟩
  let d₁ := der1 n hn
  let d₂ := der2 n hn
  have hd₁ := isDerangement_der1 n hn
  have hd₂ := isDerangement_der2 n hn
  have hnc := not_isConj_der1_der2 n hn
  let c₁ := classSum d₁ hd₁
  let c₂ := classSum d₂ hd₂
  have hc₁ne : c₁ ≠ 0 := classSum_ne_zero d₁ hd₁
  have hc₂ne : c₂ ≠ 0 := classSum_ne_zero d₂ hd₂
  have hex1 : ∃ k₁ : κ, projBlock b block k₁ c₁ ≠ 0 := by
    by_contra! hall
    apply hc₁ne
    rw [← sum_projBlock b block c₁]
    exact Finset.sum_eq_zero fun k _ => hall k
  obtain ⟨k₁, hk₁⟩ := hex1
  have hex2 : ∃ k₂ : κ, k₂ ≠ k₁ ∧ (projBlock b block k₂ c₁ ≠ 0 ∨ projBlock b block k₂ c₂ ≠ 0) := by
    by_contra! hall
    have hc₁W : c₁ ∈ Submodule.span ℂ (b '' {i | block i = k₁}) := by
      rw [← sum_projBlock b block c₁]
      refine Submodule.sum_mem _ fun k _ => ?_
      by_cases hkk : k = k₁
      · subst hkk
        exact projBlock_mem b block k c₁
      · rw [(hall k hkk).1]
        exact Submodule.zero_mem _
    have hc₂W : c₂ ∈ Submodule.span ℂ (b '' {i | block i = k₁}) := by
      rw [← sum_projBlock b block c₂]
      refine Submodule.sum_mem _ fun k _ => ?_
      by_cases hkk : k = k₁
      · subst hkk
        exact projBlock_mem b block k c₂
      · rw [(hall k hkk).2]
        exact Submodule.zero_mem _
    let U : Submodule ℂ (V n) := Submodule.span ℂ {c₁}
    have hUW : U ≤ Submodule.span ℂ (b '' {i | block i = k₁}) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc₁W)
    have hUstab : IsStable U := by
      intro g x hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      obtain ⟨r, rfl⟩ := hx
      exact ⟨r, by rw [conjActV_smul, classSum_fixed]⟩
    have hUne : U ≠ ⊥ := by
      intro hbot
      apply hc₁ne
      have : c₁ ∈ (⊥ : Submodule ℂ (V n)) := hbot ▸ Submodule.subset_span (Set.mem_singleton c₁)
      simpa using this
    have hUeq : U = Submodule.span ℂ (b '' {i | block i = k₁}) :=
      ((hirr k₁).2.2 U hUW hUstab).resolve_left hUne
    have hc₂U : c₂ ∈ U := hUeq.symm ▸ hc₂W
    rw [Submodule.mem_span_singleton] at hc₂U
    obtain ⟨r, hr⟩ := hc₂U
    have hd₂c := congrArg (fun x : V n => x.1.coeff d₂) hr
    have hnotconj : ¬ IsConj d₂ d₁ := fun h => hnc h.symm
    change (r • c₁).1.coeff d₂ = c₂.1.coeff d₂ at hd₂c
    rw [Submodule.coe_smul_of_tower, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      classSum_coeff, classSum_coeff, if_neg hnotconj, if_pos (IsConj.refl d₂), mul_zero] at hd₂c
    exact zero_ne_one hd₂c
  obtain ⟨k₂, hk₂ne, hk₂⟩ := hex2
  obtain ⟨i₁, hi₁, r₁, hr₁, hbi₁⟩ :=
    exists_basis_in_fixed_block b block hirr (classSum_fixed d₁ hd₁) hk₁
  have hb₁fix : ∀ g : G n, conjActV g (b i₁) = b i₁ := fun g => by
    rw [hbi₁, conjActV_smul, conjActV_projBlock b block (fun k => (hirr k).2.1), classSum_fixed]
  obtain ⟨i₂, hi₂, hb₂fix⟩ : ∃ i₂ : ι, block i₂ = k₂ ∧ ∀ g : G n, conjActV g (b i₂) = b i₂ := by
    rcases hk₂ with h2 | h2
    · obtain ⟨i₂, hi₂, r₂, _, hbi₂⟩ :=
        exists_basis_in_fixed_block b block hirr (classSum_fixed d₁ hd₁) h2
      exact ⟨i₂, hi₂, fun g => by
        rw [hbi₂, conjActV_smul, conjActV_projBlock b block (fun k => (hirr k).2.1), classSum_fixed]⟩
    · obtain ⟨i₂, hi₂, r₂, _, hbi₂⟩ :=
        exists_basis_in_fixed_block b block hirr (classSum_fixed d₂ hd₂) h2
      exact ⟨i₂, hi₂, fun g => by
        rw [hbi₂, conjActV_smul, conjActV_projBlock b block (fun k => (hirr k).2.1), classSum_fixed]⟩
  have hij : i₁ ≠ i₂ := fun h => hk₂ne (by rw [← hi₂, ← h, hi₁])
  have ha₁ : aug (e i₁) ≠ 0 := aug_ne_zero_of_fixed_gen (b i₁) (e i₁) hb₁fix (b.ne_zero i₁) (hgen i₁)
  have ha₂ : aug (e i₂) ≠ 0 := aug_ne_zero_of_fixed_gen (b i₂) (e i₂) hb₂fix (b.ne_zero i₂) (hgen i₂)
  have hmul : aug (e i₁ * e i₂) = 0 := by
    rw [horth i₁ i₂ hij, aug_zero]
  rw [aug_mul] at hmul
  exact mul_ne_zero ha₁ ha₂ hmul

private lemma not_crossCycleGen_of_ge_four {n : ℕ} (hn : 4 ≤ n) :
    ¬ HasCrossCycleGeneratorOrthogonalBasis n := by
  rintro ⟨ι, κ, b, block, rep, e, hblocks, horth, hgen⟩
  let d₁ := der1 n hn
  let d₂ := der2 n hn
  have hd₁ := isDerangement_der1 n hn
  have hd₂ := isDerangement_der2 n hn
  have hnc := not_isConj_der1_der2 n hn
  obtain ⟨i₁, hc₁, r₁, _, hbi₁⟩ := exists_cycle_trivial_basis b block rep hblocks d₁ hd₁
  obtain ⟨i₂, hc₂, r₂, _, hbi₂⟩ := exists_cycle_trivial_basis b block rep hblocks d₂ hd₂
  have hnot : ¬ IsConj (rep (block i₁)) (rep (block i₂)) := fun h =>
    hnc (hc₁.symm.trans (h.trans hc₂))
  have hb₁fix : ∀ g : G n, conjActV g (b i₁) = b i₁ := fun g => by
    rw [hbi₁, conjActV_smul, classSum_fixed]
  have hb₂fix : ∀ g : G n, conjActV g (b i₂) = b i₂ := fun g => by
    rw [hbi₂, conjActV_smul, classSum_fixed]
  have ha₁ : aug (e i₁) ≠ 0 := aug_ne_zero_of_fixed_gen (b i₁) (e i₁) hb₁fix (b.ne_zero i₁) (hgen i₁)
  have ha₂ : aug (e i₂) ≠ 0 := aug_ne_zero_of_fixed_gen (b i₂) (e i₂) hb₂fix (b.ne_zero i₂) (hgen i₂)
  have hmul : aug (e i₁ * e i₂) = 0 := by
    rw [horth i₁ i₂ hnot, aug_zero]
  rw [aug_mul] at hmul
  exact mul_ne_zero ha₁ ha₂ hmul

private lemma not_crossCycleMul_of_ge_four {n : ℕ} (hn : 4 ≤ n) :
    ¬ HasCrossCycleMulOrthogonalBasis n := by
  rintro ⟨ι, κ, b, block, rep, hblocks, horth⟩
  let d₁ := der1 n hn
  let d₂ := der2 n hn
  have hd₁ := isDerangement_der1 n hn
  have hd₂ := isDerangement_der2 n hn
  have hnc := not_isConj_der1_der2 n hn
  obtain ⟨i₁, hc₁, r₁, hr₁, hbi₁⟩ := exists_cycle_trivial_basis b block rep hblocks d₁ hd₁
  obtain ⟨i₂, hc₂, r₂, hr₂, hbi₂⟩ := exists_cycle_trivial_basis b block rep hblocks d₂ hd₂
  have hnot : ¬ IsConj (rep (block i₁)) (rep (block i₂)) := fun h =>
    hnc (hc₁.symm.trans (h.trans hc₂))
  have ha₁ : aug (b i₁).1 ≠ 0 := by
    rw [hbi₁, Submodule.coe_smul_of_tower, aug_smul]
    exact mul_ne_zero hr₁ (aug_classSum_ne_zero d₁ hd₁)
  have ha₂ : aug (b i₂).1 ≠ 0 := by
    rw [hbi₂, Submodule.coe_smul_of_tower, aug_smul]
    exact mul_ne_zero hr₂ (aug_classSum_ne_zero d₂ hd₂)
  have hmul : aug ((b i₁).1 * (b i₂).1) = 0 := by
    rw [horth i₁ i₂ hnot, aug_zero]
  rw [aug_mul] at hmul
  exact mul_ne_zero ha₁ ha₂ hmul

private lemma crossCycleMul_of_mul {n : ℕ} (h : HasMulOrthogonalBasis n) :
    HasCrossCycleMulOrthogonalBasis n := by
  obtain ⟨ι, κ, b, block, hblocks, horth⟩ := h
  choose rep hrep using fun k => (hblocks k).2
  refine ⟨ι, κ, b, block, rep, fun k => ⟨(hrep k).1, (hblocks k).1, (hrep k).2⟩, ?_⟩
  intro i j hnc
  have hij : i ≠ j := fun heq => hnc (heq ▸ IsConj.refl _)
  exact horth i j hij

private lemma weakGen_of_strong {n : ℕ} (h : HasStrongGeneratorOrthogonalBasis n) :
    HasWeakGeneratorOrthogonalBasis n := by
  obtain ⟨ι, κ, b, block, e, hblocks, _, horth, hproj⟩ := h
  refine ⟨ι, κ, b, block, e, fun k => (hblocks k).1, horth, fun i => Or.inl ⟨b i, ?_⟩⟩
  rw [hproj i (b i), Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]

private lemma crossCycleGen_of_strong {n : ℕ} (h : HasStrongGeneratorOrthogonalBasis n) :
    HasCrossCycleGeneratorOrthogonalBasis n := by
  obtain ⟨ι, κ, b, block, e, hblocks, _, horth, hproj⟩ := h
  choose rep hrep using fun k => (hblocks k).2
  refine ⟨ι, κ, b, block, rep, e, fun k => ⟨(hrep k).1, (hblocks k).1, (hrep k).2⟩, ?_, ?_⟩
  · intro i j hnc
    exact horth i j (fun heq => hnc (heq ▸ IsConj.refl _))
  · intro i
    exact Or.inl ⟨b i, by rw [hproj i (b i), Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]⟩

private lemma isIrreducible_span_singleton {n : ℕ} (u : V n) (hu : u ≠ 0)
    (hstab : IsStable (Submodule.span ℂ {u})) :
    IsIrreducible (Submodule.span ℂ {u}) := by
  refine ⟨?_, hstab, ?_⟩
  · intro hbot
    apply hu
    have : u ∈ (⊥ : Submodule ℂ (V n)) := hbot ▸ Submodule.subset_span (Set.mem_singleton u)
    simpa using this
  · intro U hUW _
    by_cases hbot : U = ⊥
    · exact Or.inl hbot
    · right
      refine le_antisymm hUW ?_
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hex : ∃ x ∈ U, x ≠ 0 := by
        by_contra! hall
        apply hbot
        rw [eq_bot_iff]
        intro x hx
        simp [hall x hx]
      obtain ⟨x, hxU, hx0⟩ := hex
      have hxW : x ∈ Submodule.span ℂ {u} := hUW hxU
      rw [Submodule.mem_span_singleton] at hxW
      obtain ⟨c, rfl⟩ := hxW
      have hc0 : c ≠ 0 := fun h => hx0 (by simp [h])
      have hmem := Submodule.smul_mem U c⁻¹ hxU
      simpa [smul_smul, inv_mul_cancel₀ hc0] using hmem

private lemma strongGen_and_mul_zero :
    HasStrongGeneratorOrthogonalBasis 0 ∧ HasMulOrthogonalBasis 0 := by
  have hd : isDerangement (1 : G 0) := fun a => Fin.elim0 a
  let v0 : V 0 := ⟨MonoidAlgebra.single (1 : G 0) (1 : ℂ), Submodule.subset_span ⟨1, hd, rfl⟩⟩
  have hv0_eq : ∀ v : V 0, v = (v.1.coeff 1) • v0 := by
    intro v
    apply Subtype.ext
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro σ
    have hσ : σ = 1 := Subsingleton.elim σ 1
    subst hσ
    simp [v0]
  have hli : LinearIndependent ℂ (fun _ : Unit => v0) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf u
    have h1 := congrArg (fun x : V 0 => x.1.coeff 1) hf
    simpa [v0] using h1
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (fun _ : Unit => v0)) := by
    intro v _
    rw [hv0_eq v]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  let b : Module.Basis Unit ℂ (V 0) := Module.Basis.mk hli hsp
  have hb_apply : b () = v0 := by simp [b]
  have hb_repr : ∀ v : V 0, b.repr v () = v.1.coeff 1 := by
    intro v
    have h := b.sum_repr v
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hb_apply] at h
    have hc := congrArg (fun x : V 0 => x.1.coeff 1) h
    simpa [v0] using hc
  have hblock : ∀ k : Unit, IsCycleIrreducible (Submodule.span ℂ (b '' {i | (fun _ : Unit => ()) i = k})) := by
    intro k
    have hset : b '' {i | (fun _ : Unit => ()) i = k} = {v0} := by
      ext x
      simp [hb_apply]
    rw [hset]
    refine ⟨isIrreducible_span_singleton v0 ?_ ?_, 1, hd, ?_⟩
    · intro h0
      have hc := congrArg (fun x : V 0 => x.1.coeff 1) h0
      simp [v0] at hc
    · intro g x hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      obtain ⟨c, rfl⟩ := hx
      refine ⟨c, ?_⟩
      apply Subtype.ext
      have hg : g = 1 := Subsingleton.elim g 1
      subst hg
      simp [conjActV, v0, conjAct_single]
    · intro x hx
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, ⟨hd, IsConj.refl 1⟩, rfl⟩)
  constructor
  · refine ⟨Unit, Unit, b, fun _ => (), fun _ => MonoidAlgebra.single (1 : G 0) (1 : ℂ),
      hblock, ?_, ?_, ?_⟩
    · intro _
      simp [MonoidAlgebra.single_mul_single]
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    · intro i v
      cases i
      rw [hb_repr v, hb_apply, ← hv0_eq v]
      apply Subtype.ext
      simp only [conjApplyV, conjActV, conjAct, Finset.univ_unique, Finset.sum_singleton,
        Submodule.coe_smul_of_tower]
      have h1 : (1 : G 0) = default := Subsingleton.elim _ _
      rw [← h1]
      simp [← MonoidAlgebra.one_def]
  · refine ⟨Unit, Unit, b, fun _ => (), hblock, ?_⟩
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij

private lemma strongGen_and_mul_one :
    HasStrongGeneratorOrthogonalBasis 1 ∧ HasMulOrthogonalBasis 1 := by
  have hsub : Subsingleton (V 1) := by
    refine ⟨fun u v => Subtype.ext ?_⟩
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro σ
    have hnd : ¬ isDerangement σ := fun h => h 0 (Subsingleton.elim (σ 0) 0)
    have hu0 : u.1.coeff σ = 0 := by_contra fun hne => hnd (mem_V_iff.mp u.2 σ hne)
    have hv0 : v.1.coeff σ = 0 := by_contra fun hne => hnd (mem_V_iff.mp v.2 σ hne)
    rw [hu0, hv0]
  have hli : LinearIndependent ℂ (PEmpty.elim : PEmpty → V 1) := linearIndependent_empty_type
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (PEmpty.elim : PEmpty → V 1)) := by
    intro v _
    have hv0 : v = 0 := Subsingleton.elim v 0
    rw [hv0]
    exact Submodule.zero_mem _
  let b : Module.Basis PEmpty ℂ (V 1) := Module.Basis.mk hli hsp
  constructor
  · exact ⟨PEmpty, PEmpty, b, PEmpty.elim, PEmpty.elim, fun k => k.elim,
      fun i => i.elim, fun i => i.elim, fun i => i.elim⟩
  · exact ⟨PEmpty, PEmpty, b, PEmpty.elim, fun k => k.elim, fun i => i.elim⟩

private lemma isDerangement_two_iff (σ : G 2) :
    isDerangement σ ↔ σ = Equiv.swap (0 : Fin 2) 1 := by
  constructor
  · intro h
    ext i
    fin_cases i
    · have h0 := h 0
      have : σ 0 = 0 ∨ σ 0 = 1 := by omega
      rcases this with h' | h'
      · exact absurd h' h0
      · simp [h']
    · have h1 := h 1
      have : σ 1 = 0 ∨ σ 1 = 1 := by omega
      rcases this with h' | h'
      · simp [h']
      · exact absurd h' h1
  · rintro rfl a
    fin_cases a <;> decide

private lemma strongGen_and_mul_two :
    HasStrongGeneratorOrthogonalBasis 2 ∧ HasMulOrthogonalBasis 2 := by
  let s : G 2 := Equiv.swap (0 : Fin 2) 1
  have hs : isDerangement s := (isDerangement_two_iff s).mpr rfl
  let v0 : V 2 := ⟨MonoidAlgebra.single s (1 : ℂ), Submodule.subset_span ⟨s, hs, rfl⟩⟩
  have hv0_eq : ∀ v : V 2, v = (v.1.coeff s) • v0 := by
    intro v
    apply Subtype.ext
    ext σ
    by_cases hσ : σ = s
    · subst hσ
      simp [v0]
    · have hv0 : v.1.coeff σ = 0 := by_contra fun hne =>
        hσ ((isDerangement_two_iff σ).mp (mem_V_iff.mp v.2 σ hne))
      simp [v0, hv0, Ne.symm hσ]
  have hli : LinearIndependent ℂ (fun _ : Unit => v0) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf u
    have h1 := congrArg (fun x : V 2 => x.1.coeff s) hf
    simpa [v0] using h1
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (fun _ : Unit => v0)) := by
    intro v _
    rw [hv0_eq v]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  let b : Module.Basis Unit ℂ (V 2) := Module.Basis.mk hli hsp
  have hb_apply : b () = v0 := by simp [b]
  have hb_repr : ∀ v : V 2, b.repr v () = v.1.coeff s := by
    intro v
    have h := b.sum_repr v
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hb_apply] at h
    have hc := congrArg (fun x : V 2 => x.1.coeff s) h
    simpa [v0] using hc
  have hconj_s : ∀ g : G 2, g * s * g⁻¹ = s := by decide
  have hblock : ∀ k : Unit, IsCycleIrreducible (Submodule.span ℂ (b '' {i | (fun _ : Unit => ()) i = k})) := by
    intro k
    have hset : b '' {i | (fun _ : Unit => ()) i = k} = {v0} := by
      ext x
      simp [hb_apply]
    rw [hset]
    refine ⟨isIrreducible_span_singleton v0 ?_ ?_, s, hs, ?_⟩
    · intro h0
      have hc := congrArg (fun x : V 2 => x.1.coeff s) h0
      simp [v0] at hc
    · intro g x hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      obtain ⟨c, rfl⟩ := hx
      refine ⟨c, ?_⟩
      apply Subtype.ext
      simp [conjActV, v0, conjAct_single, hconj_s g]
    · intro x hx
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨s, ⟨hs, IsConj.refl s⟩, rfl⟩)
  constructor
  · refine ⟨Unit, Unit, b, fun _ => (), fun _ => MonoidAlgebra.single (1 : G 2) (1 : ℂ),
      hblock, ?_, ?_, ?_⟩
    · intro _
      simp [MonoidAlgebra.single_mul_single]
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    · intro i v
      cases i
      rw [hb_repr v, hb_apply, ← hv0_eq v]
      apply Subtype.ext
      have h1 : (conjApplyV (MonoidAlgebra.single (1 : G 2) (1 : ℂ)) v).1 = conjAct 1 v.1 := by
        simp only [conjApplyV, conjActV, Submodule.coe_sum, Submodule.coe_smul_of_tower]
        rw [Finset.sum_eq_single (1 : G 2)]
        · simp
        · intro g _ hne
          simp [hne.symm]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      rw [h1]
      ext σ
      rw [coeff_conjAct]
      simp
  · refine ⟨Unit, Unit, b, fun _ => (), hblock, ?_⟩
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij

private def σ₃ : G 3 := Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2

private lemma isDerangement_three_iff (τ : G 3) :
    isDerangement τ ↔ τ = σ₃ ∨ τ = σ₃⁻¹ := by
  unfold isDerangement
  revert τ
  decide

private lemma isConj_σ₃_inv : IsConj σ₃⁻¹ σ₃ := by
  rw [isConj_iff]
  exact ⟨Equiv.swap (0 : Fin 3) 1, by decide⟩

private lemma σ₃_ne_inv : σ₃ ≠ σ₃⁻¹ := by decide

private lemma conj_σ₃_cases (g : G 3) :
    (Equiv.Perm.sign g = 1 ∧ g * σ₃ * g⁻¹ = σ₃ ∧ g * σ₃⁻¹ * g⁻¹ = σ₃⁻¹) ∨
    (Equiv.Perm.sign g = -1 ∧ g * σ₃ * g⁻¹ = σ₃⁻¹ ∧ g * σ₃⁻¹ * g⁻¹ = σ₃) := by
  revert g
  decide

private lemma card_G3 : Fintype.card (G 3) = 6 := by decide

private lemma sum_sign_G3 : (∑ g : G 3, ((Equiv.Perm.sign g : ℤ) : ℂ)) = 0 := by
  have hZ : (∑ g : G 3, (Equiv.Perm.sign g : ℤ)) = 0 := by decide
  exact_mod_cast hZ

private lemma strongGen_three : HasStrongGeneratorOrthogonalBasis 3 := by
  have hσ : isDerangement σ₃ := (isDerangement_three_iff σ₃).mpr (Or.inl rfl)
  have hσ' : isDerangement σ₃⁻¹ := (isDerangement_three_iff σ₃⁻¹).mpr (Or.inr rfl)
  let s₁ : V 3 := ⟨MonoidAlgebra.single σ₃ (1 : ℂ), Submodule.subset_span ⟨σ₃, hσ, rfl⟩⟩
  let s₂ : V 3 := ⟨MonoidAlgebra.single σ₃⁻¹ (1 : ℂ), Submodule.subset_span ⟨σ₃⁻¹, hσ', rfl⟩⟩
  let vp : V 3 := s₁ + s₂
  let vm : V 3 := s₁ - s₂
  have hvp_fix : ∀ g : G 3, conjActV g vp = vp := by
    intro g
    apply Subtype.ext
    rcases conj_σ₃_cases g with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · simp [vp, s₁, s₂, conjActV, conjAct_add, conjAct_single, h1, h2]
    · simp [vp, s₁, s₂, conjActV, conjAct_add, conjAct_single, h1, h2, add_comm]
  have hvm_act : ∀ g : G 3, conjActV g vm = ((Equiv.Perm.sign g : ℤ) : ℂ) • vm := by
    intro g
    apply Subtype.ext
    rcases conj_σ₃_cases g with ⟨hsgn, h1, h2⟩ | ⟨hsgn, h1, h2⟩
    · simp [vm, s₁, s₂, conjActV, conjAct_sub, conjAct_single, h1, h2, hsgn]
    · simp [vm, s₁, s₂, conjActV, conjAct_sub, conjAct_single, h1, h2, hsgn]
  have hvp_coeff_1 : vp.1.coeff σ₃ = 1 := by simp [vp, s₁, s₂, σ₃_ne_inv.symm]
  have hvp_coeff_2 : vp.1.coeff σ₃⁻¹ = 1 := by simp [vp, s₁, s₂, σ₃_ne_inv]
  have hvm_coeff_1 : vm.1.coeff σ₃ = 1 := by simp [vm, s₁, s₂, σ₃_ne_inv.symm]
  have hvm_coeff_2 : vm.1.coeff σ₃⁻¹ = -1 := by simp [vm, s₁, s₂, σ₃_ne_inv]
  have hv_decomp : ∀ v : V 3,
      v = ((v.1.coeff σ₃ + v.1.coeff σ₃⁻¹) / 2) • vp +
          ((v.1.coeff σ₃ - v.1.coeff σ₃⁻¹) / 2) • vm := by
    intro v
    apply Subtype.ext
    ext τ
    by_cases h1 : τ = σ₃
    · subst h1
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, MonoidAlgebra.coeff_add,
        MonoidAlgebra.coeff_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        hvp_coeff_1, hvm_coeff_1]
      ring
    · by_cases h2 : τ = σ₃⁻¹
      · subst h2
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, MonoidAlgebra.coeff_add,
          MonoidAlgebra.coeff_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          hvp_coeff_2, hvm_coeff_2]
        ring
      · have hv0 : v.1.coeff τ = 0 := by_contra fun hne => by
          have := (isDerangement_three_iff τ).mp (mem_V_iff.mp v.2 τ hne)
          rcases this with rfl | rfl <;> contradiction
        have hvp0 : vp.1.coeff τ = 0 := by
          simp [vp, s₁, s₂, Ne.symm h1, Ne.symm h2]
        have hvm0 : vm.1.coeff τ = 0 := by
          simp [vm, s₁, s₂, Ne.symm h1, Ne.symm h2]
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, MonoidAlgebra.coeff_add,
          MonoidAlgebra.coeff_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          hv0, hvp0, hvm0, mul_zero, add_zero]
  let f : Bool → V 3 := fun i => if i then vm else vp
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c false • vp + c true • vm = 0 := by
      rw [Fintype.sum_bool, add_comm] at hc
      exact hc
    have h1 := congrArg (fun x : V 3 => x.1.coeff σ₃) hsum
    have h2 := congrArg (fun x : V 3 => x.1.coeff σ₃⁻¹) hsum
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, MonoidAlgebra.coeff_add,
      MonoidAlgebra.coeff_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Submodule.coe_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      hvp_coeff_1, hvp_coeff_2, hvm_coeff_1, hvm_coeff_2] at h1 h2
    intro i
    cases i
    · linear_combination (h1 + h2) / 2
    · linear_combination (h1 - h2) / 2
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    intro v _
    rw [hv_decomp v]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨false, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨true, rfl⟩)
  let b : Module.Basis Bool ℂ (V 3) := Module.Basis.mk hli hsp
  have hbf : b false = vp := by simp [b, f]
  have hbt : b true = vm := by simp [b, f]
  have hvp_ne : vp ≠ 0 := by
    intro h0
    have hc := congrArg (fun x : V 3 => x.1.coeff σ₃) h0
    simp [vp, s₁, s₂, σ₃_ne_inv.symm] at hc
  have hvm_ne : vm ≠ 0 := by
    intro h0
    have hc := congrArg (fun x : V 3 => x.1.coeff σ₃) h0
    simp [vm, s₁, s₂, σ₃_ne_inv.symm] at hc
  have hVClass_all : ∀ v : V 3, v.1 ∈ VClass σ₃ := by
    intro v
    rw [mem_VClass_iff]
    intro τ hτ
    have hd := mem_V_iff.mp v.2 τ hτ
    refine ⟨hd, ?_⟩
    rcases (isDerangement_three_iff τ).mp hd with rfl | rfl
    · exact IsConj.refl σ₃
    · exact isConj_σ₃_inv
  have hblocks : ∀ k : Bool, IsCycleIrreducible (Submodule.span ℂ (b '' {i | id i = k})) := by
    intro k
    have hset : b '' {i | id i = k} = {b k} := by
      ext x
      simp
    rw [hset]
    refine ⟨?_, σ₃, hσ, fun v _ => hVClass_all v⟩
    cases k
    · rw [hbf]
      refine isIrreducible_span_singleton vp hvp_ne ?_
      intro g x hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c, by rw [conjActV_smul, hvp_fix g]⟩
    · rw [hbt]
      refine isIrreducible_span_singleton vm hvm_ne ?_
      intro g x hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c * ((Equiv.Perm.sign g : ℤ) : ℂ), by
        rw [conjActV_smul, hvm_act g, smul_smul]⟩
  let ep : MonoidAlgebra ℂ (G 3) := (1 / 6 : ℂ) • ∑ g : G 3, MonoidAlgebra.single g (1 : ℂ)
  let em : MonoidAlgebra ℂ (G 3) :=
    (1 / 6 : ℂ) • ∑ g : G 3, MonoidAlgebra.single g ((Equiv.Perm.sign g : ℤ) : ℂ)
  let e : Bool → MonoidAlgebra ℂ (G 3) := fun i => if i then em else ep
  have hep_coeff : ∀ g : G 3, ep.coeff g = 1 / 6 := by
    intro g
    simp [ep, MonoidAlgebra.coeff_sum]
  have hem_coeff : ∀ g : G 3, em.coeff g = (1 / 6 : ℂ) * ((Equiv.Perm.sign g : ℤ) : ℂ) := by
    intro g
    simp only [em, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum, Finsupp.smul_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
    congr 1
    rw [Finset.sum_eq_single g]
    · simp
    · intro h _ hne
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hep_sq : ep * ep = ep := by
    dsimp only [ep]
    rw [smul_mul_smul_comm, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, mul_one]
    have hshift : ∀ g : G 3,
        (∑ h : G 3, MonoidAlgebra.single (g * h) (1 : ℂ)) = ∑ h : G 3, MonoidAlgebra.single h (1 : ℂ) :=
      fun g => Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, card_G3]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    norm_num
  have hem_sq : em * em = em := by
    dsimp only [em]
    rw [smul_mul_smul_comm, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
    have hshift : ∀ g : G 3,
        (∑ h : G 3, MonoidAlgebra.single (g * h)
          (((Equiv.Perm.sign g : ℤ) : ℂ) * ((Equiv.Perm.sign h : ℤ) : ℂ))) =
        ∑ h : G 3, MonoidAlgebra.single h ((Equiv.Perm.sign h : ℤ) : ℂ) := by
      intro g
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
      simp [map_mul, Units.val_mul, Int.cast_mul]
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, card_G3]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    norm_num
  have hep_em : ep * em = 0 := by
    dsimp only [ep, em]
    rw [smul_mul_smul_comm, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
    ext τ
    simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_zero,
      MonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.single_apply, Finsupp.zero_apply, smul_eq_mul]
    have hinner : ∀ g : G 3,
        (∑ h : G 3, if g * h = τ then ((Equiv.Perm.sign h : ℤ) : ℂ) else 0) =
        ((Equiv.Perm.sign (g⁻¹ * τ) : ℤ) : ℂ) := by
      intro g
      rw [Finset.sum_eq_single (g⁻¹ * τ)]
      · simp
      · intro h _ hne
        have : g * h ≠ τ := fun heq => hne (by rw [← heq]; group)
        simp [this]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner]
    have hsum0 : (∑ g : G 3, ((Equiv.Perm.sign (g⁻¹ * τ) : ℤ) : ℂ)) = 0 := by
      let eqv : G 3 ≃ G 3 :=
        { toFun := fun g => g⁻¹ * τ
          invFun := fun h => τ * h⁻¹
          left_inv := fun g => by group
          right_inv := fun h => by group }
      calc
        (∑ g : G 3, ((Equiv.Perm.sign (g⁻¹ * τ) : ℤ) : ℂ)) =
            ∑ h : G 3, ((Equiv.Perm.sign h : ℤ) : ℂ) :=
          Fintype.sum_equiv eqv _ _ fun _ => rfl
        _ = 0 := sum_sign_G3
    rw [hsum0, mul_zero]
  have hem_ep : em * ep = 0 := by
    dsimp only [ep, em]
    rw [smul_mul_smul_comm, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, mul_one]
    ext τ
    simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_zero,
      MonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.single_apply, Finsupp.zero_apply, smul_eq_mul]
    have hinner : ∀ g : G 3,
        (∑ h : G 3, if g * h = τ then ((Equiv.Perm.sign g : ℤ) : ℂ) else 0) =
        ((Equiv.Perm.sign g : ℤ) : ℂ) := by
      intro g
      rw [Finset.sum_eq_single (g⁻¹ * τ)]
      · simp
      · intro h _ hne
        have : g * h ≠ τ := fun heq => hne (by rw [← heq]; group)
        simp [this]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner, sum_sign_G3, mul_zero]
  have hproj_vp_ep : conjApplyV ep vp = vp := by
    simp only [conjApplyV, hep_coeff, hvp_fix, Finset.sum_const, Finset.card_univ, card_G3]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hc : ((6 : ℕ) : ℂ) * (1 / 6 : ℂ) = 1 := by norm_num
    rw [hc, one_smul]
  have hproj_vm_ep : conjApplyV ep vm = 0 := by
    simp only [conjApplyV, hep_coeff, hvm_act, smul_smul, ← Finset.sum_smul, ← Finset.mul_sum,
      sum_sign_G3, mul_zero, zero_smul]
  have hproj_vp_em : conjApplyV em vp = 0 := by
    simp only [conjApplyV, hem_coeff, hvp_fix, ← Finset.sum_smul, ← Finset.mul_sum,
      sum_sign_G3, mul_zero, zero_smul]
  have hproj_vm_em : conjApplyV em vm = vm := by
    have hsq1 : ∀ g : G 3, ((Equiv.Perm.sign g : ℤ) : ℂ) * ((Equiv.Perm.sign g : ℤ) : ℂ) = 1 := by
      intro g
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]
    simp only [conjApplyV, hem_coeff, hvm_act, smul_smul, mul_assoc, hsq1, mul_one,
      Finset.sum_const, Finset.card_univ, card_G3]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hc : ((6 : ℕ) : ℂ) * (1 / 6 : ℂ) = 1 := by norm_num
    rw [hc, one_smul]
  refine ⟨Bool, Bool, b, id, e, hblocks, ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact hep_sq
    · exact hem_sq
  · intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact hep_em
    · exact hem_ep
    · exact absurd rfl hij
  · intro i v
    have hsum : v = b.repr v false • vp + b.repr v true • vm := by
      have h := b.sum_repr v
      rw [Fintype.sum_bool, hbf, hbt, add_comm] at h
      exact h.symm
    cases i
    · change conjApplyV ep v = b.repr v false • b false
      conv_lhs => rw [hsum]
      rw [conjApplyV_add, conjApplyV_smul, conjApplyV_smul, hproj_vp_ep, hproj_vm_ep,
        smul_zero, add_zero, hbf]
    · change conjApplyV em v = b.repr v true • b true
      conv_lhs => rw [hsum]
      rw [conjApplyV_add, conjApplyV_smul, conjApplyV_smul, hproj_vp_em, hproj_vm_em,
        smul_zero, zero_add, hbt]

private lemma not_mul_three : ¬ HasMulOrthogonalBasis 3 := by
  classical
  rintro ⟨ι, κ, b, block, hblocks, horth⟩
  have hσ : isDerangement σ₃ := (isDerangement_three_iff σ₃).mpr (Or.inl rfl)
  have hσ' : isDerangement σ₃⁻¹ := (isDerangement_three_iff σ₃⁻¹).mpr (Or.inr rfl)
  let s₁ : V 3 := ⟨MonoidAlgebra.single σ₃ (1 : ℂ), Submodule.subset_span ⟨σ₃, hσ, rfl⟩⟩
  let s₂ : V 3 := ⟨MonoidAlgebra.single σ₃⁻¹ (1 : ℂ), Submodule.subset_span ⟨σ₃⁻¹, hσ', rfl⟩⟩
  let vp : V 3 := s₁ + s₂
  let vm : V 3 := s₁ - s₂
  have hvp_fix : ∀ g : G 3, conjActV g vp = vp := by
    intro g
    apply Subtype.ext
    rcases conj_σ₃_cases g with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · simp [vp, s₁, s₂, conjActV, conjAct_add, conjAct_single, h1, h2]
    · simp [vp, s₁, s₂, conjActV, conjAct_add, conjAct_single, h1, h2, add_comm]
  have hvm_act : ∀ g : G 3, conjActV g vm = ((Equiv.Perm.sign g : ℤ) : ℂ) • vm := by
    intro g
    apply Subtype.ext
    rcases conj_σ₃_cases g with ⟨hsgn, h1, h2⟩ | ⟨hsgn, h1, h2⟩
    · simp [vm, s₁, s₂, conjActV, conjAct_sub, conjAct_single, h1, h2, hsgn]
    · simp [vm, s₁, s₂, conjActV, conjAct_sub, conjAct_single, h1, h2, hsgn]
  have hvp_ne : vp ≠ 0 := by
    intro h0
    have hc := congrArg (fun x : V 3 => x.1.coeff σ₃) h0
    simp [vp, s₁, s₂, σ₃_ne_inv.symm] at hc
  have hvm_ne : vm ≠ 0 := by
    intro h0
    have hc := congrArg (fun x : V 3 => x.1.coeff σ₃) h0
    simp [vm, s₁, s₂, σ₃_ne_inv.symm] at hc
  have hirr : ∀ k, IsIrreducible (Submodule.span ℂ (b '' {i | block i = k})) :=
    fun k => (hblocks k).1
  have hex1 : ∃ k₁ : κ, projBlock b block k₁ vp ≠ 0 := by
    by_contra! hall
    apply hvp_ne
    rw [← sum_projBlock b block vp]
    exact Finset.sum_eq_zero fun k _ => hall k
  obtain ⟨k₁, hk₁⟩ := hex1
  obtain ⟨i₁, hi₁, c₁, hc₁, hbi₁⟩ := exists_basis_in_fixed_block b block hirr hvp_fix hk₁
  have hex2 : ∃ k₂ : κ, projBlock b block k₂ vm ≠ 0 := by
    by_contra! hall
    apply hvm_ne
    rw [← sum_projBlock b block vm]
    exact Finset.sum_eq_zero fun k _ => hall k
  obtain ⟨k₂, hk₂⟩ := hex2
  let u₂ := projBlock b block k₂ vm
  have hu₂_act : ∀ g : G 3, conjActV g u₂ = ((Equiv.Perm.sign g : ℤ) : ℂ) • u₂ := fun g => by
    rw [conjActV_projBlock b block (fun k => (hirr k).2.1) g k₂ vm, hvm_act g]
    apply b.repr.injective
    ext i
    rw [repr_projBlock, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, repr_projBlock]
    split_ifs <;> simp
  let U₂ : Submodule ℂ (V 3) := Submodule.span ℂ {u₂}
  have hU₂W : U₂ ≤ Submodule.span ℂ (b '' {i | block i = k₂}) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (projBlock_mem b block k₂ vm))
  have hU₂stab : IsStable U₂ := by
    intro g x hx
    rw [Submodule.mem_span_singleton] at hx ⊢
    obtain ⟨c, rfl⟩ := hx
    exact ⟨c * ((Equiv.Perm.sign g : ℤ) : ℂ), by rw [conjActV_smul, hu₂_act g, smul_smul]⟩
  have hU₂ne : U₂ ≠ ⊥ := by
    intro hbot
    apply hk₂
    have : u₂ ∈ (⊥ : Submodule ℂ (V 3)) := hbot ▸ Submodule.subset_span (Set.mem_singleton u₂)
    simpa using this
  have hU₂eq : U₂ = Submodule.span ℂ (b '' {i | block i = k₂}) :=
    ((hirr k₂).2.2 U₂ hU₂W hU₂stab).resolve_left hU₂ne
  have hne₂ : ∃ i : ι, block i = k₂ := by
    by_contra! hemp
    apply (hirr k₂).1
    have hset : b '' {i | block i = k₂} = ∅ := by ext x; simp [hemp]
    simp [hset]
  obtain ⟨i₂, hi₂⟩ := hne₂
  have hbi₂U : b i₂ ∈ U₂ := hU₂eq.symm ▸ Submodule.subset_span ⟨i₂, hi₂, rfl⟩
  rw [Submodule.mem_span_singleton] at hbi₂U
  obtain ⟨c₂, hc₂eq⟩ := hbi₂U
  have hc₂ : c₂ ≠ 0 := fun h => b.ne_zero i₂ (by rw [← hc₂eq, h, zero_smul])
  have hbi₁_fix : ∀ g : G 3, conjActV g (b i₁) = b i₁ := fun g => by
    rw [hbi₁, conjActV_smul, conjActV_projBlock b block (fun k => (hirr k).2.1), hvp_fix]
  have hbi₂_act : ∀ g : G 3, conjActV g (b i₂) = ((Equiv.Perm.sign g : ℤ) : ℂ) • b i₂ := fun g => by
    rw [← hc₂eq, conjActV_smul, hu₂_act g, smul_comm]
  have hswap_neg : conjActV (Equiv.swap (0 : Fin 3) 1) (b i₂) = - b i₂ := by
    have hsgn : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
    rw [hbi₂_act, hsgn]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    module
  have hij : i₁ ≠ i₂ := by
    intro heq
    subst heq
    have h1 := hbi₁_fix (Equiv.swap (0 : Fin 3) 1)
    rw [hswap_neg] at h1
    have h2 : (2 : ℂ) • b i₁ = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h1.symm
    have : b i₁ = 0 := by
      have := congrArg (fun x : V 3 => (2 : ℂ)⁻¹ • x) h2
      simpa [smul_smul] using this
    exact b.ne_zero i₁ this
  have hbi₁_vp : ∃ r₁ : ℂ, r₁ ≠ 0 ∧ b i₁ = r₁ • vp := by
    have hcoef : (b i₁).1.coeff σ₃ = (b i₁).1.coeff σ₃⁻¹ :=
      fixed_coeff_eq_of_isConj (b i₁) hbi₁_fix isConj_σ₃_inv.symm
    have heq : b i₁ = ((b i₁).1.coeff σ₃) • vp := by
      apply Subtype.ext
      ext τ
      by_cases h1 : τ = σ₃
      · subst h1
        simp [vp, s₁, s₂, σ₃_ne_inv.symm]
      · by_cases h2 : τ = σ₃⁻¹
        · subst h2
          simp [vp, s₁, s₂, σ₃_ne_inv, hcoef]
        · have hv0 : (b i₁).1.coeff τ = 0 := by_contra fun hne => by
            rcases (isDerangement_three_iff τ).mp (mem_V_iff.mp (b i₁).2 τ hne) with rfl | rfl <;>
              contradiction
          simp [vp, s₁, s₂, hv0, Ne.symm h1, Ne.symm h2]
    refine ⟨(b i₁).1.coeff σ₃, ?_, heq⟩
    intro h0
    rw [h0, zero_smul] at heq
    exact b.ne_zero i₁ heq
  have hbi₂_vm : ∃ r₂ : ℂ, r₂ ≠ 0 ∧ b i₂ = r₂ • vm := by
    have hsw : (Equiv.swap (0 : Fin 3) 1)⁻¹ * σ₃ * Equiv.swap (0 : Fin 3) 1 = σ₃⁻¹ := by decide
    have hcoef : (b i₂).1.coeff σ₃⁻¹ = -(b i₂).1.coeff σ₃ := by
      have hact := congrArg (fun x : V 3 => x.1.coeff σ₃) hswap_neg
      rw [show (conjActV (Equiv.swap (0 : Fin 3) 1) (b i₂)).1 =
        conjAct (Equiv.swap (0 : Fin 3) 1) (b i₂).1 from rfl, coeff_conjAct, hsw] at hact
      simpa using hact
    have heq : b i₂ = ((b i₂).1.coeff σ₃) • vm := by
      apply Subtype.ext
      ext τ
      by_cases h1 : τ = σ₃
      · subst h1
        simp [vm, s₁, s₂, σ₃_ne_inv.symm]
      · by_cases h2 : τ = σ₃⁻¹
        · subst h2
          simp [vm, s₁, s₂, σ₃_ne_inv, hcoef]
        · have hv0 : (b i₂).1.coeff τ = 0 := by_contra fun hne => by
            rcases (isDerangement_three_iff τ).mp (mem_V_iff.mp (b i₂).2 τ hne) with rfl | rfl <;>
              contradiction
          simp [vm, s₁, s₂, hv0, Ne.symm h1, Ne.symm h2]
    refine ⟨(b i₂).1.coeff σ₃, ?_, heq⟩
    intro h0
    rw [h0, zero_smul] at heq
    exact b.ne_zero i₂ heq
  obtain ⟨r₁, hr₁, h1⟩ := hbi₁_vp
  obtain ⟨r₂, hr₂, h2⟩ := hbi₂_vm
  have hprod : vp.1 * vm.1 = MonoidAlgebra.single σ₃⁻¹ (1 : ℂ) - MonoidAlgebra.single σ₃ (1 : ℂ) := by
    have hsq1 : σ₃ * σ₃ = σ₃⁻¹ := by decide
    have hsq2 : σ₃⁻¹ * σ₃⁻¹ = σ₃ := by decide
    simp only [vp, vm, s₁, s₂, Submodule.coe_add, Submodule.coe_sub, mul_sub, add_mul,
      MonoidAlgebra.single_mul_single, one_mul, hsq1, hsq2, mul_inv_cancel, inv_mul_cancel]
    abel
  have h0 := horth i₁ i₂ hij
  rw [h1, h2, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    smul_mul_smul_comm, hprod] at h0
  have hc := congrArg (fun x : MonoidAlgebra ℂ (G 3) => x.coeff σ₃) h0
  simp [σ₃_ne_inv.symm] at hc
  rcases hc with rfl | rfl <;> contradiction

private lemma all_derangements_conj_le_three {n : ℕ} (hn : n ≤ 3) {d₁ d₂ : G n}
    (hd₁ : isDerangement d₁) (hd₂ : isDerangement d₂) :
    IsConj d₁ d₂ := by
  interval_cases n
  · rw [Subsingleton.elim d₁ d₂]
  · exact absurd (hd₁ 0 (Subsingleton.elim (d₁ 0) 0)) id
  · rw [(isDerangement_two_iff d₁).mp hd₁, (isDerangement_two_iff d₂).mp hd₂]
  · rcases (isDerangement_three_iff d₁).mp hd₁ with rfl | rfl <;>
    rcases (isDerangement_three_iff d₂).mp hd₂ with rfl | rfl
    · exact IsConj.refl _
    · exact isConj_σ₃_inv.symm
    · exact isConj_σ₃_inv
    · exact IsConj.refl _

private lemma strongGen_of_le_three {n : ℕ} (hn : n ≤ 3) :
    HasStrongGeneratorOrthogonalBasis n := by
  interval_cases n
  · exact strongGen_and_mul_zero.1
  · exact strongGen_and_mul_one.1
  · exact strongGen_and_mul_two.1
  · exact strongGen_three

private lemma crossCycleMul_of_le_three {n : ℕ} (hn : n ≤ 3) :
    HasCrossCycleMulOrthogonalBasis n := by
  obtain ⟨ι, κ, b, block, _, hblocks, _, _, _⟩ := strongGen_of_le_three hn
  choose rep hrep using fun k => (hblocks k).2
  refine ⟨ι, κ, b, block, rep, fun k => ⟨(hrep k).1, (hblocks k).1, (hrep k).2⟩, ?_⟩
  intro i j hnc
  exact absurd (all_derangements_conj_le_three hn (hrep (block i)).1 (hrep (block j)).1) hnc

private lemma mul_of_le_two {n : ℕ} (hn : n ≤ 2) :
    HasMulOrthogonalBasis n := by
  interval_cases n
  · exact strongGen_and_mul_zero.2
  · exact strongGen_and_mul_one.2
  · exact strongGen_and_mul_two.2

end

end OMA.P_mo_290603_c3

theorem OMA.solution : type_of% @OMA.S_mo_290603_c3.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    constructor
    · intro h
      by_contra hlt
      exact OMA.P_mo_290603_c3.not_weakGen_of_ge_four (by omega)
        (OMA.P_mo_290603_c3.weakGen_of_strong h)
    · exact OMA.P_mo_290603_c3.strongGen_of_le_three
  · intro n
    constructor
    · intro h
      by_contra hlt
      exact OMA.P_mo_290603_c3.not_weakGen_of_ge_four (by omega) h
    · intro hn
      exact OMA.P_mo_290603_c3.weakGen_of_strong (OMA.P_mo_290603_c3.strongGen_of_le_three hn)
  · intro n
    constructor
    · intro h
      by_contra hlt
      exact OMA.P_mo_290603_c3.not_crossCycleGen_of_ge_four (by omega) h
    · intro hn
      exact OMA.P_mo_290603_c3.crossCycleGen_of_strong (OMA.P_mo_290603_c3.strongGen_of_le_three hn)
  · intro n
    constructor
    · intro h
      by_contra hlt
      exact OMA.P_mo_290603_c3.not_crossCycleMul_of_ge_four (by omega) h
    · exact OMA.P_mo_290603_c3.crossCycleMul_of_le_three
  · intro n
    constructor
    · intro h
      by_contra hlt
      have hge3 : 3 ≤ n := by omega
      rcases eq_or_lt_of_le hge3 with rfl | hgt
      · exact OMA.P_mo_290603_c3.not_mul_three h
      · exact OMA.P_mo_290603_c3.not_crossCycleMul_of_ge_four (by omega)
          (OMA.P_mo_290603_c3.crossCycleMul_of_mul h)
    · exact OMA.P_mo_290603_c3.mul_of_le_two
