import OMAStatements.S_mo_126697_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_126697_c2

namespace OMA.P_mo_126697_c2

section Helpers

variable {R B D C E S : Type}
  [CommRing R] [CommRing B] [Algebra R B]
  [CommRing D] [Algebra R D]
  [CommRing C] [Algebra R C]
  [CommRing E] [Algebra R E]
  [CommRing S] [Algebra R S]

lemma natCast_sq_eq_zero {A : Type} [CommRing A] (p : ℕ) :
    ((p : A ⧸ (Ideal.span {(p : A)}) ^ 2) ^ 2) = 0 := by
  let I : Ideal A := Ideal.span {(p : A)}
  have hp : (p : A) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have hp2 : ((p : A) ^ 2) ∈ I ^ 2 := by
    rw [sq, sq]
    exact Ideal.mul_mem_mul hp hp
  have h := (Ideal.Quotient.eq_zero_iff_mem (I := I ^ 2)).mpr hp2
  simpa using h

lemma isUnit_of_sub_nilp {T : Type} [CommRing T] {u n : T} (hu : IsUnit u) (hn : n ^ 3 = 0) :
    IsUnit (u + n) := by
  rcases hu with ⟨v, rfl⟩
  let m : T := ↑v⁻¹ * n
  have hm : m ^ 3 = 0 := by
    change (↑v⁻¹ * n) ^ 3 = 0
    rw [mul_pow, hn, mul_zero]
  have h1 : (1 + m) * (1 - m + m ^ 2) = 1 := by
    calc (1 + m) * (1 - m + m ^ 2) = 1 + m ^ 3 := by ring
      _ = 1 := by rw [hm, add_zero]
  have h1u : IsUnit (1 + m) := ⟨⟨1 + m, 1 - m + m ^ 2, h1, by rw [mul_comm, h1]⟩, rfl⟩
  have heq : (v : T) + n = (v : T) * (1 + m) := by
    change (v : T) + n = (v : T) * (1 + ↑v⁻¹ * n)
    rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  rw [heq]
  exact v.isUnit.mul h1u

lemma isUnit_of_specialFiber {p : ℕ} (hp2 : (p : R) ^ 2 = 0)
    {d : D →ₐ[R] B} (hd : SpecialFiber p d) {x : D} (hx : IsUnit (d x)) :
    IsUnit x := by
  rcases hx with ⟨u, hu⟩
  obtain ⟨y, hy⟩ := hd.1 (↑u⁻¹ : B)
  have h0 : d (x * y - 1) = 0 := by
    rw [map_sub, map_mul, map_one, ← hu, hy, Units.mul_inv, sub_self]
  obtain ⟨z, hz⟩ := (hd.2 _).mp h0
  have hmul : x * (y * (1 - (p : D) * z)) = 1 := by
    have hxy : x * y = 1 + (p : D) * z := eq_add_of_sub_eq' hz
    have hpD : (p : D) ^ 2 = 0 := by
      have := congrArg (algebraMap R D) hp2
      simpa using this
    calc x * (y * (1 - (p : D) * z))
        = (x * y) * (1 - (p : D) * z) := by ring
      _ = (1 + (p : D) * z) * (1 - (p : D) * z) := by rw [hxy]
      _ = 1 - (p : D) ^ 2 * z ^ 2 := by ring
      _ = 1 := by rw [hpD, zero_mul, sub_zero]
  exact ⟨⟨x, y * (1 - (p : D) * z), hmul, by rw [mul_comm, hmul]⟩, rfl⟩

lemma surjective_of_specialFiber {p : ℕ} (hp2 : (p : R) ^ 2 = 0)
    {c : E →ₐ[R] B} {d : D →ₐ[R] B}
    (hc : SpecialFiber p c) (hd : SpecialFiber p d)
    (φ : E →ₐ[R] D) (hφ : d.comp φ = c) :
    Function.Surjective φ := by
  intro y
  obtain ⟨x1, hx1⟩ := hc.1 (d y)
  have h01 : d (y - φ x1) = 0 := by
    rw [map_sub]
    have := AlgHom.congr_fun hφ x1
    change d (φ x1) = c x1 at this
    rw [this, hx1, sub_self]
  obtain ⟨y1, hy1⟩ := (hd.2 _).mp h01
  obtain ⟨x2, hx2⟩ := hc.1 (d y1)
  have h02 : d (y1 - φ x2) = 0 := by
    rw [map_sub]
    have := AlgHom.congr_fun hφ x2
    change d (φ x2) = c x2 at this
    rw [this, hx2, sub_self]
  obtain ⟨y2, hy2⟩ := (hd.2 _).mp h02
  refine ⟨x1 + (p : E) * x2, ?_⟩
  have hpD : (p : D) ^ 2 = 0 := by
    have := congrArg (algebraMap R D) hp2
    simpa using this
  have h1 : y = φ x1 + (p : D) * y1 := eq_add_of_sub_eq' hy1
  have h2 : y1 = φ x2 + (p : D) * y2 := eq_add_of_sub_eq' hy2
  rw [map_add, map_mul, map_natCast, h1, h2]
  calc φ x1 + (p : D) * φ x2
      = φ x1 + (p : D) * (φ x2 + (p : D) * y2) - (p : D) ^ 2 * y2 := by ring
    _ = φ x1 + (p : D) * (φ x2 + (p : D) * y2) := by rw [hpD, zero_mul, sub_zero]

lemma injective_of_specialFiber_of_flat {p : ℕ} (hp2 : (p : R) ^ 2 = 0)
    {d : D →ₐ[R] B} {c : C →ₐ[R] B}
    (hd : SpecialFiber p d) (hc : SpecialFiber p c)
    [Module.Flat R C]
    (e : D →ₐ[R] C) (he : c.comp e = d) :
    Function.Injective e := by
  let I0 : Ideal R := Ideal.span {(p : R)}
  have hpI0 : (p : R) ∈ I0 := Ideal.subset_span (Set.mem_singleton _)
  let lft : B → D := fun b => Classical.choose (hd.1 b)
  have hlft : ∀ b, d (lft b) = b := fun b => Classical.choose_spec (hd.1 b)
  have hmul_eq : ∀ (r : I0) (x y : D), d x = d y → (r : R) • x = (r : R) • y := by
    intro r x y hxy
    have h0 : d (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨z, hz⟩ := (hd.2 _).mp h0
    have hr : (r : R) ∈ Ideal.span {(p : R)} := r.2
    rw [Ideal.mem_span_singleton] at hr
    rcases hr with ⟨t, ht⟩
    have : (r : R) • (x - y) = 0 := by
      rw [Algebra.smul_def, ht, hz, map_mul]
      change algebraMap R D (p : R) * algebraMap R D t * ((p : D) * z) = 0
      rw [map_natCast]
      have hpD : (p : D) ^ 2 = 0 := by
        have := congrArg (algebraMap R D) hp2
        simpa using this
      calc (p : D) * algebraMap R D t * ((p : D) * z)
          = algebraMap R D t * (p : D) ^ 2 * z := by ring
        _ = 0 := by rw [hpD, mul_zero, zero_mul]
    exact sub_eq_zero.mp (by rw [← smul_sub, this])
  let βbil : I0 →ₗ[R] C →ₗ[R] D :=
    { toFun := fun r =>
        { toFun := fun y => (r : R) • lft (c y)
          map_add' := fun y1 y2 => by
            rw [← smul_add]
            exact hmul_eq r _ _ (by rw [hlft, map_add, map_add, hlft, hlft])
          map_smul' := fun s y => by
            simp only [RingHom.id_apply]
            rw [smul_comm]
            exact hmul_eq r _ _ (by rw [hlft, map_smul, map_smul, hlft]) }
      map_add' := fun r1 r2 => by
        ext y; simp [add_smul]
      map_smul' := fun s r => by
        ext y; simp [mul_smul] }
  let β : TensorProduct R I0 C →ₗ[R] D := TensorProduct.lift βbil
  have hβ_tmul : ∀ (r : I0) (y : C), β (TensorProduct.tmul R r y) = (r : R) • lft (c y) :=
    fun r y => rfl
  let μ : TensorProduct R I0 C →ₗ[R] C :=
    (TensorProduct.lid R C).toLinearMap.comp (LinearMap.rTensor C I0.subtype)
  have hμ_inj : Function.Injective μ :=
    (TensorProduct.lid R C).injective.comp
      (Module.Flat.rTensor_preserves_injective_linearMap I0.subtype Subtype.val_injective)
  intro x1 x2 hx
  have hx0 : e (x1 - x2) = 0 := by rw [map_sub, hx, sub_self]
  have hd0 : d (x1 - x2) = 0 := by
    have := AlgHom.congr_fun he (x1 - x2)
    change c (e (x1 - x2)) = d (x1 - x2) at this
    rw [← this, hx0, map_zero]
  obtain ⟨x', hx'⟩ := (hd.2 _).mp hd0
  have hpx' : (p : C) * e x' = 0 := by
    have : e ((p : D) * x') = 0 := by rw [← hx', hx0]
    simpa [map_mul, map_natCast] using this
  let pr : I0 := ⟨(p : R), hpI0⟩
  have hμ0 : μ (TensorProduct.tmul R pr (e x')) = 0 := by
    change (p : R) • e x' = 0
    rw [Algebra.smul_def, map_natCast, hpx']
  have ht0 : TensorProduct.tmul R pr (e x') = 0 := hμ_inj (by rw [hμ0, map_zero])
  have hβ0 : β (TensorProduct.tmul R pr (e x')) = 0 := by rw [ht0, map_zero]
  rw [hβ_tmul] at hβ0
  have hcex' : c (e x') = d x' := AlgHom.congr_fun he x'
  rw [hcex'] at hβ0
  have hfinal : (pr : R) • x' = 0 := by
    rw [hmul_eq pr x' (lft (d x')) (hlft (d x')).symm, hβ0]
  have : x1 - x2 = 0 := by
    rw [hx']
    change (p : D) * x' = 0
    rw [← map_natCast (algebraMap R D) p, ← Algebra.smul_def]
    exact hfinal
  exact sub_eq_zero.mp this

lemma finiteType_of_specialFiber {p : ℕ} (hp2 : (p : R) ^ 2 = 0)
    {k : Type} [CommRing k] [Algebra R k] [Algebra k B] [IsScalarTower R k B]
    (hρ : Function.Surjective (algebraMap R k))
    [Algebra.FiniteType k B]
    {d : D →ₐ[R] B} (hd : SpecialFiber p d) :
    Algebra.FiniteType R D := by
  classical
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k B›.out
  let lft : B → D := fun b => Classical.choose (hd.1 b)
  have hlft : ∀ b, d (lft b) = b := fun b => Classical.choose_spec (hd.1 b)
  refine ⟨⟨s.image lft, ?_⟩⟩
  rw [eq_top_iff]
  intro y _
  let S : Subalgebra R D := Algebra.adjoin R (↑(s.image lft) : Set D)
  have hdS : ∀ b : B, ∃ u ∈ S, d u = b := by
    intro b
    have hb : b ∈ Algebra.adjoin k (s : Set B) := by rw [hs]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      exact ⟨lft x, Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem lft hx)), hlft x⟩
    | algebraMap c =>
      obtain ⟨r, hr⟩ := hρ c
      refine ⟨algebraMap R D r, S.algebraMap_mem r, ?_⟩
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R k B, hr]
    | add x1 x2 _ _ ih1 ih2 =>
      rcases ih1 with ⟨u1, hu1, h1⟩
      rcases ih2 with ⟨u2, hu2, h2⟩
      exact ⟨u1 + u2, S.add_mem hu1 hu2, by rw [map_add, h1, h2]⟩
    | mul x1 x2 _ _ ih1 ih2 =>
      rcases ih1 with ⟨u1, hu1, h1⟩
      rcases ih2 with ⟨u2, hu2, h2⟩
      exact ⟨u1 * u2, S.mul_mem hu1 hu2, by rw [map_mul, h1, h2]⟩
  obtain ⟨u1, hu1, h1⟩ := hdS (d y)
  have hd01 : d (y - u1) = 0 := by rw [map_sub, h1, sub_self]
  obtain ⟨y1, hy1⟩ := (hd.2 (y - u1)).mp hd01
  obtain ⟨u2, hu2, h2⟩ := hdS (d y1)
  have hd02 : d (y1 - u2) = 0 := by rw [map_sub, h2, sub_self]
  obtain ⟨y2, hy2⟩ := (hd.2 (y1 - u2)).mp hd02
  have hpD : (p : D) ^ 2 = 0 := by
    have := congrArg (algebraMap R D) hp2
    simpa using this
  have hyeq : y = u1 + (p : D) * u2 := by
    have hA : y = u1 + (p : D) * y1 := eq_add_of_sub_eq' hy1
    have hB : y1 = u2 + (p : D) * y2 := eq_add_of_sub_eq' hy2
    rw [hA, hB]
    calc u1 + (p : D) * (u2 + (p : D) * y2)
        = u1 + (p : D) * u2 + (p : D) ^ 2 * y2 := by ring
      _ = u1 + (p : D) * u2 := by rw [hpD, zero_mul, add_zero]
  rw [hyeq]
  exact S.add_mem hu1 (S.mul_mem (by exact_mod_cast S.natCast_mem p) hu2)

lemma span_lift_eq_top {p : ℕ} (hp2 : (p : R) ^ 2 = 0)
    {d : D →ₐ[R] B} (hd : SpecialFiber p d)
    {s : Set B} (hs : Ideal.span s = ⊤)
    (x : s → D) (hx : ∀ b : s, d (x b) = b.1) :
    Ideal.span (Set.range x) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : B) ∈ Ideal.span s := by rw [hs]; trivial
  rw [Finsupp.mem_span_iff_linearCombination] at h1
  rcases h1 with ⟨c, hc⟩
  let lft : B → D := fun b => Classical.choose (hd.1 b)
  have hlft : ∀ b, d (lft b) = b := fun b => Classical.choose_spec (hd.1 b)
  let t : D := c.sum fun b cb => lft cb * x b
  have ht_mem : t ∈ Ideal.span (Set.range x) := by
    dsimp only [t, Finsupp.sum]
    exact Ideal.sum_mem _ fun b _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨b, rfl⟩)
  have hdt : d t = 1 := by
    dsimp only [t]
    rw [map_finsuppSum]
    simp only [map_mul, hlft, hx]
    rw [← hc]
    rfl
  have hdt0 : d (t - 1) = 0 := by rw [map_sub, hdt, map_one, sub_self]
  obtain ⟨z, hz⟩ := (hd.2 (t - 1)).mp hdt0
  have hpD : (p : D) ^ 2 = 0 := by
    have := congrArg (algebraMap R D) hp2
    simpa using this
  have hmul : (1 - (p : D) * z) * t = 1 := by
    have hteq : t = 1 + (p : D) * z := eq_add_of_sub_eq' hz
    calc (1 - (p : D) * z) * t
        = (1 - (p : D) * z) * (1 + (p : D) * z) := by rw [hteq]
      _ = 1 - (p : D) ^ 2 * z ^ 2 := by ring
      _ = 1 := by rw [hpD, zero_mul, sub_zero]
  rw [← hmul]
  exact Ideal.mul_mem_left _ _ ht_mem

noncomputable def locAlgHom {p : ℕ} (hp2 : (p : R) ^ 2 = 0)
    {d : D →ₐ[R] B} (hd : SpecialFiber p d)
    (x : D) (b : B) (hxb : d x = b) :
    Localization.Away x →ₐ[R] Localization.Away b :=
  IsLocalization.liftAlgHom (M := Submonoid.powers x)
    (f := (IsScalarTower.toAlgHom R B (Localization.Away b)).comp d)
    (by
      intro ⟨y, hy⟩
      rcases hy with ⟨m, rfl⟩
      simp only [AlgHom.coe_comp, Function.comp_apply, map_pow, hxb]
      change IsUnit (algebraMap B (Localization.Away b) b ^ m)
      exact (IsLocalization.map_units (Localization.Away b) (⟨b, ⟨1, pow_one b⟩⟩ : Submonoid.powers b)).pow m)

lemma specialFiber_locAlgHom {p : ℕ} (hp2 : (p : R) ^ 2 = 0)
    {d : D →ₐ[R] B} (hd : SpecialFiber p d)
    (x : D) (b : B) (hxb : d x = b) :
    SpecialFiber p (locAlgHom hp2 hd x b hxb) := by
  let dloc := locAlgHom hp2 hd x b hxb
  have hcomp : ∀ y : D, dloc (algebraMap D (Localization.Away x) y) =
      algebraMap B (Localization.Away b) (d y) := by
    intro y
    exact IsLocalization.lift_eq _ y
  constructor
  · intro w
    obtain ⟨⟨b1, bm⟩, hbm⟩ := IsLocalization.surj (Submonoid.powers b) w
    rcases bm.2 with ⟨m, hm⟩
    obtain ⟨y1, hy1⟩ := hd.1 b1
    let xm : Submonoid.powers x := ⟨x ^ m, ⟨m, rfl⟩⟩
    let z : Localization.Away x :=
      algebraMap D (Localization.Away x) y1 *
        (IsLocalization.mk' (Localization.Away x) 1 xm)
    refine ⟨z, ?_⟩
    have hunit : IsUnit (algebraMap B (Localization.Away b) (b ^ m)) := by
      rw [map_pow]
      exact (IsLocalization.map_units (Localization.Away b) (⟨b, ⟨1, pow_one b⟩⟩ : Submonoid.powers b)).pow m
    apply hunit.mul_right_cancel
    have hlhs : dloc z * algebraMap B (Localization.Away b) (b ^ m) =
        algebraMap B (Localization.Away b) b1 := by
      rw [map_mul, hcomp, hy1]
      have hinv : dloc (IsLocalization.mk' (Localization.Away x) 1 xm) *
          algebraMap B (Localization.Away b) (b ^ m) = 1 := by
        have hdbm : algebraMap B (Localization.Away b) (b ^ m) =
            dloc (algebraMap D (Localization.Away x) (x ^ m)) := by
          rw [hcomp]
          congr 1
          rw [map_pow, hxb]
        rw [hdbm, ← map_mul]
        have hspec : IsLocalization.mk' (Localization.Away x) 1 xm *
            algebraMap D (Localization.Away x) (x ^ m) = 1 := by
          have h := IsLocalization.mk'_spec (Localization.Away x) 1 xm
          rw [map_one] at h
          exact h
        rw [hspec, map_one]
      rw [mul_assoc, hinv, mul_one]
    rw [hlhs]
    rw [← hm] at hbm
    exact hbm.symm
  · intro w
    constructor
    · intro hw0
      obtain ⟨⟨y1, xm⟩, hxm⟩ := IsLocalization.surj (Submonoid.powers x) w
      rcases xm.2 with ⟨m, hm⟩
      have hd1 : algebraMap B (Localization.Away b) (d y1) = 0 := by
        have := congrArg dloc hxm
        rw [map_mul, hw0, zero_mul, hcomp] at this
        exact this.symm
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers b)] at hd1
      rcases hd1 with ⟨⟨bk, hbk⟩, hbk0⟩
      rcases hbk with ⟨k, rfl⟩
      have hd0 : d (x ^ k * y1) = 0 := by
        rw [map_mul, map_pow, hxb]
        exact hbk0
      obtain ⟨z, hz⟩ := (hd.2 _).mp hd0
      have hxk_unit : IsUnit (algebraMap D (Localization.Away x) (x ^ k)) := by
        rw [map_pow]
        exact (IsLocalization.map_units (Localization.Away x) (⟨x, ⟨1, pow_one x⟩⟩ : Submonoid.powers x)).pow k
      have hxm_unit : IsUnit (algebraMap D (Localization.Away x) (x ^ m)) := by
        rw [map_pow]
        exact (IsLocalization.map_units (Localization.Away x) (⟨x, ⟨1, pow_one x⟩⟩ : Submonoid.powers x)).pow m
      let xkm : Submonoid.powers x := ⟨x ^ (k + m), ⟨k + m, rfl⟩⟩
      refine ⟨IsLocalization.mk' (Localization.Away x) z xkm, ?_⟩
      apply (hxk_unit.mul hxm_unit).mul_right_cancel
      have h1 : w * (algebraMap D (Localization.Away x) (x ^ k) *
          algebraMap D (Localization.Away x) (x ^ m)) =
          algebraMap D (Localization.Away x) (x ^ k * y1) := by
        rw [← hm] at hxm
        calc w * (algebraMap D _ (x ^ k) * algebraMap D _ (x ^ m))
            = (w * algebraMap D _ (x ^ m)) * algebraMap D _ (x ^ k) := by ring
          _ = algebraMap D _ y1 * algebraMap D _ (x ^ k) := by rw [hxm]
          _ = algebraMap D _ (x ^ k * y1) := by rw [← map_mul, mul_comm]
      have h2 : (p : Localization.Away x) *
          IsLocalization.mk' (Localization.Away x) z xkm *
          (algebraMap D (Localization.Away x) (x ^ k) *
            algebraMap D (Localization.Away x) (x ^ m)) =
          algebraMap D (Localization.Away x) ((p : D) * z) := by
        rw [← map_mul, ← pow_add, mul_assoc]
        have hspec : IsLocalization.mk' (Localization.Away x) z xkm *
            algebraMap D (Localization.Away x) (x ^ (k + m)) = algebraMap D _ z :=
          IsLocalization.mk'_spec (Localization.Away x) z xkm
        rw [hspec, map_mul, map_natCast]
      rw [h1, h2, hz]
    · rintro ⟨y, rfl⟩
      have hpB : (p : Localization.Away b) = 0 := by
        have h0 : (p : B) = 0 := by
          have := (hd.2 (p : D)).mpr ⟨1, by simp⟩
          simpa using this
        have := congrArg (algebraMap B (Localization.Away b)) h0
        simpa using this
      rw [map_mul, map_natCast, hpB, zero_mul]

lemma lift_standardSmooth {R k : Type} [CommRing R] [CommRing k] (p : ℕ)
    (ρ : R →+* k) (hρ_surj : Function.Surjective ρ)
    (hpk : (p : k) = 0)
    (hker_ρ : ∀ r : R, ρ r = 0 ↔ ∃ r' : R, r = (p : R) * r')
    (S : Type) [CommRing S] [Algebra k S] [Algebra R S]
    (hρS : ∀ r : R, algebraMap R S r = algebraMap k S (ρ r))
    [Algebra.IsStandardSmooth k S] :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra R E) (_ : Algebra.Smooth R E)
      (c : E →ₐ[R] S), SpecialFiber p c := by
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ :=
    Algebra.IsStandardSmooth.out (R := k) (S := S)
  letI : Finite σ := hσ
  letI : Finite ι := hι
  letI : Fintype σ := Fintype.ofFinite σ
  letI : DecidableEq σ := Classical.decEq σ
  letI : DecidableEq ι := Classical.decEq ι
  have hmap_surj : Function.Surjective (MvPolynomial.map ρ : MvPolynomial ι R →+* MvPolynomial ι k) :=
    MvPolynomial.map_surjective ρ hρ_surj
  let relR : σ → MvPolynomial ι R := fun j => Classical.choose (hmap_surj (P.relation j))
  have hrelR : ∀ j, MvPolynomial.map ρ (relR j) = P.relation j :=
    fun j => Classical.choose_spec (hmap_surj (P.relation j))
  let IR : Ideal (MvPolynomial ι R) := Ideal.span (Set.range relR)
  let T : Type := MvPolynomial ι R ⧸ IR
  let mkT : MvPolynomial ι R →ₐ[R] T := Ideal.Quotient.mkₐ R IR
  let PT_pres : Algebra.Presentation R T ι σ :=
    { val := fun i => mkT (MvPolynomial.X i)
      σ' := fun t => Classical.choose (Ideal.Quotient.mk_surjective t)
      aeval_val_σ' := by
        intro t
        have hspec := Classical.choose_spec (Ideal.Quotient.mk_surjective t)
        have haev : MvPolynomial.aeval (fun i => mkT (MvPolynomial.X i)) = mkT := by
          ext i; simp
        rw [haev]
        exact hspec
      relation := relR
      span_range_relation_eq_ker := by
        have haev : MvPolynomial.aeval (fun i => mkT (MvPolynomial.X i)) = mkT := by
          ext i; simp
        change IR = RingHom.ker (MvPolynomial.aeval (fun i => mkT (MvPolynomial.X i))).toRingHom
        rw [haev]
        change IR = RingHom.ker (Ideal.Quotient.mk IR)
        exact (Ideal.mk_ker).symm }
  let PT : Algebra.PreSubmersivePresentation R T ι σ :=
    { __ := PT_pres
      map := P.map
      map_inj := P.map_inj }
  let jac : T := PT.jacobian
  let E : Type := Localization.Away jac
  let PE_pre : Algebra.PreSubmersivePresentation R E (Unit ⊕ ι) (Unit ⊕ σ) :=
    (Algebra.PreSubmersivePresentation.localizationAway E jac).comp PT
  have hPE_jac : IsUnit PE_pre.jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.smul_def, IsUnit.mul_iff]
    constructor
    · exact IsLocalization.map_units E (⟨jac, ⟨1, pow_one jac⟩⟩ : Submonoid.powers jac)
    · rw [Algebra.PreSubmersivePresentation.localizationAway_jacobian]
      exact IsLocalization.map_units E (⟨jac, ⟨1, pow_one jac⟩⟩ : Submonoid.powers jac)
  let PE : Algebra.SubmersivePresentation R E (Unit ⊕ ι) (Unit ⊕ σ) :=
    { __ := PE_pre
      jacobian_isUnit := hPE_jac }
  have : Algebra.IsStandardSmooth R E := PE.isStandardSmooth
  let cP : MvPolynomial ι R →ₐ[R] S := MvPolynomial.aeval P.val
  have hcP_eq : ∀ F : MvPolynomial ι R, cP F = MvPolynomial.aeval P.val (MvPolynomial.map ρ F) := by
    letI : Algebra R k := ρ.toAlgebra
    haveI : IsScalarTower R k S := IsScalarTower.of_algebraMap_eq hρS
    intro F
    change MvPolynomial.aeval P.val F = MvPolynomial.aeval P.val (MvPolynomial.map (algebraMap R k) F)
    rw [MvPolynomial.aeval_map_algebraMap]
  have hcP_ker : IR ≤ RingHom.ker cP.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change cP (relR j) = 0
    rw [hcP_eq, hrelR]
    exact P.aeval_val_relation j
  let cT : T →ₐ[R] S := Ideal.Quotient.liftₐ IR cP hcP_ker
  have hcT_jac : cT jac = P.jacobian := by
    rw [show jac = PT.jacobian from rfl,
      Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
      Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
      RingHom.map_det, RingHom.map_det]
    have hdet : cT.toRingHom ((algebraMap PT.Ring T).mapMatrix PT.jacobiMatrix).det =
        (cT.toRingHom.mapMatrix ((algebraMap PT.Ring T).mapMatrix PT.jacobiMatrix)).det :=
      RingHom.map_det cT.toRingHom _
    change cT.toRingHom ((algebraMap PT.Ring T).mapMatrix PT.jacobiMatrix).det = _
    rw [hdet]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
    have haev : MvPolynomial.aeval (fun i => mkT (MvPolynomial.X i)) = mkT := by
      ext k; simp
    have h1 : cT (algebraMap PT.Ring T (MvPolynomial.pderiv (P.map i) (relR j))) =
        cP (MvPolynomial.pderiv (P.map i) (relR j)) := by
      rw [PT.algebraMap_eq]
      change cT (MvPolynomial.aeval (fun i => mkT (MvPolynomial.X i)) _) = _
      rw [haev]
      rfl
    have h2 : cP (MvPolynomial.pderiv (P.map i) (relR j)) =
        MvPolynomial.aeval P.val (MvPolynomial.pderiv (P.map i) (P.relation j)) := by
      rw [hcP_eq, ← MvPolynomial.pderiv_map, hrelR]
    change cT (algebraMap PT.Ring T (MvPolynomial.pderiv (P.map i) (relR j))) =
      algebraMap P.Ring S (MvPolynomial.pderiv (P.map i) (P.relation j))
    rw [h1, h2, P.algebraMap_eq]
    rfl
  let c : E →ₐ[R] S :=
    IsLocalization.liftAlgHom (M := Submonoid.powers jac) (f := cT)
      (by
        intro ⟨y, hy⟩
        rcases hy with ⟨m, rfl⟩
        rw [map_pow, hcT_jac]
        exact P.jacobian_isUnit.pow m)
  refine ⟨E, inferInstance, inferInstance, inferInstance, c, ?_⟩
  constructor
  · intro s
    obtain ⟨F, hF⟩ := P.aeval_val_surjective s
    obtain ⟨G, hG⟩ := hmap_surj F
    refine ⟨algebraMap T E (mkT G), ?_⟩
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    change cP G = s
    rw [hcP_eq, hG, hF]
  · intro w
    constructor
    · intro hw0
      obtain ⟨⟨t, jm⟩, hjm⟩ := IsLocalization.surj (Submonoid.powers jac) w
      rcases jm.2 with ⟨m, hm⟩
      have hct : cT t = 0 := by
        have := congrArg c hjm
        rw [map_mul, hw0, zero_mul, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq] at this
        exact this.symm
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective t
      have hF0 : MvPolynomial.aeval P.val (MvPolynomial.map ρ F) = 0 := by
        rw [← hcP_eq]; exact hct
      have hFmem : MvPolynomial.map ρ F ∈ Ideal.span (Set.range P.relation) := by
        rw [P.span_range_relation_eq_ker]
        show (algebraMap P.Ring S) (MvPolynomial.map ρ F) = 0
        rw [P.algebraMap_eq]
        exact hF0
      have hspan_eq : Ideal.span (Set.range P.relation) =
          IR.map (MvPolynomial.map ρ) := by
        rw [Ideal.map_span]
        congr 1
        ext q
        simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, hrelR]
      rw [hspan_eq, Ideal.mem_map_iff_of_surjective _ hmap_surj] at hFmem
      rcases hFmem with ⟨G, hGmem, hFG⟩
      have hdiff : MvPolynomial.map ρ (F - G) = 0 := by rw [map_sub, hFG, sub_self]
      have hcoeff : ∀ d, ∃ r' : R, MvPolynomial.coeff d (F - G) = (p : R) * r' := by
        intro d
        apply (hker_ρ _).mp
        simpa [MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff d) hdiff
      choose rfun hrfun using hcoeff
      let H : MvPolynomial ι R := ∑ d ∈ (F - G).support, MvPolynomial.monomial d (rfun d)
      have hFG_eq : F - G = (p : MvPolynomial ι R) * H := by
        ext d
        rw [show (p : MvPolynomial ι R) = MvPolynomial.C (p : R) by simp,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        by_cases hd : d ∈ (F - G).support
        · rw [Finset.sum_eq_single d]
          · simp [hrfun d]
          · intro b _ hbd
            rw [MvPolynomial.coeff_monomial, if_neg hbd]
          · intro h; exact absurd hd h
        · rw [MvPolynomial.notMem_support_iff.mp hd]
          rw [Finset.sum_eq_zero]
          · simp
          · intro b hb
            have hbd : b ≠ d := fun h => hd (h ▸ hb)
            rw [MvPolynomial.coeff_monomial, if_neg hbd]
      have ht_eq : Ideal.Quotient.mk IR F = (p : T) * mkT H := by
        have hG0 : Ideal.Quotient.mk IR G = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hGmem
        calc Ideal.Quotient.mk IR F
            = Ideal.Quotient.mk IR (F - G) := by rw [map_sub, hG0, sub_zero]
          _ = Ideal.Quotient.mk IR ((p : MvPolynomial ι R) * H) := by rw [hFG_eq]
          _ = (p : T) * mkT H := by
            rw [map_mul, map_natCast]
            rfl
      have hunit : IsUnit (algebraMap T E (jac ^ m)) := by
        rw [map_pow]
        exact (IsLocalization.map_units E (⟨jac, ⟨1, pow_one jac⟩⟩ : Submonoid.powers jac)).pow m
      let jmSub : Submonoid.powers jac := ⟨jac ^ m, ⟨m, rfl⟩⟩
      refine ⟨IsLocalization.mk' E (mkT H) jmSub, ?_⟩
      apply hunit.mul_right_cancel
      rw [← hm] at hjm
      rw [hjm, ht_eq, map_mul, map_natCast, mul_assoc,
        IsLocalization.mk'_spec E (mkT H) jmSub]
    · rintro ⟨y, rfl⟩
      rw [map_mul, map_natCast]
      have hpS : (p : S) = 0 := by
        have := congrArg (algebraMap k S) hpk
        simpa using this
      rw [hpS, zero_mul]

lemma ideal_cube_eq_zero {T : Type} [CommRing T] {M : Ideal T}
    (h : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, a * b * c = 0) :
    ∀ x ∈ M ^ 3, x = 0 := by
  intro x hx
  have h3 : M ^ 3 = (M * M) * M := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]
  rw [h3] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro ab hab c hc
    refine Submodule.mul_induction_on hab ?_ ?_
    · intro a ha b hb; exact h a ha b hb c hc
    · intro u v hu hv; rw [add_mul, hu, hv, add_zero]
  · intro u v hu hv; rw [hu, hv, add_zero]

lemma ideal_cube_map_eq_zero {T U : Type} [CommRing T] [CommRing U]
    (φ : T →+* U) {M : Ideal T}
    (h : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, φ a * φ b * φ c = 0) :
    M ^ 3 ≤ RingHom.ker φ := by
  intro x hx
  change φ x = 0
  have h3 : M ^ 3 = (M * M) * M := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]
  rw [h3] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro ab hab c hc
    refine Submodule.mul_induction_on hab ?_ ?_
    · intro a ha b hb
      rw [map_mul, map_mul]
      exact h a ha b hb c hc
    · intro u v hu hv; rw [add_mul, map_add, hu, hv, add_zero]
  · intro u v hu hv; rw [map_add, hu, hv, add_zero]

lemma isNilpotent_ker_of_specialFiber {p : ℕ} (hp2 : (p : R) ^ 2 = 0)
    {c : C →ₐ[R] B} (hc : SpecialFiber p c) :
    IsNilpotent (RingHom.ker (c : C →+* B)) := by
  refine ⟨2, ?_⟩
  change RingHom.ker c.toRingHom ^ 2 = ⊥
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_bot]
  rw [sq] at hz
  have hpC2 : (p : C) ^ 2 = 0 := by
    have := congrArg (algebraMap R C) hp2
    simpa using this
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro u hu v hv
    obtain ⟨u', rfl⟩ := (hc.2 u).mp hu
    obtain ⟨v', rfl⟩ := (hc.2 v).mp hv
    calc (p : C) * u' * ((p : C) * v') = (p : C) ^ 2 * (u' * v') := by ring
      _ = 0 := by rw [hpC2, zero_mul]
  · intro u v hu hv; rw [hu, hv, add_zero]

lemma flat_of_local_lifts
    {R k B : Type} [CommRing R] [CommRing k] [CommRing B]
    [Algebra R k] [Algebra k B] [Algebra.Smooth k B] [Algebra R B] [IsScalarTower R k B]
    (p : ℕ) (hp2 : (p : R) ^ 2 = 0)
    (hpk : (p : k) = 0)
    (hρ_surj : Function.Surjective (algebraMap R k))
    (hker_ρ : RingHom.ker (algebraMap R k) = Ideal.span {(p : R)})
    {n : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] B) (hf_surj : Function.Surjective f)
    {Q : Type} [CommRing Q] [Algebra R Q]
    (mkQ : MvPolynomial (Fin n) R →ₐ[R] Q)
    (hmkQ_surj : Function.Surjective mkQ)
    (π : Q →ₐ[R] B)
    (hπ_comp : π.comp mkQ = f)
    (hkerπ_cube : ∀ q : Q, π q = 0 → q ^ 3 = 0)
    (hJ_le : ∀ {T : Type} [CommRing T] [Algebra R T] (α0 : MvPolynomial (Fin n) R →ₐ[R] T),
      (∀ y, f y = 0 → ∃ z : T, α0 y = (p : T) * z) →
      ∃ α1 : Q →ₐ[R] T, α1.comp mkQ = α0)
    (D : Subalgebra R Q)
    (d : D →ₐ[R] B)
    (hd_eq : d = π.comp D.val)
    (hd_sf : SpecialFiber p d) :
    Module.Flat R D := by
  have _ := hp2
  let ρ : R →+* k := algebraMap R k
  have hker_ρ_iff : ∀ r : R, ρ r = 0 ↔ ∃ r' : R, r = (p : R) * r' := by
    intro r
    have hmem : r ∈ RingHom.ker ρ ↔ r ∈ Ideal.span {(p : R)} := by rw [hker_ρ]
    simpa [RingHom.mem_ker, Ideal.mem_span_singleton, dvd_def] using hmem
  obtain ⟨s, hs_span, hs_std⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth k B
  let xLift : s → D := fun b => Classical.choose (hd_sf.1 b.1)
  have hxLift : ∀ b : s, d (xLift b) = b.1 := fun b => Classical.choose_spec (hd_sf.1 b.1)
  let hLift : s → MvPolynomial (Fin n) R := fun b => Classical.choose (hf_surj b.1)
  have hhLift : ∀ b : s, f (hLift b) = b.1 := fun b => Classical.choose_spec (hf_surj b.1)
  have hspan_D : Ideal.span (Set.range xLift) = ⊤ :=
    span_lift_eq_top hp2 hd_sf hs_span xLift hxLift
  rw [← RingHom.flat_algebraMap_iff]
  refine RingHom.Flat.ofLocalizationSpanTarget (algebraMap R D) (Set.range xLift) hspan_D ?_
  intro r
  have hcomp_alg : (algebraMap D (Localization.Away r.1)).comp (algebraMap R D) =
      algebraMap R (Localization.Away r.1) :=
    (IsScalarTower.algebraMap_eq R D (Localization.Away r.1)).symm
  change ((algebraMap D (Localization.Away r.1)).comp (algebraMap R D)).Flat
  rw [hcomp_alg, RingHom.flat_algebraMap_iff]
  rcases r.2 with ⟨b, hb⟩
  have hstd_b : Algebra.IsStandardSmooth k (Localization.Away b.1) := hs_std b.1 b.2
  have hρ_loc : ∀ r : R, algebraMap R (Localization.Away b.1) r =
      algebraMap k (Localization.Away b.1) (ρ r) := fun r =>
    IsScalarTower.algebraMap_apply R k (Localization.Away b.1) r
  obtain ⟨Eb, _, _, hsm_Eb, cb, hcb_sf⟩ :=
    lift_standardSmooth p ρ hρ_surj hpk hker_ρ_iff (Localization.Away b.1) hρ_loc
  haveI : Algebra.Smooth R Eb := hsm_Eb
  have hdb_eq : d r.1 = b.1 := by rw [← hb, hxLift b]
  let Db := Localization.Away r.1
  let db : Db →ₐ[R] Localization.Away b.1 :=
    locAlgHom hp2 hd_sf r.1 b.1 hdb_eq
  have hdb_sf : SpecialFiber p db :=
    specialFiber_locAlgHom hp2 hd_sf r.1 b.1 hdb_eq
  have hker_db_nilp : IsNilpotent (RingHom.ker (db : Db →+* Localization.Away b.1)) :=
    isNilpotent_ker_of_specialFiber hp2 hdb_sf
  let φ : Eb →ₐ[R] Db :=
    Algebra.FormallySmooth.liftOfSurjective cb db hdb_sf.1 hker_db_nilp
  have hφ_comp : db.comp φ = cb :=
    Algebra.FormallySmooth.comp_liftOfSurjective cb db hdb_sf.1 hker_db_nilp
  have hφ_surj : Function.Surjective φ :=
    surjective_of_specialFiber hp2 hcb_sf hdb_sf φ hφ_comp
  let qh : Q := mkQ (hLift b)
  let Qh := Localization.Away qh
  let eVar : Fin n → Eb := fun i =>
    Classical.choose (hcb_sf.1 (algebraMap B (Localization.Away b.1) (f (MvPolynomial.X i))))
  have heVar : ∀ i, cb (eVar i) = algebraMap B (Localization.Away b.1) (f (MvPolynomial.X i)) :=
    fun i => Classical.choose_spec (hcb_sf.1 (algebraMap B (Localization.Away b.1) (f (MvPolynomial.X i))))
  let α0 : MvPolynomial (Fin n) R →ₐ[R] Eb := MvPolynomial.aeval eVar
  have hα0_comp : cb.comp α0 = (IsScalarTower.toAlgHom R B (Localization.Away b.1)).comp f := by
    ext i
    change cb (α0 (MvPolynomial.X i)) = algebraMap B (Localization.Away b.1) (f (MvPolynomial.X i))
    simp [α0, heVar i]
  have hα0_K : ∀ y, f y = 0 → ∃ z : Eb, α0 y = (p : Eb) * z := by
    intro y hy
    apply (hcb_sf.2 _).mp
    have := AlgHom.congr_fun hα0_comp y
    change cb (α0 y) = algebraMap B (Localization.Away b.1) (f y) at this
    rw [this, hy, map_zero]
  obtain ⟨α1, hα1_mk⟩ := hJ_le α0 hα0_K
  have hα1_comp : cb.comp α1 = (IsScalarTower.toAlgHom R B (Localization.Away b.1)).comp π := by
    apply AlgHom.ext
    intro q
    obtain ⟨x, rfl⟩ := hmkQ_surj q
    have h1 : (cb.comp α1) (mkQ x) = (cb.comp α0) x := by
      change cb ((α1.comp mkQ) x) = cb (α0 x)
      rw [hα1_mk]
    have h2 : ((IsScalarTower.toAlgHom R B (Localization.Away b.1)).comp π) (mkQ x) =
        ((IsScalarTower.toAlgHom R B (Localization.Away b.1)).comp f) x := by
      change (IsScalarTower.toAlgHom R B (Localization.Away b.1)) ((π.comp mkQ) x) = _
      rw [hπ_comp]; rfl
    rw [h1, h2, hα0_comp]
  have hα1_qh_unit : IsUnit (α1 qh) := by
    apply isUnit_of_specialFiber hp2 hcb_sf
    have := AlgHom.congr_fun hα1_comp qh
    change cb (α1 qh) = algebraMap B (Localization.Away b.1) (π qh) at this
    rw [this]
    have hπqh : π qh = b.1 := by
      change (π.comp mkQ) (hLift b) = b.1
      rw [hπ_comp, hhLift b]
    rw [hπqh]
    exact IsLocalization.map_units (Localization.Away b.1) (⟨b.1, ⟨1, pow_one b.1⟩⟩ : Submonoid.powers b.1)
  have hαbar_units : ∀ y : Submonoid.powers qh, IsUnit (α1 y.1) := by
    intro y
    rcases y with ⟨yv, m, hm⟩
    change IsUnit (α1 yv)
    rw [← hm, map_pow]
    exact hα1_qh_unit.pow m
  let αbar : Qh →ₐ[R] Eb :=
    IsLocalization.liftAlgHom (M := Submonoid.powers qh) (f := α1) hαbar_units
  have hr_unit_Qh : IsUnit (algebraMap Q Qh r.1.1) := by
    have heq : algebraMap Q Qh r.1.1 =
        algebraMap Q Qh qh + algebraMap Q Qh (r.1.1 - qh) := by
      rw [← map_add, add_sub_cancel]
    rw [heq]
    apply isUnit_of_sub_nilp
    · exact IsLocalization.map_units Qh (⟨qh, ⟨1, pow_one qh⟩⟩ : Submonoid.powers qh)
    · have h0 : π (r.1.1 - qh) = 0 := by
        rw [map_sub]
        have h1 : π r.1.1 = b.1 := by
          rw [← hdb_eq, hd_eq]; rfl
        have h2 : π qh = b.1 := by
          change (π.comp mkQ) (hLift b) = b.1
          rw [hπ_comp, hhLift b]
        rw [h1, h2, sub_self]
      rw [← map_pow, hkerπ_cube _ h0, map_zero]
  have hj_units : ∀ y : Submonoid.powers r.1,
      IsUnit (((IsScalarTower.toAlgHom R Q Qh).comp D.val) y.1) := by
    intro y
    rcases y with ⟨yv, m, hm⟩
    change IsUnit (algebraMap Q Qh yv.1)
    rw [← hm]
    change IsUnit (algebraMap Q Qh (r.1.1 ^ m))
    rw [map_pow]
    exact hr_unit_Qh.pow m
  let j : Db →ₐ[R] Qh :=
    IsLocalization.liftAlgHom (M := Submonoid.powers r.1)
      (f := (IsScalarTower.toAlgHom R Q Qh).comp D.val) hj_units
  have hθ_comp : cb.comp (αbar.comp (j.comp φ)) = cb := by
    have hcomp_db : (cb.comp αbar).comp j = db := by
      apply IsLocalization.algHom_ext (Submonoid.powers r.1)
      ext z
      have hj_apply : j (algebraMap D Db z) = algebraMap Q Qh z.1 :=
        IsLocalization.lift_eq _ z
      have hα_apply : αbar (algebraMap Q Qh z.1) = α1 z.1 :=
        IsLocalization.lift_eq _ z.1
      have hdb_apply : db (algebraMap D Db z) = algebraMap B (Localization.Away b.1) (d z) :=
        IsLocalization.lift_eq _ z
      change cb (αbar (j (algebraMap D Db z))) = db (algebraMap D Db z)
      rw [hj_apply, hα_apply, hdb_apply]
      have := AlgHom.congr_fun hα1_comp z.1
      change cb (α1 z.1) = algebraMap B (Localization.Away b.1) (π z.1) at this
      rw [this, hd_eq]; rfl
    calc cb.comp (αbar.comp (j.comp φ))
        = ((cb.comp αbar).comp j).comp φ := by rfl
      _ = db.comp φ := by rw [hcomp_db]
      _ = cb := hφ_comp
  have hθ_inj : Function.Injective (αbar.comp (j.comp φ)) :=
    injective_of_specialFiber_of_flat hp2 hcb_sf hcb_sf _ hθ_comp
  have hφ_inj : Function.Injective φ :=
    Function.Injective.of_comp (f := αbar.comp j) hθ_inj
  let eEb : Eb ≃ₐ[R] Db := AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  exact Module.Flat.of_linearEquiv eEb.symm.toLinearEquiv

lemma isLift_of_flat
    {R k B D : Type} [CommRing R] [IsNoetherianRing R] [CommRing k] [CommRing B] [CommRing D]
    [Algebra R k] [Algebra k B] [Algebra.Smooth k B] [Algebra R B] [IsScalarTower R k B]
    [Algebra R D] [Module.Flat R D]
    (p : ℕ) (hp2 : (p : R) ^ 2 = 0)
    (hρ_surj : Function.Surjective (algebraMap R k))
    (hker_ρ : RingHom.ker (algebraMap R k) = Ideal.span {(p : R)})
    (d : D →ₐ[R] B) (hd_sf : SpecialFiber p d) :
    IsLift p d := by
  haveI : Algebra.FiniteType R D := finiteType_of_specialFiber hp2 hρ_surj hd_sf
  haveI : Algebra.FinitePresentation R D := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hsm_D : Algebra.Smooth R D := by
    letI : Algebra D B := d.toRingHom.toAlgebra
    haveI : IsScalarTower R D B :=
      IsScalarTower.of_algebraMap_eq (fun r => (d.commutes r).symm)
    have hker_eq_map : RingHom.ker (algebraMap D B) =
        (RingHom.ker (algebraMap R k)).map (algebraMap R D) := by
      change RingHom.ker d.toRingHom = (RingHom.ker (algebraMap R k)).map (algebraMap R D)
      rw [hker_ρ, Ideal.map_span, Set.image_singleton, map_natCast]
      ext x
      simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
      exact hd_sf.2 x
    have hsq0 : (RingHom.ker (algebraMap R k)) ^ 2 = ⊥ := by
      rw [hker_ρ, Ideal.span_singleton_pow, hp2, Ideal.span_singleton_zero]
    have hfs : Algebra.FormallySmooth R D :=
      Algebra.FormallySmooth.of_surjective_of_ker_eq_map_of_flat
        (R := R) (R' := k) (S := D) (S' := B)
        hρ_surj hd_sf.1 hker_eq_map hsq0 inferInstance
    exact { formallySmooth := hfs, finitePresentation := inferInstance }
  refine ⟨hsm_D, inferInstance, hd_sf, ?_⟩
  intro C _ _ _ c hc_sf
  have hker_c_nilp : IsNilpotent (RingHom.ker (c : C →+* B)) :=
    isNilpotent_ker_of_specialFiber hp2 hc_sf
  let e : D →ₐ[R] C :=
    Algebra.FormallySmooth.liftOfSurjective d c hc_sf.1 hker_c_nilp
  have he_comp : c.comp e = d :=
    Algebra.FormallySmooth.comp_liftOfSurjective d c hc_sf.1 hker_c_nilp
  have he_surj : Function.Surjective e :=
    surjective_of_specialFiber hp2 hd_sf hc_sf e he_comp
  have he_inj : Function.Injective e :=
    injective_of_specialFiber_of_flat hp2 hd_sf hc_sf e he_comp
  exact ⟨AlgEquiv.ofBijective e ⟨he_inj, he_surj⟩, fun x => AlgHom.congr_fun he_comp x⟩

lemma exists_g_endomorphism
    {R k B : Type} [CommRing R] [CommRing k] [CommRing B]
    [Algebra R k] [Algebra k B] [Algebra.Smooth k B] [Algebra R B] [IsScalarTower R k B]
    (p : ℕ) (hp2 : (p : R) ^ 2 = 0)
    (hpk : (p : k) = 0)
    (hρ_surj : Function.Surjective (algebraMap R k))
    (hker_ρ : RingHom.ker (algebraMap R k) = Ideal.span {(p : R)})
    {n : ℕ} (f : MvPolynomial (Fin n) R →ₐ[R] B) (hf_surj : Function.Surjective f)
    {Q : Type} [CommRing Q] [Algebra R Q]
    (mkQ : MvPolynomial (Fin n) R →ₐ[R] Q)
    (hmkQ_surj : Function.Surjective mkQ)
    (π : Q →ₐ[R] B)
    (hπ_comp : π.comp mkQ = f)
    (hker_cube : ∀ x y w : MvPolynomial (Fin n) R, f x = 0 → f y = 0 → f w = 0 →
      mkQ (x * y * w) = 0)
    (hlift : ∀ (α0 : MvPolynomial (Fin n) R →ₐ[R] Q),
      (∀ y, f y = 0 → ∃ z : Q, α0 y = (p : Q) * z) →
      ∃ g : Q →ₐ[R] Q, g.comp mkQ = α0) :
    ∃ g : Q →ₐ[R] Q,
      (∀ x, π (g x) = π x) ∧
      (∀ x, π x = 0 → ∃ y, g x = (p : Q) * y) := by
  have _ := hp2
  let ρ : R →+* k := algebraMap R k
  have hpB : (p : B) = 0 := by
    have := congrArg (algebraMap k B) hpk
    simpa using this
  have hπ_surj : Function.Surjective π := by
    intro b
    obtain ⟨x, hx⟩ := hf_surj b
    refine ⟨mkQ x, ?_⟩
    change (π.comp mkQ) x = b
    rw [hπ_comp, hx]
  let pQ : Ideal Q := Ideal.span {(p : Q)}
  have hker_le_pQ : RingHom.ker ρ ≤ RingHom.ker (algebraMap R (Q ⧸ pQ)) := by
    intro r hr
    rw [hker_ρ, Ideal.mem_span_singleton] at hr
    rcases hr with ⟨r', hr'⟩
    change Ideal.Quotient.mk pQ (algebraMap R Q r) = 0
    refine (Ideal.Quotient.eq_zero_iff_mem (I := pQ)).mpr ?_
    rw [hr', map_mul, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  let ρ_k_Qbar : k →+* Q ⧸ pQ :=
    RingHom.liftOfRightInverse ρ
      (fun c => Classical.choose (hρ_surj c))
      (fun c => Classical.choose_spec (hρ_surj c))
      ⟨(Ideal.Quotient.mk pQ).comp (algebraMap R Q), hker_le_pQ⟩
  letI : Algebra k (Q ⧸ pQ) :=
    { algebraMap := ρ_k_Qbar
      smul := fun c x => ρ_k_Qbar c * x
      commutes' := fun c x => (Ideal.Quotient.commRing pQ).mul_comm _ _
      smul_def' := fun c x => rfl }
  have hρ_alg : ∀ r : R, ρ_k_Qbar (ρ r) = Ideal.Quotient.mk pQ (algebraMap R Q r) := by
    intro r
    exact RingHom.liftOfRightInverse_comp_apply ρ
      (fun c => Classical.choose (hρ_surj c))
      (fun c => Classical.choose_spec (hρ_surj c))
      ⟨(Ideal.Quotient.mk pQ).comp (algebraMap R Q), hker_le_pQ⟩ r
  haveI : IsScalarTower R k (Q ⧸ pQ) :=
    IsScalarTower.of_algebraMap_eq (fun r => (hρ_alg r).symm)
  have hpQ_le_kerπ : pQ ≤ RingHom.ker π.toRingHom := by
    rw [Ideal.span_le]
    rintro _ rfl
    change π (p : Q) = 0
    rw [map_natCast, hpB]
  let πbar : (Q ⧸ pQ) →ₐ[k] B :=
    { toRingHom := Ideal.Quotient.lift pQ π.toRingHom hpQ_le_kerπ
      commutes' := fun c => by
        obtain ⟨r, rfl⟩ := hρ_surj c
        change Ideal.Quotient.lift pQ π.toRingHom hpQ_le_kerπ (ρ_k_Qbar (ρ r)) =
          algebraMap k B (ρ r)
        rw [hρ_alg r]
        change π (algebraMap R Q r) = algebraMap k B (algebraMap R k r)
        rw [← IsScalarTower.algebraMap_apply R k B]
        exact π.commutes r }
  have hπbar_surj : Function.Surjective πbar := by
    intro b
    obtain ⟨q, hq⟩ := hπ_surj b
    exact ⟨Ideal.Quotient.mk pQ q, hq⟩
  have hkerπbar_nilp : IsNilpotent (RingHom.ker (πbar : (Q ⧸ pQ) →+* B)) := by
    refine ⟨3, ?_⟩
    show RingHom.ker πbar.toRingHom ^ 3 = ⊥
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    have hcube : ∀ x ∈ RingHom.ker πbar.toRingHom, ∀ y ∈ RingHom.ker πbar.toRingHom,
        ∀ w ∈ RingHom.ker πbar.toRingHom, x * y * w = 0 := by
      intro x hx y hy w hw
      obtain ⟨qx, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨qy, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨qw, rfl⟩ := Ideal.Quotient.mk_surjective w
      obtain ⟨px, rfl⟩ := hmkQ_surj qx
      obtain ⟨py, rfl⟩ := hmkQ_surj qy
      obtain ⟨pw, rfl⟩ := hmkQ_surj qw
      have hfx : f px = 0 := by
        rw [← hπ_comp]; exact hx
      have hfy : f py = 0 := by
        rw [← hπ_comp]; exact hy
      have hfw : f pw = 0 := by
        rw [← hπ_comp]; exact hw
      have h0 : mkQ (px * py * pw) = 0 := hker_cube px py pw hfx hfy hfw
      change Ideal.Quotient.mk pQ (mkQ px * mkQ py * mkQ pw) = 0
      rw [← map_mul, ← map_mul, h0, map_zero]
    exact ideal_cube_eq_zero hcube z hz
  let sec : B →ₐ[k] (Q ⧸ pQ) :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k B) πbar hπbar_surj hkerπbar_nilp
  have hsec_comp : ∀ b, πbar (sec b) = b :=
    fun b => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k B) πbar hπbar_surj hkerπbar_nilp b
  let qVar : Fin n → Q := fun i => Classical.choose (Ideal.Quotient.mk_surjective (sec (f (MvPolynomial.X i))))
  have hqVar : ∀ i, Ideal.Quotient.mk pQ (qVar i) = sec (f (MvPolynomial.X i)) :=
    fun i => Classical.choose_spec (Ideal.Quotient.mk_surjective (sec (f (MvPolynomial.X i))))
  let g0 : MvPolynomial (Fin n) R →ₐ[R] Q := MvPolynomial.aeval qVar
  have hg0_mod : ∀ x : MvPolynomial (Fin n) R, Ideal.Quotient.mk pQ (g0 x) = sec (f x) := by
    let lhs : MvPolynomial (Fin n) R →ₐ[R] (Q ⧸ pQ) := (Ideal.Quotient.mkₐ R pQ).comp g0
    let rhs : MvPolynomial (Fin n) R →ₐ[R] (Q ⧸ pQ) := (sec.restrictScalars R).comp f
    have h : lhs = rhs := by
      ext i
      change Ideal.Quotient.mk pQ (g0 (MvPolynomial.X i)) = sec (f (MvPolynomial.X i))
      simp [g0, hqVar i]
    intro x
    exact AlgHom.congr_fun h x
  have hg0_K : ∀ x, f x = 0 → ∃ y : Q, g0 x = (p : Q) * y := by
    intro x hx
    have h0 : Ideal.Quotient.mk pQ (g0 x) = 0 := by
      rw [hg0_mod x]
      change sec (f x) = 0
      rw [hx, map_zero]
    have hmem : g0 x ∈ pQ := Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [Ideal.mem_span_singleton] at hmem
    exact hmem
  obtain ⟨g, hg_mk⟩ := hlift g0 hg0_K
  refine ⟨g, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := hmkQ_surj x
    have hgy : g (mkQ y) = g0 y := AlgHom.congr_fun hg_mk y
    rw [hgy]
    have hπy : π (mkQ y) = f y := AlgHom.congr_fun hπ_comp y
    rw [hπy]
    have : π (g0 y) = πbar (Ideal.Quotient.mk pQ (g0 y)) := rfl
    rw [this, hg0_mod y, hsec_comp]
  · intro x hx
    obtain ⟨y, rfl⟩ := hmkQ_surj x
    have hgy : g (mkQ y) = g0 y := AlgHom.congr_fun hg_mk y
    rw [hgy]
    have hfy : f y = 0 := by rw [← hπ_comp]; exact hx
    exact hg0_K y hfy

lemma constructLift_of_surj
    {R k B : Type} [CommRing R] [IsNoetherianRing R] [CommRing k] [CommRing B]
    [Algebra R k] [Algebra k B] [Algebra.Smooth k B] [Algebra R B] [IsScalarTower R k B]
    (p : ℕ) (hp2 : (p : R) ^ 2 = 0)
    (hpk : (p : k) = 0)
    (hρ_surj : Function.Surjective (algebraMap R k))
    (hker_ρ : RingHom.ker (algebraMap R k) = Ideal.span {(p : R)})
    (n : ℕ) (f : MvPolynomial (Fin n) R →ₐ[R] B) (hf_surj : Function.Surjective f) :
    ConstructLift R B p := by
  have hpB : (p : B) = 0 := by
    have := congrArg (algebraMap k B) hpk
    simpa using this
  let P := MvPolynomial (Fin n) R
  let K : Ideal P := RingHom.ker f.toRingHom
  let J : Ideal P := K ^ 3
  let Q := P ⧸ J
  let mkQ : P →ₐ[R] Q := Ideal.Quotient.mkₐ R J
  have hJ_le_K : J ≤ K := Ideal.pow_le_self (by decide : 3 ≠ 0)
  let π : Q →ₐ[R] B := Ideal.Quotient.liftₐ J f hJ_le_K
  have hπ_comp : π.comp mkQ = f := by
    ext x; rfl
  have hπ_surj : Function.Surjective π := by
    intro b
    obtain ⟨x, hx⟩ := hf_surj b
    exact ⟨mkQ x, hx⟩
  have hpQ2 : (p : Q) ^ 2 = 0 := by
    have := congrArg (algebraMap R Q) hp2
    simpa using this
  have hkerπ_cube : ∀ q : Q, π q = 0 → q ^ 3 = 0 := by
    intro q hq
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hxK : x ∈ K := hq
    have hx3 : x ^ 3 ∈ J := Ideal.pow_mem_pow hxK 3
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx3
  have hJ_lift : ∀ {T : Type} [CommRing T] [Algebra R T] (α0 : P →ₐ[R] T),
      (∀ y, f y = 0 → ∃ z : T, α0 y = (p : T) * z) →
      ∃ α1 : Q →ₐ[R] T, α1.comp mkQ = α0 := by
    intro T _ _ α0 hα0K
    have hpT2 : (p : T) ^ 2 = 0 := by
      have := congrArg (algebraMap R T) hp2
      simpa using this
    have hker : J ≤ RingHom.ker α0.toRingHom :=
      ideal_cube_map_eq_zero α0.toRingHom fun a ha b hb c _ => by
        obtain ⟨za, hza⟩ := hα0K a ha
        obtain ⟨zb, hzb⟩ := hα0K b hb
        change α0 a * α0 b * α0 c = 0
        rw [hza, hzb]
        calc (p : T) * za * ((p : T) * zb) * α0 c
            = (p : T) ^ 2 * (za * zb * α0 c) := by ring
          _ = 0 := by rw [hpT2, zero_mul]
    exact ⟨Ideal.Quotient.liftₐ J α0 hker, by ext x; rfl⟩
  have hker_cube : ∀ x y w : P, f x = 0 → f y = 0 → f w = 0 → mkQ (x * y * w) = 0 := by
    intro x y w hfx hfy hfw
    have hmul : x * y * w ∈ J := by
      have h3 : K ^ 3 = (K * K) * K := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]
      rw [show J = K ^ 3 by rfl, h3]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hfx hfy) hfw
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmul
  obtain ⟨g, hg_pi, hg_ker⟩ :=
    exists_g_endomorphism p hp2 hpk hρ_surj hker_ρ f hf_surj mkQ Ideal.Quotient.mk_surjective
      π hπ_comp hker_cube (fun α0 hα0K => hJ_lift α0 hα0K)
  let D : Subalgebra R Q := (g.comp g).range
  let d : D →ₐ[R] B := π.comp D.val
  have hd_sf : SpecialFiber p d := by
    constructor
    · intro b
      obtain ⟨q, hq⟩ := hπ_surj b
      refine ⟨⟨g (g q), ⟨q, rfl⟩⟩, ?_⟩
      change π (g (g q)) = b
      rw [hg_pi, hg_pi, hq]
    · intro x
      constructor
      · intro hx0
        rcases x with ⟨_, ⟨q, rfl⟩⟩
        have hq0 : π q = 0 := by
          change π (g (g q)) = 0 at hx0
          rw [hg_pi, hg_pi] at hx0
          exact hx0
        obtain ⟨y, hy⟩ := hg_ker q hq0
        have hdiff : π (y - g y) = 0 := by rw [map_sub, hg_pi, sub_self]
        obtain ⟨w, hw⟩ := hg_ker (y - g y) hdiff
        refine ⟨⟨g (g y), ⟨y, rfl⟩⟩, Subtype.ext ?_⟩
        change g (g q) = (p : Q) * g (g y)
        have hgy : g y - g (g y) = (p : Q) * w := by rw [← map_sub, hw]
        have hgy_eq : g y = g (g y) + (p : Q) * w := eq_add_of_sub_eq' hgy
        calc g (g q) = g ((p : Q) * y) := by rw [hy]
          _ = (p : Q) * g y := by rw [map_mul, map_natCast]
          _ = (p : Q) * (g (g y) + (p : Q) * w) := congrArg (fun t => (p : Q) * t) hgy_eq
          _ = (p : Q) * g (g y) + (p : Q) ^ 2 * w := by ring
          _ = (p : Q) * g (g y) := by rw [hpQ2, zero_mul, add_zero]
      · rintro ⟨y, rfl⟩
        rw [map_mul, map_natCast, hpB, zero_mul]
  haveI hflat_D : Module.Flat R D :=
    flat_of_local_lifts p hp2 hpk hρ_surj hker_ρ f hf_surj mkQ Ideal.Quotient.mk_surjective
      π hπ_comp hkerπ_cube hJ_lift D d rfl hd_sf
  exact ⟨n, f, hf_surj, π, g, hπ_comp, hg_pi, hg_ker,
    isLift_of_flat p hp2 hρ_surj hker_ρ d hd_sf⟩

end Helpers

end OMA.P_mo_126697_c2

theorem OMA.solution : type_of% @OMA.S_mo_126697_c2.main := by
  intro A _ _ p
  dsimp only
  let I : Ideal A := Ideal.span {(p : A)}
  let R := A ⧸ I ^ 2
  let k := A ⧸ I
  let ρ : R →+* k := Ideal.Quotient.factor (Ideal.pow_le_self (by decide : 2 ≠ 0))
  have hpk : (p : k) = 0 := by
    have := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr
      (Ideal.subset_span (Set.mem_singleton (p : A)))
    simpa using this
  have hρ_surj : Function.Surjective ρ := Ideal.Quotient.factor_surjective _
  constructor
  · intro hpne ⟨h⟩
    apply hpne
    have := congrArg h hpk
    simpa using this
  · intro B _ _ _
    letI : Algebra R k := ρ.toAlgebra
    letI : Algebra R B := ((algebraMap k B).comp ρ).toAlgebra
    haveI : IsScalarTower R k B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsNoetherianRing R := isNoetherianRing_of_surjective A R (Ideal.Quotient.mk (I ^ 2))
      Ideal.Quotient.mk_surjective
    have hp2 : (p : R) ^ 2 = 0 := OMA.P_mo_126697_c2.natCast_sq_eq_zero p
    have hker_ρ : RingHom.ker (algebraMap R k) = Ideal.span {(p : R)} := by
      ext r
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      constructor
      · intro h
        have ha : a ∈ I := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp h
        rw [Ideal.mem_span_singleton] at ha
        rcases ha with ⟨b, rfl⟩
        rw [Ideal.mem_span_singleton]
        exact ⟨Ideal.Quotient.mk (I ^ 2) b, by simp [map_mul, map_natCast]⟩
      · intro h
        rw [Ideal.mem_span_singleton] at h
        rcases h with ⟨r', hr'⟩
        change ρ _ = 0
        rw [hr', map_mul, map_natCast, hpk, zero_mul]
    obtain ⟨gen, hgen⟩ := (inferInstance : Algebra.FiniteType k B).out
    let n : ℕ := gen.card
    let eGen : Fin n ≃ gen := (Fintype.equivFinOfCardEq (Fintype.card_coe gen)).symm
    let f : MvPolynomial (Fin n) R →ₐ[R] B := MvPolynomial.aeval (fun i => (eGen i).1)
    have hf_surj : Function.Surjective f := by
      intro b
      have hb : b ∈ Algebra.adjoin k (gen : Set B) := by rw [hgen]; trivial
      induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        let i : Fin n := eGen.symm ⟨x, hx⟩
        refine ⟨MvPolynomial.X i, ?_⟩
        dsimp only [f, i]
        rw [MvPolynomial.aeval_X]
        exact congrArg Subtype.val (eGen.apply_symm_apply ⟨x, hx⟩)
      | algebraMap c =>
        obtain ⟨r, hr⟩ := hρ_surj c
        refine ⟨MvPolynomial.C r, ?_⟩
        rw [show f = MvPolynomial.aeval (fun i => (eGen i).1) from rfl, MvPolynomial.aeval_C, ← hr]
        rfl
      | add x1 x2 _ _ ih1 ih2 =>
        rcases ih1 with ⟨p1, hp1⟩
        rcases ih2 with ⟨p2, hp2⟩
        exact ⟨p1 + p2, by rw [map_add, hp1, hp2]⟩
      | mul x1 x2 _ _ ih1 ih2 =>
        rcases ih1 with ⟨p1, hp1⟩
        rcases ih2 with ⟨p2, hp2⟩
        exact ⟨p1 * p2, by rw [map_mul, hp1, hp2]⟩
    exact OMA.P_mo_126697_c2.constructLift_of_surj p hp2 hpk hρ_surj hker_ρ n f hf_surj
