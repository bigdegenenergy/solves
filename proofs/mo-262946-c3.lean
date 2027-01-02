import OMAStatements.S_mo_262946_c3

/-!
Beyond the pushout construction in mo-262946-c2, the base-changed map
b ↦ 1 ⊗ d(b) is an explicit A-derivation B -> B' ⊗_B Ω_{B/A} making the
corrected EGA 0_IV (20.5.4.2) diagram commute. Existence of a set-theoretic
extension to B' is characterized by vanishing of 1 ⊗ d(b) on the kernel of
B -> B', while existence of an A'-derivation extension is characterized by a
B'-linear left inverse to the comparison map. Three examples separate bare
existence, A'-linearity, and the pushout hypothesis.
-/

namespace OMA.P_mo_262946_c3

open scoped TensorProduct
open KaehlerDifferential OMA.S_mo_262946_c3 Polynomial

section Square

variable (A B A' B' : Type*) [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra A B] [Algebra A A'] [Algebra B B'] [Algebra A' B'] [Algebra A B']
    [IsScalarTower A B B'] [IsScalarTower A A' B']

theorem comparison_tmul (x : B') (b : B) :
    comparison A B A' B' (x ⊗ₜ[B] D A B b) = x • D A' B' (algebraMap B B' b) := by
  simp [comparison]

theorem corrected_derivation :
    ∃! d₀ : Derivation A B (B' ⊗[B] Ω[B⁄A]),
      (∀ b : B, d₀ b = (1 : B') ⊗ₜ[B] D A B b) ∧
      (∀ b : B, comparison A B A' B' (d₀ b) = D A' B' (algebraMap B B' b)) := by
  let d₀ : Derivation A B (B' ⊗[B] Ω[B⁄A]) :=
    (TensorProduct.mk B B' Ω[B⁄A] (1 : B')).compDer (D A B)
  refine ⟨d₀, ⟨fun b => rfl, fun b => ?_⟩, ?_⟩
  · change comparison A B A' B' ((1 : B') ⊗ₜ[B] D A B b) = D A' B' (algebraMap B B' b)
    rw [comparison_tmul, one_smul]
  · rintro d' ⟨hd', _⟩
    exact Derivation.ext hd'

omit [CommRing A'] [Algebra A A'] [Algebra A' B'] [Algebra A B']
    [IsScalarTower A B B'] [IsScalarTower A A' B'] in
theorem function_extension_iff :
    (∃ f : B' → B' ⊗[B] Ω[B⁄A], Extends A B B' f) ↔
      ∀ b : B, algebraMap B B' b = 0 → (1 : B') ⊗ₜ[B] D A B b = 0 := by
  classical
  constructor
  · rintro ⟨f, hf⟩ b hb
    have h0 : f 0 = 0 := by simpa using hf 0
    rw [← hf b, hb, h0]
  · intro hker
    refine ⟨fun y => if h : ∃ b : B, algebraMap B B' b = y then
      (1 : B') ⊗ₜ[B] D A B h.choose else 0, ?_⟩
    intro b
    have hex : ∃ b' : B, algebraMap B B' b' = algebraMap B B' b := ⟨b, rfl⟩
    dsimp only
    rw [dif_pos hex]
    have hsub : algebraMap B B' (hex.choose - b) = 0 := by
      rw [map_sub, hex.choose_spec, sub_self]
    have hzero := hker (hex.choose - b) hsub
    rw [map_sub, TensorProduct.tmul_sub, sub_eq_zero] at hzero
    exact hzero

omit [Algebra A B'] [IsScalarTower A B B'] in
theorem ext_differentials {M : Type*} [AddCommGroup M] [Module B' M]
    {f g : B' ⊗[B] Ω[B⁄A] →ₗ[B'] M}
    (h : ∀ b : B, f (1 ⊗ₜ[B] D A B b) = g (1 ⊗ₜ[B] D A B b)) : f = g := by
  let : Module B M := Module.compHom M (algebraMap B B')
  let : IsScalarTower B B' M := IsScalarTower.of_compHom B B' M
  let : Module A M := Module.compHom M (algebraMap A B)
  let : IsScalarTower A B M := IsScalarTower.of_compHom A B M
  apply (LinearMap.liftBaseChangeEquiv B').symm.injective
  apply Derivation.liftKaehlerDifferential_unique
  exact Derivation.ext h

theorem extension_iff :
    (∃ d : Derivation A' B' (B' ⊗[B] Ω[B⁄A]), Extends A B B' d) ↔
      ∃ r : Ω[B'⁄A'] →ₗ[B'] B' ⊗[B] Ω[B⁄A],
        r.comp (comparison A B A' B') = LinearMap.id := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d.liftKaehlerDifferential, ext_differentials A B B' ?_⟩
    intro b
    simpa only [LinearMap.comp_apply, comparison_tmul, one_smul,
      Derivation.liftKaehlerDifferential_comp_D, LinearMap.id_apply] using hd b
  · rintro ⟨r, hr⟩
    refine ⟨r.compDer (D A' B'), ?_⟩
    intro b
    change r (D A' B' (algebraMap B B' b)) = _
    simpa only [LinearMap.comp_apply, comparison_tmul, one_smul, LinearMap.id_apply] using
      LinearMap.congr_fun hr ((1 : B') ⊗ₜ[B] D A B b)

theorem pushout_extension (h : Algebra.IsPushout A A' B B') :
    ∃! d : Derivation A' B' (B' ⊗[B] Ω[B⁄A]), Extends A B B' d := by
  let e := tensorKaehlerEquiv A A' B B'
  let d := e.symm.compDer (D A' B')
  have hd : Extends A B B' d := by
    intro b
    apply e.injective
    change e (e.symm (D A' B' (algebraMap B B' b))) = _
    simp [e]
  refine ⟨d, hd, ?_⟩
  intro f hf
  apply Derivation.ext
  intro x
  refine h.out.inductionOn x (fun y => f y = d y) ?_ ?_ ?_ ?_
  · simp
  · intro b
    exact (hf b).trans (hd b).symm
  · intro a y ih
    rw [f.map_smul, d.map_smul, ih]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

end Square

theorem no_function_extension :
    letI : Algebra ℤ[X] ℤ := (evalRingHom (0 : ℤ)).toAlgebra
    IsScalarTower ℤ ℤ[X] ℤ ∧
      ¬ ∃ f : ℤ → ℤ ⊗[ℤ[X]] Ω[ℤ[X]⁄ℤ], Extends ℤ ℤ[X] ℤ f := by
  let : Algebra ℤ[X] ℤ := (evalRingHom (0 : ℤ)).toAlgebra
  refine ⟨IsScalarTower.of_algebraMap_eq fun n => ?_, ?_⟩
  · simp [RingHom.algebraMap_toAlgebra]
  · rintro ⟨f, hf⟩
    have h0 : f 0 = 0 := by simpa using hf 0
    have hX : algebraMap ℤ[X] ℤ X = 0 := by simp [RingHom.algebraMap_toAlgebra]
    have h_tensor : (1 : ℤ) ⊗ₜ[ℤ[X]] D ℤ ℤ[X] X = 0 := by
      rw [← hf X, hX, h0]
    let g := LinearMap.liftBaseChange ℤ
      ((Algebra.linearMap ℤ[X] ℤ).comp (derivative' (R := ℤ)).liftKaehlerDifferential)
    have h_eval := congrArg g h_tensor
    rw [map_zero] at h_eval
    dsimp only [g] at h_eval
    rw [LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply] at h_eval
    have h_one : (derivative' (R := ℤ)).liftKaehlerDifferential (D ℤ ℤ[X] X) = 1 := by simp
    rw [h_one, Algebra.linearMap_apply, map_one] at h_eval
    exact one_ne_zero h_eval

theorem no_linear_extension :
    ¬ ∃ f : ℤ[X] →ₗ[ℤ[X]] ℤ[X] ⊗[ℤ[X]] Ω[ℤ[X]⁄ℤ], Extends ℤ ℤ[X] ℤ[X] f := by
  rintro ⟨f, hf⟩
  have h_one : f 1 = 0 := by simpa using hf 1
  have h_X : f X = 0 := by
    simpa only [smul_eq_mul, mul_one, h_one, smul_zero] using f.map_smul (X : ℤ[X]) 1
  have h_tensor : (1 : ℤ[X]) ⊗ₜ[ℤ[X]] D ℤ ℤ[X] X = 0 := by
    simpa only [Algebra.algebraMap_self_apply, h_X] using (hf X).symm
  have h_diff := congrArg (TensorProduct.lid ℤ[X] Ω[ℤ[X]⁄ℤ]) h_tensor
  simp only [TensorProduct.lid_tmul, one_smul, map_zero] at h_diff
  have h_deriv := congrArg (derivative' (R := ℤ)).liftKaehlerDifferential h_diff
  simp at h_deriv

theorem diagonal_not_pushout : ¬ Algebra.IsPushout ℤ ℤ ℤ (ℤ × ℤ) := by
  intro h
  have equal_coords (z : ℤ × ℤ) : z.1 = z.2 := by
    refine h.out.inductionOn z (fun y : ℤ × ℤ => y.1 = y.2) ?_ ?_ ?_ ?_
    · rfl
    · intro n
      change (algebraMap ℤ (ℤ × ℤ) n).1 = (algebraMap ℤ (ℤ × ℤ) n).2
      rw [eq_intCast (algebraMap ℤ (ℤ × ℤ))]
      rfl
    · intro n y ih
      change n • y.1 = n • y.2
      rw [ih]
    · intro x y hx hy
      change x.1 + y.1 = x.2 + y.2
      rw [hx, hy]
  exact zero_ne_one (equal_coords (0, 1))

theorem diagonal_extension :
    ∃ d : Derivation ℤ (ℤ × ℤ) ((ℤ × ℤ) ⊗[ℤ] Ω[ℤ⁄ℤ]), Extends ℤ ℤ (ℤ × ℤ) d := by
  let : Subsingleton Ω[ℤ⁄ℤ] :=
    KaehlerDifferential.subsingleton_of_surjective ℤ ℤ Function.surjective_id
  refine ⟨0, ?_⟩
  intro n
  rw [Subsingleton.elim (D ℤ ℤ n) 0, TensorProduct.tmul_zero]
  rfl

end OMA.P_mo_262946_c3

open OMA.P_mo_262946_c3

theorem OMA.solution : type_of% @OMA.S_mo_262946_c3.main := by
  refine ⟨?_, no_function_extension, no_linear_extension, diagonal_not_pushout, diagonal_extension⟩
  intro A B A' B' _ _ _ _ _ _ _ _ _ _ _
  exact ⟨corrected_derivation A B A' B', comparison_tmul A B A' B',
    function_extension_iff A B B', extension_iff A B A' B', pushout_extension A B A' B'⟩
