import OMAStatements.S_mo_458416_c2

open IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_458416_c2.main := by
  classical
  intro A _ _
  let m := maximalIdeal A
  let K := A ⧸ m
  let f : A →ₗ[A] K := Ideal.Quotient.mkₐ A m |>.toLinearMap
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hzero : ∀ x : A, f x = 0 ↔ x ∈ m := fun x => Ideal.Quotient.eq_zero_iff_mem
  haveI : Nontrivial K := inferInstance
  have hsimple : ∀ p : Submodule A K, p = ⊥ ∨ p = ⊤ := by
    intro p
    by_cases hp : p = ⊥
    · exact Or.inl hp
    right
    obtain ⟨x, hx, hx0⟩ := p.ne_bot_iff.mp hp
    have hsmul (a : A) (y : K) : a • y = f a * y := by
      exact Algebra.smul_def a y
    obtain ⟨a, rfl⟩ := hf x
    have hu : IsUnit a := by
      by_contra hn
      exact hx0 ((hzero a).2 hn)
    obtain ⟨u, rfl⟩ := hu
    have hone : (1 : K) ∈ p := by
      have hh : (↑u : A) • (1 : K) = f ↑u := by rw [hsmul, mul_one]
      rw [← hh] at hx
      have hi := p.smul_mem (↑(u⁻¹) : A) hx
      rwa [smul_smul, Units.inv_mul, one_smul] at hi
    apply top_unique
    intro y hy
    obtain ⟨a, rfl⟩ := hf y
    simpa [hsmul] using p.smul_mem a hone
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · intro p q hpq
    rcases hsimple p with hp | hp
    · exact Or.inl hp
    right
    simpa [hp] using hpq.inf_eq_bot
  intro h
  have hm : m = ⊥ := by
    apply bot_unique
    intro a ha
    change a = 0
    by_contra ha0
    rcases h with hP | hI
    · letI := hP
      obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
      have hs1 : f (s 1) = 1 := LinearMap.congr_fun hs 1
      have hu : IsUnit (s 1) := by
        by_contra hn
        exact one_ne_zero (hs1.symm.trans ((hzero _).2 hn))
      have hz : a * s 1 = 0 := by
        calc
          a * s 1 = s (a • (1 : K)) := (s.map_smul a 1).symm
          _ = 0 := by simp [Algebra.smul_def, show algebraMap A K a = 0 from (hzero a).2 ha]
      exact ha0 (hu.mul_left_eq_zero.mp hz)
    · letI := hI
      let g : A →ₗ[A] A := LinearMap.mulRight A a
      have hg : LinearMap.ker g ≤ LinearMap.ker f := by
        intro r hr
        apply (hzero r).2
        intro hu
        exact ha0 (hu.mul_right_eq_zero.mp (LinearMap.mem_ker.mp hr))
      let t : LinearMap.range g →ₗ[A] K :=
        ((LinearMap.ker g).liftQ f hg).comp g.quotKerEquivRange.symm.toLinearMap
      obtain ⟨s, hs⟩ := Module.Injective.extension_property A K _ _
        (LinearMap.range g).subtype Subtype.val_injective t
      have hv : s a = 1 := by
        have h := LinearMap.congr_fun hs (g.rangeRestrict 1)
        change s (g 1) = t (g.rangeRestrict 1) at h
        have hg1 : g 1 = a := by simp [g]
        rw [hg1] at h
        refine h.trans ?_
        change ((LinearMap.ker g).liftQ f hg)
          (g.quotKerEquivRange.symm ⟨g 1, _⟩) = 1
        rw [LinearMap.quotKerEquivRange_symm_apply_image]
        rfl
      have hz : s a = 0 := by
        rw [show a = a • (1 : A) by simp, map_smul]
        simp [Algebra.smul_def, show algebraMap A K a = 0 from (hzero a).2 ha]
      exact one_ne_zero (hv.symm.trans hz)
  exact IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm
