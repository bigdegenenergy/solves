import OMAStatements.S_mo_233720_c2

open OMA.S_mo_233720_c2

theorem OMA.solution : type_of% @OMA.S_mo_233720_c2.main := by
  intro n p q M _ _ _ _ _ _ _ μ _ _ e H K dbar next adj
    _ _ _ _ hcomplex hadj ψ hψ
  have hsq {V : Type} [AddCommGroup V] [Module ℂ V]
      (C : InnerProductSpace.Core ℂ V) (x : V) :
      (norm₂ C x) ^ 2 = (C.inner x x).re :=
    Real.sq_sqrt (C.re_inner_nonneg x)
  have hadd {V : Type} [AddCommGroup V] [Module ℂ V]
      (C : InnerProductSpace.Core ℂ V) (x y : V) :
      (norm₂ C (x + y)) ^ 2 =
        (norm₂ C x) ^ 2 + (norm₂ C y) ^ 2 + 2 * (C.inner x y).re := by
    have hr (u v : V) : (C.inner u v).re = (C.inner v u).re := by
      simpa using congrArg Complex.re (C.conj_inner_symm v u)
    have hl (u v w : V) :
        (C.inner u (v + w)).re = (C.inner u v).re + (C.inner u w).re := by
      rw [hr u (v + w), C.add_left, Complex.add_re, hr v u, hr w u]
    rw [hsq C (x + y), hsq C x, hsq C y]
    rw [C.add_left, Complex.add_re, hl, hl, hr y x]
    ring
  have hsmul {V : Type} [AddCommGroup V] [Module ℂ V]
      (C : InnerProductSpace.Core ℂ V) (r : ℝ) (x y : V) :
      (C.inner ((r : ℂ) • x) y).re = r * (C.inner x y).re := by
    rw [C.smul_left]
    simp
  have hr (x y : forms n p (q+1) M) :
      (K.inner x y).re = (K.inner y x).re := by
    simpa using congrArg Complex.re (K.conj_inner_symm y x)
  have hscale (r : ℝ) (x : forms n p (q+1) M) :
      (norm₂ K ((r : ℂ) • x)) ^ 2 = r ^ 2 * (norm₂ K x) ^ 2 := by
    rw [hsq K ((r : ℂ) • x), hsq K x, hsmul K r x ((r : ℂ) • x),
      hr x ((r : ℂ) • x), hsmul K r x x]
    ring
  have hz {V : Type} [AddCommGroup V] [Module ℂ V]
      (C : InnerProductSpace.Core ℂ V) (x : V) : C.inner 0 x = 0 := by
    simpa using C.smul_left x x 0
  have hpos {V : Type} [AddCommGroup V] [Module ℂ V]
      (C : InnerProductSpace.Core ℂ V) (x : V) :
      0 < (C.inner x x).re ↔ x ≠ 0 := by
    constructor
    · rintro hp rfl
      rw [hz C] at hp
      exact (lt_irrefl 0) hp
    · intro hn
      refine lt_of_le_of_ne (C.re_inner_nonneg x) ?_
      intro he
      apply hn (C.definite x _)
      apply Complex.ext
      · exact he.symm
      · have hi := congrArg Complex.im (C.conj_inner_symm x x)
        simp only [Complex.conj_im] at hi
        change (C.inner x x).im = 0
        linarith
  have hzero (h : adj ψ = 0) (η : forms n p q M) :
      (K.inner ψ (dbar η)).re = 0 := by
    rw [hadj, h, hz H]
    rfl
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro η
    simp [hψ, hcomplex]
  · intro h
    by_contra hn
    let A := (H.inner (adj ψ) (adj ψ)).re
    let B := (norm₂ K (dbar (adj ψ))) ^ 2
    have hA : 0 < A := (hpos H _).2 hn
    have hB : 0 ≤ B := sq_nonneg _
    let t : ℝ := -A / (B + 1)
    have ht : t < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hA) (by linarith)
    have htEq : t * (B + 1) = -A :=
      div_mul_cancel₀ _ (by linarith)
    have hh := h ((t : ℂ) • adj ψ)
    have hs : norm₂ K ψ ^ 2 ≤ norm₂ K (ψ + dbar ((t : ℂ) • adj ψ)) ^ 2 := by
      simpa only [pow_two] using
        mul_self_le_mul_self (show 0 ≤ norm₂ K ψ from Real.sqrt_nonneg _) hh
    rw [map_smul, hadd, hscale, hr ψ ((t : ℂ) • dbar (adj ψ)), hsmul K t (dbar (adj ψ)) ψ,
      hr (dbar (adj ψ)) ψ, hadj] at hs
    change norm₂ K ψ ^ 2 ≤ norm₂ K ψ ^ 2 + t ^ 2 * B + 2 * (t * A) at hs
    have hp : 0 < t * (t - A) := mul_pos_of_neg_of_neg ht (by linarith)
    have hm := congrArg (fun x : ℝ => t * x) htEq
    nlinarith only [hs, hp, hm]
  · intro h η
    have hs := hadd K ψ (dbar η)
    rw [hzero h η] at hs
    by_contra hn
    have hh : norm₂ K (ψ + dbar η) ^ 2 < norm₂ K ψ ^ 2 := by
      simpa only [pow_two] using
        mul_self_lt_mul_self
          (show 0 ≤ norm₂ K (ψ + dbar η) from Real.sqrt_nonneg _) (lt_of_not_ge hn)
    nlinarith only [hs, hh, sq_nonneg (norm₂ K (dbar η))]
  · intro η h
    simp [h]
  · intro h η
    have hs := hadd K ψ (dbar η)
    rw [hzero h η, mul_zero, add_zero] at hs
    refine ⟨hs, ?_⟩
    rw [hs, lt_add_iff_pos_right, hsq]
    exact hpos K _
