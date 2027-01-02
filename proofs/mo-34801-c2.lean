import OMAStatements.S_mo_34801_c2

open OMA.S_mo_34801_c2 NumberField

noncomputable section

private theorem dz (n : ℤ) : dZ n = (n : ℂ) * (2 * Real.pi * Complex.I) := rfl

private theorem dr (x : ℝ) : dR x = (x : ℂ) * (2 * Real.pi * Complex.I) := rfl

private theorem dz_inj : Function.Injective dZ := by
  intro a b h
  rw [dz, dz] at h
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero) h
  exact_mod_cast hh

private theorem exp_one (z : ℂ) : Complex.exp z = 1 ↔ ∃ n : ℤ, dZ n = z := by
  rw [Complex.exp_eq_one_iff]
  constructor <;> rintro ⟨n, h⟩ <;> refine ⟨n, ?_⟩ <;>
    first | simpa [dz, mul_assoc, mul_comm, mul_left_comm] using h.symm
          | simpa [dz, mul_assoc, mul_comm, mul_left_comm] using h

private theorem re_zero (z : ℂ) : z.re = 0 ↔ ∃ x : ℝ, dR x = z := by
  have form (x : ℝ) : dR x = ((x * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    simp [dr, mul_assoc]
  constructor
  · intro h
    refine ⟨z.im / (2 * Real.pi), ?_⟩
    have hp : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    rw [form, div_mul_cancel₀ _ hp]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, h]
  · rintro ⟨x, rfl⟩
    simp [form, Complex.mul_re]

private def expHom : ℂ →+ Additive ℂˣ where
  toFun z := Additive.ofMul (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z))
  map_zero' := by
    apply Additive.toMul.injective
    apply Units.ext
    exact Complex.exp_zero
  map_add' z w := by
    apply Additive.toMul.injective
    apply Units.ext
    exact Complex.exp_add z w

private theorem descent {A B C : Type} [AddGroup A] [AddCommGroup B]
    [AddCommGroup C] (d : A →+ B) (f : B →+ C)
    (h : ∀ z, f z = 0 ↔ ∃ a, d a = z) (hs : Function.Surjective f) :
    ∃ e : (B ⧸ d.range) ≃+ C, ∀ z, e (QuotientAddGroup.mk' d.range z) = f z := by
  let g := QuotientAddGroup.lift d.range f (fun z hz => (h z).2 hz)
  refine ⟨AddEquiv.ofBijective g ⟨?_, ?_⟩, fun _ => rfl⟩
  · apply (injective_iff_map_eq_zero g).2
    intro y
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective d.range y
    intro hz
    exact (QuotientAddGroup.eq_zero_iff _).2 ((h z).1 hz)
  · intro x
    obtain ⟨z, hz⟩ := hs x
    exact ⟨QuotientAddGroup.mk' d.range z, hz⟩

private theorem universal (n : ℕ) :
    ∃ u : DeligneTwo (MatUnit ℂ n), RepresentsCOne u ∧
      ∀ v, RepresentsCOne v → Cohomologous v u := by
  let det := Matrix.GeneralLinearGroup.det (n := Fin n) (R := ℂ)
  let l (g : MatUnit ℂ n) := Complex.log (det g : ℂ)
  have hl (g : MatUnit ℂ n) : Complex.exp (l g) = (det g : ℂ) :=
    Complex.exp_log (det g).ne_zero
  have hb (g h : MatUnit ℂ n) : ∃ b, dZ b = l g + l h - l (g * h) := by
    apply (exp_one _).1
    rw [Complex.exp_sub, Complex.exp_add, hl, hl, hl, map_mul, Units.val_mul]
    exact div_self (mul_ne_zero (det g).ne_zero (det h).ne_zero)
  choose b hb using hb
  let u : DeligneTwo (MatUnit ℂ n) := ⟨l, b, fun g h => (hb g h).symm, by
    intro g h k
    apply dz_inj
    simp only [map_add, hb, mul_assoc]
    abel⟩
  refine ⟨u, hl, ?_⟩
  intro v hv
  have ha (g : MatUnit ℂ n) : ∃ a, dZ a = v.l g - l g := by
    apply (exp_one _).1
    rw [Complex.exp_sub, hv g, hl]
    exact div_self (det g).ne_zero
  choose a ha using ha
  refine ⟨a, fun g => (ha g).symm, ?_⟩
  intro g h
  apply dz_inj
  change dZ (v.b g h - b g h) = _
  simp only [map_sub, map_add, ha, ← v.lift_boundary, hb]
  abel

private theorem stable_det {R : Type} [CommRing R] {n : ℕ} (g : MatUnit R n) :
    Matrix.GeneralLinearGroup.det (stabilize g) = Matrix.GeneralLinearGroup.det g := by
  apply Units.ext
  change Matrix.det (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks g.val 0 0 (1 : Matrix (Fin 1) (Fin 1) R))) = Matrix.det g.val
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private theorem kone_ext {R B : Type} [CommRing R] [AddCommGroup B]
    (f g : KOne R →+ B) (h : ∀ n (x : MatUnit R n), f (ofGL x) = g (ofGL x)) :
    f = g := by
  have hh : f.comp (QuotientAddGroup.mk' (relations R)) =
      g.comp (QuotientAddGroup.mk' (relations R)) := by
    apply FreeAbelianGroup.lift_ext
    intro x
    exact h x.1 x.2
  apply DFunLike.ext
  intro x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (relations R) x
  exact DFunLike.congr_fun hh y

private def determinant {R : Type} [CommRing R] : KOne R →+ Additive Rˣ :=
  QuotientAddGroup.lift (relations R)
    (FreeAbelianGroup.lift fun x : Generators R => Additive.ofMul (Matrix.GeneralLinearGroup.det x.2)) (by
      rw [relations, AddSubgroup.closure_le]
      rintro y (⟨n, g, h, rfl⟩ | ⟨n, g, rfl⟩)
      · change FreeAbelianGroup.lift _ _ = 0
        simp only [map_sub, map_add, symbol, FreeAbelianGroup.lift_apply_of, map_mul]
        exact sub_self _
      · change FreeAbelianGroup.lift _ _ = 0
        simp [symbol, stable_det])

private theorem determinant_of {R : Type} [CommRing R] {n : ℕ} (g : MatUnit R n) :
    (determinant (ofGL g)).toMul = Matrix.GeneralLinearGroup.det g := by
  change (FreeAbelianGroup.lift
    (fun x : Generators R => Additive.ofMul (Matrix.GeneralLinearGroup.det x.2))
    (FreeAbelianGroup.of ⟨n, g⟩)).toMul = _
  rw [FreeAbelianGroup.lift_apply_of]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_34801_c2.main := by
  have hexp (z : ℂ) : expHom z = 0 ↔ ∃ n, dZ n = z := by
    rw [← exp_one]
    exact ⟨fun h => congrArg (fun u : Additive ℂˣ => (u.toMul : ℂ)) h,
      fun h => Units.ext h⟩
  have hsur : Function.Surjective expHom := by
    intro u
    refine ⟨Complex.log (u.toMul : ℂ), Units.ext ?_⟩
    exact Complex.exp_log u.toMul.ne_zero
  obtain ⟨E, hE⟩ := descent dZ expHom hexp hsur
  obtain ⟨P, hP⟩ := descent dR Complex.reAddGroupHom re_zero
    (fun x => ⟨(x : ℂ), Complex.ofReal_re x⟩)
  let r := QuotientAddGroup.lift dZ.range qR (by
    rintro _ ⟨n, rfl⟩
    apply (QuotientAddGroup.eq_zero_iff _).2
    exact ⟨(n : ℝ), by simp [dr, dz]⟩)
  have he (z : ℂ) : ((E (qZ z)).toMul : ℂ) = Complex.exp z := by rw [qZ, hE]; rfl
  have hr (z : ℂ) : r (qZ z) = qR z := rfl
  have hp (z : ℂ) : P (qR z) = z.re := hP z
  refine ⟨universal, E, r, P, he, hr, hp, ?_⟩
  intro F _ _
  let D : KOne (𝓞 F) →+ Additive (𝓞 F)ˣ := determinant
  let f (σ : F →+* ℂ) := σ.comp (algebraMap (𝓞 F) F)
  let c (σ : F →+* ℂ) : KOne (𝓞 F) →+ HZ :=
    E.symm.toAddMonoidHom.comp ((Units.map (f σ).toMonoidHom).toAdditive.comp D)
  have hc (x : KOne (𝓞 F)) (σ : F →+* ℂ) :
      ((E (c σ x)).toMul : ℂ) = σ ((D x).toMul : F) := by
    change ((E (E.symm _)).toMul : ℂ) = _
    rw [E.apply_symm_apply]
    rfl
  have compat {n} (u : DeligneTwo (MatUnit ℂ n)) (hu : RepresentsCOne u)
      (σ : F →+* ℂ) (g : MatUnit (𝓞 F) n) :
      c σ (ofGL g) = qZ (u.l (Matrix.GeneralLinearGroup.map (f σ) g)) := by
    apply E.injective
    apply Units.ext
    change ((E (c σ (ofGL g))).toMul : ℂ) =
      ((E (qZ (u.l (Matrix.GeneralLinearGroup.map (f σ) g)))).toMul : ℂ)
    rw [hc, he, hu, show (D (ofGL g)).toMul = _ from determinant_of g]
    exact (congrArg (fun u : ℂˣ => (u : ℂ))
      (Matrix.GeneralLinearGroup.map_det (f σ) g)).symm
  refine ⟨D, c, fun _ g => determinant_of g, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    let m : Matrix (Fin 1) (Fin 1) (𝓞 F) := fun _ _ => u.toMul
    have hm : m.det = u.toMul.val := Matrix.det_fin_one m
    let g := Matrix.GeneralLinearGroup.mk'' m (hm ▸ u.toMul.isUnit)
    refine ⟨ofGL g, ?_⟩
    change (D (ofGL g)).toMul = u.toMul
    rw [determinant_of g]
    exact Units.ext hm
  · intro n
    obtain ⟨u, hu, _⟩ := universal n
    exact ⟨u, hu, compat u hu⟩
  · intro c' h
    funext σ
    apply kone_ext
    intro n g
    obtain ⟨u, hu, hgu⟩ := h n
    exact (hgu σ g).trans (compat u hu σ g).symm
  · intro x σ
    refine ⟨hc x σ, ?_⟩
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective dZ.range (c σ x)
    change qZ z = c σ x at hz
    rw [← hz, hr, hp, ← hc x σ, ← hz, he, Complex.norm_exp, Real.log_exp]
  · intro x
    funext w
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective dZ.range (c w.val.embedding x)
    change qZ z = c w.val.embedding x at hz
    rw [← hz, hr, hp]
    have hh := hc x w.val.embedding
    rw [← hz, he] at hh
    simp [NumberField.Units.logEmbedding, ← InfinitePlace.norm_embedding_eq, ← hh, Complex.norm_exp, Real.log_exp]
