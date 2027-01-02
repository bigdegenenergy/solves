import OMAStatements.S_mo_262682_c2

open OMA.S_mo_262682_c2

private theorem descend (p d a b : ℤ) (hd : 0 < d)
    (hab : a ^ 2 + b ^ 2 = p * d ^ 2) :
    (∃ m n : ℤ, a = d * m ∧ b = d * n ∧ m ^ 2 + n ^ 2 = p) ∨
    ∃ k r s : ℤ, 0 < k ∧ k < d ∧ r ^ 2 + s ^ 2 = p * k ^ 2 := by
  let m := (a + d / 2) / d
  let n := (b + d / 2) / d
  let u := a - d * m
  let v := b - d * n
  have bound (z : ℤ) : -(d / 2) ≤ z - d * ((z + d / 2) / d) ∧
      z - d * ((z + d / 2) / d) ≤ d / 2 := by
    have hh := Int.mul_ediv_add_emod (z + d / 2) d
    have hl := Int.emod_nonneg (z + d / 2) (ne_of_gt hd)
    have hr := Int.emod_lt_of_pos (z + d / 2) hd
    omega
  obtain ⟨hu₁, hu₂⟩ := bound a
  obtain ⟨hv₁, hv₂⟩ := bound b
  change -(d / 2) ≤ u at hu₁
  change u ≤ d / 2 at hu₂
  change -(d / 2) ≤ v at hv₁
  change v ≤ d / 2 at hv₂
  have ea : a = u + d * m := by dsimp [u]; ring
  have eb : b = v + d * n := by dsimp [v]; ring
  by_cases hz : u = 0 ∧ v = 0
  · have ha : a = d * m := by simpa [hz.1] using ea
    have hb : b = d * n := by simpa [hz.2] using eb
    left
    refine ⟨m, n, ha, hb, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hd))
    calc
      d ^ 2 * (m ^ 2 + n ^ 2) = a ^ 2 + b ^ 2 := by rw [ha, hb]; ring
      _ = d ^ 2 * p := hab.trans (mul_comm _ _)
  right
  let k := p * d - 2 * (a * m + b * n) + d * (m ^ 2 + n ^ 2)
  have hk : u ^ 2 + v ^ 2 = d * k := by
    dsimp [u, v, k]
    linear_combination hab
  have hpos : 0 < u ^ 2 + v ^ 2 := by
    push_neg at hz
    by_cases h : u = 0
    · nlinarith [sq_pos_of_ne_zero (hz h)]
    · nlinarith [sq_pos_of_ne_zero h]
  have ht : u ^ 2 + v ^ 2 < d ^ 2 := by
    have hh : 0 ≤ d / 2 := by omega
    have hhalf : 2 * (d / 2) ≤ d := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hu₂) (show 0 ≤ d / 2 + u by omega),
      mul_nonneg (sub_nonneg.mpr hv₂) (show 0 ≤ d / 2 + v by omega),
      mul_nonneg (sub_nonneg.mpr hhalf) (show 0 ≤ d + 2 * (d / 2) by omega),
      sq_pos_of_ne_zero (ne_of_gt hd)]
  let c := m ^ 2 + n ^ 2 - p
  have hc : k + 2 * (m * u + n * v) + d * c = 0 := by
    dsimp [k, c, u, v]
    ring
  refine ⟨k, k * m + c * u, k * n + c * v, ?_, ?_, ?_⟩
  · by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hd.le h)) (hk ▸ hpos)
  · by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h hd.le)) (by rw [hk, pow_two] at ht; exact ht)
  · have hmn : m ^ 2 + n ^ 2 - p = c := rfl
    linear_combination c * k * hc + c ^ 2 * hk + k ^ 2 * hmn

private theorem integral_of_den (p : ℤ) (N : ℕ) :
    ∀ d a b : ℤ, d.natAbs = N → 0 < d → a ^ 2 + b ^ 2 = p * d ^ 2 →
      ∃ m n : ℤ, m ^ 2 + n ^ 2 = p := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro d a b hN hd hab
    rcases descend p d a b hd hab with ⟨m, n, _, _, h⟩ | ⟨k, r, s, hk, hkd, h⟩
    · exact ⟨m, n, h⟩
    · apply ih k.natAbs (by omega) k r s rfl hk h

private theorem integral_of_rat (p : ℕ) (a b : ℚ) (h : a ^ 2 + b ^ 2 = p) :
    ∃ m n : ℤ, m ^ 2 + n ^ 2 = p := by
  let d : ℤ := (a.den : ℤ) * (b.den : ℤ)
  let x : ℤ := a.num * (b.den : ℤ)
  let y : ℤ := b.num * (a.den : ℤ)
  have ha : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos
  have hb : (0 : ℚ) < b.den := by exact_mod_cast b.den_pos
  refine integral_of_den p d.natAbs d x y rfl (by dsimp [d]; positivity) ?_
  have ex : (x : ℚ) = a * (d : ℚ) := by
    simp only [x, d, Int.cast_mul, Int.cast_natCast]
    rw [← mul_assoc, (eq_div_iff ha.ne').mp a.num_div_den.symm]
  have ey : (y : ℚ) = b * (d : ℚ) := by
    simp only [y, d, Int.cast_mul, Int.cast_natCast]
    rw [mul_comm (a.den : ℚ), ← mul_assoc, (eq_div_iff hb.ne').mp b.num_div_den.symm]
  exact_mod_cast (show (x : ℚ) ^ 2 + (y : ℚ) ^ 2 = (p : ℚ) * (d : ℚ) ^ 2 by
    rw [ex, ey]
    linear_combination (d : ℚ) ^ 2 * h)

private theorem prime_squares (p : ℕ) (hp : p.Prime) :
    (∃ a b : ℤ, a ^ 2 + b ^ 2 = p) ↔ p = 2 ∨ p % 4 = 1 := by
  constructor
  · rintro ⟨a, b, hab⟩
    rcases hp.eq_two_or_odd with h | h
    · exact Or.inl h
    right
    have hs : ∀ z : ZMod 4, z ^ 2 = 0 ∨ z ^ 2 = 1 := by decide
    have he : (a : ZMod 4) ^ 2 + (b : ZMod 4) ^ 2 = (p : ZMod 4) := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 4)) hab
    have hp3 : p % 4 ≠ 3 := by
      intro h3
      have he3 := (ZMod.natCast_eq_natCast_iff' p 3 4).2 (by simpa using h3)
      rw [he3] at he
      rcases hs (a : ZMod 4) with ha | ha <;>
        rcases hs (b : ZMod 4) with hb | hb <;> rw [ha, hb] at he <;> exact (by decide : ¬ _ ) he
    omega
  · intro h
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (show p % 4 ≠ 3 by rcases h with h | h <;> omega)
    exact ⟨a, b, by exact_mod_cast hab⟩

private theorem criterion {A B : Type} [CommGroup A] [CommGroup B]
    (D : Descent A B) (x : A) (h : D.f (D.sigma x) = D.f x) :
    (D.delta x h = 1 ↔ ∃ y, D.f y = D.f x ∧ D.sigma y = y) := by
  change QuotientGroup.mk _ = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  change (∃ u ∈ D.f.ker, D.change u = D.sigma x / x) ↔ _
  simp only [MonoidHom.mem_ker, Descent.change, MonoidHom.div_apply, MonoidHom.id_apply]
  constructor
  · rintro ⟨u, hu, he⟩
    refine ⟨x / u, by simp [map_div, hu], ?_⟩
    rw [map_div]
    calc
      D.sigma x / D.sigma u = (D.sigma x / x) / (D.sigma u / u) * (x / u) := by simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      _ = x / u := by rw [he]; simp
  · rintro ⟨y, hy, hs⟩
    refine ⟨x / y, by simp [map_div, hy], ?_⟩
    rw [map_div, hs, div_div_div_cancel_right]

theorem OMA.solution : type_of% @OMA.S_mo_262682_c2.main := by
  refine ⟨?_, ?_, ?_, descend⟩
  · intro A B _ _ D x h
    refine ⟨?_, criterion D x h⟩
    intro y hy he
    change QuotientGroup.mk _ = QuotientGroup.mk _
    rw [QuotientGroup.eq]
    change ∃ u ∈ D.f.ker, D.change u = (D.sigma y / y)⁻¹ * (D.sigma x / x)
    refine ⟨x / y, by simp [MonoidHom.mem_ker, map_div, he], ?_⟩
    simp only [Descent.change, MonoidHom.div_apply, MonoidHom.id_apply, map_div]
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  · let z : K := ⟨0, 1⟩
    have hz : IsUnit z := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
      (isUnit_iff_ne_zero.mpr (by norm_num [z, QuadraticAlgebra.norm_def]))
    let x := hz.unit
    have hx : (x : K) = z := hz.unit_spec
    have hs : (kummer.f x : K) = 2 := by
      change (x : K) ^ 2 = 2
      rw [hx, pow_two]
      ext <;> norm_num [z] <;> rfl
    have h : kummer.f (kummer.sigma x) = kummer.f x := by
      apply Units.ext
      change (star (x : K)) ^ 2 = (kummer.f x : K)
      rw [← star_pow]
      change star (kummer.f x : K) = (kummer.f x : K)
      rw [hs]
      simp
    have hq : ¬ ∃ q : ℚ, q ^ 2 = 2 := by
      rintro ⟨q, hq⟩
      exact (Rat.isSquare_natCast_iff.not.mpr Nat.prime_two.not_isSquare)
        ⟨q, by simpa [pow_two] using hq.symm⟩
    have hn : kummer.delta x h ≠ 1 := by
      intro hd
      obtain ⟨y, hy, hf⟩ := (criterion kummer x h).mp hd
      have hi := congrArg (fun u : Kˣ => (u : K).im) hf
      change -(y : K).im = (y : K).im at hi
      have hi0 : (y : K).im = 0 := by linarith
      have hy2 : (y : K) ^ 2 = 2 := by
        change (kummer.f y : K) = 2
        rw [hy, hs]
      apply hq
      refine ⟨(y : K).re, ?_⟩
      have hh := congrArg (fun u : K => u.re) hy2
      change ((y : K) ^ 2).re = (2 : ℚ) at hh
      simpa [pow_two, hi0] using hh
    exact ⟨x, hs, h, ⟨fun hs => (hn hs).elim, fun hs => (hq hs).elim⟩, hn⟩
  · intro p hp
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have hpL : IsUnit (p : L) := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
      (isUnit_iff_ne_zero.mpr (by rw [QuadraticAlgebra.norm_natCast]; exact pow_ne_zero 2 hpq))
    let x : Lˣ × Lˣ := (hpL.unit, 1)
    have hx : (normDescent.f x : L) = p := by
      change (hpL.unit : L) * 1 = p
      rw [mul_one, hpL.unit_spec]
    have h : normDescent.f (normDescent.sigma x) = normDescent.f x := by
      apply Units.ext
      change star (1 : L) * star (hpL.unit : L) = (normDescent.f x : L)
      rw [star_one, one_mul, hpL.unit_spec, hx, star_natCast]
    have hr : normDescent.delta x h = 1 ↔ ∃ a b : ℚ, a ^ 2 + b ^ 2 = p := by
      rw [criterion normDescent x h]
      constructor
      · rintro ⟨⟨u, v⟩, hf, hs⟩
        have hv : star u = v := congrArg Prod.snd hs
        have hn : (u : L) * star (u : L) = p := by
          change (u : L) * ((star u : Lˣ) : L) = p
          rw [hv]
          exact (congrArg (fun w : Lˣ => (w : L)) hf).trans hx
        refine ⟨(u : L).re, (u : L).im, ?_⟩
        rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hn
        have he := congrArg (fun w : L => w.re) hn
        change (u : L).norm = (p : ℚ) at he
        simpa [QuadraticAlgebra.norm_def, pow_two] using he
      · rintro ⟨a, b, hab⟩
        let z : L := ⟨a, b⟩
        have hz : z.norm = (p : ℚ) := by
          simpa [z, QuadraticAlgebra.norm_def, pow_two] using hab
        have hu : IsUnit z := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
          (isUnit_iff_ne_zero.mpr (by rwa [hz]))
        let u := hu.unit
        refine ⟨(u, star u), ?_, ?_⟩
        · apply Units.ext
          change (u : L) * star (u : L) = (normDescent.f x : L)
          rw [hu.unit_spec, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hz, hx, map_natCast]
        · change (star (star u), star u) = (u, star u)
          rw [star_star]
    have hi : normDescent.delta x h = 1 ↔ ∃ a b : ℤ, a ^ 2 + b ^ 2 = p := by
      rw [hr]
      exact ⟨fun ⟨a, b, h⟩ => integral_of_rat p a b h,
        fun ⟨a, b, h⟩ => ⟨a, b, by exact_mod_cast h⟩⟩
    exact ⟨x, hx, h, hr, hi, fun hp' => hi.trans (prime_squares p hp')⟩
