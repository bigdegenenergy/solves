import OMAStatements.S_mo_403921_c3

/-!
The quotient is tested using the tensor square and its reduction modulo the residue
characteristic. The ideal criteria give the vanishing cases for all four small residue
field sizes. The common-denominator argument for localized integers follows
mo-403921-c2.
-/

open scoped TensorProduct
open OMA.S_mo_403921_c3 IsLocalRing

namespace OMA.P_mo_403921_c3

variable {A : Type} [CommRing A]

private lemma vec (v : Fin 2 → A) : ![v 0, v 1] = v := by
  funext i
  fin_cases i <;> rfl

private lemma linear_zero_of_wedge {M : Type*} [AddCommGroup M] [Module ℤ M]
    (f : (⋀[ℤ]^2 A) →ₗ[ℤ] M) (h : ∀ a b, f (wedge A a b) = 0) : ∀ z, f z = 0 := by
  have hker : (⊤ : Submodule ℤ (⋀[ℤ]^2 A)) ≤ LinearMap.ker f := by
    rw [← exteriorPower.ιMulti_span ℤ 2 A, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    apply LinearMap.mem_ker.mpr
    simpa only [wedge, vec] using h (v 0) (v 1)
  exact fun z => LinearMap.mem_ker.mp (hker Submodule.mem_top)

private abbrev Tensor (A : Type) [CommRing A] := A ⊗[ℤ] A

/-- The diagonal unit relations on the tensor square generate an ideal. -/
private def tensorRelations (A : Type) [CommRing A] : Ideal (Tensor A) :=
  Ideal.span {t | ∃ u : Aˣ, t = (((u : A)^2) ⊗ₜ[ℤ] ((u : A)^2)) - 1}

private abbrev T (A : Type) [CommRing A] := Tensor A ⧸ tensorRelations A

private instance : CommRing (T A) := Ideal.Quotient.commRing (tensorRelations A)

private noncomputable def left : A →+* T A :=
  (Ideal.Quotient.mk (tensorRelations A)).comp Algebra.TensorProduct.includeLeftRingHom

private noncomputable def right : A →+* T A :=
  (Ideal.Quotient.mk (tensorRelations A)).comp Algebra.TensorProduct.includeRight.toRingHom

private lemma tensor_pair (a b : A) :
    Ideal.Quotient.mk (tensorRelations A) (a ⊗ₜ[ℤ] b) = left a * right b := by
  change _ = Ideal.Quotient.mk (tensorRelations A) (a ⊗ₜ[ℤ] 1) *
    Ideal.Quotient.mk (tensorRelations A) (1 ⊗ₜ[ℤ] b)
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private def Good {R : Type*} [CommRing R] (f g : A →+* R) : Prop :=
  ∀ u : A, IsUnit u → (f u * g u)^2 = 1

private lemma good_tensor : Good (R := T A) (left (A := A)) (right (A := A)) := by
  intro u hu
  rcases hu with ⟨v, rfl⟩
  change (left (v : A) * right (v : A)) ^ (2 : ℕ) = (1 : T A)
  refine (mul_pow (left (v : A)) (right (v : A)) 2).trans ?_
  rw [← map_pow, ← map_pow, ← tensor_pair, ← sub_eq_zero, ← map_one
    (Ideal.Quotient.mk (tensorRelations A)), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨v, rfl⟩

private lemma Good.map {R S : Type*} [CommRing R] [CommRing S] {f g : A →+* R}
    (h : Good f g) (k : R →+* S) : Good (k.comp f) (k.comp g) := by
  intro a ha
  simpa only [RingHom.comp_apply, map_pow, map_mul, map_one] using congrArg k (h a ha)

private lemma Good.swap {R : Type*} [CommRing R] {f g : A →+* R}
    (h : Good f g) : Good g f := fun a ha => by rw [mul_comm]; exact h a ha

private noncomputable def pairing : A →ₗ[ℤ] A →ₗ[ℤ] Coinvariants A :=
  (LinearMap.llcomp ℤ A (⋀[ℤ]^2 A) (Coinvariants A) (relations A).mkQ).comp
    (((MultilinearMap.ofSubsingletonₗ ℤ A (⋀[ℤ]^2 A) (S := ℤ) (0 : Fin 1)).symm.toLinearMap).comp
      (exteriorPower.ιMulti ℤ 2).toMultilinearMap.curryLeft)

private lemma pairing_apply (a b : A) : pairing a b = (relations A).mkQ (wedge A a b) := by
  change (relations A).mkQ (exteriorPower.ιMulti ℤ 2 (Fin.cons a (fun _ => b))) = _
  rfl

private noncomputable def tensorLinear : Tensor A →ₗ[ℤ] Coinvariants A :=
  (TensorProduct.lift pairing).toAddMonoidHom.toIntLinearMap

private lemma tensorLinear_tmul (a b : A) :
    tensorLinear (a ⊗ₜ[ℤ] b) = (relations A).mkQ (wedge A a b) := by
  change (TensorProduct.lift pairing) (a ⊗ₜ[ℤ] b) = _
  rw [TensorProduct.lift.tmul, pairing_apply]

private lemma tensor_rel_zero :
    (tensorRelations A).restrictScalars ℤ ≤ LinearMap.ker tensorLinear := by
  intro t ht
  have h : ∀ w : Tensor A, tensorLinear (t * w) = 0 := by
    refine Submodule.span_induction (R := Tensor A)
      (p := fun z _ => ∀ w, tensorLinear (z * w) = 0) ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨u, rfl⟩ w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [sub_mul, one_mul, Algebra.TensorProduct.tmul_mul_tmul, map_sub,
          tensorLinear_tmul, tensorLinear_tmul, ← map_sub]
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨u, a, b, rfl⟩)
      | add z w hz hw => rw [mul_add, map_add, hz, hw, add_zero]
    · simp
    · intro x y _ _ hx hy w
      rw [add_mul, map_add, hx, hy, add_zero]
    · intro k z _ hz w
      change tensorLinear (k * z * w) = 0
      rw [mul_comm k z, mul_assoc]
      exact hz _
  exact LinearMap.mem_ker.mpr (by simpa using h 1)

private noncomputable def toCoinvariants : T A →ₗ[ℤ] Coinvariants A :=
  ((tensorRelations A).restrictScalars ℤ).liftQ tensorLinear tensor_rel_zero

private lemma toCoinvariants_pair (a b : A) :
    toCoinvariants (left a * right b) = (relations A).mkQ (wedge A a b) := by
  rw [← tensor_pair]
  exact tensorLinear_tmul a b

private lemma zero_of_tensor_nat (h : Function.Surjective (fun n : ℕ => (n : T A))) :
    Subsingleton (Coinvariants A) := by
  have hone : toCoinvariants (1 : T A) = 0 := by
    have he := toCoinvariants_pair (1 : A) 1
    have he' : toCoinvariants (1 : T A) = (relations A).mkQ (wedge A 1 1) := by
      calc
        toCoinvariants (1 : T A) = toCoinvariants ((1 : T A) * 1) :=
          congrArg toCoinvariants (one_mul (1 : T A)).symm
        _ = _ := by simpa only [map_one] using he
    rw [he', wedge]
    have hv : exteriorPower.ιMulti ℤ 2 (![1, 1] : Fin 2 → A) = 0 :=
      (exteriorPower.ιMulti ℤ 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
    rw [hv, map_zero]
  have hz : ∀ t : T A, toCoinvariants t = 0 := by
    intro t
    obtain ⟨n, rfl⟩ := h t
    change toCoinvariants (n : T A) = 0
    rw [← nsmul_one, map_nsmul, hone, nsmul_zero]
  have hq := linear_zero_of_wedge (relations A).mkQ
    (fun a b => (toCoinvariants_pair a b).symm.trans (hz _))
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := (relations A).mkQ_surjective x
  obtain ⟨y, rfl⟩ := (relations A).mkQ_surjective y
  rw [hq x, hq y]

/-- A nilpotent integer can be removed from the cyclicity test. -/
private lemma tensor_nat_of_reduction {R : Type*} [CommRing R] (p e : ℕ)
    (hpow : (p : R)^e = 0)
    (h : Function.Surjective (fun n : ℕ => (n : R ⧸ Ideal.span {(p : R)}))) :
    Function.Surjective (fun n : ℕ => (n : R)) := by
  let I := Ideal.span {(p : R)}
  have app : ∀ (k : ℕ) (x : R), ∃ (n : ℕ) (y : R), x = n + (p : R)^k * y := by
    intro k
    induction k with
    | zero => intro x; exact ⟨0, x, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨n, y, hy⟩ := ih x
      obtain ⟨m, hm⟩ := h (Ideal.Quotient.mk I y)
      change (m : R ⧸ I) = Ideal.Quotient.mk I y at hm
      have hmem : y - (m : R) ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_sub, map_natCast, hm, sub_self]
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem
      refine ⟨n + p^k * m, z, ?_⟩
      push_cast
      rw [hy, pow_succ]
      linear_combination (p : R)^k * hz
  intro x
  obtain ⟨n, y, hy⟩ := app e x
  exact ⟨n, by simpa [hpow] using hy.symm⟩


section Local

variable [IsLocalRing A]
variable {R : Type*} [CommRing R]

private lemma unit_residue {a : A} (h : residue A a ≠ 0) : IsUnit a :=
  (residue_ne_zero_iff_isUnit a).mp h

private lemma plus_unit {a : A} (ha : a ∈ maximalIdeal A) : IsUnit (1 + a) := by
  apply unit_residue
  simp [(residue_eq_zero_iff a).mpr ha]

private lemma minus_unit {a : A} (ha : a ∈ maximalIdeal A) : IsUnit (1 - a) := by
  apply unit_residue
  simp [(residue_eq_zero_iff a).mpr ha]

/-- Comparing the principal units for x, x squared, and their sum gives nilpotence. -/
private lemma two_square_zero {f g : A →+* R} (hg : Good f g) (h2 : (2 : R) = 0)
    (x : A) (hx : x ∈ maximalIdeal A) : f x ^ 8 = 0 := by
  have hsum (a b : R) : (a + b)^2 = a^2 + b^2 := by
    linear_combination (a*b) * h2
  have hrel (z : A) (hz : z ∈ maximalIdeal A) :
      f z ^ 2 + g z ^ 2 + f z ^ 2 * g z ^ 2 = 0 := by
    have h := hg (1 + z) (plus_unit hz)
    rw [map_add, map_add, map_one, map_one, mul_pow, hsum, hsum] at h
    linear_combination h
  let a := f x ^ 2
  let b := g x ^ 2
  have h₁ : a + b + a*b = 0 := hrel x hx
  have h₂ : a^2 + b^2 + a^2*b^2 = 0 := by
    have h := congrArg (fun r : R => r^2) h₁
    simp only [hsum, mul_pow, zero_pow (by decide : 2 ≠ 0)] at h
    exact h
  have h₃ : (a+a^2) + (b+b^2) + (a+a^2)*(b+b^2) = 0 := by
    have h := hrel (x+x^2) ((maximalIdeal A).add_mem hx (Ideal.pow_mem_of_mem _ hx 2 (by decide)))
    simpa only [map_add, map_pow, hsum, a, b] using h
  have hab : a^2*b^2 = 0 := by
    linear_combination a*b*h₁ - h₃ + h₁ + h₂
  have ha : a^4 = 0 := by
    linear_combination a^2*(a-b-a*b)*h₁ + (1+a)^2*hab
  simpa only [a, ← pow_mul] using ha

/-- The principal units for x and its negative force the square of its image to vanish. -/
private lemma odd_square_zero {f g : A →+* R} (hg : Good f g)
    (hA : IsUnit (2 : A)) (x : A) (hx : x ∈ maximalIdeal A) : f x ^ 2 = 0 := by
  let a := f x
  let b := g x
  let s := a + b
  let t := a * b
  have hp : (1 + t + s)^2 = 1 := by
    have h := hg (1+x) (plus_unit hx)
    simp only [map_add, map_one] at h
    linear_combination h
  have hm : (1 + t - s)^2 = 1 := by
    have h := hg (1-x) (minus_unit hx)
    simp only [map_sub, map_one] at h
    linear_combination h
  have hu : IsUnit (2 : R) := by simpa only [map_ofNat] using hA.map f
  have h4 : IsUnit (4 : R) := by convert hu.pow 2 using 1 <;> norm_num
  have hs : (1+t)*s = 0 := by
    apply h4.mul_right_inj.mp
    rw [mul_zero]
    linear_combination hp - hm
  have hs3 : s^3 - s = 0 := by
    linear_combination s * hp - (1+t+2*s)*hs
  have hsa : s*(a^2-1) = s^2*a := by
    change (a+b)*(a^2-1) = (a+b)^2*a
    change (1+a*b)*(a+b) = 0 at hs
    linear_combination -hs
  have hpol : s * ((a^2-1)^2-a^2) = 0 := by
    linear_combination (a^2-1+s*a)*hsa + a^2*hs3
  have hunit : IsUnit ((a^2-1)^2-a^2) := by
    have hu' : IsUnit ((x^2-1)^2-x^2) := by
      apply unit_residue
      simp [(residue_eq_zero_iff x).mpr hx]
    simpa only [map_sub, map_pow, map_one, a] using hu'.map f
  have hs0 : s = 0 := by
    apply hunit.mul_left_inj.mp
    simpa using hpol
  have ht : t*(t+2) = 0 := by linear_combination hp - (2+2*t+s)*hs0
  have hta : t*(a^2-2) = 0 := by
    change (a*b)*(a^2-2) = 0
    change (a*b)*(a*b+2) = 0 at ht
    change a+b = 0 at hs0
    linear_combination a^2*b*hs0 - ht
  have hu2 : IsUnit (a^2-2) := by
    have hu' : IsUnit (x^2-2) := by
      apply unit_residue
      have hne := (residue_ne_zero_iff_isUnit (2 : A)).mpr hA
      simpa [(residue_eq_zero_iff x).mpr hx] using hne
    simpa only [map_sub, map_pow, map_ofNat, a] using hu'.map f
  have ht0 : t = 0 := by
    apply hu2.mul_left_inj.mp
    simpa using hta
  change a^2 = 0
  change a+b = 0 at hs0
  change a*b = 0 at ht0
  linear_combination a*hs0 - ht0

private lemma smallIdeal_le {p : ℕ} (hp : (p : A) ∈ maximalIdeal A) :
    smallIdeal A p ≤ maximalIdeal A := by
  unfold smallIdeal
  refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hp) ?_
  split
  · rw [Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact Ideal.pow_mem_of_mem _ hx 2 (by decide)
  · exact Ideal.pow_le_self (by decide)

private lemma kernel_two {f g : A →+* R} (h : Good f g) (hf : (2 : R) = 0)
    (heq : smallIdeal A 2 = maximalIdeal A) : maximalIdeal A ≤ RingHom.ker f := by
  let sq : R →+* R :=
    { toFun := fun x => x ^ 2
      map_one' := one_pow _
      map_zero' := zero_pow (by decide)
      map_mul' := fun _ _ => mul_pow _ _ _
      map_add' := fun a b => by linear_combination a*b*hf }
  have descend (k : A →+* R) (hk : ∀ x ∈ maximalIdeal A, k x ^ 2 = 0) :
      maximalIdeal A ≤ RingHom.ker k := by
    rw [← heq, smallIdeal, if_pos rfl]
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) (Ideal.span_le.mpr ?_)
    · change k ((2 : ℕ) : A) = 0
      simpa only [Nat.cast_two, map_ofNat] using hf
    · rintro _ ⟨x, hx, rfl⟩
      change k (x^2) = 0
      rw [map_pow]
      exact hk x hx
  have h4 := descend (sq.comp (sq.comp f)) (fun x hx => by
    change ((f x ^ 2)^2)^2 = 0
    simpa only [← pow_mul] using two_square_zero h hf x hx)
  have h' := descend (sq.comp f) (fun x hx => h4 hx)
  exact descend f (fun x hx => h' hx)

private lemma kernel_odd {f g : A →+* R} (h : Good f g) (hA : IsUnit (2 : A))
    {p : ℕ} (hp : p ≠ 2) (hf : (p : R) = 0)
    (heq : smallIdeal A p = maximalIdeal A) : maximalIdeal A ≤ RingHom.ker f := by
  rw [← heq, smallIdeal, if_neg hp]
  refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) ?_
  · change f (p : A) = 0
    rwa [map_natCast]
  · rw [pow_two, Ideal.mul_le]
    intro x hx y hy
    change f (x*y) = 0
    rw [map_mul]
    have hh := odd_square_zero h hA (x+y) ((maximalIdeal A).add_mem hx hy)
    rw [map_add] at hh
    have he : (2 : R) * (f x * f y) = 0 := by
      linear_combination hh - odd_square_zero h hA x hx - odd_square_zero h hA y hy
    have hu : IsUnit (2 : R) := by simpa only [map_ofNat] using hA.map f
    exact hu.mul_right_inj.mp (by simpa using he)

end Local

section PrimeResidue

variable [IsLocalRing A] {p : ℕ}

private lemma mem_of_zmod (r : A →+* ZMod p) (hr : RingHom.ker r = maximalIdeal A)
    (a : A) : r a = 0 ↔ a ∈ maximalIdeal A := by
  rw [← hr]
  exact RingHom.mem_ker

private lemma unit_of_zmod (r : A →+* ZMod p) (hr : RingHom.ker r = maximalIdeal A)
    {a : A} (ha : r a ≠ 0) : IsUnit a := by
  apply unit_residue
  exact fun h => ha ((mem_of_zmod r hr a).mpr ((residue_eq_zero_iff a).mp h))

private lemma nat_of_kernel [NeZero p] (r : A →+* ZMod p) (hr : RingHom.ker r = maximalIdeal A)
    {R : Type*} [CommRing R] (f : A →+* R) (hf : maximalIdeal A ≤ RingHom.ker f)
    (a : A) : ∃ n : ℕ, f a = n := by
  have hm : a - ((r a).val : A) ∈ maximalIdeal A := by
    apply (mem_of_zmod r hr _).mp
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have h := RingHom.mem_ker.mp (hf hm)
  rw [map_sub, map_natCast, sub_eq_zero] at h
  exact ⟨(r a).val, h⟩

private lemma tensor_good_pow (n : ℕ) (hu : IsUnit (n : A)) :
    (n : T A)^4 = 1 := by
  have h := (good_tensor (A := A)) (n : A) hu
  rw [map_natCast, map_natCast, ← pow_two, ← pow_mul] at h
  exact h

private lemma tensor_two_pow (r : A →+* ZMod 2) (hr : RingHom.ker r = maximalIdeal A) :
    (2 : T A)^4 = 0 := by
  have h3 : IsUnit ((3 : ℕ) : A) := unit_of_zmod r hr (by rw [map_natCast]; decide)
  have h5 : IsUnit ((5 : ℕ) : A) := unit_of_zmod r hr (by rw [map_natCast]; decide)
  have hv : (5 : T A) * (2 : T A)^4 = 0 := by
    have h := tensor_good_pow 3 h3
    change (3 : T A)^4 = 1 at h
    linear_combination h
  have h5' : IsUnit (5 : T A) := by simpa only [Nat.cast_ofNat, map_ofNat] using h5.map (left (A := A))
  exact h5'.mul_right_inj.mp (hv.trans (mul_zero (5 : T A)).symm)

private lemma tensor_three_pow (r : A →+* ZMod 3) (hr : RingHom.ker r = maximalIdeal A) :
    (3 : T A)^1 = 0 := by
  have h2 : IsUnit ((2 : ℕ) : A) := unit_of_zmod r hr (by rw [map_natCast]; decide)
  have h5 : IsUnit ((5 : ℕ) : A) := unit_of_zmod r hr (by rw [map_natCast]; decide)
  have hv : (5 : T A) * (3 : T A)^1 = 0 := by
    have h := tensor_good_pow 2 h2
    change (2 : T A)^4 = 1 at h
    linear_combination h
  have h5' : IsUnit (5 : T A) := by simpa only [Nat.cast_ofNat, map_ofNat] using h5.map (left (A := A))
  exact h5'.mul_right_inj.mp (hv.trans (mul_zero (5 : T A)).symm)

private lemma tensor_five_pow (r : A →+* ZMod 5) (hr : RingHom.ker r = maximalIdeal A) :
    (5 : T A)^1 = 0 := by
  have h2 : IsUnit ((2 : ℕ) : A) := unit_of_zmod r hr (by rw [map_natCast]; decide)
  have h3 : IsUnit ((3 : ℕ) : A) := unit_of_zmod r hr (by rw [map_natCast]; decide)
  have hv : (3 : T A) * (5 : T A)^1 = 0 := by
    have h := tensor_good_pow 2 h2
    change (2 : T A)^4 = 1 at h
    linear_combination h
  have h3' : IsUnit (3 : T A) := by simpa only [Nat.cast_ofNat, map_ofNat] using h3.map (left (A := A))
  exact h3'.mul_right_inj.mp (hv.trans (mul_zero (3 : T A)).symm)

private lemma tensor_pow_small (hp : SmallPrime p) (r : A →+* ZMod p)
    (hr : RingHom.ker r = maximalIdeal A) : ∃ e : ℕ, (p : T A)^e = 0 := by
  rcases hp with rfl | rfl | rfl
  · exact ⟨4, tensor_two_pow r hr⟩
  · exact ⟨1, tensor_three_pow r hr⟩
  · exact ⟨1, tensor_five_pow r hr⟩

private lemma sufficient (hp : SmallPrime p) (r : A →+* ZMod p)
    (hr : RingHom.ker r = maximalIdeal A) (heq : smallIdeal A p = maximalIdeal A) :
    Subsingleton (Coinvariants A) := by
  have hp0 : p ≠ 0 := by rcases hp with rfl | rfl | rfl <;> decide
  letI : NeZero p := ⟨hp0⟩
  obtain ⟨e, he⟩ := tensor_pow_small hp r hr
  refine zero_of_tensor_nat (tensor_nat_of_reduction (R := T A) p e he ?_)
  let I : Ideal (T A) := Ideal.span {(p : T A)}
  let q := Ideal.Quotient.mk I
  let f := q.comp (left (A := A))
  let g := q.comp (right (A := A))
  have h : Good (R := T A ⧸ I) f g :=
    Good.map (R := T A) (S := T A ⧸ I) (good_tensor (A := A)) q
  have hz : (p : T A ⧸ I) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have vanish (f g : A →+* (T A ⧸ I)) (hg : Good f g) : maximalIdeal A ≤ RingHom.ker f := by
    rcases hp with rfl | rfl | rfl
    · exact kernel_two hg hz heq
    · exact kernel_odd hg (unit_of_zmod r hr (by rw [map_ofNat]; decide)) (by decide) hz heq
    · exact kernel_odd hg (unit_of_zmod r hr (by rw [map_ofNat]; decide)) (by decide) hz heq
  have hf := vanish f g h
  have hg := vanish g f h.swap
  intro z
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective t
  change ∃ n : ℕ, (n : T A ⧸ I) = q (Ideal.Quotient.mk (tensorRelations A) w)
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a b =>
    obtain ⟨m, hm⟩ := nat_of_kernel r hr f hf a
    obtain ⟨n, hn⟩ := nat_of_kernel r hr g hg b
    refine ⟨m*n, ?_⟩
    rw [tensor_pair, map_mul, Nat.cast_mul]
    change (m : T A ⧸ I) * n = f a * g b
    rw [hm, hn]
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m+n, by rw [Nat.cast_add, hm, hn, map_add, map_add]⟩

end PrimeResidue

section Detection

variable {R : Type*} [CommRing R]

private noncomputable def detMap (f g : A →ₗ[ℤ] R) : (⋀[ℤ]^2 A) →ₗ[ℤ] R :=
  let det : (Fin 2 → R) [⋀^Fin 2]→ₗ[ℤ] R :=
    { (Matrix.detRowAlternating (n := Fin 2) (R := R)).toMultilinearMap.restrictScalars ℤ with
      map_eq_zero_of_eq' := fun v i j h hij =>
        (Matrix.detRowAlternating (n := Fin 2) (R := R)).map_eq_zero_of_eq v h hij }
  exteriorPower.alternatingMapLinearEquiv (det.compLinearMap (LinearMap.pi ![f, g]))

private lemma detMap_wedge (f g : A →ₗ[ℤ] R) (a b : A) :
    detMap f g (wedge A a b) = f a * g b - g a * f b := by
  unfold detMap wedge
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det (Matrix.of (fun i => (LinearMap.pi (![f, g] : Fin 2 → A →ₗ[ℤ] R)) (![a, b] i))) = _
  rw [Matrix.det_fin_two]
  rfl

private lemma detection (f g : A →ₗ[ℤ] R)
    (h : ∀ (u : Aˣ) a b, detMap f g (wedge A ((u : A)^2*a) ((u : A)^2*b)) =
      detMap f g (wedge A a b)) (hs : Subsingleton (Coinvariants A)) (a b : A) :
    detMap f g (wedge A a b) = 0 := by
  have hrel : relations A ≤ LinearMap.ker (detMap f g) := by
    rw [relations, Submodule.span_le]
    rintro _ ⟨u, x, y, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub, h, sub_self]
  have hz : (relations A).mkQ (wedge A a b) = 0 := hs.elim _ _
  have hmem : wedge A a b ∈ relations A := by
    have hker := (LinearMap.mem_ker).mpr hz
    rwa [Submodule.ker_mkQ] at hker
  exact LinearMap.mem_ker.mp (hrel hmem)

private lemma smallPrime_prime {p : ℕ} (hp : SmallPrime p) : p.Prime := by
  rcases hp with rfl | rfl | rfl <;> decide

private lemma zmod_unit_power {p : ℕ} (hp : SmallPrime p) (x : ZMod p) (hx : IsUnit x) :
    x^4 = 1 := by
  rcases hp with rfl | rfl | rfl
  · exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a^4 = 1) x hx.ne_zero
  · exact (by decide : ∀ a : ZMod 3, a ≠ 0 → a^4 = 1) x hx.ne_zero
  · letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (by decide : ∀ a : ZMod 5, a ≠ 0 → a^4 = 1) x hx.ne_zero

/-- The determinant of the quotient map and its prime field projection detects the ideal. -/
private lemma necessary [IsLocalRing A] {p : ℕ} (hp : SmallPrime p) (r : A →+* ZMod p)
    (hr : RingHom.ker r = maximalIdeal A) (h : Subsingleton (Coinvariants A)) :
    smallIdeal A p = maximalIdeal A := by
  let J := smallIdeal A p
  let D := A ⧸ J
  let f : A →+* D := Ideal.Quotient.mk J
  have hp' := smallPrime_prime hp
  letI : NeZero p := ⟨hp'.ne_zero⟩
  have hle : J ≤ maximalIdeal A := smallIdeal_le ((mem_of_zmod r hr _).mp (by simp))
  have hJ : J ≠ ⊤ := fun hz => (maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (hz ▸ hle))
  letI : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr hJ
  have hchar : (p : D) = 0 := by
    rw [← map_natCast f]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  letI : CharP D p := (CharP.charP_iff_prime_eq_zero hp').mpr hchar
  let j : ZMod p →+* D := ZMod.castHom (dvd_refl p) D
  let g := j.comp r
  let F := f.toAddMonoidHom.toIntLinearMap
  let G := g.toAddMonoidHom.toIntLinearMap
  have diff (a : A) : ∃ x ∈ maximalIdeal A, f a - g a = f x := by
    refine ⟨a - ((r a).val : A), (mem_of_zmod r hr _).mp ?_, ?_⟩
    · rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    · rw [map_sub]
      have hj := congrArg j (ZMod.natCast_zmod_val (r a))
      simpa only [map_natCast, RingHom.comp_apply, g] using congrArg (f a - ·) hj.symm
  have sq_mem (x : A) (hx : x ∈ maximalIdeal A) : x^2 ∈ J := by
    unfold J smallIdeal
    split
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨x, hx, rfl⟩)
    · rw [pow_two, pow_two]
      exact Ideal.mem_sup_right (Ideal.mul_mem_mul hx hx)
  have inv (u : Aˣ) (a b : A) :
      detMap F G (wedge A ((u : A)^2*a) ((u : A)^2*b)) = detMap F G (wedge A a b) := by
    rw [detMap_wedge, detMap_wedge]
    change f ((u : A)^2*a)*g ((u : A)^2*b) - g ((u : A)^2*a)*f ((u : A)^2*b) =
      f a*g b-g a*f b
    simp only [map_mul, map_pow]
    let v := (u : A)
    have h4 : g v ^ 4 = 1 := by
      simpa only [g, RingHom.comp_apply, map_pow, map_one] using
        congrArg j (zmod_unit_power hp (r v) (u.isUnit.map r))
    obtain ⟨x, hx, hdx⟩ := diff v
    have hxx : (f v - g v)^2 = 0 := by
      rw [hdx, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (sq_mem x hx)
    by_cases h2 : p = 2
    · have htwo : (2 : D) = 0 := by simpa only [h2, Nat.cast_two] using hchar
      have he : f v ^ 2 = g v ^ 2 := by
        linear_combination hxx + (f v*g v - g v^2)*htwo
      change f v^2*f a*(g v^2*g b)-g v^2*g a*(f v^2*f b) = _
      rw [he]
      linear_combination (f a*g b-g a*f b)*h4
    · have mul_diff (c : A) : (f v - g v)*(f c - g c) = 0 := by
        obtain ⟨y, hy, hdy⟩ := diff c
        rw [hdx, hdy, ← map_mul]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        apply Ideal.mem_sup_right
        simpa only [if_neg h2, pow_two] using Ideal.mul_mem_mul hx hy
      change f v^2*f a*(g v^2*g b)-g v^2*g a*(f v^2*f b) = _
      linear_combination (f a*g b-g a*f b)*h4 +
        (f v+g v)*g v^2*(g b*mul_diff a-g a*mul_diff b)
  refine le_antisymm hle ?_
  intro x hx
  have hzero := detection F G inv h x 1
  rw [detMap_wedge] at hzero
  change f x*g 1-g x*f 1 = 0 at hzero
  have hg0 : g x = 0 := by
    change j (r x) = 0
    rw [(mem_of_zmod r hr _).mpr hx, map_zero]
  rw [hg0, map_one, map_one, mul_one, zero_mul, sub_zero] at hzero
  exact Ideal.Quotient.eq_zero_iff_mem.mp hzero

end Detection

section Cardinality

variable [IsLocalRing A]

private lemma four_nonzero (h4 : Nat.card (ResidueField A) = 4) :
    ¬ Subsingleton (Coinvariants A) := by
  let K := ResidueField A
  have hfin := Nat.finite_of_card_ne_zero (h4.trans_ne (by decide))
  letI : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 4 := (Nat.card_eq_fintype_card).symm.trans h4
  have hcast : (4 : K) = 0 := by
    have h := Nat.cast_card_eq_zero K
    simpa only [hc, Nat.cast_ofNat] using h
  have h2 : (2 : K) = 0 :=
    eq_zero_of_pow_eq_zero (show (2 : K)^2 = 0 from (by norm_num : (2 : K)^2 = 4).trans hcast)
  letI : CharP K 2 := (CharP.charP_iff_prime_eq_zero (by decide)).mpr (by exact h2)
  let r := residue A
  let s := (frobenius K 2).comp r
  let F := r.toAddMonoidHom.toIntLinearMap
  let G := s.toAddMonoidHom.toIntLinearMap
  have inv (u : Aˣ) (a b : A) :
      detMap F G (wedge A ((u : A)^2*a) ((u : A)^2*b)) = detMap F G (wedge A a b) := by
    rw [detMap_wedge, detMap_wedge]
    change r ((u : A)^2*a)*s ((u : A)^2*b) - s ((u : A)^2*a)*r ((u : A)^2*b) =
      r a*s b-s a*r b
    simp only [map_mul, map_pow]
    have h3 : r (u : A)^3 = 1 := by
      have h := @FiniteField.pow_card_sub_one_eq_one K _ ‹Fintype K› (r (u : A)) (u.isUnit.map r).ne_zero
      rw [hc] at h
      exact h
    change r (u : A)^2*r a*((r (u : A)^2)^2*s b) -
      (r (u : A)^2)^2*s a*(r (u : A)^2*r b) = _
    linear_combination (r a*s b-s a*r b)*(r (u : A)^3+1)*h3
  have exists_z : ∃ z : K, z ≠ 0 ∧ z ≠ 1 := by
    classical
    by_contra! h
    let f (z : K) : Bool := decide (z = 0)
    have hinj : Function.Injective f := by
      intro x y he
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · exact hx.trans hy.symm
      · simp [f, hx, hy] at he
      · simp [f, hx, hy] at he
      · exact (h x hx).trans (h y hy).symm
    have hle := Fintype.card_le_of_injective f hinj
    simp only [hc, Fintype.card_bool] at hle
    omega
  obtain ⟨z, hz0, hz1⟩ := exists_z
  obtain ⟨a, ha⟩ := residue_surjective (R := A) z
  intro h
  have hz := detection F G inv h a 1
  rw [detMap_wedge] at hz
  change r a * s 1 - s a * r 1 = 0 at hz
  simp only [map_one, mul_one] at hz
  change residue A a - (residue A a)^2 = 0 at hz
  rw [ha] at hz
  have hz' : z * (1-z) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp hz' with h0 | h1
  · exact hz0 h0
  · exact hz1 (sub_eq_zero.mp h1).symm

private lemma prime_residue_equiv (p : ℕ) (hp : p.Prime)
    (h : Nat.card (ResidueField A) = p) : Nonempty (ResidueField A ≃+* ZMod p) := by
  have hf := Nat.finite_of_card_ne_zero (h.trans_ne hp.ne_zero)
  letI := Fintype.ofFinite (ResidueField A)
  exact ⟨(ZMod.ringEquivOfPrime (ResidueField A) hp (Nat.card_eq_fintype_card.symm.trans h)).symm⟩

private lemma ring_criterion [IsDomain A] (hlo : 2 ≤ Nat.card (ResidueField A))
    (hhi : Nat.card (ResidueField A) ≤ 5) :
    let q := Nat.card (ResidueField A)
    Subsingleton (Coinvariants A) ↔ q ≠ 4 ∧ smallIdeal A q = maximalIdeal A := by
  intro q
  by_cases h4 : q = 4
  · exact ⟨fun h => (four_nonzero h4 h).elim, fun h => (h.1 h4).elim⟩
  have hp : SmallPrime q := by unfold SmallPrime; omega
  obtain ⟨e⟩ := prime_residue_equiv q (smallPrime_prime hp) rfl
  let r := e.toRingHom.comp (residue A)
  have hr : RingHom.ker r = maximalIdeal A := by
    ext a
    rw [RingHom.mem_ker]
    change e (residue A a) = 0 ↔ a ∈ maximalIdeal A
    rw [← e.map_zero, e.injective.eq_iff, residue_eq_zero_iff]
  exact ⟨fun h => ⟨h4, necessary hp r hr h⟩, fun h => sufficient hp r hr h.2⟩

end Cardinality

private lemma padic_small (p : ℕ) [Fact p.Prime] (hp : SmallPrime p) :
    Subsingleton (Coinvariants ℤ_[p]) := by
  apply sufficient hp PadicInt.toZMod PadicInt.ker_toZMod
  apply le_antisymm
  · apply smallIdeal_le
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (Set.mem_singleton _)
  · rw [PadicInt.maximalIdeal_eq_span_p]
    exact le_sup_left

private lemma ext_localization_int (S : Submonoid ℤ) :
    Subsingleton (⋀[ℤ]^2 (Localization S)) := by
  rw [← Submodule.subsingleton_iff ℤ, ← subsingleton_iff_bot_eq_top,
    ← exteriorPower.ιMulti_span ℤ 2 (Localization S), eq_comm, Submodule.span_eq_bot]
  rintro _ ⟨v, rfl⟩
  obtain ⟨p, s, hp⟩ := IsLocalization.exists_mk'_eq S (v 0)
  obtain ⟨q, t, hq⟩ := IsLocalization.exists_mk'_eq S (v 1)
  let e : Localization S := IsLocalization.mk' _ 1 (s * t)
  have h0 : v 0 = (p * t : ℤ) • e := by
    rw [← hp, zsmul_eq_mul, ← eq_intCast (algebraMap ℤ (Localization S)),
      ← IsLocalization.mk'_eq_mul_mk'_one, IsLocalization.mk'_eq_iff_eq]
    congr 1
    push_cast
    ring
  have h1 : v 1 = (q * s : ℤ) • e := by
    rw [← hq, zsmul_eq_mul, ← eq_intCast (algebraMap ℤ (Localization S)),
      ← IsLocalization.mk'_eq_mul_mk'_one, IsLocalization.mk'_eq_iff_eq]
    congr 1
    push_cast
    ring
  have hv : v = fun i => (![(p * t : ℤ), (q * s : ℤ)] i) • (fun _ : Fin 2 => e) i := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
  rw [hv, AlternatingMap.map_smul_univ,
    (exteriorPower.ιMulti ℤ 2).map_eq_zero_of_eq (fun _ : Fin 2 => e) (i := 0) (j := 1) rfl (by decide),
    smul_zero]

private lemma power_series_example (p : ℕ) (hp : SmallPrime p) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsLocalRing A),
        ¬ IsField A ∧ Nat.card (ResidueField A) = p ∧ Nontrivial (Coinvariants A) := by
  letI : Fact p.Prime := ⟨smallPrime_prime hp⟩
  let B := PowerSeries (ZMod p)
  let e := PowerSeries.residueFieldOfPowerSeries (k := ZMod p)
  have hcard : Nat.card (ResidueField B) = p :=
    (Nat.card_congr e.toEquiv).trans (Nat.card_zmod p)
  let r := e.toRingHom.comp (residue B)
  have hr : RingHom.ker r = maximalIdeal B := by
    ext a
    rw [RingHom.mem_ker]
    change e (residue B a) = 0 ↔ a ∈ maximalIdeal B
    rw [← e.map_zero, e.injective.eq_iff, residue_eq_zero_iff]
  refine ⟨B, inferInstance, inferInstance, inferInstance, PowerSeries.not_isField, hcard, ?_⟩
  rw [← not_subsingleton_iff_nontrivial]
  intro hs
  have heq := necessary hp r hr hs
  have hle : smallIdeal B p ≤ maximalIdeal B ^ 2 := by
    unfold smallIdeal
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) ?_
    · have hz : (p : B) = 0 := by
        rw [← map_natCast (PowerSeries.C (R := ZMod p)), ZMod.natCast_self, map_zero]
      rw [hz]
      exact Ideal.zero_mem _
    · split
      · apply Ideal.span_le.mpr
        rintro _ ⟨x, hx, rfl⟩
        rw [pow_two, pow_two]
        exact Ideal.mul_mem_mul hx hx
      · exact le_rfl
  rw [heq, PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow,
    Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton, pow_two] at hle
  obtain ⟨y, hy⟩ := hle
  let X : B := PowerSeries.X
  have hx : X ≠ 0 := PowerSeries.X_ne_zero
  have hxy : X*1 = X*(X*y) := by
    simpa only [mul_one, ← mul_assoc] using hy
  have h1 := mul_left_cancel₀ hx hxy
  have hc := congrArg (PowerSeries.constantCoeff (R := ZMod p)) h1
  simpa [X] using hc

end OMA.P_mo_403921_c3

open OMA.P_mo_403921_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_403921_c3.main := by
  refine ⟨fun A _ _ _ => ring_criterion, padic_small, ?_, power_series_example⟩
  intro p _ _
  letI := ext_localization_int (Ideal.span {(p : ℤ)}).primeCompl
  exact (Submodule.mkQ_surjective _).subsingleton
