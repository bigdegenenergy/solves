import OMAStatements.S_mo_241877_c3

/-!
Proof of `OMA.S_mo_241877_c3.main`, correcting `mo-241877-c2` (whose grading, DGA,
and extension layout is reused in `mo-241877-c3`). We construct an inductive tower
of positively graded `A`-DG-modules by successively attaching free shifted `A`-modules
indexed by `ker ε × ℕ` in degree `1` and by degree-`n` cycles times `ℕ` in degree `n + 1`,
take the filtered colimit, and transfer free `k[S_n]`-module structures across each
stabilized degree component using `ℕ ≃ ℕ × Sym n`.
-/

namespace OMA.P_mo_241877_c3

open OMA.S_mo_241877_c3
open scoped DirectSum

section GradingTools

variable {k : Type} [CommRing k]

lemma sign_zero : sign k 0 = 1 := by
  simp [sign]

lemma sign_add (i j : ℤ) : sign k (i + j) = sign k i * sign k j := by
  simp only [sign, Int.even_add]
  by_cases hi : Even i <;> by_cases hj : Even j <;> simp [hi, hj]

lemma sign_sub_one (i : ℤ) : sign k (i - 1) = -sign k i := by
  simp only [sign, Int.even_sub, show ¬ Even (1 : ℤ) by decide]
  by_cases hi : Even i <;> simp [hi]

lemma grading_isInternal {V : Type} [AddCommGroup V] [Module k V] (G : Grading k V) :
    DirectSum.IsInternal G.part := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, G.span⟩
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hx₁ hx₂
  obtain ⟨p, hp_self, hp_ne⟩ := G.split i
  have hle : (⨆ j ≠ i, G.part j) ≤ LinearMap.ker p := by
    refine iSup₂_le ?_
    intro j hj y hy
    exact hp_ne j hj y hy
  have h0 : p x = 0 := hle hx₂
  rw [hp_self x hx₁] at h0
  exact h0

noncomputable def gradingEquiv {V : Type} [AddCommGroup V] [Module k V] (G : Grading k V) :
    (⨁ i : ℤ, G.part i) ≃ₗ[k] V :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap G.part) (grading_isInternal G)

lemma grading_induction {V : Type} [AddCommGroup V] [Module k V] (G : Grading k V)
    (S : Submodule k V) (h : ∀ i, G.part i ≤ S) (x : V) : x ∈ S := by
  have htop : (⊤ : Submodule k V) ≤ S := by
    rw [← G.span]
    exact iSup_le h
  exact htop Submodule.mem_top

lemma grading_ext {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (G : Grading k V) {f g : V →ₗ[k] W} (h : ∀ i, ∀ x ∈ G.part i, f x = g x) : f = g := by
  ext x
  have hx : x ∈ LinearMap.ker (f - g) :=
    grading_induction G (LinearMap.ker (f - g))
      (fun i y hy => by simp [h i y hy]) x
  simpa [sub_eq_zero] using hx

noncomputable def proj {V : Type} [AddCommGroup V] [Module k V] (G : Grading k V) (i : ℤ) :
    V →ₗ[k] V :=
  (G.split i).choose

lemma proj_self {V : Type} [AddCommGroup V] [Module k V] (G : Grading k V) {i : ℤ}
    {x : V} (hx : x ∈ G.part i) : proj G i x = x :=
  (G.split i).choose_spec.1 x hx

lemma proj_ne {V : Type} [AddCommGroup V] [Module k V] (G : Grading k V) {i j : ℤ}
    (hji : j ≠ i) {x : V} (hx : x ∈ G.part j) : proj G i x = 0 :=
  (G.split i).choose_spec.2 j hji x hx

lemma proj_comp_graded {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (GV : Grading k V) (GW : Grading k W) (f : V →ₗ[k] W)
    (hf : ∀ j, ∀ x ∈ GV.part j, f x ∈ GW.part j) (i : ℤ) :
    (proj GW i).comp f = f.comp (proj GV i) := by
  apply grading_ext GV
  intro j x hx
  by_cases hji : j = i
  · subst hji
    simp [proj_self GV hx, proj_self GW (hf j x hx)]
  · simp [proj_ne GV hji hx, proj_ne GW hji (hf j x hx)]

end GradingTools

section SignMap

variable {k A : Type} [CommRing k] [Ring A] [Algebra k A]

noncomputable def sgnA (R : PosDGA k A) : A →ₗ[k] A :=
  (DirectSum.toModule k ℤ A fun i => sign k i • (R.part i).subtype).comp
    (gradingEquiv R.toGrading).symm.toLinearMap

lemma sgnA_homog (R : PosDGA k A) (i : ℤ) {a : A} (ha : a ∈ R.part i) :
    sgnA R a = sign k i • a := by
  have heq : (gradingEquiv R.toGrading).symm a = DirectSum.of (fun j => R.part j) i ⟨a, ha⟩ := by
    apply (gradingEquiv R.toGrading).injective
    rw [LinearEquiv.apply_symm_apply]
    change a = DirectSum.coeLinearMap R.part (DirectSum.of (fun j => R.part j) i ⟨a, ha⟩)
    rw [DirectSum.coeLinearMap_of]
  rw [sgnA, LinearMap.comp_apply, LinearEquiv.coe_coe, heq]
  change DirectSum.toModule k ℤ A (fun j => sign k j • (R.part j).subtype)
      (DirectSum.lof k ℤ (fun j => R.part j) i ⟨a, ha⟩) = sign k i • a
  rw [DirectSum.toModule_lof]
  rfl

lemma sgnA_mem (R : PosDGA k A) (i : ℤ) {a : A} (ha : a ∈ R.part i) :
    sgnA R a ∈ R.part i := by
  rw [sgnA_homog R i ha]
  exact Submodule.smul_mem _ _ ha

lemma sgnA_one (R : PosDGA k A) : sgnA R 1 = 1 := by
  rw [sgnA_homog R 0 R.unit_mem, sign_zero, one_smul]

lemma sgnA_mul (R : PosDGA k A) (a b : A) : sgnA R (a * b) = sgnA R a * sgnA R b := by
  let f₁ : A →ₗ[k] A :=
    { toFun := fun x => sgnA R (x * b)
      map_add' := fun x y => by rw [add_mul, map_add]
      map_smul' := fun r x => by simp [Algebra.smul_mul_assoc] }
  let f₂ : A →ₗ[k] A :=
    { toFun := fun x => sgnA R x * sgnA R b
      map_add' := fun x y => by rw [map_add, add_mul]
      map_smul' := fun r x => by simp [Algebra.smul_mul_assoc] }
  have h : f₁ = f₂ := by
    apply grading_ext R.toGrading
    intro i x hx
    change sgnA R (x * b) = sgnA R x * sgnA R b
    let g₁ : A →ₗ[k] A :=
      { toFun := fun y => sgnA R (x * y)
        map_add' := fun y z => by rw [mul_add, map_add]
        map_smul' := fun r y => by simp [Algebra.mul_smul_comm] }
    let g₂ : A →ₗ[k] A :=
      { toFun := fun y => sgnA R x * sgnA R y
        map_add' := fun y z => by rw [map_add, mul_add]
        map_smul' := fun r y => by simp [Algebra.mul_smul_comm] }
    have hg : g₁ = g₂ := by
      apply grading_ext R.toGrading
      intro j y hy
      change sgnA R (x * y) = sgnA R x * sgnA R y
      rw [sgnA_homog R (i + j) (R.mul_mem i j x hx y hy),
        sgnA_homog R i hx, sgnA_homog R j hy, sign_add, mul_smul,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    exact congr_arg (fun g : A →ₗ[k] A => g b) hg
  exact congr_arg (fun f : A →ₗ[k] A => f a) h

lemma sgnA_d (R : PosDGA k A) (a : A) : sgnA R (R.d a) = -R.d (sgnA R a) := by
  have h : (sgnA R).comp R.d = -(R.d.comp (sgnA R)) := by
    apply grading_ext R.toGrading
    intro i x hx
    simp only [LinearMap.comp_apply, LinearMap.neg_apply]
    rw [sgnA_homog R (i - 1) (R.lower i x hx), sgnA_homog R i hx,
      sign_sub_one, neg_smul, map_smul]
  simpa using congr_arg (fun f : A →ₗ[k] A => f a) h

lemma R_d_part0 (R : PosDGA k A) {a : A} (ha : a ∈ R.part 0) : R.d a = 0 := by
  have h := R.lower 0 a ha
  rw [show (0 : ℤ) - 1 = -1 by omega, R.positive (-1) (by omega)] at h
  exact h

lemma R_d_one (R : PosDGA k A) : R.d 1 = 0 :=
  R_d_part0 R R.unit_mem

end SignMap

section PreDGSection

variable {k A : Type} [CommRing k] [Ring A] [Algebra k A]

structure PreDG (R : PosDGA k A) (X : Type) [AddCommGroup X] [Module k X] [Module A X]
    extends Grading k X where
  positive : ∀ i, i < 0 → part i = ⊥
  action : ∀ i j, ∀ a ∈ R.part i, ∀ x ∈ part j, a • x ∈ part (i + j)
  rule : ∀ i, ∀ a ∈ R.part i, ∀ x, d (a • x) = R.d a • x + sign k i • (a • d x)

lemma preDG_d_smul_all {R : PosDGA k A} {X : Type} [AddCommGroup X] [Module k X] [Module A X]
    [IsScalarTower k A X] (G : PreDG R X) (a : A) (x : X) :
    G.d (a • x) = R.d a • x + sgnA R a • G.d x := by
  let f₁ : A →ₗ[k] X :=
    { toFun := fun a => G.d (a • x)
      map_add' := fun a b => by rw [add_smul, map_add]
      map_smul' := fun r a => by simp [smul_assoc] }
  let f₂ : A →ₗ[k] X :=
    { toFun := fun a => R.d a • x + sgnA R a • G.d x
      map_add' := fun a b => by simp [map_add, add_smul]; abel
      map_smul' := fun r a => by simp [map_smul, smul_assoc, smul_add] }
  have h : f₁ = f₂ := by
    apply grading_ext R.toGrading
    intro i a ha
    change G.d (a • x) = R.d a • x + sgnA R a • G.d x
    rw [G.rule i a ha x, sgnA_homog R i ha, smul_assoc]
  exact congr_arg (fun f : A →ₗ[k] X => f a) h

lemma preDG_d_part0 {R : PosDGA k A} {X : Type} [AddCommGroup X] [Module k X] [Module A X]
    (G : PreDG R X) {x : X} (hx : x ∈ G.part 0) : G.d x = 0 := by
  have h := G.lower 0 x hx
  rw [show (0 : ℤ) - 1 = -1 by omega, G.positive (-1) (by omega)] at h
  exact h

section Attach

variable {R : PosDGA k A} {X : Type} [AddCommGroup X] [Module k X] [Module A X]
  [IsScalarTower k A X]

def attachPart (G : PreDG R X) (m : ℕ) (I : Type) (i : ℤ) : Submodule k (X × ((I × ℕ) →₀ A)) where
  carrier := { p | p.1 ∈ G.part i ∧ ∀ u, p.2 u ∈ R.part (i - ((m : ℤ) + 1)) }
  zero_mem' := ⟨Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  add_mem' := fun hp hq =>
    ⟨Submodule.add_mem _ hp.1 hq.1, fun u => Submodule.add_mem _ (hp.2 u) (hq.2 u)⟩
  smul_mem' := fun r _ hp =>
    ⟨Submodule.smul_mem _ r hp.1, fun u => Submodule.smul_mem _ r (hp.2 u)⟩

noncomputable def actOn (R : PosDGA k A) (x : X) : A →ₗ[k] X where
  toFun := fun a => sgnA R a • x
  map_add' := fun a b => by rw [map_add, add_smul]
  map_smul' := fun r a => by simp [map_smul, smul_assoc]

noncomputable def killMap {I : Type} (c : I → X) : ((I × ℕ) →₀ A) →ₗ[k] X :=
  Finsupp.lsum k (fun u : I × ℕ => actOn R (c u.1))

lemma killMap_single {I : Type} (c : I → X) (u : I × ℕ) (a : A) :
    killMap (R := R) c (Finsupp.single u a) = sgnA R a • c u.1 := by
  simp [killMap, actOn]

noncomputable def attachD (G : PreDG R X) {I : Type} (c : I → X) :
    (X × ((I × ℕ) →₀ A)) →ₗ[k] (X × ((I × ℕ) →₀ A)) :=
  (G.d.comp (LinearMap.fst k X _) + (killMap (R := R) c).comp (LinearMap.snd k X _)).prod
    ((Finsupp.mapRange.linearMap R.d).comp (LinearMap.snd k X _))

omit [IsScalarTower k A X] in
lemma attach_span (G : PreDG R X) (m : ℕ) (I : Type) :
    (⨆ i, attachPart (R := R) G m I i) = ⊤ := by
  refine top_unique ?_
  intro p _
  have h1 : (p.1, (0 : (I × ℕ) →₀ A)) ∈ ⨆ i, attachPart (R := R) G m I i := by
    let S : Submodule k X :=
      (⨆ i, attachPart (R := R) G m I i).comap (LinearMap.inl k X ((I × ℕ) →₀ A))
    have hS : ∀ i, G.part i ≤ S := by
      intro i x hx
      change (x, 0) ∈ ⨆ j, attachPart (R := R) G m I j
      exact Submodule.mem_iSup_of_mem i ⟨hx, fun _ => Submodule.zero_mem _⟩
    exact grading_induction G.toGrading S hS p.1
  have h2 : ((0 : X), p.2) ∈ ⨆ i, attachPart (R := R) G m I i := by
    let S : Submodule k ((I × ℕ) →₀ A) :=
      (⨆ i, attachPart (R := R) G m I i).comap (LinearMap.inr k X ((I × ℕ) →₀ A))
    change p.2 ∈ S
    refine Finsupp.induction_linear p.2 (Submodule.zero_mem S)
      (fun f g hf hg => Submodule.add_mem S hf hg) ?_
    intro u a
    let SA : Submodule k A := S.comap (Finsupp.lsingle u)
    change a ∈ SA
    refine grading_induction R.toGrading SA (fun j x hx => ?_) a
    change ((0 : X), Finsupp.single u x) ∈ ⨆ i, attachPart (R := R) G m I i
    refine Submodule.mem_iSup_of_mem (j + ((m : ℤ) + 1)) ⟨Submodule.zero_mem _, fun v => ?_⟩
    by_cases hv : v = u
    · subst hv
      simpa using hx
    · dsimp only
      rw [Finsupp.single_eq_of_ne hv]
      exact Submodule.zero_mem _
  have hsum : p = (p.1, 0) + (0, p.2) := by ext <;> simp
  rw [hsum]
  exact Submodule.add_mem _ h1 h2

noncomputable def attachPreDG (G : PreDG R X) (m : ℕ) (I : Type) (c : I → X)
    (hc_mem : ∀ i, c i ∈ G.part m) (hc_d : ∀ i, G.d (c i) = 0) :
    PreDG R (X × ((I × ℕ) →₀ A)) where
  part := attachPart (R := R) G m I
  span := attach_span G m I
  split := by
    intro i
    obtain ⟨pX, hpX₁, hpX₂⟩ := G.split i
    obtain ⟨pR, hpR₁, hpR₂⟩ := R.split (i - ((m : ℤ) + 1))
    refine ⟨(pX.comp (LinearMap.fst k X _)).prod
      ((Finsupp.mapRange.linearMap pR).comp (LinearMap.snd k X _)), ?_, ?_⟩
    · intro p hp
      apply Prod.ext
      · exact hpX₁ p.1 hp.1
      · ext u
        change pR (p.2 u) = p.2 u
        exact hpR₁ (p.2 u) (hp.2 u)
    · intro j hj p hp
      apply Prod.ext
      · exact hpX₂ j hj p.1 hp.1
      · ext u
        change pR (p.2 u) = 0
        exact hpR₂ (j - ((m : ℤ) + 1)) (by omega) (p.2 u) (hp.2 u)
  d := attachD G c
  lower := by
    intro i p hp
    refine ⟨Submodule.add_mem _ (G.lower i p.1 hp.1) ?_, ?_⟩
    · change killMap (R := R) c p.2 ∈ G.part (i - 1)
      have hkill : killMap (R := R) c p.2 =
          p.2.sum (fun u a => sgnA R a • c u.1) := rfl
      rw [hkill]
      refine Submodule.sum_mem _ ?_
      intro u _
      have ha : sgnA R (p.2 u) ∈ R.part (i - ((m : ℤ) + 1)) :=
        sgnA_mem R _ (hp.2 u)
      have hact := G.action (i - ((m : ℤ) + 1)) m (sgnA R (p.2 u)) ha (c u.1) (hc_mem u.1)
      have heq : i - ((m : ℤ) + 1) + (m : ℤ) = i - 1 := by omega
      rwa [heq] at hact
    · intro u
      change R.d (p.2 u) ∈ R.part (i - 1 - ((m : ℤ) + 1))
      have hd := R.lower (i - ((m : ℤ) + 1)) (p.2 u) (hp.2 u)
      have heq : i - ((m : ℤ) + 1) - 1 = i - 1 - ((m : ℤ) + 1) := by omega
      rwa [heq] at hd
  square := by
    intro p
    apply Prod.ext
    · change G.d (G.d p.1 + killMap (R := R) c p.2) +
        killMap (R := R) c (p.2.mapRange R.d (map_zero R.d)) = 0
      rw [map_add, G.square p.1, zero_add]
      refine Finsupp.induction_linear p.2 (by simp) (fun f g hf hg => ?_) ?_
      · have hmr : (f + g).mapRange R.d (map_zero R.d) =
            f.mapRange R.d (map_zero R.d) + g.mapRange R.d (map_zero R.d) := by
          ext u; simp [map_add]
        rw [map_add, map_add, hmr, map_add]
        calc (G.d (killMap (R := R) c f) + G.d (killMap (R := R) c g)) +
              (killMap (R := R) c (f.mapRange R.d (map_zero R.d)) +
                killMap (R := R) c (g.mapRange R.d (map_zero R.d)))
            = (G.d (killMap (R := R) c f) + killMap (R := R) c (f.mapRange R.d (map_zero R.d))) +
              (G.d (killMap (R := R) c g) + killMap (R := R) c (g.mapRange R.d (map_zero R.d))) := by
                abel
          _ = 0 + 0 := by rw [hf, hg]
          _ = 0 := zero_add 0
      · intro u a
        rw [Finsupp.mapRange_single, killMap_single, killMap_single,
          preDG_d_smul_all G (sgnA R a) (c u.1), hc_d u.1, smul_zero, add_zero,
          sgnA_d R a, neg_smul, add_neg_cancel]
    · ext u
      change R.d (R.d (p.2 u)) = 0
      exact R.square (p.2 u)
  positive := by
    intro i hi
    rw [Submodule.eq_bot_iff]
    intro p hp
    apply Prod.ext
    · have h1 := hp.1
      rw [G.positive i hi] at h1
      exact h1
    · ext u
      have h2 := hp.2 u
      rw [R.positive (i - ((m : ℤ) + 1)) (by omega)] at h2
      exact h2
  action := by
    intro i j a ha p hp
    refine ⟨G.action i j a ha p.1 hp.1, fun u => ?_⟩
    change a * p.2 u ∈ R.part (i + j - ((m : ℤ) + 1))
    have hm := R.mul_mem i (j - ((m : ℤ) + 1)) a ha (p.2 u) (hp.2 u)
    have heq : i + (j - ((m : ℤ) + 1)) = i + j - ((m : ℤ) + 1) := by omega
    rwa [heq] at hm
  rule := by
    intro i a ha p
    apply Prod.ext
    · change G.d (a • p.1) + killMap (R := R) c (a • p.2) =
        R.d a • p.1 + sign k i • (a • (G.d p.1 + killMap (R := R) c p.2))
      rw [G.rule i a ha p.1, smul_add, smul_add, add_assoc]
      congr 1
      have hkill : ∀ f : (I × ℕ) →₀ A,
          killMap (R := R) c (a • f) = sign k i • (a • killMap (R := R) c f) := by
        intro f
        refine Finsupp.induction_linear f (by simp) (fun f₁ f₂ h₁ h₂ => ?_) ?_
        · simp [smul_add, map_add, h₁, h₂]
        · intro u b
          rw [Finsupp.smul_single, killMap_single, killMap_single]
          change sgnA R (a * b) • c u.1 = sign k i • (a • (sgnA R b • c u.1))
          rw [sgnA_mul, sgnA_homog R i ha, Algebra.smul_mul_assoc, smul_assoc, mul_smul]
      rw [hkill p.2]
    · ext u
      change R.d (a * p.2 u) = R.d a * p.2 u + sign k i • (a * R.d (p.2 u))
      exact R.rule i a ha (p.2 u)

end Attach

end PreDGSection

section FreeSymTools

variable {k : Type} [CommRing k]

noncomputable def equivNatProdFin (c : ℕ) (hc : 0 < c) : ℕ ≃ ℕ × Fin c where
  toFun m := (m / c, ⟨m % c, Nat.mod_lt m hc⟩)
  invFun p := p.1 * c + p.2.1
  left_inv m := by
    dsimp
    rw [mul_comm, Nat.div_add_mod]
  right_inv := fun ⟨q, ⟨r, hr⟩⟩ => by
    dsimp
    ext
    · rw [mul_comm q c, Nat.mul_add_div hc, Nat.div_eq_of_lt hr, add_zero]
    · change (q * c + r) % c = r
      rw [mul_comm q c, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

noncomputable def equivNatProdSym (n : ℕ) : ℕ ≃ ℕ × Sym n :=
  (equivNatProdFin (Fintype.card (Sym n)) Fintype.card_pos).trans
    (Equiv.prodCongr (Equiv.refl ℕ) (Fintype.equivFin (Sym n)).symm)

noncomputable def freeSymOfBasis {n : ℕ} {U J : Type} [AddCommGroup U] [Module k U]
    (b : Module.Basis (J × Sym n) k U) : FreeSym k n U where
  act :=
    { toFun := fun g =>
        b.repr.trans
          ((Finsupp.domLCongr (Equiv.prodCongr (Equiv.refl J) (Equiv.mulLeft g))).trans
            b.repr.symm)
      map_one' := by
        apply LinearEquiv.toLinearMap_injective
        apply b.ext
        rintro ⟨j, t⟩
        simp
      map_mul' := fun g h => by
        apply LinearEquiv.toLinearMap_injective
        apply b.ext
        rintro ⟨j, t⟩
        simp [mul_assoc] }
  free := ⟨J, b, fun g j t => by simp⟩

noncomputable def freeSymProd {n : ℕ} {U₁ U₂ : Type}
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup U₂] [Module k U₂]
    (F₁ : FreeSym k n U₁) (F₂ : FreeSym k n U₂) : FreeSym k n (U₁ × U₂) where
  act :=
    { toFun := fun g => (F₁.act g).prodCongr (F₂.act g)
      map_one' := by ext x <;> simp
      map_mul' := fun g h => by ext x <;> simp }
  free := by
    obtain ⟨I₁, b₁, h₁⟩ := F₁.free
    obtain ⟨I₂, b₂, h₂⟩ := F₂.free
    refine ⟨I₁ ⊕ I₂, (b₁.prod b₂).reindex (Equiv.sumProdDistrib I₁ I₂ (Sym n)).symm, ?_⟩
    intro g i t
    cases i with
    | inl i₁ =>
      simp [Module.Basis.reindex_apply, Module.Basis.prod_apply, h₁]
    | inr i₂ =>
      simp [Module.Basis.reindex_apply, Module.Basis.prod_apply, h₂]

noncomputable def freeSymTransfer {n : ℕ} {U₁ U₂ : Type}
    [AddCommGroup U₁] [Module k U₁] [AddCommGroup U₂] [Module k U₂]
    (e : U₁ ≃ₗ[k] U₂) (F : FreeSym k n U₁) : FreeSym k n U₂ where
  act :=
    { toFun := fun g => e.symm.trans ((F.act g).trans e)
      map_one' := by ext x; simp
      map_mul' := fun g h => by ext x; simp }
  free := by
    obtain ⟨I, b, hb⟩ := F.free
    refine ⟨I, b.map e, ?_⟩
    intro g i t
    simp [hb]

end FreeSymTools

section TowerAndColim

variable {k A : Type} [CommRing k] [Ring A] [Algebra k A]
variable {R : PosDGA k A}
variable {V : Type} [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
variable {P : Type} [AddCommGroup P] [Module k P]

structure TowerStage (R : PosDGA k A) where
  Carrier : Type
  addCommGroup : AddCommGroup Carrier
  moduleK : Module k Carrier
  moduleA : Module A Carrier
  tower : IsScalarTower k A Carrier
  dg : PreDG R Carrier

instance instAddCommGroupTowerStage (S : TowerStage R) : AddCommGroup S.Carrier := S.addCommGroup
instance instModuleKTowerStage (S : TowerStage R) : Module k S.Carrier := S.moduleK
instance instModuleATowerStage (S : TowerStage R) : Module A S.Carrier := S.moduleA
instance instIsScalarTowerTowerStage (S : TowerStage R) : IsScalarTower k A S.Carrier := S.tower

def stage0 (M : DG R V) : TowerStage R where
  Carrier := V
  addCommGroup := inferInstance
  moduleK := inferInstance
  moduleA := inferInstance
  tower := inferInstance
  dg :=
    { toGrading := M.toGrading
      positive := M.positive
      action := M.action
      rule := M.rule }

noncomputable def attachStage (S : TowerStage R) (m : ℕ) (I : Type) (c : I → S.Carrier)
    (hc_mem : ∀ i, c i ∈ S.dg.part m) (hc_d : ∀ i, S.dg.d (c i) = 0) : TowerStage R where
  Carrier := S.Carrier × ((I × ℕ) →₀ A)
  addCommGroup := inferInstance
  moduleK := inferInstance
  moduleA := inferInstance
  tower := inferInstance
  dg := attachPreDG S.dg m I c hc_mem hc_d

variable (M : DG R V) (ε : M.part 0 →ₗ[k] P)

noncomputable def stage : ℕ → TowerStage R
  | 0 => stage0 M
  | n + 1 =>
    match n with
    | 0 =>
      attachStage (stage0 M) 0 { x : M.part 0 // ε x = 0 } (fun x => x.1.1)
        (fun x => x.1.2) (fun x => preDG_d_part0 (stage0 M).dg x.1.2)
    | m + 1 =>
      let S := stage (m + 1)
      attachStage S (m + 1) { z : S.dg.part (m + 1) // S.dg.d z.1 = 0 } (fun z => z.1.1)
        (fun z => by simp [z.1.2]) (fun z => z.2)

def stageIdx : ℕ → Type
  | 0 => { x : M.part 0 // ε x = 0 }
  | m + 1 =>
    let S := stage M ε (m + 1)
    { z : S.dg.part (m + 1) // S.dg.d z.1 = 0 }

noncomputable def step (n : ℕ) : (stage M ε n).Carrier →ₗ[k] (stage M ε (n + 1)).Carrier :=
  match n with
  | 0 => LinearMap.inl k (stage0 M).Carrier _
  | m + 1 => LinearMap.inl k (stage M ε (m + 1)).Carrier _

lemma step_injective (n : ℕ) : Function.Injective (step M ε n) := by
  cases n <;> intro x y h <;> exact congr_arg Prod.fst h

lemma step_smul_A (n : ℕ) (a : A) (x : (stage M ε n).Carrier) :
    step M ε n (a • x) = a • step M ε n x := by
  cases n with
  | zero =>
    apply Prod.ext
    · rfl
    · change (0 : ({ x : M.part 0 // ε x = 0 } × ℕ) →₀ A) = a • 0
      simp
  | succ m =>
    apply Prod.ext
    · rfl
    · change (0 : ({ z : (stage M ε (m + 1)).dg.part (m + 1) //
        (stage M ε (m + 1)).dg.d z.1 = 0 } × ℕ) →₀ A) = a • 0
      simp

lemma step_d (n : ℕ) (x : (stage M ε n).Carrier) :
    (stage M ε (n + 1)).dg.d (step M ε n x) = step M ε n ((stage M ε n).dg.d x) := by
  cases n with
  | zero =>
    apply Prod.ext
    · change M.d x +
        killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1) 0 = M.d x
      simp
    · change (0 : ({ x : M.part 0 // ε x = 0 } × ℕ) →₀ A).mapRange R.d (map_zero R.d) = 0
      simp
  | succ m =>
    apply Prod.ext
    · change (stage M ε (m + 1)).dg.d x +
        killMap (R := R) (fun z : { z : (stage M ε (m + 1)).dg.part (m + 1) //
          (stage M ε (m + 1)).dg.d z.1 = 0 } => z.1.1) 0 = (stage M ε (m + 1)).dg.d x
      simp
    · change (0 : ({ z : (stage M ε (m + 1)).dg.part (m + 1) //
        (stage M ε (m + 1)).dg.d z.1 = 0 } × ℕ) →₀ A).mapRange R.d (map_zero R.d) = 0
      simp

lemma step_part_iff (n : ℕ) (i : ℤ) (x : (stage M ε n).Carrier) :
    step M ε n x ∈ (stage M ε (n + 1)).dg.part i ↔ x ∈ (stage M ε n).dg.part i := by
  cases n with
  | zero =>
    change x ∈ (stage0 M).dg.part i ∧
      (∀ u : { x : M.part 0 // ε x = 0 } × ℕ, (0 : A) ∈ R.part _) ↔ x ∈ (stage0 M).dg.part i
    simp
  | succ m =>
    change x ∈ (stage M ε (m + 1)).dg.part i ∧
      (∀ u : { z : (stage M ε (m + 1)).dg.part (m + 1) //
        (stage M ε (m + 1)).dg.d z.1 = 0 } × ℕ, (0 : A) ∈ R.part _) ↔
      x ∈ (stage M ε (m + 1)).dg.part i
    simp

lemma step_part_surj (n : ℕ) {i : ℤ} (hi : i ≤ n)
    {y : (stage M ε (n + 1)).Carrier} (hy : y ∈ (stage M ε (n + 1)).dg.part i) :
    ∃ x ∈ (stage M ε n).dg.part i, step M ε n x = y := by
  cases n with
  | zero =>
    dsimp [stage, attachStage, attachPreDG, attachPart] at hy
    refine ⟨y.1, hy.1, ?_⟩
    apply Prod.ext
    · rfl
    · ext u
      have h2 := hy.2 u
      rw [R.positive (i - 1) (by omega)] at h2
      exact h2.symm
  | succ m =>
    dsimp [stage, attachStage, attachPreDG, attachPart] at hy
    refine ⟨y.1, hy.1, ?_⟩
    apply Prod.ext
    · rfl
    · ext u
      have h2 := hy.2 u
      rw [R.positive (i - ((m : ℤ) + 1 + 1)) (by omega)] at h2
      exact h2.symm

noncomputable def embed (n : ℕ) :
    ∀ m : ℕ, n ≤ m → (stage M ε n).Carrier →ₗ[k] (stage M ε m).Carrier
  | 0, h => by
    have hn : n = 0 := Nat.eq_zero_of_le_zero h
    subst hn
    exact LinearMap.id
  | m + 1, h =>
    if h' : n ≤ m then (step M ε m).comp (embed n m h')
    else by
      have hn : n = m + 1 := by omega
      subst hn
      exact LinearMap.id

lemma embed_refl (n : ℕ) : embed M ε n n le_rfl = LinearMap.id := by
  cases n with
  | zero => rfl
  | succ m =>
    have hnot : ¬ (m + 1 ≤ m) := by omega
    simp [embed, hnot]

lemma embed_step (n m : ℕ) (h : n ≤ m) :
    embed M ε n (m + 1) (Nat.le_succ_of_le h) = (step M ε m).comp (embed M ε n m h) := by
  simp [embed, h]

lemma embed_trans (n m l : ℕ) (h1 : n ≤ m) (h2 : m ≤ l) :
    (embed M ε m l h2).comp (embed M ε n m h1) = embed M ε n l (h1.trans h2) := by
  induction l with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h2
    have hn : n = 0 := Nat.eq_zero_of_le_zero (h1.trans h2)
    subst hm; subst hn
    simp [embed_refl]
  | succ l ih =>
    by_cases hml : m ≤ l
    · rw [embed_step M ε m l hml, embed_step M ε n l (h1.trans hml),
        LinearMap.comp_assoc, ih hml]
    · have hml_eq : m = l + 1 := by omega
      subst hml_eq
      rw [embed_refl, LinearMap.id_comp]

lemma embed_injective (n m : ℕ) (h : n ≤ m) : Function.Injective (embed M ε n m h) := by
  induction m with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero h
    subst hn
    rw [embed_refl]
    exact Function.injective_id
  | succ m ih =>
    by_cases h' : n ≤ m
    · rw [embed_step M ε n m h']
      exact (step_injective M ε m).comp (ih h')
    · have hn : n = m + 1 := by omega
      subst hn
      rw [embed_refl]
      exact Function.injective_id

lemma embed_smul_A (n m : ℕ) (h : n ≤ m) (a : A) (x : (stage M ε n).Carrier) :
    embed M ε n m h (a • x) = a • embed M ε n m h x := by
  induction m with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero h
    subst hn
    simp [embed_refl]
  | succ m ih =>
    by_cases h' : n ≤ m
    · rw [embed_step M ε n m h', LinearMap.comp_apply, LinearMap.comp_apply,
        ih h', step_smul_A]
    · have hn : n = m + 1 := by omega
      subst hn
      simp [embed_refl]

lemma embed_d (n m : ℕ) (h : n ≤ m) (x : (stage M ε n).Carrier) :
    (stage M ε m).dg.d (embed M ε n m h x) = embed M ε n m h ((stage M ε n).dg.d x) := by
  induction m with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero h
    subst hn
    simp [embed_refl]
  | succ m ih =>
    by_cases h' : n ≤ m
    · rw [embed_step M ε n m h', LinearMap.comp_apply, LinearMap.comp_apply,
        step_d, ih h']
    · have hn : n = m + 1 := by omega
      subst hn
      simp [embed_refl]

lemma embed_part_iff (n m : ℕ) (h : n ≤ m) (i : ℤ) (x : (stage M ε n).Carrier) :
    embed M ε n m h x ∈ (stage M ε m).dg.part i ↔ x ∈ (stage M ε n).dg.part i := by
  induction m with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero h
    subst hn
    simp [embed_refl]
  | succ m ih =>
    by_cases h' : n ≤ m
    · rw [embed_step M ε n m h', LinearMap.comp_apply, step_part_iff, ih h']
    · have hn : n = m + 1 := by omega
      subst hn
      simp [embed_refl]

lemma embed_part_surj (n m : ℕ) (h : n ≤ m) {i : ℤ} (hi : i ≤ n)
    {y : (stage M ε m).Carrier} (hy : y ∈ (stage M ε m).dg.part i) :
    ∃ x ∈ (stage M ε n).dg.part i, embed M ε n m h x = y := by
  induction m with
  | zero =>
    have hn : n = 0 := Nat.eq_zero_of_le_zero h
    subst hn
    exact ⟨y, hy, by simp [embed_refl]⟩
  | succ m ih =>
    by_cases h' : n ≤ m
    · obtain ⟨z, hz, hzy⟩ := step_part_surj M ε m (by omega) hy
      obtain ⟨x, hx, hxz⟩ := ih h' hz
      refine ⟨x, hx, ?_⟩
      rw [embed_step M ε n m h', LinearMap.comp_apply, hxz, hzy]
    · have hn : n = m + 1 := by omega
      subst hn
      exact ⟨y, hy, by simp [embed_refl]⟩

def colimRel (a b : Σ n : ℕ, (stage M ε n).Carrier) : Prop :=
  embed M ε a.1 (max a.1 b.1) (le_max_left _ _) a.2 =
  embed M ε b.1 (max a.1 b.1) (le_max_right _ _) b.2

lemma colimRel_iff_exists (a b : Σ n : ℕ, (stage M ε n).Carrier) :
    colimRel M ε a b ↔
      ∃ (l : ℕ) (ha : a.1 ≤ l) (hb : b.1 ≤ l),
        embed M ε a.1 l ha a.2 = embed M ε b.1 l hb b.2 := by
  constructor
  · intro h
    exact ⟨max a.1 b.1, le_max_left _ _, le_max_right _ _, h⟩
  · rintro ⟨l, ha, hb, h⟩
    have hm : max a.1 b.1 ≤ l := max_le ha hb
    apply embed_injective M ε (max a.1 b.1) l hm
    have h1 := congr_arg (fun f : (stage M ε a.1).Carrier →ₗ[k] (stage M ε l).Carrier => f a.2)
      (embed_trans M ε a.1 (max a.1 b.1) l (le_max_left _ _) hm)
    have h2 := congr_arg (fun f : (stage M ε b.1).Carrier →ₗ[k] (stage M ε l).Carrier => f b.2)
      (embed_trans M ε b.1 (max a.1 b.1) l (le_max_right _ _) hm)
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2, h]

lemma colimRel_equiv : Equivalence (colimRel M ε) where
  refl a := rfl
  symm := by
    intro a b h
    rw [colimRel_iff_exists] at h ⊢
    obtain ⟨l, ha, hb, heq⟩ := h
    exact ⟨l, hb, ha, heq.symm⟩
  trans := by
    intro a b c hab hbc
    rw [colimRel_iff_exists] at hab hbc ⊢
    obtain ⟨l₁, ha₁, hb₁, h₁⟩ := hab
    obtain ⟨l₂, hb₂, hc₂, h₂⟩ := hbc
    let l := max l₁ l₂
    have hl₁ : l₁ ≤ l := le_max_left _ _
    have hl₂ : l₂ ≤ l := le_max_right _ _
    refine ⟨l, ha₁.trans hl₁, hc₂.trans hl₂, ?_⟩
    have ea := congr_arg (fun f : _ →ₗ[k] _ => f a.2) (embed_trans M ε a.1 l₁ l ha₁ hl₁)
    have eb₁ := congr_arg (fun f : _ →ₗ[k] _ => f b.2) (embed_trans M ε b.1 l₁ l hb₁ hl₁)
    have eb₂ := congr_arg (fun f : _ →ₗ[k] _ => f b.2) (embed_trans M ε b.1 l₂ l hb₂ hl₂)
    have ec := congr_arg (fun f : _ →ₗ[k] _ => f c.2) (embed_trans M ε c.1 l₂ l hc₂ hl₂)
    simp only [LinearMap.comp_apply] at ea eb₁ eb₂ ec
    rw [← ea, h₁, eb₁, ← eb₂, h₂, ec]

def colimSetoid : Setoid (Σ n : ℕ, (stage M ε n).Carrier) :=
  ⟨colimRel M ε, colimRel_equiv M ε⟩

def Colim : Type := Quotient (colimSetoid M ε)

def toColim (n : ℕ) (x : (stage M ε n).Carrier) : Colim M ε :=
  Quotient.mk (colimSetoid M ε) ⟨n, x⟩

lemma toColim_eq_iff (n m : ℕ) (x : (stage M ε n).Carrier) (y : (stage M ε m).Carrier) :
    toColim M ε n x = toColim M ε m y ↔
      ∃ (l : ℕ) (hn : n ≤ l) (hm : m ≤ l),
        embed M ε n l hn x = embed M ε m l hm y := by
  change Quotient.mk (colimSetoid M ε) ⟨n, x⟩ = Quotient.mk (colimSetoid M ε) ⟨m, y⟩ ↔ _
  rw [Quotient.eq]
  exact colimRel_iff_exists M ε ⟨n, x⟩ ⟨m, y⟩

lemma toColim_embed (n m : ℕ) (h : n ≤ m) (x : (stage M ε n).Carrier) :
    toColim M ε m (embed M ε n m h x) = toColim M ε n x := by
  rw [toColim_eq_iff]
  exact ⟨m, le_rfl, h, by simp [embed_refl]⟩

lemma toColim_injective (n : ℕ) : Function.Injective (toColim M ε n) := by
  intro x y h
  rw [toColim_eq_iff] at h
  obtain ⟨l, h1, _, heq⟩ := h
  exact embed_injective M ε n l h1 heq

lemma exists_common2 (w₁ w₂ : Colim M ε) :
    ∃ (n : ℕ) (x₁ x₂ : (stage M ε n).Carrier),
      w₁ = toColim M ε n x₁ ∧ w₂ = toColim M ε n x₂ := by
  refine Quotient.inductionOn₂ w₁ w₂ ?_
  rintro ⟨n₁, x₁⟩ ⟨n₂, x₂⟩
  exact ⟨max n₁ n₂, embed M ε n₁ _ (le_max_left _ _) x₁,
    embed M ε n₂ _ (le_max_right _ _) x₂,
    (toColim_embed M ε n₁ _ _ x₁).symm, (toColim_embed M ε n₂ _ _ x₂).symm⟩

lemma exists_common3 (w₁ w₂ w₃ : Colim M ε) :
    ∃ (n : ℕ) (x₁ x₂ x₃ : (stage M ε n).Carrier),
      w₁ = toColim M ε n x₁ ∧ w₂ = toColim M ε n x₂ ∧ w₃ = toColim M ε n x₃ := by
  obtain ⟨n₁, x₁, x₂, rfl, rfl⟩ := exists_common2 M ε w₁ w₂
  refine Quotient.inductionOn w₃ ?_
  rintro ⟨n₃, x₃⟩
  let n := max n₁ n₃
  exact ⟨n, embed M ε n₁ n (le_max_left _ _) x₁,
    embed M ε n₁ n (le_max_left _ _) x₂,
    embed M ε n₃ n (le_max_right _ _) x₃,
    (toColim_embed M ε n₁ n _ x₁).symm,
    (toColim_embed M ε n₁ n _ x₂).symm,
    (toColim_embed M ε n₃ n _ x₃).symm⟩

noncomputable def colimZero : Colim M ε := toColim M ε 0 0

noncomputable def colimAdd : Colim M ε → Colim M ε → Colim M ε :=
  Quotient.lift₂
    (fun a b => toColim M ε (max a.1 b.1)
      (embed M ε a.1 (max a.1 b.1) (le_max_left _ _) a.2 +
       embed M ε b.1 (max a.1 b.1) (le_max_right _ _) b.2))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      change colimRel M ε a₁ a₂ at ha
      change colimRel M ε b₁ b₂ at hb
      rw [colimRel_iff_exists] at ha hb
      obtain ⟨l₁, ha₁, ha₂, hha⟩ := ha
      obtain ⟨l₂, hb₁, hb₂, hhb⟩ := hb
      let l := max (max l₁ l₂) (max (max a₁.1 b₁.1) (max a₂.1 b₂.1))
      rw [toColim_eq_iff]
      refine ⟨l, (le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _), ?_⟩
      simp only [map_add]
      have ea₁ := congr_arg (fun f : _ →ₗ[k] _ => f a₁.2)
        (embed_trans M ε a₁.1 (max a₁.1 b₁.1) l (le_max_left _ _)
          ((le_max_left _ _).trans (le_max_right _ _)))
      have eb₁ := congr_arg (fun f : _ →ₗ[k] _ => f b₁.2)
        (embed_trans M ε b₁.1 (max a₁.1 b₁.1) l (le_max_right _ _)
          ((le_max_left _ _).trans (le_max_right _ _)))
      have ea₂ := congr_arg (fun f : _ →ₗ[k] _ => f a₂.2)
        (embed_trans M ε a₂.1 (max a₂.1 b₂.1) l (le_max_left _ _)
          ((le_max_right _ _).trans (le_max_right _ _)))
      have eb₂ := congr_arg (fun f : _ →ₗ[k] _ => f b₂.2)
        (embed_trans M ε b₂.1 (max a₂.1 b₂.1) l (le_max_right _ _)
          ((le_max_right _ _).trans (le_max_right _ _)))
      simp only [LinearMap.comp_apply] at ea₁ eb₁ ea₂ eb₂
      rw [ea₁, eb₁, ea₂, eb₂]
      have fa₁ := congr_arg (fun f : _ →ₗ[k] _ => f a₁.2)
        (embed_trans M ε a₁.1 l₁ l ha₁ ((le_max_left _ _).trans (le_max_left _ _)))
      have fa₂ := congr_arg (fun f : _ →ₗ[k] _ => f a₂.2)
        (embed_trans M ε a₂.1 l₁ l ha₂ ((le_max_left _ _).trans (le_max_left _ _)))
      have fb₁ := congr_arg (fun f : _ →ₗ[k] _ => f b₁.2)
        (embed_trans M ε b₁.1 l₂ l hb₁ ((le_max_right _ _).trans (le_max_left _ _)))
      have fb₂ := congr_arg (fun f : _ →ₗ[k] _ => f b₂.2)
        (embed_trans M ε b₂.1 l₂ l hb₂ ((le_max_right _ _).trans (le_max_left _ _)))
      simp only [LinearMap.comp_apply] at fa₁ fa₂ fb₁ fb₂
      rw [← fa₁, hha, fa₂, ← fb₁, hhb, fb₂])

noncomputable def colimNeg : Colim M ε → Colim M ε :=
  Quotient.lift (fun a => toColim M ε a.1 (-a.2))
    (by
      intro a b h
      change colimRel M ε a b at h
      rw [colimRel_iff_exists] at h
      obtain ⟨l, ha, hb, heq⟩ := h
      rw [toColim_eq_iff]
      exact ⟨l, ha, hb, by simp [heq]⟩)

noncomputable def colimSmulK (r : k) : Colim M ε → Colim M ε :=
  Quotient.lift (fun a => toColim M ε a.1 (r • a.2))
    (by
      intro a b h
      change colimRel M ε a b at h
      rw [colimRel_iff_exists] at h
      obtain ⟨l, ha, hb, heq⟩ := h
      rw [toColim_eq_iff]
      exact ⟨l, ha, hb, by simp [map_smul, heq]⟩)

noncomputable def colimSmulA (s : A) : Colim M ε → Colim M ε :=
  Quotient.lift (fun a => toColim M ε a.1 (s • a.2))
    (by
      intro a b h
      change colimRel M ε a b at h
      rw [colimRel_iff_exists] at h
      obtain ⟨l, ha, hb, heq⟩ := h
      rw [toColim_eq_iff]
      exact ⟨l, ha, hb, by simp [embed_smul_A, heq]⟩)

lemma toColim_zero (n : ℕ) : toColim M ε n 0 = colimZero M ε := by
  unfold colimZero
  rw [toColim_eq_iff]
  exact ⟨n, le_rfl, Nat.zero_le n, by simp [embed_refl]⟩

lemma toColim_add (n : ℕ) (x y : (stage M ε n).Carrier) :
    colimAdd M ε (toColim M ε n x) (toColim M ε n y) = toColim M ε n (x + y) := by
  change toColim M ε (max n n)
    (embed M ε n (max n n) (le_max_left _ _) x + embed M ε n (max n n) (le_max_right _ _) y) =
    toColim M ε n (x + y)
  rw [toColim_eq_iff]
  refine ⟨n, by simp, le_rfl, ?_⟩
  have h1 := congr_arg (fun f : _ →ₗ[k] _ => f x)
    (embed_trans M ε n (max n n) n (le_max_left _ _) (by simp))
  have h2 := congr_arg (fun f : _ →ₗ[k] _ => f y)
    (embed_trans M ε n (max n n) n (le_max_right _ _) (by simp))
  simp only [LinearMap.comp_apply, embed_refl, LinearMap.id_apply] at h1 h2 ⊢
  rw [map_add, h1, h2]

lemma toColim_neg (n : ℕ) (x : (stage M ε n).Carrier) :
    colimNeg M ε (toColim M ε n x) = toColim M ε n (-x) := rfl

lemma toColim_smulK (n : ℕ) (r : k) (x : (stage M ε n).Carrier) :
    colimSmulK M ε r (toColim M ε n x) = toColim M ε n (r • x) := rfl

lemma toColim_smulA (n : ℕ) (a : A) (x : (stage M ε n).Carrier) :
    colimSmulA M ε a (toColim M ε n x) = toColim M ε n (a • x) := rfl

noncomputable instance instZeroColim : Zero (Colim M ε) := ⟨colimZero M ε⟩
noncomputable instance instAddColim : Add (Colim M ε) := ⟨colimAdd M ε⟩
noncomputable instance instNegColim : Neg (Colim M ε) := ⟨colimNeg M ε⟩

noncomputable instance instAddCommGroupColim : AddCommGroup (Colim M ε) where
  add_assoc x y z := by
    obtain ⟨n, x, y, z, rfl, rfl, rfl⟩ := exists_common3 M ε x y z
    change colimAdd M ε (colimAdd M ε (toColim M ε n x) (toColim M ε n y)) (toColim M ε n z) =
      colimAdd M ε (toColim M ε n x) (colimAdd M ε (toColim M ε n y) (toColim M ε n z))
    simp only [toColim_add, add_assoc]
  zero_add x := by
    refine Quotient.inductionOn x fun ⟨n, x⟩ => ?_
    change colimAdd M ε (colimZero M ε) (toColim M ε n x) = toColim M ε n x
    rw [← toColim_zero M ε n, toColim_add, zero_add]
  add_zero x := by
    refine Quotient.inductionOn x fun ⟨n, x⟩ => ?_
    change colimAdd M ε (toColim M ε n x) (colimZero M ε) = toColim M ε n x
    rw [← toColim_zero M ε n, toColim_add, add_zero]
  neg_add_cancel x := by
    refine Quotient.inductionOn x fun ⟨n, x⟩ => ?_
    change colimAdd M ε (colimNeg M ε (toColim M ε n x)) (toColim M ε n x) = colimZero M ε
    rw [toColim_neg, toColim_add, neg_add_cancel, toColim_zero]
  add_comm x y := by
    obtain ⟨n, x, y, rfl, rfl⟩ := exists_common2 M ε x y
    change colimAdd M ε (toColim M ε n x) (toColim M ε n y) =
      colimAdd M ε (toColim M ε n y) (toColim M ε n x)
    simp only [toColim_add, add_comm]
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

noncomputable instance instModuleKColim : Module k (Colim M ε) where
  smul := colimSmulK M ε
  one_smul x := by
    refine Quotient.inductionOn x fun ⟨n, x⟩ => ?_
    change colimSmulK M ε 1 (toColim M ε n x) = toColim M ε n x
    rw [toColim_smulK, one_smul]
  mul_smul r s x := by
    refine Quotient.inductionOn x fun ⟨n, x⟩ => ?_
    change colimSmulK M ε (r * s) (toColim M ε n x) =
      colimSmulK M ε r (colimSmulK M ε s (toColim M ε n x))
    simp only [toColim_smulK, mul_smul]
  smul_zero r := by
    change colimSmulK M ε r (toColim M ε 0 0) = toColim M ε 0 0
    rw [toColim_smulK, smul_zero]
  smul_add r x y := by
    obtain ⟨n, x, y, rfl, rfl⟩ := exists_common2 M ε x y
    change colimSmulK M ε r (colimAdd M ε _ _) =
      colimAdd M ε (colimSmulK M ε r _) (colimSmulK M ε r _)
    simp only [toColim_add, toColim_smulK, smul_add]
  add_smul r s x := by
    refine Quotient.inductionOn x fun ⟨n, x⟩ => ?_
    change colimSmulK M ε (r + s) (toColim M ε n x) =
      colimAdd M ε (colimSmulK M ε r (toColim M ε n x)) (colimSmulK M ε s (toColim M ε n x))
    simp only [toColim_smulK, toColim_add, add_smul]
  zero_smul x := by
    refine Quotient.inductionOn x fun ⟨n, x⟩ => ?_
    change colimSmulK M ε 0 (toColim M ε n x) = colimZero M ε
    rw [toColim_smulK, zero_smul, toColim_zero]

noncomputable instance instModuleAColim : Module A (Colim M ε) where
  smul := colimSmulA M ε
  one_smul x := by
    refine Quotient.inductionOn x fun ⟨n, x⟩ => ?_
    change colimSmulA M ε 1 (toColim M ε n x) = toColim M ε n x
    rw [toColim_smulA, one_smul]
  mul_smul a b x := by
    refine Quotient.inductionOn x fun ⟨n, x⟩ => ?_
    change colimSmulA M ε (a * b) (toColim M ε n x) =
      colimSmulA M ε a (colimSmulA M ε b (toColim M ε n x))
    simp only [toColim_smulA, mul_smul]
  smul_zero a := by
    change colimSmulA M ε a (toColim M ε 0 0) = toColim M ε 0 0
    rw [toColim_smulA, smul_zero]
  smul_add a x y := by
    obtain ⟨n, x, y, rfl, rfl⟩ := exists_common2 M ε x y
    change colimSmulA M ε a (colimAdd M ε _ _) =
      colimAdd M ε (colimSmulA M ε a _) (colimSmulA M ε a _)
    simp only [toColim_add, toColim_smulA, smul_add]
  add_smul a b x := by
    refine Quotient.inductionOn x fun ⟨n, x⟩ => ?_
    change colimSmulA M ε (a + b) (toColim M ε n x) =
      colimAdd M ε (colimSmulA M ε a (toColim M ε n x)) (colimSmulA M ε b (toColim M ε n x))
    simp only [toColim_smulA, toColim_add, add_smul]
  zero_smul x := by
    refine Quotient.inductionOn x fun ⟨n, x⟩ => ?_
    change colimSmulA M ε 0 (toColim M ε n x) = colimZero M ε
    rw [toColim_smulA, zero_smul, toColim_zero]

noncomputable instance instIsScalarTowerColim : IsScalarTower k A (Colim M ε) where
  smul_assoc r a x := by
    refine Quotient.inductionOn x fun ⟨n, x⟩ => ?_
    change colimSmulA M ε (r • a) (toColim M ε n x) =
      colimSmulK M ε r (colimSmulA M ε a (toColim M ε n x))
    simp only [toColim_smulA, toColim_smulK, smul_assoc]

noncomputable def toColimLin (n : ℕ) : (stage M ε n).Carrier →ₗ[k] Colim M ε where
  toFun := toColim M ε n
  map_add' x y := (toColim_add M ε n x y).symm
  map_smul' r x := (toColim_smulK M ε n r x).symm

def colimPart (i : ℤ) : Submodule k (Colim M ε) where
  carrier := { w | ∃ (n : ℕ) (x : (stage M ε n).Carrier),
    w = toColim M ε n x ∧ x ∈ (stage M ε n).dg.part i }
  zero_mem' := ⟨0, 0, rfl, Submodule.zero_mem _⟩
  add_mem' := by
    rintro w₁ w₂ ⟨n₁, x₁, rfl, hx₁⟩ ⟨n₂, x₂, rfl, hx₂⟩
    let n := max n₁ n₂
    refine ⟨n, embed M ε n₁ n (le_max_left _ _) x₁ + embed M ε n₂ n (le_max_right _ _) x₂, ?_, ?_⟩
    · rw [← toColim_add, toColim_embed, toColim_embed]
      rfl
    · exact Submodule.add_mem _
        ((embed_part_iff M ε n₁ n _ i x₁).mpr hx₁)
        ((embed_part_iff M ε n₂ n _ i x₂).mpr hx₂)
  smul_mem' := by
    rintro r w ⟨n, x, rfl, hx⟩
    exact ⟨n, r • x, rfl, Submodule.smul_mem _ r hx⟩

lemma toColim_mem_part_iff (n : ℕ) (i : ℤ) (x : (stage M ε n).Carrier) :
    toColim M ε n x ∈ colimPart M ε i ↔ x ∈ (stage M ε n).dg.part i := by
  constructor
  · rintro ⟨m, y, heq, hy⟩
    rw [toColim_eq_iff] at heq
    obtain ⟨l, hn, hm, hxy⟩ := heq
    rw [← embed_part_iff M ε n l hn i x, hxy, embed_part_iff]
    exact hy
  · intro hx
    exact ⟨n, x, rfl, hx⟩

noncomputable def colimD : Colim M ε →ₗ[k] Colim M ε where
  toFun := Quotient.lift (fun a => toColim M ε a.1 ((stage M ε a.1).dg.d a.2))
    (by
      intro a b h
      change colimRel M ε a b at h
      rw [colimRel_iff_exists] at h
      obtain ⟨l, ha, hb, heq⟩ := h
      rw [toColim_eq_iff]
      refine ⟨l, ha, hb, ?_⟩
      rw [← embed_d, ← embed_d, heq])
  map_add' x y := by
    obtain ⟨n, x, y, rfl, rfl⟩ := exists_common2 M ε x y
    change Quotient.lift _ _ (colimAdd M ε (toColim M ε n x) (toColim M ε n y)) =
      colimAdd M ε (toColim M ε n ((stage M ε n).dg.d x))
        (toColim M ε n ((stage M ε n).dg.d y))
    rw [toColim_add]
    change toColim M ε n ((stage M ε n).dg.d (x + y)) =
      colimAdd M ε (toColim M ε n ((stage M ε n).dg.d x))
        (toColim M ε n ((stage M ε n).dg.d y))
    rw [map_add, toColim_add]
  map_smul' r x := by
    refine Quotient.inductionOn x fun ⟨n, x⟩ => ?_
    change toColim M ε n ((stage M ε n).dg.d (r • x)) =
      colimSmulK M ε r (toColim M ε n ((stage M ε n).dg.d x))
    rw [map_smul, toColim_smulK]

noncomputable def colimProj (i : ℤ) : Colim M ε →ₗ[k] Colim M ε where
  toFun := Quotient.lift (fun a => toColim M ε a.1 (proj (stage M ε a.1).dg.toGrading i a.2))
    (by
      intro a b h
      change colimRel M ε a b at h
      rw [colimRel_iff_exists] at h
      obtain ⟨l, ha, hb, heq⟩ := h
      rw [toColim_eq_iff]
      refine ⟨l, ha, hb, ?_⟩
      have ha' := congr_arg (fun f : _ →ₗ[k] _ => f a.2)
        (proj_comp_graded (stage M ε a.1).dg.toGrading (stage M ε l).dg.toGrading
          (embed M ε a.1 l ha) (fun j y hy => (embed_part_iff M ε a.1 l ha j y).mpr hy) i)
      have hb' := congr_arg (fun f : _ →ₗ[k] _ => f b.2)
        (proj_comp_graded (stage M ε b.1).dg.toGrading (stage M ε l).dg.toGrading
          (embed M ε b.1 l hb) (fun j y hy => (embed_part_iff M ε b.1 l hb j y).mpr hy) i)
      simp only [LinearMap.comp_apply] at ha' hb'
      rw [← ha', ← hb', heq])
  map_add' x y := by
    obtain ⟨n, x, y, rfl, rfl⟩ := exists_common2 M ε x y
    change Quotient.lift _ _ (colimAdd M ε (toColim M ε n x) (toColim M ε n y)) =
      colimAdd M ε (toColim M ε n (proj (stage M ε n).dg.toGrading i x))
        (toColim M ε n (proj (stage M ε n).dg.toGrading i y))
    rw [toColim_add]
    change toColim M ε n (proj (stage M ε n).dg.toGrading i (x + y)) =
      colimAdd M ε (toColim M ε n (proj (stage M ε n).dg.toGrading i x))
        (toColim M ε n (proj (stage M ε n).dg.toGrading i y))
    rw [map_add, toColim_add]
  map_smul' r x := by
    refine Quotient.inductionOn x fun ⟨n, x⟩ => ?_
    change toColim M ε n (proj (stage M ε n).dg.toGrading i (r • x)) =
      colimSmulK M ε r (toColim M ε n (proj (stage M ε n).dg.toGrading i x))
    rw [map_smul, toColim_smulK]

noncomputable def toColimPartEquiv (n : ℕ) :
    (stage M ε n).dg.part n ≃ₗ[k] colimPart M ε n :=
  LinearEquiv.ofBijective
    { toFun := fun x => ⟨toColim M ε n x.1, (toColim_mem_part_iff M ε n n x.1).mpr x.2⟩
      map_add' := fun x y => by
        ext
        exact (toColim_add M ε n x.1 y.1).symm
      map_smul' := fun r x => by
        ext
        exact (toColim_smulK M ε n r x.1).symm }
    (by
      constructor
      · intro x y h
        ext
        exact toColim_injective M ε n (congr_arg Subtype.val h)
      · rintro ⟨w, ⟨m, y, rfl, hy⟩⟩
        by_cases hmn : m ≤ n
        · refine ⟨⟨embed M ε m n hmn y, (embed_part_iff M ε m n hmn n y).mpr hy⟩, ?_⟩
          apply Subtype.ext
          exact toColim_embed M ε m n hmn y
        · have hnm : n ≤ m := by omega
          obtain ⟨x, hx, hxy⟩ := embed_part_surj M ε n m hnm (by omega) hy
          refine ⟨⟨x, hx⟩, ?_⟩
          apply Subtype.ext
          change toColim M ε n x = toColim M ε m y
          rw [← hxy, toColim_embed])

noncomputable def attachPartEquiv {X : Type} [AddCommGroup X] [Module k X] [Module A X]
    [IsScalarTower k A X] (G : PreDG R X) (m : ℕ) (I : Type)
    (n : ℕ) (hmn : m < n) :
    attachPart (R := R) G m I n ≃ₗ[k]
      (G.part n × ((I × ℕ) →₀ R.part ((n - (m + 1) : ℕ) : ℤ))) where
  toFun p :=
    (⟨p.1.1, p.2.1⟩,
     { toFun := fun u => ⟨p.1.2 u, by
         have h := p.2.2 u
         have heq : (n : ℤ) - ((m : ℤ) + 1) = ((n - (m + 1) : ℕ) : ℤ) := by omega
         rwa [heq] at h⟩
       support := p.1.2.support
       mem_support_toFun := fun u => by
         simp [Subtype.ext_iff] })
  invFun q :=
    ⟨(q.1.1, q.2.mapRange (R.part _).subtype rfl),
     ⟨q.1.2, fun u => by
       have heq : (n : ℤ) - ((m : ℤ) + 1) = ((n - (m + 1) : ℕ) : ℤ) := by omega
       rw [heq]
       exact (q.2 u).2⟩⟩
  map_add' _ _ := by
    ext <;> rfl
  map_smul' _ _ := by
    ext <;> rfl
  left_inv _ := by
    ext <;> rfl
  right_inv _ := by
    ext <;> rfl

noncomputable def stageFreeSym (n : ℕ) :
    ∀ m : ℕ, m ≤ n →
      Σ' (F : FreeSym k n ((stage M ε m).dg.part n)),
        ∀ (g : Sym n) (x : M.part n),
          embed M ε 0 m (Nat.zero_le m) ((M.sym n).act g x).1 =
            (F.act g ⟨embed M ε 0 m (Nat.zero_le m) x.1,
              (embed_part_iff M ε 0 m (Nat.zero_le m) n x.1).mpr x.2⟩).1
  | 0, _ =>
    ⟨M.sym n, fun _ _ => rfl⟩
  | m + 1, hmn => by
    obtain ⟨Fprev, hprev⟩ := stageFreeSym n m (Nat.le_of_succ_le hmn)
    have hlt : m < n := by omega
    let d : ℕ := n - (m + 1)
    haveI : Module.Free k (R.part (d : ℤ)) := R.free d
    let bR := Module.Free.chooseBasis k (R.part (d : ℤ))
    let J := Module.Free.ChooseBasisIndex k (R.part (d : ℤ))
    let bFinsupp : Module.Basis (Σ (_ : stageIdx M ε m × ℕ), J) k
        ((stageIdx M ε m × ℕ) →₀ R.part (d : ℤ)) :=
      Finsupp.basis (fun _ => bR)
    let eIdx : ((stageIdx M ε m × J × ℕ) × Sym n) ≃ (Σ (_ : stageIdx M ε m × ℕ), J) :=
      { toFun := fun ⟨⟨i, j, r⟩, t⟩ => ⟨(i, (equivNatProdSym n).symm (r, t)), j⟩
        invFun := fun ⟨⟨i, u⟩, j⟩ =>
          let p := equivNatProdSym n u
          ((i, j, p.1), p.2)
        left_inv := fun ⟨⟨i, j, r⟩, t⟩ => by simp
        right_inv := fun ⟨⟨i, u⟩, j⟩ => by simp }
    let Fnew : FreeSym k n ((stageIdx M ε m × ℕ) →₀ R.part (d : ℤ)) :=
      freeSymOfBasis (bFinsupp.reindex eIdx.symm)
    let Fprod : FreeSym k n
        ((stage M ε m).dg.part n × ((stageIdx M ε m × ℕ) →₀ R.part (d : ℤ))) :=
      freeSymProd Fprev Fnew
    cases m with
    | zero =>
      let ePart := attachPartEquiv (R := R) (stage0 M).dg 0
        { x : M.part 0 // ε x = 0 } n hlt
      refine ⟨freeSymTransfer ePart.symm Fprod, ?_⟩
      intro g x
      have h0 := hprev g x
      have heq1 : embed M ε 0 1 (Nat.zero_le 1) ((M.sym n).act g x).1 =
          step M ε 0 (embed M ε 0 0 le_rfl ((M.sym n).act g x).1) :=
        congr_arg (fun f : (stage M ε 0).Carrier →ₗ[k] (stage M ε 1).Carrier =>
            f ((M.sym n).act g x).1)
          (embed_step M ε 0 0 le_rfl)
      have heq2 : (⟨embed M ε 0 1 (Nat.zero_le 1) x.1,
            (embed_part_iff M ε 0 1 (Nat.zero_le 1) n x.1).mpr x.2⟩ :
            (stage M ε 1).dg.part n) =
          ePart.symm (⟨embed M ε 0 0 le_rfl x.1,
            (embed_part_iff M ε 0 0 le_rfl n x.1).mpr x.2⟩, 0) := by
        apply Subtype.ext
        change embed M ε 0 1 (Nat.zero_le 1) x.1 = _
        have hs := congr_arg (fun f : (stage M ε 0).Carrier →ₗ[k] (stage M ε 1).Carrier => f x.1)
          (embed_step M ε 0 0 le_rfl)
        rw [hs]
        apply Prod.ext
        · rfl
        · ext u; rfl
      rw [heq1, h0, heq2]
      change step M ε 0 (Fprev.act g _).1 =
        (ePart.symm ((Fprod.act g) (ePart (ePart.symm _)))).1
      rw [LinearEquiv.apply_symm_apply]
      apply Prod.ext
      · rfl
      · ext u
        change (0 : A) = ((Fnew.act g 0) u).1
        rw [map_zero]
        rfl
    | succ m' =>
      let S := stage M ε (m' + 1)
      let ePart := attachPartEquiv (R := R) S.dg (m' + 1)
        { z : S.dg.part (m' + 1) // S.dg.d z.1 = 0 } n hlt
      refine ⟨freeSymTransfer ePart.symm Fprod, ?_⟩
      intro g x
      have h0 := hprev g x
      have heq1 : embed M ε 0 (m' + 1 + 1) (Nat.zero_le _) ((M.sym n).act g x).1 =
          step M ε (m' + 1) (embed M ε 0 (m' + 1) (Nat.zero_le _) ((M.sym n).act g x).1) :=
        congr_arg (fun f : (stage M ε 0).Carrier →ₗ[k] (stage M ε (m' + 1 + 1)).Carrier =>
            f ((M.sym n).act g x).1)
          (embed_step M ε 0 (m' + 1) (Nat.zero_le _))
      have heq2 : (⟨embed M ε 0 (m' + 1 + 1) (Nat.zero_le _) x.1,
            (embed_part_iff M ε 0 (m' + 1 + 1) (Nat.zero_le _) n x.1).mpr x.2⟩ :
            (stage M ε (m' + 1 + 1)).dg.part n) =
          ePart.symm (⟨embed M ε 0 (m' + 1) (Nat.zero_le _) x.1,
            (embed_part_iff M ε 0 (m' + 1) (Nat.zero_le _) n x.1).mpr x.2⟩, 0) := by
        apply Subtype.ext
        change embed M ε 0 (m' + 1 + 1) (Nat.zero_le _) x.1 = _
        have hs := congr_arg
          (fun f : (stage M ε 0).Carrier →ₗ[k] (stage M ε (m' + 1 + 1)).Carrier => f x.1)
          (embed_step M ε 0 (m' + 1) (Nat.zero_le _))
        rw [hs]
        apply Prod.ext
        · rfl
        · ext u; rfl
      rw [heq1, h0, heq2]
      change step M ε (m' + 1) (Fprev.act g _).1 =
        (ePart.symm ((Fprod.act g) (ePart (ePart.symm _)))).1
      rw [LinearEquiv.apply_symm_apply]
      apply Prod.ext
      · rfl
      · ext u
        change (0 : A) = ((Fnew.act g 0) u).1
        rw [map_zero]
        rfl

noncomputable def colimDG : DG R (Colim M ε) where
  part := colimPart M ε
  span := by
    refine top_unique ?_
    intro w _
    refine Quotient.inductionOn w fun ⟨n, x⟩ => ?_
    let S : Submodule k (stage M ε n).Carrier :=
      (⨆ i, colimPart M ε i).comap (toColimLin M ε n)
    have hS : ∀ i, (stage M ε n).dg.part i ≤ S := by
      intro i y hy
      exact Submodule.mem_iSup_of_mem i ((toColim_mem_part_iff M ε n i y).mpr hy)
    exact grading_induction (stage M ε n).dg.toGrading S hS x
  split := by
    intro i
    refine ⟨colimProj M ε i, ?_, ?_⟩
    · rintro w ⟨n, x, rfl, hx⟩
      change toColim M ε n (proj _ i x) = toColim M ε n x
      rw [proj_self _ hx]
    · rintro j hj w ⟨n, x, rfl, hx⟩
      change toColim M ε n (proj _ i x) = colimZero M ε
      rw [proj_ne _ hj hx, toColim_zero]
  d := colimD M ε
  lower := by
    rintro i w ⟨n, x, rfl, hx⟩
    exact ⟨n, (stage M ε n).dg.d x, rfl, (stage M ε n).dg.lower i x hx⟩
  square := by
    intro w
    refine Quotient.inductionOn w fun ⟨n, x⟩ => ?_
    change toColim M ε n ((stage M ε n).dg.d ((stage M ε n).dg.d x)) = colimZero M ε
    rw [(stage M ε n).dg.square x, toColim_zero]
  positive := by
    intro i hi
    rw [Submodule.eq_bot_iff]
    rintro w ⟨n, x, rfl, hx⟩
    rw [(stage M ε n).dg.positive i hi] at hx
    have hx0 : x = 0 := hx
    rw [hx0]
    exact toColim_zero M ε n
  sym := fun n => freeSymTransfer (toColimPartEquiv M ε n) (stageFreeSym M ε n n le_rfl).1
  action := by
    rintro i j a ha w ⟨n, x, rfl, hx⟩
    exact ⟨n, a • x, rfl, (stage M ε n).dg.action i j a ha x hx⟩
  rule := by
    intro i a ha w
    refine Quotient.inductionOn w fun ⟨n, x⟩ => ?_
    change toColim M ε n ((stage M ε n).dg.d (a • x)) =
      colimAdd M ε (toColim M ε n (R.d a • x))
        (toColim M ε n (sign k i • (a • (stage M ε n).dg.d x)))
    rw [(stage M ε n).dg.rule i a ha x, toColim_add]

noncomputable def colimExtension : Extension M (colimDG M ε) where
  f := toColimLin M ε 0
  inj := toColim_injective M ε 0
  linear := fun _ _ => rfl
  chain := fun _ => rfl
  graded := fun i x hx => (toColim_mem_part_iff M ε 0 i x).mpr hx
  ontoZero := by
    intro y hy
    obtain ⟨x, hx⟩ := (toColimPartEquiv M ε 0).surjective ⟨y, hy⟩
    exact ⟨x.1, x.2, congr_arg Subtype.val hx⟩
  equivariant := by
    intro n g x
    have h := (stageFreeSym M ε n n le_rfl).2 g x
    change toColim M ε 0 ((M.sym n).act g x).1 =
      (toColimPartEquiv M ε n
        ((stageFreeSym M ε n n le_rfl).1.act g
          ((toColimPartEquiv M ε n).symm
            ⟨toColim M ε 0 x.1, (toColim_mem_part_iff M ε 0 n x.1).mpr x.2⟩))).1
    have hsymm : (toColimPartEquiv M ε n).symm
        ⟨toColim M ε 0 x.1, (toColim_mem_part_iff M ε 0 n x.1).mpr x.2⟩ =
        ⟨embed M ε 0 n (Nat.zero_le n) x.1,
          (embed_part_iff M ε 0 n (Nat.zero_le n) n x.1).mpr x.2⟩ := by
      apply (toColimPartEquiv M ε n).injective
      simp only [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      exact (toColim_embed M ε 0 n (Nat.zero_le n) x.1).symm
    rw [hsymm]
    change toColim M ε 0 ((M.sym n).act g x).1 = toColim M ε n _
    rw [← h]
    exact (toColim_embed M ε 0 n (Nat.zero_le n) ((M.sym n).act g x).1).symm

lemma colim_acyclic
    (hε_d : ∀ z ∈ M.part 1, ∀ h : M.d z ∈ M.part 0, ε ⟨M.d z, h⟩ = 0)
    (hε_act : ∀ a ∈ R.part 0, ∀ x : M.part 0, ε x = 0 →
      ∀ h : a • x.1 ∈ M.part 0, ε ⟨a • x.1, h⟩ = 0) :
    let εN : (colimDG M ε).part 0 →ₗ[k] P := ε.comp (toColimPartEquiv M ε 0).symm.toLinearMap
    (∀ x : M.part 0, εN ⟨(colimExtension M ε).f x.1, (colimExtension M ε).graded 0 x.1 x.2⟩ = ε x) ∧
    AcyclicOver (colimDG M ε) εN := by
  intro εN
  have hεN_apply : ∀ x : M.part 0,
      εN ⟨toColim M ε 0 x.1, (toColim_mem_part_iff M ε 0 0 x.1).mpr x.2⟩ = ε x := by
    intro x
    exact congr_arg ε ((toColimPartEquiv M ε 0).symm_apply_apply x)
  refine ⟨hεN_apply, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := (toColimPartEquiv M ε 0).surjective y
    change εN ⟨toColim M ε 0 x.1, _⟩ = 0 ↔ _
    rw [hεN_apply x]
    constructor
    · intro hx0
      let u : { x : M.part 0 // ε x = 0 } × ℕ := (⟨x, hx0⟩, 0)
      let z₁ : (stage M ε 1).Carrier := (0, Finsupp.single u 1)
      have hz₁_mem : z₁ ∈ (stage M ε 1).dg.part 1 := by
        dsimp [stage, attachStage, attachPreDG, attachPart]
        refine ⟨Submodule.zero_mem _, fun v => ?_⟩
        by_cases hv : v = u
        · subst hv
          simpa [z₁] using R.unit_mem
        · change Finsupp.single u (1 : A) v ∈ R.part _
          rw [Finsupp.single_eq_of_ne hv]
          exact Submodule.zero_mem _
      refine ⟨toColim M ε 1 z₁, (toColim_mem_part_iff M ε 1 1 z₁).mpr hz₁_mem, ?_⟩
      change toColim M ε 1 ((stage M ε 1).dg.d z₁) = toColim M ε 0 x.1
      have hd₁ : (stage M ε 1).dg.d z₁ = step M ε 0 x.1 := by
        apply Prod.ext
        · change M.d 0 + killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1)
            (Finsupp.single u 1) = x.1
          rw [map_zero, zero_add, killMap_single, sgnA_one, one_smul]
        · ext v
          change R.d (Finsupp.single u (1 : A) v) = 0
          by_cases hv : v = u
          · subst hv; simpa using R_d_one R
          · rw [Finsupp.single_eq_of_ne hv, map_zero]
      rw [hd₁]
      have hstep : step M ε 0 x.1 = embed M ε 0 1 (Nat.zero_le 1) x.1 := by
        rw [embed_step M ε 0 0 le_rfl, embed_refl]; rfl
      rw [hstep, toColim_embed]
    · rintro ⟨z, hz, hdz⟩
      obtain ⟨z₁, hz₁⟩ := (toColimPartEquiv M ε 1).surjective ⟨z, hz⟩
      let p₁ : V × (({ x : M.part 0 // ε x = 0 } × ℕ) →₀ A) := z₁.1
      have hz_eq : z = toColim M ε 1 p₁ := (congr_arg Subtype.val hz₁).symm
      rw [hz_eq] at hdz
      change toColim M ε 1 ((stage M ε 1).dg.d p₁) = toColim M ε 0 x.1 at hdz
      have hz₁_prop : p₁.1 ∈ M.part 1 ∧ ∀ u, p₁.2 u ∈ R.part ((1 : ℤ) - ((0 : ℕ) + 1)) :=
        z₁.2
      have hd_snd : p₁.2.mapRange R.d (map_zero R.d) = 0 := by
        ext u
        change R.d (p₁.2 u) = 0
        have hu : p₁.2 u ∈ R.part 0 := by
          simpa using hz₁_prop.2 u
        exact R_d_part0 R hu
      have hd_fst_mem : (stage M ε 1).dg.d p₁ = step M ε 0 (M.d p₁.1 +
          killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1) p₁.2) := by
        apply Prod.ext
        · rfl
        · exact hd_snd
      rw [hd_fst_mem] at hdz
      have hstep : step M ε 0 (M.d p₁.1 +
          killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1) p₁.2) =
          embed M ε 0 1 (Nat.zero_le 1) (M.d p₁.1 +
          killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1) p₁.2) := by
        rw [embed_step M ε 0 0 le_rfl, embed_refl]; rfl
      rw [hstep] at hdz
      have hdz' : toColim M ε 0 (M.d p₁.1 +
          killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1) p₁.2) =
          toColim M ε 0 x.1 :=
        (toColim_embed M ε 0 1 (Nat.zero_le 1) (M.d p₁.1 +
          killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1) p₁.2)).symm.trans hdz
      have hx_eq : M.d p₁.1 +
          killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1) p₁.2 = x.1 :=
        toColim_injective M ε 0 hdz'
      have hmd_mem : M.d p₁.1 ∈ M.part 0 := by
        simpa using M.lower 1 p₁.1 hz₁_prop.1
      have hkill_mem : killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1) p₁.2 ∈
          M.part 0 := by
        change p₁.2.sum (fun u a => sgnA R a • u.1.1.1) ∈ M.part 0
        refine Submodule.sum_mem _ fun u _ => ?_
        have hu : p₁.2 u ∈ R.part 0 := by simpa using hz₁_prop.2 u
        simpa using M.action 0 0 (sgnA R (p₁.2 u)) (sgnA_mem R 0 hu) u.1.1.1 u.1.1.2
      have hkill_zero : ε ⟨killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1) p₁.2,
          hkill_mem⟩ = 0 := by
        have hsum : ∀ (f : ({ x : M.part 0 // ε x = 0 } × ℕ) →₀ A)
            (hf : ∀ u, f u ∈ R.part 0)
            (hmem : killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1) f ∈ M.part 0),
            ε ⟨killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1) f, hmem⟩ = 0 := by
          intro f hf hmem
          refine Finsupp.induction f ?_ ?_ hf hmem
          · intro _ hmem0
            have h0 : (⟨killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1) 0,
                hmem0⟩ : M.part 0) = 0 := by
              apply Subtype.ext
              exact map_zero _
            rw [h0, map_zero]
          · intro u a g hu _ ih hfg hmem'
            have hgu : g u = 0 := Finsupp.notMem_support_iff.mp hu
            have ha0 : a ∈ R.part 0 := by
              have h1 := hfg u
              change (Finsupp.single u a) u + g u ∈ R.part 0 at h1
              rw [Finsupp.single_eq_same, hgu, add_zero] at h1
              exact h1
            have hg0 : ∀ v, g v ∈ R.part 0 := by
              intro v
              by_cases hvu : v = u
              · subst hvu
                rw [hgu]
                exact Submodule.zero_mem _
              · have h1 := hfg v
                change (Finsupp.single u a) v + g v ∈ R.part 0 at h1
                rw [Finsupp.single_eq_of_ne hvu, zero_add] at h1
                exact h1
            have hma : killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1)
                (Finsupp.single u a) ∈ M.part 0 := by
              rw [killMap_single, sgnA_homog R 0 ha0, sign_zero, one_smul]
              simpa using M.action 0 0 a ha0 u.1.1.1 u.1.1.2
            have hmg : killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1) g ∈
                M.part 0 := by
              have hsub := Submodule.sub_mem (M.part 0) hmem' hma
              simpa [map_add] using hsub
            have hsplit : (⟨killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1)
                (Finsupp.single u a + g), hmem'⟩ : M.part 0) =
                ⟨killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1)
                  (Finsupp.single u a), hma⟩ +
                ⟨killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1) g, hmg⟩ := by
              ext; simp [map_add]
            rw [hsplit, map_add, ih hg0 hmg, add_zero]
            have hsing : (⟨killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1)
                (Finsupp.single u a), hma⟩ : M.part 0) =
                ⟨a • u.1.1.1, by simpa using M.action 0 0 a ha0 u.1.1.1 u.1.1.2⟩ := by
              apply Subtype.ext
              change killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1)
                (Finsupp.single u a) = a • u.1.1.1
              rw [killMap_single, sgnA_homog R 0 ha0, sign_zero, one_smul]
            rw [hsing]
            exact hε_act a ha0 u.1.1 u.1.2 _
        exact hsum p₁.2 (fun u => by simpa using hz₁_prop.2 u) hkill_mem
      have hsub : (⟨x.1, x.2⟩ : M.part 0) = ⟨M.d p₁.1, hmd_mem⟩ +
          ⟨killMap (R := R) (fun t : { x : M.part 0 // ε x = 0 } => t.1.1) p₁.2, hkill_mem⟩ := by
        ext; exact hx_eq.symm
      change ε ⟨x.1, x.2⟩ = 0
      rw [hsub, map_add, hε_d p₁.1 hz₁_prop.1 hmd_mem, hkill_zero, add_zero]
  · intro i hi y hy
    constructor
    · intro hdy
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n + 1 : ℕ) := ⟨(i - 1).toNat, by omega⟩
      obtain ⟨y₀, hy₀⟩ := (toColimPartEquiv M ε (n + 1)).surjective ⟨y, hy⟩
      have hy_eq : y = toColim M ε (n + 1) y₀.1 := (congr_arg Subtype.val hy₀).symm
      rw [hy_eq] at hdy
      have hdy₀ : (stage M ε (n + 1)).dg.d y₀.1 = 0 := by
        apply toColim_injective M ε (n + 1)
        rw [toColim_zero]
        exact hdy
      let u : { z : (stage M ε (n + 1)).dg.part (n + 1) //
          (stage M ε (n + 1)).dg.d z.1 = 0 } × ℕ := (⟨y₀, hdy₀⟩, 0)
      let z₁ : (stage M ε (n + 2)).Carrier := (0, Finsupp.single u 1)
      have hz₁_mem : z₁ ∈ (stage M ε (n + 2)).dg.part ((n + 1 : ℕ) + 1 : ℤ) := by
        dsimp [stage, attachStage, attachPreDG, attachPart]
        refine ⟨Submodule.zero_mem _, fun v => ?_⟩
        by_cases hv : v = u
        · subst hv
          simpa [z₁] using R.unit_mem
        · change Finsupp.single u (1 : A) v ∈ R.part _
          rw [Finsupp.single_eq_of_ne hv]
          exact Submodule.zero_mem _
      refine ⟨toColim M ε (n + 2) z₁,
        (toColim_mem_part_iff M ε (n + 2) ((n + 1 : ℕ) + 1 : ℤ) z₁).mpr hz₁_mem, ?_⟩
      change toColim M ε (n + 2) ((stage M ε (n + 2)).dg.d z₁) = y
      have hd₁ : (stage M ε (n + 2)).dg.d z₁ = step M ε (n + 1) y₀.1 := by
        apply Prod.ext
        · change (stage M ε (n + 1)).dg.d 0 +
            killMap (R := R) (fun t : { z : (stage M ε (n + 1)).dg.part (n + 1) //
              (stage M ε (n + 1)).dg.d z.1 = 0 } => t.1.1) (Finsupp.single u 1) = y₀.1
          rw [map_zero, zero_add, killMap_single, sgnA_one, one_smul]
        · ext v
          change R.d (Finsupp.single u (1 : A) v) = 0
          by_cases hv : v = u
          · subst hv; simpa using R_d_one R
          · rw [Finsupp.single_eq_of_ne hv, map_zero]
      rw [hd₁]
      have hstep : step M ε (n + 1) y₀.1 = embed M ε (n + 1) (n + 2) (Nat.le_succ _) y₀.1 := by
        rw [embed_step M ε (n + 1) (n + 1) le_rfl, embed_refl]; rfl
      rw [hstep, toColim_embed, ← hy_eq]
    · rintro ⟨z, _, rfl⟩
      exact (colimDG M ε).square z

end TowerAndColim

end OMA.P_mo_241877_c3

theorem OMA.solution : type_of% @OMA.S_mo_241877_c3.main := by
  intro k _ A _ _ R V _ _ _ _ M P _ _ ε hε_d hε_act
  refine ⟨OMA.P_mo_241877_c3.Colim M ε, inferInstance, inferInstance, inferInstance, inferInstance,
    OMA.P_mo_241877_c3.colimDG M ε, OMA.P_mo_241877_c3.colimExtension M ε,
    ε.comp (OMA.P_mo_241877_c3.toColimPartEquiv M ε 0).symm.toLinearMap,
    OMA.P_mo_241877_c3.colim_acyclic M ε hε_d hε_act⟩
