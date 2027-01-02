import OMAStatements.S_mo_262823_c3

open NumberField NumberField.InfinitePlace Module Polynomial
open OMA.S_mo_262823_c3
open scoped TensorProduct

namespace OMA.P_mo_262823_c3

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem torsion_sign [IsTotallyReal K] (u : (𝓞 K)ˣ) :
    u ∈ NumberField.Units.torsion K ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro hu
    let w : InfinitePlace K := Classical.arbitrary _
    let φ := embedding_of_isReal (IsTotallyReal.isReal w)
    have h : |φ (u : K)| = 1 := by
      rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
      exact (NumberField.Units.mem_torsion (K := K) (x := u)).mp hu w
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h | h
    · left
      apply NumberField.Units.coe_injective K
      exact φ.injective (by simpa using h)
    · right
      apply NumberField.Units.coe_injective K
      exact φ.injective (by simpa using h)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact neg_one_mem_torsion

private def classHom : Additive (𝓞 K)ˣ →+ UnitQuotient K :=
  MonoidHom.toAdditive (QuotientGroup.mk' (NumberField.Units.torsion K))

omit [NumberField K] in
private theorem class_surjective : Function.Surjective (@unitClass K _) :=
  QuotientGroup.mk'_surjective _

private def action (σ : K ≃ₐ[ℚ] K) : Module.End ℤ (UnitQuotient K) :=
  AddMonoidHom.toIntLinearMap (M := UnitQuotient K) (M₂ := UnitQuotient K)
    (MonoidHom.toAdditive
      (QuotientGroup.map _ _ (conjugateUnit σ) (by
        intro u hu
        obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.mp
          ((CommGroup.mem_torsion u).mp hu)
        exact (CommGroup.mem_torsion _).mpr (isOfFinOrder_iff_pow_eq_one.mpr
          ⟨n, hn, by
            change (conjugateUnit σ u) ^ n = 1
            rw [← map_pow, e, map_one]⟩))))

private theorem action_class (σ : K ≃ₐ[ℚ] K) (u : (𝓞 K)ˣ) :
    action σ (unitClass u) = unitClass (conjugateUnit σ u) := rfl

private theorem coe_conjugate (σ : K ≃ₐ[ℚ] K) (u : (𝓞 K)ˣ) :
    (conjugateUnit σ u : K) = σ (u : K) := rfl

private theorem action_pow_class (σ : K ≃ₐ[ℚ] K) (n : ℕ) (u : (𝓞 K)ˣ) :
    (action σ ^ n) (unitClass u) = unitClass (conjugateUnit (σ ^ n) u) := by
  induction n with
  | zero =>
    simp only [pow_zero, Module.End.one_apply]
    rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, action_class]
    congr 1
    apply NumberField.Units.coe_injective K
    simp only [coe_conjugate, pow_succ', AlgEquiv.mul_apply]

private theorem orbit_sum [IsTotallyReal K] [IsGalois ℚ K]
    (p : ℕ) (hd : finrank ℚ K = p) (σ : K ≃ₐ[ℚ] K) (hs : orderOf σ = p) :
    (∑ i ∈ Finset.range p, action σ ^ i) = 0 := by
  classical
  let q : Fin p → (K ≃ₐ[ℚ] K) := fun i => σ ^ (i : ℕ)
  have hq : Function.Bijective q := by
    apply (Fintype.bijective_iff_injective_and_card q).mpr
    refine ⟨?_, ?_⟩
    · intro i j h
      exact Fin.ext (pow_injOn_Iio_orderOf (show (i : ℕ) < orderOf σ by rw [hs]; exact i.isLt)
        (show (j : ℕ) < orderOf σ by rw [hs]; exact j.isLt) h)
    · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hd]
  let e := Equiv.ofBijective q hq
  ext x
  obtain ⟨u, rfl⟩ := class_surjective x
  simp only [LinearMap.sum_apply, LinearMap.zero_apply, action_pow_class]
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑ i : Fin p, classHom (Additive.ofMul (conjugateUnit (e i) u))) = 0
  rw [← Equiv.sum_comp e.symm (fun i : Fin p => classHom (Additive.ofMul (conjugateUnit (e i) u)))]
  simp only [Equiv.apply_symm_apply, ← map_sum]
  change Additive.ofMul (QuotientGroup.mk (∏ g : K ≃ₐ[ℚ] K, conjugateUnit g u)) = 0
  apply (QuotientGroup.eq_one_iff _).mpr
  have hn := NumberField.Units.norm K u
  let φ : (𝓞 K)ˣ →* K :=
    (algebraMap (𝓞 K) K).toMonoidHom.comp (_root_.Units.coeHom (𝓞 K))
  have hprod : φ (∏ g : K ≃ₐ[ℚ] K, conjugateUnit g u) =
      algebraMap ℚ K (Algebra.norm ℚ (u : K)) := by
    rw [map_prod, Algebra.norm_eq_prod_automorphisms]
    rfl
  rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp hn with hn | hn
  · have h : (∏ g : K ≃ₐ[ℚ] K, conjugateUnit g u) = 1 :=
      NumberField.Units.coe_injective K (by simpa [hn, φ] using hprod)
    rw [h]
    exact Subgroup.one_mem _
  · have h : (∏ g : K ≃ₐ[ℚ] K, conjugateUnit g u) = -1 :=
      NumberField.Units.coe_injective K (by simpa [hn, φ] using hprod)
    rw [h]
    exact neg_one_mem_torsion

private theorem ideal_model (p : ℕ) [Fact p.Prime]
    {M : Type} [AddCommGroup M] [Module ℤ M]
    (b : Basis (Fin (p - 1)) ℤ M) (T : Module.End ℤ M)
    (hT : (∑ i ∈ Finset.range p, T ^ i) = 0) :
    ∃ (ζ : 𝓞 (CyclotomicField p ℚ)) (I : Ideal (𝓞 (CyclotomicField p ℚ))),
      IsPrimitiveRoot (ζ : CyclotomicField p ℚ) p ∧ I ≠ ⊥ ∧
      ∃ e : M ≃ₗ[ℤ] I, ∀ x,
        (e (T x) : 𝓞 (CyclotomicField p ℚ)) = ζ * (e x : 𝓞 (CyclotomicField p ℚ)) := by
  classical
  let hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p : ℚ) := ⟨by exact_mod_cast hp.ne_zero⟩
  let F := CyclotomicField p ℚ
  let : IsCyclotomicExtension {p} ℚ F := CyclotomicField.isCyclotomicExtension p ℚ
  let W := ℚ ⊗[ℤ] M
  let z := IsCyclotomicExtension.zeta p ℚ F
  have hz : IsPrimitiveRoot z p := IsCyclotomicExtension.zeta_spec p ℚ F
  let ζ := hz.toInteger
  let pb := hz.powerBasis ℚ
  have hgen : pb.gen = z := hz.powerBasis_gen ℚ
  let TQ : Module.End ℚ W := Module.End.baseChangeHom ℤ ℚ M T
  have hroot : aeval TQ (minpoly ℚ pb.gen) = 0 := by
    rw [hgen, ← cyclotomic_eq_minpoly_rat hz hp.pos,
      cyclotomic_prime, map_sum]
    simp only [map_pow, aeval_X]
    simpa only [TQ, map_sum, map_pow, map_zero] using
      congrArg (Module.End.baseChangeHom ℤ ℚ M) hT
  let ρ : F →ₐ[ℚ] Module.End ℚ W := pb.lift TQ hroot
  have hρ : ρ z = TQ := by
    simpa only [hgen] using pb.lift_gen TQ hroot
  let j : M →ₗ[ℤ] W := TensorProduct.mk ℤ ℚ M 1
  have hj : Function.Injective j := by
    intro x y h
    apply b.repr.injective
    ext i
    have hi := congrArg (fun t => (b.baseChange ℚ).repr t i) h
    change (b.baseChange ℚ).repr (1 ⊗ₜ[ℤ] x) i = (b.baseChange ℚ).repr (1 ⊗ₜ[ℤ] y) i at hi
    simp only [Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one] at hi
    exact_mod_cast hi
  let i₀ : Fin (p - 1) := ⟨0, by have := hp.two_le; omega⟩
  let v := j (b i₀)
  have hv : v ≠ 0 := fun h => b.ne_zero i₀ (hj (h.trans (map_zero j).symm))
  let E : F →ₗ[ℚ] W := (LinearMap.applyₗ (R := ℚ) v).comp ρ.toLinearMap
  have hE (a : F) : E a = ρ a v := rfl
  have hE_inj : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot]
    apply (LinearMap.ker E).eq_bot_iff.mpr
    intro a ha
    change E a = 0 at ha
    by_contra h
    apply hv
    calc
      v = ρ (a⁻¹ * a) v := by rw [inv_mul_cancel₀ h, map_one, Module.End.one_apply]
      _ = ρ a⁻¹ (E a) := by rw [map_mul, Module.End.mul_apply, hE]
      _ = 0 := by rw [ha, map_zero]
  have hF : finrank ℚ F = p - 1 :=
    (IsCyclotomicExtension.finrank F (cyclotomic.irreducible_rat hp.pos)).trans
      (Nat.totient_prime hp)
  have hW : finrank ℚ W = p - 1 := by
    rw [finrank_eq_card_basis (b.baseChange ℚ), Fintype.card_fin]
  let : Module.Finite ℚ F := Module.Finite.of_basis pb.basis
  let : Module.Finite ℚ W := Module.Finite.of_basis (b.baseChange ℚ)
  let e := E.linearEquivOfInjective hE_inj (hF.trans hW.symm)
  let f : M →ₗ[ℤ] F := (e.symm.toLinearMap.restrictScalars ℤ).comp j
  have hf : Function.Injective f := e.symm.injective.comp hj
  have hfT (x : M) : f (T x) = z * f x := by
    apply e.injective
    change e (e.symm (j (T x))) = e (z * f x)
    rw [LinearEquiv.apply_symm_apply]
    change j (T x) = E (z * f x)
    rw [hE, map_mul, Module.End.mul_apply, hρ, ← hE]
    change j (T x) = TQ (e (e.symm (j x)))
    rw [LinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 F)) (fun i => f (b i))
  choose a ha using hd
  let g : M →ₗ[ℤ] 𝓞 F := b.constr ℤ a
  let c : 𝓞 F →ₗ[ℤ] F := (IsScalarTower.toAlgHom ℤ (𝓞 F) F).toLinearMap
  have hcg : c.comp g = (LinearMap.mulLeft ℤ ((d : 𝓞 F) : F)).comp f := by
    apply b.ext
    intro i
    simpa [g, c, LinearMap.mulLeft_apply, Algebra.smul_def] using ha i
  have hg (x : M) : (g x : F) = ((d : 𝓞 F) : F) * f x := LinearMap.congr_fun hcg x
  have hd0 : ((d : 𝓞 F) : F) ≠ 0 := by
    intro h
    apply nonZeroDivisors.ne_zero d.prop
    apply (RingOfIntegers.coe_injective (K := F))
    simpa only [map_zero] using h
  have hg_inj : Function.Injective g := by
    intro x y h
    apply hf
    exact mul_left_cancel₀ hd0 ((hg x).symm.trans ((congrArg c h).trans (hg y)))
  have hgT (x : M) : g (T x) = ζ * g x := by
    apply RingOfIntegers.coe_injective
    rw [map_mul]
    change (g (T x) : F) = z * (g x : F)
    rw [hg (T x), hfT, hg x]
    ring
  let L := g.range
  have hclosed (r : 𝓞 F) : ∀ y ∈ L, r * y ∈ L := by
    have hr : r ∈ Algebra.adjoin ℤ ({ζ} : Set (𝓞 F)) := by
      rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hz]
      trivial
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      obtain rfl : r = ζ := Set.mem_singleton_iff.mp hr
      rintro y ⟨x, rfl⟩
      exact ⟨T x, hgT x⟩
    | algebraMap n =>
      intro y hy
      simpa [Algebra.smul_def] using L.smul_mem n hy
    | add r s _ _ hr hs =>
      intro y hy
      rw [add_mul]
      exact L.add_mem (hr y hy) (hs y hy)
    | mul r s _ _ hr hs =>
      intro y hy
      rw [mul_assoc]
      exact hr _ (hs y hy)
  let I : Ideal (𝓞 F) :=
    { carrier := L
      zero_mem' := L.zero_mem
      add_mem' := L.add_mem
      smul_mem' := hclosed }
  have hI : I ≠ ⊥ := by
    intro h
    have hm : g (b i₀) ∈ I := ⟨b i₀, rfl⟩
    rw [h, Ideal.mem_bot] at hm
    exact b.ne_zero i₀ (hg_inj (hm.trans (map_zero g).symm))
  let gI : M →ₗ[ℤ] I :=
    { toFun := fun x => ⟨g x, ⟨x, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add g x y)
      map_smul' := fun n x => Subtype.ext (g.map_smul' n x) }
  let eI := LinearEquiv.ofBijective gI
    ⟨fun _ _ h => hg_inj (congrArg Subtype.val h), fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  exact ⟨ζ, I, hz, hI, eI, hgT⟩

theorem solutionAux : type_of% @OMA.S_mo_262823_c3.main := by
  classical
  intro p _ K _ _ _ _ hd σ hs
  refine ⟨torsion_sign, ?_⟩
  have hr : NumberField.Units.rank K = p - 1 := by
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank, hd]
  let b := (NumberField.Units.basisModTorsion K).reindex (finCongr hr)
  obtain ⟨ζ, I, hz, hI, e, he⟩ := ideal_model p b (action σ) (orbit_sum p hd σ hs)
  exact ⟨ζ, I, hz, hI, e, fun u => action_class σ u ▸ he (unitClass u)⟩

end
end OMA.P_mo_262823_c3

theorem OMA.solution : type_of% @OMA.S_mo_262823_c3.main := OMA.P_mo_262823_c3.solutionAux
