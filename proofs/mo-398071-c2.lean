import OMAStatements.S_mo_398071_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_398071_c2

namespace OMA.P_mo_398071_c2

open AddMonoidAlgebra Equiv Finset

section Basic

variable {n : ℕ}

private lemma shift_strictAnti (a : Weight n) : StrictAnti (shift a) := by
  intro i j hij
  have ha : a.val j ≤ a.val i := a.property hij.le
  have hi : (i.val : ℤ) < (j.val : ℤ) := by exact_mod_cast hij
  dsimp [shift]
  omega

private lemma shift_injective : Function.Injective (@shift n) := by
  intro a b h
  apply Subtype.ext
  funext i
  have hi := congrFun h i
  dsimp [shift] at hi
  omega

private lemma exists_weight_of_strictAnti {b : Lattice n} (hb : StrictAnti b) :
    ∃ a : Weight n, shift a = b := by
  refine ⟨⟨fun i => b i + (i.val : ℤ), ?_⟩, ?_⟩
  · intro i j hij
    have hstep : ∀ k : ℕ, (hk : i.val + k < n) →
        b ⟨i.val + k, hk⟩ + ((i.val + k : ℕ) : ℤ) ≤ b i + (i.val : ℤ) := by
      intro k
      induction k with
      | zero =>
        intro hk
        simp
      | succ k ih =>
        intro hk
        have hk' : i.val + k < n := by omega
        have hlt : (⟨i.val + k, hk'⟩ : Fin n) < ⟨i.val + (k + 1), hk⟩ := by
          simp [Fin.lt_def]
        have hb' : b ⟨i.val + (k + 1), hk⟩ < b ⟨i.val + k, hk'⟩ := hb hlt
        have := ih hk'
        push_cast at *
        omega
    have hk : i.val + (j.val - i.val) < n := by omega
    have h := hstep (j.val - i.val) hk
    have hj : (⟨i.val + (j.val - i.val), hk⟩ : Fin n) = j := by
      ext
      dsimp
      omega
    rw [hj] at h
    push_cast at h
    have hij' : i.val ≤ j.val := hij
    dsimp
    omega
  · funext i
    simp [shift]

private lemma strictAnti_comp_perm_eq_one {b c : Lattice n}
    (hb : StrictAnti b) (hc : StrictAnti c) {σ : Perm (Fin n)} (h : b ∘ σ = c) :
    σ = 1 := by
  have hmono : Monotone σ := by
    intro i j hij
    by_contra hlt
    push Not at hlt
    have h1 : b (σ i) < b (σ j) := hb hlt
    have h2 : c j ≤ c i := hc.antitone hij
    have hi := congrFun h i
    have hj := congrFun h j
    dsimp [Function.comp] at hi hj
    omega
  have hsm : StrictMono σ := hmono.strictMono_of_injective σ.injective
  ext i
  exact congrArg Fin.val (by
    have hge : ∀ k : Fin n, k ≤ σ k := by
      intro k
      exact hsm.id_le k
    have hle : ∀ k : Fin n, σ k ≤ k := by
      intro k
      have : σ.symm (σ k) = k := σ.symm_apply_apply k
      by_contra hgt
      push Not at hgt
      have hsm_symm : StrictMono σ.symm := by
        intro x y hxy
        by_contra hcontra
        push Not at hcontra
        have := hsm.monotone hcontra
        simp at this
        omega
      have h1 := hsm_symm.id_le (σ k)
      rw [this] at h1
      exact not_le_of_gt hgt h1
    exact le_antisymm (hle i) (hge i))

private lemma exists_perm_strictAnti_of_injective {b : Lattice n} (hb : Function.Injective b) :
    ∃ π : Perm (Fin n), StrictAnti (b ∘ π) := by
  let g : Fin n → OrderDual ℤ := fun i => OrderDual.toDual (b i)
  refine ⟨Tuple.sort g, ?_⟩
  intro i j hij
  have hm : g (Tuple.sort g i) ≤ g (Tuple.sort g j) := Tuple.monotone_sort g hij.le
  have hle : b (Tuple.sort g j) ≤ b (Tuple.sort g i) := hm
  have hne : b (Tuple.sort g j) ≠ b (Tuple.sort g i) := fun heq =>
    hij.ne ((Tuple.sort g).injective (hb heq.symm))
  exact lt_of_le_of_ne hle hne

/-! ### Permutation action on Laurent polynomials -/

private def permLattice (τ : Perm (Fin n)) : Lattice n ≃+ Lattice n where
  toFun b := b ∘ τ
  invFun b := b ∘ τ.symm
  left_inv b := by funext i; simp
  right_inv b := by funext i; simp
  map_add' b c := rfl

private noncomputable def permAct (τ : Perm (Fin n)) : Laurent n ≃+* Laurent n :=
  AddMonoidAlgebra.mapDomainRingEquiv ℤ (permLattice τ)

private lemma permAct_single (τ : Perm (Fin n)) (b : Lattice n) (r : ℤ) :
    permAct τ (single b r) = single (b ∘ τ) r := by
  simp [permAct, permLattice]

private lemma permAct_coeff (τ : Perm (Fin n)) (f : Laurent n) (b : Lattice n) :
    (permAct τ f).coeff (b ∘ τ) = f.coeff b := by
  rw [permAct, AddMonoidAlgebra.coeff_mapDomainRingEquiv]
  rw [Finsupp.equivMapDomain_apply]
  congr 1
  funext i
  simp [permLattice]

private lemma permAct_coeff' (τ : Perm (Fin n)) (f : Laurent n) (b : Lattice n) :
    (permAct τ f).coeff b = f.coeff (b ∘ τ.symm) := by
  have h := permAct_coeff τ f (b ∘ τ.symm)
  have hb : (b ∘ τ.symm) ∘ τ = b := by funext i; simp
  rw [hb] at h
  exact h

private lemma permAct_alternant (τ : Perm (Fin n)) (b : Lattice n) :
    permAct τ (alternant b) = (Perm.sign τ : ℤ) • alternant b := by
  unfold alternant
  rw [map_sum, Finset.smul_sum]
  have hsum :
      ∑ σ : Perm (Fin n), permAct τ (single (b ∘ σ) (Perm.sign σ : ℤ)) =
      ∑ σ : Perm (Fin n), single (b ∘ (σ * τ)) (Perm.sign σ : ℤ) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [permAct_single]
    rfl
  rw [hsum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  change single (b ∘ (σ * τ)) (Perm.sign σ : ℤ) =
    (Perm.sign τ : ℤ) • single (b ∘ (σ * τ)) (Perm.sign (σ * τ) : ℤ)
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul]
  congr 1
  rw [map_mul, Units.val_mul]
  have hsign : (Perm.sign τ : ℤ) * (Perm.sign τ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]
  calc
    (Perm.sign σ : ℤ) = (Perm.sign σ : ℤ) * 1 := (mul_one _).symm
    _ = (Perm.sign σ : ℤ) * ((Perm.sign τ : ℤ) * (Perm.sign τ : ℤ)) := by rw [hsign]
    _ = (Perm.sign τ : ℤ) * ((Perm.sign σ : ℤ) * (Perm.sign τ : ℤ)) := by ring

private lemma permAct_denom (τ : Perm (Fin n)) :
    permAct τ (denom n) = (Perm.sign τ : ℤ) • denom n :=
  permAct_alternant τ _

private def IsAnti (f : Laurent n) : Prop :=
  ∀ τ : Perm (Fin n), permAct τ f = (Perm.sign τ : ℤ) • f

private lemma isAnti_alternant (b : Lattice n) : IsAnti (alternant b) :=
  fun τ => permAct_alternant τ b

private lemma coeff_zsmul_apply (r : ℤ) (f : Laurent n) (b : Lattice n) :
    (r • f).coeff b = r * f.coeff b := by
  change (r • f.coeff) b = r * f.coeff b
  simp

private lemma isAnti_coeff_comp {f : Laurent n} (hf : IsAnti f) (τ : Perm (Fin n)) (b : Lattice n) :
    f.coeff (b ∘ τ) = (Perm.sign τ : ℤ) * f.coeff b := by
  have h := congrArg (fun g : Laurent n => g.coeff (b ∘ τ)) (hf τ)
  rw [permAct_coeff, coeff_zsmul_apply] at h
  have hsign : (Perm.sign τ : ℤ) * (Perm.sign τ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign τ) with hs | hs <;> simp [hs]
  calc
    f.coeff (b ∘ τ) = 1 * f.coeff (b ∘ τ) := (one_mul _).symm
    _ = (Perm.sign τ : ℤ) * ((Perm.sign τ : ℤ) * f.coeff (b ∘ τ)) := by
          rw [← mul_assoc, hsign]
    _ = (Perm.sign τ : ℤ) * f.coeff b := by rw [← h]

private lemma isAnti_coeff_eq_zero_of_not_injective {f : Laurent n} (hf : IsAnti f)
    {b : Lattice n} (hb : ¬ Function.Injective b) : f.coeff b = 0 := by
  unfold Function.Injective at hb
  push Not at hb
  rcases hb with ⟨i, j, hij, hne⟩
  have hcomp : b ∘ Equiv.swap i j = b := by
    funext k
    by_cases hki : k = i
    · subst hki; simpa using hij.symm
    · by_cases hkj : k = j
      · subst hkj; simpa using hij
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have h := isAnti_coeff_comp hf (Equiv.swap i j) b
  rw [hcomp, Perm.sign_swap hne] at h
  simp at h
  omega

private lemma alternant_coeff_shift (a b : Weight n) :
    (alternant (shift b)).coeff (shift a) = if b = a then 1 else 0 := by
  unfold alternant
  have hcoeff :
      (∑ σ : Perm (Fin n), single (shift b ∘ σ) (Perm.sign σ : ℤ)).coeff (shift a) =
      ∑ σ : Perm (Fin n), (single (shift b ∘ σ) (Perm.sign σ : ℤ)).coeff (shift a) := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [hcoeff]
  by_cases hba : b = a
  · subst hba
    rw [if_pos rfl]
    rw [Finset.sum_eq_single (1 : Perm (Fin n))]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro σ _ hσ
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
      intro heq
      exact hσ (strictAnti_comp_perm_eq_one (shift_strictAnti b) (shift_strictAnti b) heq.symm)
    · simp
  · rw [if_neg hba]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
    intro heq
    have hσ : σ = 1 := strictAnti_comp_perm_eq_one (shift_strictAnti b) (shift_strictAnti a) heq.symm
    subst hσ
    exact hba (shift_injective (by simpa using heq.symm))

private lemma finsupp_sum_alternant_coeff (c : Weight n →₀ ℤ) (a : Weight n) :
    (c.sum fun v m => m • alternant (shift v)).coeff (shift a) = c a := by
  rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases ha : a ∈ c.support
  · rw [Finset.sum_eq_single a]
    · rw [coeff_zsmul_apply, alternant_coeff_shift, if_pos rfl, mul_one]
    · intro v _ hva
      rw [coeff_zsmul_apply, alternant_coeff_shift, if_neg hva, mul_zero]
    · intro h; exact absurd ha h
  · have hca : c a = 0 := by simpa using ha
    rw [hca]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hva : v ≠ a := fun h => ha (h ▸ hv)
    rw [coeff_zsmul_apply, alternant_coeff_shift, if_neg hva, mul_zero]

private lemma isAnti_finsupp_sum_alternant (c : Weight n →₀ ℤ) :
    IsAnti (c.sum fun v m => m • alternant (shift v)) := by
  intro τ
  rw [Finsupp.sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_zsmul, permAct_alternant, smul_comm]

private lemma anti_basis_expansion {f : Laurent n} (hf : IsAnti f) :
    ∃ c : Weight n →₀ ℤ,
      f = c.sum (fun v m => m • alternant (shift v)) ∧
      ∀ v, c v = f.coeff (shift v) := by
  classical
  let S : Finset (Lattice n) := f.coeff.support
  let W : Finset (Weight n) :=
    S.biUnion fun b =>
      if h : StrictAnti b then
        {Classical.choose (exists_weight_of_strictAnti h)}
      else
        ∅
  have hmemW : ∀ v : Weight n, shift v ∈ S → v ∈ W := by
    intro v hv
    rw [Finset.mem_biUnion]
    refine ⟨shift v, hv, ?_⟩
    rw [dif_pos (shift_strictAnti v)]
    simp only [Finset.mem_singleton]
    exact shift_injective (Classical.choose_spec (exists_weight_of_strictAnti (shift_strictAnti v))).symm
  let c : Weight n →₀ ℤ := Finsupp.onFinset W (fun v => f.coeff (shift v)) (by
    intro v hv
    apply hmemW v
    exact Finsupp.mem_support_iff.mpr hv)
  refine ⟨c, ?_, fun v => rfl⟩
  let g := c.sum fun v m => m • alternant (shift v)
  have hg : IsAnti g := isAnti_finsupp_sum_alternant c
  ext b
  by_cases hb : Function.Injective b
  · rcases exists_perm_strictAnti_of_injective hb with ⟨π, hπ⟩
    rcases exists_weight_of_strictAnti hπ with ⟨v, hv⟩
    have hfb := isAnti_coeff_comp hf π b
    have hgb := isAnti_coeff_comp hg π b
    rw [← hv] at hfb hgb
    have hgv : g.coeff (shift v) = f.coeff (shift v) := by
      exact finsupp_sum_alternant_coeff c v
    have hsign : (Perm.sign π : ℤ) * (Perm.sign π : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Perm.sign π) with hs | hs <;> simp [hs]
    calc
      f.coeff b = 1 * f.coeff b := (one_mul _).symm
      _ = (Perm.sign π : ℤ) * ((Perm.sign π : ℤ) * f.coeff b) := by
            rw [← mul_assoc, hsign]
      _ = (Perm.sign π : ℤ) * f.coeff (shift v) := by rw [← hfb]
      _ = (Perm.sign π : ℤ) * g.coeff (shift v) := by rw [← hgv]
      _ = (Perm.sign π : ℤ) * ((Perm.sign π : ℤ) * g.coeff b) := by rw [hgb]
      _ = 1 * g.coeff b := by rw [← mul_assoc, hsign]
      _ = g.coeff b := one_mul _
  · rw [isAnti_coeff_eq_zero_of_not_injective hf hb,
        isAnti_coeff_eq_zero_of_not_injective hg hb]

/-! ### Shifting monomials and embedding `MvPolynomial (Fin n) ℤ` into `Laurent n` -/

private noncomputable def shiftUnit (k : ℤ) : Laurent n :=
  single (fun _ => k) 1

private lemma shiftUnit_mul (k l : ℤ) :
    shiftUnit (n := n) k * shiftUnit l = shiftUnit (k + l) := by
  simp only [shiftUnit, single_mul_single, one_mul]
  rfl

private lemma shiftUnit_zero : shiftUnit (n := n) 0 = 1 := by
  rw [shiftUnit, AddMonoidAlgebra.one_def]
  rfl

private lemma shiftUnit_cancel (k : ℤ) {f g : Laurent n}
    (h : shiftUnit k * f = shiftUnit k * g) : f = g := by
  have := congrArg (fun x => shiftUnit (-k) * x) h
  rw [← mul_assoc, ← mul_assoc, shiftUnit_mul] at this
  simpa [shiftUnit_zero] using this

private lemma shiftUnit_mul_alternant (k : ℤ) (b : Lattice n) :
    shiftUnit k * alternant b = alternant (fun i => b i + k) := by
  unfold shiftUnit alternant
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [single_mul_single, one_mul]
  congr 1
  funext i
  simp [Function.comp, add_comm]

private lemma permAct_shiftUnit (τ : Perm (Fin n)) (k : ℤ) :
    permAct τ (shiftUnit k) = shiftUnit k := by
  rw [shiftUnit, permAct_single]
  rfl

private def toLattice (e : Fin n →₀ ℕ) : Lattice n := fun i => (e i : ℤ)

private lemma toLattice_add (e₁ e₂ : Fin n →₀ ℕ) :
    toLattice (e₁ + e₂) = toLattice e₁ + toLattice e₂ := by
  funext i
  simp [toLattice]

private lemma toLattice_injective : Function.Injective (@toLattice n) := by
  intro e₁ e₂ h
  ext i
  have hi := congrFun h i
  simp [toLattice] at hi
  exact hi

private def toLatticeHom : (Fin n →₀ ℕ) →+ Lattice n where
  toFun := toLattice
  map_zero' := by funext i; simp [toLattice]
  map_add' := toLattice_add

private noncomputable def toLaurent (n : ℕ) : MvPolynomial (Fin n) ℤ →+* Laurent n :=
  MvPolynomial.eval₂Hom AddMonoidAlgebra.singleZeroRingHom
    (fun i => AddMonoidAlgebra.single (Pi.single i 1) 1)

private lemma single_one_pow (i : Fin n) (a : ℕ) :
    (single (Pi.single i (1 : ℤ) : Lattice n) (1 : ℤ)) ^ a =
      single (Pi.single i (a : ℤ) : Lattice n) (1 : ℤ) := by
  induction a with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.one_def]
    congr 1
    funext j
    simp
  | succ a ih =>
    rw [pow_succ, ih, single_mul_single, one_mul]
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · rw [Pi.add_apply, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji, add_zero]

private lemma toLaurent_monomial (e : Fin n →₀ ℕ) (r : ℤ) :
    toLaurent n (MvPolynomial.monomial e r) = single (toLattice e) r := by
  simp only [toLaurent, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  have hprod :
      e.prod (fun i k => (single (Pi.single i (1 : ℤ) : Lattice n) (1 : ℤ)) ^ k) =
      single (toLattice e) 1 := by
    induction e using Finsupp.induction with
    | zero =>
      rw [Finsupp.prod_zero_index, AddMonoidAlgebra.one_def]
      congr 1
    | single_add i a f hif ha ih =>
      rw [Finsupp.prod_add_index' (by intro j; simp) (by intro j k l; simp [pow_add])]
      rw [Finsupp.prod_single_index (by simp)]
      rw [ih, single_one_pow, single_mul_single, one_mul]
      congr 1
      funext j
      by_cases hji : j = i
      · subst hji; simp [toLattice]
      · simp [toLattice, Pi.single_eq_of_ne hji, Finsupp.single_eq_of_ne hji]
  rw [hprod]
  change single 0 r * single (toLattice e) 1 = single (toLattice e) r
  rw [single_mul_single, mul_one, zero_add]

private lemma toLaurent_X (i : Fin n) :
    toLaurent n (MvPolynomial.X i) = single (Pi.single i 1) 1 := by
  simp [toLaurent]

private lemma toLaurent_coeff_toLattice (p : MvPolynomial (Fin n) ℤ) (e : Fin n →₀ ℕ) :
    (toLaurent n p).coeff (toLattice e) = p.coeff e := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_add, hp, hq]
  | monomial f r =>
    rw [toLaurent_monomial, AddMonoidAlgebra.coeff_single, MvPolynomial.coeff_monomial]
    by_cases h : f = e
    · subst h; simp
    · have hne : toLattice f ≠ toLattice e := fun heq => h (toLattice_injective heq)
      simp [h, hne]

private lemma toLaurent_injective : Function.Injective (toLaurent n) := by
  intro p q h
  ext e
  rw [← toLaurent_coeff_toLattice p e, ← toLaurent_coeff_toLattice q e, h]

private lemma toLaurent_rename (τ : Perm (Fin n)) (p : MvPolynomial (Fin n) ℤ) :
    toLaurent n (MvPolynomial.rename τ p) = permAct τ.symm (toLaurent n p) := by
  have h : (toLaurent n).comp (MvPolynomial.rename τ).toRingHom =
      (permAct τ.symm).toRingHom.comp (toLaurent n) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_C, toLaurent, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      change single 0 r = permAct τ.symm (single 0 r)
      rw [permAct_single]
      rfl
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_X, toLaurent_X]
      change single (Pi.single (τ i) 1) 1 = permAct τ.symm (single (Pi.single i 1) 1)
      rw [permAct_single]
      congr 1
      funext j
      by_cases hji : j = τ i
      · subst hji; simp
      · have hne : τ.symm j ≠ i := fun heq => hji (by rw [← heq]; simp)
        simp [Function.comp, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]
  exact congrFun (congrArg DFunLike.coe h) p

private lemma exists_shift_toLaurent (f : Laurent n) :
    ∃ (k : ℕ) (p : MvPolynomial (Fin n) ℤ), shiftUnit (k : ℤ) * f = toLaurent n p := by
  classical
  let k : ℕ := f.coeff.support.sup fun b => Finset.univ.sup fun i => (-b i).toNat
  have hk : ∀ b ∈ f.coeff.support, ∀ i : Fin n, 0 ≤ b i + (k : ℤ) := by
    intro b hb i
    have h1 : (-b i).toNat ≤ Finset.univ.sup fun j => (-b j).toNat :=
      Finset.le_sup (f := fun j => (-b j).toNat) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun j => (-b j).toNat) ≤ k :=
      Finset.le_sup (f := fun b => Finset.univ.sup fun j => (-b j).toNat) hb
    omega
  let toExp : (b : Lattice n) → (∀ i, 0 ≤ b i + (k : ℤ)) → (Fin n →₀ ℕ) :=
    fun b _ => Finsupp.equivFunOnFinite.symm fun i => (b i + (k : ℤ)).toNat
  let p : MvPolynomial (Fin n) ℤ :=
    f.coeff.support.sum fun b =>
      if h : ∀ i, 0 ≤ b i + (k : ℤ) then
        MvPolynomial.monomial (toExp b h) (f.coeff b)
      else 0
  refine ⟨k, p, ?_⟩
  have hsum : shiftUnit (k : ℤ) * f =
      f.coeff.support.sum fun b => single (fun i => b i + (k : ℤ)) (f.coeff b) := by
    have hf : f = f.coeff.sum fun b r => single b r :=
      (AddMonoidAlgebra.sum_coeff_single f).symm
    conv_lhs => rw [hf]
    rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [shiftUnit, single_mul_single, one_mul]
    congr 1
    funext i
    simp [add_comm]
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbk := hk b hb
  rw [dif_pos hbk, toLaurent_monomial]
  congr 1
  funext i
  simp [toLattice, toExp]
  have hi := hbk i
  omega

/-! ### Vandermonde factorization and divisibility in `MvPolynomial (Fin n) ℤ` -/

private noncomputable def vandProd (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)

private lemma vandProd_ne_zero (n : ℕ) : vandProd n ≠ 0 := by
  unfold vandProd
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  rw [sub_ne_zero]
  intro h
  have hji : j = i := MvPolynomial.X_injective h
  exact (Finset.mem_Ioi.mp hj).ne' hji

private lemma prod_single_one (s : Finset (Fin n)) (g : Fin n → Lattice n) :
    ∏ i ∈ s, single (g i) (1 : ℤ) = single (∑ i ∈ s, g i) (1 : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, single_mul_single, one_mul]

private lemma toLaurent_vandProd_term (σ : Perm (Fin n)) :
    toLaurent n (∏ i : Fin n, (MvPolynomial.X (σ⁻¹ i)) ^ ((Fin.revPerm i).val)) =
      single ((fun i : Fin n => -(i.val : ℤ) + ((n - 1 : ℕ) : ℤ)) ∘ σ) 1 := by
  rw [map_prod]
  have hterm :
      ∏ i : Fin n, toLaurent n ((MvPolynomial.X (σ⁻¹ i)) ^ ((Fin.revPerm i).val)) =
      ∏ i : Fin n, single (Pi.single (σ⁻¹ i) ((Fin.revPerm i).val : ℤ) : Lattice n) (1 : ℤ) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, toLaurent_X, single_one_pow]
  rw [hterm, prod_single_one]
  congr 1
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single (σ j)]
  · have hinv : σ⁻¹ (σ j) = j := by simp
    rw [hinv, Pi.single_eq_same, Fin.revPerm_apply, Fin.val_rev]
    dsimp [Function.comp]
    omega
  · intro i _ hi
    have hne : j ≠ σ⁻¹ i := fun heq => hi (by rw [heq]; simp)
    exact Pi.single_eq_of_ne hne _
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma toLaurent_vandProd_eq (n : ℕ) :
    shiftUnit ((n - 1 : ℕ) : ℤ) * denom n =
      (Perm.sign (Fin.revPerm (n := n)) : ℤ) • toLaurent n (vandProd n) := by
  have hsign : (Perm.sign (Fin.revPerm (n := n)) : ℤ) *
      (Perm.sign (Fin.revPerm (n := n)) : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign (Fin.revPerm (n := n))) with h | h <;> simp [h]
  have hdet :
      vandProd n =
        (Perm.sign (Fin.revPerm (n := n)) : ℤ) •
          ((Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ)).submatrix
            id Fin.revPerm).det := by
    rw [Matrix.det_permute' Fin.revPerm, Matrix.det_vandermonde]
    rcases Int.units_eq_one_or (Perm.sign (Fin.revPerm (n := n))) with h | h <;>
      simp [h, vandProd]
  rw [hdet, map_zsmul, smul_smul, hsign, one_smul]
  rw [denom, shiftUnit_mul_alternant, Matrix.det_apply, map_sum]
  unfold alternant
  have hlhs :
      ∑ σ : Perm (Fin n), single ((fun i : Fin n => -(i.val : ℤ) + ((n - 1 : ℕ) : ℤ)) ∘ σ) (Perm.sign σ : ℤ) =
      ∑ τ : Perm (Fin n), single ((fun i : Fin n => -(i.val : ℤ) + ((n - 1 : ℕ) : ℤ)) ∘ ⇑(τ⁻¹ : Perm (Fin n))) (Perm.sign τ⁻¹ : ℤ) :=
    (Equiv.sum_comp (Equiv.inv (Perm (Fin n))) (fun σ : Perm (Fin n) =>
      single ((fun i : Fin n => -(i.val : ℤ) + ((n - 1 : ℕ) : ℤ)) ∘ σ) (Perm.sign σ : ℤ))).symm
  rw [hlhs]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hprod :
      toLaurent n (∏ i : Fin n, (Matrix.vandermonde (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ)).submatrix id Fin.revPerm (τ i) i) =
      single ((fun i : Fin n => -(i.val : ℤ) + ((n - 1 : ℕ) : ℤ)) ∘ ⇑(τ⁻¹ : Perm (Fin n))) 1 := by
    have heq := toLaurent_vandProd_term τ⁻¹
    rw [inv_inv] at heq
    simpa [Matrix.submatrix_apply, Matrix.vandermonde_apply] using heq
  rw [Units.smul_def, map_zsmul, hprod, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  congr 1
  simp [Perm.sign_inv]

private lemma denom_cancel {f g : Laurent n} (h : denom n * f = denom n * g) : f = g := by
  have hsub : denom n * (f - g) = 0 := by rw [mul_sub, h, sub_self]
  rcases exists_shift_toLaurent (f - g) with ⟨k, p, hp⟩
  have h0 : shiftUnit ((n - 1 : ℕ) : ℤ) * denom n * (shiftUnit (k : ℤ) * (f - g)) = 0 := by
    calc
      shiftUnit ((n - 1 : ℕ) : ℤ) * denom n * (shiftUnit (k : ℤ) * (f - g))
          = shiftUnit ((n - 1 : ℕ) : ℤ) * shiftUnit (k : ℤ) * (denom n * (f - g)) := by ring
      _ = 0 := by rw [hsub, mul_zero]
  rw [toLaurent_vandProd_eq, hp] at h0
  have hsign : (Perm.sign (Fin.revPerm (n := n)) : ℤ) *
      (Perm.sign (Fin.revPerm (n := n)) : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign (Fin.revPerm (n := n))) with hs | hs <;> simp [hs]
  have h1 : toLaurent n (vandProd n * p) = 0 := by
    rw [map_mul]
    have h2 := congrArg (fun x : Laurent n => (Perm.sign (Fin.revPerm (n := n)) : ℤ) • x) h0
    simp only [smul_zero] at h2
    rw [smul_mul_assoc, smul_smul, hsign, one_smul] at h2
    exact h2
  have hp0 : vandProd n * p = 0 := toLaurent_injective (by simpa using h1)
  have hpz : p = 0 := (mul_eq_zero.mp hp0).resolve_left (vandProd_ne_zero n)
  rw [hpz, map_zero] at hp
  have hfg : f - g = 0 := shiftUnit_cancel (k : ℤ) (by simpa using hp)
  exact sub_eq_zero.mp hfg

private lemma dvd_X_sub_X_of_aeval_eq_zero {m : ℕ}
    {a b : Fin (m + 1)} (hab : a ≠ b) {p : MvPolynomial (Fin (m + 1)) ℤ}
    (hp : MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℤ) a (MvPolynomial.X b)) p = 0) :
    (MvPolynomial.X b - MvPolynomial.X a) ∣ p := by
  let σ : Perm (Fin (m + 1)) := Equiv.swap 0 a
  have hσa : σ a = 0 := by simp [σ]
  have hσb_ne : σ b ≠ 0 := by
    intro h
    have : b = a := σ.injective (h.trans hσa.symm)
    exact hab this.symm
  obtain ⟨k, hk⟩ := Fin.eq_succ_of_ne_zero hσb_ne
  let φ : MvPolynomial (Fin (m + 1)) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial (Fin m) ℤ) :=
    (MvPolynomial.renameEquiv ℤ σ).trans (MvPolynomial.finSuccEquiv ℤ m)
  let ψ : MvPolynomial (Fin (m + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin m) ℤ :=
    MvPolynomial.aeval (fun j : Fin (m + 1) => Fin.cases (MvPolynomial.X k) MvPolynomial.X (σ j))
  have hcomp :
      (Polynomial.evalRingHom (MvPolynomial.X k : MvPolynomial (Fin m) ℤ)).comp φ.toRingHom =
      ψ.toRingHom.comp (MvPolynomial.aeval (R := ℤ) (Function.update (MvPolynomial.X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℤ) a (MvPolynomial.X b))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [φ, ψ]
    · intro j
      change Polynomial.eval (MvPolynomial.X k) (φ (MvPolynomial.X j)) =
        ψ (MvPolynomial.aeval (R := ℤ) (Function.update (MvPolynomial.X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℤ) a (MvPolynomial.X b)) (MvPolynomial.X j))
      simp only [φ, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_X, MvPolynomial.aeval_X]
      by_cases hja : j = a
      · subst hja
        simp [hσa, MvPolynomial.finSuccEquiv_X_zero, ψ, hk]
      · have hne : σ j ≠ 0 := by
          intro h
          exact hja (σ.injective (h.trans hσa.symm))
        obtain ⟨r, hr⟩ := Fin.eq_succ_of_ne_zero hne
        simp [hr, MvPolynomial.finSuccEquiv_X_succ, ψ, Function.update_of_ne hja]
  have hroot : Polynomial.IsRoot (φ p) (MvPolynomial.X k) := by
    change Polynomial.eval (MvPolynomial.X k) (φ p) = 0
    have h : Polynomial.eval (MvPolynomial.X k) (φ p) =
        ψ (MvPolynomial.aeval (R := ℤ) (Function.update (MvPolynomial.X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℤ) a (MvPolynomial.X b)) p) :=
      congrFun (congrArg DFunLike.coe hcomp) p
    rw [h, hp, map_zero]
  have hdvd : Polynomial.X - Polynomial.C (MvPolynomial.X k) ∣ φ p :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  have hφba : φ (MvPolynomial.X a - MvPolynomial.X b) = Polynomial.X - Polynomial.C (MvPolynomial.X k) := by
    simp [φ, hσa, hk, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
  rw [← hφba] at hdvd
  rcases hdvd with ⟨q, hq⟩
  refine ⟨-φ.symm q, ?_⟩
  have h1 := congrArg φ.symm hq
  simp only [map_mul, AlgEquiv.symm_apply_apply] at h1
  rw [h1]
  ring

private lemma dvd_prod_of_eval_eq_zero {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℤ}
    (hp : ∀ i j : Fin (m + 1), i < j →
      MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℤ) i (MvPolynomial.X j)) p = 0)
    (S : Finset (Fin (m + 1) × Fin (m + 1)))
    (hS : ∀ q ∈ S, q.1 < q.2) :
    (∏ q ∈ S, (MvPolynomial.X q.2 - MvPolynomial.X q.1)) ∣ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert r S hr ih =>
    have hSr : ∀ q ∈ S, q.1 < q.2 := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hrlt : r.1 < r.2 := hS r (Finset.mem_insert_self r S)
    rcases ih hSr with ⟨Q, hQ⟩
    let ev := MvPolynomial.aeval (R := ℤ) (Function.update (MvPolynomial.X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℤ) r.1 (MvPolynomial.X r.2))
    have h0 : ev p = 0 := hp r.1 r.2 hrlt
    rw [hQ, map_mul, map_prod] at h0
    have hprod_ne : ∏ q ∈ S, ev (MvPolynomial.X q.2 - MvPolynomial.X q.1) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
      have hqlt : q.1 < q.2 := hSr q hq
      have hqr : q ≠ r := fun heq => hr (heq ▸ hq)
      simp only [ev, map_sub, MvPolynomial.aeval_X, sub_ne_zero]
      intro heq
      have hfun : Function.update (id : Fin (m + 1) → Fin (m + 1)) r.1 r.2 q.2 =
                  Function.update (id : Fin (m + 1) → Fin (m + 1)) r.1 r.2 q.1 := by
        apply MvPolynomial.X_injective (R := ℤ)
        by_cases h1 : q.2 = r.1 <;> by_cases h2 : q.1 = r.1 <;>
          simp_all [Function.update_apply]
      by_cases h2 : q.2 = r.1
      · by_cases h1 : q.1 = r.1
        · exact hqlt.ne (h1.trans h2.symm)
        · simp [h1, h2] at hfun
          exact absurd (hfun ▸ hqlt) (not_lt.mpr (h2 ▸ hrlt.le))
      · by_cases h1 : q.1 = r.1
        · simp [h1, h2] at hfun
          exact hqr (Prod.ext h1 hfun)
        · simp [h1, h2] at hfun
          exact hqlt.ne hfun.symm
    have hQ0 : ev Q = 0 := (mul_eq_zero.mp h0).resolve_left hprod_ne
    rcases dvd_X_sub_X_of_aeval_eq_zero hrlt.ne hQ0 with ⟨Q', hQ'⟩
    refine ⟨Q', ?_⟩
    rw [Finset.prod_insert hr, hQ, hQ']
    ring

private lemma dvd_vandProd_of_anti {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℤ}
    (hp : ∀ τ : Perm (Fin (m + 1)), MvPolynomial.rename τ p = (Perm.sign τ : ℤ) • p) :
    vandProd (m + 1) ∣ p := by
  have heval : ∀ i j : Fin (m + 1), i < j →
      MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℤ) i (MvPolynomial.X j)) p = 0 := by
    intro i j hij
    let ev := MvPolynomial.aeval (R := ℤ) (Function.update (MvPolynomial.X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℤ) i (MvPolynomial.X j))
    have hcomp : ev.comp (MvPolynomial.rename (Equiv.swap i j)) = ev := by
      apply MvPolynomial.algHom_ext
      intro k
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, ev, MvPolynomial.aeval_X]
      by_cases hki : k = i
      · subst hki; simp [Function.update_of_ne hij.ne']
      · by_cases hkj : k = j
        · subst hkj; simp [Function.update_of_ne hij.ne']
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have h1 := congrFun (congrArg DFunLike.coe hcomp) p
    simp only [AlgHom.comp_apply] at h1
    rw [hp (Equiv.swap i j), Perm.sign_swap hij.ne] at h1
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, map_neg] at h1
    have h2 : (2 : ℤ) • ev p = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h1.symm
    have h2' : (2 : MvPolynomial (Fin (m + 1)) ℤ) * ev p = 0 := by
      simpa [zsmul_eq_mul] using h2
    exact (mul_eq_zero.mp h2').resolve_left (by norm_num)
  let S : Finset (Fin (m + 1) × Fin (m + 1)) :=
    Finset.univ.filter fun q => q.1 < q.2
  have hS : ∀ q ∈ S, q.1 < q.2 := fun q hq => (Finset.mem_filter.mp hq).2
  have hdvd := dvd_prod_of_eval_eq_zero heval S hS
  have heq : ∏ q ∈ S, (MvPolynomial.X q.2 - MvPolynomial.X q.1) = vandProd (m + 1) := by
    unfold vandProd
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and]
      exact (Finset.mem_filter.mp hq).2
    · intro q₁ _ q₂ _ h
      cases q₁; cases q₂
      simp_all
    · intro x hx
      refine ⟨(x.1, x.2), ?_, by cases x; rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · intro q _; rfl
  rwa [heq] at hdvd

private lemma denom_dvd_of_isAnti {m : ℕ} {f : Laurent (m + 1)} (hf : IsAnti f) :
    ∃ s : Laurent (m + 1), denom (m + 1) * s = f := by
  rcases exists_shift_toLaurent f with ⟨k, p, hp⟩
  have hanti : ∀ τ : Perm (Fin (m + 1)), MvPolynomial.rename τ p = (Perm.sign τ : ℤ) • p := by
    intro τ
    apply toLaurent_injective
    rw [toLaurent_rename, map_zsmul, ← hp, map_mul, permAct_shiftUnit, hf τ.symm]
    rw [show τ.symm = τ⁻¹ from rfl, Perm.sign_inv, mul_smul_comm]
  rcases dvd_vandProd_of_anti hanti with ⟨q, hq⟩
  refine ⟨shiftUnit (((m + 1 - 1 : ℕ) : ℤ) - (k : ℤ)) *
    ((Perm.sign (Fin.revPerm (n := m + 1)) : ℤ) • toLaurent (m + 1) q), ?_⟩
  apply shiftUnit_cancel (k : ℤ)
  calc
    shiftUnit (k : ℤ) * (denom (m + 1) * (shiftUnit (((m + 1 - 1 : ℕ) : ℤ) - (k : ℤ)) *
        ((Perm.sign (Fin.revPerm (n := m + 1)) : ℤ) • toLaurent (m + 1) q)))
        = (shiftUnit ((m + 1 - 1 : ℕ) : ℤ) * denom (m + 1)) *
            ((Perm.sign (Fin.revPerm (n := m + 1)) : ℤ) • toLaurent (m + 1) q) := by
            have hk : shiftUnit (n := m + 1) (k : ℤ) *
                shiftUnit (((m + 1 - 1 : ℕ) : ℤ) - (k : ℤ)) =
                shiftUnit ((m + 1 - 1 : ℕ) : ℤ) := by
              rw [shiftUnit_mul]
              congr 1
              omega
            rw [← hk]
            ring
    _ = ((Perm.sign (Fin.revPerm (n := m + 1)) : ℤ) • toLaurent (m + 1) (vandProd (m + 1))) *
          ((Perm.sign (Fin.revPerm (n := m + 1)) : ℤ) • toLaurent (m + 1) q) := by
            rw [toLaurent_vandProd_eq]
    _ = ((Perm.sign (Fin.revPerm (n := m + 1)) : ℤ) *
          (Perm.sign (Fin.revPerm (n := m + 1)) : ℤ)) •
          toLaurent (m + 1) (vandProd (m + 1) * q) := by
            rw [smul_mul_smul_comm, map_mul]
    _ = toLaurent (m + 1) p := by
            have hsign : (Perm.sign (Fin.revPerm (n := m + 1)) : ℤ) *
                (Perm.sign (Fin.revPerm (n := m + 1)) : ℤ) = 1 := by
              rcases Int.units_eq_one_or (Perm.sign (Fin.revPerm (n := m + 1))) with hs | hs <;> simp [hs]
            rw [hsign, one_smul, ← hq]
    _ = shiftUnit (k : ℤ) * f := hp.symm

end Basic

theorem solution_main : type_of% @OMA.S_mo_398071_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hex : ∀ a : Weight (m + 1), ∃ s : Laurent (m + 1), denom (m + 1) * s = alternant (shift a) :=
    fun a => denom_dvd_of_isAnti (isAnti_alternant (shift a))
  let s : Weight (m + 1) → Laurent (m + 1) := fun a => Classical.choose (hex a)
  have hs : ∀ a, denom (m + 1) * s a = alternant (shift a) := fun a => Classical.choose_spec (hex a)
  have hsym : ∀ (b : Weight (m + 1)) (τ : Perm (Fin (m + 1))), permAct τ (s b) = s b := by
    intro b τ
    apply denom_cancel
    have hsign : (Perm.sign τ : ℤ) * (Perm.sign τ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]
    have h1 := congrArg (permAct τ) (hs b)
    rw [map_mul, permAct_denom, permAct_alternant] at h1
    have h2 := congrArg (fun x : Laurent (m + 1) => (Perm.sign τ : ℤ) • x) h1
    rw [smul_mul_assoc, smul_smul, hsign, one_smul, smul_smul, hsign, one_smul] at h2
    rw [h2, hs b]
  refine ⟨s, hs, ?_, ?_⟩
  · intro t ht
    funext a
    exact denom_cancel ((ht a).trans (hs a).symm)
  · intro a b
    have hanti : IsAnti (alternant (shift a) * s b) := by
      intro τ
      rw [map_mul, permAct_alternant, hsym b τ, smul_mul_assoc]
    rcases anti_basis_expansion hanti with ⟨c, hc, hcoeff⟩
    refine ⟨c, ?_, hcoeff, ?_⟩
    · apply denom_cancel
      rw [← mul_assoc, hs a, hc, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_smul_comm, hs v]
    · intro d hd
      ext v
      rw [hcoeff v]
      have hmul := congrArg (fun x : Laurent (m + 1) => denom (m + 1) * x) hd
      dsimp at hmul
      rw [← mul_assoc, hs a, Finsupp.sum, Finset.mul_sum] at hmul
      have hmul' : alternant (shift a) * s b = d.sum fun u r => r • alternant (shift u) := by
        rw [hmul, Finsupp.sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [mul_smul_comm, hs u]
      rw [hmul', finsupp_sum_alternant_coeff]

end OMA.P_mo_398071_c2

theorem OMA.solution : type_of% @OMA.S_mo_398071_c2.main :=
  OMA.P_mo_398071_c2.solution_main
