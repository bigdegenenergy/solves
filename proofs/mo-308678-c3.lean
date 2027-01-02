import OMAStatements.S_mo_308678_c3

/-! The general lower bound uses the transfer argument of `mo-308678-c2`.
The example counts the normalizer by reducing its matrices to diagonal or
antidiagonal form.
-/

namespace OMA.P_mo_308678_c3

open Subgroup Matrix OMA.S_mo_308678_c3

private theorem lowerBound (G : Type) [Group G] [Finite G] [IsSimpleGroup G]
    (hG : ¬ IsMulCommutative G) (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    (hP : 1 < Nat.card P) (hcomm : IsMulCommutative P) :
    2 * Nat.card P ≤ Nat.card (normalizer (P : Set G)) := by
  let C := centralizer (P : Set G)
  let N := normalizer (P : Set G)
  have hPC : P.toSubgroup ≤ C := P.toSubgroup.le_centralizer
  have hCN : C ≤ N := centralizer_le_normalizer _
  have hcard : C.relIndex N * Nat.card C = Nat.card N := by
    simpa only [relIndex_bot_left, Nat.mul_comm] using
      (relIndex_mul_relIndex ⊥ C N (show (⊥ : Subgroup G) ≤ C from bot_le) hCN)
  have hd : p ∣ Nat.card G := by
    obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
    have h : k ≠ 0 := by
      rintro rfl
      simp [hk] at hP
    exact (hk ▸ dvd_pow (dvd_refl p) h).trans P.toSubgroup.card_subgroup_dvd_card
  have hindex : 2 ≤ C.relIndex N := by
    have hzero : C.relIndex N ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hcard
      exact Nat.card_pos.ne' hcard.symm
    suffices C.relIndex N ≠ 1 by omega
    intro he
    have hn : N ≤ C := relIndex_eq_one.mp he
    let f := MonoidHom.transferSylow P hn
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker inferInstance with hk | hk
    · apply hG
      refine isMulCommutative_iff.mpr fun a b => (f.ker_eq_bot_iff.mp hk) ?_
      rw [map_mul, map_mul]
      exact isMulCommutative_iff.mp hcomm _ _
    · have ht := MonoidHom.not_dvd_card_ker_transferSylow P hn
      rw [hk, card_top] at ht
      exact ht hd
  rw [← hcard]
  exact Nat.mul_le_mul hindex (Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hPC))

private abbrev F := GaloisField 2 3
private abbrev S := ExampleGroup

private theorem fieldCard : Nat.card F = 8 := GaloisField.card 2 3 (by decide)
private theorem unitsCard : Nat.card Fˣ = 7 := by
  have h := Nat.card_eq_card_units_add_one F
  rw [fieldCard] at h
  omega

private theorem negOne : (-1 : F) = 1 := by
  exact neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero (1 : F))

private theorem sqOne {a : F} (h : a ^ 2 = 1) : a = 1 := by
  simpa [negOne] using sq_eq_one_iff.mp h

private theorem simple : IsSimpleGroup S := by
  let Z := center S
  let f := QuotientGroup.mk' Z
  have hz : Z = ⊥ := by
    refine le_bot_iff.mp fun x hx => ?_
    obtain ⟨a, ha, ha'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hx
    simp only [Fintype.card_fin] at ha
    rw [sqOne ha, map_one] at ha'
    exact mem_bot.mpr (Subtype.ext ha'.symm)
  have : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [fieldCard]; decide)
  exact (MulEquiv.ofBijective f
    ⟨f.ker_eq_bot_iff.mp (by simpa [f] using hz), QuotientGroup.mk'_surjective Z⟩).isSimpleGroup

private theorem groupCard : Nat.card S = 504 := by
  classical
  let := Fintype.ofFinite F
  let d := (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin 2) F →* Fˣ)
  let f : S →* d.ker :=
    Matrix.SpecialLinearGroup.toGL.codRestrict d.ker fun g => by
      exact Matrix.SpecialLinearGroup.coeToGL_det g
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Matrix.SpecialLinearGroup.toGL_injective (congrArg Subtype.val h), ?_⟩
    intro g
    have hg := congrArg Units.val (show d g.val = 1 from g.property)
    refine ⟨⟨g.val.val, hg⟩, Subtype.ext ?_⟩
    exact Units.ext rfl
  have hS := Nat.card_congr (MulEquiv.ofBijective f hf).toEquiv
  have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin 2) F) = 3528 := by
    rw [Matrix.card_GL_field, ← Nat.card_eq_fintype_card, fieldCard]
    norm_num [Fin.prod_univ_two]
  have h := d.ker.card_mul_index
  rw [index_ker, MonoidHom.range_eq_top.mpr Matrix.GeneralLinearGroup.det_surjective,
    card_top, unitsCard, hGL, ← hS] at h
  omega

private noncomputable def diag : Fˣ →* S where
  toFun u := ⟨diagonal ![(u : F), (↑u⁻¹ : F)], by simp [det_diagonal, Fin.prod_univ_two]⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    apply Subtype.ext
    change diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [mul_comm]

private theorem diag_injective : Function.Injective diag := by
  intro u v h
  apply Units.ext
  exact congrArg (fun g : S => g.val 0 0) h

private theorem diagonalCard : Nat.card diag.range = 7 :=
  (Nat.card_congr (MonoidHom.ofInjective diag_injective).toEquiv).symm.trans unitsCard

private noncomputable def diagonalSylow : Sylow 7 S :=
  IsPGroup.toSylow (IsPGroup.of_card (G := ↥diag.range) (p := 7) (n := 1) (by simpa using diagonalCard)) (by
    have h := diag.range.card_mul_index
    rw [diagonalCard, groupCard] at h
    have hi : diag.range.index = 72 := by omega
    rw [hi]
    decide)

private theorem diagonalSylow_card : Nat.card diagonalSylow = 7 := diagonalCard

private theorem existsUnit : ∃ u : Fˣ, (u : F) ≠ (↑u⁻¹ : F) := by
  have : Nontrivial Fˣ := (Finite.one_lt_card_iff_nontrivial (α := Fˣ)).mp (by rw [unitsCard]; decide)
  obtain ⟨u, hu⟩ := exists_ne (1 : Fˣ)
  refine ⟨u, fun he => hu (Units.ext (sqOne ?_))⟩
  simpa only [pow_two, ← he] using u.mul_inv

private noncomputable def swap : S :=
  ⟨!![0, 1; 1, 0], by simpa [Matrix.det_fin_two] using negOne⟩

private theorem noncommutative : ¬ IsMulCommutative S := by
  intro h
  obtain ⟨u, hu⟩ := existsUnit
  apply hu
  have he := congrArg (fun g : S => g.val 0 1) (isMulCommutative_iff.mp h (diag u) swap)
  change (diagonal ![(u : F), (↑u⁻¹ : F)] * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F)) 0 1 =
    ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F) * diagonal ![(u : F), (↑u⁻¹ : F)]) 0 1 at he
  simpa [diagonal_mul, mul_diagonal] using he

private theorem normalizerUpper :
    Nat.card (normalizer (diagonalSylow : Set S)) ≤ 14 := by
  classical
  let N := normalizer (diagonalSylow : Set S)
  let f : Fˣ × Bool → S := fun (u, b) => if b then diag u * swap else diag u
  obtain ⟨u, hu⟩ := existsUnit
  have hmem : ∀ g : N, g.val ∈ Set.range f := by
    intro ⟨g, hg⟩
    have huP : diag u ∈ (diagonalSylow : Set S) := ⟨u, rfl⟩
    obtain ⟨v, hv⟩ : g * diag u * g⁻¹ ∈ diag.range :=
      (mem_normalizer_iff.mp hg _).mp huP
    have hmat : g.val * (diag u).val = (diag v).val * g.val := by
      have hm : g * diag u = diag v * g := by
        rw [hv, inv_mul_cancel_right]
      exact congrArg Subtype.val hm
    change g.val * diagonal ![(u : F), (↑u⁻¹ : F)] =
      diagonal ![(v : F), (↑v⁻¹ : F)] * g.val at hmat
    have h00 : g.val 0 0 * (u : F) = (v : F) * g.val 0 0 := by
      simpa [mul_diagonal, diagonal_mul] using congrFun (congrFun hmat 0) 0
    have h01 : g.val 0 1 * (↑u⁻¹ : F) = (v : F) * g.val 0 1 := by
      simpa [mul_diagonal, diagonal_mul] using congrFun (congrFun hmat 0) 1
    have h10 : g.val 1 0 * (u : F) = (↑v⁻¹ : F) * g.val 1 0 := by
      simpa [mul_diagonal, diagonal_mul] using congrFun (congrFun hmat 1) 0
    have h11 : g.val 1 1 * (↑u⁻¹ : F) = (↑v⁻¹ : F) * g.val 1 1 := by
      simpa [mul_diagonal, diagonal_mul] using congrFun (congrFun hmat 1) 1
    have hd := g.property
    rw [Matrix.det_fin_two] at hd
    by_cases h0 : g.val 0 0 = 0
    · have h10ne : g.val 1 0 ≠ 0 := by
        intro h
        simp [h0, h] at hd
      have hvu : (↑v⁻¹ : F) = (u : F) :=
        mul_left_cancel₀ h10ne (h10.trans (mul_comm _ _)).symm
      have h1 : g.val 1 1 = 0 := by
        by_contra hh
        have := mul_left_cancel₀ hh (h11.trans (mul_comm _ _))
        exact hu (hvu.symm.trans this.symm)
      have hp : g.val 0 1 * g.val 1 0 = 1 := by
        rw [h0, zero_mul, zero_sub] at hd
        calc
          _ = -1 := by simpa only [neg_neg] using congrArg Neg.neg hd
          _ = 1 := negOne
      let w : Fˣ := ⟨g.val 0 1, g.val 1 0, hp, by rwa [mul_comm]⟩
      refine ⟨(w, true), Subtype.ext ?_⟩
      change (diag w).val * swap.val = g.val
      change diagonal ![(w : F), (↑w⁻¹ : F)] * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F) = g.val
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagonal_mul, w, h0, h1]
    · have hvu : (v : F) = (u : F) :=
        mul_left_cancel₀ h0 (h00.trans (mul_comm _ _)).symm
      have hvu' : (↑v⁻¹ : F) = (↑u⁻¹ : F) := by
        exact congrArg (fun x : Fˣ => (↑x⁻¹ : F)) (Units.ext hvu)
      have h1 : g.val 0 1 = 0 := by
        by_contra hh
        have := mul_left_cancel₀ hh (h01.trans (mul_comm _ _))
        exact hu (hvu.symm.trans this.symm)
      have h2 : g.val 1 0 = 0 := by
        by_contra hh
        have := mul_left_cancel₀ hh (h10.trans (mul_comm _ _))
        exact hu (this.trans hvu')
      have hp : g.val 0 0 * g.val 1 1 = 1 := by simpa [h1] using hd
      let w : Fˣ := ⟨g.val 0 0, g.val 1 1, hp, by rwa [mul_comm]⟩
      refine ⟨(w, false), Subtype.ext ?_⟩
      change diagonal ![(w : F), (↑w⁻¹ : F)] = g.val
      ext i j
      fin_cases i <;> fin_cases j <;> simp [w, h1, h2]
  let embed : N → Set.range f := fun g => ⟨g.val, hmem g⟩
  have hi : Function.Injective embed := fun a b h => Subtype.ext (congrArg (fun x : Set.range f => x.val) h)
  exact (Nat.card_le_card_of_injective embed hi).trans
    ((Finite.card_range_le f).trans (by rw [Nat.card_prod, unitsCard, Nat.card_eq_fintype_card, Fintype.card_bool]))

end OMA.P_mo_308678_c3

open OMA.P_mo_308678_c3 Subgroup in
theorem OMA.solution : type_of% @OMA.S_mo_308678_c3.main := by
  refine ⟨lowerBound, inferInstance, simple, noncommutative, diagonalSylow, diagonalSylow_card, ?_⟩
  let : IsSimpleGroup S := simple
  have : IsCyclic diagonalSylow := isCyclic_of_prime_card diagonalSylow_card
  have hlo := lowerBound S noncommutative 7 diagonalSylow
    (by rw [diagonalSylow_card]; decide) inferInstance
  have he : Nat.card (normalizer (diagonalSylow : Set S)) = 14 := by
    have hhi := normalizerUpper
    rw [diagonalSylow_card] at hlo
    omega
  refine ⟨he, ?_⟩
  rintro ⟨f, hf⟩
  have hd := card_dvd_of_injective f hf
  have hs : Nat.card (OMA.S_mo_308678_c3.SquareSemidirect 7) = 21 := by
    rw [SemidirectProduct.card]
    change Nat.card (ZMod 7) * Nat.card (OMA.S_mo_308678_c3.squareUnits 7) = 21
    rw [OMA.S_mo_308678_c3.squareUnits, IsCyclic.card_powMonoidHom_range,
      Nat.card_units, Nat.card_zmod]
    decide
  rw [he, hs] at hd
  exact (by decide : ¬ 21 ∣ 14) hd
