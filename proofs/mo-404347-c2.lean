import OMAStatements.S_mo_404347_c2

open Polynomial IsLocalRing
open scoped nonZeroDivisors
open OMA.S_mo_404347_c2

private theorem traceImage {A B : Type} [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B]
    (q : ℕ) (p t : A) (hq : 2 ≤ q) (hp : p ∣ (q : A))
    (hu : IsUnit ((q : A) - 1))
    (h : IsAdjoinRootMonic B (X ^ q + (C p * X - C t))) :
    ∀ y : A, (∃ x : B, Algebra.trace A B x = y) ↔ p ∣ y := by
  classical
  have hd : (X ^ q + (C p * X - C t)).natDegree = q := by
    have hl : (C p * X - C t).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp)
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact hl.trans_lt hq
  have hr : h.root ^ q = t • (1 : B) - p • h.root := by
    have hh := h.aeval_root_self
    simp only [map_add, map_sub, map_pow, aeval_X, aeval_C, map_mul] at hh
    simp only [Algebra.smul_def, mul_one]
    linear_combination hh
  have entry (k : ℕ) (hk : k < q) (i : Fin _) (hk0 : 0 < k) :
      h.basis.repr (h.root ^ k * h.basis i) i =
        if k + 1 = q ∧ i.val ≠ 0 then -p else 0 := by
    have hi : i.val < q := by simpa only [hd] using i.isLt
    have coeff (m : ℕ) (hm : m < q) :
        h.basis.repr (h.root ^ m) i = if i.val = m then 1 else 0 := by
      rw [← h.coeff_apply_coe, h.coeff_root_pow (by rwa [hd])]
      by_cases e : i.val = m
      · subst m; simp
      · simp [Pi.single_eq_of_ne e, e]
    rw [h.basis_apply, ← pow_add]
    by_cases e : k + i.val < q
    · rw [coeff _ e, if_neg (by omega), if_neg (by omega)]
    · let m := k + i.val - q
      have hm : m + 1 < q := by dsimp [m]; omega
      have hm' : k + i.val = q + m := by dsimp [m]; omega
      have hred : h.root ^ (k + i.val) = t • h.root ^ m - p • h.root ^ (m + 1) := by
        rw [hm', pow_add, hr, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, pow_succ']
      rw [hred, map_sub, map_smul, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, coeff _ (by omega), coeff _ hm, if_neg (by dsimp [m]; omega)]
      by_cases e' : i.val = m + 1
      · rw [if_pos e', if_pos (by dsimp [m] at e'; omega)]
        simp
      · rw [if_neg e', if_neg (by dsimp [m] at e'; omega)]
        simp
  have tr (k : ℕ) (hk : k < q) (hk0 : 0 < k) :
      Algebra.trace A B (h.root ^ k) = if k + 1 = q then -((q : A) - 1) * p else 0 := by
    rw [Algebra.trace_eq_matrix_trace h.basis, Matrix.trace]
    simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, entry k hk _ hk0]
    split_ifs with e
    · let z : Fin (X ^ q + (C p * X - C t)).natDegree := ⟨0, by rw [hd]; omega⟩
      have hz (i : Fin _) : i.val ≠ 0 ↔ i ≠ z := by
        change i.val ≠ z.val ↔ i ≠ z
        exact (@Fin.ext_iff _ i z).not.symm
      simp [e, hz, Finset.sum_ite, Finset.filter_ne', hd, Nat.cast_sub (by omega : 1 ≤ q)]
      ring
    · simp [e]
  have tr0 : Algebra.trace A B (1 : B) = (q : A) := by
    simpa [hd] using Algebra.trace_algebraMap_of_basis h.basis (1 : A)
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    rw [← h.basis.sum_repr x, map_sum]
    apply Finset.dvd_sum
    intro i _
    rw [map_smul, smul_eq_mul, h.basis_apply]
    apply dvd_mul_of_dvd_right
    have hi : i.val < q := by simpa only [hd] using i.isLt
    by_cases e : i.val = 0
    · simpa [e, tr0] using hp
    · rw [tr _ hi (by omega)]
      split_ifs
      · exact dvd_mul_left _ _
      · exact dvd_zero _
  · rintro ⟨v, rfl⟩
    let u := hu.unit
    refine ⟨(-(↑u⁻¹ : A) * v) • h.root ^ (q-1), ?_⟩
    rw [map_smul, smul_eq_mul, tr _ (by omega) (by omega), if_pos (by omega)]
    have he := u.inv_mul
    change (↑u⁻¹ : A) * ↑u = 1 at he
    change (↑u⁻¹ : A) * ((q : A) - 1) = 1 at he
    linear_combination (p * v) * he

private theorem extendChain {F : ℕ → Type} (f : ∀ n, F (n+1) → F n)
    (hs : ∀ n, Function.Surjective (f n)) (n : ℕ) (x : F n) :
    ∃ a : ∀ i, F i, (∀ i, f i (a (i+1)) = a i) ∧ a n = x := by
  classical
  choose g hg using hs
  induction n with
  | zero =>
    let a : ∀ i, F i := fun i => Nat.rec x (fun j y => g j y) i
    exact ⟨a, fun i => hg i (a i), rfl⟩
  | succ n ih =>
    obtain ⟨b, hb, hbx⟩ := ih (f n x)
    let a : ∀ i, F i := fun i => Nat.rec (b 0)
      (fun j y => if h : j = n then h.symm ▸ x else if j < n then b (j+1) else g j y) i
    have hstep (j : ℕ) : a (j+1) =
        if h : j = n then h.symm ▸ x else if j < n then b (j+1) else g j (a j) := rfl
    have hl (j : ℕ) (hj : j ≤ n) : a j = b j := by
      cases j with
      | zero => rfl
      | succ j => rw [hstep, dif_neg (by omega), if_pos (by omega)]
    refine ⟨a, ?_, by rw [hstep, dif_pos rfl]⟩
    intro i
    rcases lt_trichotomy i n with hi | rfl | hi
    · rw [hl i hi.le, hl (i+1) (by omega), hb]
    · rw [hstep, dif_pos rfl, hl _ le_rfl, hbx]
    · rw [hstep, dif_neg (by omega), if_neg (by omega), hg]

theorem OMA.solution : type_of% @OMA.S_mo_404347_c2.main := by
  classical
  intro R _ _ _ _ _ _ _ q π t hq hπ hπmap ht H
  have h2 : 2 ≤ q := by rw [hq]; exact Fintype.one_lt_card
  have hres : residue (R 0) (q : R 0) = 0 := by
    rw [map_natCast, hq]
    exact FiniteField.cast_card_eq_zero _
  have hp0 : π 0 ∣ (q : R 0) := by
    simpa [ (IsDiscreteValuationRing.irreducible_iff_uniformizer (π 0)).mp hπ,
      Ideal.mem_span_singleton] using (residue_eq_zero_iff _).mp hres
  have hp : ∀ n, π n ∣ (q : R n) := by
    intro n
    induction n with
    | zero => exact hp0
    | succ n ih => simpa [hπmap] using map_dvd (algebraMap (R n) (R (n+1))) ih
  have hu : ∀ n, IsUnit ((q : R n) - 1) := by
    intro n
    induction n with
    | zero =>
      apply (residue_ne_zero_iff_isUnit _).mp
      rw [map_sub, hres, map_one]
      simp
    | succ n ih => simpa using ih.map (algebraMap (R n) (R (n+1)))
  have hnz : ∀ n, π n ≠ 0 := by
    intro n
    induction n with
    | zero => exact hπ.ne_zero
    | succ n ih =>
      rw [← hπmap]
      simpa using (FaithfulSMul.algebraMap_injective (R n) (R (n+1))).ne ih
  have fin (n : ℕ) : Module.Finite (R n) (R (n+1)) := (H n).choose.finite
  have nonunit : ∀ n, ¬IsUnit (π n) := by
    intro n
    induction n with
    | zero => exact hπ.not_isUnit
    | succ n ih =>
      letI := fin n
      rwa [← hπmap, isUnit_map_iff]
  have T : ∀ n, 0 < n → ∀ y : R n,
      (∃ x : R (n+1), Algebra.trace (R n) (R (n+1)) x = y) ↔ π n ∣ y := by
    intro n hn y
    obtain ⟨h, _⟩ := H n
    simp only [stepPoly, if_neg (Nat.ne_of_gt hn)] at h
    exact traceImage q _ _ h2 (hp n) (hu n) h y
  have bridge : ∀ n (x : R (n+1)),
      fieldTrace (R n) (R (n+1)) (algebraMap _ _ x) =
        algebraMap (R n) (FractionRing (R n)) (Algebra.trace (R n) (R (n+1)) x) := by
    intro n x
    letI := fin n
    letI := Module.Free.of_basis (H n).choose.basis
    letI := FractionRing.liftAlgebra (R n) (FractionRing (R (n+1)))
    unfold fieldTrace
    exact Algebra.trace_localization (R n) (R n)⁰ x
  have surj : ∀ n, Function.Surjective (fieldTrace (R n) (R (n+1))) := by
    intro n
    have nz : ∃ x : R (n+1), Algebra.trace (R n) (R (n+1)) x ≠ 0 := by
      cases n with
      | zero =>
        obtain ⟨h, _⟩ := H 0
        simp only [stepPoly, if_pos (show (0 : ℕ) = 0 from rfl), if_true] at h
        refine ⟨1, ?_⟩
        have he := Algebra.trace_algebraMap_of_basis h.basis (1 : R 0)
        simp only [map_one, Fintype.card_fin, natDegree_X_pow_add_C, nsmul_eq_mul,
          mul_one] at he
        rw [he, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        exact (hu 0).ne_zero
      | succ n =>
        obtain ⟨x, hx⟩ := (T (n+1) (by omega) (π (n+1))).mpr (dvd_refl _)
        exact ⟨x, hx ▸ hnz (n+1)⟩
    obtain ⟨x, hx⟩ := nz
    have hn : fieldTrace (R n) (R (n+1)) (algebraMap _ _ x) ≠ 0 := by
      rw [bridge]
      exact (map_ne_zero_iff _ (IsFractionRing.injective (R n) _)).mpr hx
    letI := FractionRing.liftAlgebra (R n) (FractionRing (R (n+1)))
    intro y
    refine ⟨(y / fieldTrace (R n) (R (n+1)) (algebraMap _ _ x)) •
      algebraMap (R (n+1)) (FractionRing (R (n+1))) x, ?_⟩
    unfold fieldTrace at *
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]
  have vanishes (x : ∀ n, R n)
      (hx : ∀ n, Algebra.trace (R n) (R (n+1)) (x (n+1)) = x n) : ∀ n, x n = 0 := by
    have D (k : ℕ) : ∀ n, 0 < n → π n ^ k ∣ x n := by
      induction k with
      | zero => simp
      | succ k ih =>
        intro n hn
        obtain ⟨y, hy⟩ := ih (n+1) (by omega)
        have he : x n = π n ^ k * Algebra.trace (R n) (R (n+1)) y := by
          rw [← hx n, hy, ← hπmap, ← map_pow, ← Algebra.smul_def, map_smul, smul_eq_mul]
        obtain ⟨z, hz⟩ := (T n hn _).mp ⟨y, rfl⟩
        exact ⟨z, by rw [he, hz, pow_succ, mul_assoc]⟩
    have hz (n : ℕ) (hn : 0 < n) : x n = 0 := by
      have ht : (Ideal.span {π n} : Ideal (R n)) ≠ ⊤ :=
        Ideal.span_singleton_ne_top (nonunit n)
      have hmem : x n ∈ ⨅ k : ℕ, (Ideal.span {π n} : Ideal (R n)) ^ k :=
        (Submodule.mem_iInf _).mpr fun k => by
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
          exact D k n hn
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ ht] at hmem
      exact (Submodule.mem_bot (R := R n)).mp hmem
    intro n
    cases n with
    | zero => rw [← hx 0, hz 1 (by omega), map_zero]
    | succ n => exact hz _ (by omega)
  have integral (n : ℕ) (α : FractionRing (R n)) : IntegralEntry R n α ↔ α = 0 := by
    constructor
    · rintro ⟨a, ha, rfl, hi⟩
      choose x hx using hi
      have hh (i : ℕ) : Algebra.trace (R i) (R (i+1)) (x (i+1)) = x i := by
        apply IsFractionRing.injective (R i) (FractionRing (R i))
        rw [← bridge, hx, hx]
        exact ha i
      rw [← hx, vanishes x hh, map_zero]
    · rintro rfl
      exact ⟨fun _ => 0, fun i => map_zero _, rfl, fun _ => ⟨0, map_zero _⟩⟩
  refine ⟨T, fun n α => ⟨extendChain _ surj n α, integral n α, ?_⟩⟩
  constructor
  · rintro ⟨k, hk⟩
    exact (mul_eq_zero.mp ((integral _ _).mp hk)).resolve_left
      (pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective (R n) (FractionRing (R n)))).mpr (hnz n)))
  · rintro rfl
    exact ⟨0, (integral _ _).mpr (mul_zero _)⟩
