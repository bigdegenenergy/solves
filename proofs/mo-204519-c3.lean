import OMAStatements.S_mo_204519_c3

/-!
Proof of `OMA.S_mo_204519_c3.main`.

The shortened Plotkin lemmas (`chars`, `prodChar`, `cluster`, `energy`, `peak`,
`extractCoeff`, and the Plotkin part of `main`) are reused from `mo-204519-c2`.
The remaining parts prove:
1. Exact characterization for `s' ≤ n` via injectivity/surjectivity of the
   evaluation map `γ ↦ (x ↦ dot x γ)` and complementation `f ↦ !f`.
2. The `2k`-th moment lower bound via orthogonality of Walsh characters and a
   recursive count of paired `2k`-tuples, together with its closed-form
   consequence `s' * n ≤ 160 * log (2 * s' / n) * (walsh f γ)^2`.
3. The matching existential upper bound via a polynomial coefficient domination
   argument for the hypergeometric moment generating function and averaging
   over all `s`-element subsets of `Cube n`.
-/

namespace OMA.P_mo_204519_c3

open Finset OMA.S_mo_204519_c3

/-! Basic properties of `Cube`, `dot`, `sign`, `walsh`, and complementation -/

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

private theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube, ZMod.card, Fintype.card_fin]

private theorem chars (a b : ZMod 2) :
    sign (a - b) = sign a * sign b := by
  revert a b
  decide

private theorem sign_add (a b : ZMod 2) :
    sign (a + b) = sign a * sign b := by
  revert a b
  decide

private theorem sign_abs (a : ZMod 2) : |sign a| = 1 := by
  revert a
  decide

private theorem dot_add_right {n : ℕ} (x a b : Cube n) :
    dot x (a + b) = dot x a + dot x b := by
  simp [dot, mul_add, sum_add_distrib]

private theorem dot_add_left {n : ℕ} (x y γ : Cube n) :
    dot (x + y) γ = dot x γ + dot y γ := by
  simp [dot, add_mul, sum_add_distrib]

private theorem dot_sub_right {n : ℕ} (x a b : Cube n) :
    dot x (a - b) = dot x a - dot x b := by
  simp [dot, mul_sub, sum_sub_distrib]

private theorem dot_zero_left {n : ℕ} (γ : Cube n) : dot 0 γ = 0 := by
  simp [dot]

private theorem dot_zero_right {n : ℕ} (x : Cube n) : dot x 0 = 0 := by
  simp [dot]

private theorem dot_comm {n : ℕ} (x γ : Cube n) : dot x γ = dot γ x := by
  simp [dot, mul_comm]

private theorem prodChar {n : ℕ} (x a b : Cube n) :
    sign (dot x (a - b)) = sign (dot x a) * sign (dot x b) := by
  rw [dot_sub_right, chars]

private theorem exists_dot_eq_one {n : ℕ} {v : Cube n} (hv : v ≠ 0) :
    ∃ e : Cube n, dot v e = 1 := by
  have hne : ∃ i : Fin n, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i, hi⟩ := hne
  have hvi : v i = 1 := by
    rcases zmod2_eq_zero_or_one (v i) with h | h
    · exact absurd h hi
    · exact h
  refine ⟨Pi.single i 1, ?_⟩
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp [hvi]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro h
    exact absurd (Finset.mem_univ i) h

private theorem sum_sign_dot {n : ℕ} (v : Cube n) :
    ∑ γ : Cube n, sign (dot v γ) = if v = 0 then (2 : ℤ) ^ n else 0 := by
  split_ifs with hv
  · subst hv
    simp [dot_zero_left, sign]
  · obtain ⟨e, he⟩ := exists_dot_eq_one hv
    have hshift :
        ∑ γ : Cube n, sign (dot v γ) = ∑ γ : Cube n, sign (dot v (γ + e)) := by
      exact (Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ => rfl).symm
    have hneg :
        ∑ γ : Cube n, sign (dot v (γ + e)) = - ∑ γ : Cube n, sign (dot v γ) := by
      calc
        ∑ γ : Cube n, sign (dot v (γ + e))
            = ∑ γ : Cube n, sign (dot v γ) * sign (dot v e) := by
              refine Finset.sum_congr rfl fun γ _ => ?_
              rw [dot_add_right, sign_add]
        _ = ∑ γ : Cube n, -(sign (dot v γ)) := by
              refine Finset.sum_congr rfl fun γ _ => ?_
              rw [he]
              simp [sign]
        _ = - ∑ γ : Cube n, sign (dot v γ) := by rw [Finset.sum_neg_distrib]
    linarith

private theorem sum_sign_dot_left {n : ℕ} (γ : Cube n) :
    ∑ x : Cube n, sign (dot x γ) = if γ = 0 then (2 : ℤ) ^ n else 0 := by
  calc
    ∑ x : Cube n, sign (dot x γ) = ∑ x : Cube n, sign (dot γ x) :=
      Finset.sum_congr rfl fun x _ => by rw [dot_comm]
    _ = if γ = 0 then (2 : ℤ) ^ n else 0 := sum_sign_dot γ

private def fnot {n : ℕ} (f : Cube n → Bool) : Cube n → Bool := fun x => !f x

private theorem support_fnot {n : ℕ} (f : Cube n → Bool) :
    support (fnot f) = Finset.univ \ support f := by
  ext x
  simp [support, fnot]

private theorem card_support_fnot {n : ℕ} (f : Cube n → Bool) :
    (support (fnot f)).card = 2 ^ n - (support f).card := by
  rw [support_fnot, Finset.card_sdiff]
  simp

private theorem walsh_add_walsh_fnot {n : ℕ} (f : Cube n → Bool) (γ : Cube n) :
    walsh f γ + walsh (fnot f) γ = ∑ x : Cube n, sign (dot x γ) := by
  unfold walsh
  rw [support_fnot, add_comm, Finset.sum_sdiff (Finset.subset_univ _)]

private theorem walsh_fnot {n : ℕ} (f : Cube n → Bool) {γ : Cube n} (hγ : γ ≠ 0) :
    walsh (fnot f) γ = -walsh f γ := by
  have h := walsh_add_walsh_fnot f γ
  rw [sum_sign_dot_left, if_neg hγ] at h
  linarith

private theorem abs_walsh_le_card {n : ℕ} (f : Cube n → Bool) (γ : Cube n) :
    |walsh f γ| ≤ ((support f).card : ℤ) := by
  unfold walsh
  calc
    |∑ x ∈ support f, sign (dot x γ)|
        ≤ ∑ x ∈ support f, |sign (dot x γ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _x ∈ support f, (1 : ℤ) := Finset.sum_congr rfl fun x _ => sign_abs _
    _ = ((support f).card : ℤ) := by simp

private theorem abs_walsh_le_min {n : ℕ} (f : Cube n → Bool) {γ : Cube n} (hγ : γ ≠ 0) :
    |walsh f γ| ≤ ((min (support f).card (2 ^ n - (support f).card) : ℕ) : ℤ) := by
  rw [Nat.cast_min]
  apply le_min
  · exact abs_walsh_le_card f γ
  · have h := abs_walsh_le_card (fnot f) γ
    rw [walsh_fnot f hγ, abs_neg, card_support_fnot] at h
    exact h

/-! Part 1: Exact small-support regime (`s' ≤ n`) -/

private theorem exists_walsh_eq_card {n : ℕ} (hn : 0 < n) (f : Cube n → Bool)
    (hs : (support f).card ≤ n) :
    ∃ γ : Cube n, γ ≠ 0 ∧ |walsh f γ| = ((support f).card : ℤ) := by
  let S := support f
  let L : Cube n → (↥S → ZMod 2) := fun γ x => dot x.val γ
  by_cases hinj : Function.Injective L
  · have hle : Fintype.card (Cube n) ≤ Fintype.card (↥S → ZMod 2) :=
      Fintype.card_le_of_injective L hinj
    simp only [Cube, Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_fin] at hle
    have hns : n ≤ S.card := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
    have hsn : S.card = n := le_antisymm hs hns
    have hcard_eq : Fintype.card (Cube n) = Fintype.card (↥S → ZMod 2) := by
      simp [Cube, ZMod.card, hsn]
    have hsurj : Function.Surjective L :=
      ((Fintype.bijective_iff_injective_and_card L).mpr ⟨hinj, hcard_eq⟩).2
    obtain ⟨γ, hγ⟩ := hsurj (fun _ => 1)
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hne
    have hγ0 : γ ≠ 0 := by
      intro h0
      have h1 := congrFun hγ ⟨x₀, hx₀⟩
      simp [L, h0, dot_zero_right] at h1
    refine ⟨γ, hγ0, ?_⟩
    have hval : walsh f γ = -(S.card : ℤ) := by
      unfold walsh
      calc
        ∑ x ∈ S, sign (dot x γ)
            = ∑ _x ∈ S, (-1 : ℤ) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hx1 : dot x γ = 1 := congrFun hγ ⟨x, hx⟩
              rw [hx1]
              decide
        _ = -(S.card : ℤ) := by simp
    rw [hval, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  · rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    refine ⟨a - b, sub_ne_zero.mpr hne, ?_⟩
    have hval : walsh f (a - b) = (S.card : ℤ) := by
      unfold walsh
      calc
        ∑ x ∈ S, sign (dot x (a - b))
            = ∑ _x ∈ S, (1 : ℤ) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hx0 : dot x a = dot x b := congrFun hab ⟨x, hx⟩
              rw [dot_sub_right, hx0, sub_self]
              decide
        _ = (S.card : ℤ) := by simp
    rw [hval, abs_of_nonneg (Nat.cast_nonneg _)]

private theorem part1 (n : ℕ) (f : Cube n → Bool) (hn : 0 < n) :
    let s' := min (support f).card (2 ^ n - (support f).card)
    (∀ γ : Cube n, γ ≠ 0 → |walsh f γ| ≤ (s' : ℤ)) ∧
    (s' ≤ n → ∃ γ : Cube n, γ ≠ 0 ∧ |walsh f γ| = (s' : ℤ)) := by
  dsimp only
  refine ⟨fun γ hγ => abs_walsh_le_min f hγ, fun hs' => ?_⟩
  rcases le_total (support f).card (2 ^ n - (support f).card) with h | h
  · rw [min_eq_left h] at hs' ⊢
    exact exists_walsh_eq_card hn f hs'
  · rw [min_eq_right h] at hs' ⊢
    have hcard : (support (fnot f)).card = 2 ^ n - (support f).card := card_support_fnot f
    rw [← hcard] at hs' ⊢
    obtain ⟨γ, hγ, heq⟩ := exists_walsh_eq_card hn (fnot f) hs'
    refine ⟨γ, hγ, ?_⟩
    rwa [walsh_fnot f hγ, abs_neg] at heq

/-! Part 2: Shortened Plotkin lower bound (reused from `mo-204519-c2`) -/

private theorem cluster {n k : ℕ} (R : Finset (Cube n)) (h : R.card + k ≤ n) :
    ∃ A : Finset (Cube n), A.card = 2 ^ k ∧
      ∀ x ∈ R, ∀ a ∈ A, ∀ b ∈ A, dot x a = dot x b := by
  classical
  let p : Cube n → (↥R → ZMod 2) := fun a x => dot x.val a
  have hc : Fintype.card (↥R → ZMod 2) * 2 ^ k ≤ Fintype.card (Cube n) := by
    simp only [Cube, Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) h
  obtain ⟨y, hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card p hc
  obtain ⟨A, hA, hsize⟩ := exists_subset_card_eq hy
  refine ⟨A, hsize, ?_⟩
  intro x hx a ha b hb
  exact congrFun (((mem_filter.mp (hA ha)).2).trans
    (mem_filter.mp (hA hb)).2.symm) ⟨x, hx⟩

private theorem energy {n : ℕ} (f : Cube n → Bool) (A R : Finset (Cube n))
    (hr : R ⊆ support f)
    (he : ∀ x ∈ R, ∀ a ∈ A, ∀ b ∈ A, dot x a = dot x b) :
    (A.card : ℤ) * (A.card * (R.card : ℤ)) ≤
      ∑ a ∈ A, ∑ b ∈ A, walsh f (a - b) := by
  let E := fun x => ∑ a ∈ A, ∑ b ∈ A, sign (dot x (a - b))
  have hp (x : Cube n) : 0 ≤ E x := by
    unfold E
    simp only [prodChar, ← mul_sum, ← sum_mul]
    exact mul_self_nonneg _
  have eq : (∑ a ∈ A, ∑ b ∈ A, walsh f (a - b)) = ∑ x ∈ support f, E x := by
    unfold walsh E
    rw [sum_comm (s := support f)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [eq]
  calc
    _ = ∑ _x ∈ R, (A.card : ℤ) * A.card := by simp; ring
    _ = ∑ x ∈ R, E x := by
      refine sum_congr rfl fun x hx => ?_
      unfold E
      have hh : ∀ a ∈ A, ∀ b ∈ A, sign (dot x (a - b)) = 1 := by
        intro a ha b hb
        rw [prodChar, he x hx a ha b hb]
        unfold sign
        split <;> decide
      symm
      calc
        _ = ∑ _a ∈ A, ∑ _b ∈ A, (1 : ℤ) :=
          sum_congr rfl fun a ha => sum_congr rfl fun b hb => hh a ha b hb
        _ = _ := by simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hr fun x _ _ => hp x

private theorem peak {α : Type*} (A : Finset α) (ha : A.Nonempty) (g : α → ℤ) :
    ∃ a ∈ A, ∑ b ∈ A, g b ≤ (A.card : ℤ) * g a := by
  obtain ⟨a, ha', h⟩ := exists_max_image A g ha
  exact ⟨a, ha', (sum_le_sum h).trans_eq (by simp)⟩

private theorem extractCoeff {n : ℕ} (f : Cube n → Bool) (A : Finset (Cube n))
    (h : 1 < A.card) (r : ℤ)
    (he : (A.card : ℤ) * (A.card * r) ≤ ∑ a ∈ A, ∑ b ∈ A, walsh f (a - b)) :
    ∃ γ : Cube n, γ ≠ 0 ∧
      (A.card - 1 : ℤ) * walsh f γ ≥ A.card * r - (support f).card := by
  obtain ⟨a, ha, hrow⟩ := peak A (card_pos.mp (by omega))
    (fun a => ∑ b ∈ A, walsh f (a - b))
  have hp : 0 < (A.card : ℤ) := by omega
  have hs := le_of_mul_le_mul_left (he.trans hrow) hp
  have hc := card_erase_of_mem ha
  obtain ⟨b, hb, hmax⟩ := peak (A.erase a) (card_pos.mp (by omega))
    (fun b => walsh f (a - b))
  refine ⟨a - b, sub_ne_zero.mpr (mem_erase.mp hb).1.symm, ?_⟩
  have hz : walsh f (a - a) = (support f).card := by
    simp [walsh, dot, sign]
  have heq := sum_erase_add _ (fun b => walsh f (a - b)) ha
  rw [hz] at heq
  rw [hc, Nat.cast_sub (by omega), Nat.cast_one] at hmax
  linarith only [hs, heq, hmax]

private theorem part2 (n k : ℕ) (f : Cube n → Bool)
    (hk : 0 < k) (hkn : k ≤ n) :
    let s := (support f).card
    ∃ γ : Cube n, γ ≠ 0 ∧
      ((2 : ℤ) ^ k - 1) * walsh f γ ≥
        (2 : ℤ) ^ k * (min s (n - k) : ℕ) - (s : ℤ) ∧
      (2 * k ≤ n → 4 * s ≤ 2 ^ k * n →
        min (4 * (s : ℤ)) (n : ℤ) ≤ 4 * walsh f γ) := by
  dsimp only
  let s := (support f).card
  obtain ⟨R, hr, hsize⟩ := exists_subset_card_eq
    (show min s (n - k) ≤ (support f).card from min_le_left _ _)
  obtain ⟨A, ha, he⟩ := cluster (k := k) R (by omega)
  have hm : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide) hk.ne'
  obtain ⟨γ, hg, hγ⟩ := extractCoeff f A (by omega) _ (energy f A R hr he)
  rw [ha, hsize, Nat.cast_pow, Nat.cast_ofNat] at hγ
  change ((2 : ℤ) ^ k - 1) * walsh f γ ≥
    (2 : ℤ) ^ k * (min s (n - k) : ℕ) - (s : ℤ) at hγ
  refine ⟨γ, hg, hγ, ?_⟩
  intro hn ht
  have hm' : 1 < (2 : ℤ) ^ k := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hm')
  rcases le_total s (n - k) with h | h
  · rw [min_eq_left h] at hγ
    have hu := mul_le_mul_of_nonneg_left (min_le_left (4 * (s : ℤ)) (n : ℤ))
      (sub_nonneg.mpr hm'.le)
    linarith only [hu, hγ]
  · rw [min_eq_right h] at hγ
    have hu := mul_le_mul_of_nonneg_left (min_le_right (4 * (s : ℤ)) (n : ℤ))
      (sub_nonneg.mpr hm'.le)
    have hv : 4 * (s : ℤ) ≤ (2 : ℤ) ^ k * n := by
      exact_mod_cast ht
    have hw := mul_le_mul_of_nonneg_left
      (show (n : ℤ) ≤ 2 * ((n - k : ℕ) : ℤ) by omega) (show 0 ≤ (2 : ℤ) ^ k by positivity)
    linarith only [hu, hv, hw, hγ, Nat.cast_nonneg (α := ℤ) n]

/-! Part 3: `2k`-th moment lower bound -/

private theorem prod_sign_dot {n m : ℕ} (x : Fin m → Cube n) (γ : Cube n) :
    ∏ j : Fin m, sign (dot (x j) γ) = sign (dot (∑ j : Fin m, x j) γ) := by
  have h : ∀ (t : Finset (Fin m)),
      ∏ j ∈ t, sign (dot (x j) γ) = sign (dot (∑ j ∈ t, x j) γ) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp [dot_zero_left, sign]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, dot_add_left, sign_add]
  exact h Finset.univ

private theorem moment_eq {n m : ℕ} (f : Cube n → Bool) :
    ∑ γ : Cube n, (walsh f γ) ^ m =
      (2 : ℤ) ^ n *
        (((Fintype.piFinset (fun _ : Fin m => support f)).filter
          (fun x => ∑ j : Fin m, x j = 0)).card : ℤ) := by
  have hpow : ∀ γ : Cube n,
      (walsh f γ) ^ m =
        ∑ x ∈ Fintype.piFinset (fun _ : Fin m => support f),
          sign (dot (∑ j : Fin m, x j) γ) := by
    intro γ
    unfold walsh
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun x _ => prod_sign_dot x γ
  calc
    ∑ γ : Cube n, (walsh f γ) ^ m
        = ∑ γ : Cube n, ∑ x ∈ Fintype.piFinset (fun _ : Fin m => support f),
            sign (dot (∑ j : Fin m, x j) γ) :=
          Finset.sum_congr rfl fun γ _ => hpow γ
    _ = ∑ x ∈ Fintype.piFinset (fun _ : Fin m => support f),
          ∑ γ : Cube n, sign (dot (∑ j : Fin m, x j) γ) := Finset.sum_comm
    _ = ∑ x ∈ Fintype.piFinset (fun _ : Fin m => support f),
          if ∑ j : Fin m, x j = 0 then (2 : ℤ) ^ n else 0 :=
          Finset.sum_congr rfl fun x _ => sum_sign_dot _
    _ = (2 : ℤ) ^ n *
          (((Fintype.piFinset (fun _ : Fin m => support f)).filter
            (fun x => ∑ j : Fin m, x j = 0)).card : ℤ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]

private def pairedTuples {α : Type*} [DecidableEq α] (S : Finset α) (k : ℕ) :
    Finset (Fin (2 * k) → α) :=
  (Fintype.piFinset (fun _ : Fin (2 * k) => S)).filter fun x =>
    ∀ v ∈ S, (Finset.univ.filter fun j => x j = v).card = 0 ∨
             (Finset.univ.filter fun j => x j = v).card = 2

private theorem mem_pairedTuples {α : Type*} [DecidableEq α] {S : Finset α} {k : ℕ}
    {x : Fin (2 * k) → α} :
    x ∈ pairedTuples S k ↔
      x ∈ Fintype.piFinset (fun _ : Fin (2 * k) => S) ∧
      ∀ v ∈ S, (Finset.univ.filter fun j => x j = v).card = 0 ∨
               (Finset.univ.filter fun j => x j = v).card = 2 := by
  simp only [pairedTuples, mem_filter]

private theorem sum_eq_zero_of_mem_pairedTuples {n k : ℕ} {S : Finset (Cube n)}
    {x : Fin (2 * k) → Cube n} (hx : x ∈ pairedTuples S k) :
    ∑ j : Fin (2 * k), x j = 0 := by
  rw [mem_pairedTuples] at hx
  obtain ⟨hxS, hcard⟩ := hx
  rw [Fintype.mem_piFinset] at hxS
  have hfib : ∑ j : Fin (2 * k), x j =
      ∑ v ∈ S, ∑ j ∈ Finset.univ.filter (fun j => x j = v), x j := by
    rw [Finset.sum_fiberwise_of_maps_to (fun j _ => hxS j)]
  rw [hfib]
  refine Finset.sum_eq_zero fun v hv => ?_
  have hconst : ∑ j ∈ Finset.univ.filter (fun j => x j = v), x j =
      (Finset.univ.filter (fun j => x j = v)).card • v := by
    calc
      ∑ j ∈ Finset.univ.filter (fun j => x j = v), x j
          = ∑ _j ∈ Finset.univ.filter (fun j => x j = v), v :=
            Finset.sum_congr rfl fun j hj => (mem_filter.mp hj).2
      _ = (Finset.univ.filter (fun j => x j = v)).card • v := by simp
  rw [hconst]
  rcases hcard v hv with h0 | h2
  · rw [h0, zero_nsmul]
  · rw [h2, two_nsmul]
    ext i
    simp only [Pi.add_apply, Pi.zero_apply]
    exact zmod2_add_self (v i)

private def buildPair {α : Type*} {k : ℕ} (v : α) (p : Fin (2 * k + 1))
    (y : Fin (2 * k) → α) : Fin (2 * (k + 1)) → α :=
  Fin.cases v (Fin.succAboveCases p v y)

private theorem buildPair_zero {α : Type*} {k : ℕ} (v : α) (p : Fin (2 * k + 1))
    (y : Fin (2 * k) → α) :
    buildPair v p y 0 = v := by
  simp [buildPair]

private theorem buildPair_succ_self {α : Type*} {k : ℕ} (v : α) (p : Fin (2 * k + 1))
    (y : Fin (2 * k) → α) :
    buildPair v p y p.succ = v := by
  simp [buildPair]

private theorem buildPair_succ_succAbove {α : Type*} {k : ℕ} (v : α) (p : Fin (2 * k + 1))
    (y : Fin (2 * k) → α) (q : Fin (2 * k)) :
    buildPair v p y (p.succAbove q).succ = y q := by
  simp [buildPair]

private theorem card_pairedTuples {α : Type*} [DecidableEq α] (k : ℕ) :
    ∀ S : Finset α,
      (pairedTuples S k).card = ∏ i ∈ Finset.range k, (S.card - i) * (2 * i + 1) := by
  induction k with
  | zero =>
    intro S
    have hsub : pairedTuples S 0 = {Fin.elim0} := by
      ext x
      simp only [pairedTuples, mem_filter, Fintype.mem_piFinset, mem_singleton]
      constructor
      · intro _
        ext j
        exact Fin.elim0 j
      · intro hx
        subst hx
        refine ⟨fun j => Fin.elim0 j, fun v _ => Or.inl ?_⟩
        simp
    rw [hsub]
    simp
  | succ k ih =>
    intro S
    let D := S.sigma fun v =>
      (Finset.univ : Finset (Fin (2 * k + 1))).sigma fun _ => pairedTuples (S.erase v) k
    have hcardD : D.card = ∏ i ∈ Finset.range (k + 1), (S.card - i) * (2 * i + 1) := by
      have h1 : D.card =
          ∑ v ∈ S, ∑ _p : Fin (2 * k + 1), (pairedTuples (S.erase v) k).card := by
        simp [D, Finset.card_sigma]
      rw [h1]
      have h2 : ∀ v ∈ S,
          (pairedTuples (S.erase v) k).card =
            ∏ i ∈ Finset.range k, (S.card - 1 - i) * (2 * i + 1) := by
        intro v hv
        rw [ih, Finset.card_erase_of_mem hv]
      calc
        ∑ v ∈ S, ∑ _p : Fin (2 * k + 1), (pairedTuples (S.erase v) k).card
            = ∑ v ∈ S, ∑ _p : Fin (2 * k + 1),
                ∏ i ∈ Finset.range k, (S.card - 1 - i) * (2 * i + 1) :=
              Finset.sum_congr rfl fun v hv =>
                Finset.sum_congr rfl fun _ _ => h2 v hv
        _ = S.card * ((2 * k + 1) * ∏ i ∈ Finset.range k, (S.card - 1 - i) * (2 * i + 1)) := by
              simp
        _ = (S.card * ∏ i ∈ Finset.range k, (S.card - (i + 1))) *
              ((2 * k + 1) * ∏ i ∈ Finset.range k, (2 * i + 1)) := by
              simp only [Finset.prod_mul_distrib, Nat.sub_sub, add_comm 1]
              ring
        _ = (∏ i ∈ Finset.range (k + 1), (S.card - i)) *
              (∏ i ∈ Finset.range (k + 1), (2 * i + 1)) := by
              rw [Finset.prod_range_succ' (fun i => S.card - i) k, Nat.sub_zero,
                Finset.prod_range_succ (fun i => 2 * i + 1) k]
              ring
        _ = ∏ i ∈ Finset.range (k + 1), (S.card - i) * (2 * i + 1) := by
              rw [Finset.prod_mul_distrib]
    rw [← hcardD]
    symm
    refine Finset.card_bij
      (fun d _ => buildPair d.1 d.2.1 d.2.2) ?_ ?_ ?_
    · -- maps into `pairedTuples S (k + 1)`
      intro ⟨v, p, y⟩ hd
      simp only [D, mem_sigma, mem_univ, true_and] at hd
      obtain ⟨hvS, hy⟩ := hd
      rw [pairedTuples, mem_filter] at hy
      obtain ⟨hyS, hycard⟩ := hy
      rw [Fintype.mem_piFinset] at hyS
      rw [pairedTuples, mem_filter]
      refine ⟨Fintype.mem_piFinset.mpr fun j => ?_, fun w hw => ?_⟩
      · refine Fin.cases ?_ ?_ j
        · rw [buildPair_zero]; exact hvS
        · intro j'
          refine Fin.succAboveCases p ?_ ?_ j'
          · rw [buildPair_succ_self]; exact hvS
          · intro q
            rw [buildPair_succ_succAbove]
            exact Finset.mem_of_mem_erase (hyS q)
      · by_cases hwv : w = v
        · subst hwv
          right
          have hfib : (Finset.univ.filter fun j => buildPair w p y j = w) = {0, p.succ} := by
            ext j
            simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
            refine Fin.cases ?_ ?_ j
            · simp [buildPair_zero]
            · intro j'
              refine Fin.succAboveCases p ?_ ?_ j'
              · simp [buildPair_succ_self]
              · intro q
                rw [buildPair_succ_succAbove]
                have hne : y q ≠ w := (Finset.mem_erase.mp (hyS q)).1
                have hne0 : (p.succAbove q).succ ≠ 0 := Fin.succ_ne_zero _
                have hnep : (p.succAbove q).succ ≠ p.succ := by
                  intro h
                  exact Fin.succAbove_ne p q (Fin.succ_injective _ h)
                simp [hne, hne0, hnep]
          rw [hfib, Finset.card_pair (Fin.succ_ne_zero p).symm]
        · have hw' : w ∈ S.erase v := Finset.mem_erase.mpr ⟨hwv, hw⟩
          have hcard_eq :
              (Finset.univ.filter fun j => buildPair v p y j = w).card =
                (Finset.univ.filter fun q => y q = w).card := by
            symm
            refine Finset.card_bij (fun q _ => (p.succAbove q).succ) ?_ ?_ ?_
            · intro q hq
              simp only [mem_filter, mem_univ, true_and] at hq ⊢
              rw [buildPair_succ_succAbove, hq]
            · intro q₁ _ q₂ _ h
              exact p.succAbove_right_injective (Fin.succ_injective _ h)
            · intro j hj
              simp only [mem_filter, mem_univ, true_and] at hj
              refine Fin.cases ?_ ?_ j hj
              · intro h0
                rw [buildPair_zero] at h0
                exact absurd h0.symm hwv
              · intro j' hj'
                refine Fin.succAboveCases p ?_ ?_ j' hj'
                · intro hp
                  rw [buildPair_succ_self] at hp
                  exact absurd hp.symm hwv
                · intro q hq
                  rw [buildPair_succ_succAbove] at hq
                  exact ⟨q, mem_filter.mpr ⟨mem_univ _, hq⟩, rfl⟩
          rw [hcard_eq]
          exact hycard w hw'
    · -- injective
      intro ⟨v₁, p₁, y₁⟩ hd₁ ⟨v₂, p₂, y₂⟩ hd₂ heq
      simp only [D, mem_sigma, mem_univ, true_and] at hd₁ hd₂
      have hv : v₁ = v₂ := by
        have h0 := congrFun heq 0
        simpa [buildPair_zero] using h0
      subst hv
      have hp : p₁ = p₂ := by
        by_contra hne
        obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne
        have h1 := congrFun heq p₁.succ
        rw [buildPair_succ_self, ← hq, buildPair_succ_succAbove] at h1
        have hy₂ := (Fintype.mem_piFinset.mp (mem_filter.mp hd₂.2).1) q
        exact (Finset.mem_erase.mp hy₂).1 h1.symm
      subst hp
      have hy : y₁ = y₂ := by
        funext q
        have hq := congrFun heq (p₁.succAbove q).succ
        simpa [buildPair_succ_succAbove] using hq
      subst hy
      rfl
    · -- surjective
      intro x hx
      rw [pairedTuples, mem_filter] at hx
      obtain ⟨hxS, hxcard⟩ := hx
      rw [Fintype.mem_piFinset] at hxS
      let v := x 0
      have hvS : v ∈ S := hxS 0
      have hfib_v : (Finset.univ.filter fun j => x j = v).card = 2 := by
        rcases hxcard v hvS with h0 | h2
        · exfalso
          have hmem : (0 : Fin (2 * (k + 1))) ∈ Finset.univ.filter fun j => x j = v :=
            mem_filter.mpr ⟨mem_univ _, rfl⟩
          have hpos : 0 < (Finset.univ.filter fun j => x j = v).card :=
            Finset.card_pos.mpr ⟨0, hmem⟩
          omega
        · exact h2
      have h0mem : (0 : Fin (2 * (k + 1))) ∈ Finset.univ.filter fun j => x j = v :=
        mem_filter.mpr ⟨mem_univ _, rfl⟩
      have herase_card : ((Finset.univ.filter fun j => x j = v).erase 0).card = 1 := by
        rw [Finset.card_erase_of_mem h0mem, hfib_v]
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp herase_card
      have hj₀_mem : j₀ ∈ (Finset.univ.filter fun j => x j = v).erase 0 := by
        rw [hj₀]; exact mem_singleton_self j₀
      have hj₀_ne : j₀ ≠ 0 := (mem_erase.mp hj₀_mem).1
      have hj₀_eq : x j₀ = v := (mem_filter.mp (mem_erase.mp hj₀_mem).2).2
      obtain ⟨p, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj₀_ne
      let y : Fin (2 * k) → α := fun q => x (p.succAbove q).succ
      have hy_ne : ∀ q : Fin (2 * k), y q ≠ v := by
        intro q hq
        have hmem : (p.succAbove q).succ ∈ (Finset.univ.filter fun j => x j = v).erase 0 :=
          mem_erase.mpr ⟨Fin.succ_ne_zero _, mem_filter.mpr ⟨mem_univ _, hq⟩⟩
        rw [hj₀, mem_singleton] at hmem
        exact Fin.succAbove_ne p q (Fin.succ_injective _ hmem)
      have hy_mem : y ∈ pairedTuples (S.erase v) k := by
        rw [pairedTuples, mem_filter]
        refine ⟨Fintype.mem_piFinset.mpr fun q =>
          Finset.mem_erase.mpr ⟨hy_ne q, hxS _⟩, fun w hw => ?_⟩
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hwS : w ∈ S := Finset.mem_of_mem_erase hw
        have hcard_eq :
            (Finset.univ.filter fun q => y q = w).card =
              (Finset.univ.filter fun j => x j = w).card := by
          refine Finset.card_bij (fun q _ => (p.succAbove q).succ) ?_ ?_ ?_
          · intro q hq
            simp only [mem_filter, mem_univ, true_and] at hq ⊢
            exact hq
          · intro q₁ _ q₂ _ h
            exact p.succAbove_right_injective (Fin.succ_injective _ h)
          · intro j hj
            simp only [mem_filter, mem_univ, true_and] at hj
            refine Fin.cases ?_ ?_ j hj
            · intro h0
              exact absurd h0.symm hwv
            · intro j' hj'
              refine Fin.succAboveCases p ?_ ?_ j' hj'
              · intro hp
                rw [hj₀_eq] at hp
                exact absurd hp.symm hwv
              · intro q hq
                exact ⟨q, mem_filter.mpr ⟨mem_univ _, hq⟩, rfl⟩
        rw [hcard_eq]
        exact hxcard w hwS
      refine ⟨⟨v, p, y⟩, ?_, ?_⟩
      · simp only [D, mem_sigma, mem_univ, true_and]
        exact ⟨hvS, hy_mem⟩
      · funext j
        refine Fin.cases ?_ ?_ j
        · simp [buildPair_zero, v]
        · intro j'
          refine Fin.succAboveCases p ?_ ?_ j'
          · simp [buildPair_succ_self, hj₀_eq]
          · intro q
            simp [buildPair_succ_succAbove, y]

private theorem moment_bound_raw {n : ℕ} (hn : 0 < n) (f : Cube n → Bool) (k : ℕ) :
    let s := (support f).card
    ∃ γ : Cube n, γ ≠ 0 ∧
      ((2 : ℤ) ^ n - 1) * (walsh f γ) ^ (2 * k) ≥
        (2 : ℤ) ^ n * ((∏ i ∈ Finset.range k, (s - i) * (2 * i + 1) : ℕ) : ℤ) -
          (s : ℤ) ^ (2 * k) := by
  dsimp only
  let s := (support f).card
  have hsub : pairedTuples (support f) k ⊆
      (Fintype.piFinset (fun _ : Fin (2 * k) => support f)).filter
        (fun x => ∑ j : Fin (2 * k), x j = 0) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_pairedTuples.mp hx).1, sum_eq_zero_of_mem_pairedTuples hx⟩
  have hcard_le :
      (∏ i ∈ Finset.range k, (s - i) * (2 * i + 1)) ≤
        ((Fintype.piFinset (fun _ : Fin (2 * k) => support f)).filter
          (fun x => ∑ j : Fin (2 * k), x j = 0)).card := by
    rw [← card_pairedTuples k (support f)]
    exact Finset.card_le_card hsub
  have hsum_ge :
      (2 : ℤ) ^ n * ((∏ i ∈ Finset.range k, (s - i) * (2 * i + 1) : ℕ) : ℤ) ≤
        ∑ γ : Cube n, (walsh f γ) ^ (2 * k) := by
    rw [moment_eq]
    gcongr
  have h0 : walsh f 0 = (s : ℤ) := by
    simp [walsh, dot_zero_right, sign, s]
  have hsplit :
      ∑ γ : Cube n, (walsh f γ) ^ (2 * k) =
        (s : ℤ) ^ (2 * k) + ∑ γ ∈ (Finset.univ : Finset (Cube n)).erase 0,
          (walsh f γ) ^ (2 * k) := by
    rw [← h0, add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
  have herase_card : ((Finset.univ : Finset (Cube n)).erase 0).card = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, card_cube]
  have hpow_pos : 1 < 2 ^ n := one_lt_pow₀ (by decide) hn.ne'
  have herase_ne : ((Finset.univ : Finset (Cube n)).erase 0).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨γ, hγmem, hmax⟩ := peak ((Finset.univ : Finset (Cube n)).erase 0) herase_ne
    (fun γ => (walsh f γ) ^ (2 * k))
  refine ⟨γ, (mem_erase.mp hγmem).1, ?_⟩
  rw [herase_card, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hmax
  linarith

private theorem moment_bound_min {n : ℕ} (hn : 0 < n) (f : Cube n → Bool) (k : ℕ) :
    let s' := min (support f).card (2 ^ n - (support f).card)
    ∃ γ : Cube n, γ ≠ 0 ∧
      ((2 : ℤ) ^ n - 1) * (walsh f γ) ^ (2 * k) ≥
        (2 : ℤ) ^ n * ((∏ i ∈ Finset.range k, (s' - i) * (2 * i + 1) : ℕ) : ℤ) -
          (s' : ℤ) ^ (2 * k) := by
  dsimp only
  rcases le_total (support f).card (2 ^ n - (support f).card) with h | h
  · rw [min_eq_left h]
    exact moment_bound_raw hn f k
  · rw [min_eq_right h]
    have hcard : (support (fnot f)).card = 2 ^ n - (support f).card := card_support_fnot f
    rw [← hcard]
    obtain ⟨γ, hγ, hbound⟩ := moment_bound_raw hn (fnot f) k
    refine ⟨γ, hγ, ?_⟩
    rw [walsh_fnot f hγ] at hbound
    have heven : (-walsh f γ) ^ (2 * k) = (walsh f γ) ^ (2 * k) := by
      rw [pow_mul, neg_sq, ← pow_mul]
    rwa [heven] at hbound

private theorem two_pow_mul_odd_prod_ge (k : ℕ) :
    k ^ k ≤ 2 ^ k * ∏ i ∈ Finset.range k, (2 * i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      set k := m + 1
      have hk1 : 1 ≤ k := Nat.succ_pos m
      have hreal : ((k + 1 : ℝ) / (k : ℝ)) ^ k ≤ 3 := by
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have h1 : (k + 1 : ℝ) / (k : ℝ) = 1 / (k : ℝ) + 1 := by field_simp; ring
        rw [h1]
        calc
          (1 / (k : ℝ) + 1) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k := by
            gcongr
            exact Real.add_one_le_exp _
          _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by congr 1; field_simp
          _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hnat_step : (k + 1) ^ (k + 1) ≤ 2 * (2 * k + 1) * k ^ k := by
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hstepR : ((k + 1 : ℕ) : ℝ) ^ (k + 1) ≤ ((2 * (2 * k + 1) * k ^ k : ℕ) : ℝ) := by
          have hmul : ((k + 1 : ℝ) ^ k) ≤ 3 * (k : ℝ) ^ k := by
            have := mul_le_mul_of_nonneg_right hreal (pow_nonneg hkpos.le k)
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hkpos.ne')] at this
            exact this
          have h3 : (3 : ℝ) * ((k : ℝ) + 1) ≤ 2 * (2 * (k : ℝ) + 1) := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            linarith
          push_cast
          calc
            ((k : ℝ) + 1) ^ (k + 1) = ((k : ℝ) + 1) ^ k * ((k : ℝ) + 1) := pow_succ _ _
            _ ≤ (3 * (k : ℝ) ^ k) * ((k : ℝ) + 1) := by gcongr
            _ = (3 * ((k : ℝ) + 1)) * (k : ℝ) ^ k := by ring
            _ ≤ (2 * (2 * (k : ℝ) + 1)) * (k : ℝ) ^ k := by gcongr
            _ = 2 * (2 * (k : ℝ) + 1) * (k : ℝ) ^ k := by ring
        exact_mod_cast hstepR
      rw [Finset.prod_range_succ]
      calc
        (k + 1) ^ (k + 1) ≤ 2 * (2 * k + 1) * k ^ k := hnat_step
        _ ≤ 2 * (2 * k + 1) * (2 ^ k * ∏ i ∈ Finset.range k, (2 * i + 1)) := by gcongr
        _ = 2 ^ (k + 1) * ((∏ i ∈ Finset.range k, (2 * i + 1)) * (2 * k + 1)) := by
              rw [pow_succ']; ring

private theorem falling_prod_ge {s k : ℕ} (hk : 2 * k ≤ s) :
    s ^ k ≤ 2 ^ k * ∏ i ∈ Finset.range k, (s - i) := by
  have h : ∏ _i ∈ Finset.range k, s ≤ ∏ i ∈ Finset.range k, (2 * (s - i)) := by
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => ?_
    rw [Finset.mem_range] at hi
    omega
  rw [Finset.prod_const, Finset.card_range, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range] at h
  exact h

private theorem moment_step_nat {n : ℕ} (hn : 0 < n) (f : Cube n → Bool) {k : ℕ}
    (hk1 : 1 ≤ k)
    (hks : 2 * k ≤ min (support f).card (2 ^ n - (support f).card))
    (hcond : (4 * min (support f).card (2 ^ n - (support f).card)) ^ k ≤ 2 ^ (n - 1) * k ^ k) :
    let s' := min (support f).card (2 ^ n - (support f).card)
    ∃ γ : Cube n, γ ≠ 0 ∧ (s' : ℤ) * (k : ℤ) ≤ 8 * (walsh f γ) ^ 2 := by
  dsimp only
  set s' := min (support f).card (2 ^ n - (support f).card)
  obtain ⟨γ, hγ, hbound⟩ := moment_bound_min hn f k
  refine ⟨γ, hγ, ?_⟩
  have hprod : (s' * k) ^ k ≤ 4 ^ k * ∏ i ∈ Finset.range k, (s' - i) * (2 * i + 1) := by
    rw [mul_pow, Finset.prod_mul_distrib, show (4 : ℕ) ^ k = 2 ^ k * 2 ^ k by
      rw [← mul_pow]; norm_num]
    calc
      s' ^ k * k ^ k
          ≤ (2 ^ k * ∏ i ∈ Finset.range k, (s' - i)) *
            (2 ^ k * ∏ i ∈ Finset.range k, (2 * i + 1)) :=
        Nat.mul_le_mul (falling_prod_ge hks) (two_pow_mul_odd_prod_ge k)
      _ = 2 ^ k * 2 ^ k * ((∏ i ∈ Finset.range k, (s' - i)) *
            (∏ i ∈ Finset.range k, (2 * i + 1))) := by ring
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hmul : (s' * k : ℤ) ^ k ≤ (8 * (walsh f γ) ^ 2) ^ k := by
    have h4pos : (0 : ℤ) ≤ (4 : ℤ) ^ k := by positivity
    have h1 := mul_le_mul_of_nonneg_left hbound h4pos
    have hprodZ : ((s' : ℤ) * (k : ℤ)) ^ k ≤
        (4 : ℤ) ^ k * ((∏ i ∈ Finset.range k, (s' - i) * (2 * i + 1) : ℕ) : ℤ) := by
      exact_mod_cast hprod
    have hcondZ : (4 * (s' : ℤ)) ^ k ≤ (2 : ℤ) ^ (n - 1) * (k : ℤ) ^ k := by
      exact_mod_cast hcond
    have h4s : (4 : ℤ) ^ k * (s' : ℤ) ^ (2 * k) = (4 * (s' : ℤ)) ^ k * (s' : ℤ) ^ k := by
      rw [mul_pow, mul_assoc, ← pow_add, two_mul]
    have h2nZ : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by exact_mod_cast h2n
    have hpow_le : (2 : ℤ) ^ n - 1 ≤ (2 : ℤ) ^ n := by omega
    have hw_nn : 0 ≤ (walsh f γ) ^ (2 * k) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
    have hupper : (4 : ℤ) ^ k * (((2 : ℤ) ^ n - 1) * (walsh f γ) ^ (2 * k)) ≤
        (2 : ℤ) ^ n * (4 * (walsh f γ) ^ 2) ^ k := by
      rw [mul_pow, pow_mul]
      calc
        (4 : ℤ) ^ k * (((2 : ℤ) ^ n - 1) * ((walsh f γ) ^ 2) ^ k)
            ≤ (4 : ℤ) ^ k * ((2 : ℤ) ^ n * ((walsh f γ) ^ 2) ^ k) := by
              gcongr
        _ = (2 : ℤ) ^ n * ((4 : ℤ) ^ k * ((walsh f γ) ^ 2) ^ k) := by ring
    have hlower : (2 : ℤ) ^ (n - 1) * ((s' : ℤ) * (k : ℤ)) ^ k ≤
        (4 : ℤ) ^ k * ((2 : ℤ) ^ n * ((∏ i ∈ Finset.range k, (s' - i) * (2 * i + 1) : ℕ) : ℤ) -
          (s' : ℤ) ^ (2 * k)) := by
      rw [mul_sub, h4s]
      have hterm1 : (2 : ℤ) ^ n * ((s' : ℤ) * (k : ℤ)) ^ k ≤
          (4 : ℤ) ^ k * ((2 : ℤ) ^ n *
            ((∏ i ∈ Finset.range k, (s' - i) * (2 * i + 1) : ℕ) : ℤ)) := by
        calc
          (2 : ℤ) ^ n * ((s' : ℤ) * (k : ℤ)) ^ k
              ≤ (2 : ℤ) ^ n * ((4 : ℤ) ^ k *
                  ((∏ i ∈ Finset.range k, (s' - i) * (2 * i + 1) : ℕ) : ℤ)) := by
                gcongr
          _ = (4 : ℤ) ^ k * ((2 : ℤ) ^ n *
                ((∏ i ∈ Finset.range k, (s' - i) * (2 * i + 1) : ℕ) : ℤ)) := by ring
      have hterm2 : (4 * (s' : ℤ)) ^ k * (s' : ℤ) ^ k ≤
          (2 : ℤ) ^ (n - 1) * ((s' : ℤ) * (k : ℤ)) ^ k := by
        calc
          (4 * (s' : ℤ)) ^ k * (s' : ℤ) ^ k
              ≤ ((2 : ℤ) ^ (n - 1) * (k : ℤ) ^ k) * (s' : ℤ) ^ k := by gcongr
          _ = (2 : ℤ) ^ (n - 1) * ((s' : ℤ) * (k : ℤ)) ^ k := by rw [mul_pow]; ring
      rw [h2nZ] at hterm1 ⊢
      linarith
    have hcomb : (2 : ℤ) ^ (n - 1) * ((s' : ℤ) * (k : ℤ)) ^ k ≤
        (2 : ℤ) ^ n * (4 * (walsh f γ) ^ 2) ^ k :=
      hlower.trans (h1.trans hupper)
    rw [h2nZ, mul_assoc, mul_left_comm] at hcomb
    have hdiv : ((s' : ℤ) * (k : ℤ)) ^ k ≤ 2 * (4 * (walsh f γ) ^ 2) ^ k :=
      le_of_mul_le_mul_left hcomb (show (0 : ℤ) < (2 : ℤ) ^ (n - 1) by positivity)
    have h2le : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
      calc
        (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℤ) ^ k := pow_le_pow_right₀ (by norm_num) hk1
    calc
      ((s' : ℤ) * (k : ℤ)) ^ k ≤ 2 * (4 * (walsh f γ) ^ 2) ^ k := hdiv
      _ ≤ (2 : ℤ) ^ k * (4 * (walsh f γ) ^ 2) ^ k := by gcongr
      _ = (8 * (walsh f γ) ^ 2) ^ k := by rw [← mul_pow]; ring_nf
  have hnonneg : 0 ≤ 8 * (walsh f γ) ^ 2 := by positivity
  by_contra hlt
  push Not at hlt
  have hpow_lt : (8 * (walsh f γ) ^ 2) ^ k < ((s' : ℤ) * (k : ℤ)) ^ k :=
    pow_lt_pow_left₀ hlt hnonneg (by omega)
  omega

private theorem closed_form_moment_bound {n : ℕ} (hn : 0 < n) (f : Cube n → Bool)
    (hns : n ≤ min (support f).card (2 ^ n - (support f).card)) :
    let s' := min (support f).card (2 ^ n - (support f).card)
    ∃ γ : Cube n, γ ≠ 0 ∧
      (s' : ℝ) * (n : ℝ) ≤
        160 * Real.log (2 * (s' : ℝ) / (n : ℝ)) * ((walsh f γ : ℝ)) ^ 2 := by
  dsimp only
  set s' := min (support f).card (2 ^ n - (support f).card)
  have hs'_le : 2 * s' ≤ 2 ^ n := by
    have h1 : s' ≤ (support f).card := min_le_left _ _
    have h2 : s' ≤ 2 ^ n - (support f).card := min_le_right _ _
    have h3 : (support f).card ≤ 2 ^ n := by
      have := Finset.card_le_univ (support f)
      rwa [card_cube] at this
    omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnsR : (n : ℝ) ≤ (s' : ℝ) := by exact_mod_cast hns
  have hs'R : (0 : ℝ) < (s' : ℝ) := lt_of_lt_of_le hnR hnsR
  set u : ℝ := 2 * (s' : ℝ) / (n : ℝ)
  have hu2 : 2 ≤ u := by
    dsimp only [u]
    rw [le_div_iff₀ hnR]
    linarith
  set L : ℝ := Real.log u
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hu2
  have hL_pos : 0 < L := lt_of_lt_of_le (by linarith) hL_ge
  by_cases hsmall : (n : ℝ) ≤ 20 * L
  · -- Case 1: Parseval (k = 1) suffices
    obtain ⟨γ, hγ, hparseval⟩ := moment_bound_min hn f 1
    simp only [Finset.prod_range_one, Nat.sub_zero, mul_one, pow_two] at hparseval
    have h2s' : (s' : ℤ) ≤ 2 * (walsh f γ) ^ 2 := by
      have h2n_ge : (2 : ℤ) ^ n - (s' : ℤ) ≥ (2 : ℤ) ^ (n - 1) := by
        have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
        have : s' ≤ 2 ^ (n - 1) := by omega
        have hZ : (s' : ℤ) ≤ (2 : ℤ) ^ (n - 1) := by exact_mod_cast this
        have h2nZ : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by exact_mod_cast h2n
        omega
      have h2n_pos : (0 : ℤ) < (2 : ℤ) ^ (n - 1) := by positivity
      have h2nZ : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
        have : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
        exact_mod_cast this
      have hstep : (2 : ℤ) ^ (n - 1) * (s' : ℤ) ≤
          ((2 : ℤ) ^ n - 1) * (walsh f γ * walsh f γ) := by
        have hparseval' : (2 : ℤ) ^ n * (s' : ℤ) - (s' : ℤ) * (s' : ℤ) ≤
            ((2 : ℤ) ^ n - 1) * (walsh f γ * walsh f γ) := by
          simpa [s', pow_two] using hbound_fix hparseval
        calc
          (2 : ℤ) ^ (n - 1) * (s' : ℤ) ≤ ((2 : ℤ) ^ n - (s' : ℤ)) * (s' : ℤ) := by gcongr
          _ = (2 : ℤ) ^ n * (s' : ℤ) - (s' : ℤ) * (s' : ℤ) := by ring
          _ ≤ ((2 : ℤ) ^ n - 1) * (walsh f γ * walsh f γ) := hparseval'
      have hstep2 : (2 : ℤ) ^ (n - 1) * (s' : ℤ) ≤
          (2 : ℤ) ^ n * (walsh f γ ^ 2) := by
        have hsq : 0 ≤ walsh f γ ^ 2 := sq_nonneg _
        have hpow_le : (2 : ℤ) ^ n - 1 ≤ (2 : ℤ) ^ n := by omega
        calc
          (2 : ℤ) ^ (n - 1) * (s' : ℤ)
              ≤ ((2 : ℤ) ^ n - 1) * (walsh f γ * walsh f γ) := hstep
          _ = ((2 : ℤ) ^ n - 1) * (walsh f γ ^ 2) := by rw [pow_two]
          _ ≤ (2 : ℤ) ^ n * (walsh f γ ^ 2) := by gcongr
      rw [h2nZ, mul_assoc, mul_left_comm] at hstep2
      exact le_of_mul_le_mul_left hstep2 h2n_pos
    have h2s'R : (s' : ℝ) ≤ 2 * ((walsh f γ : ℝ)) ^ 2 := by exact_mod_cast h2s'
    refine ⟨γ, hγ, ?_⟩
    calc
      (s' : ℝ) * (n : ℝ) ≤ (s' : ℝ) * (20 * L) := by gcongr
      _ = 20 * L * (s' : ℝ) := by ring
      _ ≤ 20 * L * (2 * ((walsh f γ : ℝ)) ^ 2) := by gcongr
      _ = 40 * L * ((walsh f γ : ℝ)) ^ 2 := by ring
      _ ≤ 160 * L * ((walsh f γ : ℝ)) ^ 2 := by
            have : 0 ≤ L * ((walsh f γ : ℝ)) ^ 2 := by positivity
            linarith
  · -- Case 2: 20 * L < n, apply 2k-th moment with k = floor(n / (10 * L))
    push Not at hsmall
    have hn14 : 14 ≤ n := by
      have : (13.8 : ℝ) < (n : ℝ) := by linarith
      have : (13 : ℕ) < n := by
        by_contra h
        push Not at h
        have hR : (n : ℝ) ≤ 13 := by exact_mod_cast h
        linarith
      omega
    set x : ℝ := (n : ℝ) / (10 * L)
    have hx2 : 2 < x := by
      dsimp only [x]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    set k : ℕ := Nat.floor x
    have hk2 : 2 ≤ k := Nat.le_floor hx2.le
    have hk1 : 1 ≤ k := by omega
    have hk_le : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hk_ge : x / 2 ≤ (k : ℝ) := by
      have hlt : x - 1 < (k : ℝ) := Nat.sub_one_lt_floor x
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hks : 2 * k ≤ s' := by
      have hR : (2 * k : ℝ) ≤ (s' : ℝ) := by
        have h1 : (k : ℝ) ≤ (n : ℝ) / 6 := by
          calc
            (k : ℝ) ≤ (n : ℝ) / (10 * L) := hk_le
            _ ≤ (n : ℝ) / 6 := by
                  apply div_le_div_of_nonneg_left hnR.le (by norm_num)
                  linarith
        linarith
      exact_mod_cast hR
    have hcond : (4 * s') ^ k ≤ 2 ^ (n - 1) * k ^ k := by
      have hlog_ineq : (k : ℝ) * Real.log (4 * (s' : ℝ) / (k : ℝ)) ≤
          ((n - 1 : ℕ) : ℝ) * Real.log 2 := by
        have h40 : Real.log 40 ≤ 4 * Real.log 2 + 1 := by
          have hexp : (40 : ℝ) ≤ 2 ^ 4 * Real.exp 1 := by
            have := Real.exp_one_gt_d9
            linarith
          calc
            Real.log 40 ≤ Real.log (2 ^ 4 * Real.exp 1) :=
              Real.log_le_log (by norm_num) hexp
            _ = Real.log ((2 : ℝ) ^ 4) + Real.log (Real.exp 1) :=
              Real.log_mul (by norm_num) (Real.exp_ne_zero 1)
            _ = 4 * Real.log 2 + 1 := by rw [Real.log_pow, Real.log_exp]; norm_num
        have hratio : 4 * (s' : ℝ) / (k : ℝ) ≤ 40 * u * L := by
          have hk_ge' : (n : ℝ) / (20 * L) ≤ (k : ℝ) := by
            calc
              (n : ℝ) / (20 * L) = x / 2 := by dsimp only [x]; ring
              _ ≤ (k : ℝ) := hk_ge
          calc
            4 * (s' : ℝ) / (k : ℝ) ≤ 4 * (s' : ℝ) / ((n : ℝ) / (20 * L)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hk_ge'
            _ = 40 * (2 * (s' : ℝ) / (n : ℝ)) * L := by field_simp; ring
            _ = 40 * u * L := rfl
        have hlog_ratio : Real.log (4 * (s' : ℝ) / (k : ℝ)) ≤ 6 * L := by
          calc
            Real.log (4 * (s' : ℝ) / (k : ℝ)) ≤ Real.log (40 * u * L) :=
              Real.log_le_log (by positivity) hratio
            _ = Real.log 40 + Real.log u + Real.log L := by
              rw [Real.log_mul (by positivity) hL_pos.ne',
                  Real.log_mul (by norm_num) (by linarith : u ≠ 0)]
            _ ≤ (4 * Real.log 2 + 1) + L + (L - 1) := by
              have hlogL : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hL_pos
              linarith
            _ ≤ 6 * L := by linarith
        have hlhs : (k : ℝ) * Real.log (4 * (s' : ℝ) / (k : ℝ)) ≤ (3 / 5 : ℝ) * (n : ℝ) := by
          calc
            (k : ℝ) * Real.log (4 * (s' : ℝ) / (k : ℝ))
                ≤ (k : ℝ) * (6 * L) := by gcongr
            _ ≤ ((n : ℝ) / (10 * L)) * (6 * L) := by gcongr
            _ = (3 / 5 : ℝ) * (n : ℝ) := by field_simp; ring
        have hrhs : (3 / 5 : ℝ) * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * Real.log 2 := by
          have hn14R : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn14
          rw [Nat.cast_sub hn, Nat.cast_one]
          nlinarith
        exact hlhs.trans hrhs
      have hexp_le := Real.exp_le_exp.mpr hlog_ineq
      have hlhs_eq : Real.exp ((k : ℝ) * Real.log (4 * (s' : ℝ) / (k : ℝ))) =
          (4 * (s' : ℝ) / (k : ℝ)) ^ k := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      have hrhs_eq : Real.exp (((n - 1 : ℕ) : ℝ) * Real.log 2) = (2 : ℝ) ^ (n - 1) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      rw [hlhs_eq, hrhs_eq, div_pow, div_le_iff₀ (pow_pos hk_pos k)] at hexp_le
      exact_mod_cast hexp_le
    obtain ⟨γ, hγ, hsk⟩ := moment_step_nat hn f hk1 hks hcond
    have hskR : (s' : ℝ) * (k : ℝ) ≤ 8 * ((walsh f γ : ℝ)) ^ 2 := by exact_mod_cast hsk
    refine ⟨γ, hγ, ?_⟩
    have hn_le : (n : ℝ) ≤ 20 * L * (k : ℝ) := by
      have : (n : ℝ) / (20 * L) ≤ (k : ℝ) := by
        calc
          (n : ℝ) / (20 * L) = x / 2 := by dsimp only [x]; ring
          _ ≤ (k : ℝ) := hk_ge
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    calc
      (s' : ℝ) * (n : ℝ) ≤ (s' : ℝ) * (20 * L * (k : ℝ)) := by gcongr
      _ = 20 * L * ((s' : ℝ) * (k : ℝ)) := by ring
      _ ≤ 20 * L * (8 * ((walsh f γ : ℝ)) ^ 2) := by gcongr
      _ = 160 * L * ((walsh f γ : ℝ)) ^ 2 := by ring
where
  hbound_fix {a b c d : ℤ} (h : a * b ≥ c - d) : c - d ≤ a * b := h

private theorem part3 (n : ℕ) (f : Cube n → Bool) (hn : 0 < n) :
    let s' := min (support f).card (2 ^ n - (support f).card)
    (∀ k : ℕ, ∃ γ : Cube n, γ ≠ 0 ∧
      ((2 : ℤ) ^ n - 1) * (walsh f γ) ^ (2 * k) ≥
        (2 : ℤ) ^ n * ((∏ i ∈ Finset.range k, (s' - i) * (2 * i + 1) : ℕ) : ℤ) -
          (s' : ℤ) ^ (2 * k)) ∧
    (n ≤ s' → ∃ γ : Cube n, γ ≠ 0 ∧
      (s' : ℝ) * (n : ℝ) ≤
        160 * Real.log (2 * (s' : ℝ) / (n : ℝ)) * ((walsh f γ : ℝ)) ^ 2) :=
  ⟨fun k => moment_bound_min hn f k, fun hns => closed_form_moment_bound hn f hns⟩

/-! Part 4: Matching existential upper bound via hypergeometric Chernoff -/

private theorem sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) :
    Real.sinh t ≤ t * Real.cosh t := by
  let g : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hderiv : ∀ x : ℝ, HasDerivAt g (x * Real.sinh x) x := by
    intro x
    have h1 : HasDerivAt (fun x => x * Real.cosh x) (1 * Real.cosh x + x * Real.sinh x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
    have h2 : HasDerivAt Real.sinh (Real.cosh x) x := Real.hasDerivAt_sinh x
    have heq : 1 * Real.cosh x + x * Real.sinh x - Real.cosh x = x * Real.sinh x := by ring
    rw [← heq]
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    exact mul_nonneg hx.le (Real.sinh_nonneg_iff.mpr hx.le)
  have h0 : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [g, zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

private theorem cosh_le_exp_sq_div_two {t : ℝ} (ht : 0 ≤ t) :
    Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  let h : ℝ → ℝ := fun x => x ^ 2 / 2 - Real.log (Real.cosh x)
  have hderiv : ∀ x : ℝ, HasDerivAt h (x - Real.sinh x / Real.cosh x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = x := by norm_num
      simpa [heq] using (hasDerivAt_pow 2 x).div_const 2
    have h2 : HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.sinh x / Real.cosh x) x :=
      (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
    exact h1.sub h2
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv, sub_nonneg, div_le_iff₀ (Real.cosh_pos x)]
    exact sinh_le_mul_cosh hx.le
  have h0 : h 0 ≤ h t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [h, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.cosh_zero, Real.log_one,
    sub_self] at h0
  have hlog : Real.log (Real.cosh t) ≤ t ^ 2 / 2 := by linarith
  calc
    Real.cosh t = Real.exp (Real.log (Real.cosh t)) := (Real.exp_log (Real.cosh_pos t)).symm
    _ ≤ Real.exp (t ^ 2 / 2) := Real.exp_le_exp.mpr hlog

private theorem poly_pow_coeff_le {P Q : Polynomial ℝ}
    (hPQ : ∀ k, 0 ≤ P.coeff k ∧ P.coeff k ≤ Q.coeff k) (m : ℕ) :
    ∀ k, 0 ≤ (P ^ m).coeff k ∧ (P ^ m).coeff k ≤ (Q ^ m).coeff k := by
  induction m with
  | zero =>
    intro k
    simp only [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    intro k
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine ⟨Finset.sum_nonneg fun xy _ => mul_nonneg (ih xy.1).1 (hPQ xy.2).1, ?_⟩
    refine Finset.sum_le_sum fun xy _ => ?_
    exact mul_le_mul (ih xy.1).2 (hPQ xy.2).2 (hPQ xy.2).1 ((ih xy.1).1.trans (ih xy.1).2)

private theorem coeff_one_add_C_mul_X_pow (a : ℝ) (M k : ℕ) :
    ((1 + Polynomial.C a * Polynomial.X) ^ M).coeff k = (M.choose k : ℝ) * a ^ k := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast,
    mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro b _ hbk
    simp [Ne.symm hbk]
  · intro hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt hk]
    simp

private theorem card_dot_eq {n : ℕ} (hn : 0 < n) {γ : Cube n} (hγ : γ ≠ 0) :
    (Finset.univ.filter fun x : Cube n => dot x γ = 0).card = 2 ^ (n - 1) ∧
    (Finset.univ.filter fun x : Cube n => dot x γ = 1).card = 2 ^ (n - 1) := by
  let A0 := Finset.univ.filter fun x : Cube n => dot x γ = 0
  let A1 := Finset.univ.filter fun x : Cube n => dot x γ = 1
  obtain ⟨e, he⟩ := exists_dot_eq_one hγ
  have he' : dot e γ = 1 := by rw [dot_comm]; exact he
  have hcard_eq : A0.card = A1.card := by
    refine Finset.card_bij (fun x _ => x + e) ?_ ?_ ?_
    · intro x hx
      simp only [A0, A1, mem_filter, mem_univ, true_and] at hx ⊢
      rw [dot_add_left, hx, he', zero_add]
    · intro x₁ _ x₂ _ h
      exact add_right_cancel h
    · intro y hy
      simp only [A1, mem_filter, mem_univ, true_and] at hy
      refine ⟨y + e, ?_, ?_⟩
      · simp only [A0, mem_filter, mem_univ, true_and]
        rw [dot_add_left, hy, he']
        decide
      · ext i
        simp only [Pi.add_apply]
        rw [add_assoc, zmod2_add_self, add_zero]
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [A0, A1, mem_filter, mem_univ, true_and] at hx0 hx1
    rw [hx0] at hx1
    exact zero_ne_one hx1
  have hunion : A0 ∪ A1 = Finset.univ := by
    ext x
    simp only [A0, A1, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact zmod2_eq_zero_or_one (dot x γ)
  have hsum : A0.card + A1.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_cube]
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  change A0.card = 2 ^ (n - 1) ∧ A1.card = 2 ^ (n - 1)
  omega

private theorem hypergeom_mgf {n s : ℕ} (hn : 0 < n) (t : ℝ) {γ : Cube n} (hγ : γ ≠ 0) :
    ∑ S ∈ (Finset.univ : Finset (Cube n)).powersetCard s,
      Real.exp (t * (∑ x ∈ S, sign (dot x γ) : ℤ)) ≤
        ((2 ^ n).choose s : ℝ) * (Real.cosh t) ^ s := by
  let A0 := Finset.univ.filter fun x : Cube n => dot x γ = 0
  let A1 := Finset.univ.filter fun x : Cube n => dot x γ = 1
  obtain ⟨hA0, hA1⟩ := card_dot_eq hn hγ
  let M := 2 ^ (n - 1)
  have h2M : 2 * M = 2 ^ n := by
    dsimp only [M]
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  let r := Real.exp t
  have hr_pos : 0 < r := Real.exp_pos t
  have hr_inv : r⁻¹ = Real.exp (-t) := (Real.exp_neg t).symm
  have hc_eq : Real.cosh t = (r + r⁻¹) / 2 := by
    rw [Real.cosh_eq, hr_inv]
  have h1_le_c : 1 ≤ Real.cosh t := Real.one_le_cosh t
  let P : Polynomial ℝ := (1 + Polynomial.C r * Polynomial.X) * (1 + Polynomial.C r⁻¹ * Polynomial.X)
  let Q : Polynomial ℝ := (1 + Polynomial.C (Real.cosh t) * Polynomial.X) ^ 2
  have hP_exp : P = 1 + Polynomial.C (2 * Real.cosh t) * Polynomial.X + Polynomial.X ^ 2 := by
    dsimp only [P]
    have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_pos.ne'
    have hsum : r + r⁻¹ = 2 * Real.cosh t := by linarith [hc_eq]
    calc
      (1 + Polynomial.C r * Polynomial.X) * (1 + Polynomial.C r⁻¹ * Polynomial.X)
          = 1 + Polynomial.C (r + r⁻¹) * Polynomial.X +
            Polynomial.C (r * r⁻¹) * Polynomial.X ^ 2 := by
            simp only [map_add, map_mul]
            ring
      _ = 1 + Polynomial.C (2 * Real.cosh t) * Polynomial.X + Polynomial.X ^ 2 := by
            rw [hsum, hmul, map_one, one_mul]
  have hQ_exp : Q = 1 + Polynomial.C (2 * Real.cosh t) * Polynomial.X +
      Polynomial.C ((Real.cosh t) ^ 2) * Polynomial.X ^ 2 := by
    dsimp only [Q]
    simp only [map_mul, map_ofNat, map_pow]
    ring
  have hPQ : ∀ k, 0 ≤ P.coeff k ∧ P.coeff k ≤ Q.coeff k := by
    intro k
    rw [hP_exp, hQ_exp]
    rcases k with _ | _ | _ | k
    · simp
    · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
      norm_num
      linarith [h1_le_c]
    · have hcsq : 1 ≤ (Real.cosh t) ^ 2 := by nlinarith [h1_le_c]
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
      norm_num [hcsq]
    · have hk2 : k + 1 + 1 + 1 ≠ 2 := by omega
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, hk2, ↓reduceIte]
      norm_num
  have hdom := (poly_pow_coeff_le hPQ M s).2
  have hQ_coeff : (Q ^ M).coeff s = ((2 ^ n).choose s : ℝ) * (Real.cosh t) ^ s := by
    dsimp only [Q]
    rw [← pow_mul, h2M, coeff_one_add_C_mul_X_pow]
  have hP_coeff : (P ^ M).coeff s =
      ∑ xy ∈ Finset.HasAntidiagonal.antidiagonal s,
        ((M.choose xy.1 : ℝ) * (M.choose xy.2 : ℝ)) *
          Real.exp (t * ((xy.1 : ℤ) - (xy.2 : ℤ) : ℤ)) := by
    dsimp only [P]
    rw [mul_pow, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [coeff_one_add_C_mul_X_pow, coeff_one_add_C_mul_X_pow]
    have hexp : r ^ xy.1 * (r⁻¹) ^ xy.2 = Real.exp (t * ((xy.1 : ℤ) - (xy.2 : ℤ) : ℤ)) := by
      rw [hr_inv, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    calc
      (M.choose xy.1 : ℝ) * r ^ xy.1 * ((M.choose xy.2 : ℝ) * r⁻¹ ^ xy.2)
          = (M.choose xy.1 : ℝ) * (M.choose xy.2 : ℝ) * (r ^ xy.1 * r⁻¹ ^ xy.2) := by ring
      _ = (M.choose xy.1 : ℝ) * (M.choose xy.2 : ℝ) *
            Real.exp (t * ((xy.1 : ℤ) - (xy.2 : ℤ) : ℤ)) := by rw [hexp]
  -- Now equate the LHS sum over powersetCard s with (P ^ M).coeff s
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [A0, A1, mem_filter, mem_univ, true_and] at hx0 hx1
    rw [hx0] at hx1
    exact zero_ne_one hx1
  have hunion : A0 ∪ A1 = Finset.univ := by
    ext x
    simp only [A0, A1, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact zmod2_eq_zero_or_one (dot x γ)
  have hlhs_eq :
      ∑ S ∈ (Finset.univ : Finset (Cube n)).powersetCard s,
        Real.exp (t * (∑ x ∈ S, sign (dot x γ) : ℤ)) = (P ^ M).coeff s := by
    rw [hP_coeff]
    let B := (Finset.HasAntidiagonal.antidiagonal s).sigma fun xy =>
      A0.powersetCard xy.1 ×ˢ A1.powersetCard xy.2
    have hsumB :
        ∑ b ∈ B, Real.exp (t * (((b.1.1 : ℤ) - (b.1.2 : ℤ) : ℤ) : ℝ)) =
          ∑ xy ∈ Finset.HasAntidiagonal.antidiagonal s,
            ((M.choose xy.1 : ℝ) * (M.choose xy.2 : ℝ)) *
              Real.exp (t * ((xy.1 : ℤ) - (xy.2 : ℤ) : ℤ)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun xy _ => ?_
      dsimp only
      rw [Finset.sum_const, Finset.card_product, Finset.card_powersetCard,
        Finset.card_powersetCard, hA0, hA1, nsmul_eq_mul]
      push_cast
      rfl
    rw [← hsumB]
    symm
    refine Finset.sum_bij (fun b _ => b.2.1 ∪ b.2.2) ?_ ?_ ?_ ?_
    · intro ⟨⟨j₁, j₂⟩, ⟨S₀, S₁⟩⟩ hb
      simp only [B, mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, mem_product,
        mem_powersetCard] at hb
      obtain ⟨hj, ⟨hS0sub, hS0c⟩, ⟨hS1sub, hS1c⟩⟩ := hb
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [Finset.card_union_of_disjoint (Disjoint.mono hS0sub hS1sub hdisj), hS0c, hS1c, hj]
    · intro ⟨⟨j₁, j₂⟩, ⟨S₀, S₁⟩⟩ hb ⟨⟨k₁, k₂⟩, ⟨T₀, T₁⟩⟩ hc heq
      simp only [B, mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, mem_product,
        mem_powersetCard] at hb hc
      have h0 : S₀ = T₀ := by
        ext x
        have hmem := Finset.ext_iff.mp heq x
        simp only [mem_union] at hmem
        constructor
        · intro hx
          have hxA0 : x ∈ A0 := hb.2.1.1 hx
          rcases hmem.mp (Or.inl hx) with hT0 | hT1
          · exact hT0
          · exact absurd (hc.2.2.1 hT1) (Finset.disjoint_left.mp hdisj hxA0)
        · intro hx
          have hxA0 : x ∈ A0 := hc.2.1.1 hx
          rcases hmem.mpr (Or.inl hx) with hS0 | hS1
          · exact hS0
          · exact absurd (hb.2.2.1 hS1) (Finset.disjoint_left.mp hdisj hxA0)
      have h1 : S₁ = T₁ := by
        ext x
        have hmem := Finset.ext_iff.mp heq x
        simp only [mem_union] at hmem
        constructor
        · intro hx
          have hxA1 : x ∈ A1 := hb.2.2.1 hx
          rcases hmem.mp (Or.inr hx) with hT0 | hT1
          · exact absurd hxA1 (Finset.disjoint_left.mp hdisj (hc.2.1.1 hT0))
          · exact hT1
        · intro hx
          have hxA1 : x ∈ A1 := hc.2.2.1 hx
          rcases hmem.mpr (Or.inr hx) with hS0 | hS1
          · exact absurd hxA1 (Finset.disjoint_left.mp hdisj (hb.2.1.1 hS0))
          · exact hS1
      have hj1 : j₁ = k₁ := by rw [← hb.2.1.2, h0, hc.2.1.2]
      have hj2 : j₂ = k₂ := by rw [← hb.2.2.2, h1, hc.2.2.2]
      subst h0; subst h1; subst hj1; subst hj2
      rfl
    · intro S hS
      rw [mem_powersetCard] at hS
      let S₀ := S ∩ A0
      let S₁ := S ∩ A1
      have hS_eq : S₀ ∪ S₁ = S := by
        rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
      have hS_disj : Disjoint S₀ S₁ :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
      have hcard_sum : S₀.card + S₁.card = s := by
        rw [← Finset.card_union_of_disjoint hS_disj, hS_eq, hS.2]
      refine ⟨⟨⟨S₀.card, S₁.card⟩, ⟨S₀, S₁⟩⟩, ?_, hS_eq⟩
      simp only [B, mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, mem_product,
        mem_powersetCard]
      exact ⟨hcard_sum, ⟨Finset.inter_subset_right, trivial⟩, ⟨Finset.inter_subset_right, trivial⟩⟩
    · intro ⟨⟨j₁, j₂⟩, ⟨S₀, S₁⟩⟩ hb
      simp only [B, mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, mem_product,
        mem_powersetCard] at hb
      obtain ⟨_, ⟨hS0sub, hS0c⟩, ⟨hS1sub, hS1c⟩⟩ := hb
      congr 2
      rw [Finset.sum_union (Disjoint.mono hS0sub hS1sub hdisj)]
      have hsum0 : ∑ x ∈ S₀, sign (dot x γ) = (j₁ : ℤ) := by
        calc
          ∑ x ∈ S₀, sign (dot x γ) = ∑ _x ∈ S₀, (1 : ℤ) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have h0 : dot x γ = 0 := (mem_filter.mp (hS0sub hx)).2
            rw [h0]; decide
          _ = (j₁ : ℤ) := by simp [hS0c]
      have hsum1 : ∑ x ∈ S₁, sign (dot x γ) = -(j₂ : ℤ) := by
        calc
          ∑ x ∈ S₁, sign (dot x γ) = ∑ _x ∈ S₁, (-1 : ℤ) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have h1 : dot x γ = 1 := (mem_filter.mp (hS1sub hx)).2
            rw [h1]; decide
          _ = -(j₂ : ℤ) := by simp [hS1c]
      rw [hsum0, hsum1]
      push_cast
      ring
  rw [hlhs_eq, ← hQ_coeff]
  exact hdom

private theorem exists_small_walsh_of_le_half {n s : ℕ} (hn : 0 < n) (hs : s ≤ 2 ^ n) :
    ∃ f : Cube n → Bool, (support f).card = s ∧
      ∀ γ : Cube n, γ ≠ 0 →
        ((walsh f γ : ℝ)) ^ 2 ≤ 2 * Real.log 2 * (s : ℝ) * ((n + 1 : ℕ) : ℝ) := by
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨fun _ => false, ?_, fun γ _ => ?_⟩
    · simp [support]
    · simp [walsh, support]
  · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let t : ℝ := Real.sqrt (2 * Real.log 2 * ((n + 1 : ℕ) : ℝ) / (s : ℝ))
    have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let P := (Finset.univ : Finset (Cube n)).powersetCard s
    let G := (Finset.univ : Finset (Cube n)).erase 0
    have hPcard : P.card = (2 ^ n).choose s := by
      simp [P, Finset.card_powersetCard]
    have hPpos : 0 < P.card := by
      rw [hPcard]
      exact Nat.choose_pos hs
    have hGcard : G.card = 2 ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, card_cube]
    have hsum_bound :
        ∑ S ∈ P, ∑ γ ∈ G,
          (Real.exp (t * (∑ x ∈ S, sign (dot x γ) : ℤ)) +
           Real.exp (-t * (∑ x ∈ S, sign (dot x γ) : ℤ))) ≤
          (P.card : ℝ) * (2 * (G.card : ℝ) * (Real.cosh t) ^ s) := by
      rw [Finset.sum_comm]
      have hterm : ∀ γ ∈ G,
          ∑ S ∈ P,
            (Real.exp (t * (∑ x ∈ S, sign (dot x γ) : ℤ)) +
             Real.exp (-t * (∑ x ∈ S, sign (dot x γ) : ℤ))) ≤
            2 * ((2 ^ n).choose s : ℝ) * (Real.cosh t) ^ s := by
        intro γ hγ
        rw [Finset.sum_add_distrib]
        have h1 := hypergeom_mgf (s := s) hn t (mem_erase.mp hγ).1
        have h2 := hypergeom_mgf (s := s) hn (-t) (mem_erase.mp hγ).1
        rw [Real.cosh_neg] at h2
        linarith
      calc
        ∑ γ ∈ G, ∑ S ∈ P,
            (Real.exp (t * (∑ x ∈ S, sign (dot x γ) : ℤ)) +
             Real.exp (-t * (∑ x ∈ S, sign (dot x γ) : ℤ)))
            ≤ ∑ _γ ∈ G, (2 * ((2 ^ n).choose s : ℝ) * (Real.cosh t) ^ s) :=
              Finset.sum_le_sum hterm
        _ = (P.card : ℝ) * (2 * (G.card : ℝ) * (Real.cosh t) ^ s) := by
              rw [Finset.sum_const, nsmul_eq_mul, hPcard]
              ring
    obtain ⟨S, hSP, hSmin⟩ := Finset.exists_min_image P
      (fun S => ∑ γ ∈ G,
        (Real.exp (t * (∑ x ∈ S, sign (dot x γ) : ℤ)) +
         Real.exp (-t * (∑ x ∈ S, sign (dot x γ) : ℤ))))
      (Finset.card_pos.mp hPpos)
    have hSbound :
        ∑ γ ∈ G,
          (Real.exp (t * (∑ x ∈ S, sign (dot x γ) : ℤ)) +
           Real.exp (-t * (∑ x ∈ S, sign (dot x γ) : ℤ))) ≤
          2 * (G.card : ℝ) * (Real.cosh t) ^ s := by
      have h1 : (P.card : ℝ) *
          (∑ γ ∈ G,
            (Real.exp (t * (∑ x ∈ S, sign (dot x γ) : ℤ)) +
             Real.exp (-t * (∑ x ∈ S, sign (dot x γ) : ℤ)))) ≤
          ∑ T ∈ P, ∑ γ ∈ G,
            (Real.exp (t * (∑ x ∈ T, sign (dot x γ) : ℤ)) +
             Real.exp (-t * (∑ x ∈ T, sign (dot x γ) : ℤ))) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun T hT => hSmin T hT
      exact le_of_mul_le_mul_left (h1.trans hsum_bound) (Nat.cast_pos.mpr hPpos)
    let f : Cube n → Bool := fun x => decide (x ∈ S)
    have hsupp : support f = S := by
      ext x
      simp [support, f]
    have hcard_f : (support f).card = s := by
      rw [hsupp]
      exact (mem_powersetCard.mp hSP).2
    refine ⟨f, hcard_f, fun γ hγ => ?_⟩
    have hγG : γ ∈ G := mem_erase.mpr ⟨hγ, mem_univ _⟩
    have hterm_le :
        Real.exp (t * |(walsh f γ : ℝ)|) ≤
          Real.exp (t * (∑ x ∈ S, sign (dot x γ) : ℤ)) +
            Real.exp (-t * (∑ x ∈ S, sign (dot x γ) : ℤ)) := by
      have hw : (walsh f γ : ℝ) = ((∑ x ∈ S, sign (dot x γ) : ℤ) : ℝ) := by
        simp [walsh, hsupp]
      rw [hw]
      rcases le_total 0 ((∑ x ∈ S, sign (dot x γ) : ℤ) : ℝ) with h0 | h0
      · rw [abs_of_nonneg h0]
        linarith [Real.exp_pos (-t * ((∑ x ∈ S, sign (dot x γ) : ℤ) : ℝ))]
      · rw [abs_of_nonpos h0, mul_neg, ← neg_mul]
        linarith [Real.exp_pos (t * ((∑ x ∈ S, sign (dot x γ) : ℤ) : ℝ))]
    have hsingle :
        Real.exp (t * |(walsh f γ : ℝ)|) ≤
          ((2 : ℝ) ^ (n + 1)) * Real.exp ((s : ℝ) * t ^ 2 / 2) := by
      have hsub := Finset.single_le_sum
        (f := fun γ' => Real.exp (t * (∑ x ∈ S, sign (dot x γ') : ℤ)) +
          Real.exp (-t * (∑ x ∈ S, sign (dot x γ') : ℤ)))
        (fun γ' _ => by positivity) hγG
      have hG_le : 2 * (G.card : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        have h1 : G.card ≤ 2 ^ n := by rw [hGcard]; omega
        have h2 : (G.card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h1
        rw [pow_succ']
        linarith
      have hcosh_le : (Real.cosh t) ^ s ≤ Real.exp ((s : ℝ) * t ^ 2 / 2) := by
        calc
          (Real.cosh t) ^ s ≤ (Real.exp (t ^ 2 / 2)) ^ s :=
            pow_le_pow_left₀ (Real.cosh_pos t).le (cosh_le_exp_sq_div_two ht_nonneg) s
          _ = Real.exp ((s : ℝ) * (t ^ 2 / 2)) := (Real.exp_nat_mul _ s).symm
          _ = Real.exp ((s : ℝ) * t ^ 2 / 2) := by ring_nf
      calc
        Real.exp (t * |(walsh f γ : ℝ)|)
            ≤ 2 * (G.card : ℝ) * (Real.cosh t) ^ s := hterm_le.trans (hsub.trans hSbound)
        _ ≤ ((2 : ℝ) ^ (n + 1)) * Real.exp ((s : ℝ) * t ^ 2 / 2) := by
            gcongr
    have hlog_le :
        t * |(walsh f γ : ℝ)| ≤
          ((n + 1 : ℕ) : ℝ) * Real.log 2 + (s : ℝ) * t ^ 2 / 2 := by
      have := Real.log_le_log (Real.exp_pos _) hsingle
      rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_ne_zero _),
        Real.log_pow, Real.log_exp] at this
      exact this
    have ht_sq : t ^ 2 = 2 * Real.log 2 * ((n + 1 : ℕ) : ℝ) / (s : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hmul_le : |(walsh f γ : ℝ)| ≤ (s : ℝ) * t := by
      have h1 : t * |(walsh f γ : ℝ)| ≤ t * ((s : ℝ) * t) := by
        calc
          t * |(walsh f γ : ℝ)|
              ≤ ((n + 1 : ℕ) : ℝ) * Real.log 2 + (s : ℝ) * t ^ 2 / 2 := hlog_le
          _ = (s : ℝ) * t ^ 2 := by
              rw [ht_sq]; field_simp; ring
          _ = t * ((s : ℝ) * t) := by ring
      exact le_of_mul_le_mul_left h1 ht_pos
    calc
      ((walsh f γ : ℝ)) ^ 2 = |(walsh f γ : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ ((s : ℝ) * t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmul_le 2
      _ = (s : ℝ) ^ 2 * t ^ 2 := mul_pow _ _ 2
      _ = 2 * Real.log 2 * (s : ℝ) * ((n + 1 : ℕ) : ℝ) := by
          rw [ht_sq]; field_simp

private theorem part4 (n s : ℕ) (hn : 0 < n) (hs : s ≤ 2 ^ n) :
    let s' := min s (2 ^ n - s)
    ∃ f : Cube n → Bool, (support f).card = s ∧
      ∀ γ : Cube n, γ ≠ 0 →
        ((walsh f γ : ℝ)) ^ 2 ≤
          2 * Real.log 2 * (s' : ℝ) * ((n + 1 : ℕ) : ℝ) := by
  dsimp only
  rcases le_total s (2 ^ n - s) with h | h
  · rw [min_eq_left h]
    exact exists_small_walsh_of_le_half hn hs
  · rw [min_eq_right h]
    obtain ⟨g, hg_card, hg_bound⟩ :=
      exists_small_walsh_of_le_half hn (Nat.sub_le (2 ^ n) s)
    refine ⟨fnot g, ?_, fun γ hγ => ?_⟩
    · rw [card_support_fnot, hg_card]
      omega
    · rw [walsh_fnot g hγ, Int.cast_neg, neg_sq]
      exact hg_bound γ hγ

end OMA.P_mo_204519_c3

theorem OMA.solution : type_of% @OMA.S_mo_204519_c3.main :=
  ⟨OMA.P_mo_204519_c3.part1,
   OMA.P_mo_204519_c3.part2,
   OMA.P_mo_204519_c3.part3,
   OMA.P_mo_204519_c3.part4⟩
