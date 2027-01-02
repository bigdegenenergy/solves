import OMAStatements.S_mo_311566_c2

open OMA.S_mo_311566_c2
open Finset Matrix
open scoped BigOperators

private lemma hneg {m : ℤ} (hm : m < 0) : h m = 0 := by simp [h, not_le.mpr hm]

private lemma hstep (m : ℤ) (n : ℕ) (hm : m ≤ n) :
    (m : Sym) * h m = ∑ k ∈ Icc 1 n, p k * h (m - k) := by
  by_cases hp : 0 < m
  · let a := m.toNat
    have ha : (a : ℤ) = m := Int.toNat_of_nonneg hp.le
    have han : a ≤ n := by omega
    obtain ⟨t, ht⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
    rw [← sum_subset (s₁ := Icc 1 a) (Icc_subset_Icc_right han)]
    · have he : h m = complete a := by simp [h, hp.le, a]
      rw [he, ht, complete]
      have hc : (m : Sym) = MvPolynomial.C (↑(t + 1) : ℚ) := by
        rw [← ha, ht, Int.cast_natCast]
        exact (map_natCast (MvPolynomial.C : ℚ →+* Sym) (t + 1)).symm
      rw [hc, ← mul_assoc, ← map_mul (MvPolynomial.C : ℚ →+* Sym), mul_inv_cancel₀ (by positivity), map_one, one_mul]
      apply sum_congr rfl
      intro k hk
      have hk' := mem_Icc.mp hk
      have hz : 0 ≤ m - (k : ℤ) := by omega
      have ht' : (m - (k : ℤ)).toNat = t + 1 - k := by omega
      rw [h, if_pos hz, ht', if_pos (show 0 < k by omega)]
    · intro k hk hka
      have := mem_Icc.mp hk
      have : a < k := by by_contra! hh; exact hka (mem_Icc.mpr ⟨by omega, hh⟩)
      rw [hneg (by omega), mul_zero]
  · have hh : ∑ k ∈ Icc 1 n, p k * h (m - k) = 0 := by
      apply sum_eq_zero
      intro k hk
      have := (mem_Icc.mp hk).1
      rw [hneg (by omega), mul_zero]
    rw [hh]
    rcases lt_or_eq_of_le (le_of_not_gt hp) with hn | hz
    · rw [hneg hn, mul_zero]
    · simp [hz]

private lemma prodstep {d n : ℕ} (u : Fin d → ℤ) (hu : ∑ i, u i = n) :
    (n : Sym) * ∏ i, h (u i) =
      ∑ k ∈ Icc 1 n, p k * ∑ j, ∏ i, h (if i = j then u i - k else u i) := by
  classical
  rw [← Int.cast_natCast, ← hu, Int.cast_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm (s := Icc 1 n)]
  apply sum_congr rfl
  intro j hj
  by_cases hz : ∃ i, i ≠ j ∧ u i < 0
  · obtain ⟨i, hij, hi⟩ := hz
    rw [prod_eq_zero (mem_univ i) (hneg hi), mul_zero]
    symm
    apply sum_eq_zero
    intro k hk
    rw [prod_eq_zero (mem_univ i) (by simp [hij, hneg hi]), mul_zero]
  · have hn : u j ≤ n := by
      rw [← hu, ← add_sum_erase _ _ hj]
      exact le_add_of_nonneg_right (sum_nonneg fun i hi => by
        have hij := (mem_erase.mp hi).1
        exact le_of_not_gt fun hh => hz ⟨i, hij, hh⟩)
    rw [← mul_prod_erase _ _ hj, ← mul_assoc, hstep _ _ hn, sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [← mul_prod_erase _ _ hj, mul_assoc]
    congr 1
    simp only [if_pos]
    congr 1
    apply prod_congr rfl
    intro i hi
    simp [(mem_erase.mp hi).1]

private lemma detstep {d n : ℕ} (b : Fin d → ℤ)
    (hb : ∑ i, (b i - stair i) = n) :
    (n : Sym) * (jt b).det =
      ∑ k ∈ Icc 1 n, p k * ∑ j, (jt (Function.update b j (b j - k))).det := by
  classical
  simp only [Matrix.det_apply', mul_sum]
  simp_rw [sum_comm (s := (univ : Finset (Fin d)))
    (t := (univ : Finset (Equiv.Perm (Fin d))))]
  rw [sum_comm (s := Icc 1 n)]
  apply sum_congr rfl
  intro σ hσ
  have hs : ∑ i, (b i - stair (σ i)) = (n : ℤ) := by
    simpa only [sum_sub_distrib, Equiv.sum_comp] using hb
  rw [← mul_assoc, mul_comm (n : Sym) _, mul_assoc]
  change _ * ((n : Sym) * ∏ i, h (b i - stair (σ i))) = _
  rw [prodstep _ hs]
  simp only [mul_sum]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro j hj
  rw [mul_left_comm]
  congr 2
  apply prod_congr rfl
  intro i hi
  by_cases hij : i = j
  · subst i
    simp only [Function.update_self, if_pos rfl, if_true, jt, Matrix.of_apply]
    congr 1
    ring
  · simp [jt, Function.update_of_ne hij, hij]

private lemma slide {d : ℕ} (b c : Fin d → ℤ) (i j : Fin d) (x : ℤ)
    (hij : i ≤ j)
    (hc : ∀ r, c r = if r = j then x else
      if hr : i ≤ r ∧ r < j then b ⟨r.val + 1, by omega⟩ else b r) :
    (jt (Function.update b i x)).det =
      (-1 : Sym) ^ (j.val - i.val) * (jt c).det := by
  classical
  induction hi : j.val - i.val generalizing b i c with
  | zero =>
    have he : i = j := Fin.ext (by omega)
    subst j
    have hfun : Function.update b i x = c := by
      funext r
      rw [hc]
      by_cases hr : r = i
      · simp [hr]
      · simp [hr, Function.update_of_ne, show ¬ (i ≤ r ∧ r < i) by omega]
    rw [hfun, pow_zero, one_mul]
  | succ m ih =>
    let q : Fin d := ⟨i.val + 1, by omega⟩
    have hq : q ≤ j := by change i.val + 1 ≤ j.val; omega
    have hqi : q ≠ i := by intro he; have := congrArg Fin.val he; change i.val + 1 = i.val at this; omega
    let b' := Function.update b i (b q)
    have hswap : Function.update b' q x = Function.update b i x ∘ Equiv.swap i q := by
      funext r
      rcases eq_or_ne r i with rfl | hri
      · simp [b', Function.update_of_ne hqi, Ne.symm hqi]
      rcases eq_or_ne r q with rfl | hrq
      · simp [b', hqi]
      simp [b', Function.update_of_ne, hri, hrq, Equiv.swap_apply_of_ne_of_ne]
    have hdet (y : Fin d → ℤ) :
        (jt (y ∘ Equiv.swap i q)).det = (-1 : Sym) * (jt y).det := by
      change ((jt y).submatrix id (Equiv.swap i q)).det = _
      rw [Matrix.det_permute', Equiv.Perm.sign_swap (Ne.symm hqi)]
      simp
    have hz : b' i = b q := by simp [b']
    have hh' : (jt (Function.update b' q x)).det = (-1 : Sym) ^ m * (jt c).det := by
      apply ih b' c (i := q) hq
      · intro r
        rw [hc]
        by_cases hr : r = j
        · simp [hr]
        by_cases hri : r = i
        · subst r
          simp [hr, show i < j by omega, hz, q, show ¬ q ≤ i by
            change ¬ i.val + 1 ≤ i.val; omega]
        have hv : r.val ≠ i.val := fun h => hri (Fin.ext h)
        have he : (i ≤ r ∧ r < j) ↔ (q ≤ r ∧ r < j) := by
          change (i.val ≤ r.val ∧ r.val < j.val) ↔ (i.val + 1 ≤ r.val ∧ r.val < j.val)
          omega
        have hf : ∀ hr : q ≤ r ∧ r < j,
            (⟨r.val + 1, by omega⟩ : Fin d) ≠ i := by
          intro hr hh
          have he := congrArg Fin.val hh
          have hqr : i.val + 1 ≤ r.val := hr.1
          change r.val + 1 = i.val at he
          omega
        simp only [hr, if_false, he]
        split <;> simp_all [b', Function.update_of_ne]
      · change j.val - (i.val + 1) = m
        omega
    rw [hswap, hdet] at hh'
    rw [pow_succ']
    linear_combination -hh'

private lemma hookterm {d : ℕ} (l : Fin d → ℤ) (hl : Antitone l)
    (hn : ∀ r, 0 ≤ l r) (k : ℕ) (hk : 0 < k) (i : Fin d) :
    (jt (Function.update (l + stair) i ((l + (stair : Fin d → ℤ)) i - k))).det =
      if i ∈ rimHooks l k then
        (-1 : Sym) ^ ((lastRow l i k).val - i.val) * schur (removeHook l i k) else 0 := by
  classical
  let b := l + stair
  let x := b i - (k : ℤ)
  let j := lastRow l i k
  change (jt (Function.update b i x)).det = _
  have rem (r : Fin d) : remaining l i k r = x - stair r := by
    simp [remaining, x, b, stair, Pi.add_apply]
    ring
  let s := insert i (univ.filter fun r => remaining l i k r < l r)
  have hj : j ∈ s := max'_mem _ _
  have hij : i ≤ j := le_max' _ _ (mem_insert_self _ _)
  have hlt : x < b j := by
    rcases mem_insert.mp hj with h | h
    · rw [h]
      dsimp [x]
      omega
    · have hh := (mem_filter.mp h).2
      rw [rem] at hh
      simpa [b, Pi.add_apply, sub_lt_iff_lt_add] using hh
  have hge (r : Fin d) (hr : j < r) : b r ≤ x := by
    by_contra! hh
    have hm : r ∈ s := mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, by
      rw [rem]
      change x < l r + stair r at hh
      omega⟩)
    have := le_max' _ _ hm
    exact (not_le_of_gt hr) this
  split_ifs with hv
  · apply slide b (removeHook l i k + stair) i j x hij
    intro r
    by_cases hr : r = j
    · subst r
      simp [removeHook, j, rem]
    by_cases hh : i ≤ r ∧ r < j
    · simp [removeHook, ← show j = lastRow l i k from rfl, hr, hh, b, stair]
      ring
    · simp [removeHook, ← show j = lastRow l i k from rfl, hr, hh, b]
  · by_cases hx : x < 0
    · apply det_eq_zero_of_column_eq_zero i
      intro r
      change h (Function.update b i x i - stair r) = 0
      rw [Function.update_self]
      apply hneg
      have := r.isLt
      simp only [stair]
      omega
    · by_contra hd
      have hu (r : Fin d) (hr : j < r) : b r < x := by
        refine lt_of_le_of_ne (hge r hr) ?_
        intro he
        have hir : r ≠ i := ne_of_gt (hij.trans_lt hr)
        apply hd
        apply det_zero_of_column_eq hir
        intro t
        simp [jt, Function.update_of_ne hir, he]
      have habove : ∀ r, j < r → l r ≤ x - stair j := by
        intro r hr
        let q : Fin d := ⟨j.val + 1, by omega⟩
        have hq : j < q := by change j.val < j.val + 1; omega
        have hqr : q ≤ r := by change j.val + 1 ≤ r.val; omega
        have h1 := hl hqr
        have h2 := hu q hq
        change l q + stair q < x at h2
        have he : stair q = stair j - 1 := by simp [stair, q]; omega
        omega
      have hnon : 0 ≤ x - stair j := by
        by_cases hjd : j.val + 1 < d
        · let q : Fin d := ⟨j.val + 1, hjd⟩
          exact (hn q).trans (habove q (by change j.val < j.val + 1; omega))
        · have := j.isLt
          simp only [stair]
          omega
      apply hv
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change 0 ≤ remaining l i k j ∧ remaining l i k j < l j ∧ _
      rw [rem]
      exact ⟨hnon, by change x < l j + stair j at hlt; omega, habove⟩

theorem OMA.solution : type_of% @OMA.S_mo_311566_c2.main := by
  intro d n l hl hn hs
  classical
  unfold schur at ⊢
  rw [detstep _ (by simpa [Pi.add_apply] using hs)]
  apply sum_congr rfl
  intro k hk
  congr 1
  simp_rw [hookterm l hl hn k (Nat.succ_le_iff.mp (mem_Icc.mp hk).1)]
  simp only [schur, rimHooks, mem_filter, mem_univ, true_and, sum_filter]
