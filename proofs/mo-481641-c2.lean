import OMAStatements.S_mo_481641_c2

open OMA.S_mo_481641_c2
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_481641_c2.main := by
  classical
  intro k hk
  let n : ℝ := (k : ℝ) + 1
  have hn : 0 < n := by dsimp [n]; positivity
  have hc : (Fintype.card (Index k) : ℝ) = n := by simp [Index, n]
  let V : Index k → Index k → Point k :=
    fun i a b => if a = i then 1 / n else if a = b then 1 else 0
  have hm (i : Index k) (w : Point k) (b : Index k) :
      mix (V i) w b = w i / n + (if b = i then 0 else w b) := by
    unfold mix
    calc
      _ = ∑ a, ((if a = i then w i / n else 0) +
          (if b = i then 0 else if a = b then w b else 0)) := by
        apply Finset.sum_congr rfl
        intro a ha
        by_cases h : b = i
        · subst b
          by_cases e : a = i <;> simp [V, e, div_eq_mul_inv]
        · by_cases e : a = i
          · subst a
            simp [V, h, Ne.symm h, div_eq_mul_inv]
          · by_cases f : a = b
            · subst a
              simp [V, h]
            · simp [V, e, f, h]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        by_cases h : b = i <;> simp [h]
  have hs (i : Index k) (x : Point k) :
      (∑ a, (if a = i then n * x i else x a - x i)) = ∑ a, x a := by
    calc
      _ = ∑ a, (x a - x i + if a = i then n * x i else 0) := by
        apply Finset.sum_congr rfl
        intro a ha
        by_cases h : a = i
        · subst a
          simp
        · simp [h]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp [n]
  have hinv (i : Index k) (w : Point k) (a : Index k) :
      (if a = i then n * mix (V i) w i else mix (V i) w a - mix (V i) w i) =
        w a := by
    by_cases h : a = i
    · subst a
      simp [hm]
      field_simp [hn.ne']
    · simp [hm, h]
  have hface (i : Index k) (s : Set (Index k)) (x : Point k) :
      x ∈ face (V i) s ↔ InDelta x ∧ (∀ a, x i ≤ x a) ∧
        (∀ a, a ∉ s → (if a = i then n * x i else x a - x i) = 0) := by
    let w : Point k := fun a => if a = i then n * x i else x a - x i
    change (∃ u, InDelta u ∧ (∀ a, a ∉ s → u a = 0) ∧ mix (V i) u = x) ↔ _
    constructor
    · rintro ⟨u, ⟨hu, hsu⟩, huz, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro a
        rw [hm]
        split_ifs <;> linarith [div_nonneg (hu i) hn.le, hu a]
      · rw [← hs i (mix (V i) u)]
        simpa only [hinv] using hsu
      · intro a
        rw [hm, hm]
        by_cases h : a = i <;> simp [h, hu a]
      · intro a ha
        rw [hinv]
        exact huz a ha
    · rintro ⟨⟨hx, hsx⟩, hmin, hz⟩
      refine ⟨w, ⟨?_, (hs i x).trans hsx⟩, hz, ?_⟩
      · intro a
        by_cases h : a = i
        · simpa [w, h] using mul_nonneg hn.le (hx i)
        · simpa [w, h] using sub_nonneg.mpr (hmin a)
      · funext a
        by_cases h : a = i
        · subst a
          simp [hm, w, hn.ne']
        · simp [hm, w, h, hn.ne']
  have hu (i : Index k) (x : Point k) :
      x ∈ face (V i) Set.univ ↔ InDelta x ∧ ∀ a, x i ≤ x a := by
    rw [hface]
    simp
  have hf (i j : Index k) (h : i ≠ j) (x : Point k) :
      x ∈ face (V i) {j}ᶜ ↔ InDelta x ∧ (∀ a, x i ≤ x a) ∧ x j = x i := by
    rw [hface]
    simp [Ne.symm h, sub_eq_zero]
  refine ⟨V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i u w h
    funext a
    rw [← hinv i u a, ← hinv i w a, h]
  · intro x
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
      exact ⟨i, (hu i x).2 ⟨hx, fun a => hi a (Finset.mem_univ a)⟩⟩
    · rintro ⟨i, hi⟩
      exact ((hu i x).1 hi).1
  · intro i j hij
    have hji := Ne.symm hij
    refine ⟨?_, ?_, ?_⟩
    · let x : Point k := fun a => if a = j then 1 else 0
      have hx : InDelta x := ⟨fun a => by dsimp [x]; split_ifs <;> norm_num,
        by simp [x]⟩
      have hi : x ∈ face (V i) Set.univ := (hu i x).2
        ⟨hx, fun a => by dsimp [x]; simp [hij, apply_ite]⟩
      intro e
      rw [e] at hi
      have hh := ((hu j x).1 hi).2 i
      norm_num [x, hij] at hh
    · ext x
      change (x ∈ face (V i) Set.univ ∧ x ∈ face (V j) Set.univ) ↔ _
      rw [hu, hu, hf i j hij]
      constructor
      · rintro ⟨⟨hx, hi⟩, _, hj⟩
        exact ⟨hx, hi, le_antisymm (hj i) (hi j)⟩
      · rintro ⟨hx, hi, h⟩
        exact ⟨⟨hx, hi⟩, hx, h ▸ hi⟩
    · ext x
      rw [hf i j hij, hf j i hji]
      constructor
      · rintro ⟨hx, hi, h⟩
        exact ⟨hx, h ▸ hi, h.symm⟩
      · rintro ⟨hx, hj, h⟩
        exact ⟨hx, h ▸ hj, h.symm⟩
  · intro σ i a b
    simp [V]
  · intro i j
    refine ⟨Equiv.swap i j, fun a b => ?_⟩
    have e : Equiv.swap i j i = j := Equiv.swap_apply_left i j
    calc
      _ = V (Equiv.swap i j i) (Equiv.swap i j a) (Equiv.swap i j b) := by rw [e]
      _ = _ := by simp only [V, (Equiv.swap i j).injective.eq_iff]
  · intro i a b hab
    have edge (c : Index k) (h : c ≠ i) :
        sqLen (V i i) (V i c) = 1 - 1 / n := by
      unfold sqLen
      calc
        _ = ∑ j : Index k, ((1 / n)^2 + if c = j then 1 - 2 / n else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          by_cases e : c = j
          · subst j
            simp [V, h]
            ring
          · simp [V, h, e]
        _ = _ := by
          rw [Finset.sum_add_distrib]
          simp [hc, eq_comm]
          field_simp
          ring
    have symm (x y : Point k) : sqLen x y = sqLen y x := by
      unfold sqLen
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have bound : (if k = 1 then (1 : ℝ)/2 else 2/3) ≤ 1 - 1/n ∧
        1 - 1/n ≤ 2 := by
      refine ⟨?_, by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hn.le]⟩
      split_ifs with h
      · subst k
        norm_num [n]
      · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
        have hd : 1 / n ≤ 1 / 3 := (div_le_div_iff_of_pos_left (by norm_num) hn
          (by norm_num)).2 (by dsimp [n]; linarith)
        linarith
    by_cases ha : a = i
    · subst a
      rw [edge b hab.symm]
      exact bound
    by_cases hb : b = i
    · subst b
      rw [symm, edge a ha]
      exact bound
    have he : sqLen (V i a) (V i b) = 2 := by
      unfold sqLen
      calc
        _ = ∑ j : Index k, ((if a = j then (1 : ℝ) else 0) +
            (if b = j then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro j hj
          by_cases e : a = j
          · subst j
            norm_num [V, ha, hb, hab.symm]
          · by_cases f : b = j
            · subst j
              norm_num [V, ha, hb, e]
            · norm_num [V, ha, hb, e, f]
        _ = _ := by rw [Finset.sum_add_distrib]; norm_num [eq_comm]
    rw [he]
    split_ifs <;> norm_num
