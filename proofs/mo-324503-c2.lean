import OMAStatements.S_mo_324503_c2

open OMA.S_mo_324503_c2 Finset

private theorem telescope (i j l m : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hl : 1 ≤ l) :
    (∏ k ∈ Icc l (l + m), cellWeight (i + j + k)) =
      ((i : ℚ) + j + (l + m : ℕ) - 1) / ((i : ℚ) + j + l - 2) := by
  induction m with
  | zero => simp [cellWeight, Nat.cast_add]
  | succ m ih =>
    have hset : Icc l (l + (m + 1)) = insert (l + (m + 1)) (Icc l (l + m)) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : l + (m + 1) ∉ Icc l (l + m) := by simp [mem_Icc]
    have hpos : (0 : ℚ) < i + j + (l + m : ℕ) - 1 := by
      have hn : 1 < i + j + (l + m) := by omega
      exact sub_pos.mpr (by exact_mod_cast hn)
    rw [hset, prod_insert hnot, ih]
    simp only [cellWeight, Nat.cast_add, Nat.cast_one]
    have hp : (i : ℚ) + j + (l + (m + 1) : ℕ) - 2 =
        (i : ℚ) + j + (l + m : ℕ) - 1 := by push_cast; ring
    push_cast at hp hpos
    rw [hp]
    field_simp

private theorem expand (n : ℕ) (J : ℕ → ℕ) (L : ℕ → ℕ → ℕ) (w : ℕ → ℚ) :
    weighted ((boxCells n).filter fun p => J p.1 ≤ p.2.1 ∧ L p.1 p.2.1 ≤ p.2.2) w =
      ∏ i ∈ Icc 1 n, ∏ j ∈ Icc 1 n with J i ≤ j,
        ∏ k ∈ Icc 1 n with L i j ≤ k, w (i + j + k) := by
  classical
  unfold weighted boxCells
  rw [prod_filter, prod_product]
  apply prod_congr rfl
  intro i hi
  rw [prod_product, prod_filter]
  apply prod_congr rfl
  intro j hj
  by_cases h : J i ≤ j <;> simp [h, level, prod_filter]

private theorem interval (n l : ℕ) (hl : 1 ≤ l) :
    ((Icc 1 n).filter fun k => l ≤ k) = Icc l n := by
  ext k
  simp only [mem_filter, mem_Icc]
  omega

private theorem closed (n i j l : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hl : 1 ≤ l) (hn : l ≤ n) :
    (∏ k ∈ Icc l n, cellWeight (i + j + k)) =
      ((i : ℚ) + j + n - 1) / ((i : ℚ) + j + l - 2) := by
  simpa only [Nat.add_sub_of_le hn] using telescope i j l (n - l) hi hj hl

private def rotate (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (p.2.1, p.2.2, p.1)

theorem OMA.solution : type_of% @OMA.S_mo_324503_c2.main := by
  intro n
  classical
  have hs : symCells n = (boxCells n).filter (fun p => 1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2) := by
    ext p
    simp only [symCells, boxCells, mem_filter, mem_product, mem_Icc]
    omega
  have ht : totalCells n = (boxCells n).filter (fun p => p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2) := by
    ext p
    simp only [totalCells, symCells, mem_filter]
    tauto
  have hc : compCells n = (boxCells n).filter (fun p => p.1 ≤ p.2.1 ∧ p.1 + 1 ≤ p.2.2) := by
    ext p
    simp only [compCells, mem_filter]
    exact and_congr_right fun _ => and_congr_right fun _ => Nat.add_one_le_iff.symm
  have hs' : SPP n = weighted (symCells n) cellWeight := by
    rw [hs, expand n (fun _ => 1) (fun _ j => j)]
    unfold SPP
    apply prod_congr rfl
    intro i hi
    rw [interval n 1 (by omega)]
    apply prod_congr rfl
    intro j hj
    rw [mem_Icc] at hi hj
    rw [interval n j hj.1, closed n i j j hi.1 hj.1 hj.1 hj.2]
  have ht' : TSPP n = weighted (totalCells n) cellWeight := by
    rw [ht, expand n (fun i => i) (fun _ j => j)]
    unfold TSPP
    apply prod_congr rfl
    intro i hi
    rw [mem_Icc] at hi
    rw [interval n i hi.1]
    apply prod_congr rfl
    intro j hj
    rw [mem_Icc] at hj
    have hj' : 1 ≤ j := by omega
    rw [interval n j hj', closed n i j j hi.1 hj' hj' hj.2]
  have hc' : TSSCPP2 n = weighted (compCells n) cellWeight := by
    rw [hc, expand n (fun i => i) (fun i _ => i + 1)]
    unfold TSSCPP2
    apply prod_congr rfl
    intro i hi
    rw [mem_Icc] at hi
    rw [interval n i hi.1]
    apply prod_congr rfl
    intro j hj
    rw [mem_Icc] at hj
    have hil : 1 ≤ i + 1 := by omega
    rw [interval n (i + 1) hil]
    by_cases h : i + 1 ≤ n
    · rw [closed n i j (i + 1) hi.1 (by omega) hil h]
      push_cast
      ring
    · have he : Icc (i + 1) n = ∅ := by
        ext k
        simp only [mem_Icc, notMem_empty, iff_false]
        omega
      have hi' : i = n := by omega
      rw [he, prod_empty, hi']
      rw [div_self]
      have hp : (1 : ℚ) < (n : ℚ) + j + n := by
        exact_mod_cast (show 1 < n + j + n by omega)
      exact ne_of_gt (sub_pos.mpr hp)
  have hmap (p : ℕ × ℕ × ℕ) :
      p ∈ symCells n \ totalCells n ↔ rotate p ∈ compCells n := by
    rcases p with ⟨a, b, c⟩
    simp only [symCells, totalCells, compCells, boxCells, rotate, mem_sdiff,
      mem_filter, mem_product, mem_Icc]
    omega
  have hlevel (p : ℕ × ℕ × ℕ) : level (rotate p) = level p := by
    simp only [rotate, level]
    omega
  have hsurj (q : ℕ × ℕ × ℕ) (hq : q ∈ compCells n) :
      ∃ p ∈ symCells n \ totalCells n, rotate p = q :=
    ⟨(q.2.2, q.1, q.2.1), (hmap _).mpr hq, rfl⟩
  have hw (w : ℕ → ℚ) : weighted (symCells n) w =
      weighted (totalCells n) w * weighted (compCells n) w := by
    unfold weighted
    have he : weighted (symCells n \ totalCells n) w = weighted (compCells n) w := by
      unfold weighted
      exact prod_bij (fun p _ => rotate p) (fun p hp => (hmap p).mp hp)
        (by rintro ⟨a,b,c⟩ _ ⟨d,e,f⟩ _ h; simpa [rotate, Prod.mk.injEq, and_assoc, and_left_comm, and_comm] using h)
        (fun q hq => by obtain ⟨p, hp, e⟩ := hsurj q hq; exact ⟨p, hp, e⟩) (fun p _ => congrArg w (hlevel p).symm)
    change _ = _ * weighted (compCells n) w
    rw [← he]
    exact (mul_comm _ _).trans (prod_sdiff (filter_subset _ _)) |>.symm
  exact ⟨by rw [hs', ht', hc', hw], hs', ht', hc',
    ⟨rotate, ⟨fun p hp => (hmap p).mp hp,
      by rintro ⟨a,b,c⟩ _ ⟨d,e,f⟩ _ h; simpa [rotate, Prod.mk.injEq, and_assoc, and_left_comm, and_comm] using h,
      hsurj⟩, fun p _ => hlevel p⟩, hw⟩
