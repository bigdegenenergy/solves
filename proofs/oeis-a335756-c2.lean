import OMAStatements.S_oeis_a335756_c2

open OMA.S_oeis_a335756_c2

namespace OMA
private theorem f3 {n i j} (h : Reachable n (i,j)) (hi : i ≤ 3) :
    Reachable n (3,j) := by
  by_cases he : i = 3
  · simpa [he] using h
  exact h.tail (Move.fill3 i j (by omega))

private theorem e3 {n i j} (h : Reachable n (i,j)) : Reachable n (0,j) := by
  by_cases he : i = 0
  · simpa [he] using h
  exact h.tail (Move.pour3 i j (by omega))

private theorem fN {n i j} (h : Reachable n (i,j)) (hj : j ≤ n) :
    Reachable n (i,n) := by
  by_cases he : j = n
  · simpa [he] using h
  exact h.tail (Move.fillN i j (by omega))

private theorem eN {n i j} (h : Reachable n (i,j)) : Reachable n (i,0) := by
  by_cases he : j = 0
  · simpa [he] using h
  exact h.tail (Move.pourN i j (by omega))

private theorem up {n j} (h : Reachable n (0,j)) (hj : j + 3 ≤ n) :
    Reachable n (0,j+3) := by
  have H := (f3 h (by omega)).tail (Move.transfer3N (n := n) 3 j (by omega) (by omega))
  simpa [Reachable, min_eq_left (show 3 ≤ n-j by omega)] using H

private theorem down {n j} (h : Reachable n (0,j)) (hj : 3 ≤ j) :
    Reachable n (0,j-3) := by
  have H := h.tail (Move.transferN3 (n := n) 0 j (by omega) (by omega))
  simpa [min_eq_right hj] using e3 H

private theorem zero (n : ℕ) : Reachable n (0,0) := Relation.ReflTransGen.refl

private theorem ladder {n r k : ℕ} (h : Reachable n (0,r)) (hk : r+3*k ≤ n) :
    Reachable n (0,r+3*k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    convert up (ih (by omega)) (by omega) using 2 <;> omega

private theorem residue {n j} (h : Reachable n (0,j)) : Reachable n (0,j%3) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < 3
    · simpa [Nat.mod_eq_of_lt hj] using h
    have H := ih (j-3) (by omega) (down h (by omega))
    rwa [show (j-3)%3 = j%3 by omega] at H

private theorem splitTop {n j} (h : Reachable n (0,j)) (hj : j < n) (hg : n-j ≤ 3) :
    Reachable n (3-(n-j),0) := by
  have H := (f3 h (by omega)).tail (Move.transfer3N (n := n) 3 j (by omega) hj)
  simpa [min_eq_right hg] using eN H

private theorem toBig {n i} (h : Reachable n (i,0)) (hi : 0 < i) (hn : i ≤ n) :
    Reachable n (0,i) := by
  have H := h.tail (Move.transfer3N (n := n) i 0 hi (by omega))
  simpa [Reachable, min_eq_left hn] using H

private theorem allBig {n j} (hd : ¬ 3 ∣ n) (hj : j ≤ n) :
    Reachable n (0,j) := by
  have hn : 0 < n := by omega
  by_cases hs : n = 1
  · have he : j = 0 ∨ j = n := by omega
    rcases he with rfl | rfl
    · exact zero n
    · exact fN (zero _) (by omega)
  have hm : 0 < n%3 := by omega
  have hr := residue (fN (zero n) (Nat.zero_le n))
  have hq := ladder (k := n/3) (zero n) (by omega)
  have ht := splitTop hq (by omega) (by omega)
  have hu := toBig ht (by omega) (by omega)
  have hv : Reachable n (0,j%3) := by
    have he : j%3 = 0 ∨ j%3 = n%3 ∨ j%3 = 3-(n-3*(n/3)) := by omega
    rcases he with he | he | he <;> rw [he]
    · exact zero n
    · exact hr
    · simpa using hu
  convert ladder (k := j/3) hv (by omega) using 2 <;> omega

private theorem smallEnd {n i} (hd : ¬ 3 ∣ n) (hi : i ≤ 3) :
    Reachable n (i,0) := by
  by_cases h0 : i = 0
  · subst i
    exact zero n
  by_cases h3 : i = 3
  · subst i
    exact f3 (zero n) (by omega)
  by_cases hn : i ≤ n
  · have H := (allBig hd hn).tail (Move.transferN3 (n := n) 0 i (by omega) (by omega))
    simpa [Reachable, min_eq_left hi] using H
  · have he : i = 3 - n := by omega
    rw [he]
    simpa using splitTop (zero n) (by omega) (by omega)

private theorem invariant {n s} (h : Reachable n s) :
    s.1 ≤ 3 ∧ s.2 ≤ n ∧ (s.1 = 0 ∨ s.1 = 3 ∨ s.2 = 0 ∨ s.2 = n) ∧
      (3 ∣ n → 3 ∣ s.1 ∧ 3 ∣ s.2) := by
  change Relation.ReflTransGen (Move n) (0,0) s at h
  induction h with
  | refl => simp
  | tail _ step ih =>
    cases step <;> simp only [Prod.fst, Prod.snd] at *
    all_goals obtain ⟨hi,hj,_,hm⟩ := ih
    all_goals
      refine ⟨?_, ?_, ?_, ?_⟩
      · omega
      · omega
      · first | (simp; done) | omega | (simp only [Nat.min_def]; split <;> omega)
      · intro hd
        obtain ⟨hdi, hdj⟩ := hm hd
        constructor <;> first | omega | (simp only [Nat.min_def]; split <;> omega)

private theorem count (n : ℕ) :
    a n = if 3 ∣ n then 10*(n/3)+2 else 2*(n-1) := by
  classical
  let box := (Finset.range 4) ×ˢ (Finset.range (n+1))
  let edges : Finset ℕ := {0,3}
  have hbox (s : ℕ × ℕ) : s ∈ box ↔ s.1 ≤ 3 ∧ s.2 ≤ n := by
    simp [box, Finset.mem_product]
    omega
  have hc (reachable : Finset (ℕ × ℕ))
      (hr : ∀ s, s ∈ reachable ↔ Reachable n s) :
      a n = 4*(n+1) - reachable.card := by
    have hsub : reachable ⊆ box := by
      rintro ⟨i,j⟩ hs
      exact (hbox _).2 ⟨(invariant ((hr _).1 hs)).1, (invariant ((hr _).1 hs)).2.1⟩
    have he : {s : ℕ × ℕ | s.1 ≤ 3 ∧ s.2 ≤ n ∧ ¬ Reachable n s} =
        ↑(box \ reachable) := by
      ext s
      simp [Finset.mem_sdiff, hbox, hr, and_assoc]
    rw [a, he, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hsub]
    simp [box]
  by_cases hd : 3 ∣ n
  · let js := (Finset.range (n/3+1)).map ⟨fun k => 3*k, by intro x y h; change 3*x = 3*y at h; omega⟩
    have hj (j : ℕ) : j ∈ js ↔ j ≤ n ∧ 3 ∣ j := by
      simp only [js, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨k,hk,rfl⟩
        change 3*k ≤ n ∧ 3 ∣ 3*k
        omega
      · intro h
        refine ⟨j/3, by omega, ?_⟩
        change 3*(j/3) = j
        omega
    rw [if_pos hd, hc (edges ×ˢ js)]
    · simp [edges, js, Finset.card_product]
      omega
    · rintro ⟨i,j⟩
      simp only [Finset.mem_product, edges, Finset.mem_insert, Finset.mem_singleton, hj]
      constructor
      · rintro ⟨hi,hj,hm⟩
        have H : Reachable n (0,j) := by
          convert ladder (k := j/3) (zero n) (by omega) using 2 <;> omega
        rcases hi with rfl | rfl
        · exact H
        · exact f3 H (by omega)
      · intro H
        have I := invariant H
        simp only [Prod.fst, Prod.snd] at I
        have D := I.2.2.2 hd
        exact ⟨by omega, I.2.1, D.2⟩
  · let mids : Finset ℕ := {1,2}
    let ends : Finset ℕ := {0,n}
    have hn : n ≠ 0 := by omega
    have hdis : Disjoint (edges ×ˢ Finset.range (n+1)) (mids ×ˢ ends) := by
      rw [Finset.disjoint_left]
      rintro ⟨i,j⟩
      simp [edges, mids, ends, Finset.mem_product]
      omega
    rw [if_neg hd, hc ((edges ×ˢ Finset.range (n+1)) ∪ (mids ×ˢ ends))]
    · rw [Finset.card_union_of_disjoint hdis]
      simp [Finset.card_product, edges, mids, ends, hn, Ne.symm hn]
      omega
    · rintro ⟨i,j⟩
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, edges, mids,
        ends, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨rfl | rfl,hj⟩ | ⟨hi,rfl | rfl⟩)
        · exact allBig hd (by omega)
        · exact f3 (allBig hd (by omega)) (by omega)
        · exact smallEnd hd (by omega)
        · exact fN (smallEnd hd (by omega)) (by omega)
      · intro H
        have I := invariant H
        simp only [Prod.fst, Prod.snd] at I
        omega

private theorem rec (n : ℕ) (h : 5 < n) :
    (a n : ℤ) = 2 * a (n - 3) - a (n - 6) := by
  have h3 : (3 ∣ n-3) ↔ 3 ∣ n := by omega
  have h6 : (3 ∣ n-6) ↔ 3 ∣ n := by omega
  rw [count n, count (n-3), count (n-6)]
  by_cases hd : 3 ∣ n <;> simp only [h3, h6, hd, if_true, if_false] <;> omega

end OMA

open OMA in
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a335756_c2.main := by
  refine ⟨?_, rec⟩
  have he : ((1 - X) ^ 2 * (1 + X + X ^ 2) ^ 2 : PowerSeries ℚ) =
      1 - C (2:ℚ) * X^3 + X^6 := by simp only [map_ofNat]; ring
  have hf : (2 * (1 + X^2 + 4 * X^3 + 3 * X^4 + 2 * X^5) : PowerSeries ℚ) =
    C (2:ℚ) * (1 + X^2 + C (4:ℚ) * X^3 + C (3:ℚ) * X^4 + C (2:ℚ) * X^5) := by
    simp only [map_ofNat]
  rw [he, hf]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mk]
  rw [mul_left_comm (PowerSeries.mk _) (C (2:ℚ))]
  simp only [coeff_C_mul, coeff_C, coeff_mul_X_pow',
    coeff_mk]
  by_cases hn : n < 6
  · interval_cases n <;> norm_num [count]
  · have H := rec n (by omega)
    simp only [if_pos (show 3 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_neg (show n ≠ 0 by omega),
      if_neg (show n-2 ≠ 0 by omega), if_neg (show n-3 ≠ 0 by omega),
      if_neg (show n-4 ≠ 0 by omega), if_neg (show n-5 ≠ 0 by omega),
      ite_self, add_zero, mul_zero]
    exact_mod_cast (show (a n : ℤ) - 2*a (n-3) + a (n-6) = 0 by omega)
