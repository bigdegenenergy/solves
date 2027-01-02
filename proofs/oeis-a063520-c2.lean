import OMAStatements.S_oeis_a063520_c2

open OMA.S_oeis_a063520_c2

private def liftPair (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (n * (p.1 + p.2) / (p.1 * p.2 - n), p)

private def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (3*n+1)) ×ˢ (Finset.range (3*n+1))).filter fun p =>
    0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ (liftPair n p).1 ∧
      (liftPair n p).1 * p.1 * p.2 = n * ((liftPair n p).1 + p.1 + p.2)

private theorem solutions_eq (n : ℕ) (hn : 0 < n) :
    solutions n = ↑((pairs n).image (liftPair n)) := by
  ext ⟨r,s,t⟩
  simp only [solutions, Set.mem_setOf_eq, Finset.coe_image, Set.mem_image]
  constructor
  · rintro ⟨ht, hts, hsr, he⟩
    have hr : 0 < r := by omega
    have hs : 0 < s := by omega
    have hb : s*t ≤ 3*n := by
      apply Nat.le_of_mul_le_mul_left (c := r) _ hr
      calc
        r * (s*t) = n * (r+s+t) := by simpa [Nat.mul_assoc] using he
        _ ≤ n * (3*r) := Nat.mul_le_mul_left _ (by omega)
        _ = r * (3*n) := by ring
    have hs' : s ≤ 3*n := le_trans (by simpa using Nat.mul_le_mul_left s ht) hb
    have hst : n < s*t := by
      by_contra! h
      have h₁ := Nat.mul_le_mul_left r h
      have h₂ : 0 < n * (s+t) := Nat.mul_pos hn (by omega)
      rw [show r*(s*t) = r*s*t by ring, he] at h₁
      nlinarith only [h₁, h₂]
    have hm : r * (s*t-n) = n*(s+t) := by
      rw [Nat.mul_sub, show r*(s*t) = r*s*t by ring, he]
      have hh : n * (r+s+t) = r*n + n*(s+t) := by ring
      omega
    have hq : (liftPair n (s,t)).1 = r := by
      change n*(s+t)/(s*t-n) = r
      rw [← hm, Nat.mul_div_cancel _ (by omega)]
    refine ⟨(s,t), ?_, ?_⟩
    · simp only [pairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      rw [hq]
      exact ⟨⟨by omega, by omega⟩, ht, hts, hsr, he⟩
    · exact Prod.ext hq rfl
  · rintro ⟨⟨s',t'⟩, hp, he⟩
    change (r,s,t) ∈ solutions n
    rw [← he]
    simp only [pairs, Finset.mem_coe, Finset.mem_filter] at hp
    exact hp.2

private theorem count_eq (n : ℕ) (hn : 0 < n) : a n = (pairs n).card := by
  rw [a, solutions_eq n hn, Set.ncard_coe_finset, Finset.card_image_of_injective]
  intro p q h
  exact congrArg Prod.snd h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem small (n : ℕ) (h₁ : 1 ≤ n) (h₂ : n ≤ 12) :
    a n = ([1,3,6,5,8,8,8,14,13,9,14,17] : List ℕ)[n-1]! := by
  rw [count_eq n h₁]
  interval_cases n <;> decide

private theorem eight (n : ℕ) (hn : 0 < n) (xs : List (ℕ × ℕ × ℕ))
    (hlen : xs.length = 8) (hd : xs.Nodup)
    (hm : ∀ p ∈ xs, p ∈ solutions n) : 8 ≤ a n := by
  have h := Set.ncard_le_ncard (s := (↑xs.toFinset : Set (ℕ × ℕ × ℕ)))
    (t := solutions n) (fun p hp => hm p (List.mem_toFinset.mp hp))
    (by rw [solutions_eq n hn]; exact Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, List.toFinset_card_of_nodup hd, hlen] at h

private theorem lower_16 (k : ℕ) : 8 ≤ a (4*k+16) := by
  refine eight _ (by omega) [
    (16*k^2+136*k+288, 4*k+17, 1),
    (8*k^2+70*k+152, 4*k+18, 1),
    (4*k^2+37*k+84, 4*k+20, 1),
    (12*k+50, 6*k+24, 1),
    (8*k+33, 8*k+32, 1),
    (4*k^2+38*k+88, 2*k+9, 2),
    (2*k^2+20*k+48, 2*k+10, 2),
    (k^2+11*k+28, 2*k+12, 2)] rfl ?_ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Prod.mk.injEq, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first | trivial | omega
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp [solutions]
      exact ⟨by decide, by omega, by nlinarith [Nat.zero_le (k^2)], by ring⟩

private theorem lower_14 (k : ℕ) : 8 ≤ a (4*k+14) := by
  refine eight _ (by omega) [
    (16*k^2+120*k+224, 4*k+15, 1),
    (8*k^2+62*k+119, 4*k+16, 1),
    (12*k+44, 6*k+21, 1),
    (8*k+29, 8*k+28, 1),
    (4*k^2+34*k+70, 2*k+8, 2),
    (4*k+16, 4*k+14, 2),
    (4*k+20, 2*k+7, 3),
    (2*k^2+23*k+56, k+4, 4)] rfl ?_ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Prod.mk.injEq, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first | trivial | omega
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp [solutions]
      exact ⟨by decide, by omega, by nlinarith [Nat.zero_le (k^2)], by ring⟩

private theorem lower_15 (k : ℕ) : 8 ≤ a (4*k+15) := by
  refine eight _ (by omega) [
    (16*k^2+128*k+255, 4*k+16, 1),
    (8*k^2+66*k+135, 4*k+17, 1),
    (4*k^2+35*k+75, 4*k+19, 1),
    (12*k+45, 6*k+23, 1),
    (8*k+31, 8*k+30, 1),
    (8*k^2+70*k+150, 2*k+8, 2),
    (4*k+17, 4*k+15, 2),
    (4*k+15, 2*k+9, 3)] rfl ?_ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Prod.mk.injEq, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first | trivial | omega
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp [solutions]
      exact ⟨by decide, by omega, by nlinarith [Nat.zero_le (k^2)], by ring⟩

private theorem lower_13 (k : ℕ) : 8 ≤ a (12*k+13) := by
  refine eight _ (by omega) [
    (144*k^2+336*k+195, 12*k+14, 1),
    (72*k^2+174*k+104, 12*k+15, 1),
    (36*k+39, 18*k+20, 1),
    (24*k+27, 24*k+26, 1),
    (72*k^2+186*k+117, 6*k+7, 2),
    (12*k+15, 12*k+13, 2),
    (24*k^2+74*k+52, 4*k+5, 3),
    (12*k+13, 6*k+8, 3)] rfl ?_ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Prod.mk.injEq, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first | trivial | omega
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp [solutions]
      exact ⟨by decide, by omega, by nlinarith [Nat.zero_le (k^2)], by ring⟩

private theorem lower_17 (k : ℕ) : 8 ≤ a (12*k+17) := by
  refine eight _ (by omega) [
    (144*k^2+432*k+323, 12*k+18, 1),
    (72*k^2+222*k+170, 12*k+19, 1),
    (48*k^2+152*k+119, 12*k+20, 1),
    (24*k^2+82*k+68, 12*k+23, 1),
    (36*k+51, 18*k+26, 1),
    (24*k+35, 24*k+34, 1),
    (72*k^2+234*k+187, 6*k+9, 2),
    (24*k^2+82*k+68, 6*k+10, 2)] rfl ?_ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Prod.mk.injEq, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first | trivial | omega
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp [solutions]
      exact ⟨by decide, by omega, by nlinarith [Nat.zero_le (k^2)], by ring⟩

private theorem lower_21 (k : ℕ) : 8 ≤ a (12*k+21) := by
  refine eight _ (by omega) [
    (144*k^2+528*k+483, 12*k+22, 1),
    (72*k^2+270*k+252, 12*k+23, 1),
    (48*k^2+184*k+175, 12*k+24, 1),
    (24*k^2+98*k+98, 12*k+27, 1),
    (48*k+87, 16*k+28, 1),
    (36*k+63, 18*k+32, 1),
    (30*k+54, 20*k+35, 1),
    (24*k+43, 24*k+42, 1)] rfl ?_ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Prod.mk.injEq, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first | trivial | omega
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp [solutions]
      exact ⟨by decide, by omega, by nlinarith [Nat.zero_le (k^2)], by ring⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a063520_c2.main := by
  have lower (n : ℕ) (hn : 5 ≤ n) : 8 ≤ a n := by
    by_cases hs : n ≤ 12
    · have h := small n (by omega) hs
      interval_cases n <;> simp_all
    · have h : n = 4*((n-16)/4)+16 ∨ n = 4*((n-14)/4)+14 ∨
          n = 4*((n-15)/4)+15 ∨ n = 12*((n-13)/12)+13 ∨
          n = 12*((n-17)/12)+17 ∨ n = 12*((n-21)/12)+21 := by omega
      rcases h with h | h | h | h | h | h
      · rw [h]; exact lower_16 _
      · rw [h]; exact lower_14 _
      · rw [h]; exact lower_15 _
      · rw [h]; exact lower_13 _
      · rw [h]; exact lower_17 _
      · rw [h]; exact lower_21 _
  refine ⟨?_, lower, ?_⟩
  · simp [List.range_succ, small]
  · intro n hn
    by_cases h : 5 ≤ n
    · have := lower n h
      omega
    · have hs := small n hn (by omega)
      interval_cases n <;> simp_all
