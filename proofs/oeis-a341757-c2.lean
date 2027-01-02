import OMAStatements.S_oeis_a341757_c2

open OMA.S_oeis_a341757_c2

namespace OMA.P_oeis_a341757_c2

instance decGood : DecidablePred good := fun k =>
  decidable_of_iff (∃ d ∈ Nat.digits 10 (2 * k + 1),
      (d ∈ Nat.digits 10 k ∨ d ∈ Nat.digits 10 (k + 1)))
    ⟨fun ⟨d, h1, h2⟩ => ⟨d, h2, h1⟩, fun ⟨d, h1, h2⟩ => ⟨d, h2, h1⟩⟩

/-- `P` followed by `m` digits `d`. -/
def rep (P d : ℕ) : ℕ → ℕ
  | 0 => P
  | m + 1 => 10 * rep P d m + d

lemma rep_val (P d m : ℕ) : 9 * rep P d m + d = (9 * P + d) * 10 ^ m := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    have : (9 * P + d) * 10 ^ (m + 1) = 10 * ((9 * P + d) * 10 ^ m) := by ring
    rw [this, ← ih, rep]; ring

lemma rep_pos (P d m : ℕ) (hP : 0 < P) : 0 < rep P d m := by
  induction m with
  | zero => simpa [rep] using hP
  | succ m ih => rw [rep]; omega

lemma dig_snoc (x d : ℕ) (hx : 0 < x) (hd : d < 10) :
    Nat.digits 10 (10 * x + d) = d :: Nat.digits 10 x := by
  rw [add_comm]
  exact Nat.digits_add 10 (by norm_num) d x hd (Or.inr hx.ne')

lemma dig_rep (P d : ℕ) (hP : 0 < P) (hd : d < 10) (m e : ℕ)
    (he : e ∈ Nat.digits 10 (rep P d m)) : e = d ∨ e ∈ Nat.digits 10 P := by
  induction m with
  | zero => exact Or.inr he
  | succ m ih =>
    rw [rep, dig_snoc _ _ (rep_pos P d m hP) hd, List.mem_cons] at he
    rcases he with h | h
    · exact Or.inl h
    · exact ih h

lemma rep_two (P d m : ℕ) : 2 * rep P d m = rep (2 * P) (2 * d) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rep, rep, ← ih]; ring

lemma rep_two' (P d m : ℕ) (hd : 5 ≤ d) : 2 * rep P d m + 1 = rep (2 * P + 1) (2 * d - 9) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rep, rep, ← ih]; omega

lemma bad_lo (P d m : ℕ) (hP : 0 < P) (hd : d ≤ 4)
    (h : ∀ e ∈ d :: (d + 1) :: Nat.digits 10 P,
      e ∉ (2 * d) :: (2 * d + 1) :: Nat.digits 10 (2 * P)) : ¬ good (rep P d (m + 1)) := by
  rintro ⟨e, h1, h2⟩
  have e2 : 2 * rep P d (m + 1) + 1 = 10 * rep (2 * P) (2 * d) m + (2 * d + 1) := by
    rw [← rep_two, rep]; ring
  have e1 : rep P d (m + 1) + 1 = 10 * rep P d m + (d + 1) := by rw [rep]; ring
  rw [e2, dig_snoc _ _ (rep_pos _ _ m (by omega)) (by omega), List.mem_cons] at h2
  rw [e1, dig_snoc _ _ (rep_pos _ _ m hP) (by omega), List.mem_cons] at h1
  refine h e ?_ ?_
  · rcases h1 with h1 | h1 | h1
    · rcases dig_rep P d hP (by omega) _ _ h1 with h | h <;> simp [h]
    · simp [h1]
    · rcases dig_rep P d hP (by omega) _ _ h1 with h | h <;> simp [h]
  · rcases h2 with h2 | h2
    · simp [h2]
    · rcases dig_rep (2 * P) (2 * d) (by omega) (by omega) _ _ h2 with h | h
      · simp [h]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

lemma bad_hi (P d m : ℕ) (hP : 0 < P) (hd : 5 ≤ d) (hd' : d ≤ 8)
    (h : ∀ e ∈ d :: (d + 1) :: Nat.digits 10 P,
      e ∉ (2 * d - 9) :: Nat.digits 10 (2 * P + 1)) : ¬ good (rep P d (m + 1)) := by
  rintro ⟨e, h1, h2⟩
  have e1 : rep P d (m + 1) + 1 = 10 * rep P d m + (d + 1) := by rw [rep]; ring
  rw [rep_two' _ _ _ hd] at h2
  rw [e1, dig_snoc _ _ (rep_pos _ _ m hP) (by omega), List.mem_cons] at h1
  refine h e ?_ ?_
  · rcases h1 with h1 | h1 | h1
    · rcases dig_rep P d hP (by omega) _ _ h1 with h | h <;> simp [h]
    · simp [h1]
    · rcases dig_rep P d hP (by omega) _ _ h1 with h | h <;> simp [h]
  · rcases dig_rep (2 * P + 1) (2 * d - 9) (by omega) (by omega) _ _ h2 with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ h

lemma bad_lo0 (P d m : ℕ) (hP : 0 < P) (hd : d ≤ 4)
    (h : ∀ e ∈ d :: (d + 1) :: Nat.digits 10 P,
      e ∉ (2 * d) :: (2 * d + 1) :: Nat.digits 10 (2 * P)) (h0 : ¬ good P) :
    ¬ good (rep P d m) := by
  cases m with
  | zero => exact h0
  | succ m => exact bad_lo P d m hP hd h

lemma bad_hi0 (P d m : ℕ) (hP : 0 < P) (hd : 5 ≤ d) (hd' : d ≤ 8)
    (h : ∀ e ∈ d :: (d + 1) :: Nat.digits 10 P,
      e ∉ (2 * d - 9) :: Nat.digits 10 (2 * P + 1)) (h0 : ¬ good P) :
    ¬ good (rep P d m) := by
  cases m with
  | zero => exact h0
  | succ m => exact bad_hi P d m hP hd hd' h

/-- The number before `94…4` is bad. -/
lemma bad_r1 (m : ℕ) : ¬ good (10 * rep 9 4 m + 3) := by
  rintro ⟨e, h1, h2⟩
  have e2 : 2 * (10 * rep 9 4 m + 3) + 1 = 10 * rep 18 8 m + 7 := by
    have := rep_two 9 4 m
    norm_num at this
    omega
  rw [e2, dig_snoc _ _ (rep_pos _ _ m (by norm_num)) (by norm_num), List.mem_cons] at h2
  rw [show 10 * rep 9 4 m + 3 + 1 = 10 * rep 9 4 m + 4 by ring,
    dig_snoc _ _ (rep_pos _ _ m (by norm_num)) (by norm_num),
    dig_snoc _ _ (rep_pos _ _ m (by norm_num)) (by norm_num), List.mem_cons, List.mem_cons] at h1
  have a1 : e = 7 ∨ e = 8 ∨ e = 1 := by
    rcases h2 with h | h
    · simp [h]
    · have := dig_rep 18 8 (by norm_num) (by norm_num) _ _ h
      norm_num at this
      omega
  have a2 : e = 3 ∨ e = 4 ∨ e = 9 := by
    rcases h1 with (h | h) | (h | h)
    · simp [h]
    · have := dig_rep 9 4 (by norm_num) (by norm_num) _ _ h
      norm_num at this
      omega
    · simp [h]
    · have := dig_rep 9 4 (by norm_num) (by norm_num) _ _ h
      norm_num at this
      omega
  omega

/-- The number before `48…86` is bad. -/
lemma bad_r3 (m : ℕ) : ¬ good (10 * rep 4 8 m + 5) := by
  rintro ⟨e, h1, h2⟩
  have e2 : 2 * (10 * rep 4 8 m + 5) + 1 = 10 * rep 9 7 m + 1 := by
    have := rep_two' 4 8 m (by norm_num)
    norm_num at this
    omega
  rw [e2, dig_snoc _ _ (rep_pos _ _ m (by norm_num)) (by norm_num), List.mem_cons] at h2
  rw [show 10 * rep 4 8 m + 5 + 1 = 10 * rep 4 8 m + 6 by ring,
    dig_snoc _ _ (rep_pos _ _ m (by norm_num)) (by norm_num),
    dig_snoc _ _ (rep_pos _ _ m (by norm_num)) (by norm_num), List.mem_cons, List.mem_cons] at h1
  have a1 : e = 1 ∨ e = 7 ∨ e = 9 := by
    rcases h2 with h | h
    · simp [h]
    · have := dig_rep 9 7 (by norm_num) (by norm_num) _ _ h
      norm_num at this
      omega
  have a2 : e = 5 ∨ e = 6 ∨ e = 8 ∨ e = 4 := by
    rcases h1 with (h | h) | (h | h)
    · simp [h]
    · have := dig_rep 4 8 (by norm_num) (by norm_num) _ _ h
      norm_num at this
      omega
    · simp [h]
    · have := dig_rep 4 8 (by norm_num) (by norm_num) _ _ h
      norm_num at this
      omega
  omega

/-! ### The chain function -/

lemma chain_le {x b : ℕ} (h : x ≤ b) (hb : ¬ good b) : chain x + x ≤ b + 1 := by
  have h1 : sInf {j : ℕ | ¬ good (x + j)} ≤ b - x :=
    Nat.sInf_le (by
      show ¬ good (x + (b - x))
      rwa [Nat.add_sub_cancel' h])
  unfold chain
  split_ifs <;> omega

lemma ex_bad (x : ℕ) : ∃ b, x ≤ b ∧ ¬ good b := by
  refine ⟨rep 266 6 x, ?_, bad_hi0 266 6 x (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)⟩
  have h1 := rep_val 266 6 x
  have h2 : x < 10 ^ x := Nat.lt_pow_self (by norm_num)
  omega

lemma next_bad (x : ℕ) : ∃ b, x ≤ b ∧ ¬ good b ∧ (∀ k, x ≤ k → k < b → good k) ∧
    (x < b → chain x + x = b + 1) := by
  obtain ⟨b, hb, hb'⟩ := ex_bad x
  have hne : {j : ℕ | ¬ good (x + j)}.Nonempty := ⟨b - x, by
    show ¬ good (x + (b - x))
    rwa [Nat.add_sub_cancel' hb]⟩
  refine ⟨x + sInf {j : ℕ | ¬ good (x + j)}, by omega, Nat.sInf_mem hne, ?_, ?_⟩
  · intro k hk hk'
    by_contra hc
    have : sInf {j : ℕ | ¬ good (x + j)} ≤ k - x := Nat.sInf_le (by
      show ¬ good (x + (k - x))
      rwa [Nat.add_sub_cancel' hk])
    omega
  · intro h
    unfold chain
    rw [if_neg (by omega)]
    omega

lemma chain_ge {x g : ℕ} (h : x < g) (hg : ∀ k, x ≤ k → k < g → good k) :
    g + 1 ≤ chain x + x := by
  obtain ⟨b, h1, h2, -, h4⟩ := next_bad x
  have : g ≤ b := by
    by_contra hc
    exact h2 (hg b h1 (by omega))
  have := h4 (by omega)
  omega

lemma chain_mono {s x : ℕ} (h : s < x) (hg : ∀ k, s ≤ k → k < x → good k) :
    chain x ≤ chain s := by
  obtain ⟨b, h1, h2, h3, h4⟩ := next_bad x
  have h5 := chain_le h1 h2
  have h6 : b + 1 ≤ chain s + s := chain_ge (by omega) (fun k hk hk' => by
    rcases lt_or_ge k x with h | h
    · exact hg k hk h
    · exact h3 k h hk')
  omega

lemma seg {s g e : ℕ} (hsg : s < g) (hg : ∀ k, s ≤ k → k < g → good k)
    (hc : ∀ x, g < x → x ≤ e → chain x + s ≤ g + 1) :
    ∀ x, s < x → x ≤ e → chain x ≤ chain s := by
  intro x hx hxe
  rcases le_or_gt x g with h | h
  · exact chain_mono hx (fun k hk hk' => hg k hk (by omega))
  · have h1 := hc x h hxe
    have h2 := chain_ge hsg hg
    omega

/-! ### Counting records -/

noncomputable def cnt (n : ℕ) : ℕ := @Nat.count IsRecord (Classical.decPred _) n

lemma cnt_nth {n c : ℕ} (h : IsRecord n) (hc : cnt n = c) : Nat.nth IsRecord c = n := by
  subst hc
  exact @Nat.nth_count IsRecord (Classical.decPred _) n h

lemma stp {s t c : ℕ} (hs : IsRecord s) (hc : cnt s = c) (hst : s < t)
    (h : ∀ x, s < x → x < t → chain x ≤ chain s) (hl : chain s < chain t) :
    IsRecord t ∧ cnt t = c + 1 := by
  constructor
  · intro x hx
    rcases lt_trichotomy x s with h1 | h1 | h1
    · exact (hs x h1).trans hl
    · rw [h1]; exact hl
    · exact (h x h1 hx).trans_lt hl
  · have key : ∀ j, s + 1 + j ≤ t → cnt (s + 1 + j) = c + 1 := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [← hc]
        unfold cnt
        rw [add_zero, Nat.count_succ, if_pos hs]
      | succ j ih =>
        intro hj
        rw [← ih (by omega)]
        have hn : ¬ IsRecord (s + 1 + j) := fun hr => by
          have h1 := hr s (by omega)
          have h2 := h (s + 1 + j) (by omega) (by omega)
          omega
        unfold cnt
        rw [← add_assoc, Nat.count_succ, if_neg hn]
        rfl
    have := key (t - (s + 1)) (by omega)
    rwa [Nat.add_sub_cancel' (by omega : s + 1 ≤ t)] at this

/-! ### Digits by position -/

lemma mem_dig {x i d : ℕ} (h : x / 10 ^ i % 10 = d) (h0 : d ≠ 0) : d ∈ Nat.digits 10 x := by
  rw [← Nat.getD_digits x i (by norm_num)] at h
  by_cases hi : i < (Nat.digits 10 x).length
  · rw [List.getD_eq_getElem _ _ hi] at h
    rw [← h]; exact List.getElem_mem hi
  · rw [List.getD_eq_default _ _ (by omega)] at h
    exact absurd h.symm h0

lemma mem_zero {x i : ℕ} (h : x / 10 ^ i % 10 = 0) (hx : 10 ^ i ≤ x) : 0 ∈ Nat.digits 10 x := by
  rw [← Nat.getD_digits x i (by norm_num)] at h
  have hi := (Nat.lt_digits_length_iff (b := 10) (by norm_num) x).2 hx
  rw [List.getD_eq_getElem _ _ hi] at h
  rw [← h]; exact List.getElem_mem hi

lemma dv {x T q : ℕ} (h1 : q * T ≤ x) (h2 : x < (q + 1) * T) : x / T = q :=
  Nat.div_eq_of_lt_le h1 h2

lemma dig_drop (a y n i : ℕ) (h : i < n) :
    (a * 10 ^ n + y) / 10 ^ i % 10 = y / 10 ^ i % 10 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
  have : a * 10 ^ (i + j + 1) + y = y + 10 ^ i * (10 * (a * 10 ^ j)) := by ring
  rw [this, Nat.add_mul_div_left _ _ (by positivity)]
  omega

/-- A number with `n` digits that is larger than `8…8` has a digit 9. -/
lemma nine (n : ℕ) : ∀ x, x < 10 ^ n → 8 * 10 ^ n < 9 * x + 8 → ∃ i < n, x / 10 ^ i % 10 = 9 := by
  induction n with
  | zero => intro x h1 h2; simp at h1 h2; omega
  | succ n ih =>
    intro x h1 h2
    have hp : 10 ^ (n + 1) = 10 * 10 ^ n := by ring
    have hT : 0 < 10 ^ n := by positivity
    rw [hp] at h1 h2
    rcases le_or_gt (9 * 10 ^ n) x with h | h
    · exact ⟨n, by omega, by rw [dv h (by omega)]⟩
    · obtain ⟨i, hi, h3⟩ := ih (x - 8 * 10 ^ n) (by omega) (by omega)
      refine ⟨i, by omega, ?_⟩
      rw [← h3, ← dig_drop 8 (x - 8 * 10 ^ n) n i hi]
      congr 2
      omega

lemma good_r1 (n k : ℕ) (h1 : rep 9 4 n ≤ k) (h2 : k < 11 * 10 ^ n) : good k := by
  have hv := rep_val 9 4 n
  have hT : 0 < 10 ^ n := by positivity
  have hp : 10 ^ (n + 1) = 10 * 10 ^ n := by ring
  rcases lt_or_ge k (10 * 10 ^ n) with h | h
  · refine ⟨9, Or.inl (mem_dig (i := n) (by rw [dv (q := 9) (by omega) (by omega)]) (by norm_num)), ?_⟩
    rcases le_or_gt (19 * 10 ^ n) (2 * k + 1) with h3 | h3
    · exact mem_dig (i := n) (by rw [dv (q := 19) (by omega) (by omega)]) (by norm_num)
    · obtain ⟨i, hi, h4⟩ := nine (n + 1) (2 * k + 1 - 10 ^ (n + 1)) (by omega) (by omega)
      refine mem_dig (i := i) ?_ (by norm_num)
      rw [← h4, ← dig_drop 1 (2 * k + 1 - 10 ^ (n + 1)) (n + 1) i hi]
      congr 2
      omega
  · rcases lt_or_ge (2 * k + 1) (21 * 10 ^ n) with h3 | h3
    · exact ⟨0, Or.inl (mem_zero (i := n) (by rw [dv (q := 10) (by omega) (by omega)]) (by omega)),
        mem_zero (i := n) (by rw [dv (q := 20) (by omega) (by omega)]) (by omega)⟩
    · exact ⟨1, Or.inl (mem_dig (i := n + 1) (by rw [hp, dv (q := 1) (by omega) (by omega)]) (by norm_num)),
        mem_dig (i := n) (by rw [dv (q := 21) (by omega) (by omega)]) (by norm_num)⟩

lemma good_r2 (n k : ℕ) (h1 : 24 * 10 ^ n ≤ k) (h2 : k < 26 * 10 ^ n) : good k := by
  have hT : 0 < 10 ^ n := by positivity
  have hp : 10 ^ (n + 1) = 10 * 10 ^ n := by ring
  rcases lt_or_ge k (25 * 10 ^ n) with h | h
  · exact ⟨4, Or.inl (mem_dig (i := n) (by rw [dv (q := 24) (by omega) (by omega)]) (by norm_num)),
      mem_dig (i := n + 1) (by rw [hp, dv (q := 4) (by omega) (by omega)]) (by norm_num)⟩
  · exact ⟨5, Or.inl (mem_dig (i := n) (by rw [dv (q := 25) (by omega) (by omega)]) (by norm_num)),
      mem_dig (i := n + 1) (by rw [hp, dv (q := 5) (by omega) (by omega)]) (by norm_num)⟩

lemma good_r3 (m k : ℕ) (h1 : 10 * rep 4 8 (m + 1) + 6 ≤ k) (h2 : k < 52 * 10 ^ (m + 1)) :
    good k := by
  have hv := rep_val 4 8 (m + 1)
  have hr : rep 4 8 (m + 1) = 10 * rep 4 8 m + 8 := rfl
  obtain ⟨n, hn⟩ : ∃ n, n = m + 1 := ⟨_, rfl⟩
  rw [← hn] at h1 h2 hv hr
  have hT : 0 < 10 ^ n := by positivity
  have hp : 10 ^ (n + 1) = 10 * 10 ^ n := by ring
  have hp2 : 10 ^ (n + 2) = 100 * 10 ^ n := by ring
  rcases le_or_gt (51 * 10 ^ n) k with h | h
  · exact ⟨1, Or.inl (mem_dig (i := n) (by rw [dv (q := 51) (by omega) (by omega)]) (by norm_num)),
      mem_dig (i := n + 2) (by rw [hp2, dv (q := 1) (by omega) (by omega)]) (by norm_num)⟩
  rcases le_or_gt (50 * 10 ^ n) k with h' | h'
  · exact ⟨0, Or.inl (mem_zero (i := n) (by rw [dv (q := 50) (by omega) (by omega)]) (by omega)),
      mem_zero (i := n + 1) (by rw [hp, dv (q := 10) (by omega) (by omega)]) (by omega)⟩
  have h9 : 9 ∈ Nat.digits 10 (2 * k + 1) :=
    mem_dig (i := n + 1) (by rw [hp, dv (q := 9) (by omega) (by omega)]) (by norm_num)
  rcases le_or_gt (49 * 10 ^ n) k with h3 | h3
  · exact ⟨9, Or.inl (mem_dig (i := n) (by rw [dv (q := 49) (by omega) (by omega)]) (by norm_num)), h9⟩
  rcases le_or_gt (10 * rep 4 8 n + 9) k with h4 | h4
  · obtain ⟨i, hi, h5⟩ := nine (n + 1) (k - 4 * 10 ^ (n + 1)) (by omega) (by omega)
    refine ⟨9, Or.inl (mem_dig (i := i) ?_ (by norm_num)), h9⟩
    rw [← h5, ← dig_drop 4 (k - 4 * 10 ^ (n + 1)) (n + 1) i hi]
    congr 2
    omega
  rcases (by omega : k = 10 * rep 4 8 n + 6 ∨ k = 10 * rep 4 8 n + 7 ∨ k = 10 * rep 4 8 n + 8)
    with h5 | h5 | h5
  · exact ⟨7, Or.inr (mem_dig (i := 0) (by rw [pow_zero]; omega) (by norm_num)),
      mem_dig (i := 1) (by rw [pow_one]; omega) (by norm_num)⟩
  · exact ⟨7, Or.inl (mem_dig (i := 0) (by rw [pow_zero]; omega) (by norm_num)),
      mem_dig (i := 1) (by rw [pow_one]; omega) (by norm_num)⟩
  · exact ⟨9, Or.inr (mem_dig (i := 0) (by rw [pow_zero]; omega) (by norm_num)), h9⟩

/-! ### Covers by bad numbers. Here `T = 10 ^ m`. -/

lemma cov1 (m e x : ℕ) (he : ¬ good e) (he' : e < 240 * 10 ^ m) (hx : 110 * 10 ^ m < x)
    (hxe : x ≤ e) : chain x + rep 9 4 (m + 1) ≤ 110 * 10 ^ m + 1 := by
  have hv := rep_val 9 4 (m + 1)
  rw [show 10 ^ (m + 1) = 10 * 10 ^ m by ring] at hv
  rcases le_or_gt x (rep 118 8 m) with h | h
  · have h1 := chain_le h (bad_hi0 118 8 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 118 8 m
    omega
  have v118 := rep_val 118 8 m
  rcases le_or_gt x (rep 134 4 m) with h | h
  · have h1 := chain_le h (bad_lo0 134 4 m (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 134 4 m
    omega
  have v134 := rep_val 134 4 m
  rcases le_or_gt x (rep 147 7 m) with h | h
  · have h1 := chain_le h (bad_hi0 147 7 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 147 7 m
    omega
  have v147 := rep_val 147 7 m
  rcases le_or_gt x (rep 154 6 m) with h | h
  · have h1 := chain_le h (bad_hi0 154 6 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 154 6 m
    omega
  have v154 := rep_val 154 6 m
  rcases le_or_gt x (rep 168 8 m) with h | h
  · have h1 := chain_le h (bad_hi0 168 8 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 168 8 m
    omega
  have v168 := rep_val 168 8 m
  rcases le_or_gt x (rep 181 8 m) with h | h
  · have h1 := chain_le h (bad_hi0 181 8 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 181 8 m
    omega
  have v181 := rep_val 181 8 m
  rcases le_or_gt x (rep 191 6 m) with h | h
  · have h1 := chain_le h (bad_hi0 191 6 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 191 6 m
    omega
  have v191 := rep_val 191 6 m
  rcases le_or_gt x (rep 207 2 m) with h | h
  · have h1 := chain_le h (bad_lo0 207 2 m (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 207 2 m
    omega
  have v207 := rep_val 207 2 m
  rcases le_or_gt x (rep 222 7 m) with h | h
  · have h1 := chain_le h (bad_hi0 222 7 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 222 7 m
    omega
  have v222 := rep_val 222 7 m
  rcases le_or_gt x (rep 238 2 m) with h | h
  · have h1 := chain_le h (bad_lo0 238 2 m (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 238 2 m
    omega
  have v238 := rep_val 238 2 m
  have h1 := chain_le hxe he
  omega

lemma cov2 (m x : ℕ) (hx : 260 * 10 ^ m < x)
    (hxe : x ≤ 10 * rep 4 8 (m + 1) + 5) : chain x + 240 * 10 ^ m ≤ 260 * 10 ^ m + 1 := by
  have hv := rep_val 4 8 (m + 1)
  rw [show 10 ^ (m + 1) = 10 * 10 ^ m by ring] at hv
  rcases le_or_gt x (rep 277 7 m) with h | h
  · have h1 := chain_le h (bad_hi0 277 7 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 277 7 m
    omega
  have v277 := rep_val 277 7 m
  rcases le_or_gt x (rep 293 3 m) with h | h
  · have h1 := chain_le h (bad_lo0 293 3 m (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 293 3 m
    omega
  have v293 := rep_val 293 3 m
  rcases le_or_gt x (rep 313 3 m) with h | h
  · have h1 := chain_le h (bad_lo0 313 3 m (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 313 3 m
    omega
  have v313 := rep_val 313 3 m
  rcases le_or_gt x (rep 333 3 m) with h | h
  · have h1 := chain_le h (bad_lo0 333 3 m (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 333 3 m
    omega
  have v333 := rep_val 333 3 m
  rcases le_or_gt x (rep 353 3 m) with h | h
  · have h1 := chain_le h (bad_lo0 353 3 m (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 353 3 m
    omega
  have v353 := rep_val 353 3 m
  rcases le_or_gt x (rep 364 5 m) with h | h
  · have h1 := chain_le h (bad_hi0 364 5 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 364 5 m
    omega
  have v364 := rep_val 364 5 m
  rcases le_or_gt x (rep 383 8 m) with h | h
  · have h1 := chain_le h (bad_hi0 383 8 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 383 8 m
    omega
  have v383 := rep_val 383 8 m
  rcases le_or_gt x (rep 393 5 m) with h | h
  · have h1 := chain_le h (bad_hi0 393 5 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 393 5 m
    omega
  have v393 := rep_val 393 5 m
  rcases le_or_gt x (rep 413 4 m) with h | h
  · have h1 := chain_le h (bad_lo0 413 4 m (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 413 4 m
    omega
  have v413 := rep_val 413 4 m
  rcases le_or_gt x (rep 433 4 m) with h | h
  · have h1 := chain_le h (bad_lo0 433 4 m (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 433 4 m
    omega
  have v433 := rep_val 433 4 m
  rcases le_or_gt x (rep 453 4 m) with h | h
  · have h1 := chain_le h (bad_lo0 453 4 m (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 453 4 m
    omega
  have v453 := rep_val 453 4 m
  rcases le_or_gt x (rep 467 7 m) with h | h
  · have h1 := chain_le h (bad_hi0 467 7 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 467 7 m
    omega
  have v467 := rep_val 467 7 m
  rcases le_or_gt x (rep 485 5 m) with h | h
  · have h1 := chain_le h (bad_hi0 485 5 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel))
    have h2 := rep_val 485 5 m
    omega
  have v485 := rep_val 485 5 m
  have h1 := chain_le hxe (bad_r3 (m + 1))
  omega

lemma cov30 : ∀ x < 944, 520 < x → ∃ j < 34, ¬ good (x + j) := by decide +kernel

lemma cov3 (m x : ℕ) (hx : 520 * 10 ^ m < x)
    (hxe : x ≤ 10 * rep 9 4 (m + 1) + 3) :
    chain x + (10 * rep 4 8 (m + 1) + 6) ≤ 520 * 10 ^ m + 1 := by
  cases m with
  | zero =>
    have e1 : rep 9 4 (0 + 1) = 94 := rfl
    have e2 : rep 4 8 (0 + 1) = 48 := rfl
    rw [e1] at hxe
    rw [e2]
    rw [pow_zero] at hx ⊢
    obtain ⟨j, hj, hj'⟩ := cov30 x (by omega) (by omega)
    have := chain_le (Nat.le_add_right x j) hj'
    omega
  | succ m =>
    have hv := rep_val 4 8 (m + 1 + 1)
    rw [show 10 ^ (m + 1 + 1) = 10 * 10 ^ (m + 1) by ring] at hv
    have hw := rep_val 9 4 (m + 1 + 1)
    rw [show 10 ^ (m + 1 + 1) = 10 * 10 ^ (m + 1) by ring] at hw
    have hT : 10 ^ (m + 1) = 10 * 10 ^ m := by ring
    rcases le_or_gt x (rep 548 5 (m + 1)) with h | h
    · have h1 := chain_le h (bad_hi 548 5 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 548 5 (m + 1)
      omega
    have v548 := rep_val 548 5 (m + 1)
    rcases le_or_gt x (rep 570 6 (m + 1)) with h | h
    · have h1 := chain_le h (bad_hi 570 6 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 570 6 (m + 1)
      omega
    have v570 := rep_val 570 6 (m + 1)
    rcases le_or_gt x (rep 594 3 (m + 1)) with h | h
    · have h1 := chain_le h (bad_lo 594 3 m (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 594 3 (m + 1)
      omega
    have v594 := rep_val 594 3 (m + 1)
    rcases le_or_gt x (rep 608 8 (m + 1)) with h | h
    · have h1 := chain_le h (bad_hi 608 8 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 608 8 (m + 1)
      omega
    have v608 := rep_val 608 8 (m + 1)
    rcases le_or_gt x (rep 638 8 (m + 1)) with h | h
    · have h1 := chain_le h (bad_hi 638 8 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 638 8 (m + 1)
      omega
    have v638 := rep_val 638 8 (m + 1)
    rcases le_or_gt x (rep 668 8 (m + 1)) with h | h
    · have h1 := chain_le h (bad_hi 668 8 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 668 8 (m + 1)
      omega
    have v668 := rep_val 668 8 (m + 1)
    rcases le_or_gt x (rep 692 6 (m + 1)) with h | h
    · have h1 := chain_le h (bad_hi 692 6 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 692 6 (m + 1)
      omega
    have v692 := rep_val 692 6 (m + 1)
    rcases le_or_gt x (rep 723 2 (m + 1)) with h | h
    · have h1 := chain_le h (bad_lo 723 2 m (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 723 2 (m + 1)
      omega
    have v723 := rep_val 723 2 (m + 1)
    rcases le_or_gt x (rep 733 2 (m + 1)) with h | h
    · have h1 := chain_le h (bad_lo 733 2 m (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 733 2 (m + 1)
      omega
    have v733 := rep_val 733 2 (m + 1)
    rcases le_or_gt x (rep 760 7 (m + 1)) with h | h
    · have h1 := chain_le h (bad_hi 760 7 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 760 7 (m + 1)
      omega
    have v760 := rep_val 760 7 (m + 1)
    rcases le_or_gt x (rep 790 6 (m + 1)) with h | h
    · have h1 := chain_le h (bad_hi 790 6 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 790 6 (m + 1)
      omega
    have v790 := rep_val 790 6 (m + 1)
    rcases le_or_gt x (rep 820 8 (m + 1)) with h | h
    · have h1 := chain_le h (bad_hi 820 8 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 820 8 (m + 1)
      omega
    have v820 := rep_val 820 8 (m + 1)
    rcases le_or_gt x (rep 848 3 (m + 1)) with h | h
    · have h1 := chain_le h (bad_lo 848 3 m (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 848 3 (m + 1)
      omega
    have v848 := rep_val 848 3 (m + 1)
    rcases le_or_gt x (rep 868 8 (m + 1)) with h | h
    · have h1 := chain_le h (bad_hi 868 8 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 868 8 (m + 1)
      omega
    have v868 := rep_val 868 8 (m + 1)
    rcases le_or_gt x (rep 888 8 (m + 1)) with h | h
    · have h1 := chain_le h (bad_hi 888 8 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 888 8 (m + 1)
      omega
    have v888 := rep_val 888 8 (m + 1)
    rcases le_or_gt x (rep 909 3 (m + 1)) with h | h
    · have h1 := chain_le h (bad_lo 909 3 m (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 909 3 (m + 1)
      omega
    have v909 := rep_val 909 3 (m + 1)
    rcases le_or_gt x (rep 939 3 (m + 1)) with h | h
    · have h1 := chain_le h (bad_lo 939 3 m (by norm_num) (by norm_num) (by decide +kernel))
      have h2 := rep_val 939 3 (m + 1)
      omega
    have v939 := rep_val 939 3 (m + 1)
    have h1 := chain_le hxe (bad_r1 (m + 1 + 1))
    omega

/-! ### One decade of records -/

lemma step13 (m c : ℕ) (h : IsRecord (rep 9 4 (m + 1))) (hc : cnt (rep 9 4 (m + 1)) = c) :
    IsRecord (10 * rep 4 8 (m + 1) + 6) ∧ cnt (10 * rep 4 8 (m + 1) + 6) = c + 2 := by
  have hT : 0 < 10 ^ m := by positivity
  have hp : 10 ^ (m + 1) = 10 * 10 ^ m := by ring
  have v1 := rep_val 9 4 (m + 1)
  have v3 := rep_val 4 8 (m + 1)
  have w1 := rep_val 113 3 m
  have w2 := rep_val 238 5 m
  have w3 := rep_val 266 6 m
  have b1 : ¬ good (rep 113 3 m) := bad_lo0 113 3 m (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have b2 : ¬ good (rep 238 5 m) := bad_hi0 238 5 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have b3 : ¬ good (rep 266 6 m) := bad_hi0 266 6 m (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  rw [hp] at v1 v3
  -- the last bad number before `240 * 10 ^ m`
  obtain ⟨e, he, he1, he2, he3⟩ : ∃ e, ¬ good e ∧ rep 238 5 m ≤ e ∧ e < 240 * 10 ^ m ∧
      ∀ k, e < k → k < 240 * 10 ^ m → good k := by
    refine ⟨Nat.findGreatest (fun k => ¬ good k) (240 * 10 ^ m - 1),
      Nat.findGreatest_spec (P := fun k => ¬ good k) (m := rep 238 5 m) (by omega) b2,
      Nat.le_findGreatest (by omega) b2, ?_, ?_⟩
    · have := Nat.findGreatest_le (P := fun k => ¬ good k) (240 * 10 ^ m - 1)
      omega
    · intro k hk hk'
      have := Nat.findGreatest_is_greatest (P := fun k => ¬ good k) hk (by omega)
      exact not_not.1 this
  have g1 : ∀ k, rep 9 4 (m + 1) ≤ k → k < 110 * 10 ^ m → good k := fun k h1 h2 =>
    good_r1 (m + 1) k h1 (by omega)
  have g2 : ∀ k, e + 1 ≤ k → k < 260 * 10 ^ m → good k := fun k h1 h2 => by
    rcases lt_or_ge k (240 * 10 ^ m) with h | h
    · exact he3 k (by omega) h
    · exact good_r2 (m + 1) k (by omega) (by omega)
  have g3 : ∀ k, 10 * rep 4 8 (m + 1) + 6 ≤ k → k < 520 * 10 ^ m → good k := fun k h1 h2 =>
    good_r3 m k h1 (by omega)
  have c1 := chain_le (x := rep 9 4 (m + 1)) (by omega) b1
  have c2 := chain_ge (by omega) g2
  have c2' := chain_le (x := e + 1) (by omega) b3
  have c3 := chain_ge (by omega) g3
  have s1 := stp h hc (t := e + 1) (by omega)
    (fun x hx hx' => seg (e := e) (by omega) g1
      (fun y hy hy' => cov1 m e y he he2 hy hy') x hx (by omega)) (by omega)
  have s2 := stp s1.1 s1.2 (t := 10 * rep 4 8 (m + 1) + 6) (by omega)
    (fun x hx hx' => seg (e := 10 * rep 4 8 (m + 1) + 5) (by omega) g2
      (fun y hy hy' => by
        have := cov2 m y hy hy'
        have := chain_le (x := e + 1) (b := rep 266 6 m) (by omega) b3
        omega) x hx (by omega)) (by omega)
  exact s2

lemma step31 (m c : ℕ) (h : IsRecord (10 * rep 4 8 (m + 1) + 6))
    (hc : cnt (10 * rep 4 8 (m + 1) + 6) = c) :
    IsRecord (rep 9 4 (m + 2)) ∧ cnt (rep 9 4 (m + 2)) = c + 1 := by
  have hT : 0 < 10 ^ m := by positivity
  have hp : 10 ^ (m + 1) = 10 * 10 ^ m := by ring
  have hp2 : 10 ^ (m + 2) = 100 * 10 ^ m := by ring
  have v1 := rep_val 9 4 (m + 2)
  have v3 := rep_val 4 8 (m + 1)
  have w1 := rep_val 555 4 m
  have b1 : ¬ good (rep 555 4 m) := bad_lo0 555 4 m (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  rw [hp] at v3
  rw [hp2] at v1
  have hr : rep 9 4 (m + 2) = 10 * rep 9 4 (m + 1) + 4 := rfl
  have g3 : ∀ k, 10 * rep 4 8 (m + 1) + 6 ≤ k → k < 520 * 10 ^ m → good k := fun k h1 h2 =>
    good_r3 m k h1 (by omega)
  have g1 : ∀ k, rep 9 4 (m + 2) ≤ k → k < 1100 * 10 ^ m → good k := fun k h1 h2 =>
    good_r1 (m + 2) k h1 (by omega)
  have c3 := chain_le (x := 10 * rep 4 8 (m + 1) + 6) (by omega) b1
  have c1 := chain_ge (by omega) g1
  exact stp h hc (by omega)
    (fun x hx hx' => seg (e := 10 * rep 9 4 (m + 1) + 3) (by omega) g3
      (fun y hy hy' => cov3 m y hy hy') x hx (by omega)) (by omega)

/-! ### The first four records -/

lemma t1 : ∀ x < 9, 0 < x → ¬ good x := by decide +kernel
lemma t2 : ∀ x < 48, 9 < x → ∃ j < 5, ¬ good (x + j) := by decide +kernel
lemma t3 : ∀ x < 94, 48 < x → ∃ j < 6, ¬ good (x + j) := by decide +kernel
lemma u0 : ∀ k < 1, 0 ≤ k → good k := by decide +kernel
lemma u9 : ∀ k < 13, 9 ≤ k → good k := by decide +kernel
lemma u48 : ∀ k < 53, 48 ≤ k → good k := by decide +kernel
lemma u94 : ∀ k < 113, 94 ≤ k → good k := by decide +kernel

lemma base : IsRecord 94 ∧ cnt 94 = 3 := by
  have c0 := chain_ge (x := 0) (g := 1) (by norm_num) (fun k h1 h2 => u0 k h2 h1)
  have c0' := chain_le (x := 0) (b := 1) (by norm_num) (by decide +kernel)
  have c9 := chain_ge (x := 9) (g := 13) (by norm_num) (fun k h1 h2 => u9 k h2 h1)
  have c9' := chain_le (x := 9) (b := 13) (by norm_num) (by decide +kernel)
  have c48 := chain_ge (x := 48) (g := 53) (by norm_num) (fun k h1 h2 => u48 k h2 h1)
  have c48' := chain_le (x := 48) (b := 53) (by norm_num) (by decide +kernel)
  have c94 := chain_ge (x := 94) (g := 113) (by norm_num) (fun k h1 h2 => u94 k h2 h1)
  have r0 : IsRecord 0 := fun m hm => absurd hm (Nat.not_lt_zero m)
  have n0 : cnt 0 = 0 := by unfold cnt; exact @Nat.count_zero _ (Classical.decPred _)
  have s1 := stp r0 n0 (t := 9) (by norm_num) (fun x h1 h2 => by
    have := chain_le (le_refl x) (t1 x h2 h1)
    omega) (by omega)
  have s2 := stp s1.1 s1.2 (t := 48) (by norm_num) (fun x h1 h2 => by
    obtain ⟨j, hj, hj'⟩ := t2 x h2 h1
    have := chain_le (Nat.le_add_right x j) hj'
    omega) (by omega)
  exact stp s2.1 s2.2 (t := 94) (by norm_num) (fun x h1 h2 => by
    obtain ⟨j, hj, hj'⟩ := t3 x h2 h1
    have := chain_le (Nat.le_add_right x j) hj'
    omega) (by omega)

lemma all_r1 (m : ℕ) : IsRecord (rep 9 4 (m + 1)) ∧ cnt (rep 9 4 (m + 1)) = 3 * (m + 1) := by
  induction m with
  | zero => exact base
  | succ m ih =>
    have h1 := step13 m _ ih.1 ih.2
    have h2 := step31 m _ h1.1 h1.2
    exact ⟨h2.1, h2.2.trans (by ring)⟩

lemma ofDigits_rep (n : ℕ) : Nat.ofDigits 10 (List.replicate n 8 ++ [4]) = rep 4 8 n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, ih, rep]
    push_cast
    ring

end OMA.P_oeis_a341757_c2

open OMA.P_oeis_a341757_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a341757_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := all_r1 m
  have h3 := step13 m _ h1.1 h1.2
  have v1 := rep_val 9 4 (m + 1)
  constructor
  · have e : a (3 * (m + 1) + 1) = rep 9 4 (m + 1) := cnt_nth h1.1 (h1.2.trans (by omega))
    rw [e]
    omega
  · have e : a (3 * (m + 1) + 3) = 10 * rep 4 8 (m + 1) + 6 :=
      cnt_nth h3.1 (h3.2.trans (by omega))
    rw [e, Nat.ofDigits_cons, ofDigits_rep]
    push_cast
    ring
