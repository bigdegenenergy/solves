import OMAStatements.S_oeis_a275482_c2

open OMA.S_oeis_a275482_c2

private theorem leading (n y : ℕ) (lo : 10^n ≤ y) (hi : y < 2 * 10^n) :
    (Nat.digits 10 y).getLastD 0 = 1 ∧ (Nat.digits 10 y).length = n+1 := by
  induction n generalizing y with
  | zero =>
    have : y = 1 := by norm_num at lo hi; omega
    subst y
    decide
  | succ n ih =>
    rw [pow_succ] at lo hi
    obtain ⟨hd, hl⟩ := ih (y / 10) (by omega) (by omega)
    rw [Nat.digits_def' (by decide : 2 ≤ 10) (by have := pow_pos (by decide : 0 < (10:ℕ)) n; omega)]
    cases h : Nat.digits 10 (y / 10) with
    | nil => simp [h] at hd
    | cons a l => simp_all [List.getLastD]

private theorem pow_bound (k : ℕ) : k ≤ 10^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    have := pow_pos (by decide : 0 < (10:ℕ)) k
    omega

private theorem candidate (x k : ℕ) :
    ∃ y, 10^(k+2) ≤ y ∧ y < 2 * 10^(k+2) ∧ y % 10 = 0 ∧ allowed x y := by
  let d := x % 10 + 1
  let a := x * 10^(k+2) + 10^(k+1)
  let t := (d - a % d) % d
  let y := 10^(k+2) + 10*t
  have dp : 0 < d := by dsimp [d]; omega
  have dt : t < d := Nat.mod_lt _ dp
  have db : d ≤ 10 := by dsimp [d]; omega
  have hb : 100 ≤ (10:ℕ)^(k+2) := by
    rw [pow_add]
    have := pow_pos (by decide : 0 < (10:ℕ)) k
    omega
  have hy : 10^(k+2) ≤ y := Nat.le_add_right _ _
  have hy' : y < 2 * 10^(k+2) := by dsimp [y]; omega
  obtain ⟨hd, hl⟩ := leading (k+2) y hy hy'
  refine ⟨y, hy, hy', ?_, ?_⟩
  · simp [y, pow_succ, Nat.add_mod]
  · change x % 10 + (Nat.digits 10 y).getLastD 0 ∣ x * 10^(Nat.digits 10 y).length + y
    rw [hd, hl]
    change d ∣ x * 10^(k+2+1) + y
    have hh : d ∣ a + (d - a % d) := by
      refine ⟨a / d + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.mod_add_div a d
      have := Nat.mod_lt a dp
      omega
    have ht : d ∣ a + t := by
      rw [Nat.dvd_iff_mod_eq_zero] at hh ⊢
      simpa only [t, Nat.add_mod_mod] using hh
    have hEq : x * 10^(k+2+1) + y = 10*(a+t) := by
      dsimp [a, y]
      simp only [pow_succ]
      ring
    rw [hEq]
    exact dvd_mul_of_dvd_right ht _

private theorem predecessor (m B : ℕ) (hd : 2 ≤ (Nat.digits 10 m).getLastD 0)
    (hd' : (Nat.digits 10 m).getLastD 0 < 10) :
    ∃ x, B ≤ x ∧ 0 < x ∧ (Nat.digits 10 x).getLastD 0 = 1 ∧ allowed x m := by
  let r := 11 - (Nat.digits 10 m).getLastD 0
  let b : ℕ := 10^(B+3)
  let p : ℕ := 10^(Nat.digits 10 m).length
  let t : ZMod 11 := (b : ZMod 11) + (r : ZMod 11) + (m : ZMod 11) * (p : ZMod 11)
  let x := b + r + 10*t.val
  have hr : r < 10 := by dsimp [r]; omega
  have hb : 1000 ≤ b := by
    dsimp [b]
    rw [pow_add]
    have := pow_pos (by decide : 0 < (10:ℕ)) B
    omega
  have hx : b ≤ x := by dsimp [x]; omega
  have hx' : x < 2*b := by have := t.val_lt; dsimp [x]; omega
  have hB := pow_bound (B+3)
  change B + 3 ≤ b at hB
  refine ⟨x, by omega, by omega, (leading (B+3) x hx hx').1, ?_⟩
  have hl : x % 10 = r := by
    dsimp [x, b]
    simp [pow_succ, Nat.add_mod, Nat.mod_eq_of_lt hr]
  change x % 10 + (Nat.digits 10 m).getLastD 0 ∣ x*p + m
  rw [hl, show r + (Nat.digits 10 m).getLastD 0 = 11 by dsimp [r]; omega]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have h10 : (10 : ZMod 11) = -1 := by decide
  have hp : (p : ZMod 11)^2 = 1 := by
    simp only [p, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    simp [h10]
  simp only [x, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  rw [h10]
  dsimp [t]
  linear_combination -(m : ZMod 11) * hp

private theorem hist_mem (i n : ℕ) (h : i ≤ n) : term i ∈ history n := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [term, history]
  | succ n ih =>
    by_cases he : i = n+1
    · subst i
      simp [term, history]
    · exact List.mem_cons_of_mem _ (ih (by omega))

private theorem available (used : List ℕ) :
    Set.Nonempty {k : ℕ | k + 1 ∉ used ∧ allowed (used.headD 1) (k+1)} := by
  let B := used.sum + 1
  obtain ⟨y, hy, _, _, ha⟩ := candidate (used.headD 1) B
  have hB := pow_bound (B+2)
  have hys : used.sum < y := by
    have hsum : used.sum < B := by dsimp [B]; omega
    omega
  have hp : 0 < y := by omega
  refine ⟨y-1, ?_⟩
  change (y-1+1 ∉ used ∧ allowed (used.headD 1) (y-1+1))
  rw [Nat.sub_add_cancel hp]
  exact ⟨fun hm => (not_le_of_gt hys) (List.le_sum_of_mem hm), ha⟩

private theorem next_spec (used : List ℕ) :
    next used ∉ used ∧ ∀ y, 0 < y → y ∉ used → allowed (used.headD 1) y → next used ≤ y := by
  have hm := Nat.sInf_mem (available used)
  change sInf {k : ℕ | k + 1 ∉ used ∧ allowed (used.headD 1) (k+1)} + 1 ∉ used ∧ _ at hm
  constructor
  · simpa [next, Nat.add_comm] using hm.1
  · intro y hp hy ha
    have hk : y-1 ∈ {k : ℕ | k + 1 ∉ used ∧ allowed (used.headD 1) (k+1)} := by
      change y-1+1 ∉ used ∧ allowed (used.headD 1) (y-1+1)
      simpa [Nat.sub_add_cancel hp] using And.intro hy ha
    have := Nat.sInf_le hk
    unfold next
    omega

private theorem inj : Function.Injective term := by
  have aux (i j : ℕ) (h : i < j) : term i ≠ term j := by
    obtain ⟨j, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    have hm := hist_mem i j (by omega)
    intro he
    change term i = next (history j) at he
    exact (next_spec (history j)).1 (he ▸ hm)
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (aux i j h he)
  · exact h
  · exact False.elim (aux j i h he.symm)

private theorem large (B : ℕ) : ∃ N, ∀ n, N ≤ n → B < term n := by
  induction B with
  | zero =>
    refine ⟨0, fun n _ => ?_⟩
    cases n <;> simp [term, history, next]
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ i, term i = B+1
    · obtain ⟨i, hi⟩ := h
      exact ⟨max N (i+1), fun n hn => by
        have hnN := hN n (le_trans (le_max_left _ _) hn)
        have hni := le_trans (le_max_right N (i+1)) hn
        by_contra! hh
        have he : term n = B+1 := by omega
        have := inj (he.trans hi.symm)
        omega⟩
    · exact ⟨N, fun n hn => by have := hN n hn; have hn' : term n ≠ B+1 := fun he => h ⟨n, he⟩; omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a275482_c2.main := by
  refine ⟨inj, fun n => ?_, ?_⟩
  · cases n <;> simp [term, history, next]
  · intro m mp
    have zeros (N : ℕ) : ∃ n, N ≤ n ∧ term n % 10 = 0 := by
      by_contra! hz
      let B := (history N).sum + 1
      obtain ⟨K, hK⟩ := large (2 * 10^(B+2))
      let i := max K N
      obtain ⟨y, hy, hy', hd, ha⟩ := candidate (term i) B
      have hB := pow_bound (B+2)
      have hy0 : 0 < y := by omega
      have hm : y ∉ history i := by
        intro hm
        have occurs (i : ℕ) : ∀ y ∈ history i, ∃ j, j ≤ i ∧ term j = y := by
          induction i with
          | zero => simp [history, term]
          | succ i ih =>
            intro y hy
            rcases List.mem_cons.mp hy with he | ht
            · exact ⟨i+1, le_rfl, he.symm⟩
            · obtain ⟨j, hj, hj'⟩ := ih y ht
              exact ⟨j, by omega, hj'⟩
        obtain ⟨j, hj, rfl⟩ := occurs i y hm
        by_cases h : N ≤ j
        · exact hz j h hd
        · have := List.le_sum_of_mem (hist_mem j N (by omega))
          have hsum : (history N).sum < B := by dsimp [B]; omega
          omega
      have hl := (next_spec (history i)).2 y hy0 hm ha
      have hh := hK (i+1) (by dsimp [i]; omega)
      change next (history i) ≤ y at hl
      change 2 * 10^(B+2) < next (history i) at hh
      omega
    by_contra! hm
    have bound (y : ℕ) (hp : 0 < y) (miss : ∀ n, term n ≠ y) (i : ℕ)
        (ha : allowed (term i) y) : term (i+1) ≤ y := by
      have absent (j : ℕ) : y ∉ history j := by
        induction j with
        | zero => simpa [history, term] using (miss 0).symm
        | succ i ih => exact fun h => (List.mem_cons.mp h).elim (miss (i+1) ∘ Eq.symm) ih
      exact (next_spec (history i)).2 y hp (absent i) ha
    have ones (y : ℕ) (hp : 0 < y) (hd : (Nat.digits 10 y).getLastD 0 = 1) :
        ∃ i, term i = y := by
      by_contra! miss
      obtain ⟨K, hK⟩ := large y
      obtain ⟨i, hi, hz⟩ := zeros K
      have ha : allowed (term i) y := by
        unfold allowed
        dsimp only
        rw [hz, hd, zero_add]
        exact one_dvd _
      exact (not_lt_of_ge (bound y hp miss i ha)) (hK (i+1) (by omega))
    have tail_digits : 0 < (Nat.digits 10 m).getLastD 0 ∧ (Nat.digits 10 m).getLastD 0 < 10 := by
      have hn : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr mp.ne'
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn]
      exact ⟨Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero _ mp.ne'),
        Nat.digits_lt_base (by decide) (List.getLast_mem hn)⟩
    let d := (Nat.digits 10 m).getLastD 0
    by_cases d1 : d = 1
    · exact hm _ (Classical.choose_spec (ones m mp d1))
    obtain ⟨K, hK⟩ := large m
    let B := (history K).sum + 1
    obtain ⟨x, hx, hp, hd, ha⟩ :
        ∃ x, B ≤ x ∧ 0 < x ∧ (Nat.digits 10 x).getLastD 0 = 1 ∧ allowed x m := by
      exact predecessor m B (by dsimp [d] at d1; omega) tail_digits.2
    obtain ⟨i, hi⟩ := ones x hp hd
    have hiK : K ≤ i := by
      by_contra! hc
      have := List.le_sum_of_mem (hist_mem i K hc.le)
      rw [hi] at this
      dsimp [B] at hx
      omega
    rw [← hi] at ha
    exact (not_lt_of_ge (bound m mp hm i ha)) (hK (i+1) (by omega))
