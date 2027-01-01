import OMAStatements.S_oeis_a207872_c2

open OMA.S_oeis_a207872_c2

private theorem foldBits (bs : List Bool) (a : ℕ) :
    bs.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) a =
    a * 2 ^ bs.length + reversedBinary bs := by
  induction bs generalizing a with
  | nil => simp [reversedBinary]
  | cons b bs ih =>
    simp only [reversedBinary, List.foldl_cons, List.length_cons, Nat.mul_zero, Nat.zero_add]
    change bs.foldl _ (2 * a + (if b then 1 else 0)) =
      a * 2 ^ (bs.length + 1) + bs.foldl _ (if b then 1 else 0)
    rw [ih, ih]
    rw [pow_succ]
    ring

private theorem bitCons (b : Bool) (bs : List Bool) :
    reversedBinary (b :: bs) = (if b then 1 else 0) * 2 ^ bs.length + reversedBinary bs := by
  simpa [reversedBinary] using foldBits bs (if b then 1 else 0)

private theorem oddBits (bs : List Bool) (h : bs.getLast? = some true) :
    Odd (reversedBinary bs) := by
  have endSplit : ∃ xs, bs = xs ++ [true] := by
    exact List.getLast?_eq_some_iff.mp h
  obtain ⟨xs, rfl⟩ := endSplit
  simp only [reversedBinary, List.foldl_append, List.foldl_cons, List.foldl_nil, if_true]
  exact ⟨_, rfl⟩

private theorem halfValue (bs : List Bool) (h : bs.getLast? = some true) :
    atHalf bs = (reversedBinary bs : ℚ) / 2 ^ (bs.length - 1) := by
  induction bs with
  | nil => simp at h
  | cons b bs ih =>
    cases bs with
    | nil =>
      have hb : b = true := by simpa using h
      subst b
      norm_num [atHalf, reversedBinary]
    | cons c cs =>
      have ht : (c :: cs).getLast? = some true := by simpa using h
      rw [atHalf, ih ht, bitCons b (c :: cs)]
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      simp only [pow_succ]
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.cast_zero, Nat.cast_one] <;>
        field_simp <;> ring

private theorem halfNum (bs : List Bool) (h : bs.getLast? = some true) :
    (atHalf bs).num = reversedBinary bs := by
  rw [halfValue bs h]
  let d : ℕ := 2 ^ (bs.length - 1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : Nat.Coprime (reversedBinary bs) d :=
    (oddBits bs h).coprime_two_right.pow_right _
  have hn := Rat.num_div_eq_of_coprime (a := (reversedBinary bs : ℤ))
    (b := (d : ℤ)) (by exact_mod_cast hd) (by simpa only [Int.natAbs_natCast] using hc)
  simpa only [Rat.intCast_natCast, d, Rat.natCast_pow, Nat.cast_ofNat] using hn

private theorem fibAppend (xs ys : List Bool) (k : ℕ) :
    fibValue (xs ++ ys) (Nat.fib k) (Nat.fib (k + 1)) =
      fibValue xs (Nat.fib k) (Nat.fib (k + 1)) +
      fibValue ys (Nat.fib (k + xs.length)) (Nat.fib (k + xs.length + 1)) := by
  induction xs generalizing k with
  | nil => simp [fibValue]
  | cons b xs ih =>
    simp only [List.cons_append, fibValue, List.length_cons]
    rw [← Nat.fib_add_two, ih]
    rw [show k + (xs.length + 1) = k + 1 + xs.length by omega]
    exact (Nat.add_assoc _ _ _).symm

private theorem fibZeros (m k : ℕ) :
    fibValue (List.replicate m false) (Nat.fib k) (Nat.fib (k + 1)) = 0 := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simpa [List.replicate_succ, fibValue, ← Nat.fib_add_two] using ih (k + 1)

private theorem adjacentAppend (xs ys : List Bool)
    (hx : noAdjacent xs = true) (hy : noAdjacent (false :: ys) = true) :
    noAdjacent (xs ++ false :: ys) = true := by
  induction xs with
  | nil => exact hy
  | cons b xs ih =>
    cases xs with
    | nil => simpa [noAdjacent] using hy
    | cons c cs =>
      simp only [noAdjacent, Bool.and_eq_true] at hx
      simpa only [List.cons_append, noAdjacent, Bool.and_eq_true] using
        And.intro hx.1 (ih hx.2)

private theorem adjacentZeros (m : ℕ) :
    noAdjacent (List.replicate m false ++ [true]) = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    cases m <;> simpa [List.replicate_succ, noAdjacent] using ih

private theorem represent (k n : ℕ) (hn : n < Nat.fib (k + 2)) :
    ∃ bs : List Bool, bs.length ≤ k ∧ (n ≠ 0 → bs.getLast? = some true) ∧
      noAdjacent bs = true ∧ fibValue bs 1 2 = n := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨[], by simp, by simp, rfl, rfl⟩
    cases k with
    | zero => norm_num [Nat.fib] at hn
              omega
    | succ k =>
      cases k with
      | zero =>
        have : n = 1 := by norm_num [Nat.fib] at hn; omega
        subst n
        exact ⟨[true], by decide, fun _ => rfl, rfl, rfl⟩
      | succ k =>
        by_cases hlt : n < Nat.fib (k + 3)
        · obtain ⟨bs, hl, hh, ha, hv⟩ := ih (k + 1) (by omega) n hlt
          exact ⟨bs, by omega, hh, ha, hv⟩
        · have hrem : n - Nat.fib (k + 3) < Nat.fib (k + 2) := by
            rw [show k + 1 + 1 + 2 = k + 2 + 2 by omega, Nat.fib_add_two] at hn
            change n < Nat.fib (k + 2) + Nat.fib (k + 3) at hn
            omega
          obtain ⟨bs, hl, _, ha, hv⟩ := ih k (by omega) _ hrem
          let m := k + 2 - bs.length - 1
          refine ⟨bs ++ List.replicate m false ++ [true], ?_, ?_, ?_, ?_⟩
          · simp [m]; omega
          · simp
          · rw [List.append_assoc]
            have hm : m = (m - 1) + 1 := by dsimp [m]; omega
            rw [hm, List.replicate_succ, List.cons_append]
            apply adjacentAppend _ _ ha
            simpa only [List.replicate_succ, List.cons_append] using adjacentZeros ((m - 1) + 1)
          · change fibValue _ (Nat.fib 2) (Nat.fib 3) = n
            rw [fibAppend, fibAppend]
            have hv' : fibValue bs (Nat.fib 2) (Nat.fib 3) = _ := hv
            rw [hv', fibZeros]
            simp only [fibValue, if_true, Nat.add_zero, List.length_append, List.length_replicate,
              Nat.zero_add]
            have hi : 2 + (bs.length + m) = k + 3 := by dsimp [m]; omega
            rw [hi]
            omega

theorem OMA.solution : type_of% @OMA.S_oeis_a207872_c2.main := by
  intro n hn
  constructor
  · have hb : ∀ j : ℕ, j < Nat.fib (j + 2) := by
      intro j
      induction j with
      | zero => decide
      | succ j ih =>
        have hs := Nat.fib_add_two_strictMono (Nat.lt_succ_self j)
        change Nat.fib (j + 2) < Nat.fib (j + 1 + 2) at hs
        omega
    obtain ⟨bs, _, ht, ha, hv⟩ := represent n n (hb n)
    exact ⟨bs, ht (by omega), ha, hv⟩
  · intro bs ht _ _
    exact halfNum bs ht
