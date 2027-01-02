import OMAStatements.S_oeis_a008865_c2

open OMA.S_oeis_a008865_c2

private theorem qr (n q r : ℕ) (hn : 0 < n) (hr : r < n) :
    (n*q+r)/n = q ∧ (n*q+r)%n = r := by
  constructor
  · rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hr, Nat.add_zero]
  · simp [Nat.add_mod, Nat.mod_eq_of_lt hr]

private theorem digit (n i : ℕ) (hn : 2 ≤ n) (hi : i < n*n) :
    (∑ k ∈ Finset.range (i + 1),
      (-1 : ℤ) ^ k * (((i / n ^ k : ℕ) : ℤ) -
        (n : ℤ) * ((i / n ^ (k + 1) : ℕ) : ℤ))) =
      (i%n : ℕ) - (i/n : ℕ) := by
  by_cases hz : i = 0
  · subst i
    simp
  have hp (k : ℕ) (hk : 2 ≤ k) : i / n^k = 0 := by
    apply Nat.div_eq_of_lt
    exact hi.trans_le (by simpa [pow_two] using
      (pow_le_pow_right₀ (show 1 ≤ n by omega) hk : n^2 ≤ n^k))
  rw [← Finset.sum_subset (Finset.range_mono (show 2 ≤ i + 1 by omega))]
  · norm_num [Finset.sum_range_succ, hp 2 le_rfl]
    have hzero : (i : ℤ) / (n : ℤ)^2 = 0 := by exact_mod_cast hp 2 le_rfl
    have hd := congrArg (fun b : ℕ => (b : ℤ)) (Nat.mod_add_div i n)
    change ((i % n + n * (i/n) : ℕ) : ℤ) = i at hd
    push_cast at hd
    rw [hzero]
    linarith
  · intro k _ hk
    have hk' : 2 ≤ k := by simp only [Finset.mem_range] at hk; omega
    rw [hp k hk', hp (k+1) (by omega)]
    simp

private def poly (n q r : ℤ) : ℤ :=
  (r-q)*(r-q+1) + q*(n-q-1)*(n+1)

private theorem formula (n m : ℕ) (hn : 2 ≤ n) (hm : m < n*n) :
    2*f m n = poly n (m/n : ℕ) (m%n : ℕ) := by
  induction m with
  | zero =>
    simp [f, poly]
  | succ m ih =>
    let q := m/n
    let r := m%n
    have hd : n*q+r = m := by simpa [q, r, add_comm] using Nat.mod_add_div m n
    have hr : r < n := Nat.mod_lt _ (by omega)
    have he : f (m+1) n = f m n + ((m+1)%n : ℕ) - ((m+1)/n : ℕ) := by
      unfold f
      rw [Finset.sum_range_succ, digit n (m+1) hn hm]
      ring
    have ih' : 2*f m n = poly n q r := ih (by omega)
    change 2*f (m+1) n = _
    rw [he]
    by_cases hs : r+1 < n
    · have ht : m+1 = n*q+(r+1) := by omega
      have hqr := qr n q (r+1) (by omega) hs
      simp only [ht, hqr.1, hqr.2]
      have hv : 2 * f m n = poly n q r := ih'
      push_cast
      unfold poly at hv ⊢
      linarith [show poly n q ((r : ℤ)+1) =
        poly n q r + 2*((r : ℤ)+1-q) by unfold poly; ring]
    · have hn' : r+1 = n := by omega
      have ht : m+1 = n*(q+1)+0 := by rw [Nat.mul_succ]; omega
      have hqr := qr n (q+1) 0 (by omega) (by omega)
      simp only [ht, hqr.1, hqr.2]
      have hc : (r : ℤ)+1 = n := by exact_mod_cast hn'
      have hv : 2*f m n = poly n q ((n : ℤ)-1) := by
        rw [ih', show (r : ℤ) = n-1 by omega]
      push_cast
      linarith [show poly n ((q : ℤ)+1) 0 =
        poly n q ((n : ℤ)-1) - 2*((q : ℤ)+1) by unfold poly; ring]

theorem OMA.solution : type_of% @OMA.S_oeis_a008865_c2.main := by
  constructor
  · intro n hn
    let M := n*n-2
    have hM : M+2 = n*n := Nat.sub_add_cancel (by nlinarith)
    have hMr : n*(n-1)+(n-2) = M := by
      have h : n-1+1 = n := by omega
      have h' : n*(n-1)+n = n*n := by rw [← Nat.mul_succ]; exact congrArg (n * ·) h
      omega
    refine ⟨M, ?_, ⟨⟨by nlinarith, ?_⟩, ?_⟩⟩
    · unfold a
      have H := congrArg (fun b : ℕ => (b : ℤ)) hM
      change ((M+2 : ℕ) : ℤ) = ((n*n : ℕ) : ℤ) at H
      push_cast at H
      nlinarith
    · have H := formula n M hn (by omega)
      have hqr := qr n (n-1) (n-2) (by omega) (by omega)
      rw [hMr] at hqr
      rw [hqr.1, hqr.2] at H
      simp [poly, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub hn] at H
      nlinarith
    · intro m hm
      change 1 ≤ m ∧ f m n = 0 at hm
      by_contra! h
      let q := m/n
      let r := m%n
      have hd : n*q+r = m := by simpa [q, r, add_comm] using Nat.mod_add_div m n
      have hr : r < n := Nat.mod_lt _ (by omega)
      have hq : q < n := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
      have H := formula n m hn (by omega)
      rw [hm.2, mul_zero] at H
      change 0 = poly n q r at H
      unfold poly at H
      have h1 : 0 ≤ ((r : ℤ)-q)*(r-q+1) := by
        by_cases h' : (q : ℤ) ≤ r
        · exact mul_nonneg (by omega) (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have hqi : (q : ℤ) < n := by exact_mod_cast hq
      have hq0 : 0 ≤ (q : ℤ) := by positivity
      have h2 : 0 ≤ (q : ℤ)*(n-q-1)*(n+1) :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      have h3 : (q : ℤ)*(n-q-1)*(n+1) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with hz | hz
      · rcases mul_eq_zero.mp hz with hz | hz
        · have : q = 0 := by omega
          have : m = r := by simpa [this] using hd.symm
          have : 0 < ((r : ℤ)-q)*(r-q+1) := mul_pos (by omega) (by omega)
          linarith
        · have hqn : q = n-1 := by omega
          rw [hqn] at hd
          have hrs : r+2 < n := by omega
          have : 0 < ((r : ℤ)-q)*(r-q+1) := mul_pos_of_neg_of_neg (by omega) (by omega)
          linarith
      · omega
  · intro n hn
    let N := n*n-2
    let t := n*(n-1)/2
    have hpar : n*(n-1)%2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · simp [Nat.mul_mod, h]
      · have h' : (n-1)%2 = 0 := by omega
        simp [Nat.mul_mod, h, h']
    have ht : 2*t = n*(n-1) := by
      have h := Nat.mod_add_div (n*(n-1)) 2
      rw [hpar, Nat.zero_add] at h
      exact h
    have hn1 : n-1+1 = n := by omega
    have hmul : n*(n-1)+n = n*n := by rw [← Nat.mul_succ]; exact congrArg (n * ·) hn1
    have ht' : 2 ≤ t := by nlinarith
    let k := t-2
    have hk : k+2 = t := by dsimp [k]; omega
    have hN : N+2 = n*n := Nat.sub_add_cancel (by nlinarith)
    have hkn : k+2 ≤ N := by omega
    have hL := Nat.choose_succ_right_eq N k
    have hR := Nat.choose_succ_right_eq N (k+1)
    let x : ℤ := N.choose k
    let y : ℤ := N.choose (k+1)
    let z : ℤ := N.choose (k+2)
    have eL : y*((k : ℤ)+1) = x*((N : ℤ)-k) := by
      dsimp [x, y]
      have H := congrArg (fun b : ℕ => (b : ℤ)) hL
      change ((N.choose (k+1) * (k+1) : ℕ) : ℤ) =
        ((N.choose k * (N-k) : ℕ) : ℤ) at H
      push_cast [Nat.cast_sub (show k ≤ N by omega)] at H
      exact H
    have eR : z*((k : ℤ)+2) = y*((N : ℤ)-(k+1)) := by
      dsimp [y, z]
      have H := congrArg (fun b : ℕ => (b : ℤ)) hR
      change ((N.choose (k+2) * (k+2) : ℕ) : ℤ) =
        ((N.choose (k+1) * (N-(k+1)) : ℕ) : ℤ) at H
      push_cast [Nat.cast_sub (show k+1 ≤ N by omega)] at H
      exact H
    have en : 2*(k : ℤ)+4 = (n : ℤ)*((n : ℤ)-1) := by
      have h := ht
      rw [← hk] at h
      have H := congrArg (fun b : ℕ => (b : ℤ)) h
      change ((2*(k+2) : ℕ) : ℤ) = ((n*(n-1) : ℕ) : ℤ) at H
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at H
      linarith
    have eN : (N : ℤ)+2 = (n : ℤ)*(n : ℤ) := by exact_mod_cast hN
    have eL' : (n+1 : ℤ)*(y*(n-2)-x*n) = 0 := by
      linear_combination 2*eL - y*en + x*(2*eN-en)
    have eR' : (n-1 : ℤ)*(z*n-y*(n+2)) = 0 := by
      linear_combination 2*eR - z*en + y*(2*eN-en)
    have hl := (mul_eq_zero.mp eL').resolve_left (by omega)
    have hr := (mul_eq_zero.mp eR').resolve_left (by omega)
    have hy : 0 < y := by
      dsimp [y]
      exact_mod_cast Nat.choose_pos (show k+1 ≤ N by omega)
    refine ⟨N, k, ?_, hkn, ?_, ?_, ?_⟩
    · unfold a
      nlinarith only [eN]
    · have : x < y := by nlinarith
      dsimp [x, y, z] at this
      exact_mod_cast this
    · have : y < z := by nlinarith
      dsimp [x, y, z] at this
      exact_mod_cast this
    · have H : (n : ℤ)*(x+z-2*y) = 0 := by linear_combination hr - hl
      have : x+z = 2*y := by
        have hz := (mul_eq_zero.mp H).resolve_left (by omega)
        omega
      dsimp [x, y, z] at this
      exact_mod_cast this
