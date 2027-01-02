import OMAStatements.S_oeis_a274000_c2

open OMA.S_oeis_a274000_c2

private theorem term_iff (p : ℕ) : IsTerm p ↔ AllPowers p := by
  constructor
  · rintro ⟨hp, n, rfl, hn⟩
    refine ⟨hp, n, rfl, fun k => ?_⟩
    rw [← pow_mul, Nat.mul_comm k n, pow_mul]
    exact hn.trans (by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (4 ^ n) 1 k)
  · rintro ⟨hp, n, rfl, hn⟩
    exact ⟨hp, n, rfl, by simpa using hn 1⟩

private def remPow (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a ^ e % m
  | fuel + 1, e =>
    let r := remPow m a fuel (e / 2)
    (r * r * a ^ (e % 2)) % m

private theorem remPow_eq (m a fuel e : ℕ) : remPow m a fuel e = a ^ e % m := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    rw [remPow, ih]
    have hm := Nat.mod_modEq (a ^ (e / 2)) m
    have he : e / 2 + e / 2 + e % 2 = e := by omega
    simpa only [Nat.ModEq, ← pow_add, he] using
      (hm.mul hm).mul (Nat.ModEq.refl (a ^ (e % 2)))

private theorem remPow_zmod (p a e : ℕ) :
    (a : ZMod p) ^ e = 1 ↔ remPow p a 58 e = 1 % p := by
  rw [remPow_eq, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']

private theorem prime_in_factors (q : ℕ) (hq : q.Prime) (fs : List (ℕ × ℕ))
    (hf : ∀ t ∈ fs, t.1.Prime) (hd : q ∣ (fs.map fun t => t.1 ^ t.2).prod) :
    ∃ t ∈ fs, q = t.1 := by
  induction fs with
  | nil => simp [hq.not_dvd_one] at hd
  | cons t ts ih =>
    rw [List.map_cons, List.prod_cons, hq.dvd_mul] at hd
    rcases hd with hd | hd
    · refine ⟨t, List.mem_cons_self, ?_⟩
      exact (Nat.prime_dvd_prime_iff_eq hq (hf t List.mem_cons_self)).mp (hq.dvd_of_dvd_pow hd)
    · obtain ⟨u, hu, hqu⟩ := ih (fun u hu => hf u (List.mem_cons_of_mem _ hu)) hd
      exact ⟨u, List.mem_cons_of_mem _ hu, hqu⟩

private theorem prime_cert (p a : ℕ) (fs : List (ℕ × ℕ))
    (hprod : (fs.map fun t => t.1 ^ t.2).prod = p - 1)
    (hf : ∀ t ∈ fs, t.1.Prime)
    (ha : remPow p a 58 (p - 1) = 1 % p)
    (hcheck : fs.all (fun t => decide (remPow p a 58 ((p - 1) / t.1) ≠ 1 % p)) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p) ((remPow_zmod p a (p - 1)).mpr ha)
  intro q hq hd
  obtain ⟨t, ht, rfl⟩ := prime_in_factors q hq fs hf (hprod.symm ▸ hd)
  exact fun he => (of_decide_eq_true (List.all_eq_true.mp hcheck _ ht))
    ((remPow_zmod p a _).mp he)

private theorem term_cert (p n : ℕ) (hp : p.Prime) (hn : p = n ^ 2 + 1)
    (he : remPow p 4 58 n = 1 % p) : IsTerm p := by
  refine ⟨hp, n, hn, (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp ?_⟩
  rw [Nat.ModEq, ← remPow_eq p 4 58 n, he]

private theorem candidates :
    (List.range 387).filter (fun n =>
      decide (remPow (n ^ 2 + 1) 4 9 n = 1 % (n ^ 2 + 1))) =
      [0, 2, 4, 16, 216, 256, 386] := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem small_terms (p : ℕ) (hp : p ∈ [5, 17, 257, 65537, 148997]) :
    IsTerm p := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact term_cert 5 2 (by norm_num) (by decide) (by decide)
  · exact term_cert 17 4 (by norm_num) (by decide) (by decide)
  · exact term_cert 257 16 (by norm_num) (by decide) (by decide)
  · exact term_cert 65537 256 (by norm_num) (by decide) (by decide)
  · exact term_cert 148997 386 (by norm_num) (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem large_terms (p : ℕ) (hp : p ∈ [405458497, 3497539601, 139251776898727937]) :
    IsTerm p := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · refine term_cert 405458497 20136 ?_ (by decide) (by decide)
    refine prime_cert _ 5 [(2, 6), (3, 2), (839, 2)] (by decide) ?_ (by decide) (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num
  · refine term_cert 3497539601 59140 ?_ (by decide) (by decide)
    refine prime_cert _ 3 [(2, 4), (5, 2), (2957, 2)] (by decide) ?_ (by decide) (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num
  · refine term_cert 139251776898727937 373164544 ?_ (by decide) (by decide)
    refine prime_cert _ 3 [(2, 18), (728837, 2)] (by decide) ?_ (by decide) (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> norm_num

theorem OMA.solution : type_of% @OMA.S_oeis_a274000_c2.main := by
  refine ⟨term_iff, ?_, ?_⟩
  · intro p hp
    rw [← term_iff]
    refine ⟨?_, small_terms p⟩
    rintro ⟨prime, n, rfl, hd⟩
    have bound : n < 387 := by
      by_contra! h
      have hm := Nat.mul_le_mul h h
      nlinarith
    have hd' := (Nat.modEq_iff_dvd' (Nat.one_le_pow n 4 (by decide))).mpr hd
    have hm : n ∈ (List.range 387).filter (fun n =>
        decide (remPow (n ^ 2 + 1) 4 9 n = 1 % (n ^ 2 + 1))) := by
      exact List.mem_filter.mpr ⟨List.mem_range.mpr bound,
        decide_eq_true (by rw [remPow_eq]; exact hd'.symm)⟩
    rw [candidates] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at prime
    · norm_num
    · norm_num
    · norm_num
    · norm_num at prime
    · norm_num
    · norm_num
  · intro p hp
    exact (term_iff p).mp (large_terms p hp)
