import OMAStatements.S_oeis_a309285_c3

/-!
Proof of `OMA.S_oeis_a309285_c3.main`.

For every `n ≥ 2` and every candidate `k` satisfying `IsCandidate n k` (in particular, the
least candidate `k = a(n)`), we have `p = Nat.nth Nat.Prime (n - 1) ≥ 3`, so `2 < p` and
hence `2 ^ h ≡ -1 (mod k)` where `h = (k - 1) / 2 = 2 ^ e * m` with `m` odd.

The proof follows the elementary order argument from `oeis-a309285`:
1. Any prime `q` with `q ^ h ≡ -1 (mod k)` cannot be a square modulo `k`, because a square
   root modulo each prime divisor `r ∣ k` would produce an element of exact order
   `2 ^ (e + 2)` in `(ZMod r)ˣ`, forcing `r ≡ 1 (mod 2 ^ (e + 2))` for every prime `r ∣ k`
   and hence `k ≡ 1 (mod 2 ^ (e + 2))`, contradicting `2 ^ (e + 1) ∥ k - 1`.
2. Since `p ^ h ≡ 1 (mod k)` and `2 ^ h ≡ -1 (mod k)` for odd `k`, for every prime power
   `r ^ a ∥ k` the group `(ZMod (r ^ a))ˣ` is cyclic and contains `2 ^ m` of order
   `2 ^ (e + 1)`, which forces the discrete logarithm of `p` to be even; hence `p` is a
   square modulo each prime power divisor of `k`, and thus modulo `k` by the Chinese
   remainder theorem.
-/

namespace OMA.P_oeis_a309285_c3

open OMA.S_oeis_a309285_c3

/-- If every prime divisor of a nonzero natural number `k` is `1` modulo `M`, then `k ≡ 1 [MOD M]`. -/
private theorem mod_one_of_prime_dvd (M : ℕ) : ∀ k : ℕ, k ≠ 0 →
    (∀ r : ℕ, r.Prime → r ∣ k → r ≡ 1 [MOD M]) → k ≡ 1 [MOD M] := by
  intro k
  induction k using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _ _; exact Nat.ModEq.refl 1
  | prime p hp => intro _ h; exact h p hp dvd_rfl
  | mul a b iha ihb =>
    intro hab h
    have ha : a ≠ 0 := left_ne_zero_of_mul hab
    have hb : b ≠ 0 := right_ne_zero_of_mul hab
    have h1 := iha ha (fun r hr hd => h r hr (Dvd.dvd.mul_right hd b))
    have h2 := ihb hb (fun r hr hd => h r hr (Dvd.dvd.mul_left hd a))
    simpa using h1.mul h2

/-- If `k = 2 * h + 1` with `h = 2 ^ e * m` (`m` odd) and `q ^ h = -1` in `ZMod k`,
then `q` is not a square in `ZMod k`. -/
private theorem not_isSquare_of_pow_eq_neg_one (k h e m q : ℕ)
    (hk : k = 2 * h + 1) (hh : h = 2 ^ e * m) (hm : Odd m)
    (hq : (q : ZMod k) ^ h = -1) : ¬ IsSquare (q : ZMod k) := by
  rintro ⟨s, hs⟩
  have key : ∀ r : ℕ, r.Prime → r ∣ k → r ≡ 1 [MOD 2 ^ (e + 1 + 1)] := by
    intro r hr hrk
    have : Fact r.Prime := ⟨hr⟩
    have hr2 : r ≠ 2 := by
      rintro rfl
      omega
    have hr3 : 2 < r := by
      have := hr.two_le
      omega
    have : Fact (2 < r) := ⟨hr3⟩
    have hs' : (q : ZMod r) = ZMod.castHom hrk (ZMod r) s * ZMod.castHom hrk (ZMod r) s := by
      have := congrArg (ZMod.castHom hrk (ZMod r)) hs
      rwa [map_natCast, map_mul] at this
    have hq' : (q : ZMod r) ^ h = -1 := by
      have := congrArg (ZMod.castHom hrk (ZMod r)) hq
      rwa [map_pow, map_natCast, map_neg, map_one] at this
    set z : ZMod r := ZMod.castHom hrk (ZMod r) s
    set y : ZMod r := z ^ m
    have h1 : y ^ 2 ^ (e + 1) = -1 := by
      have e1 : z ^ (m * 2 ^ (e + 1)) = (z * z) ^ h := by
        rw [← pow_two, ← pow_mul, hh]
        congr 1
        ring
      change (z ^ m) ^ 2 ^ (e + 1) = -1
      rw [← pow_mul, e1, ← hs', hq']
    have h2 : ¬ y ^ 2 ^ (e + 1) = 1 := by
      rw [h1]
      exact ZMod.neg_one_ne_one
    have h3 : y ^ 2 ^ (e + 1 + 1) = 1 := by
      rw [pow_succ 2 (e + 1), pow_mul, h1, neg_one_sq]
    have ho : orderOf y = 2 ^ (e + 1 + 1) := orderOf_eq_prime_pow h2 h3
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by positivity)] at h3
      exact zero_ne_one h3
    have h4 : orderOf y ∣ r - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hy0)
    rw [ho] at h4
    exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ r)).mpr h4).symm
  have hk0 : k ≠ 0 := by omega
  have hmod := mod_one_of_prime_dvd (2 ^ (e + 1 + 1)) k hk0 key
  have hd : 2 ^ (e + 1 + 1) ∣ k - 1 :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ k)).mp hmod.symm
  have hk1 : k - 1 = 2 ^ (e + 1) * m := by
    rw [hk, hh, Nat.add_sub_cancel]
    ring
  rw [hk1, pow_succ 2 (e + 1)] at hd
  have h2m : 2 ∣ m := Nat.dvd_of_mul_dvd_mul_left (by positivity) hd
  exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h2m)

/-- An element of a monoid with a positive power equal to `1` is a unit. -/
private theorem exists_unit_of_pow_eq_one {R : Type*} [Monoid R] (x : R) (n : ℕ)
    (hn : n ≠ 0) (hx : x ^ n = 1) : ∃ u : Rˣ, (u : R) = x := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ⟨⟨x, x ^ n', by rw [← pow_succ']; exact hx, by rw [← pow_succ]; exact hx⟩, rfl⟩

/-- In a finite cyclic group containing an element of exact order `2 ^ (e + 1)`, any element
satisfying `u ^ (2 ^ e * m) = 1` with `m` odd is a square. -/
private theorem isSquare_of_cyclic {G : Type*} [Group G] [IsCyclic G] [Finite G]
    (u w : G) (h e m : ℕ) (hh : h = 2 ^ e * m) (hm : Odd m)
    (hu : u ^ h = 1) (hw1 : ¬ w ^ 2 ^ e = 1) (hw2 : w ^ 2 ^ (e + 1) = 1) :
    ∃ v : G, u = v * v := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hog : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  have how : orderOf w = 2 ^ (e + 1) := orderOf_eq_prime_pow hw1 hw2
  have hd : 2 ^ (e + 1) ∣ orderOf g := by
    rw [hog, ← how]
    exact orderOf_dvd_natCard w
  obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff u g).mp (mem_powers_iff_mem_zpowers.mpr (hg u))
  have h1 : g ^ (i * h) = 1 := by rw [pow_mul, hi, hu]
  have h2 : 2 ^ (e + 1) ∣ i * h := hd.trans (orderOf_dvd_of_pow_eq_one h1)
  have h3 : 2 ∣ i * m := by
    have e1 : i * h = 2 ^ e * (i * m) := by
      rw [hh]
      ring
    have e2 : 2 ^ e * 2 ∣ 2 ^ e * (i * m) := by
      rw [← e1, ← pow_succ]
      exact h2
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) e2
  have h4 : 2 ∣ i := by
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h3 with h | h
    · exact h
    · exact absurd (even_iff_two_dvd.mpr h) (Nat.not_even_iff_odd.mpr hm)
  obtain ⟨t, rfl⟩ := h4
  refine ⟨g ^ t, ?_⟩
  rw [← hi, ← pow_add]
  congr 1
  ring

/-- If `c ^ h = 1` and `2 ^ h = -1` in `ZMod j` for odd `j` and `h = 2 ^ e * m` (`m` odd),
then `c` is a square in `ZMod j`. -/
private theorem isSquare_of_pow_eq_one_and_two (h e m c : ℕ)
    (hh : h = 2 ^ e * m) (hm : Odd m) : ∀ j : ℕ, Odd j →
    (c : ZMod j) ^ h = 1 → ((2 : ℕ) : ZMod j) ^ h = -1 → IsSquare (c : ZMod j) := by
  have hh0 : h ≠ 0 := by
    rw [hh]
    refine mul_ne_zero (by positivity) ?_
    rintro rfl
    exact absurd hm Nat.not_odd_zero
  intro j
  induction j using Nat.recOnPosPrimePosCoprime with
  | prime_pow r a hr ha =>
    intro hodd hc h2
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) ((Nat.even_pow).mpr ⟨even_two, ha.ne'⟩)
    have : IsCyclic (ZMod (r ^ a))ˣ := ZMod.isCyclic_units_of_prime_pow r hr hr2 a
    have hlt : 2 < r ^ a := by
      have h3 : 3 ≤ r := by
        have := hr.two_le
        omega
      calc 2 < r := by omega
        _ = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ a := Nat.pow_le_pow_right (by omega) ha
    have : Fact (2 < r ^ a) := ⟨hlt⟩
    have : NeZero (r ^ a) := ⟨by omega⟩
    obtain ⟨uc, huc⟩ := exists_unit_of_pow_eq_one (c : ZMod (r ^ a)) h hh0 hc
    obtain ⟨u2, hu2⟩ := exists_unit_of_pow_eq_one ((2 : ℕ) : ZMod (r ^ a)) (2 * h) (by omega)
      (by rw [pow_mul', h2, neg_one_sq])
    have e1 : uc ^ h = 1 :=
      Units.ext (by rw [Units.val_pow_eq_pow_val, huc, hc, Units.val_one])
    have e2 : (u2 ^ m) ^ 2 ^ e = -1 := by
      apply Units.ext
      rw [← pow_mul, Units.val_pow_eq_pow_val, hu2, Units.val_neg, Units.val_one, ← h2, hh]
      congr 1
      ring
    have e3 : ¬ (u2 ^ m) ^ 2 ^ e = 1 := by
      rw [e2]
      intro hneg
      have := congrArg Units.val hneg
      rw [Units.val_neg, Units.val_one] at this
      exact ZMod.neg_one_ne_one this
    have e4 : (u2 ^ m) ^ 2 ^ (e + 1) = 1 := by
      rw [pow_succ 2 e, pow_mul, e2, neg_one_sq]
    obtain ⟨v, hv⟩ := isSquare_of_cyclic uc (u2 ^ m) h e m hh hm e1 e3 e4
    exact ⟨(v : ZMod (r ^ a)), by rw [← huc, hv, Units.val_mul]⟩
  | zero =>
    intro h0
    exact absurd h0 Nat.not_odd_zero
  | one =>
    intro _ _ _
    exact ⟨0, Subsingleton.elim _ _⟩
  | coprime a b ha hb hab iha ihb =>
    intro hodd hc h2
    have oab := Nat.odd_mul.mp hodd
    have da : a ∣ a * b := Dvd.intro b rfl
    have db : b ∣ a * b := Dvd.intro_left a rfl
    obtain ⟨x, hx⟩ := iha oab.1
      (by
        have := congrArg (ZMod.castHom da (ZMod a)) hc
        rwa [map_pow, map_natCast, map_one] at this)
      (by
        have := congrArg (ZMod.castHom da (ZMod a)) h2
        rwa [map_pow, map_natCast, map_neg, map_one] at this)
    obtain ⟨y, hy⟩ := ihb oab.2
      (by
        have := congrArg (ZMod.castHom db (ZMod b)) hc
        rwa [map_pow, map_natCast, map_one] at this)
      (by
        have := congrArg (ZMod.castHom db (ZMod b)) h2
        rwa [map_pow, map_natCast, map_neg, map_one] at this)
    refine ⟨(ZMod.chineseRemainder hab).symm (x, y), ?_⟩
    apply (ZMod.chineseRemainder hab).injective
    rw [map_mul, RingEquiv.apply_symm_apply, map_natCast, Prod.ext_iff]
    exact ⟨by simpa using hx, by simpa using hy⟩

private theorem zmod_pow_eq_one {k p h : ℕ} (hk : 1 < k) (hp : p ^ h % k = 1) :
    (p : ZMod k) ^ h = 1 := by
  have hcast : ((p ^ h : ℕ) : ZMod k) = ((1 : ℕ) : ZMod k) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [hp, Nat.mod_eq_of_lt hk])
  simpa only [Nat.cast_pow, Nat.cast_one] using hcast

private theorem zmod_pow_eq_neg_one {k q h : ℕ} (hq : (q ^ h + 1) % k = 0) :
    (q : ZMod k) ^ h = -1 := by
  have hcast : ((q ^ h + 1 : ℕ) : ZMod k) = ((0 : ℕ) : ZMod k) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by simpa using hq)
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_zero] at hcast
  exact eq_neg_of_add_eq_zero_left hcast

private theorem exists_sq_mod_of_isSquare {k p : ℕ} (hk : 0 < k) (hsq : IsSquare (p : ZMod k)) :
    ∃ x : ℕ, x ^ 2 % k = p % k := by
  obtain ⟨y, hy⟩ := hsq
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  refine ⟨y.val, ?_⟩
  have hcast : ((y.val ^ 2 : ℕ) : ZMod k) = (p : ZMod k) := by
    rw [Nat.cast_pow, ZMod.natCast_zmod_val, pow_two, ← hy]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast

private theorem isSquare_of_exists_sq_mod {k q : ℕ} (hsq : ∃ x : ℕ, x ^ 2 % k = q % k) :
    IsSquare (q : ZMod k) := by
  obtain ⟨x, hx⟩ := hsq
  refine ⟨(x : ZMod k), ?_⟩
  have hcast : ((x ^ 2 : ℕ) : ZMod k) = (q : ZMod k) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hx
  rw [Nat.cast_pow, pow_two] at hcast
  exact hcast.symm

end OMA.P_oeis_a309285_c3

open OMA.S_oeis_a309285_c3 OMA.P_oeis_a309285_c3 in
/-- For every `n ≥ 2`, the least prime quadratic residue modulo the least candidate `a(n)`
(and indeed modulo any candidate `k`) is the `n`-th prime `p_n`. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a309285_c3.main := by
  intro n k hn hleast
  have hc : IsCandidate n k := hleast.1
  have hp_prime : (Nat.nth Nat.Prime (n - 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hp_gt2 : 2 < Nat.nth Nat.Prime (n - 1) := by
    have := Nat.add_two_le_nth_prime (n - 1)
    omega
  obtain ⟨hk1, hodd, -, hP_mod, hQ_mod⟩ := hc
  obtain ⟨h, rfl⟩ := hodd
  have hh0 : h ≠ 0 := by omega
  obtain ⟨e, m, hm, hh⟩ := Nat.exists_eq_two_pow_mul_odd hh0
  have hdiv : (2 * h + 1 - 1) / 2 = h := by omega
  simp only [hdiv] at hP_mod hQ_mod
  have hP : ((Nat.nth Nat.Prime (n - 1) : ℕ) : ZMod (2 * h + 1)) ^ h = 1 :=
    zmod_pow_eq_one hk1 hP_mod
  have hQ : ∀ q : ℕ, q.Prime → q < Nat.nth Nat.Prime (n - 1) →
      (q : ZMod (2 * h + 1)) ^ h = -1 :=
    fun q hq hqp => zmod_pow_eq_neg_one (hQ_mod q hq hqp)
  have h2 : ((2 : ℕ) : ZMod (2 * h + 1)) ^ h = -1 := hQ 2 Nat.prime_two hp_gt2
  refine ⟨⟨hp_prime, exists_sq_mod_of_isSquare (by omega)
    (isSquare_of_pow_eq_one_and_two h e m (Nat.nth Nat.Prime (n - 1)) hh hm
      (2 * h + 1) ⟨h, rfl⟩ hP h2)⟩, ?_⟩
  intro q ⟨hq_prime, hq_sq⟩
  by_contra hlt
  exact not_isSquare_of_pow_eq_neg_one (2 * h + 1) h e m q rfl hh hm
    (hQ q hq_prime (Nat.lt_of_not_ge hlt)) (isSquare_of_exists_sq_mod hq_sq)
