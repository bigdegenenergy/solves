import OMAStatements.S_oeis_a247940_c2
open OMA.S_oeis_a247940_c2
open Matrix

namespace OMA.P_oeis_a247940_c2

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

def M {R : Type*} [Ring R] (a : R) : Mat R := !![a, 1; 1, 0]

def U {R : Type*} [Ring R] (a : R) : Mat R := !![0, 1; 1, -a]

lemma MU {R : Type*} [CommRing R] (a : R) : M a * U a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

lemma Msq {R : Type*} [CommRing R] (a : R) : M a ^ 2 = a • M a + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

lemma Usq {R : Type*} [CommRing R] (a : R) : U a ^ 2 = (-a) • U a + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, add_comm]

lemma traceRec {q : ℕ} {X : Mat (ZMod q)} {A : ℤ}
    (h : X ^ 2 = (A : ZMod q) • X + 1) (h0 : trace (1 : Mat (ZMod q)) = 2)
    (h1 : trace X = (A : ZMod q)) :
    ∀ n, trace (X ^ n) = (v A n : ZMod q)
  | 0 => by simpa [v] using h0
  | 1 => by simpa [v] using h1
  | n + 2 => by
      rw [pow_add, h, mul_add, mul_smul_comm, mul_one, ← pow_succ,
        trace_add, trace_smul, smul_eq_mul, traceRec h h0 h1 (n + 1), traceRec h h0 h1 n]
      simp [v]

lemma trM (A : ℤ) (q n : ℕ) : trace (M (A : ZMod q) ^ n) = (v A n : ZMod q) :=
  traceRec (Msq _) (by simp [trace, Fin.sum_univ_two]) (by simp [M, trace, Fin.sum_univ_two]) n

lemma trU (A : ℤ) (q n : ℕ) : trace (U (A : ZMod q) ^ n) = (v (-A) n : ZMod q) :=
  traceRec (by simpa using Usq (A : ZMod q)) (by simp [trace, Fin.sum_univ_two])
    (by simp [U, trace, Fin.sum_univ_two]) n

lemma vneg (A : ℤ) : ∀ n, v (-A) n = (-1) ^ n * v A n
  | 0 => by simp [v]
  | 1 => by simp [v]
  | n + 2 => by
      rw [v, v, vneg A (n + 1), vneg A n, pow_succ, pow_succ]
      ring

lemma traceDvd {A : ℤ} {q m n : ℕ} {s : ℤ}
    (h : M (A : ZMod q) ^ (m + n) = (s : ZMod q) • (1 : Mat (ZMod q)))
    (hs : s * (-1) ^ n = -1) : (q : ℤ) ∣ v A m + v A n := by
  have he := congrArg (fun X => trace (X * U (A : ZMod q) ^ n)) h
  have hab := pow_mul_pow_eq_one n (MU (A : ZMod q))
  simp only [pow_add, mul_assoc, hab, mul_one, smul_mul_assoc,
    one_mul, trace_smul, smul_eq_mul, trM, trU] at he
  rw [vneg, Int.cast_mul, ← mul_assoc, ← Int.cast_mul, hs] at he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp [he]

lemma mapM (q : ℕ) (A : ℤ) :
    (Int.castRingHom (ZMod q)).mapMatrix (M A) = M (A : ZMod q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, RingHom.mapMatrix_apply]

lemma linPow {R : Type*} [Ring R] (t : R) (k : ℕ) :
    ∃ w : R, (1 + t) ^ k = 1 + k • t + t ^ 2 * w := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨k • 1 + w * (1 + t), ?_⟩
      rw [pow_succ, hw]
      simp only [add_mul, mul_add, one_mul, mul_one, succ_nsmul, smul_mul_assoc, mul_nsmul,
        ← mul_assoc, ← pow_two]
      simp only [mul_smul_comm, mul_one]
      abel

lemma liftPow (X : Mat ℤ) (p : ℕ)
    (h : (Int.castRingHom (ZMod p)).mapMatrix X = 1) (k : ℕ) :
    (Int.castRingHom (ZMod (p ^ (k + 1)))).mapMatrix (X ^ (p ^ k)) = 1 := by
  suffices ∀ j : ℕ, ∃ Y : Mat ℤ, X ^ (p ^ j) = 1 + (p ^ (j + 1) : ℤ) • Y by
    obtain ⟨Y, hy⟩ := this k
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, hy]
    change (Int.cast ((1 : Mat ℤ) i j + (p : ℤ) ^ (k + 1) * Y i j) : ZMod (p ^ (k + 1))) = _
    push_cast
    have hz : ((p : ZMod (p ^ (k + 1))) ^ (k + 1)) = 0 := by
      exact_mod_cast ZMod.natCast_self (p ^ (k + 1))
    simp [hz, Matrix.one_apply]
  intro j
  induction j with
  | zero =>
      have hh (i l : Fin 2) : (p : ℤ) ∣ X i l - (1 : Mat ℤ) i l := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        have hi := congrFun (congrFun h i) l
        simpa [RingHom.mapMatrix_apply, Matrix.one_apply] using sub_eq_zero.mpr hi
      choose Y hY using hh
      refine ⟨Y, ?_⟩
      ext i l
      simp only [pow_zero, pow_one, zero_add] 
      change X i l = (1 : Mat ℤ) i l + (p : ℤ) * Y i l
      rw [add_comm]; exact sub_eq_iff_eq_add.mp (hY i l)
  | succ j ih =>
      obtain ⟨Y, hY⟩ := ih
      obtain ⟨W, hW⟩ := linPow ((p ^ (j + 1) : ℤ) • Y) p
      refine ⟨Y + (p ^ j : ℤ) • (Y ^ 2 * W), ?_⟩
      rw [pow_succ p, pow_mul, hY, hW, ← Nat.cast_smul_eq_nsmul ℤ, smul_pow, smul_mul_assoc,
        smul_add, smul_smul, smul_smul]
      rw [add_assoc]
      congr 1 <;> congr 1 <;> ring

lemma liftM (A : ℤ) (p r k : ℕ) (h : M (A : ZMod p) ^ r = 1) :
    M (A : ZMod (p ^ (k + 1))) ^ (r * p ^ k) = 1 := by
  simpa only [map_pow, mapM, pow_mul] using
    liftPow (M A ^ r) p (by simpa only [map_pow, mapM] using h) k

lemma liftNegM (A : ℤ) (p r k : ℕ) (hp : Odd p) (h : M (A : ZMod p) ^ r = -1) :
    M (A : ZMod (p ^ (k + 1))) ^ (r * p ^ k) = -1 := by
  have he := liftPow (-(M A ^ r)) p (by rw [map_neg, map_pow, mapM, h, neg_neg]) k
  simp only [map_pow, map_neg, mapM, (show Odd (p ^ k) from hp.pow).neg_pow, ← pow_mul, neg_eq_iff_eq_neg] at he
  exact he

lemma discSq {R : Type*} [CommRing R] (a : R) :
    (M a ^ 2 + 1) ^ 2 = (a ^ 2 + 4) • M a ^ 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

lemma discBase (A : ℤ) {p : ℕ} (hp : Nat.Prime p) (ho : Odd p)
    (hd : (p : ℤ) ∣ A ^ 2 + 4) : M (A : ZMod p) ^ (2 * p) = -1 := by
  let X := M (A : ZMod p) ^ 2
  have hx : (X + 1) ^ 2 = 0 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (A ^ 2 + 4) p).mpr hd
    push_cast at hz
    exact (discSq (A : ZMod p)).trans (by rw [hz, zero_smul])
  obtain ⟨w, hw⟩ := linPow (-(X + 1)) p
  have hlin : p • (-(X + 1)) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  rw [show 1 + -(X + 1) = -X by abel, hlin, (show Even (2 : ℕ) by decide).neg_pow, hx,
    zero_mul, add_zero, add_zero, ho.neg_pow, neg_eq_iff_eq_neg] at hw
  rwa [pow_mul]

lemma powThree8 : ∀ a : ZMod 3, M a ^ 8 = 1 := by decide +kernel

lemma powThree4 : ∀ a : ZMod 3, a ≠ 0 → M a ^ 4 = -1 := by decide +kernel

lemma powEight : ∀ a : ZMod 8, M a ^ 24 = 1 := by decide +kernel

lemma powFour : ∀ a : ZMod 4, M a ^ 12 = 1 := by decide +kernel

lemma powTwo : ∀ a : ZMod 2, M a ^ 6 = 1 := by decide +kernel

lemma traceFourFinite : ∀ (a : ZMod 4) (r : Fin 12),
    ((a = 0 ∨ a = 2) ∧ r.val % 2 = 0 ∨ r.val % 6 = 0) →
    trace (M a ^ r.val) = 2 := by decide +kernel

lemma traceTwoFinite : ∀ (a : ZMod 2) (r : Fin 6),
    trace (M a ^ r.val) = if a = 0 ∨ r.val % 3 = 0 then 0 else 1 := by
  decide +kernel

lemma traceFour (A : ℤ) (n : ℕ)
    (h : (A % 2 = 0 ∧ n % 2 = 0) ∨ n % 6 = 0) : (v A n : ZMod 4) = 2 := by
  rw [← trM, pow_eq_pow_mod n (powFour _)]
  apply traceFourFinite _ ⟨n % 12, Nat.mod_lt _ (by decide)⟩
  rcases h with ⟨ha, hn⟩ | hn
  · left
    refine ⟨?_, ?_⟩
    swap
    · change n % 12 % 2 = 0; omega
    have hx : A % 4 = 0 ∨ A % 4 = 2 := by omega
    change ((A : ZMod 4) = ((0 : ℤ) : ZMod 4) ∨ (A : ZMod 4) = ((2 : ℤ) : ZMod 4))
    rw [ZMod.intCast_eq_intCast_iff', ZMod.intCast_eq_intCast_iff']
    exact hx
  · right; change n % 12 % 6 = 0; omega

lemma traceTwo (A : ℤ) (n : ℕ) :
    (v A n : ZMod 2) = if A % 2 = 0 ∨ n % 3 = 0 then 0 else 1 := by
  rw [← trM, pow_eq_pow_mod n (powTwo _)]
  refine (traceTwoFinite (A : ZMod 2) ⟨n % 6, Nat.mod_lt _ (by decide)⟩).trans ?_
  congr 1
  change (((A : ZMod 2) = ((0 : ℤ) : ZMod 2)) ∨ n % 6 % 3 = 0) = _
  rw [ZMod.intCast_eq_intCast_iff', show n % 6 % 3 = n % 3 by omega]
  rfl

lemma factorsTwo (N : ℕ) :
    N % 4 = 0 ∨ N = 1 ∨ N = 2 ∨ ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ N := by
  induction N using Nat.recOnMul with
  | zero => exact Or.inl rfl
  | one => exact Or.inr (Or.inl rfl)
  | prime p hp =>
      by_cases h : p = 2
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨p, hp, h, dvd_rfl⟩))
  | mul a b ha hb =>
      rcases ha with ha | rfl | rfl | ⟨p, hp, hp2, hd⟩
      · exact Or.inl (by rw [Nat.mul_mod, ha, zero_mul, Nat.zero_mod])
      · simpa using hb
      · rcases hb with hb | rfl | rfl | ⟨p, hp, hp2, hd⟩
        · exact Or.inl (by rw [Nat.mul_mod, hb, mul_zero, Nat.zero_mod])
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr ⟨p, hp, hp2, dvd_mul_of_dvd_right hd _⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨p, hp, hp2, dvd_mul_of_dvd_left hd _⟩))

lemma factorsThree (N : ℕ) : N % 3 = 2 → ∃ p, p.Prime ∧ p % 3 = 2 ∧ p ∣ N := by
  induction N using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro h; omega
  | prime p hp => exact fun h => ⟨p, hp, h, dvd_rfl⟩
  | mul a b ha hb =>
      intro h
      have hm : a % 3 = 2 ∨ b % 3 = 2 := by
        rw [Nat.mul_mod] at h
        have ha3 : a % 3 < 3 := Nat.mod_lt _ (by decide)
        have hb3 : b % 3 < 3 := Nat.mod_lt _ (by decide)
        interval_cases a % 3 <;> interval_cases b % 3 <;> simp_all
      rcases hm with hm | hm
      · obtain ⟨p, hp, hp3, hd⟩ := ha hm
        exact ⟨p, hp, hp3, dvd_mul_of_dvd_left hd _⟩
      · obtain ⟨p, hp, hp3, hd⟩ := hb hm
        exact ⟨p, hp, hp3, dvd_mul_of_dvd_right hd _⟩

lemma discPrime (A : ℤ) (hA : A ≠ 0) (ha : A % 2 = 1 ∨ A % 3 = 0)
    (want : Bool) (hw : want = true → A % 2 = 1 ∧ A % 3 ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ (p : ℤ) ∣ A ^ 2 + 4 ∧ (want = true → p % 3 = 2) := by
  by_cases ho : A % 2 = 1
  · let N := (A ^ 2 + 4).toNat
    have hN : (N : ℤ) = A ^ 2 + 4 := Int.toNat_of_nonneg (by positivity)
    have hN2 : N % 2 = 1 := by
      have h : (A ^ 2 + 4) % 2 = 1 := by rw [Int.add_emod, pow_two, Int.mul_emod, ho]; decide
      exact_mod_cast (show ((N : ℤ) % 2) = 1 by rwa [hN])
    have finish (p : ℕ) (hp : p.Prime) (hd : p ∣ N) (hph : want = true → p % 3 = 2) :
        ∃ p : ℕ, p.Prime ∧ Odd p ∧ (p : ℤ) ∣ A ^ 2 + 4 ∧ (want = true → p % 3 = 2) := by
      refine ⟨p, hp, hp.odd_of_ne_two ?_, ?_, hph⟩
      · rintro rfl; have hh := Nat.dvd_iff_mod_eq_zero.mp hd; omega
      · rw [← hN]; exact_mod_cast hd
    cases want
    · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := N) (by
        intro hh
        have hz : (1 : ℤ) = A ^ 2 + 4 := by simpa [hh] using hN
        nlinarith [sq_nonneg A])
      exact finish p hp hd (by intro hh; contradiction)
    · have h3 := (hw rfl).2
      have h : (A ^ 2 + 4) % 3 = 2 := by
        have hh : A % 3 = 1 ∨ A % 3 = 2 := by omega
        rcases hh with hh | hh <;> rw [Int.add_emod, pow_two, Int.mul_emod, hh] <;> decide
      have hN3 : N % 3 = 2 := by
        exact_mod_cast (show ((N : ℤ) % 3) = 2 by rwa [hN])
      obtain ⟨p, hp, hp3, hd⟩ := factorsThree N hN3
      exact finish p hp hd (fun _ => hp3)
  · let b := A / 2
    have hb : A = 2 * b := by omega
    have h3 : A % 3 = 0 := ha.resolve_left ho
    have hb3 : b ≤ -3 ∨ 3 ≤ b := by dsimp [b]; omega
    let N := (b ^ 2 + 1).toNat
    have hN : (N : ℤ) = b ^ 2 + 1 := Int.toNat_of_nonneg (by positivity)
    have hNbig : 2 < N := by
      have : (2 : ℤ) < b ^ 2 + 1 := by rcases hb3 with hh | hh <;> nlinarith
      exact_mod_cast (show (2 : ℤ) < (N : ℤ) by rwa [hN])
    have hN4 : N % 4 ≠ 0 := by
      intro hh
      have he : (b ^ 2 + 1) % 4 = 0 := by
        rw [← hN]; exact_mod_cast hh
      rw [Int.add_emod, pow_two, Int.mul_emod] at he
      have hlo : 0 ≤ b % 4 := Int.emod_nonneg _ (by decide)
      have hhi : b % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
      interval_cases b % 4 <;> norm_num at he
    obtain ⟨p, hp, hp2, hd⟩ := (factorsTwo N).resolve_left hN4 |>.resolve_left (by omega)
      |>.resolve_left (by omega)
    refine ⟨p, hp, hp.odd_of_ne_two hp2, ?_, fun hh => (ho (hw hh).1).elim⟩
    have hdp : (p : ℤ) ∣ (N : ℤ) := by exact_mod_cast hd
    rw [hN] at hdp
    rw [hb, show (2 * b) ^ 2 + 4 = 4 * (b ^ 2 + 1) by ring]
    exact dvd_mul_of_dvd_right hdp _

lemma combine {A : ℤ} {m n c q : ℕ} (he : m + n = c * q) (hc : c.Coprime q)
    (h1 : (c : ℤ) ∣ v A m + v A n) (h2 : (q : ℤ) ∣ v A m + v A n) :
    ((m + n : ℕ) : ℤ) ∣ v A m + v A n := by
  simpa only [he, Int.natCast_dvd] using
    hc.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2)

lemma copThree (k : ℕ) : (4 : ℕ).Coprime (3 ^ k) := (by decide : (4 : ℕ).Coprime 3).pow_right _
lemma copThreeEight (k : ℕ) : (8 : ℕ).Coprime (3 ^ k) := (by decide : (8 : ℕ).Coprime 3).pow_right _

end OMA.P_oeis_a247940_c2
open OMA.P_oeis_a247940_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a247940_c2.main := by
  intro A hA h3 n hn
  apply Set.infinite_of_forall_exists_gt
  intro B
  have hA3 (h : A % 2 = 1) : A % 3 ≠ 0 := by
    intro hz
    apply h3
    change A % 6 = 3 % 6
    omega
  by_cases hodd : n % 2 = 1
  · let k := B + n
    let q := 3 ^ (k + 1)
    have hbig : B + n < q := by
      exact lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (by decide : 1 < (3 : ℕ)))
    let m := 8 * q - n
    have hm : m + n = 8 * q := by dsimp [m]; omega
    have hb : m + n = 24 * 3 ^ k := by rw [hm]; simp only [q, pow_succ]; ring
    refine ⟨m, ⟨by omega, combine hm (copThreeEight _) ?_ ?_⟩, by omega⟩
    · apply traceDvd (s := 1)
      · have hd : 24 ∣ m + n := ⟨_, hb⟩
        rw [pow_eq_pow_mod _ (powEight _), Nat.mod_eq_zero_of_dvd hd, pow_zero]
        simp
      · simp [(Nat.odd_iff.mpr hodd).neg_one_pow]
    · apply traceDvd (s := 1)
      · rw [hb]
        simpa using liftM A 3 24 k (by
          rw [show (24 : ℕ) = 8 * 3 by decide, pow_mul, powThree8, one_pow])
      · simp [(Nat.odd_iff.mpr hodd).neg_one_pow]
  · have hne : n % 2 = 0 := by omega
    by_cases hcase : A % 3 ≠ 0 ∧ (A % 2 = 0 ∨ n % 3 = 0)
    · let k := B + n
      let q := 3 ^ (k + 1)
      have hbig : B + n < q := by
        exact lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (by decide : 1 < (3 : ℕ)))
      let m := 4 * q - n
      have hm : m + n = 4 * q := by dsimp [m]; omega
      have hb : m + n = 12 * 3 ^ k := by rw [hm]; simp only [q, pow_succ]; ring
      refine ⟨m, ⟨by omega, combine hm (copThree _) ?_ ?_⟩, by omega⟩
      · have hvm : (v A m : ZMod 4) = 2 := traceFour A m (by
          rcases hcase.2 with h | h
          · exact Or.inl ⟨h, by omega⟩
          · exact Or.inr (by omega))
        have hvn : (v A n : ZMod 4) = 2 := traceFour A n (by
          rcases hcase.2 with h | h
          · exact Or.inl ⟨h, hne⟩
          · exact Or.inr (by omega))
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
        rw [Int.cast_add, hvm, hvn]; decide
      · apply traceDvd (s := -1)
        · have hz : (A : ZMod 3) ≠ 0 := by
            intro hz
            have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd A 3).mp hz
            exact hcase.1 (Int.emod_eq_zero_of_dvd hd)
          rw [hb]
          simpa using liftNegM A 3 12 k (by decide) (by
            rw [show (12 : ℕ) = 4 * 3 by decide, pow_mul, powThree4 _ hz]
            decide)
        · simp [(Nat.even_iff.mpr hne).neg_one_pow]
    · let want := decide (A % 2 = 1 ∧ n % 3 = 2)
      obtain ⟨p, hp, hpo, hd, hw⟩ := discPrime A hA (by omega) want (by
        intro hw
        have hh := of_decide_eq_true hw
        exact ⟨hh.1, hA3 hh.1⟩)
      let t := B + n + 1
      let k := if want then 2 * t else 2 * t + 1
      let q := p ^ (k + 1)
      have hbig : B + n < q := by
        apply lt_trans _ (Nat.lt_pow_self hp.one_lt)
        dsimp [k, t]
        split <;> omega
      let m := 2 * q - n
      have hm : m + n = 2 * q := by dsimp [m]; omega
      have hb : m + n = (2 * p) * p ^ k := by rw [hm]; simp only [q, pow_succ]; ring
      have hc : (2 : ℕ).Coprime q := (Nat.prime_two.coprime_iff_not_dvd.mpr
        (by simpa [← even_iff_two_dvd] using (Nat.not_even_iff_odd.mpr hpo))).pow_right _
      refine ⟨m, ⟨by omega, combine hm hc ?_ ?_⟩, by omega⟩
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
        rw [Int.cast_add, traceTwo, traceTwo]
        by_cases hea : A % 2 = 0
        · simp [hea]
        · have hoa : A % 2 = 1 := by omega
          have hn3 : n % 3 ≠ 0 := by
            intro h; exact hcase ⟨hA3 hoa, Or.inr h⟩
          have hm3 : m % 3 ≠ 0 := by
            intro hz
            by_cases hh : n % 3 = 2
            · have hwt : want = true := decide_eq_true ⟨hoa, hh⟩
              have hp3 : p ≡ 2 [MOD 3] := hw hwt
              have hq3 : q ≡ 2 [MOD 3] := by
                have hpow : 2 ^ (2 * t + 1) ≡ 2 [MOD 3] := by
                  rw [pow_succ, pow_mul]
                  simpa using ((show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow t).mul
                    (Nat.ModEq.refl 2)
                simpa only [q, k, hwt, if_true] using (hp3.pow (2 * t + 1)).trans hpow
              have hqe : q % 3 = 2 := hq3
              omega
            · have hwf : want = false := decide_eq_false (fun h => hh h.2)
              have hqeq : q = (p ^ (t + 1)) ^ 2 := by
                rw [show q = p ^ (k + 1) from rfl, show k = 2 * t + 1 by simp [k, hwf], ← pow_mul]
                congr 1 <;> omega
              have hqmod : q % 3 ≠ 2 := by
                rw [hqeq, pow_two, Nat.mul_mod]
                have : p ^ (t + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
                interval_cases p ^ (t + 1) % 3 <;> decide
              omega
          simp [hea, hn3, hm3, show (1 : ZMod 2) + 1 = 0 by decide]
      · apply traceDvd (s := -1)
        · rw [hb]
          simpa using liftNegM A p (2 * p) k hpo (discBase A hp hpo hd)
        · simp [(Nat.even_iff.mpr hne).neg_one_pow]
