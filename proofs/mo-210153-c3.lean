import OMAStatements.S_mo_210153_c3

/-!
Proof of `OMA.S_mo_210153_c3.main` (MathOverflow 210153).

The algebraic cross-sum identity (`crossSum`) and equal-cardinality gap identity (`gap`) are
adapted from `mo-210153-c2` to arbitrary commutative rings. We combine them with a division-free
subset variance inequality, a 1-swap delta identity, a parallelogram initialization bound, a
Bernoulli termination bound, and an orthogonal regular-simplex tightness construction.
-/

namespace OMA.P_mo_210153_c3

open OMA.S_mo_210153_c3

section RingAlgebra

variable {R : Type*} [CommRing R] {N d : ℕ}

def dot (x y : Fin d → R) : R :=
  ∑ r : Fin d, x r * y r

def normSq (x : Fin d → R) : R :=
  ∑ r : Fin d, x r ^ 2

def weightR (X : Fin N → Fin d → R) (B : Finset (Fin N)) (i : Fin N) : R :=
  ∑ j ∈ B, distSq (X i) (X j)

lemma distSq_self (x : Fin d → R) : distSq x x = 0 := by
  simp [distSq]

lemma distSq_symm (x y : Fin d → R) : distSq x y = distSq y x := by
  apply Finset.sum_congr rfl
  intro r _
  ring

lemma distSq_expand (x y : Fin d → R) :
    distSq x y = normSq x - 2 * dot x y + normSq y := by
  simp only [distSq, normSq, dot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

lemma dot_comm (x y : Fin d → R) : dot x y = dot y x := by
  apply Finset.sum_congr rfl
  intro r _
  ring

lemma dot_sum_left (S : Finset (Fin N)) (X : Fin N → Fin d → R) (y : Fin d → R) :
    dot (∑ i ∈ S, X i) y = ∑ i ∈ S, dot (X i) y := by
  simp only [dot, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma dot_sum_right (x : Fin d → R) (S : Finset (Fin N)) (X : Fin N → Fin d → R) :
    dot x (∑ i ∈ S, X i) = ∑ i ∈ S, dot x (X i) := by
  rw [dot_comm, dot_sum_left]
  exact Finset.sum_congr rfl (fun i _ => dot_comm _ _)

lemma normSq_sub (x y : Fin d → R) :
    normSq (x - y) = normSq x - 2 * dot x y + normSq y := by
  simpa [distSq, normSq, Pi.sub_apply] using distSq_expand x y

lemma crossSum (X : Fin N → Fin d → R) (T B : Finset (Fin N)) :
    (∑ i ∈ T, weightR X B i) =
      (B.card : R) * (∑ i ∈ T, normSq (X i)) -
      2 * dot (∑ i ∈ T, X i) (∑ j ∈ B, X j) +
      (T.card : R) * (∑ j ∈ B, normSq (X j)) := by
  simp only [weightR, distSq_expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← dot_sum_right, ← dot_sum_left]

lemma scoreR_eq_sum_weightR (X : Fin N → Fin d → R) (S : Finset (Fin N)) :
    scoreR X S = ∑ i ∈ S, weightR X S i := rfl

lemma gap (X : Fin N → Fin d → R) (T B : Finset (Fin N)) (h : T.card = B.card) :
    scoreR X T + 2 * normSq ((∑ i ∈ T, X i) - (∑ i ∈ B, X i)) + scoreR X B =
      2 * ∑ i ∈ T, weightR X B i := by
  rw [scoreR_eq_sum_weightR, scoreR_eq_sum_weightR, crossSum, crossSum, crossSum, normSq_sub, h]
  have h1 : dot (∑ i ∈ T, X i) (∑ i ∈ T, X i) = normSq (∑ i ∈ T, X i) := by
    simp only [dot, normSq]; apply Finset.sum_congr rfl; intro r _; ring
  have h2 : dot (∑ i ∈ B, X i) (∑ i ∈ B, X i) = normSq (∑ i ∈ B, X i) := by
    simp only [dot, normSq]; apply Finset.sum_congr rfl; intro r _; ring
  rw [h1, h2]
  ring

lemma scoreR_insert (X : Fin N → Fin d → R) (B0 : Finset (Fin N)) {x : Fin N} (hx : x ∉ B0) :
    scoreR X (insert x B0) = scoreR X B0 + 2 * ∑ j ∈ B0, distSq (X x) (X j) := by
  unfold scoreR
  rw [Finset.sum_insert hx]
  have h1 : ∑ j ∈ insert x B0, distSq (X x) (X j) = ∑ j ∈ B0, distSq (X x) (X j) := by
    rw [Finset.sum_insert hx, distSq_self, zero_add]
  have h2 : ∑ i ∈ B0, ∑ j ∈ insert x B0, distSq (X i) (X j) =
      (∑ i ∈ B0, distSq (X x) (X i)) + ∑ i ∈ B0, ∑ j ∈ B0, distSq (X i) (X j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_insert hx, distSq_symm]
  rw [h1, h2]
  ring

lemma scoreR_swap (X : Fin N → Fin d → R) (B : Finset (Fin N)) {a b : Fin N}
    (ha : a ∈ B) (hb : b ∉ B) :
    scoreR X (insert b (B.erase a)) - scoreR X B =
      2 * (weightR X B b - weightR X B a - distSq (X b) (X a)) := by
  have ha0 : a ∉ B.erase a := Finset.notMem_erase a B
  have hb0 : b ∉ B.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  have hB : insert a (B.erase a) = B := Finset.insert_erase ha
  have hSa : scoreR X B = scoreR X (B.erase a) + 2 * ∑ j ∈ B.erase a, distSq (X a) (X j) := by
    conv_lhs => rw [← hB]
    exact scoreR_insert X (B.erase a) ha0
  have hSb : scoreR X (insert b (B.erase a)) =
      scoreR X (B.erase a) + 2 * ∑ j ∈ B.erase a, distSq (X b) (X j) :=
    scoreR_insert X (B.erase a) hb0
  have hwa : ∑ j ∈ B.erase a, distSq (X a) (X j) = weightR X B a := by
    unfold weightR
    conv_rhs => rw [← hB]
    rw [Finset.sum_insert ha0, distSq_self, zero_add]
  have hwb : ∑ j ∈ B.erase a, distSq (X b) (X j) = weightR X B b - distSq (X b) (X a) := by
    unfold weightR
    conv_rhs => rw [← hB]
    rw [Finset.sum_insert ha0]
    ring
  rw [hSb, hSa, hwa, hwb]
  ring

lemma variance_identity (X : Fin N → Fin d → R) (S : Finset (Fin N)) (k : R) (c : Fin d → R) :
    2 * (S.card : R) * (∑ i ∈ S, normSq (fun r => k * X i r - c r)) =
      k ^ 2 * scoreR X S + 2 * normSq (∑ i ∈ S, (fun r => k * X i r - c r)) := by
  have hL : ∑ i ∈ S, normSq (fun r => k * X i r - c r) =
      k ^ 2 * (∑ i ∈ S, normSq (X i)) - 2 * k * dot (∑ i ∈ S, X i) c + (S.card : R) * normSq c := by
    have hstep : ∀ i : Fin N,
        normSq (fun r => k * X i r - c r) = k ^ 2 * normSq (X i) - 2 * k * dot (X i) c + normSq c := by
      intro i
      simp only [normSq, dot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      ring
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← dot_sum_left]
  have hR : normSq (∑ i ∈ S, (fun r => k * X i r - c r)) =
      k ^ 2 * normSq (∑ i ∈ S, X i) - 2 * k * (S.card : R) * dot (∑ i ∈ S, X i) c +
        (S.card : R) ^ 2 * normSq c := by
    simp only [normSq, dot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    simp only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hSc : scoreR X S = 2 * (S.card : R) * (∑ i ∈ S, normSq (X i)) - 2 * normSq (∑ i ∈ S, X i) := by
    rw [scoreR_eq_sum_weightR, crossSum]
    have hd : dot (∑ i ∈ S, X i) (∑ i ∈ S, X i) = normSq (∑ i ∈ S, X i) := by
      simp only [dot, normSq]; apply Finset.sum_congr rfl; intro r _; ring
    rw [hd]
    ring
  rw [hL, hR, hSc]
  ring

end RingAlgebra

section OrderedRingAlgebra

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {N d : ℕ}

lemma normSq_nonneg (x : Fin d → R) : 0 ≤ normSq x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma distSq_nonneg (x y : Fin d → R) : 0 ≤ distSq x y :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma scoreR_nonneg (X : Fin N → Fin d → R) (S : Finset (Fin N)) : 0 ≤ scoreR X S :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => distSq_nonneg _ _))

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma scoreR_card_le_one (X : Fin N → Fin d → R) {S : Finset (Fin N)} (hS : S.card ≤ 1) :
    scoreR X S = 0 := by
  unfold scoreR
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.card_le_one.mp hS i hi j hj, distSq_self]

lemma scoreR_subset_variance (X : Fin N → Fin d → R) {A B : Finset (Fin N)} (hAB : A ⊆ B) :
    (B.card : R) * scoreR X A ≤ (A.card : R) * scoreR X B := by
  rcases Nat.eq_zero_or_pos B.card with hB0 | hBpos
  · have hBe : B = ∅ := Finset.card_eq_zero.mp hB0
    have hAe : A = ∅ := Finset.subset_empty.mp (hBe ▸ hAB)
    simp [hBe, hAe, scoreR]
  · let k : R := (B.card : R)
    let c : Fin d → R := ∑ j ∈ B, X j
    let Y : Fin N → Fin d → R := fun i r => k * X i r - c r
    have hBzero : ∑ i ∈ B, Y i = 0 := by
      ext r
      simp only [Y, k, c, Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, Pi.zero_apply]
      ring
    have hBid : 2 * k * (∑ i ∈ B, normSq (Y i)) = k ^ 2 * scoreR X B := by
      have h := variance_identity X B k c
      change 2 * k * (∑ i ∈ B, normSq (Y i)) = k ^ 2 * scoreR X B + 2 * normSq (∑ i ∈ B, Y i) at h
      rw [hBzero] at h
      have hz : normSq (0 : Fin d → R) = 0 := by simp [normSq]
      rw [hz] at h
      linarith
    have hAid : k ^ 2 * scoreR X A ≤ 2 * (A.card : R) * (∑ i ∈ A, normSq (Y i)) := by
      have h := variance_identity X A k c
      change 2 * (A.card : R) * (∑ i ∈ A, normSq (Y i)) =
        k ^ 2 * scoreR X A + 2 * normSq (∑ i ∈ A, Y i) at h
      have hnn : 0 ≤ normSq (∑ i ∈ A, Y i) := normSq_nonneg _
      linarith
    have hSub : ∑ i ∈ A, normSq (Y i) ≤ ∑ i ∈ B, normSq (Y i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hAB (fun _ _ _ => normSq_nonneg _)
    have hAcard_nn : (0 : R) ≤ (A.card : R) := Nat.cast_nonneg _
    have hk_pos : (0 : R) < k := Nat.cast_pos.mpr hBpos
    have h1 : k ^ 2 * scoreR X A ≤ 2 * (A.card : R) * (∑ i ∈ B, normSq (Y i)) := by
      calc k ^ 2 * scoreR X A
          ≤ 2 * (A.card : R) * (∑ i ∈ A, normSq (Y i)) := hAid
        _ ≤ 2 * (A.card : R) * (∑ i ∈ B, normSq (Y i)) :=
            mul_le_mul_of_nonneg_left hSub (by linarith)
    have h2 : k * (k ^ 2 * scoreR X A) ≤ k * (2 * (A.card : R) * (∑ i ∈ B, normSq (Y i))) :=
      mul_le_mul_of_nonneg_left h1 hk_pos.le
    have h3 : k ^ 2 * (k * scoreR X A) ≤ k ^ 2 * ((A.card : R) * scoreR X B) := by
      have hr : k * (2 * (A.card : R) * (∑ i ∈ B, normSq (Y i))) =
          (A.card : R) * (2 * k * (∑ i ∈ B, normSq (Y i))) := by ring
      rw [hr, hBid] at h2
      linarith
    exact le_of_mul_le_mul_left h3 (pow_pos hk_pos 2)

lemma master_local_opt_bound (X : Fin N → Fin d → R) {B T : Finset (Fin N)}
    {n p : ℕ} {q : R}
    (hB : B.card = n) (hT : T.card = n) (hp : 0 < p) (hq : 0 ≤ q)
    (hloc : ∀ a ∈ B, ∀ b ∉ B,
      (2 * p : R) * (weightR X B b - weightR X B a - distSq (X b) (X a)) ≤ q) :
    (p : R) * ((n : R) - 1) * scoreR X T ≤
      (p : R) * ((n : R) + 1) * scoreR X B + (n : R) ^ 2 * q := by
  let A := B \ T
  let C := T \ B
  have hAC_card : A.card = C.card := by
    have h1 : A.card + (B ∩ T).card = B.card := Finset.card_sdiff_add_card_inter B T
    have h2 : C.card + (T ∩ B).card = T.card := Finset.card_sdiff_add_card_inter T B
    rw [Finset.inter_comm] at h2
    omega
  set k := A.card
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have hAe : A = ∅ := Finset.card_eq_zero.mp hk0
    have hBT : B ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hAe
    have hEq : B = T := Finset.eq_of_subset_of_card_le hBT (by omega)
    subst hEq
    have hsc : 0 ≤ scoreR X B := scoreR_nonneg X B
    have hp_nn : (0 : R) ≤ (p : R) := Nat.cast_nonneg _
    have hn2_nn : (0 : R) ≤ (n : R) ^ 2 := sq_nonneg _
    have hterm1 : (0 : R) ≤ 2 * (p : R) * scoreR X B := by positivity
    have hterm2 : (0 : R) ≤ (n : R) ^ 2 * q := mul_nonneg hn2_nn hq
    linarith
  · have hk_le_n : k ≤ n := by
      have : A.card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
      omega
    have hn_pos : 0 < n := by omega
    have hSum :
        (2 * p : R) * (k : R) * ((∑ b ∈ C, weightR X B b) - (∑ a ∈ A, weightR X B a)) ≤
          (2 * p : R) * (∑ b ∈ C, ∑ a ∈ A, distSq (X b) (X a)) + (k : R) ^ 2 * q := by
      have hpair : ∀ a ∈ A, ∀ b ∈ C,
          (2 * p : R) * (weightR X B b - weightR X B a) ≤
            (2 * p : R) * distSq (X b) (X a) + q := by
        intro a ha b hb
        have haB : a ∈ B := (Finset.mem_sdiff.mp ha).1
        have hbB : b ∉ B := (Finset.mem_sdiff.mp hb).2
        linarith [hloc a haB b hbB]
      have hdouble :
          (∑ b ∈ C, ∑ a ∈ A, (2 * p : R) * (weightR X B b - weightR X B a)) ≤
            ∑ b ∈ C, ∑ a ∈ A, ((2 * p : R) * distSq (X b) (X a) + q) :=
        Finset.sum_le_sum (fun b hb => Finset.sum_le_sum (fun a ha => hpair a ha b hb))
      have hL : (∑ b ∈ C, ∑ a ∈ A, (2 * p : R) * (weightR X B b - weightR X B a)) =
          (2 * p : R) * (k : R) * ((∑ b ∈ C, weightR X B b) - (∑ a ∈ A, weightR X B a)) := by
        simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← hAC_card]
        ring
      have hR : (∑ b ∈ C, ∑ a ∈ A, ((2 * p : R) * distSq (X b) (X a) + q)) =
          (2 * p : R) * (∑ b ∈ C, ∑ a ∈ A, distSq (X b) (X a)) + (k : R) ^ 2 * q := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          ← hAC_card]
        ring
      rw [hL, hR] at hdouble
      exact hdouble
    have hDiffW :
        (∑ b ∈ C, weightR X B b) - (∑ a ∈ A, weightR X B a) =
          (∑ i ∈ T, weightR X B i) - scoreR X B := by
      have hTsplit : ∑ i ∈ T, weightR X B i =
          (∑ b ∈ C, weightR X B b) + ∑ i ∈ T ∩ B, weightR X B i := by
        have h := Finset.sum_sdiff (s₁ := T ∩ B) (s₂ := T) Finset.inter_subset_left
          (f := weightR X B)
        rw [Finset.sdiff_inter_self_left] at h
        exact h.symm
      have hBsplit : ∑ i ∈ B, weightR X B i =
          (∑ a ∈ A, weightR X B a) + ∑ i ∈ B ∩ T, weightR X B i := by
        have h := Finset.sum_sdiff (s₁ := B ∩ T) (s₂ := B) Finset.inter_subset_left
          (f := weightR X B)
        rw [Finset.sdiff_inter_self_left] at h
        exact h.symm
      rw [Finset.inter_comm] at hBsplit
      rw [scoreR_eq_sum_weightR, hTsplit, hBsplit]
      ring
    have hDiffX :
        (∑ b ∈ C, X b) - (∑ a ∈ A, X a) = (∑ i ∈ T, X i) - (∑ i ∈ B, X i) := by
      have hTsplit : ∑ i ∈ T, X i = (∑ b ∈ C, X b) + ∑ i ∈ T ∩ B, X i := by
        have h := Finset.sum_sdiff (s₁ := T ∩ B) (s₂ := T) Finset.inter_subset_left (f := X)
        rw [Finset.sdiff_inter_self_left] at h
        exact h.symm
      have hBsplit : ∑ i ∈ B, X i = (∑ a ∈ A, X a) + ∑ i ∈ B ∩ T, X i := by
        have h := Finset.sum_sdiff (s₁ := B ∩ T) (s₂ := B) Finset.inter_subset_left (f := X)
        rw [Finset.sdiff_inter_self_left] at h
        exact h.symm
      rw [Finset.inter_comm] at hBsplit
      rw [hTsplit, hBsplit]
      abel
    let D : R := normSq ((∑ i ∈ T, X i) - (∑ i ∈ B, X i))
    have hGapTB :
        2 * ((∑ i ∈ T, weightR X B i) - scoreR X B) = scoreR X T - scoreR X B + 2 * D := by
      have hg := gap X T B (hT.trans hB.symm)
      linarith
    have hGapCA :
        2 * (∑ b ∈ C, ∑ a ∈ A, distSq (X b) (X a)) = scoreR X C + scoreR X A + 2 * D := by
      have hg := gap X C A hAC_card.symm
      change scoreR X C + 2 * normSq ((∑ b ∈ C, X b) - (∑ a ∈ A, X a)) + scoreR X A =
        2 * ∑ b ∈ C, ∑ a ∈ A, distSq (X b) (X a) at hg
      rw [hDiffX] at hg
      linarith
    have hMid :
        (p : R) * (k : R) * (scoreR X T - scoreR X B + 2 * D) ≤
          (p : R) * (scoreR X C + scoreR X A + 2 * D) + (k : R) ^ 2 * q := by
      rw [hDiffW] at hSum
      have hL : (2 * p : R) * (k : R) * ((∑ i ∈ T, weightR X B i) - scoreR X B) =
          (p : R) * (k : R) * (2 * ((∑ i ∈ T, weightR X B i) - scoreR X B)) := by ring
      have hR : (2 * p : R) * (∑ b ∈ C, ∑ a ∈ A, distSq (X b) (X a)) =
          (p : R) * (2 * (∑ b ∈ C, ∑ a ∈ A, distSq (X b) (X a))) := by ring
      rw [hL, hGapTB, hR, hGapCA] at hSum
      exact hSum
    have hD_drop : 0 ≤ 2 * (p : R) * ((k : R) - 1) * D := by
      have hDnn : 0 ≤ D := normSq_nonneg _
      have hk1 : (1 : R) ≤ (k : R) := by exact_mod_cast hkpos
      have hp_nn : (0 : R) ≤ (p : R) := Nat.cast_nonneg _
      have h1 : (0 : R) ≤ (k : R) - 1 := sub_nonneg.mpr hk1
      positivity
    have hNoD :
        (p : R) * (k : R) * (scoreR X T - scoreR X B) ≤
          (p : R) * (scoreR X C + scoreR X A) + (k : R) ^ 2 * q := by
      linarith
    have hVarC : (n : R) * scoreR X C ≤ (k : R) * scoreR X T := by
      have h := scoreR_subset_variance X (show C ⊆ T from Finset.sdiff_subset)
      rwa [hT, ← hAC_card] at h
    have hVarA : (n : R) * scoreR X A ≤ (k : R) * scoreR X B := by
      have h := scoreR_subset_variance X (show A ⊆ B from Finset.sdiff_subset)
      rwa [hB] at h
    have hn_pos_R : (0 : R) < (n : R) := Nat.cast_pos.mpr hn_pos
    have hk_pos_R : (0 : R) < (k : R) := Nat.cast_pos.mpr hkpos
    have hp_pos_R : (0 : R) < (p : R) := Nat.cast_pos.mpr hp
    have hMulN :
        (n : R) * ((p : R) * (k : R) * (scoreR X T - scoreR X B)) ≤
          (n : R) * ((p : R) * (scoreR X C + scoreR X A) + (k : R) ^ 2 * q) :=
      mul_le_mul_of_nonneg_left hNoD hn_pos_R.le
    have hVarComb :
        (n : R) * ((p : R) * (scoreR X C + scoreR X A)) ≤
          (p : R) * (k : R) * (scoreR X T + scoreR X B) := by
      have : (p : R) * ((n : R) * scoreR X C + (n : R) * scoreR X A) ≤
          (p : R) * ((k : R) * scoreR X T + (k : R) * scoreR X B) :=
        mul_le_mul_of_nonneg_left (add_le_add hVarC hVarA) hp_pos_R.le
      linarith
    have hqBound : (n : R) * ((k : R) ^ 2 * q) ≤ (k : R) * ((n : R) ^ 2 * q) := by
      have hkn : (k : R) ≤ (n : R) := Nat.cast_le.mpr hk_le_n
      have h1 : (k : R) * (k : R) ≤ (k : R) * (n : R) :=
        mul_le_mul_of_nonneg_left hkn hk_pos_R.le
      have h2 : (n : R) * ((k : R) * (k : R)) ≤ (n : R) * ((k : R) * (n : R)) :=
        mul_le_mul_of_nonneg_left h1 hn_pos_R.le
      have h3 : (n : R) * ((k : R) * (k : R)) * q ≤ (n : R) * ((k : R) * (n : R)) * q :=
        mul_le_mul_of_nonneg_right h2 hq
      linarith
    have hCancel :
        (k : R) * ((p : R) * ((n : R) - 1) * scoreR X T) ≤
          (k : R) * ((p : R) * ((n : R) + 1) * scoreR X B + (n : R) ^ 2 * q) := by
      linarith
    exact le_of_mul_le_mul_left hCancel hk_pos_R

lemma parallelogram_lower (x y w : Fin d → R) :
    distSq x y ≤ 2 * (distSq w x + distSq w y) := by
  simp only [distSq, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  have h : 0 ≤ (2 * w r - x r - y r) ^ 2 := sq_nonneg _
  linarith

lemma scoreR_le_mul_max (X : Fin N → Fin d → R) {T : Finset (Fin N)} {n : ℕ} {M : R}
    (hT : T.card = n) (hM : ∀ i j : Fin N, distSq (X i) (X j) ≤ M) (h1 : 1 ≤ n) :
    scoreR X T ≤ (n : R) * ((n : R) - 1) * M := by
  have hrow : ∀ i ∈ T, ∑ j ∈ T, distSq (X i) (X j) ≤ ((n : R) - 1) * M := by
    intro i hi
    have hsplit : ∑ j ∈ T, distSq (X i) (X j) = ∑ j ∈ T.erase i, distSq (X i) (X j) := by
      rw [← Finset.add_sum_erase T _ hi, distSq_self, zero_add]
    rw [hsplit]
    calc ∑ j ∈ T.erase i, distSq (X i) (X j)
        ≤ ∑ _j ∈ T.erase i, M := Finset.sum_le_sum (fun j _ => hM i j)
      _ = ((T.erase i).card : R) * M := by simp
      _ = ((n : R) - 1) * M := by
          rw [Finset.card_erase_of_mem hi, hT, Nat.cast_sub h1, Nat.cast_one]
  calc scoreR X T
      = ∑ i ∈ T, ∑ j ∈ T, distSq (X i) (X j) := rfl
    _ ≤ ∑ _i ∈ T, ((n : R) - 1) * M := Finset.sum_le_sum hrow
    _ = (n : R) * ((n : R) - 1) * M := by rw [Finset.sum_const, nsmul_eq_mul, hT]; ring

lemma scoreR_ge_n_mul_pair (X : Fin N → Fin d → R) {B : Finset (Fin N)} {n : ℕ} {u v : Fin N}
    (hB : B.card = n) (h2 : 2 ≤ n) (hu : u ∈ B) (hv : v ∈ B) :
    (n : R) * distSq (X u) (X v) ≤ scoreR X B := by
  by_cases huv : u = v
  · subst huv
    rw [distSq_self, mul_zero]
    exact scoreR_nonneg X B
  · let B' := (B.erase u).erase v
    have hv1 : v ∈ B.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩
    have huB' : u ∉ B' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hvB' : v ∉ B' := (Finset.notMem_erase v _)
    have hB'card : B'.card = n - 2 := by
      rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem hu, hB]
      omega
    have hB_eq : B = insert u (insert v B') := by
      rw [Finset.insert_erase hv1, Finset.insert_erase hu]
    have hu_not : u ∉ insert v B' := by
      simp [huv, huB']
    have hsum_expand :
        scoreR X B =
          2 * distSq (X u) (X v) +
          ∑ w ∈ B', (2 * (distSq (X w) (X u) + distSq (X w) (X v))) +
          scoreR X B' := by
      rw [hB_eq, scoreR_insert X (insert v B') hu_not, scoreR_insert X B' hvB',
        Finset.sum_insert hvB']
      have hsym : ∀ w ∈ B', distSq (X u) (X w) = distSq (X w) (X u) := fun w _ => distSq_symm _ _
      have hsym2 : ∀ w ∈ B', distSq (X v) (X w) = distSq (X w) (X v) := fun w _ => distSq_symm _ _
      rw [Finset.sum_congr rfl hsym, Finset.sum_congr rfl hsym2]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hB'lb : ((n - 2 : ℕ) : R) * distSq (X u) (X v) ≤
        ∑ w ∈ B', (2 * (distSq (X w) (X u) + distSq (X w) (X v))) := by
      calc ((n - 2 : ℕ) : R) * distSq (X u) (X v)
          = ∑ _w ∈ B', distSq (X u) (X v) := by rw [Finset.sum_const, nsmul_eq_mul, hB'card]
        _ ≤ ∑ w ∈ B', (2 * (distSq (X w) (X u) + distSq (X w) (X v))) :=
            Finset.sum_le_sum (fun w _ => parallelogram_lower (X u) (X v) (X w))
    have hnn : 0 ≤ scoreR X B' := scoreR_nonneg X B'
    have hcast : ((n - 2 : ℕ) : R) = (n : R) - 2 := by
      rw [Nat.cast_sub h2, Nat.cast_ofNat]
    rw [hcast] at hB'lb
    linarith

lemma init_score_bound (X : Fin N → Fin d → R) {B0 T : Finset (Fin N)} {n : ℕ} {u v : Fin N}
    (hB0 : B0.card = n) (hT : T.card = n) (h2 : 2 ≤ n) (hu : u ∈ B0) (hv : v ∈ B0)
    (hmax : ∀ i j : Fin N, distSq (X i) (X j) ≤ distSq (X u) (X v)) :
    scoreR X T ≤ ((n : R) - 1) * scoreR X B0 := by
  have h1 : 1 ≤ n := by omega
  have hup := scoreR_le_mul_max X hT hmax h1
  have hlo := scoreR_ge_n_mul_pair X hB0 h2 hu hv
  have hn1_nn : (0 : R) ≤ (n : R) - 1 := by
    have : (1 : R) ≤ (n : R) := by exact_mod_cast h1
    linarith
  have hmul : ((n : R) - 1) * ((n : R) * distSq (X u) (X v)) ≤ ((n : R) - 1) * scoreR X B0 :=
    mul_le_mul_of_nonneg_left hlo hn1_nn
  linarith

end OrderedRingAlgebra

section AlgorithmicAnalysis

lemma bernoulli_nat (K : ℕ) (hK : 1 ≤ K) : 2 * K ^ K ≤ (K + 1) ^ K := by
  have haux : ∀ r : ℕ, (K + r) * K ^ r ≤ K * (K + 1) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have h1 : K * (K + 1) ^ (r + 1) = (K + 1) * (K * (K + 1) ^ r) := by ring
      rw [h1]
      have h2 : (K + 1) * ((K + r) * K ^ r) ≤ (K + 1) * (K * (K + 1) ^ r) :=
        Nat.mul_le_mul_left (K + 1) ih
      have h3 : (K + (r + 1)) * K ^ (r + 1) ≤ (K + 1) * ((K + r) * K ^ r) := by
        have : (K + 1) * ((K + r) * K ^ r) = (K + (r + 1)) * K ^ (r + 1) + r * K ^ r := by ring
        omega
      exact le_trans h3 h2
  have h := haux K
  have h' : K * (2 * K ^ K) ≤ K * (K + 1) ^ K := by
    calc K * (2 * K ^ K) = (K + K) * K ^ K := by ring
      _ ≤ K * (K + 1) ^ K := h
  exact Nat.le_of_mul_le_mul_left h' (by omega)

lemma pow_budget_gt (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (n - 1) * (m * n * n) ^ swapBudget n m < (m * n * n + 1) ^ swapBudget n m := by
  set K := m * n * n
  set L := Nat.clog 2 n
  have hK : 1 ≤ K := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hB : swapBudget n m = K * L := by
    unfold swapBudget
    ring
  rw [hB]
  have h1 : 2 ^ L * K ^ (K * L) ≤ (K + 1) ^ (K * L) := by
    calc 2 ^ L * K ^ (K * L)
        = (2 * K ^ K) ^ L := by rw [pow_mul, ← mul_pow]
      _ ≤ ((K + 1) ^ K) ^ L := Nat.pow_le_pow_left (bernoulli_nat K hK) L
      _ = (K + 1) ^ (K * L) := by rw [← pow_mul]
  have h2 : n ≤ 2 ^ L := Nat.le_pow_clog (by omega) n
  have hKpos : 0 < K ^ (K * L) := Nat.pos_of_ne_zero (by positivity)
  have h3 : (n - 1) * K ^ (K * L) < n * K ^ (K * L) :=
    Nat.mul_lt_mul_of_pos_right (by omega) hKpos
  have h4 : n * K ^ (K * L) ≤ 2 ^ L * K ^ (K * L) :=
    Nat.mul_le_mul_right _ h2
  exact lt_of_lt_of_le h3 (le_trans h4 h1)

lemma pow_ge_budget_gt (n m t : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (ht : swapBudget n m ≤ t) :
    (n - 1) * (m * n * n) ^ t < (m * n * n + 1) ^ t := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction r with
  | zero => simpa using pow_budget_gt n m hn hm
  | succ r ih =>
    have hKpos : 0 < m * n * n := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    calc (n - 1) * (m * n * n) ^ (swapBudget n m + (r + 1))
        = (m * n * n) * ((n - 1) * (m * n * n) ^ (swapBudget n m + r)) := by ring
      _ < (m * n * n) * (m * n * n + 1) ^ (swapBudget n m + r) :=
          Nat.mul_lt_mul_of_pos_left ih hKpos
      _ ≤ (m * n * n + 1) * (m * n * n + 1) ^ (swapBudget n m + r) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = (m * n * n + 1) ^ (swapBudget n m + (r + 1)) := by ring

lemma padToSize_spec {N : ℕ} (seed : Finset (Fin N)) (n : ℕ)
    (hsn : seed.card ≤ n) (hnN : n ≤ N) :
    seed ⊆ padToSize seed n ∧ (padToSize seed n).card = n := by
  unfold padToSize
  refine ⟨Finset.subset_union_left, ?_⟩
  let rem := (List.finRange N).filter (fun i => decide (i ∉ seed))
  let extra := rem.take (n - seed.card)
  have hnodup_rem : rem.Nodup := (List.nodup_finRange N).filter _
  have hnodup_extra : extra.Nodup := hnodup_rem.sublist (List.take_sublist _ _)
  have hrem_toFinset : rem.toFinset = Finset.univ \ seed := by
    ext i
    simp [rem]
  have hrem_len : rem.length = N - seed.card := by
    have h1 := List.toFinset_card_of_nodup hnodup_rem
    rw [hrem_toFinset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin] at h1
    omega
  have hextra_len : extra.length = n - seed.card := by
    rw [List.length_take, hrem_len]
    omega
  have hdisj : Disjoint seed extra.toFinset := by
    rw [Finset.disjoint_left]
    intro i hi hmem
    have hmem' : i ∈ rem := List.mem_of_mem_take (List.mem_toFinset.mp hmem)
    simp [rem] at hmem'
    exact hmem' hi
  rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hnodup_extra, hextra_len]
  omega

section WithOrderedRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {N d : ℕ}

omit [CommRing R] [IsStrictOrderedRing R] in
lemma farthestPair_inner {D : Vector (Vector R N) N}
    (js : List (Fin N)) (i : Fin N) (acc : Fin N × Fin N × R × ℕ)
    (hacc : acc.2.2.1 = D[acc.1.1][acc.2.1.1]) :
    let res := js.foldl (fun (acc : Fin N × Fin N × R × ℕ) j =>
      let v := D[i.1][j.1]
      if acc.2.2.1 < v then (i, j, v, acc.2.2.2 + 1)
      else (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + 1)) acc
    res.2.2.1 = D[res.1.1][res.2.1.1] ∧
    acc.2.2.1 ≤ res.2.2.1 ∧
    (∀ j ∈ js, D[i.1][j.1] ≤ res.2.2.1) ∧
    res.2.2.2 = acc.2.2.2 + js.length := by
  induction js generalizing acc with
  | nil =>
    simp [hacc]
  | cons j js ih =>
    simp only [List.foldl_cons, List.length_cons]
    by_cases hlt : acc.2.2.1 < D[i.1][j.1]
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hval, hmono, hall, hcnt⟩ := ih (i, j, D[i.1][j.1], acc.2.2.2 + 1) rfl
      dsimp only at hcnt
      refine ⟨hval, le_trans hlt.le hmono, ?_, by omega⟩
      intro j' hj'
      rcases List.mem_cons.mp hj' with rfl | hj'
      · exact hmono
      · exact hall j' hj'
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hval, hmono, hall, hcnt⟩ := ih (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + 1) hacc
      dsimp only at hcnt
      refine ⟨hval, hmono, ?_, by omega⟩
      intro j' hj'
      rcases List.mem_cons.mp hj' with rfl | hj'
      · exact le_trans (not_lt.mp hlt) hmono
      · exact hall j' hj'

omit [CommRing R] [IsStrictOrderedRing R] in
lemma farthestPair_outer {D : Vector (Vector R N) N}
    (is : List (Fin N)) (acc : Fin N × Fin N × R × ℕ)
    (hacc : acc.2.2.1 = D[acc.1.1][acc.2.1.1]) :
    let res := is.foldl (fun (acc : Fin N × Fin N × R × ℕ) i =>
      (List.finRange N).foldl (fun (acc : Fin N × Fin N × R × ℕ) j =>
        let v := D[i.1][j.1]
        if acc.2.2.1 < v then (i, j, v, acc.2.2.2 + 1)
        else (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + 1)) acc) acc
    res.2.2.1 = D[res.1.1][res.2.1.1] ∧
    acc.2.2.1 ≤ res.2.2.1 ∧
    (∀ i ∈ is, ∀ j : Fin N, D[i.1][j.1] ≤ res.2.2.1) ∧
    res.2.2.2 = acc.2.2.2 + is.length * N := by
  induction is generalizing acc with
  | nil =>
    simp [hacc]
  | cons i is ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨hval1, hmono1, hall1, hcnt1⟩ := farthestPair_inner (D := D) (List.finRange N) i acc hacc
    set acc1 := (List.finRange N).foldl (fun (acc : Fin N × Fin N × R × ℕ) j =>
      let v := D[i.1][j.1]
      if acc.2.2.1 < v then (i, j, v, acc.2.2.2 + 1)
      else (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + 1)) acc
    obtain ⟨hval2, hmono2, hall2, hcnt2⟩ := ih acc1 hval1
    refine ⟨hval2, le_trans hmono1 hmono2, ?_, ?_⟩
    · intro i' hi' j
      rcases List.mem_cons.mp hi' with rfl | hi'
      · exact le_trans (hall1 j (List.mem_finRange j)) hmono2
      · exact hall2 i' hi' j
    · rw [hcnt2, hcnt1, List.length_finRange]
      ring

omit [IsStrictOrderedRing R] in
lemma farthestPair_spec (X : Fin N → Fin d → R) (hN : 0 < N)
    (D : Vector (Vector R N) N) (hD : ∀ i j : Fin N, D[i.1][j.1] = distSq (X i) (X j)) :
    let res := farthestPair D hN
    res.2.2 = N * N ∧
    ∀ i j : Fin N, distSq (X i) (X j) ≤ distSq (X res.1) (X res.2.1) := by
  unfold farthestPair
  let z : Fin N := ⟨0, hN⟩
  have hz : (0 : R) = D[z.1][z.1] := by rw [hD, distSq_self]
  obtain ⟨hval, _, hall, hcnt⟩ := farthestPair_outer (D := D) (List.finRange N) (z, z, 0, 0) hz
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [hcnt, List.length_finRange, zero_add]
  · intro i j
    rw [← hD i j, ← hD, ← hval]
    exact hall i (List.mem_finRange i) j

omit [IsStrictOrderedRing R] in
lemma scanOut_spec (D : Vector (Vector R N) N) (w : Vector R N) (s c : R)
    (B : Finset (Fin N)) (a : Fin N) (bs : List (Fin N)) (ops : ℕ) :
    let res := scanOut D w s c B a bs ops
    res.2 ≤ ops + 4 * bs.length ∧
    (∀ b, res.1 = some b → b ∈ bs ∧ b ∉ B ∧ s < c * (w[b.1] - w[a.1] - D[b.1][a.1])) ∧
    (res.1 = none → ∀ b ∈ bs, b ∉ B → ¬ (s < c * (w[b.1] - w[a.1] - D[b.1][a.1]))) := by
  induction bs generalizing ops with
  | nil =>
    simp [scanOut]
  | cons b bs ih =>
    unfold scanOut
    by_cases hb : b ∉ B
    · rw [if_pos hb]
      by_cases hlt : s < c * (w[b.1] - w[a.1] - D[b.1][a.1])
      · rw [if_pos hlt]
        simp only [List.length_cons]
        refine ⟨by omega, ?_, by simp⟩
        intro b' hb'
        cases hb'
        exact ⟨List.mem_cons_self, hb, hlt⟩
      · rw [if_neg hlt]
        simp only [List.length_cons]
        obtain ⟨hops, hsome, hnone⟩ := ih (ops + 4)
        refine ⟨by omega, ?_, ?_⟩
        · intro b' hb'
          obtain ⟨hmem, hnot, hgt⟩ := hsome b' hb'
          exact ⟨List.mem_cons_of_mem b hmem, hnot, hgt⟩
        · intro hn b' hb' hnot
          rcases List.mem_cons.mp hb' with rfl | hb'
          · exact hlt
          · exact hnone hn b' hb' hnot
    · rw [if_neg hb]
      simp only [List.length_cons]
      obtain ⟨hops, hsome, hnone⟩ := ih ops
      refine ⟨by omega, ?_, ?_⟩
      · intro b' hb'
        obtain ⟨hmem, hnot, hgt⟩ := hsome b' hb'
        exact ⟨List.mem_cons_of_mem b hmem, hnot, hgt⟩
      · intro hn b' hb' hnot
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact absurd hnot hb
        · exact hnone hn b' hb' hnot

omit [IsStrictOrderedRing R] in
lemma scanPairs_spec (D : Vector (Vector R N) N) (w : Vector R N) (s c : R)
    (B : Finset (Fin N)) (as : List (Fin N)) (ops : ℕ) :
    let res := scanPairs D w s c B as ops
    res.2 ≤ ops + 4 * (as.countP (fun a => decide (a ∈ B))) * N ∧
    (∀ a b, res.1 = some (a, b) → a ∈ as ∧ a ∈ B ∧ b ∉ B ∧
      s < c * (w[b.1] - w[a.1] - D[b.1][a.1])) ∧
    (res.1 = none → ∀ a ∈ as, a ∈ B → ∀ b : Fin N, b ∉ B →
      ¬ (s < c * (w[b.1] - w[a.1] - D[b.1][a.1]))) := by
  induction as generalizing ops with
  | nil =>
    simp [scanPairs]
  | cons a as ih =>
    unfold scanPairs
    by_cases ha : a ∈ B
    · simp only [ha, ↓reduceIte, List.countP_cons, decide_eq_true_eq]
      obtain ⟨hops1, hsome1, hnone1⟩ := scanOut_spec D w s c B a (List.finRange N) ops
      rw [List.length_finRange] at hops1
      cases hso : scanOut D w s c B a (List.finRange N) ops with
      | mk opt ops1 =>
        simp only [hso] at hops1 hsome1 hnone1
        cases opt with
        | some b =>
          dsimp only
          obtain ⟨_, hbB, hlt⟩ := hsome1 b rfl
          refine ⟨by nlinarith, ?_, by simp⟩
          intro a' b' heq
          cases heq
          exact ⟨List.mem_cons_self, ha, hbB, hlt⟩
        | none =>
          dsimp only
          obtain ⟨hops2, hsome2, hnone2⟩ := ih ops1
          refine ⟨by nlinarith, ?_, ?_⟩
          · intro a' b' heq
            obtain ⟨hmem, ha', hb', hlt⟩ := hsome2 a' b' heq
            exact ⟨List.mem_cons_of_mem a hmem, ha', hb', hlt⟩
          · intro hn a' ha' ha'B b hbB
            rcases List.mem_cons.mp ha' with rfl | ha'
            · exact hnone1 rfl b (List.mem_finRange b) hbB
            · exact hnone2 hn a' ha' ha'B b hbB
    · simp only [ha, ↓reduceIte, List.countP_cons, decide_eq_true_eq]
      obtain ⟨hops2, hsome2, hnone2⟩ := ih ops
      refine ⟨by simpa using hops2, ?_, ?_⟩
      · intro a' b' heq
        obtain ⟨hmem, ha', hb', hlt⟩ := hsome2 a' b' heq
        exact ⟨List.mem_cons_of_mem a hmem, ha', hb', hlt⟩
      · intro hn a' ha' ha'B b hbB
        rcases List.mem_cons.mp ha' with rfl | ha'
        · exact absurd ha'B ha
        · exact hnone2 hn a' ha' ha'B b hbB

lemma countP_finRange_mem (B : Finset (Fin N)) :
    (List.finRange N).countP (fun a => decide (a ∈ B)) = B.card := by
  rw [List.countP_eq_length_filter]
  have hnd : ((List.finRange N).filter (fun a => decide (a ∈ B))).Nodup :=
    (List.nodup_finRange N).filter _
  have htf : ((List.finRange N).filter (fun a => decide (a ∈ B))).toFinset = B := by
    ext i
    simp
  have hcard := List.toFinset_card_of_nodup hnd
  rw [htf] at hcard
  exact hcard.symm

lemma localSearchLoop_spec (X : Fin N → Fin d → R)
    (D : Vector (Vector R N) N) (hD : ∀ i j : Fin N, D[i.1][j.1] = distSq (X i) (X j))
    (n m : ℕ) (h2n : 2 ≤ n) (hnN : n ≤ N) (hm : 1 ≤ m)
    (B0 : Finset (Fin N))
    (hB0_bound : ∀ T : Finset (Fin N), T.card = n → scoreR X T ≤ ((n : R) - 1) * scoreR X B0)
    (fuel : ℕ) (B : Finset (Fin N)) (swaps ops : ℕ)
    (hBcard : B.card = n)
    (hFuel : swaps + fuel = swapBudget n m + 1)
    (hMono : scoreR X B0 ≤ scoreR X B)
    (hPow : ((m * n * n + 1 : ℕ) : R) ^ swaps * scoreR X B0 ≤
      ((m * n * n : ℕ) : R) ^ swaps * scoreR X B)
    (hPos : swaps = 0 ∨ 0 < scoreR X B0) :
    let res := localSearchLoop D ((2 * m * n * n : ℕ) : R) fuel B swaps ops
    res.subset.card = n ∧
    res.converged = true ∧
    res.swaps ≤ swapBudget n m ∧
    res.ringOps ≤ ops + fuel * (6 * N * n) ∧
    scoreR X B0 ≤ scoreR X res.subset ∧
    (∀ a ∈ res.subset, ∀ b ∉ res.subset,
      ((2 * m * n * n : ℕ) : R) * (weightR X res.subset b - weightR X res.subset a - distSq (X b) (X a)) ≤
        scoreR X res.subset) := by
  induction fuel generalizing B swaps ops with
  | zero =>
    exfalso
    have hsw : swapBudget n m ≤ swaps := by omega
    have hsw_pos : swaps ≠ 0 := by omega
    have hB0_pos : 0 < scoreR X B0 := hPos.resolve_left hsw_pos
    have hBT : scoreR X B ≤ ((n : R) - 1) * scoreR X B0 := hB0_bound B hBcard
    have hK_nn : (0 : R) ≤ ((m * n * n : ℕ) : R) ^ swaps := pow_nonneg (Nat.cast_nonneg _) _
    have h1 : ((m * n * n + 1 : ℕ) : R) ^ swaps * scoreR X B0 ≤
        (((n - 1 : ℕ) : R) * ((m * n * n : ℕ) : R) ^ swaps) * scoreR X B0 := by
      have hsub : ((n - 1 : ℕ) : R) = (n : R) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsub]
      calc ((m * n * n + 1 : ℕ) : R) ^ swaps * scoreR X B0
          ≤ ((m * n * n : ℕ) : R) ^ swaps * scoreR X B := hPow
        _ ≤ ((m * n * n : ℕ) : R) ^ swaps * (((n : R) - 1) * scoreR X B0) :=
            mul_le_mul_of_nonneg_left hBT hK_nn
        _ = (((n : R) - 1) * ((m * n * n : ℕ) : R) ^ swaps) * scoreR X B0 := by ring
    have h2 : ((m * n * n + 1 : ℕ) : R) ^ swaps ≤
        ((n - 1 : ℕ) : R) * ((m * n * n : ℕ) : R) ^ swaps :=
      le_of_mul_le_mul_right h1 hB0_pos
    have hgt : ((n - 1 : ℕ) : R) * ((m * n * n : ℕ) : R) ^ swaps <
        ((m * n * n + 1 : ℕ) : R) ^ swaps := by
      have hnat := pow_ge_budget_gt n m swaps h2n hm hsw
      exact_mod_cast hnat
    exact not_lt_of_ge h2 hgt
  | succ fuel ih =>
    unfold localSearchLoop
    let w : Vector R N := Vector.ofFn fun i => ∑ j ∈ B, D[i.1][j.1]
    let s : R := ∑ i ∈ B, w[i.1]
    let c : R := ((2 * m * n * n : ℕ) : R)
    let stepBaseOps := ops + N * B.card + B.card
    have hw_eq : ∀ i : Fin N, w[i.1] = weightR X B i := by
      intro i
      simp only [w, Vector.getElem_ofFn, weightR]
      exact Finset.sum_congr rfl (fun j _ => hD i j)
    have hs_eq : s = scoreR X B := by
      simp only [s, scoreR_eq_sum_weightR]
      exact Finset.sum_congr rfl (fun i _ => hw_eq i)
    obtain ⟨hops, hsome, hnone⟩ := scanPairs_spec D w s c B (List.finRange N) stepBaseOps
    rw [countP_finRange_mem, hBcard] at hops
    have hN1 : 1 ≤ N := by omega
    have hstep_ops : stepBaseOps + 4 * n * N ≤ ops + 6 * N * n := by
      simp only [stepBaseOps, hBcard]
      have : n ≤ N * n := by nlinarith
      nlinarith
    have hgoal : scanPairs D (Vector.ofFn fun i : Fin N => ∑ j ∈ B, D[i.1][j.1])
        (∑ i ∈ B, (Vector.ofFn fun i : Fin N => ∑ j ∈ B, D[i.1][j.1])[i.1])
        ((2 * m * n * n : ℕ) : R) B (List.finRange N) (ops + N * B.card + B.card) =
        scanPairs D w s c B (List.finRange N) stepBaseOps := rfl
    dsimp only
    rw [hgoal]
    cases hsp : scanPairs D w s c B (List.finRange N) stepBaseOps with
    | mk opt ops' =>
      simp only [hsp] at hops hsome hnone
      cases opt with
      | none =>
        dsimp only
        refine ⟨hBcard, rfl, by omega, ?_, hMono, ?_⟩
        · have h1 : ops' ≤ ops + 6 * N * n := le_trans hops hstep_ops
          have h2 : 6 * N * n ≤ (fuel + 1) * (6 * N * n) := Nat.le_mul_of_pos_left _ (Nat.succ_pos fuel)
          omega
        · intro a ha b hb
          have hnot := hnone rfl a (List.mem_finRange a) ha b hb
          rw [hs_eq, hw_eq b, hw_eq a, hD b a] at hnot
          exact not_lt.mp hnot
      | some ab =>
        rcases ab with ⟨a, b⟩
        dsimp only
        obtain ⟨_, haB, hbB, hlt⟩ := hsome a b rfl
        rw [hs_eq, hw_eq b, hw_eq a, hD b a] at hlt
        let B' := insert b (B.erase a)
        have hB'card : B'.card = n := by
          have hb_er : b ∉ B.erase a := fun h => hbB (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hb_er, Finset.card_erase_of_mem haB, hBcard]
          omega
        have hDelta : scoreR X B' - scoreR X B =
            2 * (weightR X B b - weightR X B a - distSq (X b) (X a)) :=
          scoreR_swap X B haB hbB
        have hStepIneq : ((m * n * n + 1 : ℕ) : R) * scoreR X B <
            ((m * n * n : ℕ) : R) * scoreR X B' := by
          have hc_eq : c = ((m * n * n : ℕ) : R) * 2 := by
            simp only [c]; push_cast; ring
          rw [hc_eq, mul_assoc, ← hDelta] at hlt
          have : ((m * n * n + 1 : ℕ) : R) = ((m * n * n : ℕ) : R) + 1 := by push_cast; ring
          rw [this]
          linarith
        have hB0_pos : 0 < scoreR X B0 := by
          rcases lt_or_eq_of_le (scoreR_nonneg X B0) with hpos | heq
          · exact hpos
          · exfalso
            have hB_le : scoreR X B ≤ 0 := by
              have h := hB0_bound B hBcard
              rw [← heq, mul_zero] at h
              exact h
            have hB'_le : scoreR X B' ≤ 0 := by
              have h := hB0_bound B' hB'card
              rw [← heq, mul_zero] at h
              exact h
            have hB_eq : scoreR X B = 0 := le_antisymm hB_le (scoreR_nonneg X B)
            have hB'_eq : scoreR X B' = 0 := le_antisymm hB'_le (scoreR_nonneg X B')
            rw [hB_eq, hB'_eq, mul_zero, mul_zero] at hStepIneq
            exact lt_irrefl 0 hStepIneq
        have hMono' : scoreR X B0 ≤ scoreR X B' := by
          have hK_pos : (0 : R) < ((m * n * n : ℕ) : R) := by
            have : 0 < m * n * n := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
            exact_mod_cast this
          have hB_nn : 0 ≤ scoreR X B := scoreR_nonneg X B
          have hle : ((m * n * n : ℕ) : R) * scoreR X B ≤ ((m * n * n : ℕ) : R) * scoreR X B' := by
            have : ((m * n * n + 1 : ℕ) : R) = ((m * n * n : ℕ) : R) + 1 := by push_cast; ring
            rw [this] at hStepIneq
            linarith
          exact le_trans hMono (le_of_mul_le_mul_left hle hK_pos)
        have hPow' : ((m * n * n + 1 : ℕ) : R) ^ (swaps + 1) * scoreR X B0 ≤
            ((m * n * n : ℕ) : R) ^ (swaps + 1) * scoreR X B' := by
          have h1 : ((m * n * n + 1 : ℕ) : R) * (((m * n * n + 1 : ℕ) : R) ^ swaps * scoreR X B0) ≤
              ((m * n * n + 1 : ℕ) : R) * (((m * n * n : ℕ) : R) ^ swaps * scoreR X B) :=
            mul_le_mul_of_nonneg_left hPow (Nat.cast_nonneg _)
          have h2 : ((m * n * n : ℕ) : R) ^ swaps * (((m * n * n + 1 : ℕ) : R) * scoreR X B) ≤
              ((m * n * n : ℕ) : R) ^ swaps * (((m * n * n : ℕ) : R) * scoreR X B') :=
            mul_le_mul_of_nonneg_left hStepIneq.le (pow_nonneg (Nat.cast_nonneg _) _)
          calc ((m * n * n + 1 : ℕ) : R) ^ (swaps + 1) * scoreR X B0
              = ((m * n * n + 1 : ℕ) : R) * (((m * n * n + 1 : ℕ) : R) ^ swaps * scoreR X B0) := by ring
            _ ≤ ((m * n * n + 1 : ℕ) : R) * (((m * n * n : ℕ) : R) ^ swaps * scoreR X B) := h1
            _ = ((m * n * n : ℕ) : R) ^ swaps * (((m * n * n + 1 : ℕ) : R) * scoreR X B) := by ring
            _ ≤ ((m * n * n : ℕ) : R) ^ swaps * (((m * n * n : ℕ) : R) * scoreR X B') := h2
            _ = ((m * n * n : ℕ) : R) ^ (swaps + 1) * scoreR X B' := by ring
        obtain ⟨hrc, hconv, hsw, hro, hrmono, hrloc⟩ :=
          ih B' (swaps + 1) ops' hB'card (by omega) hMono' hPow' (Or.inr hB0_pos)
        refine ⟨hrc, hconv, hsw, ?_, hrmono, hrloc⟩
        have hops_le : ops' ≤ ops + 6 * N * n := le_trans hops hstep_ops
        calc (localSearchLoop D c fuel B' (swaps + 1) ops').ringOps
            ≤ ops' + fuel * (6 * N * n) := hro
          _ ≤ (ops + 6 * N * n) + fuel * (6 * N * n) := Nat.add_le_add_right hops_le _
          _ = ops + (fuel + 1) * (6 * N * n) := by ring

lemma localSearch_spec (X : Fin N → Fin d → R) (n m : ℕ) (hn : n ≤ N) (hm : 1 ≤ m) :
    let res := localSearch X n m
    res.subset.card = n ∧
    res.converged = true ∧
    res.swaps ≤ swapBudget n m ∧
    res.ringOps ≤ (3 * d + 1) * N ^ 2 + (swapBudget n m + 1) * (6 * N * n) ∧
    (n ≤ 2 → ∀ T : Finset (Fin N), T.card = n → scoreR X T ≤ scoreR X res.subset) ∧
    (2 ≤ n → ∀ T : Finset (Fin N), T.card = n →
      (m : R) * ((n : R) - 1) * scoreR X T ≤ ((m : R) * ((n : R) + 1) + 1) * scoreR X res.subset) := by
  unfold localSearch
  by_cases h : 2 ≤ n ∧ n ≤ N
  · rw [dif_pos h]
    dsimp only
    have h2n : 2 ≤ n := h.1
    have hN : 0 < N := by omega
    let D : Vector (Vector R N) N :=
      Vector.ofFn fun i => Vector.ofFn fun j => distSq (X i) (X j)
    have hD : ∀ i j : Fin N, D[i.1][j.1] = distSq (X i) (X j) := by
      intro i j
      simp [D]
    obtain ⟨hpair_ops, hpair_max⟩ := farthestPair_spec X hN D hD
    set fp := farthestPair D hN
    let u := fp.1
    let v := fp.2.1
    let pairOps := fp.2.2
    have hseed_le : ({u, v} : Finset (Fin N)).card ≤ n := by
      have : ({u, v} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨hB0_sub, hB0_card⟩ := padToSize_spec ({u, v} : Finset (Fin N)) n hseed_le hn
    let B0 := padToSize ({u, v} : Finset (Fin N)) n
    have huB0 : u ∈ B0 := hB0_sub (by simp)
    have hvB0 : v ∈ B0 := hB0_sub (by simp)
    have hB0_bound : ∀ T : Finset (Fin N), T.card = n → scoreR X T ≤ ((n : R) - 1) * scoreR X B0 :=
      fun T hT => init_score_bound X hB0_card hT h2n huB0 hvB0 hpair_max
    obtain ⟨hrc, hconv, hsw, hro, hmono, hloc⟩ :=
      localSearchLoop_spec X D hD n m h2n hn hm B0 hB0_bound
        (swapBudget n m + 1) B0 0 (3 * d * N * N + pairOps)
        hB0_card (by omega) le_rfl (by simp) (Or.inl rfl)
    refine ⟨hrc, hconv, hsw, ?_, ?_, ?_⟩
    · have hp_eq : pairOps = N * N := hpair_ops
      calc (localSearchLoop D ((2 * m * n * n : ℕ) : R) (swapBudget n m + 1) B0 0
              (3 * d * N * N + pairOps)).ringOps
          ≤ (3 * d * N * N + pairOps) + (swapBudget n m + 1) * (6 * N * n) := hro
        _ = (3 * d + 1) * N ^ 2 + (swapBudget n m + 1) * (6 * N * n) := by
            rw [hp_eq]; ring
    · intro hle2 T hT
      have hn2 : n = 2 := by omega
      have h1 := hB0_bound T hT
      rw [hn2] at h1
      norm_num at h1
      exact le_trans h1 hmono
    · intro _ T hT
      let S := (localSearchLoop D ((2 * m * n * n : ℕ) : R) (swapBudget n m + 1) B0 0
        (3 * d * N * N + pairOps)).subset
      have hp_pos : 0 < m * n * n := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hloc' : ∀ a ∈ S, ∀ b ∉ S,
          (2 * (m * n * n : ℕ) : R) *
            (weightR X S b - weightR X S a - distSq (X b) (X a)) ≤ scoreR X S := by
        intro a ha b hb
        have hcast : ((2 * m * n * n : ℕ) : R) = (2 * (m * n * n : ℕ) : R) := by push_cast; ring
        calc (2 * (m * n * n : ℕ) : R) * (weightR X S b - weightR X S a - distSq (X b) (X a))
            = ((2 * m * n * n : ℕ) : R) * (weightR X S b - weightR X S a - distSq (X b) (X a)) := by
                rw [hcast]
          _ ≤ scoreR X S := hloc a ha b hb
      have hmst := master_local_opt_bound X hrc hT hp_pos (scoreR_nonneg X S) hloc'
      have hn2_pos : (0 : R) < (n : R) ^ 2 := by
        have : (0 : R) < (n : R) := by exact_mod_cast (show 0 < n by omega)
        exact pow_pos this 2
      have hfac :
          (n : R) ^ 2 * ((m : R) * ((n : R) - 1) * scoreR X T) ≤
            (n : R) ^ 2 * (((m : R) * ((n : R) + 1) + 1) * scoreR X S) := by
        have hcast : ((m * n * n : ℕ) : R) = (m : R) * (n : R) ^ 2 := by push_cast; ring
        rw [hcast] at hmst
        linarith
      exact le_of_mul_le_mul_left hfac hn2_pos
  · rw [dif_neg h]
    dsimp only
    have hn1 : n ≤ 1 := by omega
    have hcard : ((List.finRange N).take n).toFinset.card = n := by
      rw [List.toFinset_card_of_nodup
        (List.Nodup.sublist (List.take_sublist n _) (List.nodup_finRange N)),
        List.length_take, List.length_finRange, min_eq_left hn]
    refine ⟨hcard, rfl, Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
    · intro _ T hT
      rw [scoreR_card_le_one X (hT.trans_le hn1), scoreR_card_le_one X (hcard.trans_le hn1)]
    · intro h2n
      omega

end WithOrderedRing

end AlgorithmicAnalysis

section EuclideanConnection

lemma distSq_eq_euclidean_norm_sq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    distSq (fun r => x r) (fun r => y r) = ‖x - y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold distSq
  apply Finset.sum_congr rfl
  intro r _
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

lemma scoreR_eq_euclidean {N d : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin N)) :
    scoreR (fun i r => X i r) S = ∑ i ∈ S, ∑ j ∈ S, ‖X i - X j‖ ^ 2 := by
  unfold scoreR
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact distSq_eq_euclidean_norm_sq (X i) (X j)

end EuclideanConnection

section TightnessConstruction

private noncomputable def tightCoord (n : ℕ) (i r : Fin (2 * n)) : ℝ :=
  if i.1 < n then
    (if r.1 = i.1 then (n : ℝ) else 0) - (if r.1 < n then (1 : ℝ) else 0)
  else
    Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) - 1)) *
      ((if r.1 = i.1 then (n : ℝ) else 0) - (if n ≤ r.1 then (1 : ℝ) else 0))

private lemma tight_card_lo (n : ℕ) :
    (Finset.univ.filter (fun i : Fin (2 * n) => i.1 < n)).card = n := by
  have h : (Finset.univ.filter (fun i : Fin (2 * n) => i.1 < n)).card =
      (Finset.univ : Finset (Fin n)).card := by
    apply Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab
      have hval : a.1 = b.1 := congrArg (fun x : Fin n => x.1) hab
      exact Fin.ext hval
    · intro b _
      refine ⟨⟨b.1, by omega⟩, ?_, by ext; rfl⟩
      simp [b.2]
  simpa using h

private lemma tight_card_hi (n : ℕ) :
    (Finset.univ.filter (fun i : Fin (2 * n) => n ≤ i.1)).card = n := by
  have h : (Finset.univ.filter (fun i : Fin (2 * n) => n ≤ i.1)).card =
      (Finset.univ : Finset (Fin n)).card := by
    apply Finset.card_bij (fun i hi => ⟨i.1 - n, by have := i.2; have := (Finset.mem_filter.mp hi).2; omega⟩)
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hval : a.1 - n = b.1 - n := congrArg Fin.val hab
      exact Fin.ext (by omega)
    · intro b _
      refine ⟨⟨n + b.1, by omega⟩, ?_, by ext; simp⟩
      simp
  simpa using h

private lemma tight_normSq_lo {n : ℕ} (h2 : 2 ≤ n) {i : Fin (2 * n)} (hi : i.1 < n) :
    normSq (tightCoord n i) = (n : ℝ) * ((n : ℝ) - 1) := by
  unfold normSq
  let B : Finset (Fin (2 * n)) := Finset.univ.filter (fun r => r.1 < n)
  have hsub : ∑ r : Fin (2 * n), (tightCoord n i r) ^ 2 = ∑ r ∈ B, (tightCoord n i r) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ B)
    intro r _ hr
    have hrn : ¬ r.1 < n := by simpa [B] using hr
    have hri : r.1 ≠ i.1 := by omega
    simp [tightCoord, hi, hrn, hri]
  rw [hsub]
  have hiB : i ∈ B := by simp [B, hi]
  rw [← Finset.add_sum_erase B _ hiB]
  have hdiag : (tightCoord n i i) ^ 2 = ((n : ℝ) - 1) ^ 2 := by
    simp [tightCoord, hi]
  have hoff : ∑ r ∈ B.erase i, (tightCoord n i r) ^ 2 = ((n : ℝ) - 1) := by
    have h1 : ∀ r ∈ B.erase i, (tightCoord n i r) ^ 2 = 1 := by
      intro r hr
      have hne : r ≠ i := (Finset.mem_erase.mp hr).1
      have hrB : r.1 < n := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
      have hne' : r.1 ≠ i.1 := fun h => hne (Fin.ext h)
      simp [tightCoord, hi, hrB, hne']
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem hiB, tight_card_lo, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hdiag, hoff]
  ring

private lemma tight_normSq_hi {n : ℕ} (h2 : 2 ≤ n) {j : Fin (2 * n)} (hj : n ≤ j.1) :
    normSq (tightCoord n j) = (n : ℝ) * ((n : ℝ) + 1) := by
  unfold normSq
  let T : Finset (Fin (2 * n)) := Finset.univ.filter (fun r => n ≤ r.1)
  have hjnot : ¬ j.1 < n := by omega
  have hsub : ∑ r : Fin (2 * n), (tightCoord n j r) ^ 2 = ∑ r ∈ T, (tightCoord n j r) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ T)
    intro r _ hr
    have hrn : ¬ n ≤ r.1 := by simpa [T] using hr
    have hrj : r.1 ≠ j.1 := by omega
    simp [tightCoord, hjnot, hrn, hrj]
  rw [hsub]
  have hjT : j ∈ T := by simp [T, hj]
  rw [← Finset.add_sum_erase T _ hjT]
  set α := Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) - 1))
  have hα_sq : α ^ 2 = ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
    apply Real.sq_sqrt
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    positivity
  have hdiag : (tightCoord n j j) ^ 2 = α ^ 2 * ((n : ℝ) - 1) ^ 2 := by
    simp [tightCoord, hjnot, hj, α, mul_pow]
  have hoff : ∑ r ∈ T.erase j, (tightCoord n j r) ^ 2 = α ^ 2 * ((n : ℝ) - 1) := by
    have h1 : ∀ r ∈ T.erase j, (tightCoord n j r) ^ 2 = α ^ 2 := by
      intro r hr
      have hne : r ≠ j := (Finset.mem_erase.mp hr).1
      have hrT : n ≤ r.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
      have hne' : r.1 ≠ j.1 := fun h => hne (Fin.ext h)
      simp [tightCoord, hjnot, hrT, hne', α]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem hjT, tight_card_hi, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [hdiag, hoff, hα_sq]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    linarith
  field_simp [hn1]
  ring

private lemma tight_distSq_lo_lo {n : ℕ} {i j : Fin (2 * n)}
    (hi : i.1 < n) (hj : j.1 < n) (hij : i ≠ j) :
    distSq (tightCoord n i) (tightCoord n j) = 2 * (n : ℝ) ^ 2 := by
  unfold distSq
  have hpair : ∑ r : Fin (2 * n), (tightCoord n i r - tightCoord n j r) ^ 2 =
      ∑ r ∈ ({i, j} : Finset (Fin (2 * n))), (tightCoord n i r - tightCoord n j r) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    have hri : r.1 ≠ i.1 := fun h => hr (by simp [Fin.ext h])
    have hrj : r.1 ≠ j.1 := fun h => hr (by simp [Fin.ext h])
    simp [tightCoord, hi, hj, hri, hrj]
  rw [hpair, Finset.sum_pair hij]
  have hij' : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  have hji' : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
  simp [tightCoord, hi, hj, hij', hji']
  ring

private lemma tight_distSq_hi_hi {n : ℕ} (h2 : 2 ≤ n) {i j : Fin (2 * n)}
    (hi : n ≤ i.1) (hj : n ≤ j.1) (hij : i ≠ j) :
    distSq (tightCoord n i) (tightCoord n j) =
      2 * (n : ℝ) ^ 2 * (((n : ℝ) + 1) / ((n : ℝ) - 1)) := by
  unfold distSq
  have hinot : ¬ i.1 < n := by omega
  have hjnot : ¬ j.1 < n := by omega
  have hpair : ∑ r : Fin (2 * n), (tightCoord n i r - tightCoord n j r) ^ 2 =
      ∑ r ∈ ({i, j} : Finset (Fin (2 * n))), (tightCoord n i r - tightCoord n j r) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    have hri : r.1 ≠ i.1 := fun h => hr (by simp [Fin.ext h])
    have hrj : r.1 ≠ j.1 := fun h => hr (by simp [Fin.ext h])
    simp [tightCoord, hinot, hjnot, hri, hrj]
  rw [hpair, Finset.sum_pair hij]
  have hij' : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  have hji' : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
  set α := Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) - 1))
  have hα_sq : α ^ 2 = ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
    apply Real.sq_sqrt
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    positivity
  have h1 : (tightCoord n i i - tightCoord n j i) ^ 2 = α ^ 2 * (n : ℝ) ^ 2 := by
    simp only [tightCoord, hinot, hjnot, ↓reduceIte, hi, hij', α]
    ring
  have h2' : (tightCoord n i j - tightCoord n j j) ^ 2 = α ^ 2 * (n : ℝ) ^ 2 := by
    simp only [tightCoord, hinot, hjnot, ↓reduceIte, hj, hji', α]
    ring
  rw [h1, h2', hα_sq]
  ring

private lemma tight_distSq_lo_hi {n : ℕ} (h2 : 2 ≤ n) {i j : Fin (2 * n)}
    (hi : i.1 < n) (hj : n ≤ j.1) :
    distSq (tightCoord n i) (tightCoord n j) = 2 * (n : ℝ) ^ 2 := by
  rw [distSq_expand]
  have hdot : dot (tightCoord n i) (tightCoord n j) = 0 := by
    unfold dot
    apply Finset.sum_eq_zero
    intro r _
    have hjnot : ¬ j.1 < n := by omega
    by_cases hr : r.1 < n
    · have hrj : r.1 ≠ j.1 := by omega
      have hrn : ¬ n ≤ r.1 := by omega
      simp [tightCoord, hjnot, hrj, hrn]
    · have hri : r.1 ≠ i.1 := by omega
      simp [tightCoord, hi, hr, hri]
  rw [hdot, tight_normSq_lo h2 hi, tight_normSq_hi h2 hj]
  ring

lemma tightness_exists (n : ℕ) (h2 : 2 ≤ n) :
    ∃ (N d : ℕ) (X : Fin N → EuclideanSpace ℝ (Fin d)) (B T : Finset (Fin N)),
      B.card = n ∧ T.card = n ∧
      0 < (∑ i ∈ T, ∑ j ∈ T, ‖X i - X j‖ ^ 2) ∧
      (∀ a ∈ B, ∀ b ∉ B,
        (∑ i ∈ insert b (B.erase a), ∑ j ∈ insert b (B.erase a), ‖X i - X j‖ ^ 2) ≤
          (∑ i ∈ B, ∑ j ∈ B, ‖X i - X j‖ ^ 2)) ∧
      (((n : ℝ) - 1) / ((n : ℝ) + 1)) * (∑ i ∈ T, ∑ j ∈ T, ‖X i - X j‖ ^ 2) =
        (∑ i ∈ B, ∑ j ∈ B, ‖X i - X j‖ ^ 2) := by
  refine ⟨2 * n, 2 * n,
    fun i => (WithLp.equiv 2 (Fin (2 * n) → ℝ)).symm (tightCoord n i),
    Finset.univ.filter (fun i : Fin (2 * n) => i.1 < n),
    Finset.univ.filter (fun i : Fin (2 * n) => n ≤ i.1), ?_⟩
  let X : Fin (2 * n) → EuclideanSpace ℝ (Fin (2 * n)) :=
    fun i => (WithLp.equiv 2 (Fin (2 * n) → ℝ)).symm (tightCoord n i)
  let B : Finset (Fin (2 * n)) := Finset.univ.filter (fun i => i.1 < n)
  let T : Finset (Fin (2 * n)) := Finset.univ.filter (fun i => n ≤ i.1)
  have hcoord : (fun i r => X i r) = tightCoord n := rfl
  have hBcard : B.card = n := tight_card_lo n
  have hTcard : T.card = n := tight_card_hi n
  have hw_lo : ∀ a ∈ B, weightR (tightCoord n) B a = ((n : ℝ) - 1) * (2 * (n : ℝ) ^ 2) := by
    intro a ha
    have ha' : a.1 < n := (Finset.mem_filter.mp ha).2
    unfold weightR
    rw [← Finset.add_sum_erase B _ ha, distSq_self, zero_add]
    have h1 : ∀ j ∈ B.erase a, distSq (tightCoord n a) (tightCoord n j) = 2 * (n : ℝ) ^ 2 := by
      intro j hj
      exact tight_distSq_lo_lo ha' (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        (Finset.mem_erase.mp hj).1.symm
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem ha, hBcard, Nat.cast_sub (by omega), Nat.cast_one]
  have hw_hi : ∀ b ∉ B, weightR (tightCoord n) B b = (n : ℝ) * (2 * (n : ℝ) ^ 2) := by
    intro b hb
    have hb' : n ≤ b.1 := by
      have : ¬ b.1 < n := by simpa [B] using hb
      omega
    unfold weightR
    have h1 : ∀ j ∈ B, distSq (tightCoord n b) (tightCoord n j) = 2 * (n : ℝ) ^ 2 := by
      intro j hj
      rw [distSq_symm]
      exact tight_distSq_lo_hi h2 (Finset.mem_filter.mp hj).2 hb'
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hBcard]
  have hScB : scoreR (tightCoord n) B = 2 * (n : ℝ) ^ 3 * ((n : ℝ) - 1) := by
    rw [scoreR_eq_sum_weightR, Finset.sum_congr rfl hw_lo, Finset.sum_const, nsmul_eq_mul, hBcard]
    ring
  have hScT : scoreR (tightCoord n) T = 2 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) := by
    unfold scoreR
    have hrow : ∀ i ∈ T, ∑ j ∈ T, distSq (tightCoord n i) (tightCoord n j) =
        2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) := by
      intro i hi
      have hi' : n ≤ i.1 := (Finset.mem_filter.mp hi).2
      rw [← Finset.add_sum_erase T _ hi, distSq_self, zero_add]
      have h1 : ∀ j ∈ T.erase i, distSq (tightCoord n i) (tightCoord n j) =
          2 * (n : ℝ) ^ 2 * (((n : ℝ) + 1) / ((n : ℝ) - 1)) := by
        intro j hj
        exact tight_distSq_hi_hi h2 hi' (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
          (Finset.mem_erase.mp hj).1.symm
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hi, hTcard, Nat.cast_sub (by omega), Nat.cast_one]
      have hn1 : (n : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
        linarith
      field_simp [hn1]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, hTcard]
    ring
  refine ⟨hBcard, hTcard, ?_, ?_, ?_⟩
  · rw [← scoreR_eq_euclidean, hcoord, hScT]
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  · intro a ha b hb
    rw [← scoreR_eq_euclidean, ← scoreR_eq_euclidean, hcoord]
    have hsw := scoreR_swap (tightCoord n) B ha hb
    have hb' : n ≤ b.1 := by
      have : ¬ b.1 < n := by simpa [B] using hb
      omega
    have hba : distSq (tightCoord n b) (tightCoord n a) = 2 * (n : ℝ) ^ 2 := by
      rw [distSq_symm]
      exact tight_distSq_lo_hi h2 (Finset.mem_filter.mp ha).2 hb'
    rw [hw_hi b hb, hw_lo a ha, hba] at hsw
    linarith
  · rw [← scoreR_eq_euclidean, ← scoreR_eq_euclidean, hcoord, hScT, hScB]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]

end TightnessConstruction

end OMA.P_mo_210153_c3

open OMA.S_mo_210153_c3 OMA.P_mo_210153_c3

theorem OMA.solution : type_of% @OMA.S_mo_210153_c3.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N d n m hn hm X
    dsimp only [selectQ]
    obtain ⟨hc, hconv, hsw, hro, hex, happrox⟩ := localSearch_spec X n m hn hm
    refine ⟨hc, hconv, hsw, hro, hex, ?_⟩
    intro h2n T hT
    have hden : (0 : ℚ) < (m : ℚ) * ((n : ℚ) + 1) + 1 := by
      have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
      have hn_nn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg _
      positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have h := happrox h2n T hT
    linarith
  · intro N d n m hn hm X
    obtain ⟨hc, hconv, hsw, hro, hex, happrox⟩ :=
      localSearch_spec (fun i r => X i r) n m hn hm
    refine ⟨hc, hconv, hsw, hro, ?_, ?_⟩
    · intro hle2 T hT
      rw [← scoreR_eq_euclidean, ← scoreR_eq_euclidean]
      exact hex hle2 T hT
    · intro h2n T hT
      rw [← scoreR_eq_euclidean, ← scoreR_eq_euclidean]
      have hden : (0 : ℝ) < (m : ℝ) * ((n : ℝ) + 1) + 1 := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      have h := happrox h2n T hT
      linarith
  · intro N d n h2n hnN X B hB hloc T hT
    rw [← scoreR_eq_euclidean, ← scoreR_eq_euclidean]
    have hloc' : ∀ a ∈ B, ∀ b ∉ B,
        (2 * (1 : ℕ) : ℝ) *
          (weightR (fun i r => X i r) B b - weightR (fun i r => X i r) B a -
            distSq (fun r => X b r) (fun r => X a r)) ≤ 0 := by
      intro a ha b hb
      have h1 := hloc a ha b hb
      rw [← scoreR_eq_euclidean, ← scoreR_eq_euclidean] at h1
      have hsw := scoreR_swap (fun i r => X i r) B ha hb
      have : (2 * (1 : ℕ) : ℝ) = 2 := by norm_num
      rw [this]
      linarith
    have hmst := master_local_opt_bound (fun i r => X i r) hB hT (by omega) le_rfl hloc'
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    simp only [Nat.cast_one, one_mul, mul_zero, add_zero] at hmst
    linarith
  · exact tightness_exists
