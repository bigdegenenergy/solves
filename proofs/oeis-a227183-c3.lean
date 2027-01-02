import OMAStatements.S_oeis_a227183_c3

/-!
Proof of `OMA.S_oeis_a227183_c3.main` for OEIS A227183, A227368, and A227370.

Outline:
1. Partition bijection, occurrence counts `A000041(n)`, and last occurrences `2 ^ n - 1`:
   reused from `oeis-a227183` (mapping `k` to the multiset `M k` of parts of `runs (Nat.bits k)`).
2. Top-down `score` formulation (from `oeis-a227183-c2`) proved equal to `a` by matching the
   LSB-append recurrence for `(a x, (M x).card)`.
3. Exact evaluation `a (firstOcc n) = n`, bit-length bounds `2 ^ (L - 1) ≤ firstOcc (n + 1) < 2 ^ L`,
   and minimality `∀ x, a x = n → firstOcc n ≤ x` via forced alternating prefixes (`force_alt`),
   `score_gap` (from `oeis-a227183-c2`), and unique attainment of `r * (m + 1)`.
4. Binary width `(firstOcc (n + 1)).log2 + 1 = Nat.sqrt (4 * n + 1)` from the bit-length bounds.
5. `StrictMono (firstOcc ∘ π)` and `Function.Involutive π` for the explicit `A061887` swap
   involution `π` (reusing the block decomposition and involution proof from `oeis-a227183-c2`,
   with direct comparisons of the explicit formula `firstOcc`).
-/

namespace OMA.P_oeis_a227183_c3

open OMA.S_oeis_a227183_c3

/-! Section 1: Partition bijection, occurrence count, and last occurrence (from oeis-a227183). -/

lemma runsAux_succ (l : List Bool) (b : Bool) (c : ℕ) :
    ∃ h t, runsAux l b c = h :: t ∧ runsAux l b (c + 1) = (h + 1) :: t := by
  induction l generalizing b c with
  | nil => exact ⟨c, [], by simp [runsAux], by simp [runsAux]⟩
  | cons x l ih =>
    by_cases hx : x = b
    · obtain ⟨h, t, h1, h2⟩ := ih b (c + 1)
      exact ⟨h, t, by simp [runsAux, hx, h1], by simp [runsAux, hx, h2]⟩
    · exact ⟨c, runsAux l x 1, by simp [runsAux, hx], by simp [runsAux, hx]⟩

lemma runsAux_pos (l : List Bool) (b : Bool) (c : ℕ) (hc : 1 ≤ c) :
    ∀ r ∈ runsAux l b c, 1 ≤ r := by
  induction l generalizing b c with
  | nil => intro r hr; simp [runsAux] at hr; omega
  | cons x l ih =>
    intro r hr
    by_cases hx : x = b
    · simp only [runsAux, hx, if_true] at hr
      exact ih b (c + 1) (by omega) r hr
    · simp only [runsAux, hx, if_false, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hc
      · exact ih x 1 le_rfl r hr

lemma runs_pos (l : List Bool) : ∀ r ∈ runs l, 1 ≤ r := by
  cases l with
  | nil => simp [runs]
  | cons x l => exact runsAux_pos l x 1 le_rfl

lemma partsAux_succ (rs : List ℕ) (p : ℕ) (hp : 1 ≤ p) (hrs : ∀ r ∈ rs, 1 ≤ r) :
    partsAux (p + 1) rs = (partsAux p rs).map (· + 1) := by
  induction rs generalizing p with
  | nil => simp [partsAux]
  | cons r rs ih =>
    have hr : 1 ≤ r := hrs r (by simp)
    have e : p + 1 + r - 1 = (p + r - 1) + 1 := by omega
    simp only [partsAux, e, List.map_cons]
    rw [ih (p + r - 1) (by omega) (fun x hx => hrs x (by simp [hx]))]

lemma partsAux_pos (rs : List ℕ) (hrs : ∀ r ∈ rs, 1 ≤ r) :
    ∀ p : ℕ, 1 ≤ p → ∀ x ∈ partsAux p rs, 1 ≤ x := by
  induction rs with
  | nil => simp [partsAux]
  | cons r rs ih =>
    intro p hp x hx
    have hr : 1 ≤ r := hrs r (by simp)
    have ih := ih (fun y hy => hrs y (by simp [hy]))
    simp only [partsAux, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact ih (p + r - 1) (by omega) x hx

lemma parts_pos (ρ : List ℕ) (hρ : ∀ r ∈ ρ, 1 ≤ r) : ∀ x ∈ parts ρ, 1 ≤ x := by
  cases ρ with
  | nil => simp [parts]
  | cons r rs =>
    intro x hx
    simp only [parts, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hρ x (by simp)
    · exact partsAux_pos rs (fun y hy => hρ y (by simp [hy])) r (hρ r (by simp)) x hx

lemma parts_one_cons (ρ : List ℕ) : parts (1 :: ρ) = 1 :: parts ρ := by
  cases ρ with
  | nil => simp [parts, partsAux]
  | cons r rs =>
    have e : 1 + r - 1 = r := by omega
    simp [parts, partsAux, e]

/-- The parts list of `k`. -/
def P (k : ℕ) : List ℕ := parts (runs (Nat.bits k))

/-- The multiset of parts of `k`. -/
def M (k : ℕ) : Multiset ℕ := (P k : Multiset ℕ)

lemma a_eq (k : ℕ) : a k = (M k).sum := by
  simp [a, M, P]

lemma bits_of_ne {q : ℕ} (hq : q ≠ 0) : Nat.bits q = decide (q % 2 = 1) :: Nat.bits (q / 2) := by
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · have e : q = 2 * (q / 2) := by omega
    have hq2 : q / 2 ≠ 0 := by omega
    conv_lhs => rw [e]
    rw [Nat.bit0_bits _ hq2]
    simp [h]
  · have e : q = 2 * (q / 2) + 1 := by omega
    conv_lhs => rw [e]
    rw [Nat.bit1_bits]
    simp [h]

lemma P_cons (b : Bool) {q : ℕ} (hq : q ≠ 0) :
    parts (runs (b :: Nat.bits q)) =
      if decide (q % 2 = 1) = b then (P q).map (· + 1) else 1 :: P q := by
  unfold P
  rw [bits_of_ne hq]
  set c := decide (q % 2 = 1)
  set l := Nat.bits (q / 2)
  by_cases h : c = b
  · rw [if_pos h, ← h]
    obtain ⟨h0, t, h1, h2⟩ := runsAux_succ l c 1
    have hpos := runsAux_pos l c 1 le_rfl
    rw [h1] at hpos
    have hr : runs (c :: c :: l) = (h0 + 1) :: t := by
      simp only [runs, runsAux, if_true]
      exact h2
    have hr' : runs (c :: l) = h0 :: t := by simp only [runs]; exact h1
    rw [hr, hr']
    simp only [parts, List.map_cons]
    rw [partsAux_succ t h0 (hpos h0 (by simp)) (fun x hx => hpos x (by simp [hx]))]
  · rw [if_neg h]
    have hr : runs (b :: c :: l) = 1 :: runs (c :: l) := by
      simp only [runs, runsAux]
      rw [if_neg h]
    rw [hr, parts_one_cons]

lemma M_zero : M 0 = 0 := by simp [M, P, parts, runs]

lemma M_one : M 1 = {1} := by
  have h : Nat.bits 1 = [true] := by simp
  simp [M, P, h, runs, runsAux, parts, partsAux]

lemma M_even {q : ℕ} (hq : q ≠ 0) :
    M (2 * q) = if q % 2 = 0 then (M q).map (· + 1) else 1 ::ₘ M q := by
  unfold M
  rw [show P (2 * q) = parts (runs (false :: Nat.bits q)) by
    simp only [P]; rw [Nat.bit0_bits _ hq]]
  rw [P_cons false hq]
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h]

lemma M_odd (q : ℕ) :
    M (2 * q + 1) = if q ≠ 0 ∧ q % 2 = 1 then (M q).map (· + 1) else 1 ::ₘ M q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [M_one, M_zero]
  · unfold M
    rw [show P (2 * q + 1) = parts (runs (true :: Nat.bits q)) by
      simp only [P]; rw [Nat.bit1_bits]]
    rw [P_cons true (by omega)]
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · simp [h]
    · simp [h, show q ≠ 0 by omega]

lemma M_cases {k : ℕ} (hk : k ≠ 0) :
    (M k = (M (k / 2)).map (· + 1) ∧ k / 2 ≠ 0 ∧ k % 2 = (k / 2) % 2) ∨
    (M k = 1 ::ₘ M (k / 2) ∧ (k / 2 = 0 ∨ k % 2 ≠ (k / 2) % 2)) := by
  rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
  · have e : k = 2 * (k / 2) := by omega
    have hq : k / 2 ≠ 0 := by omega
    have hM := M_even hq
    rw [← e] at hM
    rcases Nat.mod_two_eq_zero_or_one (k / 2) with hq2 | hq2
    · left; rw [if_pos hq2] at hM; exact ⟨hM, hq, by omega⟩
    · right; rw [if_neg (by omega)] at hM; exact ⟨hM, Or.inr (by omega)⟩
  · have e : k = 2 * (k / 2) + 1 := by omega
    have hM := M_odd (k / 2)
    rw [← e] at hM
    by_cases hc : k / 2 ≠ 0 ∧ (k / 2) % 2 = 1
    · left; rw [if_pos hc] at hM; exact ⟨hM, hc.1, by omega⟩
    · right; rw [if_neg hc] at hM
      refine ⟨hM, ?_⟩
      by_cases h0 : k / 2 = 0
      · exact Or.inl h0
      · exact Or.inr (by omega)

lemma M_pos (k : ℕ) : ∀ x ∈ M k, 1 ≤ x := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [M_zero]
    · have hlt : k / 2 < k := Nat.div_lt_self hk (by norm_num)
      rcases M_cases (by omega : k ≠ 0) with ⟨hM, -, -⟩ | ⟨hM, -⟩
      · intro x hx
        rw [hM, Multiset.mem_map] at hx
        obtain ⟨y, -, rfl⟩ := hx
        omega
      · intro x hx
        rw [hM, Multiset.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_rfl
        · exact ih _ hlt x hx

lemma M_eq_zero {k : ℕ} (h : M k = 0) : k = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_contra hk
    have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by norm_num)
    rcases M_cases hk with ⟨hM, hq, -⟩ | ⟨hM, -⟩
    · rw [hM, Multiset.map_eq_zero] at h
      exact hq (ih _ hlt h)
    · rw [hM] at h
      exact Multiset.cons_ne_zero h

lemma one_not_mem_map (S : Multiset ℕ) (hS : ∀ x ∈ S, 1 ≤ x) : 1 ∉ S.map (· + 1) := by
  intro h
  rw [Multiset.mem_map] at h
  obtain ⟨y, hy, hy1⟩ := h
  have := hS y hy
  omega

lemma M_inj : ∀ k₁ k₂ : ℕ, M k₁ = M k₂ → k₁ = k₂ := by
  intro k₁
  induction k₁ using Nat.strong_induction_on with
  | _ k₁ ih =>
    intro k₂ h
    rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
    · rw [M_zero] at h; exact (M_eq_zero h.symm).symm
    rcases Nat.eq_zero_or_pos k₂ with rfl | hk₂
    · rw [M_zero] at h; exact M_eq_zero h
    have hlt : k₁ / 2 < k₁ := Nat.div_lt_self hk₁ (by norm_num)
    have d₁ := Nat.div_add_mod k₁ 2
    have d₂ := Nat.div_add_mod k₂ 2
    rcases M_cases (by omega : k₁ ≠ 0) with ⟨h₁, hq₁, he₁⟩ | ⟨h₁, hc₁⟩ <;>
      rcases M_cases (by omega : k₂ ≠ 0) with ⟨h₂, hq₂, he₂⟩ | ⟨h₂, hc₂⟩
    · have hm : M (k₁ / 2) = M (k₂ / 2) := by
        rw [h₁, h₂] at h
        exact Multiset.map_injective (add_left_injective 1) h
      have hq := ih _ hlt _ hm
      omega
    · exfalso
      have h1 : 1 ∈ M k₂ := by rw [h₂]; exact Multiset.mem_cons_self _ _
      rw [← h, h₁] at h1
      exact one_not_mem_map _ (M_pos _) h1
    · exfalso
      have h1 : 1 ∈ M k₁ := by rw [h₁]; exact Multiset.mem_cons_self _ _
      rw [h, h₂] at h1
      exact one_not_mem_map _ (M_pos _) h1
    · have hm : M (k₁ / 2) = M (k₂ / 2) := by
        rw [h₁, h₂] at h
        exact (Multiset.cons_inj_right 1).mp h
      have hq := ih _ hlt _ hm
      rcases hc₁ with hc₁ | hc₁ <;> rcases hc₂ with hc₂ | hc₂ <;> omega

lemma map_sub_add (S : Multiset ℕ) (hS : ∀ x ∈ S, 1 ≤ x) :
    (S.map (· - 1)).map (· + 1) = S := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id S]
  apply Multiset.map_congr rfl
  intro x hx
  have := hS x hx
  simp only [Function.comp, id]
  omega

lemma sum_map_sub_add (S : Multiset ℕ) (hS : ∀ x ∈ S, 1 ≤ x) :
    (S.map (· - 1)).sum + Multiset.card S = S.sum := by
  have h := congrArg Multiset.sum (map_sub_add S hS)
  rw [Multiset.sum_map_add] at h
  simp only [Multiset.map_id'] at h
  rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one, Multiset.card_map] at h
  exact h

lemma M_surj : ∀ S : Multiset ℕ, (∀ x ∈ S, 1 ≤ x) → ∃ k, M k = S := by
  intro S
  induction h : S.sum using Nat.strong_induction_on generalizing S with
  | _ s ih =>
    intro hS
    by_cases h0 : S = 0
    · exact ⟨0, by rw [h0, M_zero]⟩
    by_cases h1 : 1 ∈ S
    · set S' := S.erase 1
      have hS' : ∀ x ∈ S', 1 ≤ x := fun x hx => hS x (Multiset.mem_of_mem_erase hx)
      have hsum : S'.sum + 1 = S.sum := by
        have := Multiset.sum_erase h1
        simp only [S'] at this ⊢
        omega
      obtain ⟨q, hq⟩ := ih S'.sum (by omega) S' rfl hS'
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · refine ⟨1, ?_⟩
        rw [M_zero] at hq
        rw [M_one, ← Multiset.cons_erase h1, show S.erase 1 = 0 from hq.symm]
        rfl
      · rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
        · refine ⟨2 * q + 1, ?_⟩
          rw [M_odd, if_neg (by omega), hq, Multiset.cons_erase h1]
        · refine ⟨2 * q, ?_⟩
          rw [M_even (by omega), if_neg (by omega), hq, Multiset.cons_erase h1]
    · have hS2 : ∀ x ∈ S, 2 ≤ x := by
        intro x hx
        have := hS x hx
        have hne : x ≠ 1 := fun e => h1 (e ▸ hx)
        omega
      set S' := S.map (· - 1)
      have hS' : ∀ x ∈ S', 1 ≤ x := by
        intro x hx
        rw [Multiset.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have := hS2 y hy
        omega
      have hcard : 0 < Multiset.card S := Multiset.card_pos.mpr h0
      have hsum : S'.sum + Multiset.card S = S.sum := sum_map_sub_add S hS
      obtain ⟨q, hq⟩ := ih S'.sum (by omega) S' rfl hS'
      have hqne : q ≠ 0 := by
        intro hq0
        rw [hq0, M_zero] at hq
        have : S' ≠ 0 := by simp [S', h0]
        exact this hq.symm
      rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
      · refine ⟨2 * q, ?_⟩
        rw [M_even hqne, if_pos hq2, hq, map_sub_add S hS]
      · refine ⟨2 * q + 1, ?_⟩
        rw [M_odd, if_pos ⟨hqne, hq2⟩, hq, map_sub_add S hS]

lemma M_pow (n : ℕ) : M (2 ^ n - 1) = if n = 0 then 0 else {n} := by
  induction n with
  | zero => simp [M_zero]
  | succ n ih =>
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hp1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have e : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by omega
    rw [e, M_odd]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [M_zero]
    · have hodd : (2 ^ n - 1) % 2 = 1 := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
      have hne : 2 ^ n - 1 ≠ 0 := by
        have : 2 ≤ 2 ^ n := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        omega
      rw [if_pos ⟨hne, hodd⟩, ih, if_neg (by omega)]
      simp

lemma lt_two_pow (k : ℕ) : k + 1 ≤ 2 ^ a k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [a_eq, M_zero]
    · have hlt : k / 2 < k := Nat.div_lt_self hk (by norm_num)
      have hih := ih _ hlt
      have hd := Nat.div_add_mod k 2
      have hmod := Nat.mod_lt k (show 0 < 2 by norm_num)
      have hstep : a (k / 2) + 1 ≤ a k := by
        rw [a_eq, a_eq]
        rcases M_cases (by omega : k ≠ 0) with ⟨hM, hq, -⟩ | ⟨hM, -⟩
        · rw [hM, Multiset.sum_map_add]
          simp only [Multiset.map_id']
          rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
          have : M (k / 2) ≠ 0 := fun h => hq (M_eq_zero h)
          have := Multiset.card_pos.mpr this
          omega
        · rw [hM, Multiset.sum_cons]
          omega
      calc k + 1 ≤ 2 * (k / 2 + 1) := by omega
        _ ≤ 2 * 2 ^ a (k / 2) := by omega
        _ = 2 ^ (a (k / 2) + 1) := by ring
        _ ≤ 2 ^ a k := Nat.pow_le_pow_right (by norm_num) hstep

noncomputable def toPartition (n : ℕ) : {k : ℕ // a k = n} → Nat.Partition n := fun k =>
  ⟨M k.1, fun {i} hi => M_pos k.1 i hi, by rw [← a_eq]; exact k.2⟩

lemma toPartition_bijective (n : ℕ) : Function.Bijective (toPartition n) := by
  constructor
  · intro k₁ k₂ h
    have hM : M k₁.1 = M k₂.1 := congrArg Nat.Partition.parts h
    exact Subtype.ext (M_inj _ _ hM)
  · intro p
    obtain ⟨k, hk⟩ := M_surj p.parts (fun x hx => p.parts_pos hx)
    have hak : a k = n := by rw [a_eq, hk, p.parts_sum]
    refine ⟨⟨k, hak⟩, ?_⟩
    exact Nat.Partition.ext hk

lemma part_card (n : ℕ) : Set.ncard {k : ℕ | a k = n} = Fintype.card (Nat.Partition n) := by
  have e := Equiv.ofBijective _ (toPartition_bijective n)
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

lemma last_occ (n : ℕ) : IsGreatest {k : ℕ | a k = n} (2 ^ n - 1) := by
  refine ⟨?_, ?_⟩
  · change a (2 ^ n - 1) = n
    rw [a_eq, M_pow]
    split_ifs with h
    · simp [h]
    · simp
  · intro k hk
    change a k = n at hk
    have := lt_two_pow k
    rw [hk] at this
    omega

/-! Section 2: Top-down `score` equivalence with `a`. -/

def score : ℕ → ℕ → Bool → ℕ → ℕ
  | 0, r, _, _ => r
  | m + 1, r, b, x =>
    if x < 2 ^ m then
      if b then score m (r + 1) false x else r + score m r false x
    else
      if b then r + score m r true (x - 2 ^ m) else score m (r + 1) true (x - 2 ^ m)

def finalRuns : ℕ → ℕ → Bool → ℕ → ℕ
  | 0, r, _, _ => r
  | m + 1, r, b, x =>
    if x < 2 ^ m then
      if b then finalRuns m (r + 1) false x else finalRuns m r false x
    else
      if b then finalRuns m r true (x - 2 ^ m) else finalRuns m (r + 1) true (x - 2 ^ m)

def finalBit : ℕ → Bool → ℕ → Bool
  | 0, b, _ => b
  | m + 1, _, x =>
    if x < 2 ^ m then finalBit m false x else finalBit m true (x - 2 ^ m)

def b2n (e : Bool) : ℕ := if e then 1 else 0

lemma score_append (m : ℕ) : ∀ (r : ℕ) (b e : Bool) (x : ℕ), x < 2 ^ m →
    score (m + 1) r b (2 * x + b2n e) =
      (if e = finalBit m b x then score m r b x + finalRuns m r b x else score m r b x + 1) ∧
    finalRuns (m + 1) r b (2 * x + b2n e) =
      (if e = finalBit m b x then finalRuns m r b x else finalRuns m r b x + 1) ∧
    finalBit (m + 1) b (2 * x + b2n e) = e := by
  induction m with
  | zero =>
    intro r b e x hx
    have hx0 : x = 0 := by omega
    subst hx0
    cases b <;> cases e <;> simp [score, finalRuns, finalBit, b2n]
  | succ m ih =>
    intro r b e x hx
    have he : b2n e ≤ 1 := by cases e <;> simp [b2n]
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    by_cases hlt : x < 2 ^ m
    · have hlt2 : 2 * x + b2n e < 2 ^ (m + 1) := by omega
      cases b
      · obtain ⟨h1, h2, h3⟩ := ih r false e x hlt
        refine ⟨?_, ?_, ?_⟩
        · rw [show score (m + 1 + 1) r false (2 * x + b2n e) =
              r + score (m + 1) r false (2 * x + b2n e) by rw [score, if_pos hlt2]; rfl]
          rw [show score (m + 1) r false x = r + score m r false x by rw [score, if_pos hlt]; rfl]
          rw [show finalRuns (m + 1) r false x = finalRuns m r false x by
              rw [finalRuns, if_pos hlt]; rfl]
          rw [show finalBit (m + 1) false x = finalBit m false x by rw [finalBit, if_pos hlt]]
          rw [h1]; split_ifs <;> omega
        · rw [show finalRuns (m + 1 + 1) r false (2 * x + b2n e) =
              finalRuns (m + 1) r false (2 * x + b2n e) by rw [finalRuns, if_pos hlt2]; rfl]
          rw [show finalRuns (m + 1) r false x = finalRuns m r false x by
              rw [finalRuns, if_pos hlt]; rfl]
          rw [show finalBit (m + 1) false x = finalBit m false x by rw [finalBit, if_pos hlt]]
          exact h2
        · rw [show finalBit (m + 1 + 1) false (2 * x + b2n e) =
              finalBit (m + 1) false (2 * x + b2n e) by rw [finalBit, if_pos hlt2]]
          exact h3
      · obtain ⟨h1, h2, h3⟩ := ih (r + 1) false e x hlt
        simp only [score, finalRuns, finalBit, hlt, hlt2, if_true]
        exact ⟨h1, h2, h3⟩
    · have hge2 : ¬ 2 * x + b2n e < 2 ^ (m + 1) := by omega
      have hsub : 2 * x + b2n e - 2 ^ (m + 1) = 2 * (x - 2 ^ m) + b2n e := by omega
      have hx' : x - 2 ^ m < 2 ^ m := by omega
      cases b
      · obtain ⟨h1, h2, h3⟩ := ih (r + 1) true e (x - 2 ^ m) hx'
        simp only [score, finalRuns, finalBit, hlt, hge2, hsub, if_false, Bool.false_eq_true]
        exact ⟨h1, h2, h3⟩
      · obtain ⟨h1, h2, h3⟩ := ih r true e (x - 2 ^ m) hx'
        refine ⟨?_, ?_, ?_⟩
        · rw [show score (m + 1 + 1) r true (2 * x + b2n e) =
              r + score (m + 1) r true (2 * (x - 2 ^ m) + b2n e) by
              rw [score, if_neg hge2, hsub]; rfl]
          rw [show score (m + 1) r true x = r + score m r true (x - 2 ^ m) by
              rw [score, if_neg hlt]; rfl]
          rw [show finalRuns (m + 1) r true x = finalRuns m r true (x - 2 ^ m) by
              rw [finalRuns, if_neg hlt]; rfl]
          rw [show finalBit (m + 1) true x = finalBit m true (x - 2 ^ m) by
              rw [finalBit, if_neg hlt]]
          rw [h1]; split_ifs <;> omega
        · rw [show finalRuns (m + 1 + 1) r true (2 * x + b2n e) =
              finalRuns (m + 1) r true (2 * (x - 2 ^ m) + b2n e) by
              rw [finalRuns, if_neg hge2, hsub]; rfl]
          rw [show finalRuns (m + 1) r true x = finalRuns m r true (x - 2 ^ m) by
              rw [finalRuns, if_neg hlt]; rfl]
          rw [show finalBit (m + 1) true x = finalBit m true (x - 2 ^ m) by
              rw [finalBit, if_neg hlt]]
          exact h2
        · rw [show finalBit (m + 1 + 1) true (2 * x + b2n e) =
              finalBit (m + 1) true (2 * (x - 2 ^ m) + b2n e) by
              rw [finalBit, if_neg hge2, hsub]]
          exact h3

lemma a_and_runs_eq_score (q : ℕ) (hq : q ≠ 0) :
    a q = score q.log2 1 true (q - 2 ^ q.log2) ∧
    Multiset.card (M q) = finalRuns q.log2 1 true (q - 2 ^ q.log2) ∧
    decide (q % 2 = 1) = finalBit q.log2 true (q - 2 ^ q.log2) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    by_cases h1 : q = 1
    · subst h1
      have hlog : (1 : ℕ).log2 = 0 := by decide
      simp [a_eq, M_one, score, finalRuns, finalBit, hlog]
    · have hq2 : 2 ≤ q := by omega
      set p := q / 2
      have hp_pos : 0 < p := by omega
      have hp_lt : p < q := Nat.div_lt_self (by omega) (by norm_num)
      have hp_ne : p ≠ 0 := by omega
      obtain ⟨ha_p, hcard_p, hbit_p⟩ := ih p hp_lt hp_ne
      set e := decide (q % 2 = 1)
      have hq_eq : q = 2 * p + b2n e := by
        rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [e, b2n, h] <;> omega
      have hplog : 2 ^ p.log2 ≤ p ∧ p < 2 ^ (p.log2 + 1) :=
        (Nat.log2_eq_iff hp_ne).mp rfl
      have hqlog : q.log2 = p.log2 + 1 := by
        rw [Nat.log2_eq_iff hq]
        have hp1 : 2 ^ (p.log2 + 1) = 2 * 2 ^ p.log2 := by ring
        have hp2 : 2 ^ (p.log2 + 1 + 1) = 2 * 2 ^ (p.log2 + 1) := by ring
        have he : b2n e ≤ 1 := by cases e <;> simp [b2n]
        omega
      set y := p - 2 ^ p.log2
      have hy : y < 2 ^ p.log2 := by
        have : 2 ^ (p.log2 + 1) = 2 * 2 ^ p.log2 := by ring
        omega
      have hqsub : q - 2 ^ q.log2 = 2 * y + b2n e := by
        rw [hqlog]
        have : 2 ^ (p.log2 + 1) = 2 * 2 ^ p.log2 := by ring
        omega
      obtain ⟨hs_app, hr_app, hb_app⟩ := score_append p.log2 1 true e y hy
      rw [hqsub, hqlog, hs_app, hr_app, hb_app, ← ha_p, ← hcard_p, ← hbit_p]
      refine ⟨?_, ?_, rfl⟩
      · rcases M_cases hq with ⟨hM, -, heq⟩ | ⟨hM, hc⟩
        · have he_eq : e = decide (p % 2 = 1) := by
            simp only [e, p, heq]
          rw [if_pos he_eq, a_eq, hM, Multiset.sum_map_add]
          simp only [Multiset.map_id']
          rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one, ← a_eq]
        · have he_ne : e ≠ decide (p % 2 = 1) := by
            rcases hc with h0 | hne
            · exact absurd h0 hp_ne
            · intro h; simp only [e, p, decide_eq_decide] at h; omega
          rw [if_neg he_ne, a_eq, hM, Multiset.sum_cons, ← a_eq, add_comm]
      · rcases M_cases hq with ⟨hM, -, heq⟩ | ⟨hM, hc⟩
        · have he_eq : e = decide (p % 2 = 1) := by
            simp only [e, p, heq]
          rw [if_pos he_eq, hM, Multiset.card_map]
        · have he_ne : e ≠ decide (p % 2 = 1) := by
            rcases hc with h0 | hne
            · exact absurd h0 hp_ne
            · intro h; simp only [e, p, decide_eq_decide] at h; omega
          rw [if_neg he_ne, hM, Multiset.card_cons]

lemma a_eq_score {x : ℕ} (hx : x ≠ 0) : a x = score x.log2 1 true (x - 2 ^ x.log2) :=
  (a_and_runs_eq_score x hx).1

lemma a_zero : a 0 = 0 := by simp [a_eq, M_zero]

lemma a_pow {m y : ℕ} (hy : y < 2 ^ m) : a (2 ^ m + y) = score m 1 true y := by
  have hne : 2 ^ m + y ≠ 0 := by positivity
  have hlog : (2 ^ m + y).log2 = m := by
    rw [Nat.log2_eq_iff hne]
    constructor
    · omega
    · rw [pow_succ]; omega
  rw [a_eq_score hne, hlog, Nat.add_sub_cancel_left]

/-! Section 3: Properties of `maxVal`, `score`, `alt`, and `prefixBits`. -/

lemma maxVal_succ (L : ℕ) : maxVal (L + 1) = maxVal L + (L + 2) / 2 := by
  unfold maxVal
  have h : (L + 1 + 2) / 2 = (L + 1) / 2 + 1 := by omega
  have h2 : (L + 1 + 1) / 2 = (L + 2) / 2 := by omega
  rw [h, h2]; ring

lemma maxVal_0 (q : ℕ) : maxVal (4 * q) = 4 * (q * q) + 2 * q := by
  unfold maxVal
  have h : (4 * q + 1) / 2 = 2 * q := by omega
  have h2 : (4 * q + 2) / 2 = 2 * q + 1 := by omega
  rw [h, h2]; ring

lemma maxVal_1 (q : ℕ) : maxVal (4 * q + 1) = 4 * (q * q) + 4 * q + 1 := by
  rw [maxVal_succ, maxVal_0]; omega

lemma maxVal_2 (q : ℕ) : maxVal (4 * q + 2) = 4 * (q * q) + 6 * q + 2 := by
  rw [maxVal_succ (4 * q + 1), maxVal_1]; omega

lemma maxVal_3 (q : ℕ) : maxVal (4 * q + 3) = 4 * (q * q) + 8 * q + 4 := by
  rw [maxVal_succ (4 * q + 2), maxVal_2]; omega

lemma maxVal_4q_sub1 {q : ℕ} (hq : 1 ≤ q) : maxVal (4 * q - 1) = 4 * (q * q) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have e : 4 * (v + 1) - 1 = 4 * v + 3 := by omega
  rw [e, maxVal_3]; ring

lemma four_maxVal_le (L : ℕ) : 4 * maxVal L ≤ (L + 1) ^ 2 := by
  unfold maxVal
  rcases Nat.even_or_odd' L with ⟨u, rfl | rfl⟩
  · have h : (2 * u + 1) / 2 = u := by omega
    have h2 : (2 * u + 2) / 2 = u + 1 := by omega
    rw [h, h2]; nlinarith
  · have h : (2 * u + 1 + 1) / 2 = u + 1 := by omega
    have h2 : (2 * u + 1 + 2) / 2 = u + 1 := by omega
    rw [h, h2]; nlinarith

lemma le_four_maxVal (L : ℕ) : (L + 1) ^ 2 ≤ 4 * maxVal L + 1 := by
  unfold maxVal
  rcases Nat.even_or_odd' L with ⟨u, rfl | rfl⟩
  · have h : (2 * u + 1) / 2 = u := by omega
    have h2 : (2 * u + 2) / 2 = u + 1 := by omega
    rw [h, h2]; nlinarith
  · have h : (2 * u + 1 + 1) / 2 = u + 1 := by omega
    have h2 : (2 * u + 1 + 2) / 2 = u + 1 := by omega
    rw [h, h2]; nlinarith

lemma maxVal_mono : Monotone maxVal :=
  monotone_nat_of_le_succ (fun L => by rw [maxVal_succ]; omega)

lemma sqrt_maxVal (n : ℕ) :
    1 ≤ Nat.sqrt (4 * n + 1) ∧
    maxVal (Nat.sqrt (4 * n + 1) - 1) < n + 1 ∧
    n + 1 ≤ maxVal (Nat.sqrt (4 * n + 1)) := by
  set L := Nat.sqrt (4 * n + 1)
  have h1 : L * L ≤ 4 * n + 1 := Nat.sqrt_le (4 * n + 1)
  have h2 : 4 * n + 1 < (L + 1) * (L + 1) := Nat.lt_succ_sqrt (4 * n + 1)
  have hL : 1 ≤ L := by
    by_contra hc
    have : L = 0 := by omega
    rw [this] at h2; omega
  have h3 := four_maxVal_le (L - 1)
  have h4 := le_four_maxVal L
  have e1 : (L - 1 + 1) ^ 2 = L * L := by
    have : L - 1 + 1 = L := by omega
    rw [this, pow_two]
  have e2 : (L + 1) ^ 2 = (L + 1) * (L + 1) := pow_two (L + 1)
  rw [e1] at h3
  rw [e2] at h4
  exact ⟨hL, by omega, by omega⟩

lemma sqrt_eq_of_maxVal {n L : ℕ} (hL : 1 ≤ L) (h1 : maxVal (L - 1) < n + 1)
    (h2 : n + 1 ≤ maxVal L) : Nat.sqrt (4 * n + 1) = L := by
  symm
  rw [Nat.eq_sqrt']
  have h3 := le_four_maxVal (L - 1)
  have h4 := four_maxVal_le L
  have e1 : (L - 1 + 1) ^ 2 = L ^ 2 := by
    have : L - 1 + 1 = L := by omega
    rw [this]
  rw [e1] at h3
  constructor <;> nlinarith

lemma score_f0 {m r x : ℕ} (h : x < 2 ^ m) :
    score (m + 1) r false x = r + score m r false x := by simp [score, h]

lemma score_f1 {m r x : ℕ} (h : ¬ x < 2 ^ m) :
    score (m + 1) r false x = score m (r + 1) true (x - 2 ^ m) := by
  rw [score, if_neg h]; simp

lemma score_t0 {m r x : ℕ} (h : x < 2 ^ m) :
    score (m + 1) r true x = score m (r + 1) false x := by simp [score, h]

lemma score_t1 {m r x : ℕ} (h : ¬ x < 2 ^ m) :
    score (m + 1) r true x = r + score m r true (x - 2 ^ m) := by
  rw [score, if_neg h]; simp

lemma score_bound (m : ℕ) : ∀ (r : ℕ) (b : Bool) (x : ℕ),
    ∃ s k, r ≤ s ∧ s + k = m + r ∧ score m r b x ≤ s * (k + 1) := by
  induction m with
  | zero => intro r b x; exact ⟨r, 0, le_refl _, by omega, by simp [score]⟩
  | succ m ih =>
    intro r b x
    have ex : ∀ y, ∃ s k, r ≤ s ∧ s + k = m + 1 + r ∧ r + score m r b y ≤ s * (k + 1) := by
      intro y
      obtain ⟨s, k, h1, h2, h3⟩ := ih r b y
      exact ⟨s, k + 1, h1, by omega, by nlinarith⟩
    have nw : ∀ c y, ∃ s k, r ≤ s ∧ s + k = m + 1 + r ∧ score m (r + 1) c y ≤ s * (k + 1) := by
      intro c y
      obtain ⟨s, k, h1, h2, h3⟩ := ih (r + 1) c y
      exact ⟨s, k, by omega, by omega, h3⟩
    unfold score
    cases b <;> by_cases h : x < 2 ^ m <;> simp only [h, if_true, if_false, Bool.false_eq_true] <;>
      first | exact ex _ | exact nw _ _

lemma prod_le_maxVal (s k : ℕ) : s * (k + 1) ≤ maxVal (s + k) := by
  have h := le_four_maxVal (s + k)
  by_contra hc
  push Not at hc
  have : 4 * maxVal (s + k) + 4 ≤ 4 * (s * (k + 1)) := by omega
  have h3 : (4 * (s * (k + 1)) : ℤ) ≤ ((s : ℤ) + k + 1) ^ 2 := by
    nlinarith [sq_nonneg ((s : ℤ) - k - 1)]
  have h4 : 4 * (s * (k + 1)) ≤ (s + k + 1) ^ 2 := by exact_mod_cast h3
  omega

lemma score_le (m r : ℕ) (b : Bool) (x : ℕ) : score m r b x ≤ maxVal (m + r) := by
  obtain ⟨s, k, _, h2, h3⟩ := score_bound m r b x
  exact h3.trans (h2 ▸ prod_le_maxVal s k)

lemma a_le {L x : ℕ} (hx : x < 2 ^ L) : a x ≤ maxVal L := by
  by_cases h0 : x = 0
  · simp [a_zero, h0]
  · have : x.log2 < L := (Nat.log2_lt h0).2 hx
    rw [a_eq_score h0]
    exact (score_le _ _ _ _).trans (maxVal_mono (by omega))

lemma score_gap (m : ℕ) : ∀ (r : ℕ) (b : Bool) (x : ℕ), m + 2 ≤ r →
    score m r b x = r * (m + 1) ∨ score m r b x + 2 ≤ r * (m + 1) := by
  induction m with
  | zero => intro r b x _; left; simp [score]
  | succ m ih =>
    intro r b x hr
    have ex : ∀ y, r + score m r b y = r * (m + 1 + 1) ∨
        r + score m r b y + 2 ≤ r * (m + 1 + 1) := by
      intro y
      rcases ih r b y (by omega) with h | h
      · left; rw [h]; ring
      · right; nlinarith
    have nw : ∀ c y, score m (r + 1) c y = r * (m + 1 + 1) ∨
        score m (r + 1) c y + 2 ≤ r * (m + 1 + 1) := by
      intro c y
      right
      have : score m (r + 1) c y ≤ (r + 1) * (m + 1) := by
        rcases ih (r + 1) c y (by omega) with h | h <;> omega
      nlinarith
    unfold score
    cases b <;> by_cases h : x < 2 ^ m <;> simp only [h, if_true, if_false, Bool.false_eq_true] <;>
      first | exact ex _ | exact nw _ _

lemma score_le_mul (m : ℕ) : ∀ (r : ℕ) (b : Bool) (x : ℕ), m + 1 ≤ r →
    score m r b x ≤ r * (m + 1) := by
  induction m with
  | zero => intro r b x _; simp [score]
  | succ m ih =>
    intro r b x hr
    unfold score
    cases b <;> by_cases h : x < 2 ^ m <;> simp only [h, if_true, if_false, Bool.false_eq_true]
    · have := ih r false x (by omega); nlinarith
    · have := ih (r + 1) true (x - 2 ^ m) (by omega); nlinarith
    · have := ih (r + 1) false x (by omega); nlinarith
    · have := ih r true (x - 2 ^ m) (by omega); nlinarith

lemma score_eq_mul_true (m : ℕ) : ∀ (r x : ℕ), x < 2 ^ m → m + 1 ≤ r →
    score m r true x = r * (m + 1) → x = 2 ^ m - 1 := by
  induction m with
  | zero => intro r x hx _ _; omega
  | succ m ih =>
    intro r x hx hr hs
    have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    by_cases hlt : x < 2 ^ m
    · rw [score_t0 hlt] at hs
      have := score_le_mul m (r + 1) false x (by omega)
      nlinarith
    · rw [score_t1 hlt] at hs
      have hs' : score m r true (x - 2 ^ m) = r * (m + 1) := by nlinarith
      have hsub := ih r (x - 2 ^ m) (by omega) (by omega) hs'
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega

lemma alt_lt (k : ℕ) : alt k < 2 ^ (2 * k) := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    have hp : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by ring
    simp only [alt]; omega

lemma alt_succ_eq (k : ℕ) : alt (k + 1) = 2 ^ (2 * k + 1) + alt k := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    have hp : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
    simp only [alt] at ih ⊢
    omega

lemma alt_ge {k : ℕ} (hk : 1 ≤ k) : 2 ^ (2 * k - 1) ≤ alt k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [alt_succ_eq]
  have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  rw [this]; omega

lemma prefixBits_lt {q k : ℕ} (hk : k ≤ q) : prefixBits q k < 2 ^ (2 * q + 1) := by
  unfold prefixBits
  have h1 := alt_lt k
  have h2 := alt_lt (q - k)
  have h3 : 2 ^ (2 * (q - k)) ≤ 2 ^ (2 * (q - k) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : (alt k + 1) * 2 ^ (2 * (q - k) + 1) ≤ 2 ^ (2 * k) * 2 ^ (2 * (q - k) + 1) :=
    Nat.mul_le_mul_right _ h1
  rw [← pow_add] at h4
  have h5 : 2 * k + (2 * (q - k) + 1) = 2 * q + 1 := by omega
  rw [h5] at h4
  nlinarith

lemma prefixBits_ge {q k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ q) : 2 ^ (2 * q) ≤ prefixBits q k := by
  unfold prefixBits
  have h1 := alt_ge hk1
  have h2 : 2 ^ (2 * k - 1) * 2 ^ (2 * (q - k) + 1) ≤ alt k * 2 ^ (2 * (q - k) + 1) :=
    Nat.mul_le_mul_right _ h1
  rw [← pow_add] at h2
  have h3 : 2 * k - 1 + (2 * (q - k) + 1) = 2 * q := by omega
  rw [h3] at h2
  omega

lemma prefixBits_step {q k : ℕ} (hk : k + 1 ≤ q) : prefixBits q k < prefixBits q (k + 1) := by
  unfold prefixBits
  set u := q - (k + 1)
  have hu : q - k = u + 1 := by omega
  rw [hu]
  have h1 := alt_lt (u + 1)
  have e1 : 2 * (u + 1) + 1 = 2 * u + 3 := by omega
  have e2 : 2 ^ (2 * u + 3) = 4 * 2 ^ (2 * u + 1) := by ring
  have e3 : 2 ^ (2 * (u + 1)) = 2 * 2 ^ (2 * u + 1) := by ring
  rw [e1, e2]
  rw [e3] at h1
  simp only [alt] at h1 ⊢
  nlinarith

lemma prefixBits_strictMono {q k1 k2 : ℕ} (h1 : k1 < k2) (h2 : k2 ≤ q) :
    prefixBits q k1 < prefixBits q k2 := by
  induction k2 with
  | zero => omega
  | succ k2 ih =>
    by_cases h : k1 = k2
    · subst h; exact prefixBits_step h2
    · exact lt_trans (ih (by omega) (by omega)) (prefixBits_step h2)

lemma prefixBits_self (q : ℕ) : prefixBits q q = 2 * alt q := by
  simp [prefixBits, alt]; ring

/-! Section 4: Evaluating `a` on `firstOcc n` and proving bit-length bounds. -/

lemma score_zero (m r : ℕ) : score m r false 0 = r * (m + 1) := by
  induction m with
  | zero => simp [score]
  | succ m ih =>
    have hpos : 0 < 2 ^ m := by positivity
    rw [score_f0 hpos, ih]; ring

lemma score_ones_true (m r : ℕ) : score m r true (2 ^ m - 1) = r * (m + 1) := by
  induction m with
  | zero => simp [score]
  | succ m ih =>
    have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hge : ¬ 2 ^ (m + 1) - 1 < 2 ^ m := by omega
    have hsub : 2 ^ (m + 1) - 1 - 2 ^ m = 2 ^ m - 1 := by omega
    rw [score_t1 hge, hsub, ih]; ring

lemma score_ones_false (m r : ℕ) : score (m + 1) r false (2 ^ (m + 1) - 1) = (r + 1) * (m + 1) := by
  have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hge : ¬ 2 ^ (m + 1) - 1 < 2 ^ m := by omega
  have hsub : 2 ^ (m + 1) - 1 - 2 ^ m = 2 ^ m - 1 := by omega
  rw [score_f1 hge, hsub, score_ones_true]

lemma score_zero_ones (m r : ℕ) :
    score (m + 2) r false (2 ^ (m + 1) - 1) = r + (r + 1) * (m + 1) := by
  have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have hlt : 2 ^ (m + 1) - 1 < 2 ^ (m + 1) := by omega
  rw [score_f0 hlt, score_ones_false]

lemma score_one_zero_zeros (m r : ℕ) :
    score (m + 2) r false (2 ^ (m + 1)) = (r + 2) * (m + 1) := by
  have hge : ¬ 2 ^ (m + 1) < 2 ^ (m + 1) := lt_irrefl _
  rw [score_f1 hge, Nat.sub_self, score_t0 (by positivity), score_zero]

lemma score_alt_false (k : ℕ) : ∀ {m r x : ℕ}, x < 2 ^ m →
    score (2 * k + m) r false (alt k * 2 ^ m + x) = score m (r + 2 * k) false x := by
  induction k with
  | zero => intro m r x _; simp [alt]
  | succ k ih =>
    intro m r x hx
    have hlt : alt k * 2 ^ m + x < 2 ^ (2 * k + m) := by
      have := alt_lt k
      have h1 : (alt k + 1) * 2 ^ m ≤ 2 ^ (2 * k) * 2 ^ m := Nat.mul_le_mul_right _ this
      rw [← pow_add] at h1
      nlinarith
    have hpow : 2 ^ (2 * k + 1 + m) = 2 * 2 ^ (2 * k + m) := by ring
    have halt : alt (k + 1) * 2 ^ m + x = 2 ^ (2 * k + 1 + m) + (alt k * 2 ^ m + x) := by
      rw [alt_succ_eq]; ring
    have hge : ¬ 2 ^ (2 * k + m + 1) + (alt k * 2 ^ m + x) < 2 ^ (2 * k + m + 1) := by omega
    have heq : 2 * (k + 1) + m = (2 * k + m + 1) + 1 := by omega
    have heq2 : 2 * k + 1 + m = 2 * k + m + 1 := by omega
    rw [heq, halt, heq2, score_f1 hge, Nat.add_sub_cancel_left, score_t0 hlt, ih hx]
    congr 1; omega

lemma a_alt {k m x : ℕ} (hk : 1 ≤ k) (hx : x < 2 ^ m) :
    a (alt k * 2 ^ m + x) = score m (2 * k) false x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hlt : alt j * 2 ^ m + x < 2 ^ (2 * j + m) := by
    have := alt_lt j
    have h1 : (alt j + 1) * 2 ^ m ≤ 2 ^ (2 * j) * 2 ^ m := Nat.mul_le_mul_right _ this
    rw [← pow_add] at h1
    nlinarith
  have hpow : 2 ^ (2 * j + 1 + m) = 2 * 2 ^ (2 * j + m) := by ring
  have halt : alt (j + 1) * 2 ^ m + x = 2 ^ (2 * j + 1 + m) + (alt j * 2 ^ m + x) := by
    rw [alt_succ_eq]; ring
  rw [halt, a_pow (by omega)]
  have heq : 2 * j + 1 + m = 2 * j + m + 1 := by omega
  rw [heq, score_t0 hlt, score_alt_false j hx]
  congr 1; omega

lemma a_prefixBits {q k m x : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ q) (hx : x < 2 ^ m) :
    a (prefixBits q k * 2 ^ m + x) = 2 * k + score m (2 * q) false x := by
  have heq : prefixBits q k * 2 ^ m + x =
      alt k * 2 ^ (2 * (q - k) + 1 + m) + (alt (q - k) * 2 ^ m + x) := by
    unfold prefixBits
    rw [add_mul, mul_assoc, ← pow_add, add_assoc]
  have hlt1 : alt (q - k) * 2 ^ m + x < 2 ^ (2 * (q - k) + m) := by
    have := alt_lt (q - k)
    have h1 : (alt (q - k) + 1) * 2 ^ m ≤ 2 ^ (2 * (q - k)) * 2 ^ m := Nat.mul_le_mul_right _ this
    rw [← pow_add] at h1
    nlinarith
  have hpow : 2 ^ (2 * (q - k) + 1 + m) = 2 * 2 ^ (2 * (q - k) + m) := by ring
  rw [heq, a_alt hk1 (by omega)]
  have heq2 : 2 * (q - k) + 1 + m = 2 * (q - k) + m + 1 := by omega
  rw [heq2, score_f0 hlt1, score_alt_false (q - k) hx]
  have hq : 2 * k + 2 * (q - k) = 2 * q := by omega
  rw [hq]

lemma a_firstOcc (n : ℕ) : a (firstOcc n) = n := by
  cases n with
  | zero => exact a_zero
  | succ n =>
    simp only [firstOcc]
    obtain ⟨hL, hlo, hhi⟩ := sqrt_maxVal n
    set L := Nat.sqrt (4 * n + 1)
    set q := L / 4
    set d := (n + 1) - maxVal (L - 1)
    set k := (d + 1) / 2
    have hd_pos : 1 ≤ d := by omega
    have hn_eq : n + 1 = maxVal (L - 1) + d := by omega
    have hrem : L % 4 = 0 ∨ L % 4 = 1 ∨ L % 4 = 2 ∨ L % 4 = 3 := by omega
    rcases hrem with hr | hr | hr | hr
    · -- L = 4q
      have hLq : L = 4 * q := by omega
      have hq : 1 ≤ q := by omega
      have hM0 : maxVal (L - 1) = 4 * (q * q) := by rw [hLq]; exact maxVal_4q_sub1 hq
      have hM1 : maxVal L = 4 * (q * q) + 2 * q := by rw [hLq]; exact maxVal_0 q
      have hd_le : d ≤ 2 * q := by omega
      have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ q := by omega
      have h2q : 1 ≤ 2 * q - 1 := by omega
      simp only [hr]
      split_ifs with hodd
      · have hlt : 2 ^ (2 * q - 1) - 1 < 2 ^ (2 * q - 1) := by
          have : 1 ≤ 2 ^ (2 * q - 1) := Nat.one_le_two_pow; omega
        rw [a_prefixBits hk1 hk2 hlt]
        obtain ⟨m, hm⟩ : ∃ m, 2 * q - 1 = m + 1 := ⟨2 * q - 2, by omega⟩
        rw [hm, score_ones_false]
        have hm2 : 2 * q = m + 2 := by omega
        have he : (2 * q + 1) * (m + 1) + 1 = 4 * (q * q) := by nlinarith
        omega
      · rw [show prefixBits q k * 2 ^ (2 * q - 1) = prefixBits q k * 2 ^ (2 * q - 1) + 0 by ring]
        rw [a_prefixBits hk1 hk2 (by positivity), score_zero]
        have : 2 * q - 1 + 1 = 2 * q := by omega
        rw [this]
        have he : 2 * q * (2 * q) = 4 * (q * q) := by ring
        omega
    · -- L = 4q + 1
      have hLq : L = 4 * q + 1 := by omega
      have hM0 : maxVal (L - 1) = 4 * (q * q) + 2 * q := by
        rw [show L - 1 = 4 * q by omega]; exact maxVal_0 q
      have hM1 : maxVal L = 4 * (q * q) + 4 * q + 1 := by rw [hLq]; exact maxVal_1 q
      have hd_le : d ≤ 2 * q + 1 := by omega
      simp only [hr]
      split_ifs with htop hodd
      · rcases Nat.eq_zero_or_pos q with hq0 | hq
        · rw [hq0] at hM0 hM1
          have hn0 : n = 0 := by omega
          simp [hq0, alt, a_eq, M_one]
          omega
        · have hlt : 2 ^ (2 * q + 1) - 1 < 2 ^ (2 * q + 1) := by
            have : 1 ≤ 2 ^ (2 * q + 1) := Nat.one_le_two_pow; omega
          rw [a_alt hq hlt, score_ones_false]
          have he : (2 * q + 1) * (2 * q + 1) = 4 * (q * q) + 4 * q + 1 := by ring
          omega
      · have hq : 1 ≤ q := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ q := by omega
        have hlt : 2 ^ (2 * q - 1) - 1 < 2 ^ (2 * q) := by
          have : 2 ^ (2 * q - 1) ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have : 1 ≤ 2 ^ (2 * q - 1) := Nat.one_le_two_pow
          omega
        rw [a_prefixBits hk1 hk2 hlt]
        obtain ⟨m, hm⟩ : ∃ m, 2 * q - 1 = m + 1 := ⟨2 * q - 2, by omega⟩
        have hm2 : 2 * q = m + 2 := by omega
        rw [hm, hm2, score_zero_ones]
        have he : (m + 2 + 1) * (m + 1) + 1 = 4 * (q * q) := by nlinarith
        omega
      · have hq : 1 ≤ q := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ q := by omega
        rw [show prefixBits q k * 2 ^ (2 * q) = prefixBits q k * 2 ^ (2 * q) + 0 by ring]
        rw [a_prefixBits hk1 hk2 (by positivity), score_zero]
        have he : 2 * q * (2 * q + 1) = 4 * (q * q) + 2 * q := by ring
        omega
    · -- L = 4q + 2
      have hLq : L = 4 * q + 2 := by omega
      have hM0 : maxVal (L - 1) = 4 * (q * q) + 4 * q + 1 := by
        rw [show L - 1 = 4 * q + 1 by omega]; exact maxVal_1 q
      have hM1 : maxVal L = 4 * (q * q) + 6 * q + 2 := by rw [hLq]; exact maxVal_2 q
      have hd_le : d ≤ 2 * q + 1 := by omega
      simp only [hr]
      split_ifs with htop hodd
      · rw [show alt (q + 1) * 2 ^ (2 * q) = alt (q + 1) * 2 ^ (2 * q) + 0 by ring]
        rw [a_alt (by omega) (by positivity), score_zero]
        have he : 2 * (q + 1) * (2 * q + 1) = 4 * (q * q) + 6 * q + 2 := by ring
        omega
      · have hq : 1 ≤ q := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ q := by omega
        rw [show prefixBits q k * 2 ^ (2 * q + 1) = prefixBits q k * 2 ^ (2 * q + 1) + 0 by ring]
        rw [a_prefixBits hk1 hk2 (by positivity), score_zero]
        have he : 2 * q * (2 * q + 1 + 1) = 4 * (q * q) + 4 * q := by ring
        omega
      · have hq : 1 ≤ q := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ q := by omega
        have hlt : 2 ^ (2 * q + 1) - 1 < 2 ^ (2 * q + 1) := by
          have : 1 ≤ 2 ^ (2 * q + 1) := Nat.one_le_two_pow; omega
        rw [a_prefixBits hk1 hk2 hlt, score_ones_false]
        have he : (2 * q + 1) * (2 * q + 1) = 4 * (q * q) + 4 * q + 1 := by ring
        omega
    · -- L = 4q + 3
      have hLq : L = 4 * q + 3 := by omega
      have hM0 : maxVal (L - 1) = 4 * (q * q) + 6 * q + 2 := by
        rw [show L - 1 = 4 * q + 2 by omega]; exact maxVal_2 q
      have hM1 : maxVal L = 4 * (q * q) + 8 * q + 4 := by rw [hLq]; exact maxVal_3 q
      have hd_le : d ≤ 2 * q + 2 := by omega
      simp only [hr]
      split_ifs with htop1 htop2 hodd
      · have hlt : 2 ^ (2 * q + 1) - 1 < 2 ^ (2 * q + 1) := by
          have : 1 ≤ 2 ^ (2 * q + 1) := Nat.one_le_two_pow; omega
        rw [a_alt (by omega) hlt, score_ones_false]
        have he : (2 * (q + 1) + 1) * (2 * q + 1) = 4 * (q * q) + 8 * q + 3 := by ring
        omega
      · rw [show alt (q + 1) * 2 ^ (2 * q + 1) = alt (q + 1) * 2 ^ (2 * q + 1) + 0 by ring]
        rw [a_alt (by omega) (by positivity), score_zero]
        have he : 2 * (q + 1) * (2 * q + 1 + 1) = 4 * (q * q) + 8 * q + 4 := by ring
        omega
      · have hq : 1 ≤ q := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ q := by omega
        have hlt : 2 ^ (2 * q + 1) - 1 < 2 ^ (2 * q + 2) := by
          have : 2 ^ (2 * q + 2) = 2 * 2 ^ (2 * q + 1) := by ring
          have : 1 ≤ 2 ^ (2 * q + 1) := Nat.one_le_two_pow
          omega
        rw [a_prefixBits hk1 hk2 hlt, score_zero_ones]
        have he : (2 * q + 1) * (2 * q + 1) = 4 * (q * q) + 4 * q + 1 := by ring
        omega
      · have hq : 1 ≤ q := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ q := by omega
        have hlt : 2 ^ (2 * q + 1) < 2 ^ (2 * q + 2) := by
          have : 2 ^ (2 * q + 2) = 2 * 2 ^ (2 * q + 1) := by ring
          have : 0 < 2 ^ (2 * q + 1) := by positivity
          omega
        rw [a_prefixBits hk1 hk2 hlt, score_one_zero_zeros]
        have he : (2 * q + 2) * (2 * q + 1) = 4 * (q * q) + 6 * q + 2 := by ring
        omega

lemma mul_pow_bounds {p s c a b : ℕ} (hp1 : 2 ^ a ≤ p) (hp2 : p < 2 ^ b) (hc : c < 2 ^ s) :
    2 ^ (a + s) ≤ p * 2 ^ s + c ∧ p * 2 ^ s + c < 2 ^ (b + s) := by
  constructor
  · rw [pow_add]
    exact le_trans (Nat.mul_le_mul_right _ hp1) (Nat.le_add_right _ _)
  · rw [pow_add]
    have h1 : (p + 1) * 2 ^ s ≤ 2 ^ b * 2 ^ s := Nat.mul_le_mul_right _ hp2
    nlinarith

lemma firstOcc_bounds (n : ℕ) :
    2 ^ (Nat.sqrt (4 * n + 1) - 1) ≤ firstOcc (n + 1) ∧
    firstOcc (n + 1) < 2 ^ (Nat.sqrt (4 * n + 1)) := by
  simp only [firstOcc]
  obtain ⟨hL, hlo, hhi⟩ := sqrt_maxVal n
  set L := Nat.sqrt (4 * n + 1)
  set q := L / 4
  set d := (n + 1) - maxVal (L - 1)
  set k := (d + 1) / 2
  have hd_pos : 1 ≤ d := by omega
  have hrem : L % 4 = 0 ∨ L % 4 = 1 ∨ L % 4 = 2 ∨ L % 4 = 3 := by omega
  rcases hrem with hr | hr | hr | hr
  · have hLq : L = 4 * q := by omega
    have hq : 1 ≤ q := by omega
    have hM0 : maxVal (L - 1) = 4 * (q * q) := by rw [hLq]; exact maxVal_4q_sub1 hq
    have hM1 : maxVal L = 4 * (q * q) + 2 * q := by rw [hLq]; exact maxVal_0 q
    have hk1 : 1 ≤ k := by omega
    have hk2 : k ≤ q := by omega
    have e1 : 2 * q + (2 * q - 1) = L - 1 := by omega
    have e2 : 2 * q + 1 + (2 * q - 1) = L := by omega
    simp only [hr]
    split_ifs with hodd
    · have hc : 2 ^ (2 * q - 1) - 1 < 2 ^ (2 * q - 1) := by
        have : 1 ≤ 2 ^ (2 * q - 1) := Nat.one_le_two_pow; omega
      simpa [e1, e2] using mul_pow_bounds (prefixBits_ge hk1 hk2) (prefixBits_lt hk2) hc
    · rw [show prefixBits q k * 2 ^ (2 * q - 1) = prefixBits q k * 2 ^ (2 * q - 1) + 0 by ring]
      simpa [e1, e2] using mul_pow_bounds (prefixBits_ge hk1 hk2) (prefixBits_lt hk2)
        (show 0 < 2 ^ (2 * q - 1) by positivity)
  · have hLq : L = 4 * q + 1 := by omega
    have hM0 : maxVal (L - 1) = 4 * (q * q) + 2 * q := by
      rw [show L - 1 = 4 * q by omega]; exact maxVal_0 q
    have hM1 : maxVal L = 4 * (q * q) + 4 * q + 1 := by rw [hLq]; exact maxVal_1 q
    simp only [hr]
    split_ifs with htop hodd
    · rcases Nat.eq_zero_or_pos q with hq0 | hq
      · have hL1 : L = 1 := by omega
        simp [hL1, hq0, alt]
      · have e1 : 2 * q - 1 + (2 * q + 1) = L - 1 := by omega
        have e2 : 2 * q + (2 * q + 1) = L := by omega
        have hc : 2 ^ (2 * q + 1) - 1 < 2 ^ (2 * q + 1) := by
          have : 1 ≤ 2 ^ (2 * q + 1) := Nat.one_le_two_pow; omega
        simpa [e1, e2] using mul_pow_bounds (alt_ge hq) (alt_lt q) hc
    · have hq : 1 ≤ q := by omega
      have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ q := by omega
      have e1 : 2 * q + 2 * q = L - 1 := by omega
      have e2 : 2 * q + 1 + 2 * q = L := by omega
      have hc : 2 ^ (2 * q - 1) - 1 < 2 ^ (2 * q) := by
        have : 2 ^ (2 * q - 1) ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 1 ≤ 2 ^ (2 * q - 1) := Nat.one_le_two_pow; omega
      simpa [e1, e2] using mul_pow_bounds (prefixBits_ge hk1 hk2) (prefixBits_lt hk2) hc
    · have hq : 1 ≤ q := by omega
      have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ q := by omega
      have e1 : 2 * q + 2 * q = L - 1 := by omega
      have e2 : 2 * q + 1 + 2 * q = L := by omega
      rw [show prefixBits q k * 2 ^ (2 * q) = prefixBits q k * 2 ^ (2 * q) + 0 by ring]
      simpa [e1, e2] using mul_pow_bounds (prefixBits_ge hk1 hk2) (prefixBits_lt hk2)
        (show 0 < 2 ^ (2 * q) by positivity)
  · have hLq : L = 4 * q + 2 := by omega
    have hM0 : maxVal (L - 1) = 4 * (q * q) + 4 * q + 1 := by
      rw [show L - 1 = 4 * q + 1 by omega]; exact maxVal_1 q
    have hM1 : maxVal L = 4 * (q * q) + 6 * q + 2 := by rw [hLq]; exact maxVal_2 q
    simp only [hr]
    split_ifs with htop hodd
    · have e1 : 2 * (q + 1) - 1 + 2 * q = L - 1 := by omega
      have e2 : 2 * (q + 1) + 2 * q = L := by omega
      rw [show alt (q + 1) * 2 ^ (2 * q) = alt (q + 1) * 2 ^ (2 * q) + 0 by ring]
      simpa [e1, e2] using mul_pow_bounds (alt_ge (show 1 ≤ q + 1 by omega)) (alt_lt (q + 1))
        (show 0 < 2 ^ (2 * q) by positivity)
    · have hq : 1 ≤ q := by omega
      have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ q := by omega
      have e1 : 2 * q + (2 * q + 1) = L - 1 := by omega
      have e2 : 2 * q + 1 + (2 * q + 1) = L := by omega
      rw [show prefixBits q k * 2 ^ (2 * q + 1) = prefixBits q k * 2 ^ (2 * q + 1) + 0 by ring]
      simpa [e1, e2] using mul_pow_bounds (prefixBits_ge hk1 hk2) (prefixBits_lt hk2)
        (show 0 < 2 ^ (2 * q + 1) by positivity)
    · have hq : 1 ≤ q := by omega
      have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ q := by omega
      have e1 : 2 * q + (2 * q + 1) = L - 1 := by omega
      have e2 : 2 * q + 1 + (2 * q + 1) = L := by omega
      have hc : 2 ^ (2 * q + 1) - 1 < 2 ^ (2 * q + 1) := by
        have : 1 ≤ 2 ^ (2 * q + 1) := Nat.one_le_two_pow; omega
      simpa [e1, e2] using mul_pow_bounds (prefixBits_ge hk1 hk2) (prefixBits_lt hk2) hc
  · have hLq : L = 4 * q + 3 := by omega
    have hM0 : maxVal (L - 1) = 4 * (q * q) + 6 * q + 2 := by
      rw [show L - 1 = 4 * q + 2 by omega]; exact maxVal_2 q
    have hM1 : maxVal L = 4 * (q * q) + 8 * q + 4 := by rw [hLq]; exact maxVal_3 q
    simp only [hr]
    split_ifs with htop1 htop2 hodd
    · have e1 : 2 * (q + 1) - 1 + (2 * q + 1) = L - 1 := by omega
      have e2 : 2 * (q + 1) + (2 * q + 1) = L := by omega
      have hc : 2 ^ (2 * q + 1) - 1 < 2 ^ (2 * q + 1) := by
        have : 1 ≤ 2 ^ (2 * q + 1) := Nat.one_le_two_pow; omega
      simpa [e1, e2] using mul_pow_bounds (alt_ge (show 1 ≤ q + 1 by omega)) (alt_lt (q + 1)) hc
    · have e1 : 2 * (q + 1) - 1 + (2 * q + 1) = L - 1 := by omega
      have e2 : 2 * (q + 1) + (2 * q + 1) = L := by omega
      rw [show alt (q + 1) * 2 ^ (2 * q + 1) = alt (q + 1) * 2 ^ (2 * q + 1) + 0 by ring]
      simpa [e1, e2] using mul_pow_bounds (alt_ge (show 1 ≤ q + 1 by omega)) (alt_lt (q + 1))
        (show 0 < 2 ^ (2 * q + 1) by positivity)
    · have hq : 1 ≤ q := by omega
      have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ q := by omega
      have e1 : 2 * q + (2 * q + 2) = L - 1 := by omega
      have e2 : 2 * q + 1 + (2 * q + 2) = L := by omega
      have hc : 2 ^ (2 * q + 1) - 1 < 2 ^ (2 * q + 2) := by
        have : 2 ^ (2 * q + 2) = 2 * 2 ^ (2 * q + 1) := by ring
        have : 1 ≤ 2 ^ (2 * q + 1) := Nat.one_le_two_pow; omega
      simpa [e1, e2] using mul_pow_bounds (prefixBits_ge hk1 hk2) (prefixBits_lt hk2) hc
    · have hq : 1 ≤ q := by omega
      have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ q := by omega
      have e1 : 2 * q + (2 * q + 2) = L - 1 := by omega
      have e2 : 2 * q + 1 + (2 * q + 2) = L := by omega
      have hc : 2 ^ (2 * q + 1) < 2 ^ (2 * q + 2) := by
        have : 2 ^ (2 * q + 2) = 2 * 2 ^ (2 * q + 1) := by ring
        have : 0 < 2 ^ (2 * q + 1) := by positivity
        omega
      simpa [e1, e2] using mul_pow_bounds (prefixBits_ge hk1 hk2) (prefixBits_lt hk2) hc

lemma firstOcc_width (n : ℕ) : (firstOcc (n + 1)).log2 + 1 = Nat.sqrt (4 * n + 1) := by
  obtain ⟨hL, -, -⟩ := sqrt_maxVal n
  obtain ⟨hge, hlt⟩ := firstOcc_bounds n
  have hne : firstOcc (n + 1) ≠ 0 := by
    have : 0 < 2 ^ (Nat.sqrt (4 * n + 1) - 1) := by positivity
    omega
  have hlog : (firstOcc (n + 1)).log2 = Nat.sqrt (4 * n + 1) - 1 := by
    rw [Nat.log2_eq_iff hne]
    have e : Nat.sqrt (4 * n + 1) - 1 + 1 = Nat.sqrt (4 * n + 1) := by omega
    rw [e]
    exact ⟨hge, hlt⟩
  omega

/-! Section 5: Minimality of `firstOcc n`. -/

lemma force_alt (j : ℕ) : ∀ {m r t x y : ℕ},
    y < 2 ^ (2 * j + m) → x < 2 ^ m →
    score (2 * j + m) r false y = t →
    r + 2 * j + maxVal (2 * j + m + r - 1) < t + 2 →
    alt j * 2 ^ m + x ≤ y ∨
      (∃ y', y = alt j * 2 ^ m + y' ∧ y' < 2 ^ m ∧ score m (r + 2 * j) false y' = t) := by
  induction j with
  | zero =>
    intro m r t x y hy hx hs _
    right
    exact ⟨y, by simp [alt], by simpa using hy, by simpa using hs⟩
  | succ j ih =>
    intro m r t x y hy hx hs hb
    have hpow1 : 2 ^ (2 * (j + 1) + m) = 2 ^ (2 * j + 1 + m) + 2 ^ (2 * j + 1 + m) := by ring
    have hpow2 : 2 ^ (2 * j + 1 + m) = 2 ^ (2 * j + m) + 2 ^ (2 * j + m) := by ring
    have halt : alt (j + 1) * 2 ^ m = 2 ^ (2 * j + 1 + m) + alt j * 2 ^ m := by
      rw [alt_succ_eq]; ring
    have hlt_x : alt j * 2 ^ m + x < 2 ^ (2 * j + m) := by
      have := alt_lt j
      have h1 : (alt j + 1) * 2 ^ m ≤ 2 ^ (2 * j) * 2 ^ m := Nat.mul_le_mul_right _ this
      rw [← pow_add] at h1
      nlinarith
    have hy1 : ¬ y < 2 ^ (2 * j + 1 + m) := by
      intro hlt
      have hs' : score (2 * j + 1 + m + 1) r false y = t := by
        convert hs using 2; omega
      rw [score_f0 hlt] at hs'
      have hle := score_le (2 * j + 1 + m) r false y
      have heq : 2 * j + 1 + m + r = 2 * (j + 1) + m + r - 1 := by omega
      rw [heq] at hle
      omega
    have hs1 : score (2 * j + 1 + m) (r + 1) true (y - 2 ^ (2 * j + 1 + m)) = t := by
      have hs' : score (2 * j + 1 + m + 1) r false y = t := by
        convert hs using 2; omega
      rw [score_f1 hy1] at hs'
      exact hs'
    by_cases hy2 : y - 2 ^ (2 * j + 1 + m) < 2 ^ (2 * j + m)
    · have hs2 : score (2 * j + m) (r + 2) false (y - 2 ^ (2 * j + 1 + m)) = t := by
        have hs1' : score (2 * j + m + 1) (r + 1) true (y - 2 ^ (2 * j + 1 + m)) = t := by
          convert hs1 using 2; omega
        rw [score_t0 hy2] at hs1'
        exact hs1'
      have hb' : (r + 2) + 2 * j + maxVal (2 * j + m + (r + 2) - 1) < t + 2 := by
        have heq : 2 * j + m + (r + 2) - 1 = 2 * (j + 1) + m + r - 1 := by omega
        rw [heq]; omega
      rcases ih hy2 hx hs2 hb' with hle | ⟨y', hy', hy'lt, hs'⟩
      · left; rw [halt]; omega
      · right; exact ⟨y', by rw [halt]; omega, hy'lt, by convert hs' using 2; omega⟩
    · left
      rw [halt]
      omega

lemma force_alt_top {k m t c x : ℕ} (hk : 1 ≤ k) (hc : c < 2 ^ m)
    (hx_ge : 2 ^ (2 * k + m - 1) ≤ x) (ha : a x = t)
    (hb : 2 * k + maxVal (2 * k + m - 1) < t + 2) :
    alt k * 2 ^ m + c ≤ x ∨
      (∃ y', x = alt k * 2 ^ m + y' ∧ y' < 2 ^ m ∧ score m (2 * k) false y' = t) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e_top : 2 * (j + 1) + m - 1 = 2 * j + 1 + m := by omega
  rw [e_top] at hx_ge
  have hlt_cand : alt (j + 1) * 2 ^ m + c < 2 ^ (2 * (j + 1) + m) := by
    have := alt_lt (j + 1)
    have h1 : (alt (j + 1) + 1) * 2 ^ m ≤ 2 ^ (2 * (j + 1)) * 2 ^ m := Nat.mul_le_mul_right _ this
    rw [← pow_add] at h1
    nlinarith
  by_cases hbig : 2 ^ (2 * (j + 1) + m) ≤ x
  · left; omega
  · set y := x - 2 ^ (2 * j + 1 + m)
    have hpow1 : 2 ^ (2 * (j + 1) + m) = 2 ^ (2 * j + 1 + m) + 2 ^ (2 * j + 1 + m) := by ring
    have hpow2 : 2 ^ (2 * j + 1 + m) = 2 ^ (2 * j + m) + 2 ^ (2 * j + m) := by ring
    have hy : y < 2 ^ (2 * j + 1 + m) := by omega
    have hx_eq : x = 2 ^ (2 * j + 1 + m) + y := by omega
    have hs : score (2 * j + 1 + m) 1 true y = t := by
      rw [hx_eq, a_pow hy] at ha; exact ha
    have halt : alt (j + 1) * 2 ^ m = 2 ^ (2 * j + 1 + m) + alt j * 2 ^ m := by
      rw [alt_succ_eq]; ring
    have hlt_j : alt j * 2 ^ m + c < 2 ^ (2 * j + m) := by
      have := alt_lt j
      have h1 : (alt j + 1) * 2 ^ m ≤ 2 ^ (2 * j) * 2 ^ m := Nat.mul_le_mul_right _ this
      rw [← pow_add] at h1
      nlinarith
    by_cases hy0 : y < 2 ^ (2 * j + m)
    · have hs0 : score (2 * j + m) 2 false y = t := by
        have hs' : score (2 * j + m + 1) 1 true y = t := by convert hs using 2; omega
        rw [score_t0 hy0] at hs'; exact hs'
      have hb' : 2 + 2 * j + maxVal (2 * j + m + 2 - 1) < t + 2 := by
        have heq : 2 * j + m + 2 - 1 = 2 * (j + 1) + m - 1 := by omega
        rw [heq]; omega
      rcases force_alt j hy0 hc hs0 hb' with hle | ⟨y', hy', hy'lt, hs'⟩
      · left; rw [halt]; omega
      · right; exact ⟨y', by rw [halt]; omega, hy'lt, by convert hs' using 2; omega⟩
    · left
      rw [halt]; omega

lemma force_prefixBits {q k m t c x : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ q) (hc : c < 2 ^ m)
    (hx_ge : 2 ^ (2 * q + m) ≤ x) (ha : a x = t)
    (hb1 : 2 * k + maxVal (2 * q + m) < t + 2)
    (hb2 : 2 * q + maxVal (2 * q + m - 1) < (t - 2 * k) + 2) :
    prefixBits q k * 2 ^ m + c ≤ x ∨
      (∃ z, x = prefixBits q k * 2 ^ m + z ∧ z < 2 ^ m ∧ score m (2 * q) false z = t - 2 * k) := by
  set m' := 2 * (q - k) + 1 + m
  set c' := alt (q - k) * 2 ^ m + c
  have hc' : c' < 2 ^ (2 * (q - k) + m) := by
    have := alt_lt (q - k)
    have h1 : (alt (q - k) + 1) * 2 ^ m ≤ 2 ^ (2 * (q - k)) * 2 ^ m := Nat.mul_le_mul_right _ this
    rw [← pow_add] at h1
    dsimp only [c']
    nlinarith
  have hpow : 2 ^ m' = 2 * 2 ^ (2 * (q - k) + m) := by
    show 2 ^ (2 * (q - k) + 1 + m) = 2 * 2 ^ (2 * (q - k) + m); ring
  have hpref : prefixBits q k * 2 ^ m + c = alt k * 2 ^ m' + c' := by
    unfold prefixBits; simp only [m', c']; rw [add_mul, mul_assoc, ← pow_add, add_assoc]
  have e_len : 2 * k + m' - 1 = 2 * q + m := by omega
  rcases force_alt_top hk1 (show c' < 2 ^ m' by omega) (by rw [e_len]; exact hx_ge) ha
      (by rw [e_len]; exact hb1) with hle | ⟨y', hy', hy'lt, hs'⟩
  · left; rw [hpref]; exact hle
  · by_cases hy0 : y' < 2 ^ (2 * (q - k) + m)
    · have hs0 : 2 * k + score (2 * (q - k) + m) (2 * k) false y' = t := by
        have hsm : score (2 * (q - k) + m + 1) (2 * k) false y' = t := by
          convert hs' using 2; omega
        rw [score_f0 hy0] at hsm; exact hsm
      have hs1 : score (2 * (q - k) + m) (2 * k) false y' = t - 2 * k := by omega
      have hb2' : 2 * k + 2 * (q - k) + maxVal (2 * (q - k) + m + 2 * k - 1) < (t - 2 * k) + 2 := by
        have e1 : 2 * k + 2 * (q - k) = 2 * q := by omega
        have e2 : 2 * (q - k) + m + 2 * k - 1 = 2 * q + m - 1 := by omega
        rw [e1, e2]; exact hb2
      rcases force_alt (q - k) hy0 hc hs1 hb2' with hle | ⟨z, hz, hzlt, hsz⟩
      · left; rw [hpref, hy']; omega
      · right
        have hq : 2 * k + 2 * (q - k) = 2 * q := by omega
        have hpref2 : alt k * 2 ^ m' + (alt (q - k) * 2 ^ m + z) = prefixBits q k * 2 ^ m + z := by
          unfold prefixBits; simp only [m']; rw [pow_add]; ring
        refine ⟨z, by rw [hy', hz, hpref2], hzlt, ?_⟩
        rw [hq] at hsz; exact hsz
    · left
      rw [hpref, hy']
      omega

lemma tail_ones_odd {q z : ℕ} (hq : 1 ≤ q) (hz : z < 2 ^ (2 * q - 1))
    (hs : score (2 * q - 1) (2 * q) false z = 4 * (q * q) - 1) :
    z = 2 ^ (2 * q - 1) - 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * q - 1 = m + 1 := ⟨2 * q - 2, by omega⟩
  rw [hm] at hz hs ⊢
  have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  by_cases hlt : z < 2 ^ m
  · rw [score_f0 hlt] at hs
    have h2q : 2 * q = m + 2 := by omega
    have h4q : 1 ≤ 4 * (q * q) := by nlinarith
    have hmul : 2 * q + 2 * q * (m + 1) = 4 * (q * q) := by nlinarith
    rcases score_gap m (2 * q) false z (by omega) with h | h <;> omega
  · rw [score_f1 hlt] at hs
    have hs' : score m (2 * q + 1) true (z - 2 ^ m) = (2 * q + 1) * (m + 1) := by
      have : (2 * q + 1) * (m + 1) = 4 * (q * q) - 1 := by
        have : m + 1 = 2 * q - 1 := hm.symm
        rw [this]
        have : (2 * q + 1) * (2 * q - 1) + 1 = 4 * (q * q) := by
          zify [show 1 ≤ 2 * q by omega]; ring
        omega
      omega
    have hsub := score_eq_mul_true m (2 * q + 1) (z - 2 ^ m) (by omega) (by omega) hs'
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

lemma tail_ones_even {q z : ℕ} (hz : z < 2 ^ (2 * q + 1))
    (hs : score (2 * q + 1) (2 * q) false z = (2 * q + 1) * (2 * q + 1)) :
    z = 2 ^ (2 * q + 1) - 1 := by
  have hp : 2 ^ (2 * q + 1) = 2 ^ (2 * q) + 2 ^ (2 * q) := by ring
  by_cases hlt : z < 2 ^ (2 * q)
  · rw [score_f0 hlt] at hs
    have hle := score_le (2 * q) (2 * q) false z
    rw [show 2 * q + 2 * q = 4 * q by ring, maxVal_0] at hle
    nlinarith
  · rw [score_f1 hlt] at hs
    have hsub := score_eq_mul_true (2 * q) (2 * q + 1) (z - 2 ^ (2 * q)) (by omega) (by omega) hs
    have hpos : 1 ≤ 2 ^ (2 * q) := Nat.one_le_two_pow
    omega

lemma firstOcc_le {n x : ℕ} (ha : a x = n) : firstOcc n ≤ x := by
  cases n with
  | zero => exact Nat.zero_le x
  | succ n =>
    simp only [firstOcc]
    obtain ⟨hL, hlo, hhi⟩ := sqrt_maxVal n
    set L := Nat.sqrt (4 * n + 1)
    set q := L / 4
    set d := (n + 1) - maxVal (L - 1)
    set k := (d + 1) / 2
    have hx_ge : 2 ^ (L - 1) ≤ x := by
      by_contra hc
      push Not at hc
      have := a_le hc
      omega
    have hd_pos : 1 ≤ d := by omega
    have hn_eq : n + 1 = maxVal (L - 1) + d := by omega
    have hrem : L % 4 = 0 ∨ L % 4 = 1 ∨ L % 4 = 2 ∨ L % 4 = 3 := by omega
    rcases hrem with hr | hr | hr | hr
    · -- L = 4q
      have hLq : L = 4 * q := by omega
      have hq : 1 ≤ q := by omega
      have hq_sq : 2 * q ≤ 4 * (q * q) := by nlinarith
      have hM0 : maxVal (L - 1) = 4 * (q * q) := by rw [hLq]; exact maxVal_4q_sub1 hq
      have hM1 : maxVal L = 4 * (q * q) + 2 * q := by rw [hLq]; exact maxVal_0 q
      have hMprev : maxVal (4 * q - 2) = 4 * (q * q) - 2 * q := by
        obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le' hq
        rw [hv, show 4 * (v + 1) - 2 = 4 * v + 2 by omega, maxVal_2]
        have : 4 * ((v + 1) * (v + 1)) = 4 * (v * v) + 8 * v + 4 := by ring
        omega
      have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ q := by omega
      have e_len : 2 * q + (2 * q - 1) = L - 1 := by omega
      have e_prev : 2 * q + (2 * q - 1) - 1 = 4 * q - 2 := by omega
      simp only [hr]
      split_ifs with hodd
      · have hc : 2 ^ (2 * q - 1) - 1 < 2 ^ (2 * q - 1) := by
          have : 1 ≤ 2 ^ (2 * q - 1) := Nat.one_le_two_pow; omega
        rcases force_prefixBits (m := 2 * q - 1) hk1 hk2 hc (by rw [e_len]; exact hx_ge) ha
            (by rw [e_len, hM0]; omega) (by rw [e_prev, hMprev]; omega)
          with hle | ⟨z, hz, hzlt, hsz⟩
        · exact hle
        · have hz_eq := tail_ones_odd hq hzlt (by omega)
          rw [hz, hz_eq]
      · rw [show prefixBits q k * 2 ^ (2 * q - 1) = prefixBits q k * 2 ^ (2 * q - 1) + 0 by ring]
        rcases force_prefixBits (m := 2 * q - 1) hk1 hk2 (by positivity)
            (by rw [e_len]; exact hx_ge) ha
            (by rw [e_len, hM0]; omega) (by rw [e_prev, hMprev]; omega)
          with hle | ⟨z, hz, -, -⟩
        · exact hle
        · rw [hz]; omega
    · -- L = 4q + 1
      have hLq : L = 4 * q + 1 := by omega
      have hM0 : maxVal (L - 1) = 4 * (q * q) + 2 * q := by
        rw [show L - 1 = 4 * q by omega]; exact maxVal_0 q
      have hM1 : maxVal L = 4 * (q * q) + 4 * q + 1 := by rw [hLq]; exact maxVal_1 q
      simp only [hr]
      split_ifs with htop hodd
      · rcases Nat.eq_zero_or_pos q with hq0 | hq
        · have hL1 : L = 1 := by omega
          have : 1 ≤ x := by rw [hL1] at hx_ge; simpa using hx_ge
          simp [hq0, alt]; exact this
        · have hc : 2 ^ (2 * q + 1) - 1 < 2 ^ (2 * q + 1) := by
            have : 1 ≤ 2 ^ (2 * q + 1) := Nat.one_le_two_pow; omega
          have e_len : 2 * q + (2 * q + 1) - 1 = L - 1 := by omega
          rcases force_alt_top (m := 2 * q + 1) hq hc (by rw [e_len]; exact hx_ge) ha
              (by rw [e_len, hM0]; omega)
            with hle | ⟨z, hz, hzlt, hsz⟩
          · exact hle
          · have he : (2 * q + 1) * (2 * q + 1) = 4 * (q * q) + 4 * q + 1 := by ring
            have hz_eq := tail_ones_even hzlt (by omega)
            rw [hz, hz_eq]
      · have hq : 1 ≤ q := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ q := by omega
        have hMprev : maxVal (4 * q - 1) = 4 * (q * q) := maxVal_4q_sub1 hq
        have hc : 2 ^ (2 * q - 1) - 1 < 2 ^ (2 * q) := by
          have : 2 ^ (2 * q - 1) ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have : 1 ≤ 2 ^ (2 * q - 1) := Nat.one_le_two_pow; omega
        have e_len : 2 * q + 2 * q = L - 1 := by omega
        have e_prev : 2 * q + 2 * q - 1 = 4 * q - 1 := by omega
        rcases force_prefixBits (m := 2 * q) hk1 hk2 hc (by rw [e_len]; exact hx_ge) ha
            (by rw [e_len, hM0]; omega) (by rw [e_prev, hMprev]; omega)
          with hle | ⟨z, hz, hzlt, hsz⟩
        · exact hle
        · rw [hz]
          by_cases hz0 : z < 2 ^ (2 * q - 1)
          · have hsz' : score (2 * q - 1 + 1) (2 * q) false z = n + 1 - 2 * k := by
              convert hsz using 2; omega
            rw [score_f0 hz0] at hsz'
            have hz_eq := tail_ones_odd hq hz0 (by omega)
            omega
          · omega
      · have hq : 1 ≤ q := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ q := by omega
        have hMprev : maxVal (4 * q - 1) = 4 * (q * q) := maxVal_4q_sub1 hq
        have e_len : 2 * q + 2 * q = L - 1 := by omega
        have e_prev : 2 * q + 2 * q - 1 = 4 * q - 1 := by omega
        rw [show prefixBits q k * 2 ^ (2 * q) = prefixBits q k * 2 ^ (2 * q) + 0 by ring]
        rcases force_prefixBits (m := 2 * q) hk1 hk2 (by positivity)
            (by rw [e_len]; exact hx_ge) ha
            (by rw [e_len, hM0]; omega) (by rw [e_prev, hMprev]; omega)
          with hle | ⟨z, hz, -, -⟩
        · exact hle
        · rw [hz]; omega
    · -- L = 4q + 2
      have hLq : L = 4 * q + 2 := by omega
      have hM0 : maxVal (L - 1) = 4 * (q * q) + 4 * q + 1 := by
        rw [show L - 1 = 4 * q + 1 by omega]; exact maxVal_1 q
      have hM1 : maxVal L = 4 * (q * q) + 6 * q + 2 := by rw [hLq]; exact maxVal_2 q
      simp only [hr]
      split_ifs with htop hodd
      · have e_len : 2 * (q + 1) + 2 * q - 1 = L - 1 := by omega
        rw [show alt (q + 1) * 2 ^ (2 * q) = alt (q + 1) * 2 ^ (2 * q) + 0 by ring]
        rcases force_alt_top (k := q + 1) (m := 2 * q) (by omega) (by positivity)
            (by rw [e_len]; exact hx_ge) ha (by rw [e_len, hM0]; omega)
          with hle | ⟨z, hz, -, -⟩
        · exact hle
        · rw [hz]; omega
      · have hq : 1 ≤ q := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ q := by omega
        have e_len : 2 * q + (2 * q + 1) = L - 1 := by omega
        have e_prev : 2 * q + (2 * q + 1) - 1 = 4 * q := by omega
        rw [show prefixBits q k * 2 ^ (2 * q + 1) = prefixBits q k * 2 ^ (2 * q + 1) + 0 by ring]
        rcases force_prefixBits (m := 2 * q + 1) hk1 hk2 (by positivity)
            (by rw [e_len]; exact hx_ge) ha
            (by rw [e_len, hM0]; omega) (by rw [e_prev, maxVal_0]; omega)
          with hle | ⟨z, hz, -, -⟩
        · exact hle
        · rw [hz]; omega
      · have hq : 1 ≤ q := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ q := by omega
        have hc : 2 ^ (2 * q + 1) - 1 < 2 ^ (2 * q + 1) := by
          have : 1 ≤ 2 ^ (2 * q + 1) := Nat.one_le_two_pow; omega
        have e_len : 2 * q + (2 * q + 1) = L - 1 := by omega
        have e_prev : 2 * q + (2 * q + 1) - 1 = 4 * q := by omega
        rcases force_prefixBits (m := 2 * q + 1) hk1 hk2 hc (by rw [e_len]; exact hx_ge) ha
            (by rw [e_len, hM0]; omega) (by rw [e_prev, maxVal_0]; omega)
          with hle | ⟨z, hz, hzlt, hsz⟩
        · exact hle
        · have he : (2 * q + 1) * (2 * q + 1) = 4 * (q * q) + 4 * q + 1 := by ring
          have hz_eq := tail_ones_even hzlt (by omega)
          rw [hz, hz_eq]
    · -- L = 4q + 3
      have hLq : L = 4 * q + 3 := by omega
      have hM0 : maxVal (L - 1) = 4 * (q * q) + 6 * q + 2 := by
        rw [show L - 1 = 4 * q + 2 by omega]; exact maxVal_2 q
      have hM1 : maxVal L = 4 * (q * q) + 8 * q + 4 := by rw [hLq]; exact maxVal_3 q
      simp only [hr]
      split_ifs with htop1 htop2 hodd
      · have hc : 2 ^ (2 * q + 1) - 1 < 2 ^ (2 * q + 1) := by
          have : 1 ≤ 2 ^ (2 * q + 1) := Nat.one_le_two_pow; omega
        have e_len : 2 * (q + 1) + (2 * q + 1) - 1 = L - 1 := by omega
        rcases force_alt_top (k := q + 1) (m := 2 * q + 1) (by omega) hc
            (by rw [e_len]; exact hx_ge) ha (by rw [e_len, hM0]; omega)
          with hle | ⟨z, hz, hzlt, hsz⟩
        · exact hle
        · have h1 : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
          have he : 4 * ((q + 1) * (q + 1)) = 4 * (q * q) + 8 * q + 4 := by ring
          have hz_eq := tail_ones_odd (q := q + 1) (by omega) (by rw [h1]; exact hzlt)
            (by rw [h1]; omega)
          rw [h1] at hz_eq
          rw [hz, hz_eq]
      · have e_len : 2 * (q + 1) + (2 * q + 1) - 1 = L - 1 := by omega
        rw [show alt (q + 1) * 2 ^ (2 * q + 1) = alt (q + 1) * 2 ^ (2 * q + 1) + 0 by ring]
        rcases force_alt_top (k := q + 1) (m := 2 * q + 1) (by omega) (by positivity)
            (by rw [e_len]; exact hx_ge) ha (by rw [e_len, hM0]; omega)
          with hle | ⟨z, hz, -, -⟩
        · exact hle
        · rw [hz]; omega
      · have hq : 1 ≤ q := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ q := by omega
        have hc : 2 ^ (2 * q + 1) - 1 < 2 ^ (2 * q + 2) := by
          have : 2 ^ (2 * q + 2) = 2 * 2 ^ (2 * q + 1) := by ring
          have : 1 ≤ 2 ^ (2 * q + 1) := Nat.one_le_two_pow; omega
        have e_len : 2 * q + (2 * q + 2) = L - 1 := by omega
        have e_prev : 2 * q + (2 * q + 2) - 1 = 4 * q + 1 := by omega
        rcases force_prefixBits (m := 2 * q + 2) hk1 hk2 hc (by rw [e_len]; exact hx_ge) ha
            (by rw [e_len, hM0]; omega) (by rw [e_prev, maxVal_1]; omega)
          with hle | ⟨z, hz, hzlt, hsz⟩
        · exact hle
        · rw [hz]
          by_cases hz0 : z < 2 ^ (2 * q + 1)
          · rw [score_f0 hz0] at hsz
            have he : (2 * q + 1) * (2 * q + 1) = 4 * (q * q) + 4 * q + 1 := by ring
            have hz_eq := tail_ones_even hz0 (by omega)
            omega
          · omega
      · have hq : 1 ≤ q := by omega
        have hk1 : 1 ≤ k := by omega
        have hk2 : k ≤ q := by omega
        have hc : 2 ^ (2 * q + 1) < 2 ^ (2 * q + 2) := by
          have : 2 ^ (2 * q + 2) = 2 * 2 ^ (2 * q + 1) := by ring
          have : 0 < 2 ^ (2 * q + 1) := by positivity
          omega
        have e_len : 2 * q + (2 * q + 2) = L - 1 := by omega
        have e_prev : 2 * q + (2 * q + 2) - 1 = 4 * q + 1 := by omega
        rcases force_prefixBits (m := 2 * q + 2) hk1 hk2 hc (by rw [e_len]; exact hx_ge) ha
            (by rw [e_len, hM0]; omega) (by rw [e_prev, maxVal_1]; omega)
          with hle | ⟨z, hz, -, hsz⟩
        · exact hle
        · rw [hz]
          by_contra hlt
          have hz0 : z < 2 ^ (2 * q + 1) := by omega
          rw [score_f0 hz0] at hsz
          have hle := score_le (2 * q + 1) (2 * q) false z
          rw [show 2 * q + 1 + 2 * q = 4 * q + 1 by ring, maxVal_1] at hle
          omega

lemma firstOcc_least (n : ℕ) : IsLeast {k : ℕ | a k = n} (firstOcc n) :=
  ⟨a_firstOcc n, fun _ hx => firstOcc_le hx⟩

/-! Section 6: Permutation `π` and `StrictMono (firstOcc ∘ π)` (structure from oeis-a227183-c2). -/

lemma swapEnd_iff {q t : ℕ} (ht : t < 8 * q + 4) :
    swapEnd (4 * (q * q) + t) ↔ (t % 2 = 0 ∧ t ≤ 4 * q ∧ 0 < 4 * (q * q) + t) := by
  constructor
  · rintro ⟨k, j, h0, h1, h2, h3⟩
    have hj : j = q := by
      apply le_antisymm
      · by_contra hc
        push Not at hc
        have : (q + 1) * (q + 1) ≤ j * j := Nat.mul_le_mul hc hc
        nlinarith
      · by_contra hc
        push Not at hc
        have : (j + 1) * (j + 1) ≤ q * q := Nat.mul_le_mul hc hc
        nlinarith
    subst hj
    rw [pow_two] at h2 h3
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(4 * (q * q) + t) / 2, q, ?_, ?_, ?_, ?_⟩ <;> (try rw [pow_two]) <;> omega

lemma block (n : ℕ) : ∃ q t, n = 4 * (q * q) + t ∧ t < 8 * q + 4 := by
  refine ⟨Nat.sqrt (n / 4), n - 4 * (Nat.sqrt (n / 4) * Nat.sqrt (n / 4)), ?_, ?_⟩
  · have := Nat.sqrt_le (n / 4); omega
  · have h1 := Nat.lt_succ_sqrt (n / 4)
    have h2 := Nat.sqrt_le (n / 4)
    have h3 : (Nat.sqrt (n / 4)).succ * (Nat.sqrt (n / 4)).succ
      = Nat.sqrt (n / 4) * Nat.sqrt (n / 4) + 2 * Nat.sqrt (n / 4) + 1 := by
      simp only [Nat.succ_eq_add_one]; ring
    omega

open Classical in
noncomputable def perm (n : ℕ) : ℕ :=
  if swapEnd n then n - 1 else if swapEnd (n + 1) then n + 1 else n

lemma swapEnd_even {n : ℕ} (h : swapEnd n) : n % 2 = 0 ∧ 0 < n := by
  obtain ⟨k, j, h0, h1, _⟩ := h
  omega

lemma perm_inv : Function.Involutive perm := by
  intro n
  by_cases h : swapEnd n
  · have h1 := swapEnd_even h
    have e : perm n = n - 1 := by simp [perm, h]
    have h2 : ¬ swapEnd (n - 1) := fun h2 => by have := swapEnd_even h2; omega
    have h3 : n - 1 + 1 = n := by omega
    rw [e]; simp [perm, h2, h3, h]
  · by_cases h' : swapEnd (n + 1)
    · have e : perm n = n + 1 := by simp [perm, h, h']
      rw [e]; simp [perm, h']
    · have e : perm n = n := by simp [perm, h, h']
      rw [e, e]

lemma firstOcc_diff {m1 m2 L1 L2 : ℕ} (hL : L1 < L2)
    (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2)
    (hs1 : Nat.sqrt (4 * (m1 - 1) + 1) = L1)
    (hs2 : Nat.sqrt (4 * (m2 - 1) + 1) = L2) :
    firstOcc m1 < firstOcc m2 := by
  obtain ⟨a1, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  obtain ⟨a2, rfl⟩ := Nat.exists_eq_add_of_le' hm2
  simp only [Nat.add_sub_cancel] at hs1 hs2
  have h1 := (firstOcc_bounds a1).2
  have h2 := (firstOcc_bounds a2).1
  rw [hs1] at h1
  rw [hs2] at h2
  have h3 : 2 ^ L1 ≤ 2 ^ (L2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma firstOcc_eq_r0 {n q d : ℕ} (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * q)
    (hn : n = 4 * (q * q) + d) :
    firstOcc n =
      if d % 2 = 1 then
        prefixBits q ((d + 1) / 2) * 2 ^ (2 * q - 1) + (2 ^ (2 * q - 1) - 1)
      else
        prefixBits q ((d + 1) / 2) * 2 ^ (2 * q - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hM0 := maxVal_4q_sub1 hq
  have hM1 := maxVal_0 q
  have hsq : Nat.sqrt (4 * m + 1) = 4 * q :=
    sqrt_eq_of_maxVal (by omega) (by rw [hM0]; omega) (by rw [hM1]; omega)
  simp only [firstOcc, hsq]
  have hq' : 4 * q / 4 = q := by omega
  have hr' : 4 * q % 4 = 0 := by omega
  have hd' : m + 1 - maxVal (4 * q - 1) = d := by rw [hM0]; omega
  simp only [hq', hr', hd']

lemma firstOcc_eq_r1 {n q d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * q + 1)
    (hn : n = 4 * (q * q) + 2 * q + d) :
    firstOcc n =
      if d = 2 * q + 1 then
        alt q * 2 ^ (2 * q + 1) + (2 ^ (2 * q + 1) - 1)
      else if d % 2 = 1 then
        prefixBits q ((d + 1) / 2) * 2 ^ (2 * q) + (2 ^ (2 * q - 1) - 1)
      else
        prefixBits q ((d + 1) / 2) * 2 ^ (2 * q) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hM0 := maxVal_0 q
  have hM1 := maxVal_1 q
  have hsq : Nat.sqrt (4 * m + 1) = 4 * q + 1 :=
    sqrt_eq_of_maxVal (by omega)
      (by rw [show 4 * q + 1 - 1 = 4 * q by omega, hM0]; omega)
      (by rw [hM1]; omega)
  simp only [firstOcc, hsq]
  have hq' : (4 * q + 1) / 4 = q := by omega
  have hr' : (4 * q + 1) % 4 = 1 := by omega
  have hd' : m + 1 - maxVal (4 * q + 1 - 1) = d := by
    rw [show 4 * q + 1 - 1 = 4 * q by omega, hM0]; omega
  simp only [hq', hr', hd']

lemma firstOcc_eq_r2 {n q d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * q + 1)
    (hn : n = 4 * (q * q) + 4 * q + 1 + d) :
    firstOcc n =
      if d = 2 * q + 1 then
        alt (q + 1) * 2 ^ (2 * q)
      else if d % 2 = 1 then
        prefixBits q ((d + 1) / 2) * 2 ^ (2 * q + 1)
      else
        prefixBits q ((d + 1) / 2) * 2 ^ (2 * q + 1) + (2 ^ (2 * q + 1) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hM0 := maxVal_1 q
  have hM1 := maxVal_2 q
  have hsq : Nat.sqrt (4 * m + 1) = 4 * q + 2 :=
    sqrt_eq_of_maxVal (by omega)
      (by rw [show 4 * q + 2 - 1 = 4 * q + 1 by omega, hM0]; omega)
      (by rw [hM1]; omega)
  simp only [firstOcc, hsq]
  have hq' : (4 * q + 2) / 4 = q := by omega
  have hr' : (4 * q + 2) % 4 = 2 := by omega
  have hd' : m + 1 - maxVal (4 * q + 2 - 1) = d := by
    rw [show 4 * q + 2 - 1 = 4 * q + 1 by omega, hM0]; omega
  simp only [hq', hr', hd']

lemma firstOcc_eq_r3 {n q d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * q + 2)
    (hn : n = 4 * (q * q) + 6 * q + 2 + d) :
    firstOcc n =
      if d = 2 * q + 1 then
        alt (q + 1) * 2 ^ (2 * q + 1) + (2 ^ (2 * q + 1) - 1)
      else if d = 2 * q + 2 then
        alt (q + 1) * 2 ^ (2 * q + 1)
      else if d % 2 = 1 then
        prefixBits q ((d + 1) / 2) * 2 ^ (2 * q + 2) + (2 ^ (2 * q + 1) - 1)
      else
        prefixBits q ((d + 1) / 2) * 2 ^ (2 * q + 2) + 2 ^ (2 * q + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hM0 := maxVal_2 q
  have hM1 := maxVal_3 q
  have hsq : Nat.sqrt (4 * m + 1) = 4 * q + 3 :=
    sqrt_eq_of_maxVal (by omega)
      (by rw [show 4 * q + 3 - 1 = 4 * q + 2 by omega, hM0]; omega)
      (by rw [hM1]; omega)
  simp only [firstOcc, hsq]
  have hq' : (4 * q + 3) / 4 = q := by omega
  have hr' : (4 * q + 3) % 4 = 3 := by omega
  have hd' : m + 1 - maxVal (4 * q + 3 - 1) = d := by
    rw [show 4 * q + 3 - 1 = 4 * q + 2 by omega, hM0]; omega
  simp only [hq', hr', hd']

lemma shift_lt {a b s c d : ℕ} (hab : a < b) (hc : c < 2 ^ s) :
    a * 2 ^ s + c < b * 2 ^ s + d := by
  have : (a + 1) * 2 ^ s ≤ b * 2 ^ s := Nat.mul_le_mul_right _ hab
  nlinarith

lemma cmp_a {q t : ℕ} (ht : t % 2 = 1) (h : t + 1 ≤ 4 * q) :
    firstOcc (4 * (q * q) + t + 1) < firstOcc (4 * (q * q) + t) := by
  have hq : 1 ≤ q := by omega
  have hp2 : 2 ≤ 2 ^ (2 * q - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_cases h1 : t + 1 ≤ 2 * q
  · rw [firstOcc_eq_r0 hq (d := t + 1) (by omega) (by omega) (by omega),
        firstOcc_eq_r0 hq (d := t) (by omega) (by omega) (by omega)]
    rw [if_neg (by omega), if_pos (by omega)]
    have hk : (t + 1 + 1) / 2 = (t + 1) / 2 := by omega
    rw [hk]; omega
  · rw [firstOcc_eq_r1 (q := q) (d := t + 1 - 2 * q) (by omega) (by omega) (by omega),
        firstOcc_eq_r1 (q := q) (d := t - 2 * q) (by omega) (by omega) (by omega)]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hk : (t + 1 - 2 * q + 1) / 2 = (t - 2 * q + 1) / 2 := by omega
    rw [hk]; omega

lemma cmp_b {q t : ℕ} (ht : t % 2 = 0) (h : t ≤ 4 * q) (hq : 1 ≤ q) {v : ℕ}
    (hv : v = 4 * (q * q) + t + 2 ∧ t + 2 ≤ 4 * q ∨ v = 4 * (q * q) + t + 1 ∧ t = 4 * q) :
    firstOcc (4 * (q * q) + t - 1) < firstOcc v := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hsq_eq : 4 * ((w + 1) * (w + 1)) = 4 * (w * w) + 8 * w + 4 := by ring
  by_cases h0 : t = 0
  · subst h0
    have hv' : v = 4 * ((w + 1) * (w + 1)) + 2 := by omega
    refine firstOcc_diff (L1 := 4 * w + 3) (L2 := 4 * (w + 1)) (by omega) (by omega) (by omega) ?_ ?_
    · exact sqrt_eq_of_maxVal (by omega)
        (by rw [show 4 * w + 3 - 1 = 4 * w + 2 by omega, maxVal_2]; omega)
        (by rw [maxVal_3]; omega)
    · exact sqrt_eq_of_maxVal (by omega)
        (by rw [maxVal_4q_sub1 (by omega)]; omega)
        (by rw [maxVal_0]; omega)
  by_cases h1 : t + 2 ≤ 2 * (w + 1)
  · have hv' : v = 4 * ((w + 1) * (w + 1)) + (t + 2) := by omega
    rw [firstOcc_eq_r0 (q := w + 1) (d := t - 1) (by omega) (by omega) (by omega) (by omega),
        firstOcc_eq_r0 (q := w + 1) (d := t + 2) (by omega) (by omega) (by omega) hv']
    rw [if_pos (by omega), if_neg (by omega)]
    have hc : 2 ^ (2 * (w + 1) - 1) - 1 < 2 ^ (2 * (w + 1) - 1) := by
      have : 1 ≤ 2 ^ (2 * (w + 1) - 1) := Nat.one_le_two_pow; omega
    have hlt := prefixBits_strictMono (q := w + 1) (k1 := (t - 1 + 1) / 2)
      (k2 := (t + 2 + 1) / 2) (by omega) (by omega)
    simpa using shift_lt (d := 0) hlt hc
  by_cases h2 : t = 2 * (w + 1)
  · subst h2
    have hv' : v = 4 * ((w + 1) * (w + 1)) + 2 * (w + 1) + 2 := by omega
    refine firstOcc_diff (L1 := 4 * (w + 1)) (L2 := 4 * (w + 1) + 1) (by omega)
        (by omega) (by omega) ?_ ?_
    · exact sqrt_eq_of_maxVal (by omega)
        (by rw [maxVal_4q_sub1 (by omega)]; omega)
        (by rw [maxVal_0]; omega)
    · exact sqrt_eq_of_maxVal (by omega)
        (by rw [show 4 * (w + 1) + 1 - 1 = 4 * (w + 1) by omega, maxVal_0]; omega)
        (by rw [maxVal_1]; omega)
  by_cases h3 : t = 4 * (w + 1)
  · subst h3
    have hv' : v = 4 * ((w + 1) * (w + 1)) + 2 * (w + 1) + (2 * (w + 1) + 1) := by omega
    rw [firstOcc_eq_r1 (q := w + 1) (d := 2 * (w + 1) - 1) (by omega) (by omega) (by omega),
        firstOcc_eq_r1 (q := w + 1) (d := 2 * (w + 1) + 1) (by omega) (by omega) hv']
    rw [if_neg (by omega), if_pos (by omega), if_pos rfl]
    have hk : (2 * (w + 1) - 1 + 1) / 2 = w + 1 := by omega
    rw [hk, prefixBits_self]
    have e1 : 2 * alt (w + 1) * 2 ^ (2 * (w + 1)) = alt (w + 1) * 2 ^ (2 * (w + 1) + 1) := by ring
    rw [e1]
    have hlt : 2 ^ (2 * (w + 1) - 1) < 2 ^ (2 * (w + 1) + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hpos : 1 ≤ 2 ^ (2 * (w + 1) - 1) := Nat.one_le_two_pow
    omega
  · have hv' : v = 4 * ((w + 1) * (w + 1)) + 2 * (w + 1) + (t + 2 - 2 * (w + 1)) := by omega
    rw [firstOcc_eq_r1 (q := w + 1) (d := t - 1 - 2 * (w + 1)) (by omega) (by omega) (by omega),
        firstOcc_eq_r1 (q := w + 1) (d := t + 2 - 2 * (w + 1)) (by omega) (by omega) hv']
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    have hc : 2 ^ (2 * (w + 1) - 1) - 1 < 2 ^ (2 * (w + 1)) := by
      have : 2 ^ (2 * (w + 1) - 1) ≤ 2 ^ (2 * (w + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ 2 ^ (2 * (w + 1) - 1) := Nat.one_le_two_pow; omega
    have hlt := prefixBits_strictMono (q := w + 1)
      (k1 := (t - 1 - 2 * (w + 1) + 1) / 2)
      (k2 := (t + 2 - 2 * (w + 1) + 1) / 2) (by omega) (by omega)
    simpa using shift_lt (d := 0) hlt hc

lemma cmp_c {q t v : ℕ} (h : 4 * q + 1 ≤ t) (h' : t ≤ 8 * q + 2)
    (hv : v = 4 * (q * q) + t + 1 ∧ t ≤ 8 * q + 1 ∨ v = 4 * (q * q) + t + 2 ∧ t = 8 * q + 2) :
    firstOcc (4 * (q * q) + t) < firstOcc v := by
  by_cases h1 : t = 4 * q + 1
  · subst h1
    have hv' : v = 4 * (q * q) + 4 * q + 2 := by omega
    refine firstOcc_diff (L1 := 4 * q + 1) (L2 := 4 * q + 2) (by omega) (by omega) (by omega) ?_ ?_
    · exact sqrt_eq_of_maxVal (by omega)
        (by rw [show 4 * q + 1 - 1 = 4 * q by omega, maxVal_0]; omega)
        (by rw [maxVal_1]; omega)
    · exact sqrt_eq_of_maxVal (by omega)
        (by rw [show 4 * q + 2 - 1 = 4 * q + 1 by omega, maxVal_1]; omega)
        (by rw [maxVal_2]; omega)
  by_cases h2 : t ≤ 6 * q + 1
  · have hv' : v = 4 * (q * q) + 4 * q + 1 + (t - 4 * q) := by omega
    rw [firstOcc_eq_r2 (q := q) (d := t - 4 * q - 1) (by omega) (by omega) (by omega),
        firstOcc_eq_r2 (q := q) (d := t - 4 * q) (by omega) (by omega) hv']
    by_cases htop : t = 6 * q + 1
    · subst htop
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hk : (6 * q + 1 - 4 * q - 1 + 1) / 2 = q := by omega
      rw [hk, prefixBits_self]
      simp only [alt]
      have e3 : (4 * alt q + 2) * 2 ^ (2 * q) = 2 * alt q * 2 ^ (2 * q + 1) + 2 ^ (2 * q + 1) := by
        ring
      have hpos : 1 ≤ 2 ^ (2 * q + 1) := Nat.one_le_two_pow
      rw [e3]; omega
    · by_cases hpar : t % 2 = 0
      · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        have hk : (t - 4 * q - 1 + 1) / 2 = (t - 4 * q + 1) / 2 := by omega
        rw [hk]
        have hp2 : 2 ≤ 2 ^ (2 * q + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (2 * q + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hc : 2 ^ (2 * q + 1) - 1 < 2 ^ (2 * q + 1) := by
          have : 1 ≤ 2 ^ (2 * q + 1) := Nat.one_le_two_pow; omega
        have hlt := prefixBits_strictMono (q := q)
          (k1 := (t - 4 * q - 1 + 1) / 2)
          (k2 := (t - 4 * q + 1) / 2) (by omega) (by omega)
        simpa using shift_lt (d := 0) hlt hc
  by_cases h4 : t = 6 * q + 2
  · subst h4
    have hv' : 4 * (q * q) + 6 * q + 2 < v ∧ v ≤ 4 * (q * q) + 8 * q + 4 := by omega
    refine firstOcc_diff (L1 := 4 * q + 2) (L2 := 4 * q + 3) (by omega) (by omega) (by omega) ?_ ?_
    · exact sqrt_eq_of_maxVal (by omega)
        (by rw [show 4 * q + 2 - 1 = 4 * q + 1 by omega, maxVal_1]; omega)
        (by rw [maxVal_2]; omega)
    · exact sqrt_eq_of_maxVal (by omega)
        (by rw [show 4 * q + 3 - 1 = 4 * q + 2 by omega, maxVal_2]; omega)
        (by rw [maxVal_3]; omega)
  · by_cases htop : t = 8 * q + 2
    · subst htop
      have hv' : v = 4 * (q * q) + 6 * q + 2 + (2 * q + 2) := by omega
      rw [firstOcc_eq_r3 (q := q) (d := 2 * q) (by omega) (by omega) (by omega),
          firstOcc_eq_r3 (q := q) (d := 2 * q + 2) (by omega) (by omega) hv']
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      have hk : (2 * q + 1) / 2 = q := by omega
      rw [hk, prefixBits_self]
      simp only [alt]
      have e1 : 2 * alt q * 2 ^ (2 * q + 2) = 4 * alt q * 2 ^ (2 * q + 1) := by ring
      have hpos : 0 < 2 ^ (2 * q + 1) := by positivity
      linarith
    · have hv' : v = 4 * (q * q) + 6 * q + 2 + (t - 6 * q - 1) := by omega
      rw [firstOcc_eq_r3 (q := q) (d := t - 6 * q - 2) (by omega) (by omega) (by omega),
          firstOcc_eq_r3 (q := q) (d := t - 6 * q - 1) (by omega) (by omega) hv']
      by_cases hpar : t % 2 = 1
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hk : (t - 6 * q - 2 + 1) / 2 = (t - 6 * q - 1 + 1) / 2 := by omega
        rw [hk]
        have hpos : 1 ≤ 2 ^ (2 * q + 1) := Nat.one_le_two_pow
        omega
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hc : 2 ^ (2 * q + 1) < 2 ^ (2 * q + 2) := by
          have : 2 ^ (2 * q + 2) = 2 * 2 ^ (2 * q + 1) := by ring
          have : 0 < 2 ^ (2 * q + 1) := by positivity
          omega
        have hlt := prefixBits_strictMono (q := q)
          (k1 := (t - 6 * q - 2 + 1) / 2)
          (k2 := (t - 6 * q - 1 + 1) / 2) (by omega) (by omega)
        exact shift_lt hlt hc

lemma cmp_e (q : ℕ) :
    firstOcc (4 * (q * q) + (8 * q + 3) + 1) < firstOcc (4 * (q * q) + (8 * q + 3)) := by
  rw [firstOcc_eq_r3 (q := q) (d := 2 * q + 2) (by omega) (by omega) (by omega),
      firstOcc_eq_r3 (q := q) (d := 2 * q + 1) (by omega) (by omega) (by omega)]
  rw [if_neg (by omega), if_pos rfl, if_pos rfl]
  have hp2 : 2 ≤ 2 ^ (2 * q + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * q + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma swapEnd_sq (q : ℕ) : swapEnd (4 * (q * q) + (8 * q + 4)) := by
  have := (swapEnd_iff (q := q + 1) (t := 0) (by omega)).2 ⟨rfl, by omega, by positivity⟩
  convert this using 1; ring

lemma mono : StrictMono (firstOcc ∘ perm) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [Function.comp]
  obtain ⟨q, t, rfl, ht⟩ := block n
  have s0 := swapEnd_iff ht
  by_cases h1 : t = 8 * q + 3
  · subst h1
    have s1 : swapEnd (4 * (q * q) + (8 * q + 3) + 1) := swapEnd_sq q
    have s2 : ¬ swapEnd (4 * (q * q) + (8 * q + 3)) := by rw [s0]; omega
    have a1 : perm (4 * (q * q) + (8 * q + 3)) = 4 * (q * q) + (8 * q + 3) + 1 := by
      simp only [perm, s1, s2, if_true, if_false]
    have a2 : perm (4 * (q * q) + (8 * q + 3) + 1) = 4 * (q * q) + (8 * q + 3) := by
      simp only [perm, s1, if_true, Nat.add_sub_cancel]
    rw [a1, a2]; exact cmp_e q
  have s1 := swapEnd_iff (q := q) (t := t + 1) (by omega)
  rw [← add_assoc] at s1
  by_cases h2 : t = 8 * q + 2
  · subst h2
    have s2 : swapEnd (4 * (q * q) + (8 * q + 2) + 1 + 1) := swapEnd_sq q
    have s0' : ¬ swapEnd (4 * (q * q) + (8 * q + 2)) := by rw [s0]; omega
    have s1' : ¬ swapEnd (4 * (q * q) + (8 * q + 2) + 1) := by rw [s1]; omega
    have a1 : perm (4 * (q * q) + (8 * q + 2)) = 4 * (q * q) + (8 * q + 2) := by
      simp only [perm, s0', s1', if_false]
    have a2 : perm (4 * (q * q) + (8 * q + 2) + 1) = 4 * (q * q) + (8 * q + 2) + 2 := by
      simp only [perm, s1', s2, if_true, if_false]
    rw [a1, a2]; exact cmp_c (by omega) (by omega) (by omega)
  have s2 := swapEnd_iff (q := q) (t := t + 2) (by omega)
  rw [show 4 * (q * q) + (t + 2) = 4 * (q * q) + t + 1 + 1 by ring] at s2
  by_cases h3 : 4 * q + 1 ≤ t
  · have s0' : ¬ swapEnd (4 * (q * q) + t) := by rw [s0]; omega
    have s1' : ¬ swapEnd (4 * (q * q) + t + 1) := by rw [s1]; omega
    have s2' : ¬ swapEnd (4 * (q * q) + t + 1 + 1) := by rw [s2]; omega
    have a1 : perm (4 * (q * q) + t) = 4 * (q * q) + t := by simp only [perm, s0', s1', if_false]
    have a2 : perm (4 * (q * q) + t + 1) = 4 * (q * q) + t + 1 := by
      simp only [perm, s1', s2', if_false]
    rw [a1, a2]; exact cmp_c (by omega) (by omega) (by omega)
  by_cases h4 : t % 2 = 1
  · have s0' : ¬ swapEnd (4 * (q * q) + t) := by rw [s0]; omega
    have s1' : swapEnd (4 * (q * q) + t + 1) := by rw [s1]; omega
    have a1 : perm (4 * (q * q) + t) = 4 * (q * q) + t + 1 := by
      simp only [perm, s0', s1', if_true, if_false]
    have a2 : perm (4 * (q * q) + t + 1) = 4 * (q * q) + t := by
      simp only [perm, s1', if_true, Nat.add_sub_cancel]
    rw [a1, a2]; exact cmp_a h4 (by omega)
  have s1' : ¬ swapEnd (4 * (q * q) + t + 1) := by rw [s1]; omega
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have : t = 0 := by omega
    subst this
    have s0' : ¬ swapEnd (4 * (0 * 0) + 0) := by rw [s0]; omega
    have s2' : ¬ swapEnd (4 * (0 * 0) + 0 + 1 + 1) := by rw [s2]; omega
    have a1 : perm (4 * (0 * 0) + 0) = 0 := by simp only [perm, s0', s1', if_false]
    have a2 : perm (4 * (0 * 0) + 0 + 1) = 1 := by simp only [perm, s1', s2', if_false]
    rw [a1, a2]
    decide
  · have hqq : 0 < q * q := Nat.mul_pos hq hq
    have s0' : swapEnd (4 * (q * q) + t) := by rw [s0]; omega
    have a1 : perm (4 * (q * q) + t) = 4 * (q * q) + t - 1 := by simp only [perm, s0', if_true]
    rw [a1]
    by_cases h5 : t = 4 * q
    · have s2' : ¬ swapEnd (4 * (q * q) + t + 1 + 1) := by rw [s2]; omega
      have a2 : perm (4 * (q * q) + t + 1) = 4 * (q * q) + t + 1 := by
        simp only [perm, s1', s2', if_false]
      rw [a2]; exact cmp_b (by omega) (by omega) hq (by omega)
    · have s2' : swapEnd (4 * (q * q) + t + 1 + 1) := by rw [s2]; omega
      have a2 : perm (4 * (q * q) + t + 1) = 4 * (q * q) + t + 2 := by
        simp only [perm, s1', s2', if_true, if_false]
      rw [a2]; exact cmp_b (by omega) (by omega) hq (by omega)

end OMA.P_oeis_a227183_c3

open OMA.P_oeis_a227183_c3 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227183_c3.main := by
  refine ⟨part_card, last_occ, firstOcc_least, firstOcc_width, perm, mono, perm_inv, ?_⟩
  intro n
  refine ⟨fun h => by simp [perm, h], fun h => ?_, fun h h' => by simp [perm, h, h']⟩
  have h2 : ¬ OMA.S_oeis_a227183_c3.swapEnd n := fun h2 => by
    have := swapEnd_even h2
    have := swapEnd_even h
    omega
  simp [perm, h, h2]
