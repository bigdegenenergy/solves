import OMAStatements.S_mo_235798_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_235798_c2

namespace OMA.P_mo_235798_c2

open scoped Classical

/-- Recursive finite-difference table for a block ending at `n + r`. -/
def delta : ℕ → ℕ → ℤ
  | _, 0 => 1
  | n, r + 1 => -((n + 2 : ℤ)) * delta (n + 1) r

lemma delta_eq (n r : ℕ) :
    (delta n r : ℚ) = (-1 : ℚ) ^ r * ((n + r + 1).factorial : ℚ) / ((n + 1).factorial : ℚ) := by
  induction r generalizing n with
  | zero =>
    simp only [delta, pow_zero, add_zero, one_mul, Int.cast_one]
    have hpos : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (div_self hpos).symm
  | succ r ih =>
    simp only [delta, Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
    rw [ih (n + 1)]
    have hfac : (n + 1 + 1).factorial = (n + 2) * (n + 1).factorial := by
      simpa [add_assoc] using Nat.factorial_succ (n + 1)
    have hfac' : (n + 1 + r + 1) = n + (r + 1) + 1 := by omega
    rw [hfac', hfac, Nat.cast_mul]
    have h1 : ((n + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    rw [pow_succ]
    field_simp [h1, h2]

/-- Alternating harmonic binomial sum equals the beta rational value. -/
def betaSum (n t : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (t + 1), (-1 : ℚ) ^ j * (t.choose j : ℚ) / ((n + j + 1 : ℕ) : ℚ)

lemma betaSum_succ (n t : ℕ) : betaSum n (t + 1) = betaSum n t - betaSum (n + 1) t := by
  unfold betaSum
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, add_zero]
  have hsplit :
      ∑ k ∈ Finset.range (t + 1),
        (-1 : ℚ) ^ (k + 1) * ((t + 1).choose (k + 1) : ℚ) / ((n + (k + 1) + 1 : ℕ) : ℚ)
      = (∑ k ∈ Finset.range (t + 1),
          (-1 : ℚ) ^ (k + 1) * (t.choose (k + 1) : ℚ) / ((n + (k + 1) + 1 : ℕ) : ℚ))
      + (∑ k ∈ Finset.range (t + 1),
          (-1 : ℚ) ^ (k + 1) * (t.choose k : ℚ) / ((n + (k + 1) + 1 : ℕ) : ℚ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [hsplit]
  have hfirst :
      (∑ k ∈ Finset.range (t + 1),
        (-1 : ℚ) ^ (k + 1) * (t.choose (k + 1) : ℚ) / ((n + (k + 1) + 1 : ℕ) : ℚ))
      + 1 / ((n + 1 : ℕ) : ℚ)
      = ∑ j ∈ Finset.range (t + 1), (-1 : ℚ) ^ j * (t.choose j : ℚ) / ((n + j + 1 : ℕ) : ℚ) := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, add_zero]
    rw [Finset.sum_range_succ]
    simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self t), Nat.cast_zero, mul_zero, zero_div,
      add_zero]
  have hsecond :
      ∑ k ∈ Finset.range (t + 1),
        (-1 : ℚ) ^ (k + 1) * (t.choose k : ℚ) / ((n + (k + 1) + 1 : ℕ) : ℚ)
      = - ∑ k ∈ Finset.range (t + 1),
        (-1 : ℚ) ^ k * (t.choose k : ℚ) / ((n + 1 + k + 1 : ℕ) : ℚ) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hidx : n + (k + 1) + 1 = n + 1 + k + 1 := by omega
    rw [hidx, pow_succ]
    ring
  linarith [hfirst, hsecond]

lemma betaSum_eq (n t : ℕ) :
    betaSum n t = (t.factorial : ℚ) * (n.factorial : ℚ) / ((n + t + 1).factorial : ℚ) := by
  induction t generalizing n with
  | zero =>
    unfold betaSum
    simp [Nat.factorial_succ]
    have h2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h2]
  | succ t ih =>
    rw [betaSum_succ, ih n, ih (n + 1)]
    have hfn : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have hft : (t + 1).factorial = (t + 1) * t.factorial := Nat.factorial_succ t
    have hfnt : (n + (t + 1) + 1).factorial = (n + t + 2) * (n + t + 1).factorial := by
      have h : n + (t + 1) + 1 = (n + t + 1) + 1 := by omega
      rw [h, Nat.factorial_succ]
    have hidx : n + 1 + t + 1 = n + (t + 1) + 1 := by omega
    rw [hidx, hfn, hft, hfnt]
    push_cast
    have hd : ((n + t + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd2 : ((n + t + 2 : ℚ)) ≠ 0 := by positivity
    field_simp [hd, hd2]
    ring

lemma weighted_delta_sum (a t : ℕ) :
    ∑ j ∈ Finset.range (t + 1),
      (t.choose j : ℚ) * ((a + j).factorial : ℚ) * (delta (a + j) (t - j) : ℚ)
    = (-1 : ℚ) ^ t * (t.factorial : ℚ) * (a.factorial : ℚ) := by
  have hterm : ∀ j ∈ Finset.range (t + 1),
      (t.choose j : ℚ) * ((a + j).factorial : ℚ) * (delta (a + j) (t - j) : ℚ)
      = (-1 : ℚ) ^ t * ((a + t + 1).factorial : ℚ) *
        ((-1 : ℚ) ^ j * (t.choose j : ℚ) / ((a + j + 1 : ℕ) : ℚ)) := by
    intro j hj
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [delta_eq (a + j) (t - j)]
    have hidx : a + j + (t - j) + 1 = a + t + 1 := by omega
    rw [hidx, Nat.factorial_succ (a + j), Nat.cast_mul]
    have hpow : (-1 : ℚ) ^ (t - j) = (-1 : ℚ) ^ t * (-1 : ℚ) ^ j := by
      have ht : t = (t - j) + j := by omega
      conv_rhs => rw [ht, pow_add]
      have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
        rw [← mul_pow]
        norm_num
      rw [mul_assoc, hsq, mul_one]
    rw [hpow]
    have hf : ((a + j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp : ((a + j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hf, hp]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  change (-1 : ℚ) ^ t * ((a + t + 1).factorial : ℚ) * betaSum a t = _
  rw [betaSum_eq a t]
  have hd : ((a + t + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hd]

/-- Multiplicity specification: `none` denotes countably infinite (`ℕ`),
    `some d` denotes `Fin d.toNat` in `X` and `Fin (-d).toNat` in `Y`. -/
def val (n : ℕ) : Option ℤ :=
  if n < 2 then none
  else
    let m := Nat.log 2 n - 1
    if n ≤ 2 ^ (m + 1) + m then some (delta n (2 ^ (m + 1) + m - n))
    else none

lemma nat_add_one_lt_two_pow (m : ℕ) : m + 1 < 2 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    omega

lemma val_block (t j : ℕ) (hj : j ≤ t) :
    val (2 ^ (t + 1) + j) = some (delta (2 ^ (t + 1) + j) (t - j)) := by
  have hlt : t + 1 < 2 ^ (t + 1) := nat_add_one_lt_two_pow t
  have hge2 : 2 ≤ 2 ^ (t + 1) + j := by
    have : 2 ≤ 2 ^ (t + 1) := Nat.le_self_pow (by omega) 2
    omega
  have hlog : Nat.log 2 (2 ^ (t + 1) + j) = t + 1 := by
    apply Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩) |>.mpr
    constructor
    · omega
    · have : 2 ^ (t + 1 + 1) = 2 ^ (t + 1) + 2 ^ (t + 1) := by ring
      omega
  unfold val
  rw [if_neg (by omega)]
  dsimp only
  rw [hlog]
  simp only [Nat.add_sub_cancel]
  rw [if_pos (by omega)]
  congr 2
  omega

lemma val_zero : val 0 = none := by simp [val]

lemma val_step_eq (n : ℕ) (d0 d1 : ℤ) (h0 : val n = some d0) (h1 : val (n + 1) = some d1) :
    d0 + ((n + 2 : ℕ) : ℤ) * d1 = 0 := by
  unfold val at h0 h1
  by_cases hn0 : n < 2
  · simp [hn0] at h0
  rw [if_neg hn0] at h0
  dsimp only at h0
  by_cases hle0 : n ≤ 2 ^ (Nat.log 2 n - 1 + 1) + (Nat.log 2 n - 1)
  swap
  · simp [hle0] at h0
  rw [if_pos hle0] at h0
  by_cases hn1 : n + 1 < 2
  · omega
  rw [if_neg hn1] at h1
  dsimp only at h1
  by_cases hle1 : n + 1 ≤ 2 ^ (Nat.log 2 (n + 1) - 1 + 1) + (Nat.log 2 (n + 1) - 1)
  swap
  · simp [hle1] at h1
  rw [if_pos hle1] at h1
  set m := Nat.log 2 n - 1
  have hlog0 : Nat.log 2 n = m + 1 := by
    have : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have hlo : 2 ^ (m + 1) ≤ n := by
    rw [← hlog0]
    exact Nat.pow_log_le_self 2 (by omega)
  have hlt : m + 1 < 2 ^ (m + 1) := nat_add_one_lt_two_pow m
  have hlog1 : Nat.log 2 (n + 1) = m + 1 := by
    apply Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩) |>.mpr
    constructor
    · omega
    · have : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
      omega
  have hm1 : Nat.log 2 (n + 1) - 1 = m := by omega
  simp only [Option.some.injEq] at h0 h1
  rw [hm1] at hle1 h1
  have hsub : 2 ^ (m + 1) + m - n = (2 ^ (m + 1) + m - (n + 1)) + 1 := by omega
  rw [← h0, ← h1, hsub, delta]
  push_cast
  ring

def multC (n : ℕ) : Type :=
  match val n with
  | none => ℕ
  | some d => Fin d.toNat

def multD (n : ℕ) : Type :=
  match val n with
  | none => ℕ
  | some d => Fin (-d).toNat

instance instCountableMultC (n : ℕ) : Countable (multC n) := by
  unfold multC
  cases val n with
  | none => infer_instance
  | some d => infer_instance

instance instCountableMultD (n : ℕ) : Countable (multD n) := by
  unfold multD
  cases val n with
  | none => infer_instance
  | some d => infer_instance

def shiftMult (M : ℕ → Type) : ℕ → Type
  | 0 => PEmpty
  | n + 1 => M n

lemma equiv_nat_of_infinite_countable (α : Type) [Infinite α] [Countable α] :
    Nonempty (α ≃ ℕ) := by
  let _ : Encodable α := Encodable.ofCountable α
  let h1 : α ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  let h2 : ℕ ↪ α := Infinite.natEmbedding α
  exact Function.Embedding.antisymm h1 h2

lemma equiv_step (n : ℕ) :
    Nonempty (((multC (n + 1) × Fin (n + 2)) ⊕ multC n) ≃
              ((multD (n + 1) × Fin (n + 2)) ⊕ multD n)) := by
  cases h1 : val (n + 1) with
  | none =>
    have hc : multC (n + 1) = ℕ := by simp [multC, h1]
    have hd : multD (n + 1) = ℕ := by simp [multD, h1]
    have : Infinite ((multC (n + 1) × Fin (n + 2)) ⊕ multC n) := by
      rw [hc]
      exact Infinite.of_injective (fun k : ℕ => Sum.inl (k, (0 : Fin (n + 2)))) (by intro a b h; simpa using h)
    have : Infinite ((multD (n + 1) × Fin (n + 2)) ⊕ multD n) := by
      rw [hd]
      exact Infinite.of_injective (fun k : ℕ => Sum.inl (k, (0 : Fin (n + 2)))) (by intro a b h; simpa using h)
    have ⟨e1⟩ := equiv_nat_of_infinite_countable ((multC (n + 1) × Fin (n + 2)) ⊕ multC n)
    have ⟨e2⟩ := equiv_nat_of_infinite_countable ((multD (n + 1) × Fin (n + 2)) ⊕ multD n)
    exact ⟨e1.trans e2.symm⟩
  | some d1 =>
    cases h0 : val n with
    | none =>
      have hc : multC n = ℕ := by simp [multC, h0]
      have hd : multD n = ℕ := by simp [multD, h0]
      have : Infinite ((multC (n + 1) × Fin (n + 2)) ⊕ multC n) := by
        rw [hc]
        exact Infinite.of_injective (fun k : ℕ => Sum.inr k) (by intro a b h; simpa using h)
      have : Infinite ((multD (n + 1) × Fin (n + 2)) ⊕ multD n) := by
        rw [hd]
        exact Infinite.of_injective (fun k : ℕ => Sum.inr k) (by intro a b h; simpa using h)
      have ⟨e1⟩ := equiv_nat_of_infinite_countable ((multC (n + 1) × Fin (n + 2)) ⊕ multC n)
      have ⟨e2⟩ := equiv_nat_of_infinite_countable ((multD (n + 1) × Fin (n + 2)) ⊕ multD n)
      exact ⟨e1.trans e2.symm⟩
    | some d0 =>
      have hc1 : multC (n + 1) = Fin d1.toNat := by simp [multC, h1]
      have hc0 : multC n = Fin d0.toNat := by simp [multC, h0]
      have hd1 : multD (n + 1) = Fin (-d1).toNat := by simp [multD, h1]
      have hd0 : multD n = Fin (-d0).toNat := by simp [multD, h0]
      rw [hc1, hc0, hd1, hd0]
      have heqZ : d0 + ((n + 2 : ℕ) : ℤ) * d1 = 0 := val_step_eq n d0 d1 h0 h1
      have hd1' : (d1.toNat : ℤ) - ((-d1).toNat : ℤ) = d1 := by omega
      have hd0' : (d0.toNat : ℤ) - ((-d0).toNat : ℤ) = d0 := by omega
      have hcardZ : ((d1.toNat * (n + 2) + d0.toNat : ℕ) : ℤ)
          = (((-d1).toNat * (n + 2) + (-d0).toNat : ℕ) : ℤ) := by
        push_cast at heqZ ⊢
        nlinarith [heqZ, hd1', hd0']
      have hcard : d1.toNat * (n + 2) + d0.toNat = (-d1).toNat * (n + 2) + (-d0).toNat :=
        Int.ofNat.inj hcardZ
      refine ⟨Fintype.equivOfCardEq ?_⟩
      simp [hcard]

noncomputable def coeffEquiv (n : ℕ) :
    ((multC n × Fin (n + 1)) ⊕ shiftMult multC n) ≃
    ((multD n × Fin (n + 1)) ⊕ shiftMult multD n) := by
  cases n with
  | zero =>
    have hc : multC 0 = ℕ := by simp [multC, val_zero]
    have hd : multD 0 = ℕ := by simp [multD, val_zero]
    change ((multC 0 × Fin 1) ⊕ PEmpty) ≃ ((multD 0 × Fin 1) ⊕ PEmpty)
    rw [hc, hd]
  | succ n =>
    exact (equiv_step n).some

abbrev Carrier (M : ℕ → Type) : Type := Σ n : ℕ, M n × (Fin n ↪ ℕ)

def mkFM (M : ℕ → Type) : FM (Carrier M) where
  act g x := ⟨x.1, x.2.1, x.2.2.trans g.toEmbedding⟩
  one_act x := by
    cases x with | mk n p =>
    cases p with | mk m f =>
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq]
    ext i
    rfl
  mul_act g h x := by
    cases x with | mk n p =>
    cases p with | mk m f =>
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq]
    ext i
    rfl
  supported x := by
    cases x with | mk n p =>
    cases p with | mk m f =>
    refine ⟨Finset.univ.image f, fun g hg => ?_⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq]
    ext i
    exact hg (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i))

/-- Extend an embedding `f : Fin n ↪ ℕ` by a fresh element `a ∉ range f`. -/
def snocEmb {n : ℕ} (f : Fin n ↪ ℕ) (a : ℕ) (ha : ∀ i, f i ≠ a) : Fin (n + 1) ↪ ℕ :=
  ⟨Fin.lastCases a f, by
    intro x y
    refine Fin.lastCases ?_ (fun i => ?_) x
    · refine Fin.lastCases (fun _ => rfl) (fun j hxy => ?_) y
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
      exact absurd hxy.symm (ha j)
    · refine Fin.lastCases (fun hxy => ?_) (fun j hxy => ?_) y
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
      exact absurd hxy (ha i)
      simp only [Fin.lastCases_castSucc] at hxy
      exact congrArg Fin.castSucc (f.injective hxy)⟩

/-- Equivariant decomposition of `Carrier M × (Fin 1 ⊕ ℕ)`. -/
noncomputable def timesOneEquiv (M : ℕ → Type) :
    Carrier M × (Fin 1 ⊕ ℕ) ≃
    Σ n : ℕ, ((M n × Fin (n + 1)) ⊕ shiftMult M n) × (Fin n ↪ ℕ) where
  toFun p :=
    match p.2 with
    | Sum.inl _ => ⟨p.1.1, Sum.inl (p.1.2.1, Fin.last p.1.1), p.1.2.2⟩
    | Sum.inr a =>
      if h : ∃ i : Fin p.1.1, p.1.2.2 i = a then
        ⟨p.1.1, Sum.inl (p.1.2.1, (h.choose).castSucc), p.1.2.2⟩
      else
        ⟨p.1.1 + 1, Sum.inr p.1.2.1, snocEmb p.1.2.2 a (fun i hi => h ⟨i, hi⟩)⟩
  invFun q :=
    match q.1, q.2.1, q.2.2 with
    | n, Sum.inl (m, j), f =>
      Fin.lastCases (⟨n, m, f⟩, Sum.inl 0) (fun i => (⟨n, m, f⟩, Sum.inr (f i))) j
    | 0, Sum.inr m, _ => nomatch m
    | n + 1, Sum.inr m, f =>
      (⟨n, m, Fin.castSuccEmb.trans f⟩, Sum.inr (f (Fin.last n)))
  left_inv p := by
    rcases p with ⟨⟨n, m, f⟩, x⟩
    cases x with
    | inl z =>
      have hz : z = 0 := Subsingleton.elim z 0
      subst hz
      simp
    | inr a =>
      dsimp only
      by_cases h : ∃ i : Fin n, f i = a
      · rw [dif_pos h]
        dsimp only
        rw [Fin.lastCases_castSucc]
        simp [h.choose_spec]
      · rw [dif_neg h]
        simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
        refine ⟨by ext i; change Fin.lastCases a f i.castSucc = f i; simp,
                congrArg Sum.inr (by change Fin.lastCases a f (Fin.last n) = a; simp)⟩
  right_inv q := by
    rcases q with ⟨n, s, f⟩
    cases s with
    | inl mj =>
      rcases mj with ⟨m, j⟩
      refine Fin.lastCases ?_ (fun i => ?_) j
      · dsimp only
        rw [Fin.lastCases_last]
      · dsimp only
        rw [Fin.lastCases_castSucc]
        dsimp only
        have h : ∃ k : Fin n, f k = f i := ⟨i, rfl⟩
        rw [dif_pos h]
        have hk : h.choose = i := f.injective h.choose_spec
        rw [hk]
    | inr m =>
      cases n with
      | zero => exact nomatch m
      | succ n =>
        dsimp only
        have hnot : ¬ ∃ i : Fin n, (Fin.castSuccEmb.trans f) i = f (Fin.last n) := by
          rintro ⟨i, hi⟩
          have := f.injective hi
          exact (Fin.castSucc_lt_last i).ne this
        rw [dif_neg hnot]
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq]
        ext x
        refine Fin.lastCases ?_ (fun i => ?_) x
        · change Fin.lastCases (f (Fin.last n)) (⇑(Fin.castSuccEmb.trans f)) (Fin.last n) = f (Fin.last n)
          simp
        · change Fin.lastCases (f (Fin.last n)) (⇑(Fin.castSuccEmb.trans f)) i.castSucc = f i.castSucc
          simp

lemma timesOneEquiv_equivariant (M : ℕ → Type) (g : G) (p : Carrier M × (Fin 1 ⊕ ℕ)) :
    timesOneEquiv M (timesAtoms (mkFM M) 1 g p) =
    let q := timesOneEquiv M p
    ⟨q.1, q.2.1, q.2.2.trans g.toEmbedding⟩ := by
  rcases p with ⟨⟨n, m, f⟩, x⟩
  cases x with
  | inl z =>
    simp [timesOneEquiv, timesAtoms, mkFM]
  | inr a =>
    dsimp only [timesOneEquiv, timesAtoms, mkFM, Prod.map_apply, Sum.map_inr,
      Equiv.toEmbedding_apply, Function.comp_apply, Equiv.coe_fn_mk]
    have hiff : (∃ i : Fin n, g (f i) = g a) ↔ (∃ i : Fin n, f i = a) := by
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, g.injective hi⟩
      · rintro ⟨i, hi⟩; exact ⟨i, congrArg g hi⟩
    by_cases h : ∃ i : Fin n, f i = a
    · have hg : ∃ i : Fin n, (f.trans g.toEmbedding) i = g a := by simpa using hiff.mpr h
      rw [dif_pos hg, dif_pos h]
      have hch : hg.choose = h.choose := by
        have hspec := hg.choose_spec
        simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply] at hspec
        exact f.injective (g.injective (hspec.trans (congrArg g h.choose_spec.symm)))
      simp
    · have hg : ¬ ∃ i : Fin n, (f.trans g.toEmbedding) i = g a := by simpa using (fun x => h (hiff.mp x))
      rw [dif_neg hg, dif_neg h]
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq]
      ext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · change Fin.lastCases (g a) (⇑(f.trans g.toEmbedding)) (Fin.last n) =
          g (Fin.lastCases a f (Fin.last n))
        simp
      · change Fin.lastCases (g a) (⇑(f.trans g.toEmbedding)) i.castSucc =
          g (Fin.lastCases a f i.castSucc)
        simp

lemma equipotent_timesOne :
    Equipotent (timesAtoms (mkFM multC) 1) (timesAtoms (mkFM multD) 1) := by
  let eMid :
      (Σ n : ℕ, ((multC n × Fin (n + 1)) ⊕ shiftMult multC n) × (Fin n ↪ ℕ)) ≃
      (Σ n : ℕ, ((multD n × Fin (n + 1)) ⊕ shiftMult multD n) × (Fin n ↪ ℕ)) :=
    Equiv.sigmaCongrRight (fun n => Equiv.prodCongr (coeffEquiv n) (Equiv.refl _))
  refine ⟨(timesOneEquiv multC).trans (eMid.trans (timesOneEquiv multD).symm), ∅, ?_⟩
  intro g _ p
  apply (timesOneEquiv multD).injective
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [timesOneEquiv_equivariant multC g p]
  rw [timesOneEquiv_equivariant multD g ((timesOneEquiv multD).symm (eMid (timesOneEquiv multC p)))]
  have hcancel := (timesOneEquiv multD).apply_symm_apply (eMid (timesOneEquiv multC p))
  dsimp only
  rw [hcancel]
  simp only [eMid, Equiv.sigmaCongrRight_apply, Equiv.prodCongr_apply,
    Equiv.refl_apply, Prod.map_apply]
  rfl

/-- Support outside `s` is preserved by any `s`-equivariant bijection. -/
lemma free_supp_subset {M N : ℕ → Type} (e : Carrier M ≃ Carrier N) (s : Finset ℕ)
    (he : ∀ g, Fixes s g → ∀ x, e ((mkFM M).act g x) = (mkFM N).act g (e x))
    (x : Carrier M) :
    (Finset.univ.image (e x).2.2) \ s ⊆ (Finset.univ.image x.2.2) \ s := by
  intro p hp
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and] at hp ⊢
  rcases hp with ⟨⟨i, hi⟩, hps⟩
  refine ⟨?_, hps⟩
  by_contra hnp
  let avoid : Finset ℕ := s ∪ Finset.univ.image x.2.2 ∪ Finset.univ.image (e x).2.2
  have ⟨q, hq⟩ := Infinite.exists_notMem_finset avoid
  have hqs : q ∉ s := fun h => hq (by simp [avoid, h])
  have hqx : ∀ j : Fin x.1, x.2.2 j ≠ q := fun j hj =>
    hq (by simp only [avoid, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
           exact Or.inl (Or.inr ⟨j, hj⟩))
  let g : G := Equiv.swap p q
  have hgs : Fixes s g := by
    intro r hr
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hps (h ▸ hr)) (fun h => hqs (h ▸ hr))
  have hgx : (mkFM M).act g x = x := by
    rcases x with ⟨n, m, f⟩
    simp only [mkFM, Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq]
    ext j
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hnp ⟨j, h⟩) (hqx j)
  have hgy : (mkFM N).act g (e x) = e x := by
    rw [← he g hgs x, hgx]
  have hmem : g ((e x).2.2 i) ∈ Finset.univ.image (e x).2.2 := by
    have himg : Finset.univ.image ((mkFM N).act g (e x)).2.2 = Finset.univ.image (e x).2.2 :=
      congrArg (fun z : Carrier N => Finset.univ.image z.2.2) hgy
    rw [← himg]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [hi] at hmem
  simp only [g, Equiv.swap_apply_left] at hmem
  exact hq (by simp [avoid, hmem])

lemma free_supp_eq {M N : ℕ → Type} (e : Carrier M ≃ Carrier N) (s : Finset ℕ)
    (he : ∀ g, Fixes s g → ∀ x, e ((mkFM M).act g x) = (mkFM N).act g (e x))
    (x : Carrier M) :
    (Finset.univ.image (e x).2.2) \ s = (Finset.univ.image x.2.2) \ s := by
  apply Finset.Subset.antisymm (free_supp_subset e s he x)
  have he' : ∀ g, Fixes s g → ∀ y, e.symm ((mkFM N).act g y) = (mkFM M).act g (e.symm y) := by
    intro g hg y
    apply e.injective
    simp only [Equiv.apply_symm_apply, he g hg (e.symm y)]
  have h := free_supp_subset e.symm s he' (e x)
  rwa [Equiv.symm_apply_apply] at h

/-- Fiber of elements whose support outside `s` is exactly `u`. -/
def Fiber (M : ℕ → Type) (s u : Finset ℕ) : Type :=
  { x : Carrier M // (Finset.univ.image x.2.2) \ s = u }

/-- Explicit decomposition of `Fiber M s u` over subsets `v ⊆ s`. -/
noncomputable def fiberEquiv (M : ℕ → Type) (s u : Finset ℕ) (hdisj : Disjoint u s) :
    Fiber M s u ≃
    Σ v : ↥s.powerset, M (u.card + v.1.card) × (Fin (u.card + v.1.card) ≃ ↥(u ∪ v.1)) where
  toFun x :=
    let v : Finset ℕ := (Finset.univ.image x.1.2.2) ∩ s
    have hvs : v ∈ s.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
    have hdisj' : Disjoint u v := hdisj.mono_right Finset.inter_subset_right
    have hunion : Finset.univ.image x.1.2.2 = u ∪ v := by
      have h := (Finset.sdiff_union_inter (Finset.univ.image x.1.2.2) s).symm
      rwa [x.2] at h
    have hcard : x.1.1 = u.card + v.card := by
      have h1 : (Finset.univ.image x.1.2.2).card = x.1.1 := by
        rw [Finset.card_image_of_injective _ x.1.2.2.injective, Finset.card_fin]
      rw [← h1, hunion, Finset.card_union_of_disjoint hdisj']
    let eFin : Fin (u.card + v.card) ≃ Fin x.1.1 := finCongr hcard.symm
    let eImg : Fin (u.card + v.card) ≃ ↥(u ∪ v) :=
      Equiv.ofBijective
        (fun i => ⟨x.1.2.2 (eFin i), by
          rw [← hunion]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
        ⟨fun i j hij => eFin.injective (x.1.2.2.injective (congrArg Subtype.val hij)),
         fun y => by
          have hy : y.1 ∈ Finset.univ.image x.1.2.2 := by rw [hunion]; exact y.2
          rcases Finset.mem_image.mp hy with ⟨k, _, hk⟩
          exact ⟨eFin.symm k, Subtype.ext (by simp [hk])⟩⟩
    ⟨⟨v, hvs⟩, (hcard ▸ x.1.2.1), eImg⟩
  invFun p :=
    let v := p.1.1
    let f : Fin (u.card + v.card) ↪ ℕ :=
      ⟨fun i => (p.2.2 i).1, fun i j hij => p.2.2.injective (Subtype.ext hij)⟩
    have himg : Finset.univ.image f = u ∪ v := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨i, rfl⟩; exact (p.2.2 i).2
      · intro ha; exact ⟨p.2.2.symm ⟨a, ha⟩, congrArg Subtype.val (p.2.2.apply_symm_apply ⟨a, ha⟩)⟩
    have hdiff : (Finset.univ.image f) \ s = u := by
      rw [himg]
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hu | hv, has⟩
        · exact hu
        · exact absurd (Finset.mem_powerset.mp p.1.2 hv) has
      · intro ha
        exact ⟨Or.inl ha, Finset.disjoint_left.mp hdisj ha⟩
    ⟨⟨u.card + v.card, p.2.1, f⟩, hdiff⟩
  left_inv x := by
    rcases x with ⟨⟨n, m, f⟩, hx⟩
    apply Subtype.ext
    set v : Finset ℕ := (Finset.univ.image f) ∩ s
    have hdisj' : Disjoint u v := hdisj.mono_right Finset.inter_subset_right
    have hunion : Finset.univ.image f = u ∪ v := by
      rw [← hx]; exact (Finset.sdiff_union_inter _ _).symm
    have hcard : n = u.card + v.card := by
      have h1 : (Finset.univ.image f).card = n := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
      rw [← h1, hunion, Finset.card_union_of_disjoint hdisj']
    have hgen : ∀ (k : ℕ) (hk : n = k) (f' : Fin k ↪ ℕ),
        (∀ i : Fin k, f' i = f (finCongr hk.symm i)) →
        (⟨k, hk ▸ m, f'⟩ : Carrier M) = ⟨n, m, f⟩ := by
      rintro k rfl f' hf'
      have hfEq : f' = f := by ext i; exact hf' i
      subst hfEq
      rfl
    exact hgen (u.card + v.card) hcard _ (fun i => by simp [Equiv.ofBijective_apply])
  right_inv p := by
    rcases p with ⟨⟨v, hv⟩, m, e⟩
    have hvs : v ⊆ s := Finset.mem_powerset.mp hv
    have himg : Finset.univ.image (fun i => (e i).1) = u ∪ v := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro ha; exact ⟨e.symm ⟨a, ha⟩, by simp⟩
    have hinter : (Finset.univ.image (fun i => (e i).1)) ∩ s = v := by
      rw [himg]
      ext a
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hu | hv', has⟩
        · exact absurd has (Finset.disjoint_left.mp hdisj hu)
        · exact hv'
      · intro ha; exact ⟨Or.inr ha, hvs ha⟩
    have hgen : ∀ (v1 v2 : ↥s.powerset) (hv' : v1 = v2)
        (m1 : M (u.card + v1.1.card)) (hc : u.card + v1.1.card = u.card + v2.1.card)
        (e1 : Fin (u.card + v1.1.card) ≃ ↥(u ∪ v1.1))
        (e2 : Fin (u.card + v2.1.card) ≃ ↥(u ∪ v2.1)),
        (∀ i, (e2 i).val = (e1 (finCongr hc.symm i)).val) →
        (⟨v2, hc ▸ m1, e2⟩ :
          Σ w : ↥s.powerset, M (u.card + w.1.card) × (Fin (u.card + w.1.card) ≃ ↥(u ∪ w.1))) =
        ⟨v1, m1, e1⟩ := by
      rintro v1 v2 rfl m1 hc e1 e2 he
      have heq : e2 = e1 := Equiv.ext fun i => Subtype.ext (he i)
      subst heq
      rfl
    have hvEq : (⟨(Finset.univ.image (fun i => (e i).1)) ∩ s,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩ : ↥s.powerset) = ⟨v, hv⟩ :=
      Subtype.ext hinter
    exact hgen ⟨v, hv⟩ _ hvEq.symm m _ e _ (fun _ => rfl)

lemma fiber_card_eq (s u : Finset ℕ) (hdisj : Disjoint u s)
    (e : Carrier multC ≃ Carrier multD)
    (he : ∀ g, Fixes s g → ∀ x, e ((mkFM multC).act g x) = (mkFM multD).act g (e x)) :
    let t := s.card
    let a := 2 ^ (t + 1)
    u.card = a →
    (∑ j ∈ Finset.range (t + 1),
      t.choose j * (delta (a + j) (t - j)).toNat * (a + j).factorial)
    = (∑ j ∈ Finset.range (t + 1),
      t.choose j * (-(delta (a + j) (t - j))).toNat * (a + j).factorial) := by
  intro t a hu
  let eF : Fiber multC s u ≃ Fiber multD s u :=
    Equiv.subtypeEquiv e (fun x => by rw [free_supp_eq e s he x])
  let eC := fiberEquiv multC s u hdisj
  let eD := fiberEquiv multD s u hdisj
  let SC := Σ v : ↥s.powerset, multC (u.card + v.1.card) × (Fin (u.card + v.1.card) ≃ ↥(u ∪ v.1))
  let SD := Σ v : ↥s.powerset, multD (u.card + v.1.card) × (Fin (u.card + v.1.card) ≃ ↥(u ∪ v.1))
  have hle_t : ∀ v : ↥s.powerset, v.1.card ≤ t := fun v =>
    Finset.card_le_card (Finset.mem_powerset.mp v.2)
  have hcardC : ∀ v : ↥s.powerset,
      Nonempty (multC (u.card + v.1.card) ≃ Fin (delta (a + v.1.card) (t - v.1.card)).toNat) := by
    intro v
    have hval := val_block t v.1.card (hle_t v)
    rw [hu]
    exact ⟨Equiv.cast (by simp [multC, a, hval])⟩
  have hcardD : ∀ v : ↥s.powerset,
      Nonempty (multD (u.card + v.1.card) ≃ Fin (-(delta (a + v.1.card) (t - v.1.card))).toNat) := by
    intro v
    have hval := val_block t v.1.card (hle_t v)
    rw [hu]
    exact ⟨Equiv.cast (by simp [multD, a, hval])⟩
  let SC' := Σ v : ↥s.powerset,
    Fin (delta (a + v.1.card) (t - v.1.card)).toNat × (Fin (u.card + v.1.card) ≃ ↥(u ∪ v.1))
  let SD' := Σ v : ↥s.powerset,
    Fin (-(delta (a + v.1.card) (t - v.1.card))).toNat × (Fin (u.card + v.1.card) ≃ ↥(u ∪ v.1))
  let eC' : SC ≃ SC' := Equiv.sigmaCongrRight (fun v => Equiv.prodCongr (hcardC v).some (Equiv.refl _))
  let eD' : SD ≃ SD' := Equiv.sigmaCongrRight (fun v => Equiv.prodCongr (hcardD v).some (Equiv.refl _))
  have heq : SC' ≃ SD' := eC'.symm.trans (eC.symm.trans (eF.trans (eD.trans eD')))
  have hcardEq : Fintype.card SC' = Fintype.card SD' := Fintype.card_congr heq
  have hsum : ∀ (f : ℕ → ℕ),
      (∑ v ∈ s.powerset, f v.card * (a + v.card).factorial)
      = ∑ j ∈ Finset.range (t + 1), t.choose j * f j * (a + j).factorial := by
    intro f
    have hpart : s.powerset = (Finset.range (t + 1)).biUnion (fun j => s.powersetCard j) := by
      ext v
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · intro hv; exact ⟨v.card, Nat.lt_succ_of_le (Finset.card_le_card hv), hv, rfl⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    have hpd : Set.PairwiseDisjoint (Finset.range (t + 1) : Set ℕ) (fun j => s.powersetCard j) := by
      intro i _ j _ hij
      change Disjoint (s.powersetCard i) (s.powersetCard j)
      rw [Finset.disjoint_left]
      intro v hvi hvj
      exact hij ((Finset.mem_powersetCard.mp hvi).2.symm.trans (Finset.mem_powersetCard.mp hvj).2)
    rw [hpart, Finset.sum_biUnion hpd]
    apply Finset.sum_congr rfl
    intro j _
    calc ∑ v ∈ s.powersetCard j, f v.card * (a + v.card).factorial
        = ∑ v ∈ s.powersetCard j, f j * (a + j).factorial := by
            apply Finset.sum_congr rfl
            intro v hv
            rw [(Finset.mem_powersetCard.mp hv).2]
      _ = (s.powersetCard j).card * (f j * (a + j).factorial) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = t.choose j * f j * (a + j).factorial := by
            rw [Finset.card_powersetCard]; ring
  have hSC : Fintype.card SC' =
      ∑ v ∈ s.powerset, (delta (a + v.card) (t - v.card)).toNat * (a + v.card).factorial := by
    rw [Fintype.card_sigma]
    rw [← Finset.sum_coe_sort s.powerset]
    apply Finset.sum_congr rfl
    intro v _
    have hdv : Disjoint u v.1 := hdisj.mono_right (Finset.mem_powerset.mp v.2)
    have hc : Fintype.card ↥(u ∪ v.1) = a + v.1.card := by
      rw [Fintype.card_coe, Finset.card_union_of_disjoint hdv, hu]
    have hcardE : Fintype.card (Fin (u.card + v.1.card)) = Fintype.card ↥(u ∪ v.1) := by
      rw [Fintype.card_fin, hc, hu]
    have heqF : Fintype.card (Fin (u.card + v.1.card) ≃ ↥(u ∪ v.1)) = (a + v.1.card).factorial := by
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq hcardE.symm)),
          Fintype.card_perm, Fintype.card_fin, hu]
    simp [Fintype.card_prod, Fintype.card_fin, heqF]
  have hSD : Fintype.card SD' =
      ∑ v ∈ s.powerset, (-(delta (a + v.card) (t - v.card))).toNat * (a + v.card).factorial := by
    rw [Fintype.card_sigma]
    rw [← Finset.sum_coe_sort s.powerset]
    apply Finset.sum_congr rfl
    intro v _
    have hdv : Disjoint u v.1 := hdisj.mono_right (Finset.mem_powerset.mp v.2)
    have hc : Fintype.card ↥(u ∪ v.1) = a + v.1.card := by
      rw [Fintype.card_coe, Finset.card_union_of_disjoint hdv, hu]
    have hcardE : Fintype.card (Fin (u.card + v.1.card)) = Fintype.card ↥(u ∪ v.1) := by
      rw [Fintype.card_fin, hc, hu]
    have heqF : Fintype.card (Fin (u.card + v.1.card) ≃ ↥(u ∪ v.1)) = (a + v.1.card).factorial := by
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq hcardE.symm)),
          Fintype.card_perm, Fintype.card_fin, hu]
    simp [Fintype.card_prod, Fintype.card_fin, heqF]
  rw [hSC, hSD,
      hsum (fun j => (delta (a + j) (t - j)).toNat),
      hsum (fun j => (-(delta (a + j) (t - j))).toNat)] at hcardEq
  exact hcardEq

lemma not_equipotent : ¬ Equipotent (mkFM multC).act (mkFM multD).act := by
  rintro ⟨e, s, he⟩
  let t := s.card
  let a := 2 ^ (t + 1)
  let M : ℕ := s.sup id + 1
  let u : Finset ℕ := (Finset.range a).image (fun i => M + i)
  have hu_card : u.card = a := by
    rw [Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
  have hdisj : Disjoint u s := by
    rw [Finset.disjoint_left]
    intro x hxu hxs
    rcases Finset.mem_image.mp hxu with ⟨i, _, rfl⟩
    have hle : M + i ≤ s.sup id := Finset.le_sup (f := id) hxs
    omega
  have hEq := fiber_card_eq s u hdisj e he hu_card
  have hEqZ : (∑ j ∈ Finset.range (t + 1),
      (t.choose j : ℤ) * ((a + j).factorial : ℤ) * delta (a + j) (t - j)) = 0 := by
    have hcast :
        ((∑ j ∈ Finset.range (t + 1),
          t.choose j * (delta (a + j) (t - j)).toNat * (a + j).factorial : ℕ) : ℤ)
        = ((∑ j ∈ Finset.range (t + 1),
          t.choose j * (-(delta (a + j) (t - j))).toNat * (a + j).factorial : ℕ) : ℤ) :=
      congrArg Nat.cast hEq
    have hsub : (∑ j ∈ Finset.range (t + 1),
        (t.choose j : ℤ) * ((a + j).factorial : ℤ) * delta (a + j) (t - j))
      = ((∑ j ∈ Finset.range (t + 1),
          t.choose j * (delta (a + j) (t - j)).toNat * (a + j).factorial : ℕ) : ℤ)
      - ((∑ j ∈ Finset.range (t + 1),
          t.choose j * (-(delta (a + j) (t - j))).toNat * (a + j).factorial : ℕ) : ℤ) := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hd : ((delta (a + j) (t - j)).toNat : ℤ) - ((-(delta (a + j) (t - j))).toNat : ℤ)
          = delta (a + j) (t - j) := by omega
      linarith [mul_sub ((t.choose j : ℤ) * ((a + j).factorial : ℤ))
        ((delta (a + j) (t - j)).toNat : ℤ) ((-(delta (a + j) (t - j))).toNat : ℤ),
        congrArg (fun z : ℤ => (t.choose j : ℤ) * ((a + j).factorial : ℤ) * z) hd]
    linarith
  have hEqQ : (∑ j ∈ Finset.range (t + 1),
      (t.choose j : ℚ) * ((a + j).factorial : ℚ) * (delta (a + j) (t - j) : ℚ)) = 0 := by
    have := congrArg (Int.cast (R := ℚ)) hEqZ
    push_cast at this
    exact this
  rw [weighted_delta_sum a t] at hEqQ
  have hne : (-1 : ℚ) ^ t * (t.factorial : ℚ) * (a.factorial : ℚ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact hne hEqQ

end OMA.P_mo_235798_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235798_c2.main) := by
  intro h
  exact OMA.P_mo_235798_c2.not_equipotent
    (h 1 (OMA.P_mo_235798_c2.Carrier OMA.P_mo_235798_c2.multC)
         (OMA.P_mo_235798_c2.Carrier OMA.P_mo_235798_c2.multD)
         (OMA.P_mo_235798_c2.mkFM OMA.P_mo_235798_c2.multC)
         (OMA.P_mo_235798_c2.mkFM OMA.P_mo_235798_c2.multD)
         OMA.P_mo_235798_c2.equipotent_timesOne)
