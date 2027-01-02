import OMAStatements.S_oeis_a089588_c3

/-!
Disproof of `OMA.S_oeis_a089588_c3.main`.

At n = 32 = 2^5, the Fermat number F_5 = 2^32 + 1 = 4294967297 = 641 * 6700417 is composite.
Since 6700417 = 1 (mod 3), lifting an element of multiplicative order 3 modulo 6700417
(and congruent to 1 modulo 641) via the Chinese remainder theorem gives k0 = 3303966555 with
k0^3 = 1 (mod F_5) and two descents per period of length 3:
  k0^1 mod F_5 = 3303966555 > k0^2 mod F_5 = 3041328343 > k0^3 mod F_5 = 1.
Thus descCount F_5 k0 = 1431655765 * 2 + 1 = 2863311531, strictly exceeding
descCount F_5 2 = 67108864 * 32 = 2147483648. Hence A089587 F_5 != 2, so a 32 != 2.
-/

namespace OMA.P_oeis_a089588_c3

open Finset OMA.S_oeis_a089588_c3

def F5 : ℕ := 4294967297

def k0 : ℕ := 3303966555

def stepDesc (k i : ℕ) : ℕ :=
  if k ^ (i + 2) % F5 < k ^ (i + 1) % F5 then 1 else 0

lemma stepDesc_periodic {k d : ℕ} (hd : k ^ d % F5 = 1) (i : ℕ) :
    stepDesc k (d + i) = stepDesc k i := by
  have hpow : ∀ j : ℕ, k ^ (d + j) % F5 = k ^ j % F5 := fun j => by
    rw [pow_add, Nat.mul_mod, hd, one_mul, Nat.mod_mod]
  simp only [stepDesc, Nat.add_assoc, hpow]

lemma sum_range_periodic {k d : ℕ} (hd : k ^ d % F5 = 1) (q r : ℕ) :
    ∑ i ∈ range (q * d + r), stepDesc k i =
      q * (∑ i ∈ range d, stepDesc k i) + ∑ i ∈ range r, stepDesc k i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * d + r = d + (q * d + r) by ring, sum_range_add]
    simp only [stepDesc_periodic hd, ih]
    ring

lemma descCount_eq_periodic {k d q r : ℕ} (hd : k ^ d % F5 = 1) (hqr : q * d + r = F5 - 1) :
    descCount F5 k = q * (∑ i ∈ range d, stepDesc k i) + ∑ i ∈ range r, stepDesc k i := by
  rw [← sum_range_periodic hd q r, hqr, descCount, card_filter]
  have hIcc : Icc 1 (F5 - 1) = Ico 1 F5 := by
    ext x
    simp only [mem_Icc, mem_Ico]
    unfold F5
    omega
  rw [hIcc, sum_Ico_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [stepDesc, Nat.add_comm 1 i, Nat.add_assoc]

lemma two_pow_64_mod : 2 ^ 64 % F5 = 1 := by
  norm_num [F5]

lemma k0_pow_3_mod : k0 ^ 3 % F5 = 1 := by
  norm_num [F5, k0]

lemma sum_stepDesc_two : ∑ i ∈ range 64, stepDesc 2 i = 32 := by
  decide

lemma sum_stepDesc_k0_three : ∑ i ∈ range 3, stepDesc k0 i = 2 := by
  norm_num [Finset.sum_range_succ, stepDesc, F5, k0]

lemma sum_stepDesc_k0_one : ∑ i ∈ range 1, stepDesc k0 i = 1 := by
  norm_num [Finset.sum_range_succ, stepDesc, F5, k0]

lemma descCount_two : descCount F5 2 = 2147483648 := by
  rw [descCount_eq_periodic two_pow_64_mod (q := 67108864) (r := 0) (by norm_num [F5])]
  rw [sum_stepDesc_two]
  norm_num

lemma descCount_k0 : descCount F5 k0 = 2863311531 := by
  rw [descCount_eq_periodic k0_pow_3_mod (q := 1431655765) (r := 1) (by norm_num [F5])]
  rw [sum_stepDesc_k0_three, sum_stepDesc_k0_one]

lemma descCount_two_lt_k0 : descCount F5 2 < descCount F5 k0 := by
  rw [descCount_two, descCount_k0]
  norm_num

end OMA.P_oeis_a089588_c3

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a089588_c3.main) := by
  intro h
  have h32 : OMA.S_oeis_a089588_c3.a 32 = 2 := (h 32).2 ⟨5, by norm_num⟩
  change OMA.S_oeis_a089588_c3.A089587 (2 ^ 32 + 1) = 2 at h32
  have hF5 : (2 ^ 32 + 1 : ℕ) = OMA.P_oeis_a089588_c3.F5 := by
    norm_num [OMA.P_oeis_a089588_c3.F5]
  rw [hF5] at h32
  unfold OMA.S_oeis_a089588_c3.A089587 at h32
  rw [if_neg (by norm_num [OMA.P_oeis_a089588_c3.F5]),
      if_neg (by norm_num [OMA.P_oeis_a089588_c3.F5])] at h32
  have hmem := Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ h32)
  rw [h32] at hmem
  have hle := hmem.2.2 OMA.P_oeis_a089588_c3.k0
    (by norm_num [OMA.P_oeis_a089588_c3.k0])
    (by norm_num [OMA.P_oeis_a089588_c3.k0, OMA.P_oeis_a089588_c3.F5])
  exact Nat.not_le_of_gt OMA.P_oeis_a089588_c3.descCount_two_lt_k0 hle
