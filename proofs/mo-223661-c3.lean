import OMAStatements.S_mo_223661_c3

/-!
Proof of the 4D-to-2D radial Zernike polynomial decomposition and uniqueness theorem
(`mo-223661-c3`). The basic definitions `poch`, `hyperCoeff`, `hyper`, `zernike4`, and
`zernike2` originate from `mo-223661-c2`.
-/

namespace OMA.P_mo_223661_c3

open OMA.S_mo_223661_c3
open scoped BigOperators

private lemma poch_zero (a : ℝ) : poch a 0 = 1 := by
  simp [poch]

private lemma poch_succ (a : ℝ) (k : ℕ) : poch a (k + 1) = poch a k * (a + (k : ℝ)) := by
  simp [poch, Finset.prod_range_succ]

private lemma poch_nat_add_one (m k : ℕ) :
    poch ((m : ℝ) + 1) k = (((m + k).factorial : ℕ) : ℝ) / ((m.factorial : ℕ) : ℝ) := by
  induction k with
  | zero =>
    have hm : (m.factorial : ℝ) ≠ 0 := by positivity
    simp [poch_zero, hm]
  | succ k ih =>
    rw [poch_succ, ih]
    have hm : (m.factorial : ℝ) ≠ 0 := by positivity
    have hfac : (((m + (k + 1)).factorial : ℕ) : ℝ) =
        (((m + k).factorial : ℕ) : ℝ) * (((m : ℝ) + 1) + (k : ℝ)) := by
      have h1 : m + (k + 1) = (m + k) + 1 := by omega
      rw [h1, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    field_simp

private lemma poch_neg_nat (a k : ℕ) (hk : k ≤ a) :
    poch (-(a : ℝ)) k = (-1 : ℝ) ^ k * ((a.factorial : ℕ) : ℝ) / (((a - k).factorial : ℕ) : ℝ) := by
  induction k with
  | zero =>
    have ha : (a.factorial : ℝ) ≠ 0 := by positivity
    simp [poch_zero, ha]
  | succ k ih =>
    have hk' : k ≤ a := Nat.le_of_succ_le hk
    rw [poch_succ, ih hk']
    have hsub : a - k = (a - (k + 1)) + 1 := by omega
    have hfac : (((a - k).factorial : ℕ) : ℝ) =
        (((a - (k + 1)) + 1 : ℕ) : ℝ) * (((a - (k + 1)).factorial : ℕ) : ℝ) := by
      rw [hsub, Nat.factorial_succ]
      push_cast
      ring
    have hneg : -(a : ℝ) + (k : ℝ) = -(((a - (k + 1)) + 1 : ℕ) : ℝ) := by
      have h1 : a = (a - (k + 1)) + 1 + k := by omega
      have h1' : (a : ℝ) = (((a - (k + 1)) + 1 : ℕ) : ℝ) + (k : ℝ) := by exact_mod_cast h1
      linarith
    have hd1 : (((a - (k + 1)) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hd2 : (((a - (k + 1)).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac, hneg, pow_succ]
    field_simp

private noncomputable def zernike2Poly (l a : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (a + 1),
    (-1 : ℝ) ^ (a + k) *
      (((a + l + k).factorial : ℝ) /
        (((a - k).factorial : ℝ) * ((l + k).factorial : ℝ) * (k.factorial : ℝ))) * u ^ k

private lemma zernike2_coeff_eq (l a k : ℕ) (hk : k ≤ a) :
    (-1 : ℝ) ^ a * (((a + l).choose a : ℕ) : ℝ) *
      hyperCoeff (-(a : ℝ)) (((a + l : ℕ) : ℝ) + 1) ((l : ℝ) + 1) k =
    (-1 : ℝ) ^ (a + k) *
      (((a + l + k).factorial : ℝ) /
        (((a - k).factorial : ℝ) * ((l + k).factorial : ℝ) * (k.factorial : ℝ))) := by
  unfold hyperCoeff
  rw [poch_neg_nat a k hk, poch_nat_add_one (a + l) k, poch_nat_add_one l k]
  have hch : (((a + l).choose a : ℕ) : ℝ) * (a.factorial : ℝ) * (l.factorial : ℝ) =
      ((a + l).factorial : ℝ) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + l by omega)
    have h2 : a + l - a = l := by omega
    rw [h2] at h1
    exact_mod_cast h1
  have hch' : (((a + l).choose a : ℕ) : ℝ) =
      ((a + l).factorial : ℝ) / ((a.factorial : ℝ) * (l.factorial : ℝ)) := by
    have hd : (a.factorial : ℝ) * (l.factorial : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hd]
    linarith
  rw [hch', pow_add]
  have h1 : (a.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (l.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((a + l).factorial : ℝ) ≠ 0 := by positivity
  have h4 : ((a - k).factorial : ℝ) ≠ 0 := by positivity
  have h5 : ((l + k).factorial : ℝ) ≠ 0 := by positivity
  have h6 : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma zernike2_eq_poly (l a : ℕ) (ρ : ℝ) :
    zernike2 (l + 2 * a) l ρ =
      Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2) * ρ ^ l * zernike2Poly l a (ρ ^ 2) := by
  have hle : l ≤ l + 2 * a := by omega
  have hev : Even (l + 2 * a - l) := by
    rw [show l + 2 * a - l = 2 * a by omega]
    exact ⟨a, by omega⟩
  unfold zernike2
  rw [if_pos ⟨hle, hev⟩]
  have hα : (l + 2 * a - l) / 2 = a := by omega
  have hβ : (l + 2 * a + l) / 2 = a + l := by omega
  dsimp only
  rw [hα, hβ]
  unfold hyper zernike2Poly
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc := zernike2_coeff_eq l a k hk'
  calc
    (-1 : ℝ) ^ a * Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2) *
      (((a + l).choose a : ℕ) : ℝ) * ρ ^ l *
      (hyperCoeff (-(a : ℝ)) (((a + l : ℕ) : ℝ) + 1) ((l : ℝ) + 1) k * (ρ ^ 2) ^ k)
        = Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2) * ρ ^ l *
          (((-1 : ℝ) ^ a * (((a + l).choose a : ℕ) : ℝ) *
            hyperCoeff (-(a : ℝ)) (((a + l : ℕ) : ℝ) + 1) ((l : ℝ) + 1) k) * (ρ ^ 2) ^ k) := by
          ring
    _ = Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2) * ρ ^ l *
          ((-1 : ℝ) ^ (a + k) *
            (((a + l + k).factorial : ℝ) /
              (((a - k).factorial : ℝ) * ((l + k).factorial : ℝ) * (k.factorial : ℝ))) *
            (ρ ^ 2) ^ k) := by rw [hc]

private noncomputable def teleF (l j k a : ℕ) : ℝ :=
  if a < j then
    (-1 : ℝ) ^ (a + k) * ((a + l + k + 1).factorial : ℝ) /
      (((j - k : ℕ) : ℝ) * ((j - a - 1).factorial : ℝ) *
        ((j + l + a + 1).factorial : ℝ) * ((a - k).factorial : ℝ))
  else 0

private noncomputable def invTerm (l j k a : ℕ) : ℝ :=
  (2 * (a : ℝ) + (l : ℝ) + 1) * (-1 : ℝ) ^ (a + k) *
    ((a + l + k).factorial : ℝ) /
      (((j - a).factorial : ℝ) * ((j + l + a + 1).factorial : ℝ) * ((a - k).factorial : ℝ))

private lemma teleF_base (l j k : ℕ) (hkj : k < j) :
    invTerm l j k k = teleF l j k k := by
  unfold invTerm teleF
  rw [if_pos hkj]
  have hjk : j - k = (j - k - 1) + 1 := by omega
  have hfac1 : ((j - k).factorial : ℝ) =
      ((j - k : ℕ) : ℝ) * ((j - k - 1).factorial : ℝ) := by
    conv_lhs => rw [hjk, Nat.factorial_succ]
    have hjk' : ((j - k - 1 : ℕ) : ℝ) + 1 = ((j - k : ℕ) : ℝ) := by exact_mod_cast hjk.symm
    push_cast
    rw [hjk']
  have hfac2 : ((k + l + k + 1).factorial : ℝ) =
      (2 * (k : ℝ) + (l : ℝ) + 1) * ((k + l + k).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac1, hfac2]
  have h1 : ((j - k : ℕ) : ℝ) ≠ 0 := by
    have : 0 < j - k := by omega
    positivity
  have h2 : ((j - k - 1).factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((j + l + k + 1).factorial : ℝ) ≠ 0 := by positivity
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one]
  field_simp

private lemma teleF_step (l j k a : ℕ) (hka : k ≤ a) (haj : a < j) :
    teleF l j k a + invTerm l j k (a + 1) = teleF l j k (a + 1) := by
  by_cases hlast : a + 1 = j
  · unfold teleF invTerm
    rw [if_pos haj, if_neg (by omega)]
    subst hlast
    have hja : a + 1 - a - 1 = 0 := by omega
    have hja2 : a + 1 - (a + 1) = 0 := by omega
    have hak : a + 1 - k = (a - k) + 1 := by omega
    have hfac1 : ((a + 1 - k).factorial : ℝ) =
        ((a + 1 - k : ℕ) : ℝ) * ((a - k).factorial : ℝ) := by
      conv_lhs => rw [hak, Nat.factorial_succ]
      have hak' : ((a - k : ℕ) : ℝ) + 1 = ((a + 1 - k : ℕ) : ℝ) := by exact_mod_cast hak.symm
      push_cast
      rw [hak']
    have hfac2 : ((a + 1 + l + (a + 1) + 1).factorial : ℝ) =
        (2 * ((a + 1 : ℕ) : ℝ) + (l : ℝ) + 1) * ((a + 1 + l + a + 1).factorial : ℝ) := by
      have h1 : a + 1 + l + (a + 1) + 1 = (a + 1 + l + a + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ]
      push_cast
      ring
    have hfac3 : ((a + 1 + l + k).factorial : ℝ) = ((a + l + k + 1).factorial : ℝ) := by
      congr 2; omega
    rw [hja, hja2, hfac1, hfac2, hfac3]
    simp only [Nat.factorial_zero, Nat.cast_one]
    have hpow : (-1 : ℝ) ^ (a + 1 + k) = -((-1 : ℝ) ^ (a + k)) := by
      rw [show a + 1 + k = (a + k) + 1 by omega, pow_succ]
      ring
    rw [hpow]
    have d1 : ((a + 1 - k : ℕ) : ℝ) ≠ 0 := by
      have : 0 < a + 1 - k := by omega
      positivity
    have d2 : ((a - k).factorial : ℝ) ≠ 0 := by positivity
    have d3 : ((a + 1 + l + a + 1).factorial : ℝ) ≠ 0 := by positivity
    have d4 : (2 * ((a + 1 : ℕ) : ℝ) + (l : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  · have haj1 : a + 1 < j := by omega
    unfold teleF invTerm
    rw [if_pos haj, if_pos haj1]
    have hsub1 : j - a - 1 = (j - (a + 1) - 1) + 1 := by omega
    have hsub2 : j - (a + 1) = (j - (a + 1) - 1) + 1 := by omega
    have hsub3 : a + 1 - k = (a - k) + 1 := by omega
    have hfac_ja : ((j - a - 1).factorial : ℝ) =
        (((j - (a + 1) - 1) + 1 : ℕ) : ℝ) * ((j - (a + 1) - 1).factorial : ℝ) := by
      rw [hsub1, Nat.factorial_succ]; push_cast; ring
    have hfac_ja2 : ((j - (a + 1)).factorial : ℝ) =
        (((j - (a + 1) - 1) + 1 : ℕ) : ℝ) * ((j - (a + 1) - 1).factorial : ℝ) := by
      rw [hsub2, Nat.factorial_succ]; push_cast; ring
    have hfac_jla : ((j + l + (a + 1) + 1).factorial : ℝ) =
        ((j + l + a + 2 : ℕ) : ℝ) * ((j + l + a + 1).factorial : ℝ) := by
      have h1 : j + l + (a + 1) + 1 = (j + l + a + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ]; push_cast; ring
    have hfac_ak : ((a + 1 - k).factorial : ℝ) =
        (((a - k) + 1 : ℕ) : ℝ) * ((a - k).factorial : ℝ) := by
      rw [hsub3, Nat.factorial_succ]; push_cast; ring
    have hfac_alk : ((a + 1 + l + k + 1).factorial : ℝ) =
        ((a + l + k + 2 : ℕ) : ℝ) * ((a + l + k + 1).factorial : ℝ) := by
      have h1 : a + 1 + l + k + 1 = (a + l + k + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ]; push_cast; ring
    have hfac_alk0 : ((a + 1 + l + k).factorial : ℝ) = ((a + l + k + 1).factorial : ℝ) := by
      congr 2; omega
    have hpow : (-1 : ℝ) ^ (a + 1 + k) = -((-1 : ℝ) ^ (a + k)) := by
      rw [show a + 1 + k = (a + k) + 1 by omega, pow_succ]; ring
    rw [hfac_ja, hfac_ja2, hfac_jla, hfac_ak, hfac_alk, hfac_alk0, hpow]
    have d1 : ((j - k : ℕ) : ℝ) ≠ 0 := by
      have : 0 < j - k := by omega
      positivity
    have d2 : (((j - (a + 1) - 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have d3 : ((j - (a + 1) - 1).factorial : ℝ) ≠ 0 := by positivity
    have d4 : ((j + l + a + 1).factorial : ℝ) ≠ 0 := by positivity
    have d5 : ((j + l + a + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have d6 : (((a - k) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have d7 : ((a - k).factorial : ℝ) ≠ 0 := by positivity
    have hj_cast : (((j - (a + 1) - 1) + 1 : ℕ) : ℝ) = (j : ℝ) - (a : ℝ) - 1 := by
      have h1 : (j - (a + 1) - 1) + 1 + a + 1 = j := by omega
      have h1' : (((j - (a + 1) - 1) + 1 : ℕ) : ℝ) + (a : ℝ) + 1 = (j : ℝ) := by
        exact_mod_cast h1
      linarith
    have hak_cast : (((a - k) + 1 : ℕ) : ℝ) = (a : ℝ) + 1 - (k : ℝ) := by
      have h1 : (a - k) + 1 + k = a + 1 := by omega
      have h1' : (((a - k) + 1 : ℕ) : ℝ) + (k : ℝ) = (a : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hjk_cast : ((j - k : ℕ) : ℝ) = (j : ℝ) - (k : ℝ) := by
      have h1 : (j - k) + k = j := by omega
      have h1' : ((j - k : ℕ) : ℝ) + (k : ℝ) = (j : ℝ) := by exact_mod_cast h1
      linarith
    field_simp
    rw [hj_cast, hak_cast, hjk_cast]
    push_cast
    ring

private lemma sum_invTerm_eq_zero (l j k : ℕ) (hkj : k < j) :
    ∑ a ∈ Finset.Icc k j, invTerm l j k a = 0 := by
  have hmain : ∀ m : ℕ, k ≤ m → m ≤ j →
      ∑ a ∈ Finset.Icc k m, invTerm l j k a = teleF l j k m := by
    intro m hkm hmj
    induction m with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Finset.Icc_self, Finset.sum_singleton]
      exact teleF_base l j 0 hkj
    | succ m ih =>
      by_cases hkm' : k = m + 1
      · subst hkm'
        simp only [Finset.Icc_self, Finset.sum_singleton]
        exact teleF_base l j (m + 1) hkj
      · have hle : k ≤ m := by omega
        have hlt : m < j := by omega
        have hsplit : Finset.Icc k (m + 1) = insert (m + 1) (Finset.Icc k m) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        rw [ih hle (Nat.le_of_lt hlt), add_comm]
        exact teleF_step l j k m hle hlt
  rw [hmain j (Nat.le_of_lt hkj) le_rfl]
  simp [teleF]

private lemma mono_eq_sum_zernike2Poly (l j : ℕ) (u : ℝ) :
    u ^ j = ∑ a ∈ Finset.range (j + 1),
      (2 * (a : ℝ) + (l : ℝ) + 1) *
        (((j.factorial : ℝ) * ((j + l).factorial : ℝ)) /
          (((j - a).factorial : ℝ) * ((j + l + a + 1).factorial : ℝ))) *
        zernike2Poly l a u := by
  symm
  unfold zernike2Poly
  simp_rw [Finset.mul_sum]
  let f : ℕ → ℕ → ℝ := fun a k =>
    (2 * (a : ℝ) + (l : ℝ) + 1) *
      (((j.factorial : ℝ) * ((j + l).factorial : ℝ)) /
        (((j - a).factorial : ℝ) * ((j + l + a + 1).factorial : ℝ))) *
      ((-1 : ℝ) ^ (a + k) *
        (((a + l + k).factorial : ℝ) /
          (((a - k).factorial : ℝ) * ((l + k).factorial : ℝ) * (k.factorial : ℝ))) * u ^ k)
  change ∑ a ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (a + 1), f a k = u ^ j
  have hswap : ∑ a ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (a + 1), f a k =
      ∑ k ∈ Finset.range (j + 1), ∑ a ∈ Finset.Icc k j, f a k := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      omega
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2; rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · intro p _; rfl
  rw [hswap]
  have hinner : ∀ k ∈ Finset.range (j + 1),
      ∑ a ∈ Finset.Icc k j, f a k = if k = j then u ^ j else 0 := by
    intro k hk
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfact : ∑ a ∈ Finset.Icc k j, f a k =
        (((j.factorial : ℝ) * ((j + l).factorial : ℝ)) /
          (((l + k).factorial : ℝ) * (k.factorial : ℝ))) * u ^ k *
          ∑ a ∈ Finset.Icc k j, invTerm l j k a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [f, invTerm]
      ring
    rw [hfact]
    by_cases hkeq : k = j
    · subst hkeq
      rw [if_pos rfl]
      simp only [Finset.Icc_self, Finset.sum_singleton, invTerm, Nat.sub_self,
        Nat.factorial_zero, Nat.cast_one]
      have hev : (-1 : ℝ) ^ (k + k) = 1 := by
        rw [show k + k = 2 * k by omega, pow_mul]
        norm_num
      have hfac : ((k + l + k + 1).factorial : ℝ) =
          (2 * (k : ℝ) + (l : ℝ) + 1) * ((k + l + k).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hcomm : ((l + k).factorial : ℝ) = ((k + l).factorial : ℝ) := by
        congr 2; omega
      rw [hev, hfac, hcomm]
      have d1 : (k.factorial : ℝ) ≠ 0 := by positivity
      have d2 : ((k + l).factorial : ℝ) ≠ 0 := by positivity
      have d3 : ((k + l + k).factorial : ℝ) ≠ 0 := by positivity
      have d4 : (2 * (k : ℝ) + (l : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    · rw [if_neg hkeq, sum_invTerm_eq_zero l j k (by omega), mul_zero]
  rw [Finset.sum_congr rfl hinner]
  simp

private lemma pow_eq_sum_zernike2 (l j : ℕ) (ρ : ℝ) :
    ρ ^ (l + 2 * j) = ∑ a ∈ Finset.range (j + 1),
      (Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2) / 2) *
        (((j.factorial : ℝ) * ((j + l).factorial : ℝ)) /
          (((j - a).factorial : ℝ) * ((j + l + a + 1).factorial : ℝ))) *
        zernike2 (l + 2 * a) l ρ := by
  have h1 := congrArg (fun t => ρ ^ l * t) (mono_eq_sum_zernike2Poly l j (ρ ^ 2))
  rw [show ρ ^ l * (ρ ^ 2) ^ j = ρ ^ (l + 2 * j) by rw [← pow_mul, ← pow_add]] at h1
  rw [h1, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [zernike2_eq_poly l a ρ]
  have hpos : (0 : ℝ) ≤ 2 * ((l + 2 * a : ℕ) : ℝ) + 2 := by positivity
  have hsq : Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2) *
      Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2) = 2 * ((l + 2 * a : ℕ) : ℝ) + 2 :=
    Real.mul_self_sqrt hpos
  have hlin : (2 * ((l + 2 * a : ℕ) : ℝ) + 2) / 2 = 2 * (a : ℝ) + (l : ℝ) + 1 := by
    push_cast; ring
  calc
    ρ ^ l * ((2 * (a : ℝ) + (l : ℝ) + 1) *
      (((j.factorial : ℝ) * ((j + l).factorial : ℝ)) /
        (((j - a).factorial : ℝ) * ((j + l + a + 1).factorial : ℝ))) *
      zernike2Poly l a (ρ ^ 2))
        = ((2 * ((l + 2 * a : ℕ) : ℝ) + 2) / 2) *
          (((j.factorial : ℝ) * ((j + l).factorial : ℝ)) /
            (((j - a).factorial : ℝ) * ((j + l + a + 1).factorial : ℝ))) *
          (ρ ^ l * zernike2Poly l a (ρ ^ 2)) := by rw [hlin]; ring
    _ = ((Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2) *
          Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2)) / 2) *
          (((j.factorial : ℝ) * ((j + l).factorial : ℝ)) /
            (((j - a).factorial : ℝ) * ((j + l + a + 1).factorial : ℝ))) *
          (ρ ^ l * zernike2Poly l a (ρ ^ 2)) := by rw [hsq]
    _ = (Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2) / 2) *
          (((j.factorial : ℝ) * ((j + l).factorial : ℝ)) /
            (((j - a).factorial : ℝ) * ((j + l + a + 1).factorial : ℝ))) *
          (Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2) * ρ ^ l * zernike2Poly l a (ρ ^ 2)) := by
          ring

private lemma part3_expansion (n l l₁ l₂ : ℕ) (hl : l₁ + l₂ = l) (hln : l ≤ n)
    (hev : Even (n - l)) (ρ γ ρ₁ ρ₂ : ℝ)
    (h1 : ρ₁ = ρ * Real.cos γ) (h2 : ρ₂ = ρ * Real.sin γ) :
    zernike4 n l ρ * Real.cos γ ^ l₁ * Real.sin γ ^ l₂ =
      ∑ a₁ ∈ Finset.range ((n - l) / 2 + 1),
        ∑ a₂ ∈ Finset.range ((n - l) / 2 - a₁ + 1),
          zernike4To2Coeff n l₁ l₂ a₁ a₂ *
            zernike2 (l₁ + 2 * a₁) l₁ ρ₁ * zernike2 (l₂ + 2 * a₂) l₂ ρ₂ := by
  let α := (n - l) / 2
  let β := (n + l) / 2
  have hρsq : ρ ^ 2 = ρ₁ ^ 2 + ρ₂ ^ 2 := by
    rw [h1, h2]
    have hs := Real.cos_sq_add_sin_sq γ
    linear_combination -ρ ^ 2 * hs
  have hρl : ρ ^ l * Real.cos γ ^ l₁ * Real.sin γ ^ l₂ = ρ₁ ^ l₁ * ρ₂ ^ l₂ := by
    rw [← hl, pow_add, h1, h2, mul_pow, mul_pow]
    ring
  unfold zernike4
  rw [if_pos ⟨hln, hev⟩]
  dsimp only
  change (-1 : ℝ) ^ α * Real.sqrt (2 * (n : ℝ) + 4) * (((β + 1).choose α : ℕ) : ℝ) *
      ρ ^ l * hyper (-(α : ℝ)) ((β : ℝ) + 2) ((l : ℝ) + 2) (ρ ^ 2) α *
      Real.cos γ ^ l₁ * Real.sin γ ^ l₂ = _
  let pref := (-1 : ℝ) ^ α * Real.sqrt (2 * (n : ℝ) + 4) * (((β + 1).choose α : ℕ) : ℝ)
  have hlhs1 : pref * ρ ^ l * hyper (-(α : ℝ)) ((β : ℝ) + 2) ((l : ℝ) + 2) (ρ ^ 2) α *
      Real.cos γ ^ l₁ * Real.sin γ ^ l₂ =
      pref * ∑ k ∈ Finset.range (α + 1),
        hyperCoeff (-(α : ℝ)) ((β : ℝ) + 2) ((l : ℝ) + 2) k *
          (ρ₁ ^ l₁ * ρ₂ ^ l₂ * (ρ₁ ^ 2 + ρ₂ ^ 2) ^ k) := by
    unfold hyper
    rw [hρsq]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [← hρl]
    ring
  rw [hlhs1]
  let G : ℕ → ℕ → ℕ → ℕ → ℝ := fun k j a₁ a₂ =>
    (poch (-(α : ℝ)) k * poch ((β : ℝ) + 2) k / poch ((l : ℝ) + 2) k) *
      (((j + l₁).factorial : ℝ) /
        (((j - a₁).factorial : ℝ) * ((j + l₁ + a₁ + 1).factorial : ℝ))) *
      (((k - j + l₂).factorial : ℝ) /
        (((k - j - a₂).factorial : ℝ) * ((k - j + l₂ + a₂ + 1).factorial : ℝ))) *
      (Real.sqrt (2 * ((l₁ + 2 * a₁ : ℕ) : ℝ) + 2) / 2) *
      (Real.sqrt (2 * ((l₂ + 2 * a₂ : ℕ) : ℝ) + 2) / 2) *
      zernike2 (l₁ + 2 * a₁) l₁ ρ₁ * zernike2 (l₂ + 2 * a₂) l₂ ρ₂
  have hterm : ∀ k ∈ Finset.range (α + 1),
      hyperCoeff (-(α : ℝ)) ((β : ℝ) + 2) ((l : ℝ) + 2) k *
        (ρ₁ ^ l₁ * ρ₂ ^ l₂ * (ρ₁ ^ 2 + ρ₂ ^ 2) ^ k) =
      ∑ j ∈ Finset.range (k + 1), ∑ a₁ ∈ Finset.range (j + 1),
        ∑ a₂ ∈ Finset.range (k - j + 1), G k j a₁ a₂ := by
    intro k _
    rw [add_pow, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow_eq : ρ₁ ^ l₁ * ρ₂ ^ l₂ * ((ρ₁ ^ 2) ^ j * (ρ₂ ^ 2) ^ (k - j) * (k.choose j : ℝ)) =
        (k.choose j : ℝ) * (ρ₁ ^ (l₁ + 2 * j) * ρ₂ ^ (l₂ + 2 * (k - j))) := by
      rw [← pow_mul, ← pow_mul, pow_add, pow_add]
      ring
    rw [hpow_eq, pow_eq_sum_zernike2 l₁ j ρ₁, pow_eq_sum_zernike2 l₂ (k - j) ρ₂]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a₁ _
    apply Finset.sum_congr rfl
    intro a₂ _
    have hch : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    have hcancel : hyperCoeff (-(α : ℝ)) ((β : ℝ) + 2) ((l : ℝ) + 2) k *
        ((k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ)) =
        poch (-(α : ℝ)) k * poch ((β : ℝ) + 2) k / poch ((l : ℝ) + 2) k := by
      rw [hch]
      unfold hyperCoeff
      have : poch ((l : ℝ) + 2) k ≠ 0 := by
        rw [show ((l : ℝ) + 2) = ((l + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
          poch_nat_add_one (l + 1) k]
        positivity
      field_simp
    dsimp only [G]
    calc
      hyperCoeff (-(α : ℝ)) ((β : ℝ) + 2) ((l : ℝ) + 2) k *
          ((k.choose j : ℝ) *
            ((Real.sqrt (2 * ((l₁ + 2 * a₁ : ℕ) : ℝ) + 2) / 2) *
              (((j.factorial : ℝ) * ((j + l₁).factorial : ℝ)) /
                (((j - a₁).factorial : ℝ) * ((j + l₁ + a₁ + 1).factorial : ℝ))) *
              zernike2 (l₁ + 2 * a₁) l₁ ρ₁ *
            ((Real.sqrt (2 * ((l₂ + 2 * a₂ : ℕ) : ℝ) + 2) / 2) *
              ((((k - j).factorial : ℝ) * ((k - j + l₂).factorial : ℝ)) /
                (((k - j - a₂).factorial : ℝ) * ((k - j + l₂ + a₂ + 1).factorial : ℝ))) *
              zernike2 (l₂ + 2 * a₂) l₂ ρ₂)))
          = (hyperCoeff (-(α : ℝ)) ((β : ℝ) + 2) ((l : ℝ) + 2) k *
              ((k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ))) *
            (((j + l₁).factorial : ℝ) /
              (((j - a₁).factorial : ℝ) * ((j + l₁ + a₁ + 1).factorial : ℝ))) *
            (((k - j + l₂).factorial : ℝ) /
              (((k - j - a₂).factorial : ℝ) * ((k - j + l₂ + a₂ + 1).factorial : ℝ))) *
            (Real.sqrt (2 * ((l₁ + 2 * a₁ : ℕ) : ℝ) + 2) / 2) *
            (Real.sqrt (2 * ((l₂ + 2 * a₂ : ℕ) : ℝ) + 2) / 2) *
            zernike2 (l₁ + 2 * a₁) l₁ ρ₁ * zernike2 (l₂ + 2 * a₂) l₂ ρ₂ := by ring
      _ = _ := by rw [hcancel]
  rw [Finset.sum_congr rfl hterm]
  have hreindex :
      ∑ k ∈ Finset.range (α + 1), ∑ j ∈ Finset.range (k + 1),
        ∑ a₁ ∈ Finset.range (j + 1), ∑ a₂ ∈ Finset.range (k - j + 1), G k j a₁ a₂ =
      ∑ a₁ ∈ Finset.range (α + 1), ∑ a₂ ∈ Finset.range (α - a₁ + 1),
        ∑ k ∈ Finset.Icc (a₁ + a₂) α, ∑ j ∈ Finset.Icc a₁ (k - a₂), G k j a₁ a₂ := by
    simp_rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p _ => ⟨p.2.2.1, ⟨p.2.2.2, ⟨p.1, p.2.1⟩⟩⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      omega
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨k₁, j₁, a₁, b₁⟩
      rcases p₂ with ⟨k₂, j₂, a₂, b₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
      refine ⟨⟨q.2.2.1, ⟨q.2.2.2, ⟨q.1, q.2.1⟩⟩⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · intro p _; rfl
  rw [hreindex, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a₁ ha₁
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a₂ ha₂
  have ha12 : a₁ + a₂ ≤ α := by
    simp only [Finset.mem_range] at ha₁ ha₂
    omega
  unfold zernike4To2Coeff
  dsimp only
  rw [hl, if_pos ⟨hln, hev, ha12⟩]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [G, pref, α, β]
  ring

private lemma part5_direct (n l : ℕ) (hln : l ≤ n) (ρ γ ρ₁ ρ₂ : ℝ)
    (h1 : ρ₁ = ρ * Real.cos γ) (h2 : ρ₂ = ρ * Real.sin γ) :
    zernike4 n l ρ =
      if Even (n - l) then
        ∑ l₁ ∈ Finset.range (l + 1),
          ((l.choose l₁ : ℕ) : ℝ) * Real.cos γ ^ l₁ * Real.sin γ ^ (l - l₁) *
            ∑ a₁ ∈ Finset.range ((n - l) / 2 + 1),
              ∑ a₂ ∈ Finset.range ((n - l) / 2 - a₁ + 1),
                zernike4To2Coeff n l₁ (l - l₁) a₁ a₂ *
                  zernike2 (l₁ + 2 * a₁) l₁ ρ₁ *
                  zernike2 ((l - l₁) + 2 * a₂) (l - l₁) ρ₂
      else 0 := by
  by_cases hev : Even (n - l)
  · rw [if_pos hev]
    have hsum : ∀ l₁ ∈ Finset.range (l + 1),
        ((l.choose l₁ : ℕ) : ℝ) * Real.cos γ ^ l₁ * Real.sin γ ^ (l - l₁) *
          ∑ a₁ ∈ Finset.range ((n - l) / 2 + 1),
            ∑ a₂ ∈ Finset.range ((n - l) / 2 - a₁ + 1),
              zernike4To2Coeff n l₁ (l - l₁) a₁ a₂ *
                zernike2 (l₁ + 2 * a₁) l₁ ρ₁ *
                zernike2 ((l - l₁) + 2 * a₂) (l - l₁) ρ₂ =
        zernike4 n l ρ * ((Real.cos γ ^ 2) ^ l₁ * (Real.sin γ ^ 2) ^ (l - l₁) *
          ((l.choose l₁ : ℕ) : ℝ)) := by
      intro l₁ hl₁
      have hl₁' : l₁ ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₁)
      rw [← part3_expansion n l l₁ (l - l₁) (by omega) hln hev ρ γ ρ₁ ρ₂ h1 h2]
      rw [← pow_mul, ← pow_mul]
      ring
    rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum, ← add_pow,
      Real.cos_sq_add_sin_sq, one_pow, mul_one]
  · rw [if_neg hev]
    unfold zernike4
    rw [if_neg (fun h => hev h.2)]

private lemma prod_erase_sub_eq (a k : ℕ) (hk : k ≤ a) :
    ∏ m ∈ (Finset.range (a + 1)).erase k, ((m : ℝ) - (k : ℝ)) =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * ((a - k).factorial : ℝ) := by
  have hsplit : (Finset.range (a + 1)).erase k =
      Finset.range k ∪ Finset.Ioc k a := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ioc k a) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_range, Finset.mem_Ioc] at hm1 hm2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hleft : ∏ m ∈ Finset.range k, ((m : ℝ) - (k : ℝ)) = (-1 : ℝ) ^ k * (k.factorial : ℝ) := by
    have : ∏ m ∈ Finset.range k, ((m : ℝ) - (k : ℝ)) =
        ∏ m ∈ Finset.range k, (-1 : ℝ) * ((k - m : ℕ) : ℝ) := by
      apply Finset.prod_congr rfl
      intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      have h1 : (k - m) + m = k := by omega
      have h1' : ((k - m : ℕ) : ℝ) + (m : ℝ) = (k : ℝ) := by exact_mod_cast h1
      linarith
    rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    have hbij : ∏ m ∈ Finset.range k, ((k - m : ℕ) : ℝ) =
        ∏ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) := by
      refine Finset.prod_bij (fun m _ => k - 1 - m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_range] at hm₁ hm₂; omega
      · intro i hi; simp only [Finset.mem_range] at hi
        refine ⟨k - 1 - i, ?_, by omega⟩
        simp only [Finset.mem_range]; omega
      · intro m hm; simp only [Finset.mem_range] at hm
        congr 1; omega
    rw [hbij]
    clear hbij this hdisj hsplit hk a
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast; ring
  have hright : ∏ m ∈ Finset.Ioc k a, ((m : ℝ) - (k : ℝ)) = ((a - k).factorial : ℝ) := by
    have hbij : ∏ m ∈ Finset.Ioc k a, ((m : ℝ) - (k : ℝ)) =
        ∏ i ∈ Finset.range (a - k), ((i + 1 : ℕ) : ℝ) := by
      refine Finset.prod_bij (fun m _ => m - k - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Ioc, Finset.mem_range] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Ioc] at hm₁ hm₂; omega
      · intro i hi; simp only [Finset.mem_range] at hi
        refine ⟨k + i + 1, ?_, by omega⟩
        simp only [Finset.mem_Ioc]; omega
      · intro m hm; simp only [Finset.mem_Ioc] at hm
        have h1 : (m - k - 1) + 1 + k = m := by omega
        have h1' : (((m - k - 1) + 1 : ℕ) : ℝ) + (k : ℝ) = (m : ℝ) := by exact_mod_cast h1
        linarith
    rw [hbij]
    generalize a - k = d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast; ring
  rw [hleft, hright]

private lemma moment_zernike2Poly (l a j : ℕ) :
    ∑ k ∈ Finset.range (a + 1),
      (-1 : ℝ) ^ (a + k) *
        (((a + l + k).factorial : ℝ) /
          (((a - k).factorial : ℝ) * ((l + k).factorial : ℝ) * (k.factorial : ℝ))) /
        ((l + j + k + 1 : ℕ) : ℝ) =
      if a ≤ j then
        ((j.factorial : ℝ) * ((j + l).factorial : ℝ)) /
          (((j - a).factorial : ℝ) * ((j + l + a + 1).factorial : ℝ))
      else 0 := by
  let P : Polynomial ℝ := ∏ m ∈ Finset.range a, (Polynomial.X - Polynomial.C (m : ℝ))
  let c : ℕ → ℝ := fun k =>
    (-1 : ℝ) ^ (a + k) *
      (((a + l + k).factorial : ℝ) /
        (((a - k).factorial : ℝ) * ((l + k).factorial : ℝ) * (k.factorial : ℝ)))
  let Q : Polynomial ℝ := ∑ k ∈ Finset.range (a + 1),
    Polynomial.C (c k) *
      ∏ m ∈ (Finset.range (a + 1)).erase k, (Polynomial.X + Polynomial.C ((l + m + 1 : ℕ) : ℝ))
  have hdegP : P.natDegree ≤ a := by
    calc
      P.natDegree ≤ ∑ m ∈ Finset.range a, (Polynomial.X - Polynomial.C (m : ℝ)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _m ∈ Finset.range a, 1 := by
        apply Finset.sum_le_sum
        intro m _
        exact Polynomial.natDegree_X_sub_C_le (m : ℝ)
      _ = a := by simp
  have hdegQ : Q.natDegree ≤ a := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, ?_⟩
    intro k hk
    have hk' : k ∈ Finset.range (a + 1) := hk
    calc
      (Polynomial.C (c k) * ∏ m ∈ (Finset.range (a + 1)).erase k,
          (Polynomial.X + Polynomial.C ((l + m + 1 : ℕ) : ℝ))).natDegree
          ≤ (∏ m ∈ (Finset.range (a + 1)).erase k,
              (Polynomial.X + Polynomial.C ((l + m + 1 : ℕ) : ℝ))).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
      _ ≤ ∑ m ∈ (Finset.range (a + 1)).erase k,
            (Polynomial.X + Polynomial.C ((l + m + 1 : ℕ) : ℝ)).natDegree :=
            Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _m ∈ (Finset.range (a + 1)).erase k, 1 := by
            apply Finset.sum_le_sum
            intro m _
            exact (Polynomial.natDegree_X_add_C ((l + m + 1 : ℕ) : ℝ)).le
      _ = ((Finset.range (a + 1)).erase k).card := by simp
      _ = a := by rw [Finset.card_erase_of_mem hk', Finset.card_range]; omega
  have heval_eq : ∀ r ∈ Finset.range (a + 1),
      (P - Q).eval (-((l + r + 1 : ℕ) : ℝ)) = 0 := by
    intro r hr
    have hr' : r ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Polynomial.eval_sub, sub_eq_zero]
    have hP : P.eval (-((l + r + 1 : ℕ) : ℝ)) =
        (-1 : ℝ) ^ a * (((a + l + r).factorial : ℝ) / ((l + r).factorial : ℝ)) := by
      dsimp only [P]
      rw [Polynomial.eval_prod]
      have h1 : ∏ m ∈ Finset.range a, (-((l + r + 1 : ℕ) : ℝ) - (m : ℝ)) =
          ∏ m ∈ Finset.range a, (-1 : ℝ) * (((l + r : ℕ) : ℝ) + 1 + (m : ℝ)) := by
        apply Finset.prod_congr rfl
        intro m _; push_cast; ring
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      congr 1
      have hpoch := poch_nat_add_one (l + r) a
      unfold poch at hpoch
      rw [hpoch, show l + r + a = a + l + r by omega]
    have hQ : Q.eval (-((l + r + 1 : ℕ) : ℝ)) =
        c r * ((-1 : ℝ) ^ r * (r.factorial : ℝ) * ((a - r).factorial : ℝ)) := by
      dsimp only [Q]
      rw [Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single r]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        congr 1
        have h1 : ∏ m ∈ (Finset.range (a + 1)).erase r,
            (-((l + r + 1 : ℕ) : ℝ) + ((l + m + 1 : ℕ) : ℝ)) =
            ∏ m ∈ (Finset.range (a + 1)).erase r, ((m : ℝ) - (r : ℝ)) := by
          apply Finset.prod_congr rfl
          intro m _; push_cast; ring
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        rw [h1, prod_erase_sub_eq a r hr']
      · intro k hk hkr
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have hmem : r ∈ (Finset.range (a + 1)).erase k :=
          Finset.mem_erase.mpr ⟨hkr.symm, hr⟩
        have hzero : ∏ m ∈ (Finset.range (a + 1)).erase k,
            (Polynomial.X + Polynomial.C ((l + m + 1 : ℕ) : ℝ)).eval (-((l + r + 1 : ℕ) : ℝ)) =
            0 := by
          apply Finset.prod_eq_zero hmem
          simp
          ring
        rw [hzero, mul_zero]
      · intro h; exact absurd hr h
    rw [hP, hQ]
    dsimp only [c]
    rw [pow_add]
    have d1 : ((a - r).factorial : ℝ) ≠ 0 := by positivity
    have d2 : ((l + r).factorial : ℝ) ≠ 0 := by positivity
    have d3 : (r.factorial : ℝ) ≠ 0 := by positivity
    have hneg2 : (-1 : ℝ) ^ (r * 2) = 1 := by
      rw [mul_comm, pow_mul]; norm_num
    field_simp
    ring_nf
    rw [hneg2]
  have hPQ : P = Q := by
    by_contra hne
    have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_sub : (P - Q).natDegree ≤ a :=
      (Polynomial.natDegree_sub_le P Q).trans (max_le hdegP hdegQ)
    let pts : Finset ℝ := (Finset.range (a + 1)).image (fun r : ℕ => -((l + r + 1 : ℕ) : ℝ))
    have hcard : pts.card = a + 1 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range (a + 1)
      · intro r₁ r₂ h
        have h' : ((l + r₁ + 1 : ℕ) : ℝ) = ((l + r₂ + 1 : ℕ) : ℝ) := by linarith
        have h'' : l + r₁ + 1 = l + r₂ + 1 := by exact_mod_cast h'
        omega
    have hsub_roots : pts ⊆ (P - Q).roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def]
      exact heval_eq r hr
    have hle1 : a + 1 ≤ (P - Q).roots.toFinset.card := by
      rw [← hcard]; exact Finset.card_le_card hsub_roots
    have hle2 : (P - Q).roots.toFinset.card ≤ (P - Q).roots.card :=
      Multiset.toFinset_card_le _
    have hle3 : (P - Q).roots.card ≤ (P - Q).natDegree :=
      Polynomial.card_roots' (P - Q)
    omega
  have heval_j := congrArg (fun R : Polynomial ℝ => R.eval (j : ℝ)) hPQ
  let D : ℝ := ∏ m ∈ Finset.range (a + 1), ((j : ℝ) + ((l + m + 1 : ℕ) : ℝ))
  have hD_eq : D = ((j + l + a + 1).factorial : ℝ) / ((j + l).factorial : ℝ) := by
    have h1 : D = poch (((j + l : ℕ) : ℝ) + 1) (a + 1) := by
      dsimp only [D]
      unfold poch
      apply Finset.prod_congr rfl
      intro m _; push_cast; ring
    rw [h1, poch_nat_add_one (j + l) (a + 1), show j + l + (a + 1) = j + l + a + 1 by omega]
  have hD_pos : 0 < D := by
    rw [hD_eq]; positivity
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hQ_div : Q.eval (j : ℝ) / D =
      ∑ k ∈ Finset.range (a + 1), c k / ((l + j + k + 1 : ℕ) : ℝ) := by
    dsimp only [Q]
    rw [Polynomial.eval_finsetSum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hDsplit : D = ((l + j + k + 1 : ℕ) : ℝ) *
        ∏ m ∈ (Finset.range (a + 1)).erase k, ((j : ℝ) + ((l + m + 1 : ℕ) : ℝ)) := by
      dsimp only [D]
      rw [← Finset.mul_prod_erase (Finset.range (a + 1)) _ hk]
      congr 1; push_cast; ring
    have hprod_ne : ∏ m ∈ (Finset.range (a + 1)).erase k,
        ((j : ℝ) + ((l + m + 1 : ℕ) : ℝ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro m _; positivity
    have hlin_ne : ((l + j + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hDsplit]
    field_simp
  have hP_eval : P.eval (j : ℝ) =
      if a ≤ j then (j.factorial : ℝ) / ((j - a).factorial : ℝ) else 0 := by
    dsimp only [P]
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    split_ifs with haj
    · have h1 : ∏ m ∈ Finset.range a, ((j : ℝ) - (m : ℝ)) =
          ∏ i ∈ Finset.range a, (((j - a : ℕ) : ℝ) + 1 + (i : ℝ)) := by
        refine Finset.prod_bij (fun m _ => a - 1 - m) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
        · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_range] at hm₁ hm₂; omega
        · intro i hi; simp only [Finset.mem_range] at hi
          refine ⟨a - 1 - i, ?_, by omega⟩
          simp only [Finset.mem_range]; omega
        · intro m hm; simp only [Finset.mem_range] at hm
          have h2 : (j - a) + 1 + (a - 1 - m) + m = j := by omega
          have h2' : ((j - a : ℕ) : ℝ) + 1 + ((a - 1 - m : ℕ) : ℝ) + (m : ℝ) = (j : ℝ) := by
            exact_mod_cast h2
          linarith
      rw [h1]
      have hpoch := poch_nat_add_one (j - a) a
      unfold poch at hpoch
      rw [hpoch, show j - a + a = j by omega]
    · apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : j < a))
      ring
  rw [← hQ_div, ← heval_j, hP_eval, hD_eq]
  split_ifs with haj
  · have d1 : ((j - a).factorial : ℝ) ≠ 0 := by positivity
    have d2 : ((j + l).factorial : ℝ) ≠ 0 := by positivity
    have d3 : ((j + l + a + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · simp

private lemma integral_pow_mul_zernike2Poly (l a j : ℕ) :
    ∫ ρ in (0 : ℝ)..1, ρ ^ (2 * (l + j) + 1) * zernike2Poly l a (ρ ^ 2) =
      if a ≤ j then
        ((j.factorial : ℝ) * ((j + l).factorial : ℝ)) /
          (2 * ((j - a).factorial : ℝ) * ((j + l + a + 1).factorial : ℝ))
      else 0 := by
  unfold zernike2Poly
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ k ∈ Finset.range (a + 1),
        ∫ ρ in (0 : ℝ)..1,
          ρ ^ (2 * (l + j) + 1) *
            ((-1 : ℝ) ^ (a + k) *
              (((a + l + k).factorial : ℝ) /
                (((a - k).factorial : ℝ) * ((l + k).factorial : ℝ) * (k.factorial : ℝ))) *
              (ρ ^ 2) ^ k) =
        (1 / 2 : ℝ) *
          ((-1 : ℝ) ^ (a + k) *
            (((a + l + k).factorial : ℝ) /
              (((a - k).factorial : ℝ) * ((l + k).factorial : ℝ) * (k.factorial : ℝ))) /
            ((l + j + k + 1 : ℕ) : ℝ)) := by
      intro k _
      have hre : (fun ρ : ℝ =>
          ρ ^ (2 * (l + j) + 1) *
            ((-1 : ℝ) ^ (a + k) *
              (((a + l + k).factorial : ℝ) /
                (((a - k).factorial : ℝ) * ((l + k).factorial : ℝ) * (k.factorial : ℝ))) *
              (ρ ^ 2) ^ k)) =
          (fun ρ : ℝ =>
            ((-1 : ℝ) ^ (a + k) *
              (((a + l + k).factorial : ℝ) /
                (((a - k).factorial : ℝ) * ((l + k).factorial : ℝ) * (k.factorial : ℝ)))) *
              ρ ^ (2 * (l + j + k) + 1)) := by
        ext ρ
        rw [← pow_mul]
        have hpow : ρ ^ (2 * (l + j) + 1) * ρ ^ (2 * k) = ρ ^ (2 * (l + j + k) + 1) := by
          rw [← pow_add]; congr 1; omega
        calc
          ρ ^ (2 * (l + j) + 1) *
              ((-1 : ℝ) ^ (a + k) *
                (((a + l + k).factorial : ℝ) /
                  (((a - k).factorial : ℝ) * ((l + k).factorial : ℝ) * (k.factorial : ℝ))) *
                ρ ^ (2 * k))
              = ((-1 : ℝ) ^ (a + k) *
                  (((a + l + k).factorial : ℝ) /
                    (((a - k).factorial : ℝ) * ((l + k).factorial : ℝ) * (k.factorial : ℝ)))) *
                (ρ ^ (2 * (l + j) + 1) * ρ ^ (2 * k)) := by ring
          _ = _ := by rw [hpow]
      rw [hre, intervalIntegral.integral_const_mul, integral_pow]
      have hzero : (0 : ℝ) ^ (2 * (l + j + k) + 1 + 1) = 0 := by
        exact zero_pow (by omega)
      rw [one_pow, hzero, sub_zero]
      have hden : ((2 * (l + j + k) + 1 : ℕ) : ℝ) + 1 = 2 * ((l + j + k + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hden]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, moment_zernike2Poly l a j]
    split_ifs <;> ring
  · intro k _
    exact Continuous.intervalIntegrable (by fun_prop) 0 1

private lemma part2_orthonormal (l a b : ℕ) :
    ∫ ρ in (0 : ℝ)..1, zernike2 (l + 2 * a) l ρ * zernike2 (l + 2 * b) l ρ * ρ =
      if a = b then 1 else 0 := by
  suffices hle : ∀ a b : ℕ, b ≤ a →
      ∫ ρ in (0 : ℝ)..1, zernike2 (l + 2 * a) l ρ * zernike2 (l + 2 * b) l ρ * ρ =
        if a = b then 1 else 0 by
    rcases le_total b a with hba | hab
    · exact hle a b hba
    · have hcomm : (fun ρ : ℝ => zernike2 (l + 2 * a) l ρ * zernike2 (l + 2 * b) l ρ * ρ) =
          (fun ρ : ℝ => zernike2 (l + 2 * b) l ρ * zernike2 (l + 2 * a) l ρ * ρ) := by
        ext ρ; ring
      rw [hcomm, hle b a hab]
      by_cases h : a = b
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h)]
  intro a b hba
  have hfn : (fun ρ : ℝ => zernike2 (l + 2 * a) l ρ * zernike2 (l + 2 * b) l ρ * ρ) =
      (fun ρ : ℝ =>
        (Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2) *
          Real.sqrt (2 * ((l + 2 * b : ℕ) : ℝ) + 2)) *
          ∑ j ∈ Finset.range (b + 1),
            ((-1 : ℝ) ^ (b + j) *
              (((b + l + j).factorial : ℝ) /
                (((b - j).factorial : ℝ) * ((l + j).factorial : ℝ) * (j.factorial : ℝ)))) *
              (ρ ^ (2 * (l + j) + 1) * zernike2Poly l a (ρ ^ 2))) := by
    ext ρ
    rw [zernike2_eq_poly l a ρ, zernike2_eq_poly l b ρ]
    have hzb : zernike2Poly l b (ρ ^ 2) =
        ∑ j ∈ Finset.range (b + 1),
          (-1 : ℝ) ^ (b + j) *
            (((b + l + j).factorial : ℝ) /
              (((b - j).factorial : ℝ) * ((l + j).factorial : ℝ) * (j.factorial : ℝ))) *
            (ρ ^ 2) ^ j := rfl
    rw [hzb]
    have hpull : (Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2) * ρ ^ l * zernike2Poly l a (ρ ^ 2)) *
        (Real.sqrt (2 * ((l + 2 * b : ℕ) : ℝ) + 2) * ρ ^ l *
          ∑ j ∈ Finset.range (b + 1),
            (-1 : ℝ) ^ (b + j) *
              (((b + l + j).factorial : ℝ) /
                (((b - j).factorial : ℝ) * ((l + j).factorial : ℝ) * (j.factorial : ℝ))) *
              (ρ ^ 2) ^ j) * ρ =
        (Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2) *
          Real.sqrt (2 * ((l + 2 * b : ℕ) : ℝ) + 2)) *
        ∑ j ∈ Finset.range (b + 1),
          ((-1 : ℝ) ^ (b + j) *
            (((b + l + j).factorial : ℝ) /
              (((b - j).factorial : ℝ) * ((l + j).factorial : ℝ) * (j.factorial : ℝ)))) *
            ((ρ ^ l * ρ ^ l * (ρ ^ 2) ^ j * ρ) * zernike2Poly l a (ρ ^ 2)) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hpull]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    congr 1
    rw [← pow_mul, ← pow_add, ← pow_add]
    have hpow : ρ ^ (l + l + 2 * j) * ρ = ρ ^ (2 * (l + j) + 1) := by
      rw [← pow_succ]; congr 1; omega
    exact hpow
  rw [hfn, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_pow_mul_zernike2Poly]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl]
      rw [Finset.sum_eq_single a]
      · rw [if_pos le_rfl]
        have hev : (-1 : ℝ) ^ (a + a) = 1 := by
          rw [show a + a = 2 * a by omega, pow_mul]; norm_num
        have hsq : Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2) *
            Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2) = 2 * ((l + 2 * a : ℕ) : ℝ) + 2 :=
          Real.mul_self_sqrt (by positivity)
        have hfac : ((a + l + a + 1).factorial : ℝ) =
            (2 * (a : ℝ) + (l : ℝ) + 1) * ((a + l + a).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hcomm : ((l + a).factorial : ℝ) = ((a + l).factorial : ℝ) := by
          congr 2; omega
        rw [hev, hsq, hfac, hcomm]
        simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one]
        have d1 : (a.factorial : ℝ) ≠ 0 := by positivity
        have d2 : ((a + l).factorial : ℝ) ≠ 0 := by positivity
        have d3 : ((a + l + a).factorial : ℝ) ≠ 0 := by positivity
        have d4 : (2 * (a : ℝ) + (l : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        push_cast; ring
      · intro j hj hja
        have hjlt : j < a := by
          have := Finset.mem_range.mp hj
          omega
        rw [if_neg (not_le.mpr hjlt), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) h
    · rw [if_neg hab]
      have hzero : ∀ j ∈ Finset.range (b + 1),
          ((-1 : ℝ) ^ (b + j) *
            (((b + l + j).factorial : ℝ) /
              (((b - j).factorial : ℝ) * ((l + j).factorial : ℝ) * (j.factorial : ℝ)))) *
            (if a ≤ j then
              ((j.factorial : ℝ) * ((j + l).factorial : ℝ)) /
                (2 * ((j - a).factorial : ℝ) * ((j + l + a + 1).factorial : ℝ))
            else 0) = 0 := by
        intro j hj
        have hjlt : j < a := by
          have := Finset.mem_range.mp hj
          omega
        rw [if_neg (not_le.mpr hjlt), mul_zero]
      rw [Finset.sum_eq_zero hzero, mul_zero]
  · intro j _
    exact Continuous.intervalIntegrable (by unfold zernike2Poly; fun_prop) 0 1

private noncomputable def zernike2AsPoly (l a : ℕ) : Polynomial ℝ :=
  Polynomial.C (Real.sqrt (2 * ((l + 2 * a : ℕ) : ℝ) + 2)) * Polynomial.X ^ l *
    ∑ k ∈ Finset.range (a + 1),
      Polynomial.C
        ((-1 : ℝ) ^ (a + k) *
          (((a + l + k).factorial : ℝ) /
            (((a - k).factorial : ℝ) * ((l + k).factorial : ℝ) * (k.factorial : ℝ)))) *
      (Polynomial.X ^ 2) ^ k

private lemma zernike2AsPoly_eval (l a : ℕ) (ρ : ℝ) :
    (zernike2AsPoly l a).eval ρ = zernike2 (l + 2 * a) l ρ := by
  rw [zernike2_eq_poly l a ρ]
  unfold zernike2AsPoly zernike2Poly
  simp [Polynomial.eval_finsetSum]

private lemma poly_eq_zero_of_Icc {p : Polynomial ℝ}
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), p.eval x = 0) : p = 0 := by
  by_contra hne
  have hinf : (Set.Icc (0 : ℝ) (1 / 2)).Infinite := Set.Icc_infinite (by norm_num)
  have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ (p.roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hp x hx
  exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)

private lemma polar_rep_of_Icc {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hy : y ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ ρ γ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 ≤ γ ∧ γ ≤ Real.pi / 2 ∧
      ρ * Real.cos γ = x ∧ ρ * Real.sin γ = y := by
  by_cases hxy : x = 0 ∧ y = 0
  · refine ⟨0, 0, le_rfl, zero_le_one, le_rfl, by positivity, ?_, ?_⟩ <;> simp [hxy.1, hxy.2]
  · let ρ := Real.sqrt (x ^ 2 + y ^ 2)
    have hsq_pos : 0 < x ^ 2 + y ^ 2 := by
      rcases not_and_or.mp hxy with hx0 | hy0
      · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
        linarith [sq_nonneg y]
      · have : 0 < y ^ 2 := sq_pos_of_ne_zero hy0
        linarith [sq_nonneg x]
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hsq_pos
    have hρ_sq : ρ ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (le_of_lt hsq_pos)
    have hρ_le : ρ ≤ 1 := by
      have h1 : x ^ 2 + y ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
      calc
        ρ = Real.sqrt (x ^ 2 + y ^ 2) := rfl
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
        _ = 1 := Real.sqrt_one
    have hxr_nonneg : 0 ≤ x / ρ := div_nonneg hx.1 (le_of_lt hρ_pos)
    have hxr_le : x / ρ ≤ 1 := by
      rw [div_le_one hρ_pos]
      have h1 : x ^ 2 ≤ ρ ^ 2 := by linarith [sq_nonneg y]
      nlinarith [hx.1, hρ_pos]
    let γ := Real.arccos (x / ρ)
    have hγ_nonneg : 0 ≤ γ := Real.arccos_nonneg _
    have hγ_le : γ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hxr_nonneg
    have hcos : ρ * Real.cos γ = x := by
      rw [Real.cos_arccos (by linarith) hxr_le]
      field_simp [ne_of_gt hρ_pos]
    have hsin : ρ * Real.sin γ = y := by
      rw [Real.sin_arccos]
      have h1 : 1 - (x / ρ) ^ 2 = (y / ρ) ^ 2 := by
        field_simp [ne_of_gt hρ_pos]
        linarith
      rw [h1, Real.sqrt_sq (div_nonneg hy.1 (le_of_lt hρ_pos))]
      field_simp [ne_of_gt hρ_pos]
    exact ⟨ρ, γ, le_of_lt hρ_pos, hρ_le, hγ_nonneg, hγ_le, hcos, hsin⟩

private lemma part4_uniqueness (n l l₁ l₂ : ℕ) (hl : l₁ + l₂ = l) (hln : l ≤ n)
    (hev : Even (n - l)) (c : ℕ → ℕ → ℝ)
    (hc : ∀ ρ γ : ℝ, 0 ≤ ρ → ρ ≤ 1 → 0 ≤ γ → γ ≤ Real.pi / 2 →
      zernike4 n l ρ * Real.cos γ ^ l₁ * Real.sin γ ^ l₂ =
        ∑ a₁ ∈ Finset.range ((n - l) / 2 + 1),
          ∑ a₂ ∈ Finset.range ((n - l) / 2 - a₁ + 1),
            c a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ (ρ * Real.cos γ) *
              zernike2 (l₂ + 2 * a₂) l₂ (ρ * Real.sin γ))
    (b₁ b₂ : ℕ) (hb : b₁ + b₂ ≤ (n - l) / 2) :
    c b₁ b₂ = zernike4To2Coeff n l₁ l₂ b₁ b₂ := by
  let α := (n - l) / 2
  let d : ℕ → ℕ → ℝ := fun a₁ a₂ => c a₁ a₂ - zernike4To2Coeff n l₁ l₂ a₁ a₂
  have hzero_Icc : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2),
      ∑ a₁ ∈ Finset.range (α + 1), ∑ a₂ ∈ Finset.range (α - a₁ + 1),
        d a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ x * zernike2 (l₂ + 2 * a₂) l₂ y = 0 := by
    intro x hx y hy
    obtain ⟨ρ, γ, hρ0, hρ1, hγ0, hγ1, hcos, hsin⟩ := polar_rep_of_Icc hx hy
    have h1 := hc ρ γ hρ0 hρ1 hγ0 hγ1
    have h2 := part3_expansion n l l₁ l₂ hl hln hev ρ γ x y hcos.symm hsin.symm
    rw [hcos, hsin] at h1
    have hdiff :
        (∑ a₁ ∈ Finset.range (α + 1), ∑ a₂ ∈ Finset.range (α - a₁ + 1),
          c a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ x * zernike2 (l₂ + 2 * a₂) l₂ y) -
        (∑ a₁ ∈ Finset.range (α + 1), ∑ a₂ ∈ Finset.range (α - a₁ + 1),
          zernike4To2Coeff n l₁ l₂ a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ x *
            zernike2 (l₂ + 2 * a₂) l₂ y) = 0 := by
      linarith
    rw [← Finset.sum_sub_distrib] at hdiff
    convert hdiff using 1
    apply Finset.sum_congr rfl
    intro a₁ _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a₂ _
    dsimp only [d]; ring
  have hzero_xIcc : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ y : ℝ,
      ∑ a₁ ∈ Finset.range (α + 1), ∑ a₂ ∈ Finset.range (α - a₁ + 1),
        d a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ x * zernike2 (l₂ + 2 * a₂) l₂ y = 0 := by
    intro x hx y
    let py : Polynomial ℝ := ∑ a₁ ∈ Finset.range (α + 1), ∑ a₂ ∈ Finset.range (α - a₁ + 1),
      Polynomial.C (d a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ x) * zernike2AsPoly l₂ a₂
    have hpy_eval : ∀ t : ℝ, py.eval t =
        ∑ a₁ ∈ Finset.range (α + 1), ∑ a₂ ∈ Finset.range (α - a₁ + 1),
          d a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ x * zernike2 (l₂ + 2 * a₂) l₂ t := by
      intro t
      dsimp only [py]
      simp [Polynomial.eval_finsetSum, zernike2AsPoly_eval]
    have hpy0 : py = 0 := poly_eq_zero_of_Icc fun t ht => by rw [hpy_eval t]; exact hzero_Icc x hx t ht
    rw [← hpy_eval y, hpy0, Polynomial.eval_zero]
  have hzero_all : ∀ x y : ℝ,
      ∑ a₁ ∈ Finset.range (α + 1), ∑ a₂ ∈ Finset.range (α - a₁ + 1),
        d a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ x * zernike2 (l₂ + 2 * a₂) l₂ y = 0 := by
    intro x y
    let px : Polynomial ℝ := ∑ a₁ ∈ Finset.range (α + 1), ∑ a₂ ∈ Finset.range (α - a₁ + 1),
      Polynomial.C (d a₁ a₂ * zernike2 (l₂ + 2 * a₂) l₂ y) * zernike2AsPoly l₁ a₁
    have hpx_eval : ∀ t : ℝ, px.eval t =
        ∑ a₁ ∈ Finset.range (α + 1), ∑ a₂ ∈ Finset.range (α - a₁ + 1),
          d a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ t * zernike2 (l₂ + 2 * a₂) l₂ y := by
      intro t
      dsimp only [px]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        zernike2AsPoly_eval]
      apply Finset.sum_congr rfl
      intro a₁ _
      apply Finset.sum_congr rfl
      intro a₂ _; ring
    have hpx0 : px = 0 := poly_eq_zero_of_Icc fun t ht => by rw [hpx_eval t]; exact hzero_xIcc t ht y
    rw [← hpx_eval x, hpx0, Polynomial.eval_zero]
  have hproj_y : ∀ x : ℝ,
      ∑ a₁ ∈ Finset.range (α + 1),
        (if b₂ ≤ α - a₁ then d a₁ b₂ else 0) * zernike2 (l₁ + 2 * a₁) l₁ x = 0 := by
    intro x
    have h0 : ∫ y in (0 : ℝ)..1,
        (∑ a₁ ∈ Finset.range (α + 1), ∑ a₂ ∈ Finset.range (α - a₁ + 1),
          d a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ x * zernike2 (l₂ + 2 * a₂) l₂ y) *
          zernike2 (l₂ + 2 * b₂) l₂ y * y = 0 := by
      have : (fun y : ℝ =>
          (∑ a₁ ∈ Finset.range (α + 1), ∑ a₂ ∈ Finset.range (α - a₁ + 1),
            d a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ x * zernike2 (l₂ + 2 * a₂) l₂ y) *
            zernike2 (l₂ + 2 * b₂) l₂ y * y) = fun _ => 0 := by
        ext y; rw [hzero_all x y]; ring
      rw [this, intervalIntegral.integral_zero]
    refine Eq.trans ?_ h0
    have hre : (fun y : ℝ =>
        (∑ a₁ ∈ Finset.range (α + 1), ∑ a₂ ∈ Finset.range (α - a₁ + 1),
          d a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ x * zernike2 (l₂ + 2 * a₂) l₂ y) *
          zernike2 (l₂ + 2 * b₂) l₂ y * y) =
        (fun y : ℝ =>
          ∑ a₁ ∈ Finset.range (α + 1), ∑ a₂ ∈ Finset.range (α - a₁ + 1),
            (d a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ x) *
              (zernike2 (l₂ + 2 * a₂) l₂ y * zernike2 (l₂ + 2 * b₂) l₂ y * y)) := by
      ext y
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a₁ _
      apply Finset.sum_congr rfl
      intro a₂ _; ring
    rw [hre, intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro a₁ _
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, part2_orthonormal l₂]
        by_cases hb2 : b₂ ≤ α - a₁
        · rw [if_pos hb2]
          rw [Finset.sum_eq_single b₂]
          · simp
          · intro a₂ _ hne; rw [if_neg hne, mul_zero]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [if_neg hb2, zero_mul]
          symm
          apply Finset.sum_eq_zero
          intro a₂ ha₂
          have hne : a₂ ≠ b₂ := by
            have := Finset.mem_range.mp ha₂
            omega
          rw [if_neg hne, mul_zero]
      · intro a₂ _
        have hcont : Continuous (fun y : ℝ =>
            (d a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ x) *
              (zernike2 (l₂ + 2 * a₂) l₂ y * zernike2 (l₂ + 2 * b₂) l₂ y * y)) := by
          simp_rw [zernike2_eq_poly, zernike2Poly]
          fun_prop
        exact hcont.intervalIntegrable 0 1
    · intro a₁ _
      have hcont : Continuous (fun y : ℝ =>
          ∑ a₂ ∈ Finset.range (α - a₁ + 1),
            (d a₁ a₂ * zernike2 (l₁ + 2 * a₁) l₁ x) *
              (zernike2 (l₂ + 2 * a₂) l₂ y * zernike2 (l₂ + 2 * b₂) l₂ y * y)) := by
        simp_rw [zernike2_eq_poly, zernike2Poly]
        fun_prop
      exact hcont.intervalIntegrable 0 1
  have hproj_x : d b₁ b₂ = 0 := by
    have h0 : ∫ x in (0 : ℝ)..1,
        (∑ a₁ ∈ Finset.range (α + 1),
          (if b₂ ≤ α - a₁ then d a₁ b₂ else 0) * zernike2 (l₁ + 2 * a₁) l₁ x) *
          zernike2 (l₁ + 2 * b₁) l₁ x * x = 0 := by
      have : (fun x : ℝ =>
          (∑ a₁ ∈ Finset.range (α + 1),
            (if b₂ ≤ α - a₁ then d a₁ b₂ else 0) * zernike2 (l₁ + 2 * a₁) l₁ x) *
            zernike2 (l₁ + 2 * b₁) l₁ x * x) = fun _ => 0 := by
        ext x; rw [hproj_y x]; ring
      rw [this, intervalIntegral.integral_zero]
    refine Eq.trans ?_ h0
    have hre : (fun x : ℝ =>
        (∑ a₁ ∈ Finset.range (α + 1),
          (if b₂ ≤ α - a₁ then d a₁ b₂ else 0) * zernike2 (l₁ + 2 * a₁) l₁ x) *
          zernike2 (l₁ + 2 * b₁) l₁ x * x) =
        (fun x : ℝ =>
          ∑ a₁ ∈ Finset.range (α + 1),
            (if b₂ ≤ α - a₁ then d a₁ b₂ else 0) *
              (zernike2 (l₁ + 2 * a₁) l₁ x * zernike2 (l₁ + 2 * b₁) l₁ x * x)) := by
      ext x
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a₁ _; ring
    rw [hre, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, part2_orthonormal l₁]
      rw [Finset.sum_eq_single b₁]
      · rw [if_pos (by omega : b₂ ≤ α - b₁), if_pos rfl, mul_one]
      · intro a₁ _ hne; rw [if_neg hne, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro a₁ _
      have hcont : Continuous (fun x : ℝ =>
          (if b₂ ≤ α - a₁ then d a₁ b₂ else 0) *
            (zernike2 (l₁ + 2 * a₁) l₁ x * zernike2 (l₁ + 2 * b₁) l₁ x * x)) := by
        simp_rw [zernike2_eq_poly, zernike2Poly]
        fun_prop
      exact hcont.intervalIntegrable 0 1
  exact sub_eq_zero.mp hproj_x

private lemma hyper_at_zero (a b c : ℝ) (m : ℕ) : hyper a b c 0 m = 1 := by
  unfold hyper
  rw [Finset.sum_eq_single 0]
  · simp [hyperCoeff, poch]
  · intro k _ hk0
    rw [zero_pow hk0, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h

private lemma part1_naive_product (n l : ℕ) (hln : l ≤ n) (hev : Even (n - l)) :
    (∀ ρ γ : ℝ, 0 ≤ ρ → ρ ≤ 1 → 0 ≤ γ → γ ≤ Real.pi / 2 →
      zernike4 n l ρ = zernike2 n l (ρ * Real.cos γ) * zernike2 n l (ρ * Real.sin γ)) ↔
      n = 0 ∧ l = 0 := by
  constructor
  · intro h
    by_cases hl0 : l = 0
    · subst hl0
      have h0 := h 0 0 le_rfl zero_le_one le_rfl (by positivity)
      simp only [zero_mul] at h0
      unfold zernike4 zernike2 at h0
      have hcond0 : 0 ≤ n ∧ Even (n - 0) := ⟨hln, hev⟩
      simp only [if_pos hcond0] at h0
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num] at h0
      simp only [hyper_at_zero, pow_zero, mul_one, Nat.sub_zero, Nat.add_zero] at h0
      obtain ⟨α, hαn⟩ := hev
      have h2α : n = 2 * α := by omega
      have hdiv : n / 2 = α := by omega
      rw [hdiv] at h0
      have hch1 : ((α + 1).choose α : ℝ) = (α : ℝ) + 1 := by
        rw [Nat.choose_succ_self_right]; push_cast; ring
      have hch2 : (α.choose α : ℝ) = 1 := by simp
      rw [hch1, hch2] at h0
      have hsq := congrArg (fun t : ℝ => t ^ 2) h0
      have hpos1 : (0 : ℝ) ≤ 2 * (n : ℝ) + 4 := by positivity
      have hpos2 : (0 : ℝ) ≤ 2 * (n : ℝ) + 2 := by positivity
      have hlhs : ((-1 : ℝ) ^ α * Real.sqrt (2 * (n : ℝ) + 4) * ((α : ℝ) + 1)) ^ 2 =
          (2 * (n : ℝ) + 4) * ((α : ℝ) + 1) ^ 2 := by
        have h1 : ((-1 : ℝ) ^ α) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc
          ((-1 : ℝ) ^ α * Real.sqrt (2 * (n : ℝ) + 4) * ((α : ℝ) + 1)) ^ 2
              = ((-1 : ℝ) ^ α) ^ 2 * (Real.sqrt (2 * (n : ℝ) + 4)) ^ 2 * ((α : ℝ) + 1) ^ 2 := by
                ring
          _ = (2 * (n : ℝ) + 4) * ((α : ℝ) + 1) ^ 2 := by rw [h1, Real.sq_sqrt hpos1, one_mul]
      have hrhs : ((-1 : ℝ) ^ α * Real.sqrt (2 * (n : ℝ) + 2) * 1 *
          ((-1 : ℝ) ^ α * Real.sqrt (2 * (n : ℝ) + 2) * 1)) ^ 2 = (2 * (n : ℝ) + 2) ^ 2 := by
        have h1 : ((-1 : ℝ) ^ α) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h2 : (-1 : ℝ) ^ α * Real.sqrt (2 * (n : ℝ) + 2) * 1 *
            ((-1 : ℝ) ^ α * Real.sqrt (2 * (n : ℝ) + 2) * 1) =
            ((-1 : ℝ) ^ α) ^ 2 * (Real.sqrt (2 * (n : ℝ) + 2)) ^ 2 := by ring
        rw [h2, h1, Real.sq_sqrt hpos2, one_mul]
      rw [hlhs, hrhs, h2α] at hsq
      push_cast at hsq
      have hcube : ((α : ℝ) + 1) ^ 3 = (2 * (α : ℝ) + 1) ^ 2 := by linarith
      have hα0 : α = 0 := by
        rcases α with _ | _ | α
        · rfl
        · push_cast at hcube; norm_num at hcube
        · exfalso
          have hge : (2 : ℝ) ≤ ((α + 2 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith
      exact ⟨by omega, rfl⟩
    · exfalso
      let α := (n - l) / 2
      let β := (n + l) / 2
      let f : ℝ → ℝ := fun ρ => hyper (-(α : ℝ)) ((β : ℝ) + 2) ((l : ℝ) + 2) (ρ ^ 2) α
      have hf_cont : Continuous f := by
        dsimp only [f]
        unfold hyper
        fun_prop
      have hf0 : f 0 = 1 := by
        dsimp only [f]
        rw [show (0 : ℝ) ^ 2 = 0 by norm_num, hyper_at_zero]
      have hnear : ∀ᶠ ρ in nhds (0 : ℝ), (0 : ℝ) < f ρ := by
        have h1 := (hf_cont.continuousAt (x := (0 : ℝ))).tendsto
        rw [hf0] at h1
        exact h1.eventually (Ioi_mem_nhds zero_lt_one)
      rw [Metric.eventually_nhds_iff] at hnear
      obtain ⟨ε, hε, hball⟩ := hnear
      let ρ := min (1 : ℝ) (ε / 2)
      have hρ_pos : 0 < ρ := lt_min zero_lt_one (by linarith)
      have hρ_le : ρ ≤ 1 := min_le_left _ _
      have hdist : dist ρ 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hfρ : 0 < f ρ := hball hdist
      have heq := h ρ 0 (le_of_lt hρ_pos) hρ_le le_rfl (by positivity)
      rw [Real.sin_zero, mul_zero] at heq
      have hzr : zernike2 n l 0 = 0 := by
        unfold zernike2
        rw [if_pos ⟨hln, hev⟩]
        dsimp only
        rw [zero_pow hl0]
        ring
      rw [hzr, mul_zero] at heq
      unfold zernike4 at heq
      rw [if_pos ⟨hln, hev⟩] at heq
      dsimp only at heq
      have hch_pos : (0 : ℝ) < (((β + 1).choose α : ℕ) : ℝ) := by
        have hle : α ≤ β + 1 := by omega
        have : 0 < (β + 1).choose α := Nat.choose_pos hle
        exact_mod_cast this
      have hne1 : (-1 : ℝ) ^ α ≠ 0 := pow_ne_zero α (by norm_num)
      have hne2 : Real.sqrt (2 * (n : ℝ) + 4) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hne3 : (((β + 1).choose α : ℕ) : ℝ) ≠ 0 := ne_of_gt hch_pos
      have hne4 : ρ ^ l ≠ 0 := pow_ne_zero l (ne_of_gt hρ_pos)
      have hne5 : f ρ ≠ 0 := ne_of_gt hfρ
      have hprod_ne : (-1 : ℝ) ^ α * Real.sqrt (2 * (n : ℝ) + 4) *
          (((β + 1).choose α : ℕ) : ℝ) * ρ ^ l * f ρ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hne4) hne5
      exact hprod_ne heq
  · rintro ⟨rfl, rfl⟩ ρ γ _ _ _ _
    unfold zernike4 zernike2
    have hcond : 0 ≤ 0 ∧ Even (0 - 0) := ⟨le_rfl, ⟨0, rfl⟩⟩
    simp only [if_pos hcond]
    simp only [Nat.sub_self, Nat.zero_div, pow_zero, one_mul, mul_one,
      Nat.choose_zero_right, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, neg_zero]
    have h1 : hyper 0 2 2 (ρ ^ 2) 0 = 1 := by simp [hyper, hyperCoeff, poch]
    have h2 : hyper 0 1 1 ((ρ * Real.cos γ) ^ 2) 0 = 1 := by simp [hyper, hyperCoeff, poch]
    have h3 : hyper 0 1 1 ((ρ * Real.sin γ) ^ 2) 0 = 1 := by simp [hyper, hyperCoeff, poch]
    rw [h1, h2, h3]
    simp only [mul_one]
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

end OMA.P_mo_223661_c3

theorem OMA.solution : type_of% @OMA.S_mo_223661_c3.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_223661_c3.part1_naive_product
  · exact OMA.P_mo_223661_c3.part2_orthonormal
  · exact OMA.P_mo_223661_c3.part3_expansion
  · exact OMA.P_mo_223661_c3.part4_uniqueness
  · exact OMA.P_mo_223661_c3.part5_direct
