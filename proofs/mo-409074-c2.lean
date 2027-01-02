import OMAStatements.S_mo_409074_c2

open OMA.S_mo_409074_c2
open Filter Topology

private theorem encoding_bound (L : List ℕ) (h : ∀ d ∈ L, d < 10) :
    Nat.ofDigits 10 L < 10 ^ L.length := by
  induction L with
  | nil => decide
  | cons d L ih =>
    have hd := h d (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    change d + 10 * Nat.ofDigits 10 L < 10 ^ L.length * 10
    omega

private theorem digits_bound (n : ℕ) : ∀ d ∈ digitsUpTo n, d < 10 := by
  intro d hd
  obtain ⟨i, hi, hd⟩ := List.mem_flatMap.mp hd
  exact Nat.digits_lt_base (by decide) hd

private theorem length_bound (n : ℕ) : n ≤ D n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hn : Nat.digits 10 (n + 1) ≠ [] := by
      intro he
      have h := Nat.ofDigits_digits 10 (n + 1)
      rw [he] at h
      simp [Nat.ofDigits] at h
    have hp : 0 < (Nat.digits 10 (n + 1)).length :=
      List.length_pos_iff.mpr hn
    unfold D digitsUpTo at *
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

private theorem count_bound (n : ℕ) : (P n).ncard ≤ 10 ^ D n := by
  have hs : P n ⊆ (↑(Finset.range (10 ^ D n)) : Set ℕ) := by
    rintro m ⟨⟨L, hL, rfl⟩, _⟩
    simpa only [Finset.mem_coe, Finset.mem_range, D, hL.length_eq] using
      encoding_bound L (fun d hd => digits_bound n d (hL.mem_iff.mp hd))
  simpa using Set.ncard_le_ncard hs (Finset.finite_toSet _)

private theorem factorial_bound (d : ℕ) (hd : 100 ≤ d) :
    2 * 10 ^ d ≤ (d - 1).factorial := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction j with
  | zero => decide
  | succ j ih =>
    have he : 100 + (j + 1) - 1 = (100 + j - 1) + 1 := by omega
    rw [Nat.add_succ, pow_succ]
    change 2 * (10 ^ (100 + j) * 10) ≤ (100 + (j + 1) - 1).factorial
    rw [he, Nat.factorial_succ]
    calc
      _ = 10 * (2 * 10 ^ (100 + j)) := by ring
      _ ≤ 10 * (100 + j - 1).factorial := Nat.mul_le_mul_left _ ih
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409074_c2.main) := by
  intro h
  have hu : ∀ᶠ k : ℕ in atTop,
      ((Nat.factorial (D (3*k+1) - 1) : ℝ) / (P (3*k+1)).ncard) < 2 :=
    h.eventually (gt_mem_nhds (by norm_num))
  have hl : ∀ᶠ k : ℕ in atTop,
      (0 : ℝ) < ((Nat.factorial (D (3*k+1) - 1) : ℝ) / (P (3*k+1)).ncard) :=
    h.eventually (lt_mem_nhds (by norm_num))
  have hk : ∀ᶠ k : ℕ in atTop, 100 ≤ k := eventually_ge_atTop 100
  obtain ⟨k, hu, hl, hk⟩ := (hu.and (hl.and hk)).exists
  have hD := length_bound (3*k+1)
  have hc := count_bound (3*k+1)
  have hf := factorial_bound (D (3*k+1)) (by omega)
  have hp : (0 : ℝ) < (P (3*k+1)).ncard := by
    by_contra! hn
    have hz : ((P (3*k+1)).ncard : ℝ) = 0 :=
      le_antisymm hn (Nat.cast_nonneg _)
    rw [hz, div_zero] at hl
    exact (lt_irrefl _ hl)
  have hm := (div_lt_iff₀ hp).mp hu
  have hn : 2 * (P (3*k+1)).ncard ≤ (D (3*k+1) - 1).factorial :=
    le_trans (Nat.mul_le_mul_left _ hc) hf
  have hr : 2 * ((P (3*k+1)).ncard : ℝ) ≤
      ((D (3*k+1) - 1).factorial : ℝ) := by exact_mod_cast hn
  exact (not_lt_of_ge hr) hm
