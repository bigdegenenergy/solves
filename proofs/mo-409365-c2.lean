import OMAStatements.S_mo_409365_c2

open OMA.S_mo_409365_c2

private theorem rowLoss {n : ℕ} (u : Fin n → ℚ) (x : ℚ) (p : Row n) (k : ℤ) :
    loss u x (entry p k) =
      |(x - dotQ u p.1) * (p.2.val : ℚ) - (k : ℚ)| / (p.2.val : ℚ) := by
  have hp : (0 : ℚ) < p.2.val := by exact_mod_cast p.2.pos
  unfold loss entry
  dsimp only
  nth_rw 3 [← abs_of_pos hp]
  rw [← abs_div]
  congr 1
  field_simp
  <;> ring

private theorem bestRow {n : ℕ} (u : Fin n → ℚ) (x : ℚ) (p : Row n) (k : ℤ) :
    loss u x (project u x p) ≤ loss u x (entry p k) := by
  unfold project
  rw [rowLoss, rowLoss]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact round_le _ _

private theorem smallRow {n : ℕ} (u : Fin n → ℚ) (x : ℚ) (p : Row n) :
    loss u x (project u x p) ≤ 1 / (2 * (p.2.val : ℚ)) := by
  unfold project
  rw [rowLoss]
  rw [mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right (abs_sub_round _ ) (by positivity)

private theorem bestList {n : ℕ} (u : Fin n → ℚ) (x : ℚ) (p : Row n)
    (ps : List (Row n)) :
    feasible (p :: ps) (recover u x p ps) ∧
      ∀ a, feasible (p :: ps) a → loss u x (recover u x p ps) ≤ loss u x a := by
  induction ps generalizing p with
  | nil =>
    constructor
    · exact ⟨p, by simp, _, rfl⟩
    · rintro a ⟨q, hq, k, rfl⟩
      simp at hq
      subst q
      exact bestRow u x p k
  | cons q qs ih =>
    obtain ⟨hf, hm⟩ := ih q
    have hf' : feasible (p :: q :: qs) (recover u x q qs) := by
      obtain ⟨s, hs, k, he⟩ := hf
      exact ⟨s, List.mem_cons_of_mem _ hs, k, he⟩
    simp only [recover]
    split
    · rename_i h
      refine ⟨⟨p, by simp, _, rfl⟩, ?_⟩
      rintro a ⟨s, hs, k, rfl⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · exact bestRow u x s k
      · exact h.trans (hm _ ⟨s, hs, k, rfl⟩)
    · rename_i h
      refine ⟨hf', ?_⟩
      rintro a ⟨s, hs, k, rfl⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · exact (le_of_lt (lt_of_not_ge h)).trans (bestRow u x s k)
      · exact hm _ ⟨s, hs, k, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_409365_c2.main := by
  intro n E b hb u x r δ p ps hr hrows c
  obtain ⟨hc, hmin⟩ := bestList u x p ps
  change feasible (p :: ps) c at hc
  change ∀ a, feasible (p :: ps) a → loss u x c ≤ loss u x a at hmin
  have compare (a : Coeff n) (ha : feasible (p :: ps) a) :
      |r - value b a - (x - ((dotQ u a.1 : ℝ) + a.2))| ≤ 2 * δ := by
    obtain ⟨q, hq, k, rfl⟩ := ha
    have ht : |tailValue b q.1 - (dotQ u q.1 : ℝ)| ≤ δ := by
      unfold tailValue dotQ
      push_cast
      rw [← Finset.sum_sub_distrib]
      simp only [← mul_sub]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa only [abs_mul] using hrows q hq)
    change |r - (tailValue b q.1 + _) - (x - ((dotQ u q.1 : ℝ) + _))| ≤ _
    calc
      _ = |(r - x) - (tailValue b q.1 - (dotQ u q.1 : ℝ))| := by congr 1 <;> ring
      _ ≤ |r - x| + |tailValue b q.1 - (dotQ u q.1 : ℝ)| := abs_sub _ _
      _ ≤ _ := by linarith
  have castLoss (a : Coeff n) :
      (loss u x a : ℝ) = |(x : ℝ) - ((dotQ u a.1 : ℝ) + a.2)| := by
    unfold loss
    push_cast
    rfl
  have upper (a : Coeff n) (ha : feasible (p :: ps) a) :
      |r - value b a| ≤ (loss u x a : ℝ) + 2 * δ := by
    rw [castLoss]
    linarith [abs_sub_abs_le_abs_sub (r - value b a)
      ((x : ℝ) - ((dotQ u a.1 : ℝ) + a.2)), compare a ha]
  have lower (a : Coeff n) (ha : feasible (p :: ps) a) :
      (loss u x a : ℝ) ≤ |r - value b a| + 2 * δ := by
    rw [castLoss]
    have hh := abs_sub_abs_le_abs_sub ((x : ℝ) - ((dotQ u a.1 : ℝ) + a.2))
      (r - value b a)
    rw [abs_sub_comm ((x : ℝ) - ((dotQ u a.1 : ℝ) + a.2)) (r - value b a)] at hh
    linarith [compare a ha]
  have near (a : Coeff n) (ha : feasible (p :: ps) a) :
      |r - value b c| ≤ |r - value b a| + 4 * δ := by
    have hm : (loss u x c : ℝ) ≤ (loss u x a : ℝ) := by exact_mod_cast hmin a ha
    linarith [upper c hc, lower a ha]
  refine ⟨hc, ?_, fun a ha => ⟨hmin a ha, near a ha⟩, ?_, ?_, ?_⟩
  · apply E.add_mem
    · exact E.sum_mem fun i _ => E.mul_mem (E.algebraMap_mem (c.1 i)) (hb i)
    · exact E.algebraMap_mem c.2
  · rintro ε ⟨q, hq, hε⟩
    have hm := hmin (project u x q) ⟨q, hq, _, rfl⟩
    have hs : (loss u x c : ℝ) ≤ 1 / (2 * (q.2.val : ℝ)) := by
      have hqcast := (Rat.cast_le (K := ℝ)).mpr (hm.trans (smallRow u x q))
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using hqcast
    linarith [upper c hc]
  · intro a ha he hi
    by_contra hn
    have h := near a ha
    rw [he, sub_self, abs_zero, zero_add] at h
    exact (not_lt_of_ge h) (hi c hc hn)
  · intro hi z hz
    obtain ⟨q, hq, k, he⟩ := hc
    rw [he] at hz
    change tailValue b q.1 + ((entry q k).2 : ℝ) = (z : ℝ) at hz
    apply hi q hq (z - (entry q k).2)
    push_cast
    linarith
