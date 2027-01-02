import OMAStatements.S_oeis_a347186_c2

open OMA.S_oeis_a347186_c2

namespace OMA

private theorem tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 1) := by
  unfold tri
  have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

private theorem tri_split (j : ℕ) : tri (2*j) = (2*j)*j+j ∧
    tri (2*j+1) = (2*j+1)*(j+1) := by
  unfold tri
  constructor
  · have h : (2*j)*(2*j+1) = 2*((2*j)*j+j) := by ring
    omega
  · have h : (2*j+1)*(2*j+1+1) = 2*((2*j+1)*(j+1)) := by ring
    omega

private theorem reach_antitone (n k : ℕ) : reach n (k+2) ≤ reach n (k+1) := by
  unfold reach
  split <;> rename_i h
  · have hs : tri (k+2) = tri (k+1) + (k+1+1) := tri_succ (k+1)
    rw [if_pos (by omega)]
    apply Nat.succ_le_succ
    apply (Nat.le_div_iff_mul_le (by omega)).2
    calc
      (n - tri (k + 2)) / (k + 2) * (k + 1)
          ≤ (n - tri (k + 2)) / (k + 2) * (k + 2) :=
            Nat.mul_le_mul_left _ (by omega)
      _ ≤ n - tri (k + 2) := Nat.div_mul_le_self _ _
      _ ≤ n - tri (k + 1) := by omega
  · omega

private theorem steps_range (n k : ℕ) (hk : 0 < k) (h : tri k ≤ n) :
    steps n k = Finset.range (reach n k) := by
  have ht : 0 < tri k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [tri_succ]
    omega
  have hb : (n - tri k) / k ≤ n - tri k := Nat.div_le_self _ _
  ext d
  simp only [steps, Finset.mem_filter, Finset.mem_range, reach, if_pos h]
  have he : d ≤ (n - tri k) / k ↔ d * k ≤ n - tri k :=
    Nat.le_div_iff_mul_le hk
  rw [Nat.mul_comm k d]
  omega

private theorem hit_iff (n k : ℕ) (hk : 0 < k) (h : tri k ≤ n) :
    (∃ d ∈ steps n k, tri k + k*d = n) ↔ k ∣ n - tri k := by
  constructor
  · rintro ⟨d, _, hd⟩
    exact ⟨d, by omega⟩
  · rintro ⟨d, hd⟩
    have he : d ≤ (n - tri k) / k := (Nat.le_div_iff_mul_le hk).2 (by rw [hd, Nat.mul_comm])
    refine ⟨d, ?_, by omega⟩
    rw [steps_range n k hk h]
    simp [reach, h, Nat.lt_succ_iff, he]

private theorem diff_card (a b : ℕ) (h : b ≤ a) :
    ((Finset.range a) \ (Finset.range b)).card = a - b := by
  rw [Finset.card_sdiff_of_subset (Finset.range_mono h)]
  simp

private theorem hit_even (n j : ℕ) (hj : 0 < j) (h : tri (2*j) ≤ n) :
    2*j ∣ n - tri (2*j) ↔ j ∣ n ∧ ¬ 2*j ∣ n := by
  have e : tri (2*j) = j*(2*j+1) := by rw [(tri_split j).1]; ring
  have hd : j ∣ n - tri (2*j) ↔ j ∣ n :=
    Nat.dvd_sub_iff_left h ⟨_, e⟩
  by_cases hn : j ∣ n
  · obtain ⟨q, hq⟩ := hd.mpr hn
    have he : n = j*(q + (2*j+1)) := by rw [Nat.mul_add, ← hq, ← e]; omega
    have h₁ : (2*j ∣ n - tri (2*j)) ↔ 2 ∣ q := by
      rw [hq, Nat.mul_comm 2 j, Nat.mul_dvd_mul_iff_left hj]
    have h₂ : (2*j ∣ n) ↔ 2 ∣ q + (2*j+1) := by
      conv_lhs => rw [he, Nat.mul_comm 2 j, Nat.mul_dvd_mul_iff_left hj]
      rw [Nat.mul_comm j 2]
    simp only [hn, true_and, h₁, h₂, Nat.dvd_iff_mod_eq_zero]
    omega
  · have hh : ¬ 2*j ∣ n - tri (2*j) :=
      fun hd' => hn (hd.mp (dvd_trans (dvd_mul_left j 2) hd'))
    simp [hn, hh]

private theorem count_mono (n : ℕ) : Monotone (divCount n) :=
  monotone_nat_of_le_succ fun k => by rw [divCount]; omega

private theorem width_step (n k : ℕ) (h : tri (k+1) ≤ n) :
    width n k + (if (k+1 ∣ n - tri (k+1)) ∧ (k+1)%2 = 1 then 1 else 0) =
      width n (k+1) + (if (k+1 ∣ n - tri (k+1)) ∧ (k+1)%2 ≠ 1 then 1 else 0) := by
  have h₀ := count_mono n (show k/2 ≤ k by omega)
  have h₁ := count_mono n (show (k+1)/2 ≤ k+1 by omega)
  unfold width at *
  by_cases hp : (k+1)%2 = 1
  · have he : k+1 = 2*(k/2)+1 := by omega
    have ht : k+1 ∣ tri (k+1) := by rw [he, (tri_split (k/2)).2]; exact dvd_mul_right _ _
    have hd := Nat.dvd_sub_iff_left h ht
    rw [show (k+1)/2 = k/2 by omega] at h₁ ⊢
    rw [divCount] at h₁ ⊢
    by_cases ha : k+1 ∣ n <;> simp [hp, hd, ha] at h₁ ⊢ <;> omega
  · have he : k+1 = 2*(k/2+1) := by omega
    have hd : (k+1 ∣ n - tri (k+1)) ↔ (k/2+1 ∣ n) ∧ ¬ (k+1 ∣ n) := by
      rw [he]
      exact hit_even n _ (by omega) (he ▸ h)
    have hj : (k+1)/2 = k/2+1 := by omega
    rw [hj,
      show divCount n (k/2+1) = divCount n (k/2) + (if k/2+1 ∣ n then 1 else 0) from rfl,
      show divCount n (k+1) = divCount n k + (if k+1 ∣ n then 1 else 0) from rfl] at h₁ ⊢
    have hf : (k+1 ∣ n) → k/2+1 ∣ n := fun hh => by
      rw [he] at hh
      exact dvd_trans (dvd_mul_left _ _) hh
    by_cases ha : k+1 ∣ n <;> by_cases hb : k/2+1 ∣ n <;>
      simp [hp, hd, ha, hb] at h₁ ⊢ <;> first | omega | exact False.elim (hb (hf ha))

private theorem tri_ge (k : ℕ) : k ≤ tri k := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k => rw [tri_succ]; omega

private theorem tri_mono : Monotone tri :=
  monotone_nat_of_le_succ fun k => by rw [tri_succ]; omega

private def val (a : ℕ) := 2*a-1

private theorem shifted_map {α : Type} (f : ℕ → α) (rs : List ℕ) (a b : ℕ) (h : b ≤ a) :
    (rs.map (· + (a-b))).map (fun x => f (x+b)) = rs.map (fun x => f (x+a)) := by
  rw [List.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply]
  congr 1
  omega

private theorem scan (n k : ℕ) (hk : tri k ≤ n) :
    let (rs, ss) := layers n k
    rs.length = width n k ∧
    diagram n k = some (rs.map (fun a => Finset.range (a+reach n (k+1))), ss) ∧
    pairing n k = some (rs.map (fun a => val (a+reach n (k+1))), ss) := by
  induction k with
  | zero => simp [layers, width, diagram, pairing]
  | succ k ih =>
    cases hl : layers n k with
    | mk rs ss =>
      have hi := ih ((tri_mono (Nat.le_succ k)).trans hk)
      rw [hl] at hi
      obtain ⟨hw, dg, pg⟩ := hi
      have hw' := width_step n k hk
      have hb := reach_antitone n k
      have hs := steps_range n (k+1) (by omega) hk
      have ha : 0 < reach n (k+1) := by simp [reach, hk]
      have hh := hit_iff n (k+1) (by omega) hk
      simp only [layers, hl, diagram, pairing, dg, pg, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      by_cases hd : k+1 ∣ n - tri (k+1)
      · have hv : entry n (k+1) = val (reach n (k+1)) := by
          simp [entry, hd, val, reach, hk]; omega
        have hv' : val (reach n (k+1)) ≠ 0 := by unfold val; omega
        rw [if_pos (hh.mpr hd), hv, if_neg hv']
        by_cases hp : (k+1)%2 = 1
        · simp [hd, hp] at hw'
          have h₁ : rs.length - width n (k+1) = 0 := by omega
          have h₂ : width n (k+1) - rs.length = 1 := by omega
          have h₃ : rs.length + 1 = width n (k+1) := by omega
          simp only [hp, if_true, hs, h₁, h₂, List.replicate_succ, List.replicate_zero, List.drop_zero,
            List.take_zero, List.nil_append, List.cons_append, List.map_cons, List.length_cons,
            List.length_map, Nat.zero_add]
          simp [shifted_map _ _ _ _ hb, h₃,
            show reach n (k+1) - reach n (k+2) + reach n (k+2) = reach n (k+1) by omega]
        · simp [hd, hp] at hw'
          cases rs with
          | nil => simp at hw; omega
          | cons a rs =>
            have h₁ : (a :: rs).length - width n (k+1) = 1 := by omega
            have h₂ : width n (k+1) - (a :: rs).length = 0 := by omega
            have h₃ : rs.length = width n (k+1) := by simp at hw; omega
            have hf := diff_card (a+reach n (k+1)) (reach n (k+1)) (by omega)
            have hv₁ : (val (a+reach n (k+1))+1)/2 = a+reach n (k+1) := by unfold val; omega
            have hv₂ : (val (a+reach n (k+1))-val (reach n (k+1)))/2 = a := by unfold val; omega
            simp only [hp, if_false, hs, h₁, h₂, List.replicate_zero, List.nil_append,
              List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
              List.map_cons, List.map_nil, List.cons_append, List.length_map]
            simp [h₃, shifted_map _ _ _ _ hb, hf, hv₁, hv₂]
      · have h₀ : entry n (k+1) = 0 := by simp [entry, hd]
        simp [hd] at hw'
        have h₁ : rs.length - width n (k+1) = 0 := by omega
        have h₂ : width n (k+1) - rs.length = 0 := by omega
        simp only [show ¬ ∃ d ∈ steps n (k+1), tri (k+1)+(k+1)*d = n from fun he => hd (hh.mp he),
          h₀, if_false, if_true, h₁, h₂, List.take_zero, List.drop_zero, List.replicate_zero,
          List.map_nil, List.nil_append, List.length_map]
        simp [shifted_map _ _ _ _ hb, hw, hw']

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a347186_c2.main := by
  intro n _
  have ht : tri (lastLeg n) ≤ n :=
    Nat.findGreatest_spec (P := fun k => tri k ≤ n) (m := 0) (Nat.zero_le _) (Nat.zero_le n)
  have hn : ¬ tri (lastLeg n + 1) ≤ n := fun h =>
    (Nat.not_succ_le_self _) (Nat.le_findGreatest (P := fun k => tri k ≤ n) ((OMA.tri_ge _).trans h) h)
  have hz : reach n (lastLeg n + 1) = 0 := by simp [reach, hn]
  have h := OMA.scan n (lastLeg n) ht
  cases hl : layers n (lastLeg n) with
  | mk rs ss =>
    rw [hl] at h
    obtain ⟨_, dg, pg⟩ := h
    simp [geometric, numerical, subparts, dg, pg, hl, hz, List.map_map, Function.comp_def,
      OMA.val, show ∀ a : ℕ, (2*a-1+1)/2 = a from fun a => by omega]
