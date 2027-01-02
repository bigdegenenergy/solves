import OMAStatements.S_mo_85570_c2

open OMA.S_mo_85570_c2

theorem OMA.solution : type_of% @OMA.S_mo_85570_c2.main := by
  intro library
  let counts := library.map (fun a => max 1 a)
  have positive : ∀ xs : List Nat, (∀ a ∈ xs, 0 < a) → 0 < xs.prod := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro h
      rw [List.prod_cons]
      exact Nat.mul_pos (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))
  have dvd_prod : ∀ (xs : List Nat) (a : Nat), a ∈ xs → a ∣ xs.prod := by
    intro xs
    induction xs with
    | nil => simp
    | cons b xs ih =>
      intro a ha
      rw [List.mem_cons] at ha
      rw [List.prod_cons]
      rcases ha with rfl | ha
      · exact ⟨xs.prod, rfl⟩
      · obtain ⟨c, hc⟩ := ih a ha
        exact ⟨b * c, by rw [hc, Nat.mul_left_comm]⟩
  have hB : 0 < counts.prod := by
    apply positive
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  refine ⟨counts.prod, hB, ?_⟩
  intro k hk parts
  induction parts with
  | nil =>
    intro _ he
    have hp := Nat.mul_pos hk hB
    change 1 = k * counts.prod + 1 at he
    omega
  | cons a parts ih =>
    intro hm he
    by_cases ha0 : a = 0
    · subst a
      simp at he
    by_cases ha1 : a = 1
    · subst a
      exact ih (fun b hb => hm b (by simp [hb])) (by simpa using he)
    have ha : 1 < a := by omega
    have hmem : a ∈ counts := by
      have h : max 1 a ∈ counts := List.mem_map.mpr ⟨a, hm a (by simp), rfl⟩
      rwa [Nat.max_eq_right (Nat.le_of_lt ha)] at h
    have hmod := Nat.dvd_iff_mod_eq_zero.mp (dvd_prod counts a hmem)
    have htarget : (k * counts.prod + 1) % a = 1 := by
      simp [Nat.add_mod, Nat.mul_mod, hmod, Nat.mod_eq_of_lt ha]
    have hactual : (a :: parts).prod % a = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp ⟨parts.prod, by rw [List.prod_cons]⟩
    rw [he, htarget] at hactual
    omega
