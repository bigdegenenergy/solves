import OMAStatements.S_oeis_a016777_c2

open OMA.S_oeis_a016777_c2

private theorem paired_bound (S T : Finset ℕ) (f : ℕ → ℕ)
    (hs : S ⊆ T) (hf : ∀ x ∈ S, f x ∈ T)
    (hi : Set.InjOn f (↑S : Set ℕ)) (hd : ∀ x ∈ S, f x ∉ S) :
    2 * S.card ≤ T.card := by
  classical
  have hdis : Disjoint S (S.image f) := Finset.disjoint_left.mpr (by
    intro x hx hy
    obtain ⟨y, hyS, hxy⟩ := Finset.mem_image.mp hy
    exact hd y hyS (hxy.symm ▸ hx))
  have hc := Finset.card_le_card (Finset.union_subset hs
    (show S.image f ⊆ T from fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact hf y hy))
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_iff.mpr hi] at hc
  omega

private theorem above_min (A : Finset ℕ) (P : PropP A) {m : ℕ} (hm : m ∈ A)
    {x : ℕ} (hx : x ∈ A) (hmx : m < x) : ¬ m ∣ x := by
  intro h
  exact P x hx x hx m hm hmx hmx (dvd_add h h)

theorem OMA.solution : type_of% @OMA.S_oeis_a016777_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.card_Icc]
      omega
    · intro a ha
      have := (Finset.mem_Icc.mp ha).1
      omega
    · intro x hx y hy z hz hzx hzy hd
      obtain ⟨k, hk⟩ := hd
      have hx' := Finset.mem_Icc.mp hx
      have hy' := Finset.mem_Icc.mp hy
      have hz' := Finset.mem_Icc.mp hz
      by_cases h : k ≤ 2
      · have := Nat.mul_le_mul_left z h
        omega
      · have := Nat.mul_le_mul_left z (show 3 ≤ k by omega)
        omega
  · intro n A hn hc hp P hratio
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let m := A.min' hne
    let N := A.max' hne
    have hm : m ∈ A := A.min'_mem hne
    have hN : N ∈ A := A.max'_mem hne
    have hpos := hp m hm
    have hr := hratio N hN m hm
    have hlt : N < 2 * m := by
      by_contra! h
      have he : N = 2 * m := by omega
      have hmn : m < N := by omega
      exact above_min A P hm hN hmn ⟨2, by omega⟩
    refine ⟨N, hN, ?_⟩
    have bounds : ∀ x ∈ A, m ≤ x ∧ x ≤ N := fun x hx =>
      ⟨A.min'_le x hx, A.le_max' x hx⟩
    by_cases hmid : 2 * N < 3 * m
    · have h := Finset.card_le_card
        (show A ⊆ Finset.Icc m N from fun x hx => Finset.mem_Icc.mpr (bounds x hx))
      rw [Nat.card_Icc, hc] at h
      omega
    · let L := 3 * m - N
      let S := A.filter (fun x => L ≤ x)
      let T := Finset.Icc L N
      have hL : m < L := by dsimp [L]; omega
      have hLN : L ≤ N := by dsimp [L]; omega
      have hb x (hx : x ∈ S) : L ≤ x ∧ x ≤ N :=
        ⟨(Finset.mem_filter.mp hx).2, (bounds x (Finset.mem_filter.mp hx).1).2⟩
      have hpair : 2 * S.card ≤ T.card := paired_bound S T (fun x => 3 * m - x)
        (fun x hx => Finset.mem_Icc.mpr (hb x hx))
        (fun x hx => by
          have := hb x hx
          apply Finset.mem_Icc.mpr
          dsimp [L] at *
          omega)
        (by
          intro x hx y hy h
          have := (hb x hx).2
          have := (hb y hy).2
          dsimp at h
          omega)
        (by
          intro x hx hy
          have hx' := hb x hx
          have hy' := hb (3 * m - x) hy
          apply P x (Finset.mem_filter.mp hx).1 (3 * m - x) (Finset.mem_filter.mp hy).1 m hm
          · omega
          · omega
          · exact ⟨3, by omega⟩)
      have hcover : A ⊆ S ∪ Finset.Ico m L := by
        intro x hx
        by_cases h : L ≤ x
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨(bounds x hx).1, by omega⟩)
      have h := (Finset.card_le_card hcover).trans (Finset.card_union_le S (Finset.Ico m L))
      change 2 * S.card ≤ (Finset.Icc L N).card at hpair
      rw [Nat.card_Icc] at hpair
      rw [Nat.card_Ico, hc] at h
      dsimp [L] at *
      omega
  · intro n A hn hc hp P
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let m := A.min' hne
    let N := A.max' hne
    let T := N / m * m
    have hm : m ∈ A := A.min'_mem hne
    have hN : N ∈ A := A.max'_mem hne
    have hm0 := hp m hm
    have hT : T ≤ N := Nat.div_mul_le_self N m
    have hmN : m ≤ N := A.le_max' m hm
    have hmod := Nat.mod_add_div N m
    rw [Nat.mul_comm m] at hmod
    have hmodlt := Nat.mod_lt N hm0
    have hmT : m ≤ T := by
      have hq : 1 ≤ N / m := (Nat.le_div_iff_mul_le hm0).2 (by omega)
      simpa [T] using Nat.mul_le_mul_right m hq
    let S := A.filter (fun x => m < x ∧ x < T)
    let f := fun x => x / m * m + (m - x % m)
    have hdata (x : ℕ) (hx : x ∈ S) :
        m ≤ f x ∧ f x < T ∧ x + f x = m * (2 * (x / m) + 1) ∧ f (f x) = x := by
      obtain ⟨hxA, hmx, hxT⟩ := Finset.mem_filter.mp hx
      have hrem : 0 < x % m := by
        by_contra! h
        exact above_min A P hm hxA hmx (Nat.dvd_of_mod_eq_zero (by omega))
      have hrem' := Nat.mod_lt x hm0
      have hsplit := Nat.mod_add_div x m
      rw [Nat.mul_comm m] at hsplit
      have hq : 1 ≤ x / m := (Nat.le_div_iff_mul_le hm0).2 (by omega)
      have hlo := Nat.mul_le_mul_right m hq
      have hq' : x / m < N / m := (Nat.div_lt_iff_lt_mul hm0).2 hxT
      have hhi := Nat.mul_le_mul_right m (show x / m + 1 ≤ N / m by omega)
      rw [Nat.add_mul, Nat.one_mul] at hhi
      have hr : f x % m = m - x % m := by
        dsimp [f]
        rw [Nat.add_mod]
        simp only [Nat.mul_mod_left, Nat.zero_add, Nat.mod_eq_of_lt (show m - x % m < m by omega)]
      have hsplit' := Nat.mod_add_div (f x) m
      rw [Nat.mul_comm m] at hsplit'
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Nat.one_mul] at hlo
        dsimp [f]
        omega
      · dsimp [f, T] at *
        omega
      · rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm m 2,
          Nat.mul_assoc, Nat.mul_comm m (x / m)]
        dsimp [f]
        omega
      · change f x / m * m + (m - f x % m) = x
        rw [hr] at hsplit' ⊢
        change m - x % m + f x / m * m = x / m * m + (m - x % m) at hsplit'
        omega
    have hpair : 2 * S.card ≤ (Finset.Ico m T).card :=
      paired_bound S (Finset.Ico m T) f
        (fun x hx => Finset.mem_Ico.mpr
          ⟨(Finset.mem_filter.mp hx).2.1.le, (Finset.mem_filter.mp hx).2.2⟩)
        (fun x hx => Finset.mem_Ico.mpr ⟨(hdata x hx).1, (hdata x hx).2.1⟩)
        (by
          intro x hx y hy h
          have hh := congrArg f h
          rw [(hdata x hx).2.2.2, (hdata y hy).2.2.2] at hh
          exact hh)
        (by
          intro x hx hy
          obtain ⟨hxA, hmx, _⟩ := Finset.mem_filter.mp hx
          obtain ⟨hyA, hmy, _⟩ := Finset.mem_filter.mp hy
          exact P x hxA (f x) hyA m hm hmx hmy ⟨_, (hdata x hx).2.2.1⟩)
    have hcover : A ⊆ insert m (S ∪ Finset.Ioc T N) := by
      intro x hx
      by_cases hxm : x = m
      · exact Finset.mem_insert.mpr (Or.inl hxm)
      have hmx : m < x := lt_of_le_of_ne (A.min'_le x hx) (Ne.symm hxm)
      by_cases hxt : x < T
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hx, hmx, hxt⟩)))
      · have ht : x ≠ T := by
          intro he
          apply above_min A P hm hx hmx
          exact ⟨N / m, he.trans (Nat.mul_comm _ _)⟩
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _
          (Finset.mem_Ioc.mpr ⟨by omega, A.le_max' x hx⟩)))
    have h := (Finset.card_le_card hcover).trans (Finset.card_insert_le m (S ∪ Finset.Ioc T N))
    have hu : (S ∪ Finset.Ioc T N).card ≤ S.card + (Finset.Ioc T N).card := Finset.card_union_le S (Finset.Ioc T N)
    rw [Nat.card_Ico] at hpair
    rw [Nat.card_Ioc] at hu
    refine ⟨N, hN, ?_⟩
    change N % m + T = N at hmod
    omega
