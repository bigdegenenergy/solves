import OMAStatements.S_oeis_a053168_c2

open OMA.S_oeis_a053168_c2

private theorem bit (z : ZMod 2) : z = 0 ∨ z = 1 := by
  exact (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) z

private theorem monoCount {n : ℕ} (T : Finset (Fin n)) :
    (Finset.univ.filter fun x : Fin n → ZMod 2 => ∀ j ∈ T, x j = 1).card ≤
      2 ^ (n - T.card) := by
  classical
  let U := Tᶜ
  let restrict (x : Fin n → ZMod 2) : U → ZMod 2 := fun j => x j
  have h := Finset.card_le_card_of_injOn restrict
    (s := Finset.univ.filter fun x : Fin n → ZMod 2 => ∀ j ∈ T, x j = 1)
    (t := (Finset.univ : Finset (U → ZMod 2)))
    (fun _ _ => Finset.mem_univ _) (by
      intro x hx y hy heq
      funext j
      by_cases hj : j ∈ T
      · exact ((Finset.mem_filter.mp hx).2 j hj).trans
          ((Finset.mem_filter.mp hy).2 j hj).symm
      · exact congrFun heq ⟨j, Finset.mem_compl.mpr hj⟩)
  simpa [U, Fintype.card_fun, Finset.card_compl, ZMod.card] using h

private theorem rotBound {n : ℕ} [NeZero n] (S : Finset (Fin n)) :
    weight (rot S) ≤ n * 2 ^ (n - S.card) := by
  classical
  let A (T : Finset (Fin n)) :=
    Finset.univ.filter fun x : Fin n → ZMod 2 => ∀ j ∈ T, x j = 1
  have hs : (Finset.univ.filter fun x => rot S x = 1) ⊆ (orbit S).biUnion A := by
    intro x hx
    rw [Finset.mem_biUnion]
    by_contra hn
    have hz : rot S x = 0 := by
      unfold rot
      apply Finset.sum_eq_zero
      intro T hT
      by_contra hp
      apply hn
      refine ⟨T, hT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro j hj
      rcases bit (x j) with he | he
      · exact False.elim (hp (Finset.prod_eq_zero hj he))
      · exact he
    exact zero_ne_one (hz.symm.trans (Finset.mem_filter.mp hx).2)
  calc
    weight (rot S) ≤ ((orbit S).biUnion A).card := Finset.card_le_card hs
    _ ≤ ∑ T ∈ orbit S, (A T).card := Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ orbit S, 2 ^ (n - S.card) := by
      apply Finset.sum_le_sum
      intro T hT
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT
      simpa only [Finset.card_image_of_injective _ (add_left_injective i)] using
        (monoCount (S.image fun j => j + i))
    _ ≤ n * 2 ^ (n - S.card) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simpa [orbit] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
          (f := fun i => S.image fun j => j + i)))

private theorem distanceZero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    distance f (affine 0 0) = weight f := by
  unfold distance weight
  congr 1
  ext x
  simp [affine, show f x ≠ 0 ↔ f x = 1 by rcases bit (f x) with h | h <;> simp [h]]

private theorem affineBound {n : ℕ} (w : Fin n → ZMod 2) (c : ZMod 2)
    (h : w ≠ 0 ∨ c ≠ 0) : 2 ^ n ≤ 2 * weight (affine w c) := by
  classical
  let A := Finset.univ.filter fun x => affine w c x = 1
  have ht : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
    simp [Fintype.card_fun, ZMod.card]
  change 2 ^ n ≤ 2 * A.card
  rcases eq_or_ne w 0 with rfl | hw
  · have hc : c = 1 := (bit c).resolve_left (h.resolve_left (not_not_intro rfl))
    simp [A, affine, hc, Fintype.card_fun, ZMod.card]
  have hi : ∃ i, w i = 1 := by
    by_contra hn
    apply hw
    funext i
    exact (bit (w i)).resolve_right (fun he => hn ⟨i, he⟩)
  obtain ⟨i, hi⟩ := hi
  let v : Fin n → ZMod 2 := fun j => if j = i then 1 else 0
  have hv : ∑ j, w j * v j = 1 := by
    simp [v, mul_ite, hi]
  have hinj : Aᶜ.card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun x => x + v)
    · intro x hx
      have hx0 : affine w c x = 0 :=
        (bit _).resolve_right (fun he => (Finset.mem_compl.mp hx)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [affine, show (∑ j, w j * (x + v) j) =
        (∑ j, w j * x j) + ∑ j, w j * v j by simp [mul_add, Finset.sum_add_distrib],
        ← add_assoc, hv]
      unfold affine at hx0
      rw [hx0, zero_add]
    · exact fun _ _ _ _ he => add_right_cancel he
  rw [Finset.card_compl] at hinj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hinj
  omega

private theorem triangleBound {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    weight g ≤ weight f + distance f g := by
  classical
  unfold weight distance
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro x hx
  have hg := (Finset.mem_filter.mp hx).2
  by_cases hf : f x = 1
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => hf (he.trans hg)⟩)

private theorem upper {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    nonlin f ≤ weight f := by
  rw [← distanceZero f]
  exact ciInf_le (OrderBot.bddBelow _) (0, 0)

theorem OMA.solution : type_of% @OMA.S_oeis_a053168_c2.main := by
  refine ⟨?_, fun _ _ S => upper (rot S), ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  intro n hn S h
  apply le_antisymm (upper _)
  apply le_ciInf
  rintro ⟨w, c⟩
  by_cases hz : w = 0 ∧ c = 0
  · rw [hz.1, hz.2, distanceZero]
  have hA := affineBound w c (not_and_or.mp hz)
  have hd : S.card ≤ n := by simpa using S.card_le_univ
  have hW := Nat.mul_le_mul_left 4 (rotBound S)
  have hp := Nat.mul_le_mul_right (2 ^ (n - S.card)) h
  rw [← pow_add, Nat.add_sub_of_le hd] at hp
  rw [← mul_assoc] at hW
  have ht := triangleBound (rot S) (affine w c)
  change weight (rot S) ≤ distance (rot S) (affine w c)
  omega
