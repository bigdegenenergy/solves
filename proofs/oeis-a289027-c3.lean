import OMAStatements.S_oeis_a289027_c3

/-!
Proof of `OMA.S_oeis_a289027_c3.main`.

Part 1 shows that the iterates `iter k` of the A289025 replacement rule admit a strictly growing
chain of even-length valid-pair prefixes `p k`, which implies pointwise stabilization to `W`,
exact fixed-point compatibility `step (Wpre (2 * n)) = Wpre (L n)`, infinitude of `1`s in `W`,
and the recurrence `block` for the 1-indexed positions of `1`.

Part 2 derives the bounds `3 * n ≤ a n ≤ 4 * n` (with strict lower bound for `n ≥ 2`), the
error estimate `|(a n : ℝ) - (2 + √2) * n| ≤ 4`, and the limit `2 + √2`, reusing the
recurrence-based bound and limit lemmas from `oeis-a289027-c2`.
-/

open Filter Topology OMA.S_oeis_a289027_c3

namespace OMA.P_oeis_a289027_c3

private inductive ValidPairs : List ℕ → Prop
  | nil : ValidPairs []
  | z0 {l : List ℕ} : ValidPairs l → ValidPairs (0 :: 0 :: l)
  | z1 {l : List ℕ} : ValidPairs l → ValidPairs (0 :: 1 :: l)
  | o0 {l : List ℕ} : ValidPairs l → ValidPairs (1 :: 0 :: l)

private theorem validPairs_even_length {u : List ℕ} (hu : ValidPairs u) : u.length % 2 = 0 := by
  induction hu with
  | nil => rfl
  | z0 _ ih => simp; omega
  | z1 _ ih => simp; omega
  | o0 _ ih => simp; omega

private theorem step_append_of_validPairs {u v : List ℕ} (hu : ValidPairs u) :
    step (u ++ v) = step u ++ step v := by
  induction hu with
  | nil => rfl
  | z0 _ ih => simpa [step] using ih
  | z1 _ ih => simpa [step] using ih
  | o0 _ ih => simpa [step] using ih

private theorem step_length_ge {u : List ℕ} (hu : ValidPairs u) :
    3 * u.length ≤ 2 * (step u).length := by
  induction hu with
  | nil => simp [step]
  | z0 _ ih => simp [step]; omega
  | z1 _ ih => simp [step]; omega
  | o0 _ ih => simp [step]; omega

private theorem validPairs_take_drop {u : List ℕ} (hu : ValidPairs u) (n : ℕ) :
    ValidPairs (u.take (2 * n)) ∧ ValidPairs (u.drop (2 * n)) := by
  induction hu generalizing n with
  | nil => simp [ValidPairs.nil]
  | z0 hu ih =>
    cases n with
    | zero => exact ⟨ValidPairs.nil, ValidPairs.z0 hu⟩
    | succ k =>
      have h := ih k
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      exact ⟨ValidPairs.z0 h.1, h.2⟩
  | z1 hu ih =>
    cases n with
    | zero => exact ⟨ValidPairs.nil, ValidPairs.z1 hu⟩
    | succ k =>
      have h := ih k
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      exact ⟨ValidPairs.z1 h.1, h.2⟩
  | o0 hu ih =>
    cases n with
    | zero => exact ⟨ValidPairs.nil, ValidPairs.o0 hu⟩
    | succ k =>
      have h := ih k
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      exact ⟨ValidPairs.o0 h.1, h.2⟩

private def BinaryNo11 (l : List ℕ) : Prop :=
  (∀ (i v : ℕ), l[i]? = some v → v = 0 ∨ v = 1) ∧
  (∀ (i : ℕ), ¬(l[i]? = some 1 ∧ l[i + 1]? = some 1))

private theorem binaryNo11_take {l : List ℕ} (h : BinaryNo11 l) (n : ℕ) :
    BinaryNo11 (l.take n) := by
  refine ⟨?_, ?_⟩
  · intro i v hv
    rw [List.getElem?_take] at hv
    split at hv
    · exact h.1 i v hv
    · cases hv
  · intro i ⟨h1, h2⟩
    rw [List.getElem?_take] at h1 h2
    split at h1
    · split at h2
      · exact h.2 i ⟨h1, h2⟩
      · cases h2
    · cases h1

private theorem validPairs_of_binaryNo11 :
    ∀ l : List ℕ, l.length % 2 = 0 → BinaryNo11 l → ValidPairs l
  | [], _, _ => ValidPairs.nil
  | [_], hlen, _ => by simp at hlen
  | x :: y :: rest, hlen, h => by
    have hx : x = 0 ∨ x = 1 := h.1 0 x rfl
    have hy : y = 0 ∨ y = 1 := h.1 1 y rfl
    have hxy : ¬(x = 1 ∧ y = 1) := by
      intro ⟨h1, h2⟩
      exact h.2 0 ⟨by simp [h1], by simp [h2]⟩
    have hrest_len : rest.length % 2 = 0 := by simp at hlen; omega
    have hrest : BinaryNo11 rest := by
      refine ⟨fun i v hv => h.1 (i + 2) v hv, fun i hi => h.2 (i + 2) hi⟩
    have hv := validPairs_of_binaryNo11 rest hrest_len hrest
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ValidPairs.z0 hv
    · exact ValidPairs.z1 hv
    · exact ValidPairs.o0 hv
    · exact absurd ⟨rfl, rfl⟩ hxy

private theorem binaryNo11_step {u : List ℕ} (hu : ValidPairs u) :
    BinaryNo11 (step u) ∧ (step u = [] ∨ (step u)[0]? = some 0) := by
  induction hu with
  | nil =>
    exact ⟨⟨fun _ _ hv => by simp [step] at hv, fun _ ⟨h1, _⟩ => by simp [step] at h1⟩, Or.inl rfl⟩
  | z0 _ ih =>
    rcases ih with ⟨⟨h1, h2⟩, _⟩
    refine ⟨⟨?_, ?_⟩, Or.inr rfl⟩
    · intro i v hv
      rcases i with _ | _ | _ | _ | i
      · simp [step] at hv; exact Or.inl hv.symm
      · simp [step] at hv; exact Or.inl hv.symm
      · simp [step] at hv; exact Or.inr hv.symm
      · simp [step] at hv; exact Or.inl hv.symm
      · exact h1 i v hv
    · intro i ⟨ha, hb⟩
      rcases i with _ | _ | _ | _ | i
      · simp [step] at ha
      · simp [step] at ha
      · simp [step] at hb
      · simp [step] at ha
      · exact h2 i ⟨ha, hb⟩
  | z1 _ ih =>
    rcases ih with ⟨⟨h1, h2⟩, _⟩
    refine ⟨⟨?_, ?_⟩, Or.inr rfl⟩
    · intro i v hv
      rcases i with _ | _ | _ | i
      · simp [step] at hv; exact Or.inl hv.symm
      · simp [step] at hv; exact Or.inr hv.symm
      · simp [step] at hv; exact Or.inl hv.symm
      · exact h1 i v hv
    · intro i ⟨ha, hb⟩
      rcases i with _ | _ | _ | i
      · simp [step] at ha
      · simp [step] at hb
      · simp [step] at ha
      · exact h2 i ⟨ha, hb⟩
  | o0 _ ih =>
    rcases ih with ⟨⟨h1, h2⟩, h0⟩
    refine ⟨⟨?_, ?_⟩, Or.inr rfl⟩
    · intro i v hv
      rcases i with _ | _ | _ | i
      · simp [step] at hv; exact Or.inl hv.symm
      · simp [step] at hv; exact Or.inl hv.symm
      · simp [step] at hv; exact Or.inr hv.symm
      · exact h1 i v hv
    · intro i ⟨ha, hb⟩
      rcases i with _ | _ | _ | i
      · simp [step] at ha
      · simp [step] at ha
      · simp [step] at hb
        rcases h0 with he | hz
        · simp [he] at hb
        · simp [hz] at hb
      · exact h2 i ⟨ha, hb⟩

private def evenPrefix (l : List ℕ) : List ℕ :=
  l.take (2 * (l.length / 2))

private theorem evenPrefix_length (l : List ℕ) :
    (evenPrefix l).length = 2 * (l.length / 2) := by
  simp [evenPrefix]
  omega

private theorem evenPrefix_prefix (l : List ℕ) : evenPrefix l <+: l :=
  List.take_prefix _ _

private theorem prefix_evenPrefix {u l : List ℕ} (hpref : u <+: l) (heven : u.length % 2 = 0) :
    u <+: evenPrefix l := by
  rcases hpref with ⟨t, rfl⟩
  have hle : u.length ≤ 2 * ((u ++ t).length / 2) := by
    simp only [List.length_append]
    omega
  refine ⟨t.take (2 * ((u ++ t).length / 2) - u.length), ?_⟩
  rw [evenPrefix, List.take_append, List.take_of_length_le hle]

private def p : ℕ → List ℕ
  | 0 => [0, 0]
  | k + 1 => evenPrefix (step (p k))

private theorem p_valid (k : ℕ) : ValidPairs (p k) := by
  induction k with
  | zero => exact ValidPairs.z0 ValidPairs.nil
  | succ k ih =>
    apply validPairs_of_binaryNo11
    · rw [p, evenPrefix_length]; omega
    · exact binaryNo11_take (binaryNo11_step ih).1 _

private theorem p_step_prefix (k : ℕ) : p k <+: p (k + 1) := by
  induction k with
  | zero => exact ⟨[1, 0], rfl⟩
  | succ k ih =>
    rcases ih with ⟨s, hs⟩
    have hstep : step (p (k + 1)) = step (p k) ++ step s := by
      rw [← hs, step_append_of_validPairs (p_valid k)]
    have hpref : p (k + 1) <+: step (p (k + 1)) := by
      rw [hstep]
      exact (evenPrefix_prefix (step (p k))).trans (List.prefix_append _ _)
    exact prefix_evenPrefix hpref (validPairs_even_length (p_valid (k + 1)))

private theorem p_mono {j k : ℕ} (h : j ≤ k) : p j <+: p k := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (p_step_prefix _)

private theorem p_prefix_iter (k : ℕ) : p k <+: iter k := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    rcases ih with ⟨r, hr⟩
    have hstep : iter (k + 1) = step (p k) ++ step r := by
      rw [iter, ← hr, step_append_of_validPairs (p_valid k)]
    rw [hstep]
    exact (evenPrefix_prefix (step (p k))).trans (List.prefix_append _ _)

private theorem p_length_ge (k : ℕ) : 2 * (k + 1) ≤ (p k).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      have hge := step_length_ge (p_valid (k + 1))
      have heven := validPairs_even_length (p_valid (k + 1))
      have hlen : (p (k + 1 + 1)).length = 2 * ((step (p (k + 1))).length / 2) :=
        evenPrefix_length _
      rw [hlen]
      omega

private theorem getElem?_of_prefix {u v : List ℕ} (h : u <+: v) {i : ℕ} (hi : i < u.length) :
    v[i]? = u[i]? := by
  rcases h with ⟨t, rfl⟩
  rw [List.getElem?_append_left hi]

private theorem iter_eq_p {i k m : ℕ} (hi : i < (p k).length) (hkm : k ≤ m) :
    (iter m)[i]? = (p k)[i]? :=
  getElem?_of_prefix ((p_mono hkm).trans (p_prefix_iter m)) hi

private theorem iter_stabilizes_at (i : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (iter k)[i]? = some (W i) := by
  have hi : i < (p i).length := by have := p_length_ge i; omega
  have hex : ∃ v K : ℕ, ∀ k : ℕ, K ≤ k → (iter k)[i]? = some v := by
    refine ⟨(p i)[i], i, fun k hk => ?_⟩
    rw [iter_eq_p hi hk, List.getElem?_eq_getElem hi]
  have hW : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (iter k)[i]? = some (W i) := by
    unfold W
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  exact hW

private theorem W_eq_p {i k : ℕ} (hi : i < (p k).length) :
    some (W i) = (p k)[i]? := by
  obtain ⟨K, hK⟩ := iter_stabilizes_at i
  have h1 := hK (max K k) (le_max_left K k)
  have h2 := iter_eq_p hi (le_max_right K k)
  exact h1.symm.trans h2

/-! Prefix word `Wpre`, block images `B`, and recurrence -/

private noncomputable def Wpre (N : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin N => W i.val)

private theorem Wpre_length (N : ℕ) : (Wpre N).length = N := by
  simp [Wpre]

private theorem Wpre_getElem? {N i : ℕ} (hi : i < N) : (Wpre N)[i]? = some (W i) := by
  simp [Wpre, hi]

private theorem Wpre_succ (N : ℕ) : Wpre (N + 1) = Wpre N ++ [W N] := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < N
  · rw [Wpre_getElem? (by omega), List.getElem?_append_left (by simp [Wpre, hi]), Wpre_getElem? hi]
  · by_cases he : i = N
    · subst he
      rw [Wpre_getElem? (by omega), List.getElem?_append_right (by simp [Wpre])]
      simp [Wpre]
    · rw [List.getElem?_eq_none (by simp [Wpre]; omega),
          List.getElem?_eq_none (by simp [Wpre]; omega)]

private theorem Wpre_eq_p_take {N k : ℕ} (hN : N ≤ (p k).length) :
    Wpre N = (p k).take N := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < N
  · rw [Wpre_getElem? hi, List.getElem?_take_of_lt hi, W_eq_p (k := k) (by omega)]
  · rw [List.getElem?_eq_none (by simp [Wpre]; omega),
        List.getElem?_eq_none (by simp; omega)]

private theorem Wpre_valid (n : ℕ) : ValidPairs (Wpre (2 * n)) := by
  have hle : 2 * n ≤ (p n).length := by have := p_length_ge n; omega
  rw [Wpre_eq_p_take hle]
  exact (validPairs_take_drop (p_valid n) n).1

private noncomputable def B (n : ℕ) : List ℕ := step (Wpre (2 * n))

private noncomputable def L (n : ℕ) : ℕ := (B n).length

private theorem B_eq_Wpre (n : ℕ) : B n = Wpre (L n) := by
  have hk : 2 * n + 4 ≤ (p (n + 1)).length := by have := p_length_ge (n + 1); omega
  let u := (p (n + 1)).take (2 * n)
  let v := (p (n + 1)).drop (2 * n)
  have hu_eq : u = Wpre (2 * n) := (Wpre_eq_p_take (by omega : 2 * n ≤ (p (n + 1)).length)).symm
  have huv : u ++ v = p (n + 1) := List.take_append_drop _ _
  have hu_val : ValidPairs u := (validPairs_take_drop (p_valid (n + 1)) n).1
  have hv_val : ValidPairs v := (validPairs_take_drop (p_valid (n + 1)) n).2
  have hv_len : 4 ≤ v.length := by simp [v]; omega
  have hsv_len : 6 ≤ (step v).length := by
    have := step_length_ge hv_val; omega
  have hstep : step (p (n + 1)) = step u ++ step v := by
    rw [← huv, step_append_of_validPairs hu_val]
  have hlen_le : (step u).length ≤ (p (n + 2)).length := by
    rw [p, evenPrefix_length, hstep, List.length_append]
    omega
  have hpref : step u <+: p (n + 2) := by
    let M := 2 * ((step (p (n + 1))).length / 2)
    have hle2 : (step u).length ≤ M := by
      rw [p, evenPrefix_length] at hlen_le
      exact hlen_le
    refine ⟨(step v).take (M - (step u).length), ?_⟩
    change step u ++ (step v).take (M - (step u).length) = (step (p (n + 1))).take M
    rw [hstep, List.take_append, List.take_of_length_le hle2]
  apply List.ext_getElem?
  intro i
  change (step (Wpre (2 * n)))[i]? = (Wpre (step (Wpre (2 * n))).length)[i]?
  rw [← hu_eq]
  by_cases hi : i < (step u).length
  · rw [Wpre_getElem? hi, W_eq_p (k := n + 2) (by omega), getElem?_of_prefix hpref hi]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [Wpre]; omega)]

private theorem step_count1_and_length {u : List ℕ} (hu : ValidPairs u) :
    (step u).count 1 = u.length / 2 ∧ (step u).length + u.count 1 = 2 * u.length := by
  induction hu with
  | nil => simp [step]
  | z0 _ ih => simp [step]; omega
  | z1 _ ih => simp [step]; omega
  | o0 _ ih => simp [step]; omega

private theorem Wpre_count1_eq_natCount (N : ℕ) :
    (Wpre N).count 1 = Nat.count (fun i => W i = 1) N := by
  induction N with
  | zero => simp [Wpre]
  | succ N ih =>
    rw [Wpre_succ, List.count_append, ih, Nat.count_succ]
    by_cases h : W N = 1
    · simp [h]
    · simp [h]

private theorem B_count1 (n : ℕ) : Nat.count (fun i => W i = 1) (L n) = n := by
  rw [← Wpre_count1_eq_natCount, ← B_eq_Wpre]
  have h := (step_count1_and_length (Wpre_valid n)).1
  rw [Wpre_length] at h
  simpa [B] using h

private theorem L_eq (n : ℕ) : L n + Nat.count (fun i => W i = 1) (2 * n) = 4 * n := by
  rw [← Wpre_count1_eq_natCount]
  have h := (step_count1_and_length (Wpre_valid n)).2
  rw [Wpre_length] at h
  change (step (Wpre (2 * n))).length + (Wpre (2 * n)).count 1 = 4 * n
  omega

private theorem L_ge (n : ℕ) : 3 * n ≤ L n := by
  have h := step_length_ge (Wpre_valid n)
  rw [Wpre_length] at h
  change 3 * (2 * n) ≤ 2 * L n at h
  omega

private theorem validPairs_pair {x y : ℕ} (h : ValidPairs [x, y]) :
    (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  cases h with
  | z0 _ => exact Or.inl ⟨rfl, rfl⟩
  | z1 _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | o0 _ => exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private theorem W_pair_valid (n : ℕ) :
    (W (2 * n) = 0 ∧ W (2 * n + 1) = 0) ∨
    (W (2 * n) = 0 ∧ W (2 * n + 1) = 1) ∨
    (W (2 * n) = 1 ∧ W (2 * n + 1) = 0) := by
  have hv := (validPairs_take_drop (Wpre_valid (n + 1)) n).2
  have hdrop : (Wpre (2 * (n + 1))).drop (2 * n) = [W (2 * n), W (2 * n + 1)] := by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Wpre_succ, Wpre_succ, List.append_assoc]
    rw [List.drop_left' (Wpre_length (2 * n))]
    rfl
  rw [hdrop] at hv
  exact validPairs_pair hv

private theorem B_succ (n : ℕ) :
    B (n + 1) = B n ++ step [W (2 * n), W (2 * n + 1)] := by
  unfold B
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Wpre_succ, Wpre_succ, List.append_assoc]
  exact step_append_of_validPairs (Wpre_valid n)

private theorem W_at_B_succ (n j : ℕ) (hj : j < (step [W (2 * n), W (2 * n + 1)]).length) :
    some (W (L n + j)) = (step [W (2 * n), W (2 * n + 1)])[j]? := by
  have hlt : L n + j < L (n + 1) := by
    unfold L
    rw [B_succ, List.length_append]
    omega
  rw [← Wpre_getElem? hlt, ← B_eq_Wpre, B_succ]
  rw [List.getElem?_append_right (by change (B n).length ≤ (B n).length + j; omega)]
  simp [L]

private theorem nth_one_eq (n : ℕ) :
    Nat.nth (fun i => W i = 1) n + 1 =
      L (n + 1) - (if W (2 * n) = 1 then 0 else 1) ∧
    W (Nat.nth (fun i => W i = 1) n) = 1 ∧
    L n + 1 ≤ Nat.nth (fun i => W i = 1) n := by
  have hcnt := B_count1 n
  rcases W_pair_valid n with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hstep : step [W (2 * n), W (2 * n + 1)] = [0, 0, 1, 0] := by simp [h0, h1, step]
    have hL : L (n + 1) = L n + 4 := by
      unfold L; rw [B_succ, hstep, List.length_append]; rfl
    have hw0 : W (L n) = 0 := Option.some.inj (by simpa [hstep] using W_at_B_succ n 0 (by simp [hstep]))
    have hw1 : W (L n + 1) = 0 := Option.some.inj (by simpa [hstep] using W_at_B_succ n 1 (by simp [hstep]))
    have hw2 : W (L n + 2) = 1 := Option.some.inj (by simpa [hstep] using W_at_B_succ n 2 (by simp [hstep]))
    have hc : Nat.count (fun i => W i = 1) (L n + 2) = n := by
      rw [show L n + 2 = (L n + 1) + 1 by omega, Nat.count_succ, Nat.count_succ, hcnt]
      simp [hw0, hw1]
    have hnth : Nat.nth (fun i => W i = 1) n = L n + 2 := by
      simpa [hc] using Nat.nth_count (p := fun i => W i = 1) hw2
    rw [hnth]
    refine ⟨?_, hw2, by omega⟩
    simp [h0, hL]
  · have hstep : step [W (2 * n), W (2 * n + 1)] = [0, 1, 0] := by simp [h0, h1, step]
    have hL : L (n + 1) = L n + 3 := by
      unfold L; rw [B_succ, hstep, List.length_append]; rfl
    have hw0 : W (L n) = 0 := Option.some.inj (by simpa [hstep] using W_at_B_succ n 0 (by simp [hstep]))
    have hw1 : W (L n + 1) = 1 := Option.some.inj (by simpa [hstep] using W_at_B_succ n 1 (by simp [hstep]))
    have hc : Nat.count (fun i => W i = 1) (L n + 1) = n := by
      rw [Nat.count_succ, hcnt]
      simp [hw0]
    have hnth : Nat.nth (fun i => W i = 1) n = L n + 1 := by
      simpa [hc] using Nat.nth_count (p := fun i => W i = 1) hw1
    rw [hnth]
    refine ⟨?_, hw1, by omega⟩
    simp [h0, hL]
  · have hstep : step [W (2 * n), W (2 * n + 1)] = [0, 0, 1] := by simp [h0, h1, step]
    have hL : L (n + 1) = L n + 3 := by
      unfold L; rw [B_succ, hstep, List.length_append]; rfl
    have hw0 : W (L n) = 0 := Option.some.inj (by simpa [hstep] using W_at_B_succ n 0 (by simp [hstep]))
    have hw1 : W (L n + 1) = 0 := Option.some.inj (by simpa [hstep] using W_at_B_succ n 1 (by simp [hstep]))
    have hw2 : W (L n + 2) = 1 := Option.some.inj (by simpa [hstep] using W_at_B_succ n 2 (by simp [hstep]))
    have hc : Nat.count (fun i => W i = 1) (L n + 2) = n := by
      rw [show L n + 2 = (L n + 1) + 1 by omega, Nat.count_succ, Nat.count_succ, hcnt]
      simp [hw0, hw1]
    have hnth : Nat.nth (fun i => W i = 1) n = L n + 2 := by
      simpa [hc] using Nat.nth_count (p := fun i => W i = 1) hw2
    rw [hnth]
    refine ⟨?_, hw2, by omega⟩
    simp [h0, hL]

private theorem infinite_ones : Set.Infinite {i : ℕ | W i = 1} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  refine ⟨Nat.nth (fun i => W i = 1) N, (nth_one_eq N).2.1, ?_⟩
  have h1 := (nth_one_eq N).2.2
  have h2 := L_ge N
  omega

private noncomputable def a0 : ℕ → ℕ
  | 0 => 0
  | n + 1 => a (n + 1)

private theorem a0_eq_a {n : ℕ} (hn : 1 ≤ n) : a0 n = a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

private theorem a0_one : a0 1 = 3 := by
  have h0 : W 0 = 0 := Option.some.inj (by simpa [p, evenPrefix, step] using (W_eq_p (i := 0) (k := 0) (by decide)))
  have h1 : W 1 = 0 := Option.some.inj (by simpa [p, evenPrefix, step] using (W_eq_p (i := 1) (k := 0) (by decide)))
  have h2 : W 2 = 1 := Option.some.inj (by simpa [p, evenPrefix, step] using (W_eq_p (i := 2) (k := 1) (by decide)))
  have hc : Nat.count (fun i => W i = 1) 2 = 0 := by
    simp [Nat.count_succ, h0, h1]
  have hnth : Nat.nth (fun i => W i = 1) 0 = 2 := by
    simpa [hc] using Nat.nth_count (p := fun i => W i = 1) h2
  change Nat.nth (fun i => W i = 1) 0 + 1 = 3
  rw [hnth]

private theorem block (n : ℕ) (hn : 0 < n) :
    ∃ m < n, a0 m ≤ 2 * n ∧ (m + 1 < n → 2 * n < a0 (m + 1)) ∧
      a0 n = 4 * n - m - (if a0 m + 1 = 2 * n then 0 else 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let m := Nat.count (fun i => W i = 1) (2 * (k + 1))
  have hm_lt : m < k + 1 := by
    have hgt : 2 * (k + 1) ≤ Nat.nth (fun i => W i = 1) k := by
      cases k with
      | zero =>
        have h := a0_one
        change Nat.nth (fun i => W i = 1) 0 + 1 = 3 at h
        omega
      | succ j =>
        have h1 := (nth_one_eq (j + 1)).2.2
        have h2 := L_ge (j + 1)
        omega
    have hmono : m ≤ Nat.count (fun i => W i = 1) (Nat.nth (fun i => W i = 1) k) :=
      Nat.count_monotone _ hgt
    rw [Nat.count_nth_of_infinite infinite_ones] at hmono
    omega
  have hm_le : a0 m ≤ 2 * (k + 1) := by
    cases hm0 : m with
    | zero => simp [a0]
    | succ j =>
      have hlt : j < Nat.count (fun i => W i = 1) (2 * (k + 1)) := by
        change j < m; omega
      have hnth := Nat.nth_lt_of_lt_count hlt
      change Nat.nth (fun i => W i = 1) j + 1 ≤ 2 * (k + 1)
      omega
  have hm_next : 2 * (k + 1) < a0 (m + 1) := by
    by_contra! hle
    have hlt : Nat.nth (fun i => W i = 1) m < 2 * (k + 1) := by
      change Nat.nth (fun i => W i = 1) m + 1 ≤ 2 * (k + 1) at hle
      omega
    have hcnt := Nat.count_monotone (fun i => W i = 1) (Nat.succ_le_of_lt hlt)
    rw [Nat.count_succ, if_pos (nth_one_eq m).2.1, Nat.count_nth_of_infinite infinite_ones] at hcnt
    change m + 1 ≤ m at hcnt
    omega
  have hiff : a0 m + 1 = 2 * (k + 1) ↔ W (2 * k) = 1 := by
    constructor
    · intro heq
      cases hm0 : m with
      | zero => rw [hm0] at heq; simp [a0] at heq; omega
      | succ j =>
        rw [hm0] at heq
        change Nat.nth (fun i => W i = 1) j + 1 + 1 = 2 * (k + 1) at heq
        have hidx : Nat.nth (fun i => W i = 1) j = 2 * k := by omega
        rw [← hidx]
        exact (nth_one_eq j).2.1
    · intro hw
      have hw1 : W (2 * k + 1) = 0 := by
        rcases W_pair_valid k with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h1⟩
        · omega
        · omega
        · exact h1
      have hm_eq : m = Nat.count (fun i => W i = 1) (2 * k) + 1 := by
        change Nat.count (fun i => W i = 1) (2 * k + 1 + 1) = _
        rw [Nat.count_succ, Nat.count_succ]
        simp [hw, hw1]
      rw [hm_eq]
      change Nat.nth (fun i => W i = 1) (Nat.count (fun i => W i = 1) (2 * k)) + 1 + 1 =
        2 * (k + 1)
      rw [Nat.nth_count (p := fun i => W i = 1) hw]
      omega
  refine ⟨m, hm_lt, hm_le, fun _ => hm_next, ?_⟩
  have hL := L_eq (k + 1)
  have ha := (nth_one_eq k).1
  change a0 (k + 1) = L (k + 1) - (if W (2 * k) = 1 then 0 else 1) at ha
  have hLsub : L (k + 1) = 4 * (k + 1) - m := by
    change L (k + 1) + m = 4 * (k + 1) at hL
    omega
  rw [ha, hLsub]
  simp only [hiff]

/-! Bounds and asymptotic limit (reusing the recurrence lemmas from `oeis-a289027-c2`) -/

private theorem bounds (n : ℕ) :
    3 * n ≤ a0 n ∧ a0 n ≤ 4 * n ∧ (2 ≤ n → 3 * n < a0 n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · subst n
      simp [a0]
    obtain ⟨m, hm, v, _, e⟩ := block n (by omega)
    obtain ⟨l, _, s⟩ := ih m hm
    have first : m = 1 → a0 m = 3 := fun h => h ▸ a0_one
    split at e <;> refine ⟨?_, ?_, ?_⟩ <;> omega

private noncomputable def r : ℝ := 2 + Real.sqrt 2

private theorem errorBound (n : ℕ) :
    r * n - 4 ≤ a0 n ∧ (a0 n : ℝ) ≤ r * n + 4 := by
  have hr : 3 < r := by
    unfold r
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · subst n
      norm_num [a0]
    obtain ⟨m, hm, v, next, e⟩ := block n (by omega)
    have eq : r * ((4 - r) * n) = 2 * (n : ℝ) := by
      unfold r
      linear_combination -(n : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have lo : 4 * (n : ℝ) ≤ a0 n + (m : ℝ) + 1 := by
      exact_mod_cast (show 4 * n ≤ a0 n + m + 1 by split at e <;> omega)
    have hi : (a0 n : ℝ) + m ≤ 4 * (n : ℝ) := by
      exact_mod_cast (show a0 n + m ≤ 4 * n by split at e <;> omega)
    have mv : (a0 m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast v
    have upper : 2 * (n : ℝ) ≤ r * ((m : ℝ) + 1) + 4 := by
      by_cases h : m + 1 < n
      · have u := (ih (m + 1) h).2
        push_cast at u
        have t : 2 * (n : ℝ) < a0 (m + 1) := by exact_mod_cast next h
        linarith
      · have t : (n : ℝ) = m + 1 := by exact_mod_cast (show n = m + 1 by omega)
        rw [← t]
        nlinarith
    have low := (ih m hm).1
    constructor
    · have h : (m : ℝ) ≤ (4 - r) * n + 3 := by
        apply le_of_mul_le_mul_left _ (show 0 < r by linarith)
        linarith
      linarith
    · have h : (4 - r) * n ≤ (m : ℝ) + 4 := by
        apply le_of_mul_le_mul_left _ (show 0 < r by linarith)
        linarith
      linarith

end OMA.P_oeis_a289027_c3

open OMA.P_oeis_a289027_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a289027_c3.main := by
  have hsqrt : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have ha1 : a 1 = 3 := by
    rw [← a0_eq_a (le_refl 1)]
    exact a0_one
  refine ⟨iter_stabilizes_at, infinite_ones, ?_, ?_, ?_, ha1, ?_⟩
  · have lim : Tendsto (fun n : ℕ => (4 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 4
    have c : Tendsto (fun _ : ℕ => r) atTop (𝓝 r) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using c.sub lim : Tendsto (fun n : ℕ => r - 4 / (n : ℝ)) atTop (𝓝 r))
      (by simpa using c.add lim : Tendsto (fun n : ℕ => r + 4 / (n : ℝ)) atTop (𝓝 r)) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hp : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← a0_eq_a hn, sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
      linarith [(errorBound n).1]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hp : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← a0_eq_a hn, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hp]
      linarith [(errorBound n).2]
  · intro n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have u : (a n : ℝ) / n ≤ 4 := by
      rw [← a0_eq_a hn]
      exact (div_le_iff₀ hp).mpr (by exact_mod_cast (bounds n).2.1)
    linarith
  · intro n hn
    constructor
    · intro hlt
      by_contra hlt2
      have hn1 : n = 1 := by omega
      subst hn1
      rw [ha1] at hlt
      norm_num at hlt
      linarith
    · intro hn2
      have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have l : (3 : ℝ) < (a n : ℝ) / n := by
        rw [← a0_eq_a hn]
        exact (lt_div_iff₀ hp).mpr (by exact_mod_cast (bounds n).2.2 hn2)
      linarith
  · rw [ha1]
    norm_num
    ring
