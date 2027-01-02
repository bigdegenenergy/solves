import OMAStatements.S_oeis_a058227_c3

namespace OMA.P_oeis_a058227_c3

open OMA.S_oeis_a058227_c3

private def count {k : ℕ} (p : Fin k → Fin 4) (d : Fin 4) : ℤ :=
  ((Finset.univ.filter fun i => p i = d).card : ℤ)

private theorem count_nonneg {k : ℕ} (p : Fin k → Fin 4) (d : Fin 4) :
    0 ≤ count p d := by
  unfold count
  positivity

private theorem count_zero {k : ℕ} (p : Fin k → Fin 4) (d : Fin 4) :
    count p d = 0 ↔ ∀ i, p i ≠ d := by
  simp [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

private theorem sum_by_step {k : ℕ} (p : Fin k → Fin 4) (f : Fin 4 → ℤ) :
    ∑ i, f (p i) = ∑ d, count p d * f d := by
  calc
    _ = ∑ d : Fin 4, ∑ i ∈ Finset.univ with p i = d, f (p i) :=
      (Finset.sum_fiberwise Finset.univ p _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      calc
        _ = ∑ _i ∈ Finset.univ with p _i = d, f d := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        _ = _ := by simp [count]

private theorem count_total {k : ℕ} (p : Fin k → Fin 4) :
    count p 0 + count p 1 + count p 2 + count p 3 = k := by
  simpa [Fin.sum_univ_four] using (sum_by_step p (fun _ => 1)).symm

private def xcoord {k : ℕ} (p : Fin k → Fin 4) : ℤ := ∑ i, dx (p i)
private def ycoord {k : ℕ} (p : Fin k → Fin 4) : ℤ := ∑ i, dy (p i)

private theorem xcoord_eq {k : ℕ} (p : Fin k → Fin 4) :
    xcoord p = count p 0 - count p 2 := by
  rw [xcoord, sum_by_step, Fin.sum_univ_four]
  norm_num [dx, Fin.ext_iff]
  ring

private theorem ycoord_eq {k : ℕ} (p : Fin k → Fin 4) :
    ycoord p = count p 1 - count p 3 := by
  rw [ycoord, sum_by_step, Fin.sum_univ_four]
  norm_num [dy, Fin.ext_iff]
  ring

private def size (x y : ℤ) : ℤ := |x| + |y|

private def MonotoneSteps {k : ℕ} (p : Fin k → Fin 4) : Prop :=
  (count p 0 = 0 ∨ count p 2 = 0) ∧ (count p 1 = 0 ∨ count p 3 = 0)

private theorem size_le {k : ℕ} (p : Fin k → Fin 4) :
    size (xcoord p) (ycoord p) ≤ k := by
  have h := count_total p
  have h0 := count_nonneg p 0
  have h1 := count_nonneg p 1
  have h2 := count_nonneg p 2
  have h3 := count_nonneg p 3
  rw [size, xcoord_eq, ycoord_eq]
  simp only [abs]
  omega

private theorem size_eq_iff {k : ℕ} (p : Fin k → Fin 4) :
    size (xcoord p) (ycoord p) = k ↔ MonotoneSteps p := by
  have h := count_total p
  have h0 := count_nonneg p 0
  have h1 := count_nonneg p 1
  have h2 := count_nonneg p 2
  have h3 := count_nonneg p 3
  rw [size, xcoord_eq, ycoord_eq, MonotoneSteps]
  simp only [abs]
  omega

private def modulus (N : ℤ) : ℤ := 2 * N ^ 2 + 2 * N + 1

private theorem order_eq (n : ℕ) : (order n : ℤ) = modulus n := by
  simp [order, modulus]

private def residue (N x y : ℤ) : ℤ := x + (2 * N + 1) * y

private theorem endpoint_eq (n : ℕ) {k : ℕ} (p : Fin k → Fin 4) :
    endpoint n p = residue n (xcoord p) (ycoord p) := by
  simp [endpoint, residue, xcoord, ycoord, Finset.sum_add_distrib, Finset.mul_sum]

private def realize (x y : ℤ) : Fin (x.natAbs + y.natAbs) → Fin 4 :=
  Fin.addCases (fun _ => if x < 0 then 2 else 0) (fun _ => if y < 0 then 3 else 1)

private theorem realize_size (x y : ℤ) :
    ((x.natAbs + y.natAbs : ℕ) : ℤ) = size x y := by
  simp [size]

private theorem realize_x (x y : ℤ) : xcoord (realize x y) = x := by
  rw [xcoord, Fin.sum_univ_add]
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;>
    simp [realize, hx, hy, dx, abs_of_neg,
      abs_of_nonneg, le_of_not_gt]

private theorem realize_y (x y : ℤ) : ycoord (realize x y) = y := by
  rw [ycoord, Fin.sum_univ_add]
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;>
    simp [realize, hx, hy, dy, abs_of_neg,
      abs_of_nonneg, le_of_not_gt]

private theorem small_linear (N x y u v : ℤ) (hN : 0 ≤ N)
    (hs : size x y ≤ 2 * N) (hu : |u| ≤ N + 1) (hv : |v| ≤ N + 1) :
    |u * x + v * y| < modulus N := by
  calc
    _ ≤ |u| * |x| + |v| * |y| := by simpa only [abs_mul] using abs_add_le (u*x) (v*y)
    _ ≤ (N + 1) * |x| + (N + 1) * |y| :=
      add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg x))
        (mul_le_mul_of_nonneg_right hv (abs_nonneg y))
    _ = (N + 1) * size x y := by unfold size; ring
    _ ≤ (N + 1) * (2 * N) := mul_le_mul_of_nonneg_left hs (by omega)
    _ < _ := by unfold modulus; nlinarith

private theorem eq_zero_small (N z : ℤ) (hN : 0 ≤ N)
    (hd : modulus N ∣ z) (hz : |z| < modulus N) : z = 0 := by
  have hm : 0 ≤ modulus N := by unfold modulus; positivity
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  exact_mod_cast (show (z.natAbs : ℤ) < (modulus N).natAbs by
    simpa only [Int.natCast_natAbs, abs_of_nonneg hm] using hz)

/-- The two linear forms detect the kernel inside the difference of two diamonds. -/
private theorem small_kernel (N x y : ℤ) (hN : 0 ≤ N)
    (hs : size x y ≤ 2 * N) (hd : modulus N ∣ residue N x y) :
    x = 0 ∧ y = 0 := by
  obtain ⟨t, ht⟩ := hd
  have hA : modulus N ∣ (N + 1) * x + N * y := by
    refine ⟨(N + 1) * t - y, ?_⟩
    unfold residue modulus at *
    linear_combination (N + 1) * ht
  have hB : modulus N ∣ -N * x + (N + 1) * y := by
    refine ⟨y - N * t, ?_⟩
    unfold residue modulus at *
    linear_combination -N * ht
  have hA0 := eq_zero_small N _ hN hA
    (small_linear N x y (N + 1) N hN hs (by rw [abs_of_nonneg (by omega)])
      (by rw [abs_of_nonneg hN]; omega))
  have hB0 := eq_zero_small N _ hN hB
    (small_linear N x y (-N) (N + 1) hN hs (by rw [abs_neg, abs_of_nonneg hN]; omega)
      (by rw [abs_of_nonneg (by omega)]))
  have hx : modulus N * x = 0 := by
    unfold modulus
    linear_combination (N + 1) * hA0 - N * hB0
  have hy : modulus N * y = 0 := by
    unfold modulus
    linear_combination N * hA0 + (N + 1) * hB0
  have hm : 0 < modulus N := by unfold modulus; positivity
  exact ⟨(mul_eq_zero.mp hx).resolve_left (ne_of_gt hm),
    (mul_eq_zero.mp hy).resolve_left (ne_of_gt hm)⟩

private theorem same_nearby (N x y u v : ℤ) (hN : 0 ≤ N)
    (hxy : size x y ≤ N) (huv : size u v ≤ N)
    (h : Int.ModEq (modulus N) (residue N x y) (residue N u v)) :
    x = u ∧ y = v := by
  have hs : size (u - x) (v - y) ≤ 2 * N := by
    have hx := abs_sub_le u (0 : ℤ) x
    have hy := abs_sub_le v (0 : ℤ) y
    simp only [sub_zero, zero_sub, abs_neg] at hx hy
    unfold size at *
    omega
  have hd := h.dvd
  have hr : residue N (u - x) (v - y) = residue N u v - residue N x y := by
    unfold residue
    ring
  obtain ⟨hx, hy⟩ := small_kernel N (u - x) (v - y) hN hs (hr.symm ▸ hd)
  exact ⟨by omega, by omega⟩

private theorem shrink_quadrant (N x y : ℤ) (hN : 0 ≤ N)
    (hx : 0 < x) (hy : 0 ≤ y) (h : N < size x y) :
    size (x - (N + 1)) (y - N) < size x y := by
  unfold size at *
  rw [abs_of_nonneg hx.le, abs_of_nonneg hy] at *
  simp only [abs]
  omega

private theorem shift (N x y a b t : ℤ) (h : residue N a b = modulus N * t) :
    Int.ModEq (modulus N) (residue N x y) (residue N (x - a) (y - b)) := by
  apply Int.modEq_of_dvd
  refine ⟨-t, ?_⟩
  unfold residue at *
  linear_combination -h

/-- Rotate into a quadrant where subtracting a kernel vector decreases the length. -/
private theorem shrink (N x y : ℤ) (hN : 0 ≤ N) (h : N < size x y) :
    ∃ u v, size u v < size x y ∧
      Int.ModEq (modulus N) (residue N x y) (residue N u v) := by
  by_cases h₁ : 0 < x ∧ 0 ≤ y
  · refine ⟨x - (N + 1), y - N, shrink_quadrant N x y hN h₁.1 h₁.2 h, ?_⟩
    apply shift N x y (N + 1) N 1
    unfold residue modulus
    ring
  by_cases h₂ : 0 < y ∧ x ≤ 0
  · refine ⟨x - (-N), y - (N + 1), ?_, ?_⟩
    · have hs := shrink_quadrant N y (-x) hN h₂.1 (by omega)
          (by simpa [size, add_comm] using h)
      have he : -(x - -N) = -x - N := by ring
      rw [size, ← abs_neg (x - -N), he]
      simpa only [size, abs_neg, add_comm] using hs
    · apply shift N x y (-N) (N + 1) 1
      unfold residue modulus
      ring
  by_cases h₃ : x < 0 ∧ y ≤ 0
  · refine ⟨x - (-(N + 1)), y - (-N), ?_, ?_⟩
    · have hs := shrink_quadrant N (-x) (-y) hN (by omega) (by omega)
          (by simpa [size] using h)
      have hx : -(x - -(N + 1)) = -x - (N + 1) := by ring
      have hy : -(y - -N) = -y - N := by ring
      rw [size, ← abs_neg (x - -(N + 1)), ← abs_neg (y - -N), hx, hy]
      simpa only [size, abs_neg] using hs
    · apply shift N x y (-(N + 1)) (-N) (-1)
      unfold residue modulus
      ring
  have hy : y < 0 := by
    by_contra! hn
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    simp [hx, hy, size] at h
    omega
  have hx : 0 ≤ x := by omega
  refine ⟨x - N, y - (-(N + 1)), ?_, ?_⟩
  · have hs := shrink_quadrant N (-y) x hN (by omega) hx
        (by simpa [size, add_comm] using h)
    have he : -(y - -(N + 1)) = -y - (N + 1) := by ring
    rw [size, ← abs_neg (y - -(N + 1)), he, add_comm]
    simpa only [size, abs_neg, add_comm] using hs
  · apply shift N x y N (-(N + 1)) (-1)
    unfold residue modulus
    ring

private theorem shortest_iff {n k : ℕ} (p : Fin k → Fin 4) :
    Shortest n p ↔ k ≤ n ∧ MonotoneSteps p := by
  constructor
  · intro h
    have hmin (u v : ℤ)
        (he : Int.ModEq (modulus n) (residue n (xcoord p) (ycoord p)) (residue n u v)) :
        (k : ℤ) ≤ size u v := by
      by_contra! hs
      apply h (u.natAbs + v.natAbs) (by exact_mod_cast ((realize_size u v).trans_lt hs))
        (realize u v)
      simpa only [order_eq, endpoint_eq, realize_x, realize_y] using he
    have hk := hmin (xcoord p) (ycoord p) (Int.ModEq.refl _)
    have heq := le_antisymm (size_le p) hk
    have hn : size (xcoord p) (ycoord p) ≤ (n : ℤ) := by
      by_contra! hs
      obtain ⟨u, v, hl, he⟩ := shrink n (xcoord p) (ycoord p) (by positivity) hs
      exact (not_lt_of_ge (hmin u v he)) (hl.trans_le (size_le p))
    exact ⟨by exact_mod_cast heq ▸ hn, (size_eq_iff p).mp heq⟩
  · rintro ⟨hn, hm⟩ l hl q h
    have hp := (size_eq_iff p).mpr hm
    have hq := size_le q
    rw [order_eq, endpoint_eq, endpoint_eq] at h
    obtain ⟨hx, hy⟩ := same_nearby n (xcoord p) (ycoord p) (xcoord q) (ycoord q)
      (by positivity) (by omega) (by omega) h
    rw [← hx, ← hy] at hq
    omega


private theorem in_quadrant (q d : Fin 4) :
    (d = q ∨ d = q + 1) ↔ d ≠ q + 2 ∧ d ≠ q + 3 := by
  revert q d
  decide

private theorem next_ne (q : Fin 4) : q + 1 ≠ q := by
  revert q
  decide

private theorem different_quadrants (q r : Fin 4) :
    q = r + 1 → r = q + 1 → False := by
  revert q r
  decide

private theorem monotone_iff_quadrant {k : ℕ} (hk : 0 < k) (p : Fin k → Fin 4) :
    MonotoneSteps p ↔ ∃ q : Fin 4,
      (∀ i, p i = q ∨ p i = q + 1) ∧ (∃ i, p i = q) := by
  constructor
  · intro hp
    have hq : ∃ q : Fin 4, ∀ i, p i = q ∨ p i = q + 1 := by
      rcases hp with ⟨hx | hx, hy | hy⟩
      · exact ⟨2, fun i => (in_quadrant 2 (p i)).mpr
          ⟨(count_zero p 0).mp hx i, (count_zero p 1).mp hy i⟩⟩
      · exact ⟨1, fun i => (in_quadrant 1 (p i)).mpr
          ⟨(count_zero p 3).mp hy i, (count_zero p 0).mp hx i⟩⟩
      · exact ⟨3, fun i => (in_quadrant 3 (p i)).mpr
          ⟨(count_zero p 1).mp hy i, (count_zero p 2).mp hx i⟩⟩
      · exact ⟨0, fun i => (in_quadrant 0 (p i)).mpr
          ⟨(count_zero p 2).mp hx i, (count_zero p 3).mp hy i⟩⟩
    obtain ⟨q, hq⟩ := hq
    by_cases hex : ∃ i, p i = q
    · exact ⟨q, hq, hex⟩
    · have hnext (i : Fin k) : p i = q + 1 := (hq i).resolve_left (fun h => hex ⟨i, h⟩)
      exact ⟨q + 1, fun i => Or.inl (hnext i), ⟨⟨0, hk⟩, hnext ⟨0, hk⟩⟩⟩
  · rintro ⟨q, hq, _⟩
    have h2 := (count_zero p (q + 2)).mpr (fun i => ((in_quadrant q (p i)).mp (hq i)).1)
    have h3 := (count_zero p (q + 3)).mpr (fun i => ((in_quadrant q (p i)).mp (hq i)).2)
    fin_cases q
    · exact ⟨Or.inr h2, Or.inr h3⟩
    · exact ⟨Or.inl h3, Or.inr h2⟩
    · exact ⟨Or.inl h2, Or.inl h3⟩
    · exact ⟨Or.inr h3, Or.inl h2⟩

private def encode {k : ℕ} (q : Fin 4) (b : Fin k → Bool) : Fin k → Fin 4 :=
  fun i => if b i then q + 1 else q

private theorem encode_injective {k : ℕ} (q : Fin 4) :
    Function.Injective (@encode k q) := by
  intro b c h
  funext i
  have he := congrFun h i
  have hn := next_ne q
  cases hb : b i <;> cases hc : c i <;>
    simp [encode, hb, hc, hn, Ne.symm hn] at he ⊢

/-- Assign a constant word to the quadrant that starts with its letter. -/
private def quadrant (k : ℕ) (q : Fin 4) : Finset (Fin k → Fin 4) :=
  ((Finset.univ : Finset (Fin k → Bool)).erase (fun _ => true)).image (encode q)

private theorem mem_quadrant {k : ℕ} (q : Fin 4) (p : Fin k → Fin 4) :
    p ∈ quadrant k q ↔ (∀ i, p i = q ∨ p i = q + 1) ∧ (∃ i, p i = q) := by
  classical
  simp only [quadrant, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨b, hb, rfl⟩
    constructor
    · intro i
      cases h : b i <;> simp [encode, h]
    · by_contra! hh
      apply hb
      funext i
      cases h : b i
      · exact (hh i (by simp [encode, h])).elim
      · rfl
  · rintro ⟨hp, j, hj⟩
    let b : Fin k → Bool := fun i => decide (p i = q + 1)
    have hn := next_ne q
    refine ⟨b, ?_, ?_⟩
    · intro he
      have hh := congrFun he j
      simp [b, hj, Ne.symm hn] at hh
    · funext i
      rcases hp i with hi | hi
      · simp [encode, b, hi, Ne.symm hn]
      · simp [encode, b, hi]

private theorem quadrant_card (k : ℕ) (q : Fin 4) :
    (quadrant k q).card = 2 ^ k - 1 := by
  rw [quadrant, Finset.card_image_of_injective _ (encode_injective q),
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

private theorem quadrant_disjoint (k : ℕ) :
    ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (quadrant k) := by
  intro q _ r _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp hr
  obtain ⟨hq, i, hi⟩ := (mem_quadrant q p).mp hp
  obtain ⟨hr, j, hj⟩ := (mem_quadrant r p).mp hr
  have hqr := (hr i).resolve_left (by simpa only [hi] using hne)
  have hrq := (hq j).resolve_left (by simpa only [hj] using Ne.symm hne)
  exact different_quadrants q r (hi ▸ hqr) (hj ▸ hrq)

private theorem paths_card {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    (paths n k).card = 4 * (2 ^ k - 1) := by
  classical
  have h : paths n k = Finset.univ.biUnion (quadrant k) := by
    ext p
    simp only [paths, Finset.mem_filter, Finset.mem_univ, true_and, shortest_iff,
      hn, monotone_iff_quadrant hk, Finset.mem_biUnion, mem_quadrant]
  rw [h, Finset.card_biUnion (quadrant_disjoint k)]
  simp [quadrant_card]

private theorem sum_formula (n : ℕ) :
    a n = 4 * ∑ k ∈ Finset.Icc 1 n, k * (2 ^ k - 1) := by
  classical
  unfold a
  have hn : n < order n := by
    unfold order
    omega
  have hsub : Finset.Icc 1 n ⊆ Finset.range (order n) := by
    intro k hk
    exact Finset.mem_range.mpr ((Finset.mem_Icc.mp hk).2.trans_lt hn)
  rw [← Finset.sum_subset hsub (f := fun k => k * (paths n k).card)]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hk, hn⟩ := Finset.mem_Icc.mp hk
    rw [paths_card hk hn]
    ring
  · intro k _ hk
    by_cases hz : k = 0
    · simp [hz]
    · have hn : ¬ k ≤ n := by
        intro h
        exact hk (Finset.mem_Icc.mpr ⟨by omega, h⟩)
      have he : paths n k = ∅ := by
        ext p
        simp [paths, shortest_iff, hn]
      simp [he]

private theorem zero_term : a 0 = 0 := by
  rw [sum_formula]
  simp

private theorem step_formula (n : ℕ) :
    a (n + 1) = a n + 4 * (n + 1) * (2 ^ (n + 1) - 1) := by
  have hi : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [sum_formula (n + 1), sum_formula n, hi, Finset.sum_insert (by simp)]
  ring

private theorem closed_formula (n : ℕ) :
    (a n : ℤ) = (8 * n - 8) * 2 ^ n - 2 * n ^ 2 - 2 * n + 8 := by
  induction n with
  | zero => simp [zero_term]
  | succ n ih =>
    have hp : 0 < (2 : ℕ) ^ (n + 1) := by positivity
    rw [step_formula]
    push_cast [Nat.cast_sub hp]
    rw [ih, pow_succ]
    ring

end OMA.P_oeis_a058227_c3

open OMA.S_oeis_a058227_c3 OMA.P_oeis_a058227_c3 in
theorem OMA.solution : type_of% @OMA.S_oeis_a058227_c3.main := by
  refine ⟨sum_formula, closed_formula, zero_term, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n => simpa using step_formula n
