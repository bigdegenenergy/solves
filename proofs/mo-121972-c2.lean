import OMAStatements.S_mo_121972_c2

open OMA.S_mo_121972_c2
open Finset

private theorem miss_bounds (x y : Point) : 0 ≤ miss x y ∧ miss x y ≤ 1 := by
  unfold miss
  split <;> norm_num

private theorem loss_bounds {m : ℕ} (h : Predictor m) (s : Session m) :
    0 ≤ loss h s ∧ loss h s ≤ 1 := by
  have hp : (0 : ℚ) < (m : ℚ) + 1 := by positivity
  unfold loss
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => (miss_bounds _ _).1) hp.le
  · apply (div_le_iff₀ hp).2
    calc
      _ ≤ ∑ _ : Fin (m+1), (1 : ℚ) := sum_le_sum fun i _ => (miss_bounds _ _).2
      _ = _ := by simp

section
variable {m d : ℕ} (pop : Fin d → Session m) (p : Fin d → ℚ)

private theorem iid_mono (hp : ∀ i, 0 ≤ p i) (n : ℕ)
    {F G : List (Session m) → ℚ} (h : ∀ xs, F xs ≤ G xs) :
    iid pop p n F ≤ iid pop p n G := by
  induction n generalizing F G with
  | zero => exact h []
  | succ n ih =>
    exact ih (fun xs => sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (hp i))

private theorem iid_add (n : ℕ) (F G : List (Session m) → ℚ) :
    iid pop p n (fun xs => F xs + G xs) = iid pop p n F + iid pop p n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [iid, mul_add, sum_add_distrib]
    exact ih _ _

private theorem iid_const (hp : ∑ i, p i = 1) (n : ℕ) (c : ℚ) :
    iid pop p n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [iid, ← sum_mul, hp, one_mul] using ih

private theorem iid_sum {a : ℕ} (n : ℕ) (S : Finset (Fin a))
    (F : Fin a → List (Session m) → ℚ) (hp : ∑ i, p i = 1) :
    iid pop p n (fun xs => ∑ i ∈ S, F i xs) = ∑ i ∈ S, iid pop p n (F i) := by
  induction S using Finset.induction_on with
  | empty => simpa using iid_const pop p hp n 0
  | insert i S hi ih => simp only [sum_insert hi, iid_add, ih]

private theorem iid_sq (hp : ∑ i, p i = 1) (g : Session m → ℚ)
    (hg : ∑ i, p i * g (pop i) = 0) (n : ℕ) (b : ℚ) :
    iid pop p n (fun xs => (b + (xs.map g).sum)^2) =
      b^2 + n * (∑ i, p i * g (pop i)^2) := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    rw [iid]
    have h (xs : List (Session m)) :
        (∑ i, p i * (b + ((pop i :: xs).map g).sum)^2) =
          (b + (xs.map g).sum)^2 + ∑ i, p i * g (pop i)^2 := by
      simp only [List.map_cons, List.sum_cons]
      calc
        _ = ∑ i, (p i * (b + (xs.map g).sum)^2 +
            (p i * g (pop i)) * (2 * (b + (xs.map g).sum)) +
            p i * g (pop i)^2) := sum_congr rfl fun _ _ => by ring
        _ = _ := by simp only [sum_add_distrib, ← sum_mul, hp, hg, one_mul, zero_mul, add_zero]
    simp only [h, iid_add, ih, iid_const pop p hp, Nat.cast_succ]
    ring
end

private theorem centered_bound {m d : ℕ} (pop : Fin d → Session m)
    (p : Fin d → ℚ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (h j : Predictor m) :
    let r := risk pop p h - risk pop p j
    let g := fun s => r - (loss h s - loss j s)
    (∑ i, p i * g (pop i) = 0) ∧ (∑ i, p i * g (pop i)^2 ≤ 1) := by
  dsimp
  let r := risk pop p h - risk pop p j
  have hr : (∑ i, p i * (loss h (pop i) - loss j (pop i))) = r := by
    simp only [r, risk, mul_sub, sum_sub_distrib]
  change (∑ i, p i * (r - (loss h (pop i) - loss j (pop i))) = 0) ∧ _
  constructor
  · simp only [mul_sub, sum_sub_distrib, ← sum_mul, ht, one_mul, r, risk, sub_self]
  · change (∑ i, p i * (r - (loss h (pop i) - loss j (pop i)))^2) ≤ 1
    have hsq : (∑ i, p i * (loss h (pop i) - loss j (pop i))^2) ≤ 1 := by
      calc
        _ ≤ ∑ i, p i * 1 := by
          apply sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (hp i)
          have ha := loss_bounds h (pop i)
          have hb := loss_bounds j (pop i)
          have hlo : -(1 : ℚ) ≤ loss h (pop i) - loss j (pop i) := by linarith [ha.1, hb.2]
          have hhi : loss h (pop i) - loss j (pop i) ≤ 1 := by linarith [ha.2, hb.1]
          simpa using sq_le_sq' hlo hhi
        _ = 1 := by simpa using ht
    calc
      _ = (∑ i, p i * (loss h (pop i) - loss j (pop i))^2) - r^2 := by
        calc
          _ = ∑ i, (p i * (loss h (pop i) - loss j (pop i))^2 -
              (p i * (loss h (pop i) - loss j (pop i))) * (2*r) + p i * r^2) :=
            sum_congr rfl fun _ _ => by ring
          _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, hr, ht, one_mul]; ring
      _ ≤ 1 := by linarith [sq_nonneg r]

theorem OMA.solution : type_of% @OMA.S_mo_121972_c2.main := by
  intro m k d n hn pop p hp ht H j
  let r := fun i => risk pop p (H i) - risk pop p (H j)
  let g := fun i s => r i - (loss (H i) s - loss (H j) s)
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hscore (i : Fin (k+1)) (xs : List (Session m)) :
      (xs.map (g i)).sum = (xs.length : ℚ) * r i - (score (H i) xs - score (H j) xs) := by
    induction xs with
    | nil => simp [score]
    | cons s xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_succ, score]
      simp only [g, score, List.map_cons, List.sum_cons]
      ring
  have hiid_len (t : ℕ) (F G : List (Session m) → ℚ)
      (hle : ∀ xs, xs.length = t → F xs ≤ G xs) : iid pop p t F ≤ iid pop p t G := by
    induction t generalizing F G with
    | zero => exact hle [] rfl
    | succ t ih =>
      exact ih _ _ fun xs hx => sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hle _ (by simp [hx])) (hp i)
  calc
    _ ≤ iid pop p n (fun xs => ∑ i, ((xs.map (g i)).sum)^2 / (n : ℚ)^2) := by
      apply hiid_len
      intro xs hx
      let e := Finset.exists_min_image Finset.univ (fun i => score (H i) xs)
        Finset.univ_nonempty
      let i := e.choose
      change (max 0 (r i))^2 ≤ _
      have hmin : score (H i) xs ≤ score (H j) xs := e.choose_spec.2 j (mem_univ j)
      refine le_trans ?_ (single_le_sum (fun i _ => by positivity) (mem_univ i))
      apply (le_div_iff₀ (sq_pos_of_pos hnq)).2
      rw [hscore, hx]
      by_cases hr : 0 ≤ r i
      · rw [max_eq_right hr, ← mul_pow]
        apply sq_le_sq'
        · nlinarith [mul_nonneg hr hnq.le]
        · linarith
      · rw [max_eq_left (le_of_not_ge hr)]
        simpa using sq_nonneg ((n : ℚ) * r i - (score (H i) xs - score (H j) xs))
    _ ≤ _ := by
      rw [iid_sum pop p n univ _ ht]
      have hscale (t : ℕ) (F : List (Session m) → ℚ) (c : ℚ) :
          iid pop p t (fun xs => F xs * c) = iid pop p t F * c := by
        induction t generalizing F with
        | zero => rfl
        | succ t ih => simp only [iid, ← mul_assoc, ← sum_mul, ih]
      calc
        _ ≤ ∑ _ : Fin (k+1), (1 : ℚ) / n := by
          apply sum_le_sum
          intro i _
          have hi := centered_bound pop p hp ht (H i) (H j)
          simp only [div_eq_mul_inv, hscale]
          have he := iid_sq pop p ht (g i) hi.1 n 0
          simp only [zero_add, zero_pow (by norm_num : 2 ≠ 0)] at he
          rw [he, ← div_eq_mul_inv, ← div_eq_mul_inv]
          apply (div_le_iff₀ (sq_pos_of_pos hnq)).2
          have hb := mul_le_mul_of_nonneg_left hi.2 hnq.le
          have hq : (1 / (n : ℚ)) * (n : ℚ)^2 = n := by field_simp
          rw [hq]
          simpa only [mul_one] using hb
        _ = _ := by simp [div_eq_mul_inv]
