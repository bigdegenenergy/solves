import OMAStatements.S_mo_355729_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_355729_c2

namespace OMA.P_mo_355729_c2

open Filter Topology Matrix Finset Set

variable {m n k : ℕ}

/-! ### Grid and ordered product basics -/

private lemma one_mem_grid (n k : ℕ) : (1 : Mat n) ∈ grid n k := by
  simp [grid]

private lemma mem_grid_isUnit {A : Mat n} (hA : A ∈ grid n k) : IsUnit A := by
  simp only [grid, Finset.mem_insert, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and] at hA
  rcases hA with rfl | ⟨_, hu⟩
  · exact isUnit_one
  · exact hu

private lemma isUnit_inv_of_isUnit {A : Mat n} (hA : IsUnit A) : IsUnit A⁻¹ := by
  have hd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact (Matrix.isUnit_iff_isUnit_det A⁻¹).mpr (by
    rw [Matrix.det_nonsing_inv]
    exact hd.ringInverse)

private lemma card_grid_pos (n k : ℕ) : 0 < (grid n k).card :=
  Finset.card_pos.mpr ⟨1, one_mem_grid n k⟩

private lemma card_grid_le (n k : ℕ) : (grid n k).card ≤ 1 + (2 * k ^ 2 + 1) ^ (n * n) := by
  classical
  let imgs : Finset (Mat n) :=
    Finset.univ.image (fun d : Fin n → Fin n → Digit k =>
      Matrix.of fun i j => ((d i j).val : ℝ) / k)
  have hsub : grid n k ⊆ insert 1 imgs := by
    intro A hA
    simp only [grid, Finset.mem_insert, Finset.mem_filter] at hA
    simp only [Finset.mem_insert]
    rcases hA with rfl | ⟨himg, _⟩
    · exact Or.inl rfl
    · exact Or.inr himg
  calc (grid n k).card
      ≤ (insert (1 : Mat n) imgs).card := Finset.card_le_card hsub
    _ ≤ imgs.card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.univ : Finset (Fin n → Fin n → Digit k)).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ = 1 + Fintype.card (Digit k) ^ (n * n) := by
        rw [add_comm, Finset.card_univ]
        simp [Fintype.card_fin, pow_mul]
    _ = 1 + (2 * k ^ 2 + 1) ^ (n * n) := by
        congr 2
        rw [Fintype.card_coe, Int.card_Icc]
        have h : (k : ℤ) ^ 2 + 1 - -(k : ℤ) ^ 2 = ((2 * k ^ 2 + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [h, Int.toNat_natCast]

private lemma orderedProduct_zero (Q : Family 0 n) : orderedProduct Q = Q 0 := by
  simp [orderedProduct, List.ofFn_succ]

private lemma orderedProduct_cons (Q : Mat n) (P : Family m n) :
    orderedProduct (Fin.cons Q P) = orderedProduct P * Q := by
  simp [orderedProduct, List.ofFn_succ, List.reverse_cons, List.prod_append, mul_assoc]

private lemma orderedProduct_one (m n : ℕ) :
    orderedProduct (fun _ : Fin (m + 1) => (1 : Mat n)) = 1 := by
  induction m with
  | zero => exact orderedProduct_zero _
  | succ m ih =>
    have hcons : (fun _ : Fin (m + 2) => (1 : Mat n)) =
        Fin.cons (1 : Mat n) (fun _ : Fin (m + 1) => (1 : Mat n)) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [hcons, orderedProduct_cons, ih, mul_one]

private lemma det_list_prod (l : List (Mat n)) : l.prod.det = (l.map Matrix.det).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Matrix.det_mul, ih]

private lemma isUnit_of_orderedProduct_eq_one {Q : Family m n} (h : orderedProduct Q = 1) :
    ∀ i, IsUnit (Q i) := by
  have hd : ((List.ofFn Q).reverse.map Matrix.det).prod = 1 := by
    rw [← det_list_prod]
    change (orderedProduct Q).det = 1
    rw [h, Matrix.det_one]
  intro i
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  have hmem : (Q i).det ∈ (List.ofFn Q).reverse.map Matrix.det :=
    List.mem_map.mpr ⟨Q i, List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩), rfl⟩
  rw [h0] at hmem
  have hz := List.prod_eq_zero hmem
  rw [hd] at hz
  exact one_ne_zero hz

private lemma feasible_iff {Q : Family m n} : feasible Q ↔ orderedProduct Q = 1 :=
  ⟨fun h => h.1, fun h => ⟨h, isUnit_of_orderedProduct_eq_one h⟩⟩

/-! ### Dynamic programming correctness and work bound -/

private lemma pick_mem {s : Multiset (Plan m n)} (h : s ≠ 0) : pick s h ∈ s :=
  (Multiset.exists_min_image Plan.cost h).choose_spec.1

private lemma pick_le {s : Multiset (Plan m n)} (h : s ≠ 0) {p : Plan m n} (hp : p ∈ s) :
    (pick s h).cost ≤ p.cost :=
  (Multiset.exists_min_image Plan.cost h).choose_spec.2 p hp

private lemma tabulate_rows_card (k w : ℕ) (f : Mat n → Multiset (Plan m n)) (h : ∀ A, f A ≠ 0) :
    (tabulate k w f h).rows.card = (grid n k).card := by
  simp [tabulate]

private lemma dp_rows_card (k : ℕ) {m : ℕ} (X Y : Family m n) :
    (dp k X Y).rows.card = (grid n k).card := by
  cases m with
  | zero => simp [dp, tabulate_rows_card]
  | succ m => simp [dp, step, tabulate_rows_card]

private lemma dp_work_le (k : ℕ) {m : ℕ} (X Y : Family m n) :
    (dp k X Y).work ≤ (m + 1) * (grid n k).card ^ 2 := by
  induction m with
  | zero =>
    simp only [dp, tabulate, Multiset.card_singleton, Finset.sum_const, smul_eq_mul, mul_one,
      zero_add, zero_add, one_mul, sq]
    exact Nat.le_mul_of_pos_left _ (card_grid_pos n k)
  | succ m ih =>
    have hcard : (dp k (Fin.tail X) (Fin.tail Y)).rows.card = (grid n k).card :=
      dp_rows_card k _ _
    have hih := ih (Fin.tail X) (Fin.tail Y)
    calc (dp k X Y).work
        = (dp k (Fin.tail X) (Fin.tail Y)).work +
            ∑ A ∈ grid n k, ((dp k (Fin.tail X) (Fin.tail Y)).rows.map (extend (X 0) (Y 0) A)).card := rfl
      _ = (dp k (Fin.tail X) (Fin.tail Y)).work + (grid n k).card ^ 2 := by
          simp [Multiset.card_map, hcard, sq]
      _ ≤ (m + 1) * (grid n k).card ^ 2 + (grid n k).card ^ 2 := by
          omega
      _ = (m + 1 + 1) * (grid n k).card ^ 2 := by
          ring

private lemma dp_row_spec (k : ℕ) {m : ℕ} (X Y : Family m n) {A : Mat n} {p : Plan m n}
    (hp : (A, p) ∈ (dp k X Y).rows) :
    A ∈ grid n k ∧ orderedProduct p.path = A⁻¹ ∧ (∀ i, IsUnit (p.path i)) ∧
      p.cost = loss X Y p.path := by
  induction m generalizing A with
  | zero =>
    simp only [dp, tabulate, Multiset.mem_map, Finset.mem_val] at hp
    obtain ⟨B, hB, heq⟩ := hp
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hmem : pick ({⟨stage (X 0) (Y 0) B⁻¹, fun _ => B⁻¹⟩} : Multiset (Plan 0 n)) (by simp) ∈
        ({⟨stage (X 0) (Y 0) B⁻¹, fun _ => B⁻¹⟩} : Multiset (Plan 0 n)) := pick_mem _
    simp only [Multiset.mem_singleton] at hmem
    rw [hmem]
    refine ⟨hB, orderedProduct_zero _, fun _ => isUnit_inv_of_isUnit (mem_grid_isUnit hB), ?_⟩
    simp [loss]
  | succ m ih =>
    simp only [dp, step, tabulate, Multiset.mem_map, Finset.mem_val] at hp
    obtain ⟨B, hB, heq⟩ := hp
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hmem := pick_mem (s := (dp k (Fin.tail X) (Fin.tail Y)).rows.map (extend (X 0) (Y 0) B))
      (by
        obtain ⟨q, hq⟩ := (dp k (Fin.tail X) (Fin.tail Y)).covers 1 (one_mem_grid n k)
        intro e
        have h : extend (X 0) (Y 0) B (1, q) ∈
            (dp k (Fin.tail X) (Fin.tail Y)).rows.map (extend (X 0) (Y 0) B) :=
          Multiset.mem_map.mpr ⟨(1, q), hq, rfl⟩
        rw [e] at h
        simp at h)
    obtain ⟨r, hr, hr_eq⟩ := Multiset.mem_map.mp hmem
    have hinvB : IsUnit B⁻¹ := isUnit_inv_of_isUnit (mem_grid_isUnit hB)
    obtain ⟨hC, hprod, hunit, hcost⟩ := ih (Fin.tail X) (Fin.tail Y) hr
    have hQ : IsUnit (r.1 * B⁻¹) := (mem_grid_isUnit hC).mul hinvB
    rw [← hr_eq]
    refine ⟨hB, ?_, ?_, ?_⟩
    · dsimp [extend]
      rw [orderedProduct_cons, hprod, ← mul_assoc]
      have hdetC : IsUnit r.1.det := (Matrix.isUnit_iff_isUnit_det r.1).mp (mem_grid_isUnit hC)
      rw [Matrix.nonsing_inv_mul r.1 hdetC, one_mul]
    · intro i
      dsimp [extend]
      cases i using Fin.cases with
      | zero => exact hQ
      | succ j => exact hunit j
    · dsimp [extend]
      rw [loss, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hcost]
      rfl

private lemma dp_row_le (k : ℕ) {m : ℕ} (X Y : Family m n) (S : Fin (m + 2) → Mat n)
    (hS : ∀ i, S i ∈ grid n k) (hlast : S (Fin.last (m + 1)) = 1) {p : Plan m n}
    (hp : (S 0, p) ∈ (dp k X Y).rows) :
    p.cost ≤ loss X Y (fun i : Fin (m + 1) => S i.succ * (S i.castSucc)⁻¹) := by
  induction m with
  | zero =>
    simp only [dp, tabulate, Multiset.mem_map, Finset.mem_val] at hp
    obtain ⟨B, _, heq⟩ := hp
    have hB : B = S 0 := congrArg Prod.fst heq
    have hp_eq : p = pick {⟨stage (X 0) (Y 0) (S 0)⁻¹, fun _ => (S 0)⁻¹⟩} (by simp) := by
      have := congrArg Prod.snd heq
      subst hB
      exact this.symm
    have hmem : p ∈ ({⟨stage (X 0) (Y 0) (S 0)⁻¹, fun _ => (S 0)⁻¹⟩} : Multiset (Plan 0 n)) := by
      rw [hp_eq]
      exact pick_mem _
    simp only [Multiset.mem_singleton] at hmem
    subst hmem
    have h1 : S 1 = 1 := hlast
    simp [loss, h1]
  | succ m ih =>
    simp only [dp, step, tabulate, Multiset.mem_map, Finset.mem_val] at hp
    obtain ⟨B, _, heq⟩ := hp
    rcases Prod.mk.inj heq with ⟨hB, rfl⟩
    subst hB
    obtain ⟨q, hq⟩ := (dp k (Fin.tail X) (Fin.tail Y)).covers (S 1) (hS 1)
    have hq_le := ih (Fin.tail X) (Fin.tail Y) (Fin.tail S)
      (fun i => hS i.succ)
      (by
        change S (Fin.last (m + 1)).succ = 1
        exact hlast)
      hq
    have hext_mem : extend (X 0) (Y 0) (S 0) (S 1, q) ∈
        (dp k (Fin.tail X) (Fin.tail Y)).rows.map (extend (X 0) (Y 0) (S 0)) :=
      Multiset.mem_map.mpr ⟨(S 1, q), hq, rfl⟩
    have hne : (dp k (Fin.tail X) (Fin.tail Y)).rows.map (extend (X 0) (Y 0) (S 0)) ≠ 0 := by
      intro e
      rw [e] at hext_mem
      simp at hext_mem
    have hmin : (pick ((dp k (Fin.tail X) (Fin.tail Y)).rows.map (extend (X 0) (Y 0) (S 0))) hne).cost ≤
        (extend (X 0) (Y 0) (S 0) (S 1, q)).cost :=
      pick_le hne hext_mem
    calc (pick ((dp k (Fin.tail X) (Fin.tail Y)).rows.map (extend (X 0) (Y 0) (S 0))) hne).cost
        ≤ stage (X 0) (Y 0) (S 1 * (S 0)⁻¹) + q.cost := hmin
      _ ≤ stage (X 0) (Y 0) (S 1 * (S 0)⁻¹) +
            loss (Fin.tail X) (Fin.tail Y) (fun i => Fin.tail S i.succ * (Fin.tail S i.castSucc)⁻¹) :=
          add_le_add le_rfl hq_le
      _ = loss X Y (fun i : Fin (m + 2) => S i.succ * (S i.castSucc)⁻¹) := by
          conv_rhs => rw [loss, Fin.sum_univ_succ]
          rfl

private lemma output_mem (X Y : Family m n) (k : ℕ) :
    (1, output X Y k) ∈ (dp k X Y).rows :=
  ((dp k X Y).covers 1 (one_mem_grid n k)).choose_spec

private lemma output_feasible (X Y : Family m n) (k : ℕ) : feasible (output X Y k).path := by
  obtain ⟨_, hprod, hunit, _⟩ := dp_row_spec k X Y (output_mem X Y k)
  refine ⟨?_, hunit⟩
  rw [hprod, Matrix.inv_eq_right_inv (mul_one 1)]

private lemma output_cost (X Y : Family m n) (k : ℕ) :
    (output X Y k).cost = loss X Y (output X Y k).path :=
  (dp_row_spec k X Y (output_mem X Y k)).2.2.2

private lemma output_le_grid (X Y : Family m n) (k : ℕ) (S : Fin (m + 2) → Mat n)
    (hS : ∀ i, S i ∈ grid n k) (h0 : S 0 = 1) (hlast : S (Fin.last (m + 1)) = 1) :
    loss X Y (output X Y k).path ≤ loss X Y (fun i : Fin (m + 1) => S i.succ * (S i.castSucc)⁻¹) := by
  rw [← output_cost]
  apply dp_row_le k X Y S hS hlast
  rw [h0]
  exact output_mem X Y k

/-! ### Prefix products -/

private def prefixProd (Z : Family m n) : Fin (m + 2) → Mat n :=
  Fin.induction 1 (fun i p => Z i * p)

private lemma prefixProd_zero (Z : Family m n) : prefixProd Z 0 = 1 := rfl

private lemma prefixProd_succ (Z : Family m n) (i : Fin (m + 1)) :
    prefixProd Z i.succ = Z i * prefixProd Z i.castSucc := by
  simp [prefixProd]

private lemma prefixProd_cons_succ (Q : Mat n) (P : Family m n) (j : Fin (m + 2)) :
    prefixProd (Fin.cons Q P) j.succ = prefixProd P j * Q := by
  induction j using Fin.induction with
  | zero =>
    rw [prefixProd_succ, Fin.cons_zero, Fin.castSucc_zero, prefixProd_zero, mul_one,
      prefixProd_zero, one_mul]
  | succ j ih =>
    rw [prefixProd_succ, Fin.cons_succ]
    change P j * prefixProd (Fin.cons Q P) j.castSucc.succ = prefixProd P j.succ * Q
    rw [ih, prefixProd_succ, mul_assoc]

private lemma prefixProd_last (Z : Family m n) :
    prefixProd Z (Fin.last (m + 1)) = orderedProduct Z := by
  induction m with
  | zero =>
    rw [show Fin.last 1 = (0 : Fin 1).succ from rfl, prefixProd_succ, Fin.castSucc_zero,
      prefixProd_zero, mul_one, orderedProduct_zero]
  | succ m ih =>
    have hcons : Z = Fin.cons (Z 0) (Fin.tail Z) := (Fin.cons_self_tail Z).symm
    conv_lhs => rw [hcons]
    conv_rhs => rw [hcons]
    rw [show Fin.last (m + 2) = (Fin.last (m + 1)).succ from rfl,
      prefixProd_cons_succ, ih (Fin.tail Z), orderedProduct_cons]

private lemma prefixProd_isUnit {Z : Family m n} (hZ : ∀ i, IsUnit (Z i)) :
    ∀ j : Fin (m + 2), IsUnit (prefixProd Z j) := by
  intro j
  induction j using Fin.induction with
  | zero => rw [prefixProd_zero]; exact isUnit_one
  | succ i ih => rw [prefixProd_succ]; exact (hZ i).mul ih

private lemma prefixProd_ratio {Z : Family m n} (hZ : ∀ i, IsUnit (Z i)) (i : Fin (m + 1)) :
    prefixProd Z i.succ * (prefixProd Z i.castSucc)⁻¹ = Z i := by
  rw [prefixProd_succ, mul_assoc]
  have hd : IsUnit (prefixProd Z i.castSucc).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (prefixProd_isUnit hZ i.castSucc)
  rw [Matrix.mul_nonsing_inv _ hd, mul_one]

/-! ### Grid rounding and local Lipschitz estimates -/

private noncomputable def roundDigit (k : ℕ) (x : ℝ) : ℤ :=
  max (-(k : ℤ) ^ 2) (min ((k : ℤ) ^ 2) ⌊(k : ℝ) * x⌋)

private lemma roundDigit_mem (k : ℕ) (x : ℝ) :
    roundDigit k x ∈ Finset.Icc (-(k : ℤ) ^ 2) ((k : ℤ) ^ 2) := by
  simp only [roundDigit, Finset.mem_Icc]
  constructor
  · exact le_max_left _ _
  · exact max_le (by nlinarith [sq_nonneg (k : ℤ)]) (min_le_left _ _)

private noncomputable def approxMat (k : ℕ) (A : Mat n) : Mat n :=
  Matrix.of fun i j => ((roundDigit k (A i j)) : ℝ) / k

private lemma approxMat_mem_grid {k : ℕ} {A : Mat n} (hu : IsUnit (approxMat k A)) :
    approxMat k A ∈ grid n k := by
  simp only [grid, Finset.mem_insert, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  right
  refine ⟨⟨fun i j => ⟨roundDigit k (A i j), roundDigit_mem k (A i j)⟩, rfl⟩, hu⟩

private lemma approxMat_entry_sub_le {k : ℕ} (hk : 0 < k) {A : Mat n}
    (hA : ∀ i j, |A i j| ≤ (k : ℝ)) (i j : Fin n) :
    |approxMat k A i j - A i j| ≤ 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hab := abs_le.mp (hA i j)
  have hlo : (-(k : ℤ) ^ 2 : ℝ) ≤ (k : ℝ) * A i j := by
    push_cast
    nlinarith
  have hhi : (k : ℝ) * A i j ≤ ((k : ℤ) ^ 2 : ℝ) := by
    push_cast
    nlinarith
  have hfl_le : ⌊(k : ℝ) * A i j⌋ ≤ (k : ℤ) ^ 2 := Int.floor_le_iff.mpr (by
    push_cast
    nlinarith)
  have hfl_ge : -(k : ℤ) ^ 2 ≤ ⌊(k : ℝ) * A i j⌋ := Int.le_floor.mpr (by
    push_cast
    nlinarith)
  have hrd : roundDigit k (A i j) = ⌊(k : ℝ) * A i j⌋ := by
    simp only [roundDigit, min_eq_right hfl_le, max_eq_right hfl_ge]
  dsimp [approxMat]
  rw [hrd]
  have h1 : (⌊(k : ℝ) * A i j⌋ : ℝ) ≤ (k : ℝ) * A i j := Int.floor_le _
  have h2 : (k : ℝ) * A i j - 1 < (⌊(k : ℝ) * A i j⌋ : ℝ) := Int.sub_one_lt_floor _
  rw [abs_le]
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  constructor
  · have : -1 ≤ (⌊(k : ℝ) * A i j⌋ : ℝ) - (k : ℝ) * A i j := by linarith
    calc -(1 / (k : ℝ))
        = (-1) / (k : ℝ) := by ring
      _ ≤ ((⌊(k : ℝ) * A i j⌋ : ℝ) - (k : ℝ) * A i j) / (k : ℝ) :=
          div_le_div_of_nonneg_right this hkpos.le
      _ = (⌊(k : ℝ) * A i j⌋ : ℝ) / (k : ℝ) - A i j := by field_simp [hkne]
  · have : (⌊(k : ℝ) * A i j⌋ : ℝ) - (k : ℝ) * A i j ≤ 1 := by linarith
    calc (⌊(k : ℝ) * A i j⌋ : ℝ) / (k : ℝ) - A i j
        = ((⌊(k : ℝ) * A i j⌋ : ℝ) - (k : ℝ) * A i j) / (k : ℝ) := by field_simp [hkne]
      _ ≤ 1 / (k : ℝ) := div_le_div_of_nonneg_right this hkpos.le

private lemma mul_entry_abs_le {A B : Mat n} {a b : ℝ} (ha0 : 0 ≤ a) (_hb0 : 0 ≤ b)
    (ha : ∀ i j, |A i j| ≤ a) (hb : ∀ i j, |B i j| ≤ b) (i j : Fin n) :
    |(A * B) i j| ≤ (n : ℝ) * a * b := by
  rw [Matrix.mul_apply]
  calc |∑ l : Fin n, A i l * B l j|
      ≤ ∑ l : Fin n, |A i l * B l j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin n, |A i l| * |B l j| := by simp [abs_mul]
    _ ≤ ∑ _l : Fin n, a * b := by
        apply Finset.sum_le_sum
        intro l _
        exact mul_le_mul (ha i l) (hb l j) (abs_nonneg _) ha0
    _ = (n : ℝ) * a * b := by
        simp [mul_assoc]

private lemma inv_entry_sub_le {A B : Mat n} (hA : IsUnit A) (hB : IsUnit B)
    {M ε : ℝ} (hM0 : 0 ≤ M) (hε0 : 0 ≤ ε)
    (hAi : ∀ i j, |A⁻¹ i j| ≤ M) (hBi : ∀ i j, |B⁻¹ i j| ≤ M)
    (hε : ∀ i j, |B i j - A i j| ≤ ε) (i j : Fin n) :
    |B⁻¹ i j - A⁻¹ i j| ≤ (n : ℝ) ^ 2 * M ^ 2 * ε := by
  have hsub : B⁻¹ - A⁻¹ = B⁻¹ * (A - B) * A⁻¹ :=
    Matrix.inv_sub_inv (iff_of_true hB hA)
  have heq : B⁻¹ i j - A⁻¹ i j = (B⁻¹ * (A - B) * A⁻¹) i j := by
    have := congrFun (congrFun hsub i) j
    simpa [Matrix.sub_apply] using this
  rw [heq]
  have hAB : ∀ x y, |(A - B) x y| ≤ ε := by
    intro x y
    rw [Matrix.sub_apply, abs_sub_comm]
    exact hε x y
  have hmid : ∀ x y, |(B⁻¹ * (A - B)) x y| ≤ (n : ℝ) * M * ε :=
    mul_entry_abs_le hM0 hε0 hBi hAB
  have hmul : |(B⁻¹ * (A - B) * A⁻¹) i j| ≤ (n : ℝ) * ((n : ℝ) * M * ε) * M :=
    mul_entry_abs_le (by positivity) hM0 hmid hAi i j
  nlinarith

private lemma mul_entry_sub_le {A A' B B' : Mat n} {MA MB εA εB : ℝ}
    (hMA0 : 0 ≤ MA) (hMB0 : 0 ≤ MB) (hεA0 : 0 ≤ εA) (hεB0 : 0 ≤ εB)
    (hA : ∀ i j, |A i j| ≤ MA) (hB' : ∀ i j, |B' i j| ≤ MB)
    (hεA : ∀ i j, |A' i j - A i j| ≤ εA) (hεB : ∀ i j, |B' i j - B i j| ≤ εB)
    (i j : Fin n) :
    |(A' * B') i j - (A * B) i j| ≤ (n : ℝ) * εA * MB + (n : ℝ) * MA * εB := by
  have hdecomp : A' * B' - A * B = (A' - A) * B' + A * (B' - B) := by
    simp [Matrix.sub_mul, Matrix.mul_sub]
  have heq : (A' * B') i j - (A * B) i j = ((A' - A) * B') i j + (A * (B' - B)) i j := by
    have := congrFun (congrFun hdecomp i) j
    simpa [Matrix.sub_apply, Matrix.add_apply] using this
  rw [heq]
  have h1 := mul_entry_abs_le hεA0 hMB0 hεA hB' i j
  have h2 := mul_entry_abs_le hMA0 hεB0 hA hεB i j
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma exists_inv_ball {A₀ : Mat n} (hA₀ : IsUnit A₀) :
    ∃ r > 0, ∃ M ≥ 0, ∀ B : Mat n, (∀ i j, |B i j - A₀ i j| ≤ r) →
      IsUnit B ∧ ∀ i j, |B⁻¹ i j| ≤ M := by
  have hdet0 : A₀.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A₀).mp hA₀)
  have hring : ContinuousAt Ring.inverse A₀.det := by
    have heq : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext fun x => by simp
    rw [heq]
    exact continuousAt_inv₀ hdet0
  have hinv_cont : ContinuousAt Inv.inv A₀ := continuousAt_matrix_inv A₀ hring
  have hdet_open : IsOpen {B : Mat n | B.det ≠ 0} :=
    isOpen_ne.preimage (Continuous.matrix_det continuous_id)
  have hdet_mem : {B : Mat n | B.det ≠ 0} ∈ 𝓝 A₀ := hdet_open.mem_nhds hdet0
  let M : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, |A₀⁻¹ i j|
  have hM0 : 0 ≤ M := by
    positivity
  have hA₀i_lt : ∀ i j, |A₀⁻¹ i j| < M := fun i j => by
    have hle : |A₀⁻¹ i j| ≤ ∑ x : Fin n, ∑ y : Fin n, |A₀⁻¹ x y| := by
      calc |A₀⁻¹ i j| ≤ ∑ y : Fin n, |A₀⁻¹ i y| :=
            Finset.single_le_sum (f := fun y => |A₀⁻¹ i y|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
        _ ≤ ∑ x : Fin n, ∑ y : Fin n, |A₀⁻¹ x y| :=
            Finset.single_le_sum (f := fun x => ∑ y : Fin n, |A₀⁻¹ x y|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hbd_mem : ∀ i j : Fin n, {B : Mat n | |B⁻¹ i j| < M} ∈ 𝓝 A₀ := by
    intro i j
    have hcont_ij : ContinuousAt (fun B : Mat n => |B⁻¹ i j|) A₀ := by
      have heval : Continuous (fun B : Mat n => B i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact (continuous_abs.continuousAt.comp (heval.continuousAt.comp hinv_cont))
    exact hcont_ij.preimage_mem_nhds (isOpen_Iio.mem_nhds (hA₀i_lt i j))
  have hall_mem : {B : Mat n | B.det ≠ 0 ∧ ∀ i j, |B⁻¹ i j| < M} ∈ 𝓝 A₀ := by
    refine Filter.inter_mem hdet_mem ?_
    exact (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hbd_mem i j)
  have hall_mem' : {B : Fin n → Fin n → ℝ | (Matrix.of B).det ≠ 0 ∧
      ∀ i j, |(Matrix.of B)⁻¹ i j| < M} ∈ 𝓝 (fun i j => A₀ i j) := hall_mem
  obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp hall_mem'
  refine ⟨ε / 2, half_pos hεpos, M, hM0, fun B hB => ?_⟩
  have hdist : dist (fun i j => B i j) (fun i j => A₀ i j) < ε := by
    have hle : dist (fun i j => B i j) (fun i j => A₀ i j) ≤ ε / 2 := by
      rw [dist_pi_le_iff (half_pos hεpos).le]
      intro i
      rw [dist_pi_le_iff (half_pos hεpos).le]
      intro j
      simpa [Real.dist_eq] using hB i j
    linarith
  have hmem := hball hdist
  refine ⟨(Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hmem.1),
    fun i j => (hmem.2 i j).le⟩

private lemma exists_grid_rate (X Y Z : Family m n) (hZ : feasible Z) :
    ∃ K : ℕ, ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℕ, K ≤ k →
      loss X Y (output X Y k).path - loss X Y Z ≤ C₁ / (k : ℝ) := by
  let A : Fin (m + 2) → Mat n := prefixProd Z
  have hAu : ∀ j, IsUnit (A j) := prefixProd_isUnit hZ.2
  have hball_j : ∀ j : Fin (m + 2), ∃ r > 0, ∃ M ≥ 0,
      ∀ B : Mat n, (∀ i l, |B i l - A j i l| ≤ r) → IsUnit B ∧ ∀ i l, |B⁻¹ i l| ≤ M :=
    fun j => exists_inv_ball (hAu j)
  choose rj hrj_pos Mj hMj_nn hMj using hball_j
  let r : ℝ := Finset.univ.inf' Finset.univ_nonempty rj
  have hr_pos : 0 < r := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hrj_pos j
  have hr_le : ∀ j, r ≤ rj j := fun j => Finset.inf'_le rj (Finset.mem_univ j)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty Mj
  have hM_nn : 0 ≤ M := le_trans (hMj_nn 0) (Finset.le_sup' Mj (Finset.mem_univ 0))
  have hM_ge : ∀ j, Mj j ≤ M := fun j => Finset.le_sup' Mj (Finset.mem_univ j)
  let BA : ℝ := 1 + ∑ j : Fin (m + 2), ∑ i : Fin n, ∑ l : Fin n, |A j i l|
  have hBA_nn : 0 ≤ BA := by positivity
  have hA_le : ∀ j i l, |A j i l| ≤ BA := fun j i l => by
    have h1 : |A j i l| ≤ ∑ l' : Fin n, |A j i l'| :=
      Finset.single_le_sum (f := fun l' => |A j i l'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    have h2 : ∑ l' : Fin n, |A j i l'| ≤ ∑ i' : Fin n, ∑ l' : Fin n, |A j i' l'| :=
      Finset.single_le_sum (f := fun i' => ∑ l' : Fin n, |A j i' l'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 : ∑ i' : Fin n, ∑ l' : Fin n, |A j i' l'| ≤
        ∑ j' : Fin (m + 2), ∑ i' : Fin n, ∑ l' : Fin n, |A j' i' l'| :=
      Finset.single_le_sum (f := fun j' => ∑ i' : Fin n, ∑ l' : Fin n, |A j' i' l'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    linarith
  let K : ℕ := ⌈max BA (1 / r)⌉₊ + 1
  have hK_ge_BA : BA ≤ (K : ℝ) := by
    have h1 : BA ≤ max BA (1 / r) := le_max_left _ _
    have h2 : max BA (1 / r) ≤ ⌈max BA (1 / r)⌉₊ := Nat.le_ceil _
    have h3 : (⌈max BA (1 / r)⌉₊ : ℝ) ≤ (K : ℝ) := by push_cast [K]; linarith
    linarith
  have hK_ge_invr : 1 / r ≤ (K : ℝ) := by
    have h1 : 1 / r ≤ max BA (1 / r) := le_max_right _ _
    have h2 : max BA (1 / r) ≤ ⌈max BA (1 / r)⌉₊ := Nat.le_ceil _
    have h3 : (⌈max BA (1 / r)⌉₊ : ℝ) ≤ (K : ℝ) := by push_cast [K]; linarith
    linarith
  let BQ : ℝ := (n : ℝ) * (BA + r) * M
  have hBQ_nn : 0 ≤ BQ := by positivity
  let CQ : ℝ := (n : ℝ) * M + (n : ℝ) * BA * ((n : ℝ) ^ 2 * M ^ 2)
  have hCQ_nn : 0 ≤ CQ := by positivity
  have hL_stage : ∀ i : Fin (m + 1), ∃ L : ℝ, 0 ≤ L ∧
      ∀ Q Q' : Mat n, ∀ δ : ℝ, 0 ≤ δ →
        (∀ x y, |Q x y| ≤ BQ) → (∀ x y, |Q' x y| ≤ BQ) →
        (∀ x y, |Q' x y - Q x y| ≤ δ) →
        stage (X i) (Y i) Q' - stage (X i) (Y i) Q ≤ L * δ := by
    intro i
    let MX : ℝ := ∑ x : Fin n, ∑ y : Fin n, |X i x y|
    let MY : ℝ := ∑ x : Fin n, ∑ y : Fin n, |Y i x y|
    let R : ℝ := (n : ℝ) * BQ * MX + MY
    refine ⟨(n : ℝ) ^ 2 * (2 * R * ((n : ℝ) * MX)), by positivity, ?_⟩
    intro Q Q' δ hδ0 hQ hQ' hdiff
    have hMX0 : 0 ≤ MX := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hMY0 : 0 ≤ MY := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hR0 : 0 ≤ R := by positivity
    have hXle : ∀ x y, |X i x y| ≤ MX := fun x y =>
      (Finset.single_le_sum (f := fun y' => |X i x y'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ y)).trans
        (Finset.single_le_sum (f := fun x' => ∑ y' : Fin n, |X i x' y'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x))
    have hYle : ∀ x y, |Y i x y| ≤ MY := fun x y =>
      (Finset.single_le_sum (f := fun y' => |Y i x y'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ y)).trans
        (Finset.single_le_sum (f := fun x' => ∑ y' : Fin n, |Y i x' y'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x))
    have hterm : ∀ x y : Fin n,
        ((Q' * X i - Y i) x y) ^ 2 - ((Q * X i - Y i) x y) ^ 2 ≤
          2 * R * ((n : ℝ) * MX) * δ := by
      intro x y
      have hu : |(Q' * X i - Y i) x y| ≤ R := by
        rw [Matrix.sub_apply]
        exact (abs_sub _ _).trans (add_le_add (mul_entry_abs_le hBQ_nn hMX0 hQ' hXle x y) (hYle x y))
      have hv : |(Q * X i - Y i) x y| ≤ R := by
        rw [Matrix.sub_apply]
        exact (abs_sub _ _).trans (add_le_add (mul_entry_abs_le hBQ_nn hMX0 hQ hXle x y) (hYle x y))
      have hduv : |(Q' * X i - Y i) x y - (Q * X i - Y i) x y| ≤ (n : ℝ) * δ * MX := by
        have heq : (Q' * X i - Y i) x y - (Q * X i - Y i) x y = ((Q' - Q) * X i) x y := by
          simp [Matrix.sub_mul, Matrix.sub_apply]
        rw [heq]
        exact mul_entry_abs_le hδ0 hMX0 hdiff hXle x y
      have hsum : |(Q' * X i - Y i) x y + (Q * X i - Y i) x y| ≤ 2 * R := by
        linarith [abs_add_le ((Q' * X i - Y i) x y) ((Q * X i - Y i) x y)]
      calc ((Q' * X i - Y i) x y) ^ 2 - ((Q * X i - Y i) x y) ^ 2
          ≤ |((Q' * X i - Y i) x y) ^ 2 - ((Q * X i - Y i) x y) ^ 2| := le_abs_self _
        _ = |(Q' * X i - Y i) x y - (Q * X i - Y i) x y| *
              |(Q' * X i - Y i) x y + (Q * X i - Y i) x y| := by
            rw [← abs_mul]; ring_nf
        _ ≤ ((n : ℝ) * δ * MX) * (2 * R) :=
            mul_le_mul hduv hsum (abs_nonneg _) (by positivity)
        _ = 2 * R * ((n : ℝ) * MX) * δ := by ring
    calc stage (X i) (Y i) Q' - stage (X i) (Y i) Q
        = ∑ x : Fin n, ∑ y : Fin n,
            (((Q' * X i - Y i) x y) ^ 2 - ((Q * X i - Y i) x y) ^ 2) := by
            simp [stage, Finset.sum_sub_distrib]
      _ ≤ ∑ _x : Fin n, ∑ _y : Fin n, 2 * R * ((n : ℝ) * MX) * δ :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
      _ = (n : ℝ) ^ 2 * (2 * R * ((n : ℝ) * MX)) * δ := by
            simp [sq]
            ring
  choose Li hLi_nn hLi using hL_stage
  let C₁ : ℝ := 1 + (∑ i : Fin (m + 1), Li i) * CQ
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ ∑ i : Fin (m + 1), Li i := Finset.sum_nonneg fun i _ => hLi_nn i
    positivity
  refine ⟨K, C₁, hC₁_pos, fun k hk => ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) hk
  have hk_rpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hk_ge_K : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hinvk_le_r : 1 / (k : ℝ) ≤ r := by
    rw [div_le_iff₀ hk_rpos]
    have h1 : 1 ≤ (K : ℝ) * r := by rwa [div_le_iff₀ hr_pos] at hK_ge_invr
    nlinarith
  let S : Fin (m + 2) → Mat n :=
    fun j => if j = 0 ∨ j = Fin.last (m + 1) then 1 else approxMat k (A j)
  have hS0 : S 0 = 1 := by simp [S]
  have hSlast : S (Fin.last (m + 1)) = 1 := by simp [S]
  have hS_diff : ∀ j x y, |S j x y - A j x y| ≤ 1 / (k : ℝ) := by
    intro j x y
    by_cases hj : j = 0 ∨ j = Fin.last (m + 1)
    · rcases hj with rfl | rfl
      · simp [S, A, prefixProd_zero]
      · simp [S, A, prefixProd_last, hZ.1]
    · simp only [S, if_neg hj]
      exact approxMat_entry_sub_le hk_pos (fun a b => (hA_le j a b).trans (hK_ge_BA.trans hk_ge_K)) x y
  have hS_unit_inv : ∀ j, IsUnit (S j) ∧ ∀ x y, |(S j)⁻¹ x y| ≤ M := by
    intro j
    have hnear : ∀ x y, |S j x y - A j x y| ≤ rj j := fun x y =>
      (hS_diff j x y).trans (hinvk_le_r.trans (hr_le j))
    obtain ⟨hu, hi⟩ := hMj j (S j) hnear
    exact ⟨hu, fun x y => (hi x y).trans (hM_ge j)⟩
  have hA_inv : ∀ j x y, |(A j)⁻¹ x y| ≤ M := by
    intro j x y
    have hnear : ∀ a b, |A j a b - A j a b| ≤ rj j := fun _ _ => by simp [(hrj_pos j).le]
    exact ((hMj j (A j) hnear).2 x y).trans (hM_ge j)
  have hS_grid : ∀ j, S j ∈ grid n k := by
    intro j
    by_cases hj : j = 0 ∨ j = Fin.last (m + 1)
    · simp [S, if_pos hj, one_mem_grid]
    · simp only [S, if_neg hj]
      exact approxMat_mem_grid (by simpa [S, if_neg hj] using (hS_unit_inv j).1)
  have hS_bd : ∀ j x y, |S j x y| ≤ BA + r := by
    intro j x y
    have h1 := hS_diff j x y
    have h2 := hA_le j x y
    have h3 := hinvk_le_r
    linarith [abs_sub_abs_le_abs_sub (S j x y) (A j x y)]
  let Q : Family m n := fun i => S i.succ * (S i.castSucc)⁻¹
  have hQ_eq : ∀ i, Z i = A i.succ * (A i.castSucc)⁻¹ := fun i => (prefixProd_ratio hZ.2 i).symm
  have hQ_bd : ∀ i x y, |Q i x y| ≤ BQ := fun i x y =>
    mul_entry_abs_le (by positivity) hM_nn (hS_bd i.succ) (hS_unit_inv i.castSucc).2 x y
  have hZ_bd : ∀ i x y, |Z i x y| ≤ BQ := by
    intro i x y
    rw [hQ_eq i]
    exact mul_entry_abs_le (by positivity) hM_nn
      (fun a b => (hA_le i.succ a b).trans (by linarith)) (hA_inv i.castSucc) x y
  have hQ_diff : ∀ i x y, |Q i x y - Z i x y| ≤ CQ / (k : ℝ) := by
    intro i x y
    rw [hQ_eq i]
    have hinv_diff : ∀ a b, |(S i.castSucc)⁻¹ a b - (A i.castSucc)⁻¹ a b| ≤
        (n : ℝ) ^ 2 * M ^ 2 * (1 / (k : ℝ)) :=
      inv_entry_sub_le (hAu i.castSucc) (hS_unit_inv i.castSucc).1 hM_nn (by positivity)
        (hA_inv i.castSucc) (hS_unit_inv i.castSucc).2 (hS_diff i.castSucc)
    have hmul := mul_entry_sub_le hBA_nn hM_nn (by positivity) (by positivity)
      (hA_le i.succ) (hS_unit_inv i.castSucc).2 (hS_diff i.succ) hinv_diff x y
    calc |(S i.succ * (S i.castSucc)⁻¹) x y - (A i.succ * (A i.castSucc)⁻¹) x y|
        ≤ (n : ℝ) * (1 / (k : ℝ)) * M + (n : ℝ) * BA * ((n : ℝ) ^ 2 * M ^ 2 * (1 / (k : ℝ))) := hmul
      _ = CQ / (k : ℝ) := by ring
  have hdp := output_le_grid X Y k S hS_grid hS0 hSlast
  have hloss_diff : loss X Y Q - loss X Y Z ≤ (∑ i : Fin (m + 1), Li i) * (CQ / (k : ℝ)) := by
    calc loss X Y Q - loss X Y Z
        = ∑ i : Fin (m + 1), (stage (X i) (Y i) (Q i) - stage (X i) (Y i) (Z i)) := by
            simp [loss, Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin (m + 1), Li i * (CQ / (k : ℝ)) :=
            Finset.sum_le_sum fun i _ =>
              hLi i (Z i) (Q i) (CQ / (k : ℝ)) (by positivity) (hZ_bd i) (hQ_bd i) (hQ_diff i)
      _ = (∑ i : Fin (m + 1), Li i) * (CQ / (k : ℝ)) := by
            rw [Finset.sum_mul]
  calc loss X Y (output X Y k).path - loss X Y Z
      ≤ loss X Y Q - loss X Y Z := by linarith
    _ ≤ (∑ i : Fin (m + 1), Li i) * (CQ / (k : ℝ)) := hloss_diff
    _ = ((∑ i : Fin (m + 1), Li i) * CQ) / (k : ℝ) := by ring
    _ ≤ C₁ / (k : ℝ) := by
        apply div_le_div_of_nonneg_right _ hk_rpos.le
        simp only [C₁]
        linarith

/-! ### Continuity, compactness, and global optimum -/

private lemma continuous_orderedProduct (m n : ℕ) : Continuous (@orderedProduct m n) := by
  have h : ∀ l : List (Fin (m + 1)), Continuous (fun Q : Family m n => (l.map Q).prod) := by
    intro l
    induction l with
    | nil => simpa using (continuous_const : Continuous (fun _ : Family m n => (1 : Mat n)))
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      fun_prop
  convert h (List.ofFn (fun i : Fin (m + 1) => i)).reverse using 1
  funext Q
  simp [orderedProduct, List.map_reverse, List.map_ofFn, Function.comp_def]

private lemma continuous_loss (X Y : Family m n) : Continuous (loss X Y) := by
  unfold loss stage
  fun_prop

private lemma compact_sublevel (X Y : Family m n) (hX : ∀ i, IsUnit (X i)) (c : ℝ) :
    IsCompact {Q : Family m n | feasible Q ∧ loss X Y Q ≤ c} := by
  let S : Set (Family m n) := {Q | feasible Q ∧ loss X Y Q ≤ c}
  have hclosed_feas : IsClosed {Q : Family m n | feasible Q} := by
    have heq : {Q : Family m n | feasible Q} = {Q | orderedProduct Q = 1} :=
      Set.ext fun _ => feasible_iff
    rw [heq]
    exact isClosed_eq (continuous_orderedProduct m n) continuous_const
  have hc : IsClosed S := hclosed_feas.inter (isClosed_le (continuous_loss X Y) continuous_const)
  let B : Set (Family m n) := {R | ∀ l i j, R l i j ∈ Set.Icc (-c - 1) (c + 1)}
  have hB : IsCompact B := isCompact_pi_infinite fun _ => isCompact_Icc.matrix
  let back : Family m n → Family m n := fun R l => (R l + Y l) * (X l)⁻¹
  have hback : Continuous back := by unfold back; fun_prop
  apply (hB.image hback).of_isClosed_subset hc
  intro Q hQ
  let R : Family m n := fun l => Q l * X l - Y l
  have hsq : ∀ l i j, (R l i j) ^ 2 ≤ c := by
    intro l i j
    apply le_trans _ hQ.2
    unfold loss stage
    calc (R l i j) ^ 2
        ≤ ∑ z : Fin n, (R l i z) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ y : Fin n, ∑ z : Fin n, (R l y z) ^ 2 :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ i)
      _ ≤ ∑ x : Fin (m + 1), ∑ y : Fin n, ∑ z : Fin n, (R x y z) ^ 2 :=
          Finset.single_le_sum
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ l)
  refine ⟨R, fun l i j => ?_, ?_⟩
  · constructor <;> nlinarith [hsq l i j, sq_nonneg (R l i j - 1 / 2), sq_nonneg (R l i j + 1 / 2)]
  · funext l
    dsimp [back, R]
    rw [sub_add_cancel,
      Matrix.mul_nonsing_inv_cancel_right _ _ ((X l).isUnit_iff_isUnit_det.mp (hX l))]

private lemma exists_optimum (X Y : Family m n) (hX : ∀ i, IsUnit (X i)) :
    ∃ Z : Family m n, feasible Z ∧ ∀ Q, feasible Q → loss X Y Z ≤ loss X Y Q := by
  let O : Family m n := fun _ => 1
  have hO : feasible O := feasible_iff.mpr (orderedProduct_one m n)
  let S : Set (Family m n) := {Q | feasible Q ∧ loss X Y Q ≤ loss X Y O}
  obtain ⟨Z, hZ, hmin⟩ := (compact_sublevel X Y hX (loss X Y O)).exists_isMinOn
    ⟨O, hO, le_rfl⟩ (continuous_loss X Y).continuousOn
  refine ⟨Z, hZ.1, fun Q hQ => ?_⟩
  by_cases h : loss X Y Q ≤ loss X Y O
  · exact hmin ⟨hQ, h⟩
  · exact hZ.2.trans (le_of_not_ge h)

end OMA.P_mo_355729_c2

theorem OMA.solution : type_of% @OMA.S_mo_355729_c2.main := by
  intro m n X Y hX _hY
  constructor
  · intro k
    refine ⟨?_, OMA.P_mo_355729_c2.output_feasible X Y k, OMA.P_mo_355729_c2.output_cost X Y k⟩
    exact (OMA.P_mo_355729_c2.dp_work_le k X Y).trans
      (Nat.mul_le_mul_left (m + 1) (Nat.pow_le_pow_left (OMA.P_mo_355729_c2.card_grid_le n k) 2))
  · obtain ⟨Z₀, hZ₀_feas, hZ₀_min⟩ := OMA.P_mo_355729_c2.exists_optimum X Y hX
    obtain ⟨K, C₁, hC₁_pos, hrateK⟩ := OMA.P_mo_355729_c2.exists_grid_rate X Y Z₀ hZ₀_feas
    let C : ℝ := C₁ + ∑ k ∈ Finset.range K,
      (k : ℝ) * (loss X Y (output X Y k).path - loss X Y Z₀)
    have hnonneg : ∀ k : ℕ, 0 ≤ loss X Y (output X Y k).path - loss X Y Z₀ := fun k =>
      sub_nonneg.mpr (hZ₀_min _ (OMA.P_mo_355729_c2.output_feasible X Y k))
    have hC_pos : 0 < C := by
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K,
          (k : ℝ) * (loss X Y (output X Y k).path - loss X Y Z₀) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg k) (hnonneg k)
      linarith
    have hrate : ∀ k : ℕ, 0 < k →
        0 ≤ loss X Y (output X Y k).path - loss X Y Z₀ ∧
        loss X Y (output X Y k).path - loss X Y Z₀ ≤ C / (k : ℝ) := by
      intro k hk
      refine ⟨hnonneg k, ?_⟩
      have hk_rpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      by_cases hle : K ≤ k
      · calc loss X Y (output X Y k).path - loss X Y Z₀
            ≤ C₁ / (k : ℝ) := hrateK k hle
          _ ≤ C / (k : ℝ) := by
              apply div_le_div_of_nonneg_right _ hk_rpos.le
              have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K,
                  (j : ℝ) * (loss X Y (output X Y j).path - loss X Y Z₀) :=
                Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg j) (hnonneg j)
              linarith
      · have hmem : k ∈ Finset.range K := Finset.mem_range.mpr (lt_of_not_ge hle)
        have hterm : (k : ℝ) * (loss X Y (output X Y k).path - loss X Y Z₀) ≤
            ∑ j ∈ Finset.range K,
              (j : ℝ) * (loss X Y (output X Y j).path - loss X Y Z₀) :=
          Finset.single_le_sum (fun j _ => mul_nonneg (Nat.cast_nonneg j) (hnonneg j)) hmem
        rw [le_div_iff₀ hk_rpos]
        linarith
    have htend : Filter.Tendsto (fun k => loss X Y (output X Y k).path)
        Filter.atTop (nhds (loss X Y Z₀)) := by
      have hsub : Filter.Tendsto (fun k => loss X Y (output X Y k).path - loss X Y Z₀)
          Filter.atTop (nhds 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_const_div_atTop_nhds_zero_nat C)
        · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
          exact (hrate k hk).1
        · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
          exact (hrate k hk).2
      simpa using hsub.add_const (loss X Y Z₀)
    have hcomp : IsCompact {Q : Family m n | feasible Q ∧ loss X Y Q ≤ loss X Y Z₀ + C} :=
      OMA.P_mo_355729_c2.compact_sublevel X Y hX (loss X Y Z₀ + C)
    have hseq_mem : ∀ k : ℕ, (output X Y (k + 1)).path ∈
        {Q : Family m n | feasible Q ∧ loss X Y Q ≤ loss X Y Z₀ + C} := by
      intro k
      refine ⟨OMA.P_mo_355729_c2.output_feasible X Y (k + 1), ?_⟩
      have hr := (hrate (k + 1) (Nat.succ_pos k)).2
      have hdiv : C / ((k + 1 : ℕ) : ℝ) ≤ C := by
        apply div_le_self hC_pos.le
        exact_mod_cast Nat.succ_pos k
      linarith
    let _ : FirstCountableTopology (Family m n) :=
      inferInstanceAs (FirstCountableTopology (Fin (m + 1) → Fin n → Fin n → ℝ))
    obtain ⟨Z, hZ_mem, ψ, hψ_mono, hψ_tend⟩ := hcomp.tendsto_subseq hseq_mem
    let φ : ℕ → ℕ := fun k => ψ k + 1
    have hφ_mono : StrictMono φ := fun a b hab => Nat.succ_lt_succ (hψ_mono hab)
    have hloss_eq : loss X Y Z = loss X Y Z₀ := by
      have h1 : Filter.Tendsto (fun k => loss X Y (output X Y (φ k)).path)
          Filter.atTop (nhds (loss X Y Z)) :=
        (OMA.P_mo_355729_c2.continuous_loss X Y).continuousAt.tendsto.comp hψ_tend
      have h2 : Filter.Tendsto (fun k => loss X Y (output X Y (φ k)).path)
          Filter.atTop (nhds (loss X Y Z₀)) :=
        htend.comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    refine ⟨Z, hZ_mem.1, fun Q hQ => by rw [hloss_eq]; exact hZ₀_min Q hQ,
      ⟨C, hC_pos, fun k hk => by rw [hloss_eq]; exact hrate k hk⟩,
      by rw [hloss_eq]; exact htend,
      φ, hφ_mono, hψ_tend⟩
