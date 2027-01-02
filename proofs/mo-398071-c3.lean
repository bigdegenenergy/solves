import OMAStatements.S_mo_398071_c3

/-!
Proof of `OMA.S_mo_398071_c3.main`: the Littlewood-Richardson rule for `U(n)` with arbitrary
integer highest weights via Gelfand-Tsetlin patterns, Bender-Knuth symmetry, and Stembridge's
sign-reversing involution. Reuses the Weyl-character definitions (`Lattice`, `Weight`, `Laurent`,
`shift`, `alternant`, `denom`) originating from `mo-398071-c2`.
-/

namespace OMA.P_mo_398071_c3

open OMA.S_mo_398071_c3
open scoped BigOperators
open Classical

section BasicGT

lemma gt_ext {n : ℕ} {hn : 0 < n} {μ : Weight n} {x y : GTPattern hn μ}
    (h : ∀ k i, x.entry k i = y.entry k i) : x = y := by
  cases x
  cases y
  congr
  funext k i
  exact h k i

lemma gt_entry_bounds_aux {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ) :
    ∀ d (k : Fin n), k.val + d = n - 1 → ∀ (i : Fin n), i.val ≤ k.val →
      μ.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ x.entry k i ∧
      x.entry k i ≤ μ.val ⟨0, hn⟩ := by
  intro d
  induction d with
  | zero =>
    intro k hk i _
    have hk' : k = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by omega)
    subst hk'
    rw [x.top i]
    exact ⟨μ.property (show i ≤ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ from by
      change i.val ≤ n - 1; omega),
      μ.property (show ⟨0, hn⟩ ≤ i from by change 0 ≤ i.val; omega)⟩
  | succ d ih =>
    intro k hk i hi
    have hk1 : k.val + 1 < n := by omega
    have h_int := x.interlace k hk1 i hi
    have h_up := ih ⟨k.val + 1, hk1⟩ (by dsimp; omega) i (by dsimp; omega)
    have h_dn := ih ⟨k.val + 1, hk1⟩ (by dsimp; omega) ⟨i.val + 1, by omega⟩ (by dsimp; omega)
    exact ⟨le_trans h_dn.1 h_int.2, le_trans h_int.1 h_up.2⟩

lemma gt_entry_bounds {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k i : Fin n) (hi : i.val ≤ k.val) :
    μ.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ x.entry k i ∧
    x.entry k i ≤ μ.val ⟨0, hn⟩ :=
  gt_entry_bounds_aux x (n - 1 - k.val) k (by omega) i hi

lemma gt_finite {n : ℕ} (hn : 0 < n) (μ : Weight n) : Finite (GTPattern hn μ) := by
  let lo : ℤ := min 0 (μ.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
  let hi : ℤ := max 0 (μ.val ⟨0, hn⟩)
  let f : GTPattern hn μ → (Fin n → Fin n → {z : ℤ // z ∈ Finset.Icc lo hi}) := fun x k i =>
    ⟨x.entry k i, by
      rw [Finset.mem_Icc]
      by_cases hik : i.val ≤ k.val
      · have hb := gt_entry_bounds x k i hik
        exact ⟨le_trans (min_le_right _ _) hb.1, le_trans hb.2 (le_max_right _ _)⟩
      · have hz := x.zero_above k i (by omega)
        rw [hz]
        exact ⟨min_le_left _ _, le_max_left _ _⟩⟩
  refine Finite.of_injective f ?_
  intro x y hxy
  apply gt_ext
  intro k i
  have h1 := congrFun (congrFun hxy k) i
  exact congrArg Subtype.val h1

lemma gt_rowSum_fin {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ) (k : Fin n) :
    (∑ i : Fin n, x.entry k i) = ∑ i : Fin (k.val + 1), x.entry k ⟨i.val, by omega⟩ := by
  have h1 : (∑ i : Fin n, x.entry k i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val + 1), x.entry k i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact x.zero_above k i (by omega)
  rw [h1]
  symm
  refine Finset.sum_bij (fun (i : Fin (k.val + 1)) _ => (⟨i.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact i.isLt
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

lemma gt_weight_sum {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ) :
    (∑ k : Fin n, gtWeight x k) = ∑ i : Fin n, μ.val i := by
  let R : ℕ → ℤ := fun m =>
    if hm : m < n then ∑ i : Fin n, x.entry ⟨m, hm⟩ i else 0
  have hstep : ∀ (m : ℕ) (hm : m < n),
      (∑ k : Fin (m + 1), gtWeight x ⟨k.val, by omega⟩) = R m := by
    intro m
    induction m with
    | zero =>
      intro h0
      rw [Fin.sum_univ_one]
      simp [gtWeight, R, h0]
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (by omega)
      have hcast : (∑ k : Fin (m + 1), gtWeight x ⟨(Fin.castSucc k).val, by omega⟩) = R m := hprev
      rw [hcast]
      simp only [Fin.val_last, gtWeight, R, hm, dif_pos, show m < n by omega]
      have hpos : 0 < m + 1 := by omega
      simp only [hpos, dif_pos, Nat.add_sub_cancel]
      ring
  have hlast := hstep (n - 1) (by omega)
  have hsum : (∑ k : Fin n, gtWeight x k) =
      ∑ k : Fin (n - 1 + 1), gtWeight x ⟨k.val, by omega⟩ := by
    refine Finset.sum_bij (fun (k : Fin n) _ => (⟨k.val, by omega⟩ : Fin (n - 1 + 1)))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  rw [hsum, hlast]
  simp only [R, show n - 1 < n by omega, dif_pos]
  exact Finset.sum_congr rfl (fun i _ => x.top i)

lemma gt_weight_nonneg {n : ℕ} {hn : 0 < n} {μ : Weight n} (hμ : ∀ i, 0 ≤ μ.val i)
    (x : GTPattern hn μ) (k : Fin n) : 0 ≤ gtWeight x k := by
  unfold gtWeight
  by_cases hk : 0 < k.val
  · simp only [hk, dif_pos]
    rw [gt_rowSum_fin x k, gt_rowSum_fin x ⟨k.val - 1, by omega⟩]
    have hsplit : (∑ i : Fin (k.val + 1), x.entry k ⟨i.val, by omega⟩) =
        (∑ i : Fin k.val, x.entry k ⟨i.val, by omega⟩) + x.entry k k := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have hprev : (∑ i : Fin (k.val - 1 + 1), x.entry ⟨k.val - 1, by omega⟩ ⟨i.val, by omega⟩) =
        ∑ i : Fin k.val, x.entry ⟨k.val - 1, by omega⟩ ⟨i.val, by omega⟩ := by
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hsplit, hprev, add_sub_right_comm, ← Finset.sum_sub_distrib]
    have h1 : 0 ≤ ∑ i : Fin k.val,
        (x.entry k ⟨i.val, by omega⟩ - x.entry ⟨k.val - 1, by omega⟩ ⟨i.val, by omega⟩) := by
      apply Finset.sum_nonneg
      intro i _
      have hint := x.interlace ⟨k.val - 1, by omega⟩ (by dsimp; omega) ⟨i.val, by omega⟩
        (by dsimp; omega)
      have hkeq : (⟨(⟨k.val - 1, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) = k :=
        Fin.ext (by dsimp; omega)
      rw [hkeq] at hint
      linarith [hint.1]
    have h2 : 0 ≤ x.entry k k :=
      le_trans (hμ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (gt_entry_bounds x k k le_rfl).1
    linarith
  · simp only [hk, dif_neg, not_false_eq_true, sub_zero]
    rw [gt_rowSum_fin x k]
    have h1 : (∑ i : Fin (k.val + 1), x.entry k ⟨i.val, by omega⟩) = x.entry k ⟨0, hn⟩ := by
      refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin (k.val + 1)) ?_
        (fun h => absurd (Finset.mem_univ _) h)
      intro b _ hb
      exfalso
      exact hb (Fin.ext (by omega))
    rw [h1]
    exact le_trans (hμ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      (gt_entry_bounds x k ⟨0, hn⟩ (by dsimp; omega)).1

lemma gt_weight_nonpos {n : ℕ} {hn : 0 < n} {μ : Weight n} (hμ : ∀ i, μ.val i ≤ 0)
    (x : GTPattern hn μ) (k : Fin n) : gtWeight x k ≤ 0 := by
  unfold gtWeight
  by_cases hk : 0 < k.val
  · simp only [hk, dif_pos]
    rw [gt_rowSum_fin x k, gt_rowSum_fin x ⟨k.val - 1, by omega⟩]
    have hsplit : (∑ i : Fin (k.val + 1), x.entry k ⟨i.val, by omega⟩) =
        x.entry k ⟨0, hn⟩ + ∑ i : Fin k.val, x.entry k ⟨i.val + 1, by omega⟩ := by
      rw [Fin.sum_univ_succ]
      rfl
    have hprev : (∑ i : Fin (k.val - 1 + 1), x.entry ⟨k.val - 1, by omega⟩ ⟨i.val, by omega⟩) =
        ∑ i : Fin k.val, x.entry ⟨k.val - 1, by omega⟩ ⟨i.val, by omega⟩ := by
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hsplit, hprev, add_sub_assoc, ← Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin k.val,
        (x.entry k ⟨i.val + 1, by omega⟩ - x.entry ⟨k.val - 1, by omega⟩ ⟨i.val, by omega⟩)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      have hint := x.interlace ⟨k.val - 1, by omega⟩ (by dsimp; omega) ⟨i.val, by omega⟩
        (by dsimp; omega)
      have hkeq : (⟨(⟨k.val - 1, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) = k :=
        Fin.ext (by dsimp; omega)
      rw [hkeq] at hint
      linarith [hint.2]
    have h2 : x.entry k ⟨0, hn⟩ ≤ 0 :=
      le_trans (gt_entry_bounds x k ⟨0, hn⟩ (by dsimp; omega)).2 (hμ ⟨0, hn⟩)
    linarith
  · simp only [hk, dif_neg, not_false_eq_true, sub_zero]
    rw [gt_rowSum_fin x k]
    have h1 : (∑ i : Fin (k.val + 1), x.entry k ⟨i.val, by omega⟩) = x.entry k ⟨0, hn⟩ := by
      refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin (k.val + 1)) ?_
        (fun h => absurd (Finset.mem_univ _) h)
      intro b _ hb
      exfalso
      exact hb (Fin.ext (by omega))
    rw [h1]
    exact le_trans (gt_entry_bounds x k ⟨0, hn⟩ (by dsimp; omega)).2 (hμ ⟨0, hn⟩)

end BasicGT

section RowUpdateAndBK

def bkU {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val) (r : Fin n) (hr : r.val < k.val) : ℤ :=
  if hr0 : 0 < r.val then
    min (x.entry k r) (x.entry ⟨k.val - 2, by omega⟩ ⟨r.val - 1, by omega⟩)
  else
    x.entry k ⟨0, hn⟩

def bkL {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val) (r : Fin n) (hr : r.val < k.val) : ℤ :=
  if hrl : r.val + 1 < k.val then
    max (x.entry k ⟨r.val + 1, by omega⟩) (x.entry ⟨k.val - 2, by omega⟩ r)
  else
    x.entry k k

lemma bk_bounds {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val) (r : Fin n) (hr : r.val < k.val) :
    bkL x k hk r hr ≤ x.entry ⟨k.val - 1, by omega⟩ r ∧
    x.entry ⟨k.val - 1, by omega⟩ r ≤ bkU x k hk r hr := by
  have hint1 := x.interlace ⟨k.val - 1, by omega⟩ (by dsimp; omega) r (by dsimp; omega)
  have hkeq : (⟨(⟨k.val - 1, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) = k :=
    Fin.ext (by dsimp; omega)
  rw [hkeq] at hint1
  constructor
  · unfold bkL
    by_cases hrl : r.val + 1 < k.val
    · simp only [hrl, dif_pos]
      apply max_le hint1.2
      have hint2 := x.interlace ⟨k.val - 2, by omega⟩ (by dsimp; omega) r (by dsimp; omega)
      have hk1eq : (⟨(⟨k.val - 2, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
          ⟨k.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk1eq] at hint2
      exact hint2.1
    · simp only [hrl, dif_neg, not_false_eq_true]
      have hrk : (⟨r.val + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      rw [hrk] at hint1
      exact hint1.2
  · unfold bkU
    by_cases hr0 : 0 < r.val
    · simp only [hr0, dif_pos]
      apply le_min hint1.1
      have hint2 := x.interlace ⟨k.val - 2, by omega⟩ (by dsimp; omega)
        ⟨r.val - 1, by omega⟩ (by dsimp; omega)
      have hk1eq : (⟨(⟨k.val - 2, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
          ⟨k.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hreq : (⟨(⟨r.val - 1, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) = r :=
        Fin.ext (by dsimp; omega)
      rw [hk1eq, hreq] at hint2
      exact hint2.2
    · simp only [hr0, dif_neg, not_false_eq_true]
      have hr0' : r = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
      subst hr0'
      exact hint1.1

lemma bk_pair_sum {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val) (r : Fin n) (hrl : r.val + 1 < k.val) :
    bkL x k hk r (by omega) + bkU x k hk ⟨r.val + 1, by omega⟩ (by dsimp; omega) =
      x.entry k ⟨r.val + 1, by omega⟩ + x.entry ⟨k.val - 2, by omega⟩ r := by
  unfold bkL bkU
  have hrpos : 0 < (⟨r.val + 1, by omega⟩ : Fin n).val := by dsimp; omega
  simp only [hrl, dif_pos, hrpos]
  have hsub : (⟨(⟨r.val + 1, by omega⟩ : Fin n).val - 1, by dsimp; omega⟩ : Fin n) = r :=
    Fin.ext (by simp)
  rw [hsub, max_add_min]

def updateRow {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val)
    (f : (r : Fin n) → r.val < k.val → ℤ)
    (hf : ∀ r hr, bkL x k hk r hr ≤ f r hr ∧ f r hr ≤ bkU x k hk r hr) :
    GTPattern hn μ where
  entry j i :=
    if hj : j.val = k.val - 1 then
      if hi : i.val < k.val then f i hi else 0
    else x.entry j i
  top i := by
    have hne : n - 1 ≠ k.val - 1 := by omega
    simp only [hne, dif_neg, not_false_eq_true]
    exact x.top i
  interlace j hj i hi := by
    by_cases h1 : j.val = k.val - 1
    · have hik : i.val < k.val := by omega
      have hj1_ne : j.val + 1 ≠ k.val - 1 := by omega
      have hjk : (⟨j.val + 1, hj⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      dsimp only
      rw [dif_pos h1, dif_pos hik, dif_neg hj1_ne, dif_neg hj1_ne, hjk]
      have hfb := hf i hik
      constructor
      · refine le_trans hfb.2 ?_
        unfold bkU
        by_cases hi0 : 0 < i.val
        · simp only [hi0, dif_pos]
          exact min_le_left _ _
        · simp only [hi0, dif_neg, not_false_eq_true]
          have hi0' : i = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
          rw [hi0']
      · refine le_trans ?_ hfb.1
        unfold bkL
        by_cases hil : i.val + 1 < k.val
        · simp only [hil, dif_pos]
          exact le_max_left _ _
        · simp only [hil, dif_neg, not_false_eq_true]
          have hik' : (⟨i.val + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
          rw [hik']
    · by_cases h2 : j.val + 1 = k.val - 1
      · have hj2 : j = ⟨k.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hik : i.val < k.val := by omega
        have hi1k : i.val + 1 < k.val := by omega
        simp only [h1, h2, hik, hi1k, dif_neg, dif_pos, not_false_eq_true]
        have hfb1 := hf i hik
        have hfb2 := hf ⟨i.val + 1, by omega⟩ hi1k
        constructor
        · refine le_trans ?_ hfb1.1
          unfold bkL
          simp only [hi1k, dif_pos, hj2]
          exact le_max_right _ _
        · refine le_trans hfb2.2 ?_
          unfold bkU
          have hpos : 0 < (⟨i.val + 1, by omega⟩ : Fin n).val := by dsimp; omega
          simp only [hpos, dif_pos, hj2]
          have hisub : (⟨(⟨i.val + 1, by omega⟩ : Fin n).val - 1, by dsimp; omega⟩ : Fin n) = i :=
            Fin.ext (by simp)
          rw [hisub]
          exact min_le_right _ _
      · simp only [h1, h2, dif_neg, not_false_eq_true]
        exact x.interlace j hj i hi
  zero_above j i hji := by
    by_cases h1 : j.val = k.val - 1
    · have hik : ¬ i.val < k.val := by omega
      simp only [h1, hik, dif_pos, dif_neg, not_false_eq_true]
    · simp only [h1, dif_neg, not_false_eq_true]
      exact x.zero_above j i hji

lemma updateRow_rowSum {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val)
    (f : (r : Fin n) → r.val < k.val → ℤ)
    (hf : ∀ r hr, bkL x k hk r hr ≤ f r hr ∧ f r hr ≤ bkU x k hk r hr) (j : Fin n) :
    (∑ i : Fin n, (updateRow x k hk f hf).entry j i) =
      if j.val = k.val - 1 then
        ∑ r : Fin k.val, f ⟨r.val, by omega⟩ r.isLt
      else
        ∑ i : Fin n, x.entry j i := by
  by_cases hj : j.val = k.val - 1
  · simp only [hj, if_pos]
    rw [gt_rowSum_fin (updateRow x k hk f hf) j]
    refine Finset.sum_bij (fun (i : Fin (j.val + 1)) _ => (⟨i.val, by omega⟩ : Fin k.val))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_univ _, rfl⟩) ?_
    intro i _
    simp only [updateRow, hj, dif_pos, show i.val < k.val by omega]
  · simp only [hj, if_neg, not_false_eq_true]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [updateRow, hj, dif_neg, not_false_eq_true]

lemma updateRow_gtWeight {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val)
    (f : (r : Fin n) → r.val < k.val → ℤ)
    (hf : ∀ r hr, bkL x k hk r hr ≤ f r hr ∧ f r hr ≤ bkU x k hk r hr) (j : Fin n) :
    gtWeight (updateRow x k hk f hf) j =
      if j.val = k.val - 1 then
        (∑ r : Fin k.val, f ⟨r.val, by omega⟩ r.isLt) -
          if h1 : 1 < k.val then ∑ i : Fin n, x.entry ⟨k.val - 2, by omega⟩ i else 0
      else if j = k then
        (∑ i : Fin n, x.entry k i) - ∑ r : Fin k.val, f ⟨r.val, by omega⟩ r.isLt
      else
        gtWeight x j := by
  unfold gtWeight
  rw [updateRow_rowSum x k hk f hf j]
  by_cases hj1 : j.val = k.val - 1
  · by_cases h1 : 1 < k.val
    · have hjpos : 0 < j.val := by omega
      have hprev := updateRow_rowSum x k hk f hf ⟨j.val - 1, by omega⟩
      have hne : (⟨j.val - 1, by omega⟩ : Fin n).val ≠ k.val - 1 := by dsimp; omega
      simp only [hne, if_neg, not_false_eq_true] at hprev
      have hjeq : (⟨j.val - 1, by omega⟩ : Fin n) = ⟨k.val - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [hjpos, dif_pos]
      rw [hprev, hjeq]
      simp only [hj1, h1, if_pos, dif_pos]
    · have hj0 : ¬ 0 < j.val := by omega
      simp only [hj0, dif_neg, not_false_eq_true]
      simp only [hj1, h1, if_pos, dif_neg, not_false_eq_true]
  · simp only [hj1, if_neg, not_false_eq_true]
    by_cases hjk : j = k
    · subst j
      simp only [if_pos, hk, dif_pos]
      rw [updateRow_rowSum x k hk f hf ⟨k.val - 1, by omega⟩]
      simp
    · simp only [hjk, if_neg, not_false_eq_true]
      by_cases hjpos : 0 < j.val
      · simp only [hjpos, dif_pos]
        have hprev := updateRow_rowSum x k hk f hf ⟨j.val - 1, by omega⟩
        have hne : (⟨j.val - 1, by omega⟩ : Fin n).val ≠ k.val - 1 := by
          dsimp
          intro heq
          apply hjk
          exact Fin.ext (by omega)
        simp only [hne, if_neg, not_false_eq_true] at hprev
        rw [hprev]
      · simp only [hjpos, dif_neg, not_false_eq_true]

lemma bk_total_sum_range {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val) (m : ℕ) (hm : m < k.val) :
    (∑ r : Fin (k.val - m),
      (bkU x k hk ⟨m + r.val, by omega⟩ (by dsimp; omega) +
       bkL x k hk ⟨m + r.val, by omega⟩ (by dsimp; omega))) =
      bkU x k hk ⟨m, by omega⟩ (by dsimp; omega) +
      (∑ j : Fin (k.val - m), x.entry k ⟨m + 1 + j.val, by omega⟩) +
      if h1 : 1 < k.val then
        ∑ j : Fin (k.val - 1 - m), x.entry ⟨k.val - 2, by omega⟩ ⟨m + j.val, by omega⟩
      else 0 := by
  suffices ∀ (t : ℕ) (ht : 1 ≤ t) (m : ℕ) (hmt : m + t = k.val),
      (∑ r : Fin t,
        (bkU x k hk ⟨m + r.val, by omega⟩ (by dsimp; omega) +
         bkL x k hk ⟨m + r.val, by omega⟩ (by dsimp; omega))) =
        bkU x k hk ⟨m, by omega⟩ (by dsimp; omega) +
        (∑ j : Fin t, x.entry k ⟨m + 1 + j.val, by omega⟩) +
        if h1 : 1 < k.val then
          ∑ j : Fin (t - 1), x.entry ⟨k.val - 2, by omega⟩ ⟨m + j.val, by omega⟩
        else 0 by
    have h := this (k.val - m) (by omega) m (by omega)
    rw [h]
    congr 1
    by_cases h1 : 1 < k.val
    · simp only [h1, dif_pos]
      refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    · simp [h1]
  intro t
  induction t with
  | zero => intro h0; omega
  | succ t ih =>
    intro _ m hmt
    cases t with
    | zero =>
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      have hfin0 : (⟨m + (0 : Fin 1).val, by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
        Fin.ext (by simp)
      have hfin1 : (⟨m + 1 + (0 : Fin 1).val, by omega⟩ : Fin n) = k :=
        Fin.ext (by dsimp; omega)
      have hbkL : bkL x k hk ⟨m, by omega⟩ (by dsimp; omega) = x.entry k k := by
        unfold bkL
        have hnot : ¬ (⟨m, by omega⟩ : Fin n).val + 1 < k.val := by dsimp; omega
        simp [hnot]
      simp only [hfin0, hfin1]
      rw [hbkL]
      split_ifs with h1
      · have hzero : (∑ j : Fin (0 + 1 - 1),
            x.entry ⟨k.val - 2, by omega⟩ ⟨m + j.val, by omega⟩) = 0 := by
          apply Finset.sum_eq_zero; intro j _; have := j.isLt; omega
        rw [hzero, add_zero]
      · rw [add_zero]
    | succ t =>
      rw [Fin.sum_univ_succ]
      have hih := ih (by omega) (m + 1) (by omega)
      have hshift_lhs :
          (∑ r : Fin (t + 1),
            (bkU x k hk ⟨m + (Fin.succ r).val, by omega⟩ (by dsimp; omega) +
             bkL x k hk ⟨m + (Fin.succ r).val, by omega⟩ (by dsimp; omega))) =
          ∑ r : Fin (t + 1),
            (bkU x k hk ⟨m + 1 + r.val, by omega⟩ (by dsimp; omega) +
             bkL x k hk ⟨m + 1 + r.val, by omega⟩ (by dsimp; omega)) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have hfin : (⟨m + (Fin.succ r).val, by omega⟩ : Fin n) = ⟨m + 1 + r.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [hfin]
      rw [hshift_lhs, hih]
      have h1 : 1 < k.val := by omega
      have hfin0 : (⟨m + (0 : Fin (t + 2)).val, by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
        Fin.ext (by simp)
      simp only [h1, dif_pos, hfin0]
      have hpair := bk_pair_sum x k hk ⟨m, by omega⟩ (by dsimp; omega)
      have hsum1 : (∑ j : Fin (t + 2), x.entry k ⟨m + 1 + j.val, by omega⟩) =
          x.entry k ⟨m + 1, by omega⟩ +
          ∑ j : Fin (t + 1), x.entry k ⟨m + 1 + 1 + j.val, by omega⟩ := by
        rw [Fin.sum_univ_succ]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        congr 1; exact Fin.ext (by dsimp; omega)
      have hsum2 : (∑ j : Fin (t + 1), x.entry ⟨k.val - 2, by omega⟩ ⟨m + j.val, by omega⟩) =
          x.entry ⟨k.val - 2, by omega⟩ ⟨m, by omega⟩ +
          ∑ j : Fin t, x.entry ⟨k.val - 2, by omega⟩ ⟨m + 1 + j.val, by omega⟩ := by
        rw [Fin.sum_univ_succ]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        congr 1; exact Fin.ext (by dsimp; omega)
      have hsum2_lhs : (∑ j : Fin (t + 2 - 1), x.entry ⟨k.val - 2, by omega⟩ ⟨m + j.val, by omega⟩) =
          ∑ j : Fin (t + 1), x.entry ⟨k.val - 2, by omega⟩ ⟨m + j.val, by omega⟩ := rfl
      have hsum2_rhs : (∑ j : Fin (t + 1 - 1), x.entry ⟨k.val - 2, by omega⟩ ⟨m + 1 + j.val, by omega⟩) =
          ∑ j : Fin t, x.entry ⟨k.val - 2, by omega⟩ ⟨m + 1 + j.val, by omega⟩ := rfl
      rw [hsum2_lhs, hsum2_rhs, hsum1, hsum2]
      linarith

def bkSwap {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val) : GTPattern hn μ :=
  updateRow x k hk
    (fun r hr => bkU x k hk r hr + bkL x k hk r hr - x.entry ⟨k.val - 1, by omega⟩ r)
    (fun r hr => by
      have hb := bk_bounds x k hk r hr
      exact ⟨by linarith, by linarith⟩)

lemma bkU_updateRow {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val)
    (f : (r : Fin n) → r.val < k.val → ℤ)
    (hf : ∀ r hr, bkL x k hk r hr ≤ f r hr ∧ f r hr ≤ bkU x k hk r hr)
    (r : Fin n) (hr : r.val < k.val) :
    bkU (updateRow x k hk f hf) k hk r hr = bkU x k hk r hr := by
  unfold bkU
  have h1 : k.val ≠ k.val - 1 := by omega
  split_ifs with hr0
  · have h2 : k.val - 2 ≠ k.val - 1 := by omega
    simp only [updateRow, h1, h2, dif_neg, not_false_eq_true]
  · simp only [updateRow, h1, dif_neg, not_false_eq_true]

lemma bkL_updateRow {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val)
    (f : (r : Fin n) → r.val < k.val → ℤ)
    (hf : ∀ r hr, bkL x k hk r hr ≤ f r hr ∧ f r hr ≤ bkU x k hk r hr)
    (r : Fin n) (hr : r.val < k.val) :
    bkL (updateRow x k hk f hf) k hk r hr = bkL x k hk r hr := by
  unfold bkL
  have h1 : k.val ≠ k.val - 1 := by omega
  split_ifs with hrl
  · have h2 : k.val - 2 ≠ k.val - 1 := by omega
    simp only [updateRow, h1, h2, dif_neg, not_false_eq_true]
  · simp only [updateRow, h1, dif_neg, not_false_eq_true]

lemma bkSwap_invol {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val) : bkSwap (bkSwap x k hk) k hk = x := by
  apply gt_ext
  intro j i
  by_cases hj : j.val = k.val - 1
  · by_cases hi : i.val < k.val
    · change (if hj' : j.val = k.val - 1 then
        if hi' : i.val < k.val then
          bkU (bkSwap x k hk) k hk i hi' + bkL (bkSwap x k hk) k hk i hi' -
            (bkSwap x k hk).entry ⟨k.val - 1, by omega⟩ i
        else 0
      else (bkSwap x k hk).entry j i) = x.entry j i
      rw [dif_pos hj, dif_pos hi]
      have hU : bkU (bkSwap x k hk) k hk i hi = bkU x k hk i hi := bkU_updateRow x k hk _ _ i hi
      have hL : bkL (bkSwap x k hk) k hk i hi = bkL x k hk i hi := bkL_updateRow x k hk _ _ i hi
      have hjeq : (⟨k.val - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      have hent : (bkSwap x k hk).entry ⟨k.val - 1, by omega⟩ i =
          bkU x k hk i hi + bkL x k hk i hi - x.entry ⟨k.val - 1, by omega⟩ i := by
        simp only [bkSwap, updateRow, dif_pos, hi]
      rw [hU, hL, hent, hjeq]
      ring
    · simp only [bkSwap, updateRow, hj, hi, dif_pos, dif_neg, not_false_eq_true]
      symm
      exact x.zero_above j i (by omega)
  · simp only [bkSwap, updateRow, hj, dif_neg, not_false_eq_true]

lemma bkSwap_gtWeight {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val) :
    gtWeight (bkSwap x k hk) = gtWeight x ∘ Equiv.swap ⟨k.val - 1, by omega⟩ k := by
  have hsum : (∑ r : Fin k.val,
      (bkU x k hk ⟨r.val, by omega⟩ r.isLt + bkL x k hk ⟨r.val, by omega⟩ r.isLt)) =
      (∑ i : Fin n, x.entry k i) +
      if h1 : 1 < k.val then ∑ i : Fin n, x.entry ⟨k.val - 2, by omega⟩ i else 0 := by
    have h0 := bk_total_sum_range x k hk 0 hk
    simp only [Nat.sub_zero, zero_add] at h0
    have hlhs : (∑ r : Fin k.val,
        (bkU x k hk ⟨r.val, by omega⟩ r.isLt + bkL x k hk ⟨r.val, by omega⟩ r.isLt)) =
        ∑ r : Fin k.val,
        (bkU x k hk ⟨r.val, by omega⟩ (by dsimp; omega) +
         bkL x k hk ⟨r.val, by omega⟩ (by dsimp; omega)) := rfl
    rw [hlhs, h0]
    have hU0 : bkU x k hk ⟨0, by omega⟩ (by dsimp; omega) = x.entry k ⟨0, hn⟩ := by
      unfold bkU; simp
    rw [hU0]
    have hrowk : (∑ i : Fin n, x.entry k i) =
        x.entry k ⟨0, hn⟩ + ∑ j : Fin k.val, x.entry k ⟨1 + j.val, by omega⟩ := by
      rw [gt_rowSum_fin x k, Fin.sum_univ_succ]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      congr 1
      exact Fin.ext (by dsimp; omega)
    rw [hrowk]
    by_cases h1 : 1 < k.val
    · simp only [h1, dif_pos]
      rw [gt_rowSum_fin x ⟨k.val - 2, by omega⟩]
      congr 1
      refine Finset.sum_bij (fun (j : Fin (k.val - 1)) _ => (⟨j.val, by dsimp; omega⟩ : Fin ((⟨k.val - 2, by omega⟩ : Fin n).val + 1)))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by have := j.isLt; dsimp at this; omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    · simp [h1]
  have hrow_old : (∑ r : Fin k.val, x.entry ⟨k.val - 1, by omega⟩ ⟨r.val, by omega⟩) =
      ∑ i : Fin n, x.entry ⟨k.val - 1, by omega⟩ i := by
    rw [gt_rowSum_fin x ⟨k.val - 1, by omega⟩]
    refine Finset.sum_bij (fun (r : Fin k.val) _ => (⟨r.val, by dsimp; omega⟩ : Fin ((⟨k.val - 1, by omega⟩ : Fin n).val + 1)))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by have := j.isLt; dsimp at this; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  funext j
  unfold bkSwap
  rw [updateRow_gtWeight]
  simp only [Finset.sum_sub_distrib, hsum, hrow_old, Function.comp_apply]
  by_cases hj1 : j.val = k.val - 1
  · have hjeq : j = ⟨k.val - 1, by omega⟩ := Fin.ext hj1
    rw [hjeq, Equiv.swap_apply_left]
    simp only [if_pos]
    unfold gtWeight
    simp only [hk, dif_pos]
    ring
  · by_cases hjk : j = k
    · rw [hjk, Equiv.swap_apply_right]
      simp only [show k.val ≠ k.val - 1 by omega, if_neg, not_false_eq_true, if_pos]
      unfold gtWeight
      by_cases h1 : 1 < k.val
      · have hk1pos : 0 < (⟨k.val - 1, by omega⟩ : Fin n).val := by dsimp; omega
        simp only [h1, hk1pos, dif_pos]
        have hkeq : (⟨(⟨k.val - 1, by omega⟩ : Fin n).val - 1, by dsimp; omega⟩ : Fin n) =
            ⟨k.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hkeq]
        ring
      · have hk1pos : ¬ 0 < (⟨k.val - 1, by omega⟩ : Fin n).val := by dsimp; omega
        simp only [h1, hk1pos, dif_neg, not_false_eq_true]
        ring
    · have hne1 : j ≠ ⟨k.val - 1, by omega⟩ := fun h => hj1 (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hjk]
      simp only [hj1, hjk, if_neg, not_false_eq_true]

noncomputable def sGT {n : ℕ} (hn : 0 < n) (μ : Weight n) : Laurent n :=
  ∑ᶠ x : GTPattern hn μ, AddMonoidAlgebra.single (gtWeight x) (1 : ℤ)

lemma sGT_eq_sum {n : ℕ} (hn : 0 < n) (μ : Weight n) [Fintype (GTPattern hn μ)] :
    sGT hn μ = ∑ x : GTPattern hn μ, AddMonoidAlgebra.single (gtWeight x) (1 : ℤ) := by
  unfold sGT
  exact finsum_eq_sum_of_fintype _

lemma sGT_symm_adj {n : ℕ} (hn : 0 < n) (μ : Weight n) (k : Fin n) (hk : 0 < k.val)
    (v : Lattice n) :
    (sGT hn μ).coeff (v ∘ Equiv.swap ⟨k.val - 1, by omega⟩ k) = (sGT hn μ).coeff v := by
  have : Finite (GTPattern hn μ) := gt_finite hn μ
  let : Fintype (GTPattern hn μ) := Fintype.ofFinite _
  rw [sGT_eq_sum]
  let e : GTPattern hn μ ≃ GTPattern hn μ :=
    ⟨fun x => bkSwap x k hk, fun x => bkSwap x k hk,
     fun x => bkSwap_invol x k hk, fun x => bkSwap_invol x k hk⟩
  have hsum : (∑ x : GTPattern hn μ, AddMonoidAlgebra.single (gtWeight x) (1 : ℤ)) =
      ∑ x : GTPattern hn μ, AddMonoidAlgebra.single (gtWeight (e x)) (1 : ℤ) := by
    symm
    exact Equiv.sum_comp e (fun x => AddMonoidAlgebra.single (gtWeight x) (1 : ℤ))
  conv_lhs => rw [hsum]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.finset_sum_apply, Finsupp.single_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hw : gtWeight (e x) = gtWeight x ∘ Equiv.swap ⟨k.val - 1, by omega⟩ k :=
    bkSwap_gtWeight x k hk
  rw [hw]
  have hiff : gtWeight x ∘ Equiv.swap ⟨k.val - 1, by omega⟩ k =
      v ∘ Equiv.swap ⟨k.val - 1, by omega⟩ k ↔ gtWeight x = v := by
    constructor
    · intro h
      funext i
      have := congrFun h (Equiv.swap ⟨k.val - 1, by omega⟩ k i)
      simpa using this
    · intro h; rw [h]
  simp [hiff]

lemma sGT_symm_swap {n : ℕ} (hn : 0 < n) (μ : Weight n) (a b : Fin n) (v : Lattice n) :
    (sGT hn μ).coeff (v ∘ Equiv.swap a b) = (sGT hn μ).coeff v := by
  suffices ∀ d (a b : Fin n), a.val + d = b.val → ∀ v : Lattice n,
      (sGT hn μ).coeff (v ∘ Equiv.swap a b) = (sGT hn μ).coeff v by
    rcases le_total a.val b.val with hab | hba
    · exact this (b.val - a.val) a b (by omega) v
    · rw [Equiv.swap_comm]
      exact this (a.val - b.val) b a (by omega) v
  intro d
  induction d with
  | zero =>
    intro a b hab v
    have h : a = b := Fin.ext (by omega)
    subst h
    simp
  | succ d ih =>
    intro a b hab v
    cases d with
    | zero =>
      have hb : 0 < b.val := by omega
      have ha : a = ⟨b.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ha]
      exact sGT_symm_adj hn μ b hb v
    | succ d =>
      let c : Fin n := ⟨b.val - 1, by omega⟩
      have hb : 0 < b.val := by omega
      have hac : a ≠ c := fun h => by
        have hv := congrArg Fin.val h; dsimp [c] at hv; omega
      have hab' : a ≠ b := fun h => by
        have hv := congrArg Fin.val h; omega
      have hbc : c ≠ b := fun h => by
        have hv := congrArg Fin.val h; dsimp [c] at hv; omega
      have hconj : Equiv.swap a b = Equiv.swap c b * Equiv.swap a c * Equiv.swap c b := by
        ext i
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hic : i = c <;>
          simp [hia, hib, hic, hac, hac.symm, hab', hab'.symm, hbc, hbc.symm]
      have hcomp : v ∘ Equiv.swap a b =
          ((v ∘ Equiv.swap c b) ∘ Equiv.swap a c) ∘ Equiv.swap c b := by
        funext i
        simp only [Function.comp_apply, hconj, Equiv.Perm.mul_apply]
      rw [hcomp]
      rw [sGT_symm_adj hn μ b hb]
      rw [ih a c (by dsimp [c]; omega)]
      rw [sGT_symm_adj hn μ b hb]

lemma sGT_symm {n : ℕ} (hn : 0 < n) (μ : Weight n) (σ : Equiv.Perm (Fin n)) (v : Lattice n) :
    (sGT hn μ).coeff (v ∘ σ) = (sGT hn μ).coeff v := by
  induction σ using Equiv.Perm.swap_induction_on generalizing v with
  | one => simp
  | swap_mul f x y _ ih =>
    have hcomp : v ∘ (Equiv.swap x y * f) = (v ∘ Equiv.swap x y) ∘ f := by
      funext i; simp [Equiv.Perm.mul_apply]
    rw [hcomp, ih, sGT_symm_swap]

end RowUpdateAndBK

section AlternantAlgebra

lemma single_neg_eq {n : ℕ} (m : Lattice n) (r : ℤ) :
    AddMonoidAlgebra.single m (-r) = -(AddMonoidAlgebra.single m r) := by
  apply AddMonoidAlgebra.ext
  rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_neg m r

lemma alternant_swap {n : ℕ} (b : Lattice n) (i j : Fin n) (hij : i ≠ j) :
    alternant (b ∘ Equiv.swap i j) = -alternant b := by
  unfold alternant
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulLeft (Equiv.swap i j)
  rw [← Equiv.sum_comp e]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hcomp : (b ∘ Equiv.swap i j) ∘ (Equiv.swap i j * σ) = b ∘ σ := by
    funext x
    simp [Equiv.Perm.mul_apply]
  have hsgn : (Equiv.Perm.sign (Equiv.swap i j * σ) : ℤ) = -(Equiv.Perm.sign σ : ℤ) := by
    rw [map_mul, Equiv.Perm.sign_swap hij]
    simp
  change AddMonoidAlgebra.single ((b ∘ Equiv.swap i j) ∘ (Equiv.swap i j * σ))
      (Equiv.Perm.sign (Equiv.swap i j * σ) : ℤ) = _
  rw [hcomp, hsgn, single_neg_eq]

lemma alternant_mul_symm {n : ℕ} {α : Type*} [Fintype α] (b : Lattice n) (w : α → Lattice n)
    (hsym : ∀ σ : Equiv.Perm (Fin n), ∀ v : Lattice n,
      (∑ x : α, AddMonoidAlgebra.single (w x) (1 : ℤ)).coeff (v ∘ σ) =
      (∑ x : α, AddMonoidAlgebra.single (w x) (1 : ℤ)).coeff v) :
    alternant b * (∑ x : α, AddMonoidAlgebra.single (w x) (1 : ℤ)) =
      ∑ x : α, alternant (b + w x) := by
  unfold alternant
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.mul_sum]
  apply AddMonoidAlgebra.ext
  ext u
  simp only [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_single, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have h1 : (∑ x : α, if b ∘ σ + w x = u then (Equiv.Perm.sign σ : ℤ) else 0) =
      (Equiv.Perm.sign σ : ℤ) *
        (∑ x : α, AddMonoidAlgebra.single (w x) (1 : ℤ)).coeff (u - b ∘ σ) := by
    simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hiff : b ∘ σ + w x = u ↔ w x = u - b ∘ σ := by
      constructor <;> intro h <;> funext i <;> have := congrFun h i <;> dsimp at * <;> omega
    by_cases h : w x = u - b ∘ σ
    · simp [hiff.mpr h, h]
    · simp [mt hiff.mp h, h]
  have h2 : (∑ x : α, if (b + w x) ∘ σ = u then (Equiv.Perm.sign σ : ℤ) else 0) =
      (Equiv.Perm.sign σ : ℤ) *
        (∑ x : α, AddMonoidAlgebra.single (w x) (1 : ℤ)).coeff ((u - b ∘ σ) ∘ σ.symm) := by
    simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
      Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hiff : (b + w x) ∘ σ = u ↔ w x = (u - b ∘ σ) ∘ σ.symm := by
      constructor
      · intro h; funext i
        have := congrFun h (σ.symm i)
        simp only [Function.comp_apply, Pi.add_apply, Equiv.apply_symm_apply] at this
        simp only [Function.comp_apply, Pi.sub_apply, Equiv.apply_symm_apply]
        omega
      · intro h; funext i
        have := congrFun h (σ i)
        simp only [Function.comp_apply, Pi.sub_apply, Equiv.symm_apply_apply] at this
        simp only [Function.comp_apply, Pi.add_apply]
        omega
    by_cases h : w x = (u - b ∘ σ) ∘ σ.symm
    · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
    · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
  rw [h1, h2, hsym σ.symm (u - b ∘ σ)]

lemma shift_strictAnti {n : ℕ} (a : Weight n) : StrictAnti (shift a) := by
  intro i j hij
  unfold shift
  have ha : a.val j ≤ a.val i := a.property (le_of_lt hij)
  have hj : (i.val : ℤ) < (j.val : ℤ) := Int.ofNat_lt.mpr hij
  linarith

lemma strictAnti_comp_perm_eq {n : ℕ} {f g : Lattice n}
    (hf : StrictAnti f) (hg : StrictAnti g) (σ : Equiv.Perm (Fin n))
    (h : f ∘ σ = g) : σ = 1 := by
  have hmono : StrictMono σ := by
    intro i j hij
    have hlt : f (σ j) < f (σ i) := by
      have := hg hij
      rw [← h] at this
      exact this
    by_contra hle
    push_neg at hle
    rcases lt_or_eq_of_le hle with hlt' | heq
    · linarith [hf hlt']
    · rw [heq] at hlt
      exact lt_irrefl _ hlt
  ext i
  have hall : ∀ k : ℕ, (hk : k < n) → (σ ⟨k, hk⟩).val = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hge : k ≤ (σ ⟨k, hk⟩).val := by
        by_contra hlt
        push_neg at hlt
        have hlt_n : (σ ⟨k, hk⟩).val < n := (σ ⟨k, hk⟩).isLt
        have hfix := ih (σ ⟨k, hk⟩).val hlt hlt_n
        have hinj : σ ⟨(σ ⟨k, hk⟩).val, hlt_n⟩ = σ ⟨k, hk⟩ := Fin.ext hfix
        have heq := σ.injective hinj
        have := congrArg Fin.val heq
        dsimp at this
        omega
      by_contra hne
      have hgt : k < (σ ⟨k, hk⟩).val := by omega
      obtain ⟨j, hj⟩ := σ.surjective ⟨k, hk⟩
      by_cases hjk : j.val < k
      · have hfix := ih j.val hjk j.isLt
        have : (σ j).val = j.val := hfix
        rw [hj] at this
        dsimp at this
        omega
      · have hle : (⟨k, hk⟩ : Fin n) ≤ j := by
          change k ≤ j.val; omega
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · rw [hj] at hgt; dsimp at hgt; omega
        · have hlt2 := hmono hlt'
          rw [hj] at hlt2
          have : (σ ⟨k, hk⟩).val < k := hlt2
          omega
  exact hall i.val i.isLt

lemma alternant_shift_coeff {n : ℕ} (a v : Weight n) :
    (alternant (shift a)).coeff (shift v) = if a = v then 1 else 0 := by
  unfold alternant
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.finset_sum_apply, Finsupp.single_apply]
  by_cases hav : a = v
  · subst hav
    rw [if_pos rfl]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp
    · intro σ _ hne
      rw [if_neg]
      intro h
      exact hne (strictAnti_comp_perm_eq (shift_strictAnti a) (shift_strictAnti a) σ h)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hav]
    apply Finset.sum_eq_zero
    intro σ _
    rw [if_neg]
    intro h
    have h1 := strictAnti_comp_perm_eq (shift_strictAnti a) (shift_strictAnti v) σ h
    subst h1
    apply hav
    apply Subtype.ext
    funext i
    have hi := congrFun h i
    simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, shift] at hi
    omega

lemma lex_add_lt_add {n : ℕ} {u v a b : Lattice n}
    (h1 : toLex u < toLex v) (h2 : toLex a ≤ toLex b) :
    toLex (u + a) < toLex (v + b) := by
  rcases h1 with ⟨i, hi_eq, hi_lt⟩
  change ∀ j < i, u j = v j at hi_eq
  change u i < v i at hi_lt
  rcases eq_or_lt_of_le h2 with hab | ⟨j, hj_eq, hj_lt⟩
  · have hab' : a = b := toLex.injective hab
    subst hab'
    refine ⟨i, fun r hr => ?_, ?_⟩
    · change u r + a r = v r + a r; rw [hi_eq r hr]
    · change u i + a i < v i + a i; linarith
  · change ∀ r < j, a r = b r at hj_eq
    change a j < b j at hj_lt
    rcases lt_trichotomy i j with hij | rfl | hji
    · refine ⟨i, fun r hr => ?_, ?_⟩
      · change u r + a r = v r + b r; rw [hi_eq r hr, hj_eq r (lt_trans hr hij)]
      · change u i + a i < v i + b i; rw [hj_eq i hij]; linarith
    · refine ⟨i, fun r hr => ?_, ?_⟩
      · change u r + a r = v r + b r; rw [hi_eq r hr, hj_eq r hr]
      · change u i + a i < v i + b i; linarith
    · refine ⟨j, fun r hr => ?_, ?_⟩
      · change u r + a r = v r + b r; rw [hi_eq r (lt_trans hr hji), hj_eq r hr]
      · change u j + a j < v j + b j; rw [hi_eq j hji]; linarith

lemma denom_perm_lex_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
    toLex ((fun i : Fin n => -(i.val : ℤ)) ∘ σ) < toLex (fun i : Fin n => -(i.val : ℤ)) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i => σ i ≠ i)
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hσ
    apply Equiv.ext
    intro i
    by_contra hne
    have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [h] at this
    exact Finset.notMem_empty i this
  let i₀ := S.min' hSne
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hSne
  have hi₀_ne : σ i₀ ≠ i₀ := (Finset.mem_filter.mp hi₀_mem).2
  have hlt_fix : ∀ j : Fin n, j < i₀ → σ j = j := by
    intro j hj
    by_contra hne
    have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hle : i₀ ≤ j := Finset.min'_le S j this
    exact not_lt_of_ge hle hj
  have hi₀_lt : i₀ < σ i₀ := by
    rcases lt_trichotomy (σ i₀) i₀ with hlt | heq | hgt
    · have hfix := hlt_fix (σ i₀) hlt
      exact absurd (σ.injective hfix) hi₀_ne
    · exact absurd heq hi₀_ne
    · exact hgt
  refine ⟨i₀, fun j hj => ?_, ?_⟩
  · change -((σ j).val : ℤ) = -(j.val : ℤ)
    rw [hlt_fix j hj]
  · change -((σ i₀).val : ℤ) < -(i₀.val : ℤ)
    have : (i₀.val : ℤ) < ((σ i₀).val : ℤ) := Int.ofNat_lt.mpr hi₀_lt
    linarith

lemma denom_mul_eq_zero {n : ℕ} (f : Laurent n) (hf : denom n * f = 0) : f = 0 := by
  by_contra hne
  have hcoeff_ne : f.coeff ≠ 0 := by
    intro h0
    apply hne
    apply AddMonoidAlgebra.ext
    rw [h0, AddMonoidAlgebra.coeff_zero]
  have hsupp : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hcoeff_ne
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image f.coeff.support toLex hsupp
  let δ : Lattice n := fun i => -(i.val : ℤ)
  have h0 : (denom n * f).coeff (δ + m) = 0 := by rw [hf, AddMonoidAlgebra.coeff_zero]; rfl
  have hexp : denom n * f =
      ∑ σ : Equiv.Perm (Fin n), ∑ u ∈ f.coeff.support,
        AddMonoidAlgebra.single (δ ∘ σ + u) ((Equiv.Perm.sign σ : ℤ) * f.coeff u) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
    unfold denom alternant
    rw [Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [AddMonoidAlgebra.single_mul_single]
  rw [hexp] at h0
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.finset_sum_apply, Finsupp.single_apply] at h0
  have hval : (∑ σ : Equiv.Perm (Fin n), ∑ u ∈ f.coeff.support,
      if δ ∘ σ + u = δ + m then (Equiv.Perm.sign σ : ℤ) * f.coeff u else 0) = f.coeff m := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · rw [Finset.sum_eq_single m]
      · simp
      · intro u _ hum
        rw [if_neg]
        intro h
        apply hum
        funext i
        have hi := congrFun h i
        simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, Pi.add_apply] at hi
        omega
      · intro hm_not; exact absurd hm_mem hm_not
    · intro σ _ hσ
      apply Finset.sum_eq_zero
      intro u hu
      rw [if_neg]
      intro h
      have hlt : toLex (δ ∘ σ + u) < toLex (δ + m) :=
        lex_add_lt_add (denom_perm_lex_lt σ hσ) (hm_max u hu)
      rw [h] at hlt
      exact lt_irrefl _ hlt
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hval] at h0
  exact Finsupp.mem_support_iff.mp hm_mem h0

end AlternantAlgebra

section StembridgeInvolution

def slack {n : ℕ} {hn : 0 < n} {μ : Weight n} (lam : Weight n) (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val) (i : Fin n) (hi : i.val < k.val) : ℤ :=
  (lam.val ⟨k.val - 1, by omega⟩ +
    if h1 : 1 < k.val then
      partialDiff x ⟨k.val - 1, by omega⟩ (by dsimp; omega) i.val (by dsimp; omega)
    else 0) -
  (lam.val k + partialDiff x k hk (i.val + 1) (by omega))

lemma isDominant_iff_slack {n : ℕ} {hn : 0 < n} {μ : Weight n} (lam : Weight n)
    (x : GTPattern hn μ) :
    IsDominant lam x ↔ ∀ k hk i hi, 0 ≤ slack lam x k hk i hi := by
  unfold IsDominant slack
  constructor <;> intro h k hk i hi <;> have := h k hk i hi <;> linarith

lemma partialDiff_succ {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val) (m : ℕ) (hm : m + 1 ≤ k.val) :
    partialDiff x k hk (m + 1) hm =
      partialDiff x k hk m (by omega) +
      (x.entry k ⟨m, by omega⟩ - x.entry ⟨k.val - 1, by omega⟩ ⟨m, by omega⟩) := by
  unfold partialDiff
  rw [Fin.sum_univ_castSucc]
  rfl

lemma slack_step {n : ℕ} {hn : 0 < n} {μ : Weight n} (lam : Weight n) (x : GTPattern hn μ)
    (k : Fin n) (hk : 0 < k.val) (i : Fin n) (hi0 : 0 < i.val) (hi : i.val < k.val) :
    slack lam x k hk i hi =
      slack lam x k hk ⟨i.val - 1, by omega⟩ (by dsimp; omega) +
      (x.entry ⟨k.val - 1, by omega⟩ ⟨i.val - 1, by omega⟩ -
       x.entry ⟨k.val - 2, by omega⟩ ⟨i.val - 1, by omega⟩) -
      (x.entry k i - x.entry ⟨k.val - 1, by omega⟩ i) := by
  have h1 : 1 < k.val := by omega
  unfold slack
  simp only [h1, dif_pos]
  have hpd1 : partialDiff x ⟨k.val - 1, by omega⟩ (by dsimp; omega) i.val (by dsimp; omega) =
      partialDiff x ⟨k.val - 1, by omega⟩ (by dsimp; omega) (i.val - 1) (by dsimp; omega) +
      (x.entry ⟨k.val - 1, by omega⟩ ⟨i.val - 1, by omega⟩ -
       x.entry ⟨k.val - 2, by omega⟩ ⟨i.val - 1, by omega⟩) := by
    have h := partialDiff_succ x ⟨k.val - 1, by omega⟩ (by dsimp; omega) (i.val - 1) (by dsimp; omega)
    have hsub : (⟨(⟨k.val - 1, by omega⟩ : Fin n).val - 1, by dsimp; omega⟩ : Fin n) =
        ⟨k.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hsub] at h
    rw [← h]
    congr 1
    omega
  have hpd2 : partialDiff x k hk (i.val + 1) (by omega) =
      partialDiff x k hk i.val (by omega) +
      (x.entry k i - x.entry ⟨k.val - 1, by omega⟩ i) :=
    partialDiff_succ x k hk i.val (by omega)
  have hpd2' : partialDiff x k hk ((⟨i.val - 1, by omega⟩ : Fin n).val + 1) (by dsimp; omega) =
      partialDiff x k hk i.val (by omega) := by
    congr 1
    dsimp; omega
  rw [hpd1, hpd2, hpd2']
  ring

def pairKey (n : ℕ) (i k : Fin n) : ℕ := i.val * n + (n - 1 - k.val)

lemma pairKey_lt_iff {n : ℕ} (i₁ k₁ i₂ k₂ : Fin n) :
    pairKey n i₁ k₁ < pairKey n i₂ k₂ ↔
      i₁.val < i₂.val ∨ (i₁.val = i₂.val ∧ k₂.val < k₁.val) := by
  unfold pairKey
  have h1 := i₁.isLt; have h2 := k₁.isLt; have h3 := i₂.isLt; have h4 := k₂.isLt
  constructor
  · intro h
    by_cases hi : i₁.val < i₂.val
    · exact Or.inl hi
    · by_cases hieq : i₁.val = i₂.val
      · refine Or.inr ⟨hieq, ?_⟩
        rw [hieq] at h
        omega
      · have hle1 : i₂.val + 1 ≤ i₁.val := by omega
        have hmul : (i₂.val + 1) * n ≤ i₁.val * n := Nat.mul_le_mul_right n hle1
        have hsub1 : n - 1 - k₁.val < n := by omega
        have hsub2 : n - 1 - k₂.val < n := by omega
        nlinarith
  · intro h
    rcases h with hi | ⟨hieq, hk⟩
    · have hle1 : i₁.val + 1 ≤ i₂.val := by omega
      have hmul : (i₁.val + 1) * n ≤ i₂.val * n := Nat.mul_le_mul_right n hle1
      have hsub1 : n - 1 - k₁.val < n := by omega
      have hsub2 : n - 1 - k₂.val < n := by omega
      nlinarith
    · rw [hieq]; omega

lemma pairKey_inj {n : ℕ} {i₁ k₁ i₂ k₂ : Fin n}
    (h : pairKey n i₁ k₁ = pairKey n i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ := by
  have hlt1 : ¬ pairKey n i₁ k₁ < pairKey n i₂ k₂ := by omega
  have hlt2 : ¬ pairKey n i₂ k₂ < pairKey n i₁ k₁ := by omega
  rw [pairKey_lt_iff] at hlt1 hlt2
  constructor
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)

lemma exists_min_violation {n : ℕ} {hn : 0 < n} {μ : Weight n} (lam : Weight n)
    (x : GTPattern hn μ) (hnd : ¬ IsDominant lam x) :
    ∃ p : Fin n × Fin n,
      ∃ (hk : 0 < p.2.val) (hi : p.1.val < p.2.val),
        slack lam x p.2 hk p.1 hi < 0 ∧
        ∀ (k : Fin n) (hk' : 0 < k.val) (i : Fin n) (hi' : i.val < k.val),
          pairKey n i k < pairKey n p.1 p.2 → 0 ≤ slack lam x k hk' i hi' := by
  let V : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p =>
      ∃ (hk : 0 < p.2.val) (hi : p.1.val < p.2.val), slack lam x p.2 hk p.1 hi < 0)
  have hVne : V.Nonempty := by
    rw [isDominant_iff_slack] at hnd
    push_neg at hnd
    obtain ⟨k, hk, i, hi, hs⟩ := hnd
    exact ⟨(i, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hi, hs⟩⟩
  obtain ⟨p, hp_mem, hp_min⟩ := Finset.exists_min_image V (fun q => pairKey n q.1 q.2) hVne
  obtain ⟨hk, hi, hs⟩ := (Finset.mem_filter.mp hp_mem).2
  refine ⟨p, hk, hi, hs, ?_⟩
  intro k hk' i hi' hlt
  by_contra hneg
  push_neg at hneg
  have hmem : (i, k) ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk', hi', hneg⟩
  have hle := hp_min (i, k) hmem
  dsimp at hle
  omega

def stemStep {n : ℕ} {hn : 0 < n} {μ : Weight n} (lam : Weight n) (x : GTPattern hn μ)
    (k₀ : Fin n) (hk₀ : 0 < k₀.val) (i₀ : Fin n) (hi₀ : i₀.val < k₀.val)
    (hslack : slack lam x k₀ hk₀ i₀ hi₀ < 0)
    (hprev : ∀ hi0 : 0 < i₀.val, 0 ≤ slack lam x k₀ hk₀ ⟨i₀.val - 1, by omega⟩ (by dsimp; omega)) :
    GTPattern hn μ :=
  updateRow x k₀ hk₀
    (fun r hr =>
      if r.val < i₀.val then x.entry ⟨k₀.val - 1, by omega⟩ r
      else if r.val = i₀.val then bkL x k₀ hk₀ i₀ hi₀ - slack lam x k₀ hk₀ i₀ hi₀ - 1
      else bkU x k₀ hk₀ r hr + bkL x k₀ hk₀ r hr - x.entry ⟨k₀.val - 1, by omega⟩ r)
    (fun r hr => by
      have hbr := bk_bounds x k₀ hk₀ r hr
      split_ifs with hlt heq
      · exact hbr
      · have hreq : r = i₀ := Fin.ext heq
        subst hreq
        have hbi := bk_bounds x k₀ hk₀ r hr
        constructor
        · linarith
        · by_cases hi0 : 0 < r.val
          · have hpr := hprev hi0
            have hst := slack_step lam x k₀ hk₀ r hi0 hr
            have hint1 := x.interlace ⟨k₀.val - 2, by omega⟩ (by dsimp; omega)
              ⟨r.val - 1, by omega⟩ (by dsimp; omega)
            have hk1eq : (⟨(⟨k₀.val - 2, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
                ⟨k₀.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hk1eq] at hint1
            have hint2 := x.interlace ⟨k₀.val - 1, by omega⟩ (by dsimp; omega)
              ⟨r.val - 1, by omega⟩ (by dsimp; omega)
            have hkeq : (⟨(⟨k₀.val - 1, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) = k₀ :=
              Fin.ext (by dsimp; omega)
            have hreq' : (⟨(⟨r.val - 1, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) = r :=
              Fin.ext (by dsimp; omega)
            rw [hkeq, hreq'] at hint2
            unfold bkU
            simp only [hi0, dif_pos]
            apply le_min <;> linarith [hint1.1, hint2.2, hbi.1]
          · have hr0 : r = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
            subst hr0
            have hlam : lam.val k₀ ≤ lam.val ⟨k₀.val - 1, by omega⟩ :=
              lam.property (by change k₀.val - 1 ≤ k₀.val; omega)
            have hsl : slack lam x k₀ hk₀ ⟨0, hn⟩ hr =
                lam.val ⟨k₀.val - 1, by omega⟩ -
                (lam.val k₀ + (x.entry k₀ ⟨0, hn⟩ - x.entry ⟨k₀.val - 1, by omega⟩ ⟨0, hn⟩)) := by
              unfold slack partialDiff
              simp only [Nat.zero_add, Fin.sum_univ_one, Fin.val_zero]
              split_ifs
              · simp
              · simp
            unfold bkU
            simp only [hi0, dif_neg, not_false_eq_true]
            linarith [hbi.1]
      · exact ⟨by linarith, by linarith⟩)

lemma stemStep_slack_at {n : ℕ} {hn : 0 < n} {μ : Weight n} (lam : Weight n) (x : GTPattern hn μ)
    (k₀ : Fin n) (hk₀ : 0 < k₀.val) (i₀ : Fin n) (hi₀ : i₀.val < k₀.val)
    (hslack : slack lam x k₀ hk₀ i₀ hi₀ < 0)
    (hprev : ∀ hi0 : 0 < i₀.val, 0 ≤ slack lam x k₀ hk₀ ⟨i₀.val - 1, by omega⟩ (by dsimp; omega)) :
    slack lam (stemStep lam x k₀ hk₀ i₀ hi₀ hslack hprev) k₀ hk₀ i₀ hi₀ =
      bkL x k₀ hk₀ i₀ hi₀ - x.entry ⟨k₀.val - 1, by omega⟩ i₀ - 1 := by
  let x' := stemStep lam x k₀ hk₀ i₀ hi₀ hslack hprev
  have hent_k₀ : ∀ r : Fin n, x'.entry k₀ r = x.entry k₀ r := by
    intro r
    simp only [x', stemStep, updateRow, show k₀.val ≠ k₀.val - 1 by omega, dif_neg, not_false_eq_true]
  have hent_k2 : ∀ (h1 : 1 < k₀.val) (r : Fin n),
      x'.entry ⟨k₀.val - 2, by omega⟩ r = x.entry ⟨k₀.val - 2, by omega⟩ r := by
    intro h1 r
    simp only [x', stemStep, updateRow, show (⟨k₀.val - 2, by omega⟩ : Fin n).val ≠ k₀.val - 1 by
      dsimp; omega, dif_neg, not_false_eq_true]
  have hent_lt : ∀ (r : Fin n), r.val < i₀.val →
      x'.entry ⟨k₀.val - 1, by omega⟩ r = x.entry ⟨k₀.val - 1, by omega⟩ r := by
    intro r hr
    simp only [x', stemStep, updateRow, dif_pos, show r.val < k₀.val by omega, hr, if_pos]
  have hent_eq : x'.entry ⟨k₀.val - 1, by omega⟩ i₀ =
      bkL x k₀ hk₀ i₀ hi₀ - slack lam x k₀ hk₀ i₀ hi₀ - 1 := by
    simp only [x', stemStep, updateRow, dif_pos, hi₀, lt_irrefl, if_neg, not_false_eq_true, if_pos]
  have hpd_prev : ∀ h1 : 1 < k₀.val,
      partialDiff x' ⟨k₀.val - 1, by omega⟩ (by dsimp; omega) i₀.val (by dsimp; omega) =
      partialDiff x ⟨k₀.val - 1, by omega⟩ (by dsimp; omega) i₀.val (by dsimp; omega) := by
    intro h1
    unfold partialDiff
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hsub : (⟨(⟨k₀.val - 1, by omega⟩ : Fin n).val - 1, by dsimp; omega⟩ : Fin n) =
        ⟨k₀.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hsub, hent_lt ⟨r.val, by omega⟩ r.isLt, hent_k2 h1 ⟨r.val, by omega⟩]
  have hpd_k₀ : partialDiff x' k₀ hk₀ (i₀.val + 1) (by omega) =
      partialDiff x k₀ hk₀ (i₀.val + 1) (by omega) +
      (x.entry ⟨k₀.val - 1, by omega⟩ i₀ - x'.entry ⟨k₀.val - 1, by omega⟩ i₀) := by
    rw [partialDiff_succ x' k₀ hk₀ i₀.val (by omega), partialDiff_succ x k₀ hk₀ i₀.val (by omega)]
    have hpref : partialDiff x' k₀ hk₀ i₀.val (by omega) =
        partialDiff x k₀ hk₀ i₀.val (by omega) := by
      unfold partialDiff
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [hent_k₀, hent_lt ⟨r.val, by omega⟩ r.isLt]
    rw [hpref, hent_k₀]
    ring
  change slack lam x' k₀ hk₀ i₀ hi₀ = _
  unfold slack
  rw [hpd_k₀, hent_eq]
  split_ifs with h1
  · rw [hpd_prev h1]
    unfold slack
    simp only [h1, dif_pos]
    ring
  · unfold slack
    simp only [h1, dif_neg, not_false_eq_true]
    ring

lemma stemStep_slack_earlier {n : ℕ} {hn : 0 < n} {μ : Weight n} (lam : Weight n)
    (x : GTPattern hn μ)
    (k₀ : Fin n) (hk₀ : 0 < k₀.val) (i₀ : Fin n) (hi₀ : i₀.val < k₀.val)
    (hslack : slack lam x k₀ hk₀ i₀ hi₀ < 0)
    (hprev : ∀ hi0 : 0 < i₀.val, 0 ≤ slack lam x k₀ hk₀ ⟨i₀.val - 1, by omega⟩ (by dsimp; omega))
    (k : Fin n) (hk : 0 < k.val) (i : Fin n) (hi : i.val < k.val)
    (hlt : pairKey n i k < pairKey n i₀ k₀) :
    slack lam (stemStep lam x k₀ hk₀ i₀ hi₀ hslack hprev) k hk i hi =
      slack lam x k hk i hi := by
  let x' := stemStep lam x k₀ hk₀ i₀ hi₀ hslack hprev
  have hent : ∀ (j r : Fin n), (j.val ≠ k₀.val - 1 ∨ r.val < i₀.val) →
      x'.entry j r = x.entry j r := by
    intro j r h
    by_cases hj : j.val = k₀.val - 1
    · rcases h with hne | hr
      · exact absurd hj hne
      · simp only [x', stemStep, updateRow, hj, dif_pos, show r.val < k₀.val by omega, hr, if_pos]
        congr 1; exact Fin.ext (by dsimp; omega)
    · simp only [x', stemStep, updateRow, hj, dif_neg, not_false_eq_true]
  rw [pairKey_lt_iff] at hlt
  change slack lam x' k hk i hi = slack lam x k hk i hi
  unfold slack
  have h1_eq : partialDiff x' k hk (i.val + 1) (by omega) =
      partialDiff x k hk (i.val + 1) (by omega) := by
    unfold partialDiff
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rcases hlt with hilt | ⟨hieq, hklt⟩
    · rw [hent k ⟨r.val, by omega⟩ (Or.inr (by dsimp; omega)),
          hent ⟨k.val - 1, by omega⟩ ⟨r.val, by omega⟩ (Or.inr (by dsimp; omega))]
    · rw [hent k ⟨r.val, by omega⟩ (Or.inl (by omega)),
          hent ⟨k.val - 1, by omega⟩ ⟨r.val, by omega⟩ (Or.inl (by dsimp; omega))]
  rw [h1_eq]
  split_ifs with h1
  · have h2_eq : partialDiff x' ⟨k.val - 1, by omega⟩ (by dsimp; omega) i.val (by dsimp; omega) =
        partialDiff x ⟨k.val - 1, by omega⟩ (by dsimp; omega) i.val (by dsimp; omega) := by
      unfold partialDiff
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rcases hlt with hilt | ⟨hieq, hklt⟩
      · rw [hent ⟨k.val - 1, by omega⟩ ⟨r.val, by omega⟩ (Or.inr (by dsimp; omega)),
            hent ⟨(⟨k.val - 1, by omega⟩ : Fin n).val - 1, by dsimp; omega⟩
              ⟨r.val, by omega⟩ (Or.inr (by dsimp; omega))]
      · rw [hent ⟨k.val - 1, by omega⟩ ⟨r.val, by omega⟩ (Or.inl (by dsimp; omega)),
            hent ⟨(⟨k.val - 1, by omega⟩ : Fin n).val - 1, by dsimp; omega⟩
              ⟨r.val, by omega⟩ (Or.inr (by have := r.isLt; dsimp; omega))]
    rw [h2_eq]
  · rfl

lemma stemStep_shifted_weight {n : ℕ} {hn : 0 < n} {μ : Weight n} (lam : Weight n)
    (x : GTPattern hn μ)
    (k₀ : Fin n) (hk₀ : 0 < k₀.val) (i₀ : Fin n) (hi₀ : i₀.val < k₀.val)
    (hslack : slack lam x k₀ hk₀ i₀ hi₀ < 0)
    (hprev : ∀ hi0 : 0 < i₀.val, 0 ≤ slack lam x k₀ hk₀ ⟨i₀.val - 1, by omega⟩ (by dsimp; omega)) :
    (fun j : Fin n => lam.val j + gtWeight (stemStep lam x k₀ hk₀ i₀ hi₀ hslack hprev) j - (j.val : ℤ)) =
      (fun j : Fin n => lam.val j + gtWeight x j - (j.val : ℤ)) ∘
        Equiv.swap ⟨k₀.val - 1, by omega⟩ k₀ := by
  let f : (r : Fin n) → r.val < k₀.val → ℤ := fun r hr =>
    if r.val < i₀.val then x.entry ⟨k₀.val - 1, by omega⟩ r
    else if r.val = i₀.val then bkL x k₀ hk₀ i₀ hi₀ - slack lam x k₀ hk₀ i₀ hi₀ - 1
    else bkU x k₀ hk₀ r hr + bkL x k₀ hk₀ r hr - x.entry ⟨k₀.val - 1, by omega⟩ r
  let M : ℤ := ∑ r : Fin k₀.val, x.entry ⟨k₀.val - 1, by omega⟩ ⟨r.val, by omega⟩
  let M' : ℤ := ∑ r : Fin k₀.val, f ⟨r.val, by omega⟩ r.isLt
  have hM_row : M = ∑ i : Fin n, x.entry ⟨k₀.val - 1, by omega⟩ i := by
    rw [gt_rowSum_fin x ⟨k₀.val - 1, by omega⟩]
    refine Finset.sum_bij (fun (r : Fin k₀.val) _ => (⟨r.val, by dsimp; omega⟩ : Fin ((⟨k₀.val - 1, by omega⟩ : Fin n).val + 1)))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by have := j.isLt; dsimp at this; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hsplit : M' + M =
      2 * (∑ r : Fin i₀.val, x.entry ⟨k₀.val - 1, by omega⟩ ⟨r.val, by omega⟩) +
      x.entry ⟨k₀.val - 1, by omega⟩ i₀ +
      (bkL x k₀ hk₀ i₀ hi₀ - slack lam x k₀ hk₀ i₀ hi₀ - 1) +
      ∑ r : Fin (k₀.val - (i₀.val + 1)),
        (bkU x k₀ hk₀ ⟨i₀.val + 1 + r.val, by omega⟩ (by dsimp; omega) +
         bkL x k₀ hk₀ ⟨i₀.val + 1 + r.val, by omega⟩ (by dsimp; omega)) := by
    have hsum_add : M' + M = ∑ r : Fin k₀.val,
        (f ⟨r.val, by omega⟩ r.isLt + x.entry ⟨k₀.val - 1, by omega⟩ ⟨r.val, by omega⟩) := by
      dsimp only [M', M]
      rw [← Finset.sum_add_distrib]
    rw [hsum_add]
    let g : Fin k₀.val → ℤ := fun r =>
      f ⟨r.val, by omega⟩ r.isLt + x.entry ⟨k₀.val - 1, by omega⟩ ⟨r.val, by omega⟩
    have hsplit3 : (∑ r : Fin k₀.val, g r) =
        (∑ r : Fin i₀.val, g ⟨r.val, by omega⟩) +
        g ⟨i₀.val, hi₀⟩ +
        ∑ r : Fin (k₀.val - (i₀.val + 1)), g ⟨i₀.val + 1 + r.val, by omega⟩ := by
      have h1 : (∑ r : Fin k₀.val, g r) =
          (∑ r ∈ Finset.univ.filter (fun r : Fin k₀.val => r.val < i₀.val), g r) +
          (∑ r ∈ Finset.univ.filter (fun r : Fin k₀.val => r.val = i₀.val), g r) +
          (∑ r ∈ Finset.univ.filter (fun r : Fin k₀.val => i₀.val < r.val), g r) := by
        have hdisj1 : Disjoint
            (Finset.univ.filter (fun r : Fin k₀.val => r.val < i₀.val))
            (Finset.univ.filter (fun r : Fin k₀.val => r.val = i₀.val)) := by
          rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
        have hdisj2 : Disjoint
            (Finset.univ.filter (fun r : Fin k₀.val => r.val < i₀.val) ∪
             Finset.univ.filter (fun r : Fin k₀.val => r.val = i₀.val))
            (Finset.univ.filter (fun r : Fin k₀.val => i₀.val < r.val)) := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
          omega
        rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2]
        congr 1
        ext r
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        omega
      rw [h1]
      congr 1
      · congr 1
        · refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro r _; exact ⟨⟨r.val, by omega⟩, by simp [r.isLt], rfl⟩
          · intro r _; rfl
        · rw [Finset.sum_eq_single ⟨i₀.val, hi₀⟩]
          · intro b hb hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            exact absurd (Fin.ext hb) hne
          · intro h; exfalso; exact h (by simp)
      · refine Finset.sum_bij (fun r hr => ⟨r.val - (i₀.val + 1), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ hr₁ r₂ hr₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
        · intro r _
          refine ⟨⟨i₀.val + 1 + r.val, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          congr 1; exact Fin.ext (by dsimp; omega)
    rw [hsplit3]
    have hA : (∑ r : Fin i₀.val, g ⟨r.val, by omega⟩) =
        2 * (∑ r : Fin i₀.val, x.entry ⟨k₀.val - 1, by omega⟩ ⟨r.val, by omega⟩) := by
      rw [two_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      simp only [g, f, r.isLt, if_pos]
    have hB : g ⟨i₀.val, hi₀⟩ =
        x.entry ⟨k₀.val - 1, by omega⟩ i₀ +
        (bkL x k₀ hk₀ i₀ hi₀ - slack lam x k₀ hk₀ i₀ hi₀ - 1) := by
      simp only [g, f, lt_irrefl, if_neg, not_false_eq_true, if_pos]
      ring
    have hC : (∑ r : Fin (k₀.val - (i₀.val + 1)), g ⟨i₀.val + 1 + r.val, by omega⟩) =
        ∑ r : Fin (k₀.val - (i₀.val + 1)),
          (bkU x k₀ hk₀ ⟨i₀.val + 1 + r.val, by omega⟩ (by dsimp; omega) +
           bkL x k₀ hk₀ ⟨i₀.val + 1 + r.val, by omega⟩ (by dsimp; omega)) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have h1 : ¬ i₀.val + 1 + r.val < i₀.val := by omega
      have h2 : i₀.val + 1 + r.val ≠ i₀.val := by omega
      simp only [g, f, h1, h2, if_neg, not_false_eq_true]
      ring
    rw [hA, hB, hC]
    ring
  have hMsum : M' + M =
      (∑ i : Fin n, x.entry k₀ i) +
      (if h1 : 1 < k₀.val then ∑ i : Fin n, x.entry ⟨k₀.val - 2, by omega⟩ i else 0) +
      lam.val k₀ - lam.val ⟨k₀.val - 1, by omega⟩ - 1 := by
    rw [hsplit]
    have hrowk_split : (∑ i : Fin n, x.entry k₀ i) =
        (∑ r : Fin (i₀.val + 1), x.entry k₀ ⟨r.val, by omega⟩) +
        ∑ j : Fin (k₀.val - i₀.val), x.entry k₀ ⟨i₀.val + 1 + j.val, by omega⟩ := by
      rw [gt_rowSum_fin x k₀]
      have h1 : (∑ i : Fin (k₀.val + 1), x.entry k₀ ⟨i.val, by omega⟩) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin (k₀.val + 1) => i.val < i₀.val + 1),
            x.entry k₀ ⟨i.val, by omega⟩) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (k₀.val + 1) => ¬ i.val < i₀.val + 1),
            x.entry k₀ ⟨i.val, by omega⟩) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      rw [h1]
      congr 1
      · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩)
          (fun _ _ => rfl)
      · refine Finset.sum_bij (fun i hi => ⟨i.val - (i₀.val + 1), by
            have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h => by
            have h1' := (Finset.mem_filter.mp hi₁).2; have h2' := (Finset.mem_filter.mp hi₂).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun j _ => ⟨⟨i₀.val + 1 + j.val, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩)
          (fun i hi => by
            have h1' := (Finset.mem_filter.mp hi).2
            congr 1; exact Fin.ext (by dsimp; omega))
    have hpd_k : partialDiff x k₀ hk₀ (i₀.val + 1) (by omega) =
        (∑ r : Fin (i₀.val + 1), x.entry k₀ ⟨r.val, by omega⟩) -
        ((∑ r : Fin i₀.val, x.entry ⟨k₀.val - 1, by omega⟩ ⟨r.val, by omega⟩) +
         x.entry ⟨k₀.val - 1, by omega⟩ i₀) := by
      unfold partialDiff
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Fin.sum_univ_castSucc]
      rfl
    by_cases hil : i₀.val + 1 < k₀.val
    · have h1 : 1 < k₀.val := by omega
      have htail := bk_total_sum_range x k₀ hk₀ (i₀.val + 1) hil
      rw [htail]
      simp only [h1, dif_pos]
      have hpair := bk_pair_sum x k₀ hk₀ i₀ hil
      have htail_k : (∑ j : Fin (k₀.val - i₀.val), x.entry k₀ ⟨i₀.val + 1 + j.val, by omega⟩) =
          x.entry k₀ ⟨i₀.val + 1, by omega⟩ +
          ∑ j : Fin (k₀.val - (i₀.val + 1)), x.entry k₀ ⟨i₀.val + 1 + 1 + j.val, by omega⟩ := by
        have hre : (∑ j : Fin (k₀.val - i₀.val), x.entry k₀ ⟨i₀.val + 1 + j.val, by omega⟩) =
            ∑ j : Fin ((k₀.val - (i₀.val + 1)) + 1), x.entry k₀ ⟨i₀.val + 1 + j.val, by omega⟩ := by
          refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
        rw [hre, Fin.sum_univ_succ]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        congr 1; exact Fin.ext (by dsimp; omega)
      have hrowk2_split : (∑ i : Fin n, x.entry ⟨k₀.val - 2, by omega⟩ i) =
          (∑ r : Fin i₀.val, x.entry ⟨k₀.val - 2, by omega⟩ ⟨r.val, by omega⟩) +
          x.entry ⟨k₀.val - 2, by omega⟩ i₀ +
          ∑ j : Fin (k₀.val - 1 - (i₀.val + 1)),
            x.entry ⟨k₀.val - 2, by omega⟩ ⟨i₀.val + 1 + j.val, by omega⟩ := by
        rw [gt_rowSum_fin x ⟨k₀.val - 2, by omega⟩]
        let N := (⟨k₀.val - 2, by omega⟩ : Fin n).val + 1
        have hN : N = k₀.val - 1 := by dsimp [N]; omega
        have h1' : (∑ i : Fin N, x.entry ⟨k₀.val - 2, by omega⟩ ⟨i.val, by omega⟩) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < i₀.val),
              x.entry ⟨k₀.val - 2, by omega⟩ ⟨i.val, by omega⟩) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val = i₀.val),
              x.entry ⟨k₀.val - 2, by omega⟩ ⟨i.val, by omega⟩) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin N => i₀.val < i.val),
              x.entry ⟨k₀.val - 2, by omega⟩ ⟨i.val, by omega⟩) := by
          have hd1 : Disjoint
              (Finset.univ.filter (fun i : Fin N => i.val < i₀.val))
              (Finset.univ.filter (fun i : Fin N => i.val = i₀.val)) := by
            rw [Finset.disjoint_filter]; intro _ _ a b; omega
          have hd2 : Disjoint
              (Finset.univ.filter (fun i : Fin N => i.val < i₀.val) ∪
               Finset.univ.filter (fun i : Fin N => i.val = i₀.val))
              (Finset.univ.filter (fun i : Fin N => i₀.val < i.val)) := by
            rw [Finset.disjoint_left]; intro r hr1 hr2
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
            omega
          rw [← Finset.sum_union hd1, ← Finset.sum_union hd2]
          congr 1; ext r
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          omega
        change (∑ i : Fin N, x.entry ⟨k₀.val - 2, by omega⟩ ⟨i.val, by omega⟩) = _
        rw [h1']
        congr 1
        · congr 1
          · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun r _ => ⟨⟨r.val, by omega⟩, by simp [r.isLt], rfl⟩) (fun _ _ => rfl)
          · rw [Finset.sum_eq_single (⟨i₀.val, by omega⟩ : Fin N)]
            · intro b hb hne
              have := (Finset.mem_filter.mp hb).2
              exact absurd (Fin.ext this) hne
            · intro h; exfalso; exact h (by simp)
        · refine Finset.sum_bij (fun i hi => ⟨i.val - (i₀.val + 1), by
              have := (Finset.mem_filter.mp hi).2; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ hi₁ i₂ hi₂ h => by
              have h1'' := (Finset.mem_filter.mp hi₁).2; have h2'' := (Finset.mem_filter.mp hi₂).2
              have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
            (fun j _ => ⟨⟨i₀.val + 1 + j.val, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩)
            (fun i hi => by
              have h1'' := (Finset.mem_filter.mp hi).2
              congr 1; exact Fin.ext (by dsimp; omega))
      have hpd_prev : partialDiff x ⟨k₀.val - 1, by omega⟩ (by dsimp; omega) i₀.val (by dsimp; omega) =
          (∑ r : Fin i₀.val, x.entry ⟨k₀.val - 1, by omega⟩ ⟨r.val, by omega⟩) -
          (∑ r : Fin i₀.val, x.entry ⟨k₀.val - 2, by omega⟩ ⟨r.val, by omega⟩) := by
        unfold partialDiff
        rw [Finset.sum_sub_distrib]
        rfl
      unfold slack
      simp only [h1, dif_pos]
      rw [hpd_k, hpd_prev, hrowk_split, htail_k, hrowk2_split]
      linarith [hpair]
    · have hzero : (∑ r : Fin (k₀.val - (i₀.val + 1)),
          (bkU x k₀ hk₀ ⟨i₀.val + 1 + r.val, by omega⟩ (by dsimp; omega) +
           bkL x k₀ hk₀ ⟨i₀.val + 1 + r.val, by omega⟩ (by dsimp; omega))) = 0 := by
        apply Finset.sum_eq_zero
        intro r _; have := r.isLt; omega
      rw [hzero, add_zero]
      have hbkL_end : bkL x k₀ hk₀ i₀ hi₀ = x.entry k₀ k₀ := by
        unfold bkL; simp [hil]
      rw [hbkL_end]
      have htail_k' : (∑ j : Fin (k₀.val - i₀.val), x.entry k₀ ⟨i₀.val + 1 + j.val, by omega⟩) =
          x.entry k₀ k₀ := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (k₀.val - i₀.val))]
        · congr 1; exact Fin.ext (by dsimp; omega)
        · intro b _ hb; exfalso; exact hb (Fin.ext (by omega))
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold slack
      by_cases h1 : 1 < k₀.val
      · simp only [h1, dif_pos]
        have hpd_prev : partialDiff x ⟨k₀.val - 1, by omega⟩ (by dsimp; omega) i₀.val (by dsimp; omega) =
            (∑ r : Fin i₀.val, x.entry ⟨k₀.val - 1, by omega⟩ ⟨r.val, by omega⟩) -
            (∑ i : Fin n, x.entry ⟨k₀.val - 2, by omega⟩ i) := by
          unfold partialDiff
          rw [Finset.sum_sub_distrib, gt_rowSum_fin x ⟨k₀.val - 2, by omega⟩]
          congr 1
          refine Finset.sum_bij (fun (r : Fin i₀.val) _ =>
              (⟨r.val, by dsimp; omega⟩ : Fin ((⟨k₀.val - 2, by omega⟩ : Fin n).val + 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, by have := j.isLt; dsimp at this; omega⟩, Finset.mem_univ _, rfl⟩)
            (fun r _ => rfl)
        rw [hpd_k, hpd_prev, hrowk_split, htail_k']
        ring
      · simp only [h1, dif_neg, not_false_eq_true]
        have hi0 : i₀.val = 0 := by omega
        have hsum0 : (∑ r : Fin i₀.val, x.entry ⟨k₀.val - 1, by omega⟩ ⟨r.val, by omega⟩) = 0 := by
          apply Finset.sum_eq_zero; intro r _; have := r.isLt; omega
        rw [hpd_k, hrowk_split, htail_k', hsum0]
        ring
  funext j
  unfold stemStep
  rw [updateRow_gtWeight]
  change lam.val j + (if j.val = k₀.val - 1 then
      M' - if h1 : 1 < k₀.val then ∑ i : Fin n, x.entry ⟨k₀.val - 2, by omega⟩ i else 0
    else if j = k₀ then (∑ i : Fin n, x.entry k₀ i) - M'
    else gtWeight x j) - (j.val : ℤ) = _
  simp only [Function.comp_apply]
  by_cases hj1 : j.val = k₀.val - 1
  · have hjeq : j = ⟨k₀.val - 1, by omega⟩ := Fin.ext hj1
    rw [hjeq, Equiv.swap_apply_left]
    simp only [if_pos]
    unfold gtWeight
    simp only [hk₀, dif_pos]
    have hval_cast : ((⟨k₀.val - 1, by omega⟩ : Fin n).val : ℤ) = (k₀.val : ℤ) - 1 := by
      dsimp; omega
    rw [hval_cast, ← hM_row]
    linarith [hMsum]
  · by_cases hjk : j = k₀
    · rw [hjk, Equiv.swap_apply_right]
      simp only [show k₀.val ≠ k₀.val - 1 by omega, if_neg, not_false_eq_true, if_pos]
      unfold gtWeight
      have hval_cast : ((⟨k₀.val - 1, by omega⟩ : Fin n).val : ℤ) = (k₀.val : ℤ) - 1 := by
        dsimp; omega
      by_cases h1 : 1 < k₀.val
      · have hk1pos : 0 < (⟨k₀.val - 1, by omega⟩ : Fin n).val := by dsimp; omega
        simp only [h1, hk1pos, dif_pos] at hMsum ⊢
        have hkeq : (⟨(⟨k₀.val - 1, by omega⟩ : Fin n).val - 1, by dsimp; omega⟩ : Fin n) =
            ⟨k₀.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hkeq, hval_cast, ← hM_row]
        linarith [hMsum]
      · have hk1pos : ¬ 0 < (⟨k₀.val - 1, by omega⟩ : Fin n).val := by dsimp; omega
        simp only [h1, hk1pos, dif_neg, not_false_eq_true] at hMsum ⊢
        rw [hval_cast, ← hM_row]
        linarith [hMsum]
    · have hne1 : j ≠ ⟨k₀.val - 1, by omega⟩ := fun h => hj1 (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hjk]
      simp only [hj1, hjk, if_neg, not_false_eq_true]

lemma sum_non_dominant_alternant_zero {n : ℕ} {hn : 0 < n} {μ : Weight n}
    [Fintype (GTPattern hn μ)] (lam : Weight n) :
    (∑ x ∈ Finset.univ.filter (fun x : GTPattern hn μ => ¬ IsDominant lam x),
      alternant (fun j : Fin n => lam.val j + gtWeight x j - (j.val : ℤ))) = 0 := by
  let Bad := {x : GTPattern hn μ // ¬ IsDominant lam x}
  let pick (b : Bad) := Classical.choose (exists_min_violation lam b.val b.property)
  have hpick (b : Bad) := Classical.choose_spec (exists_min_violation lam b.val b.property)
  let kOf (b : Bad) : Fin n := (pick b).2
  let iOf (b : Bad) : Fin n := (pick b).1
  have hkOf (b : Bad) : 0 < (kOf b).val := (hpick b).choose
  have hiOf (b : Bad) : (iOf b).val < (kOf b).val := (hpick b).choose_spec.choose
  have hslackOf (b : Bad) : slack lam b.val (kOf b) (hkOf b) (iOf b) (hiOf b) < 0 :=
    (hpick b).choose_spec.choose_spec.1
  have hminOf (b : Bad) : ∀ k hk i hi, pairKey n i k < pairKey n (iOf b) (kOf b) →
      0 ≤ slack lam b.val k hk i hi :=
    (hpick b).choose_spec.choose_spec.2
  have hprevOf (b : Bad) : ∀ hi0 : 0 < (iOf b).val,
      0 ≤ slack lam b.val (kOf b) (hkOf b) ⟨(iOf b).val - 1, by omega⟩
        (by have := hiOf b; dsimp; omega) := by
    intro hi0
    apply hminOf b (kOf b) (hkOf b) ⟨(iOf b).val - 1, by omega⟩ (by have := hiOf b; dsimp; omega)
    rw [pairKey_lt_iff]
    exact Or.inl (by dsimp; omega)
  let ι : Bad → Bad := fun b =>
    ⟨stemStep lam b.val (kOf b) (hkOf b) (iOf b) (hiOf b) (hslackOf b) (hprevOf b), by
      rw [isDominant_iff_slack]
      push_neg
      refine ⟨kOf b, hkOf b, iOf b, hiOf b, ?_⟩
      rw [stemStep_slack_at]
      have hbi := bk_bounds b.val (kOf b) (hkOf b) (iOf b) (hiOf b)
      linarith [hbi.1]⟩
  have hsame_pick : ∀ b : Bad, pick (ι b) = pick b := by
    intro b
    have hlt_neg : ¬ pairKey n (iOf (ι b)) (kOf (ι b)) < pairKey n (iOf b) (kOf b) := by
      intro hlt
      have hs1 := stemStep_slack_earlier lam b.val (kOf b) (hkOf b) (iOf b) (hiOf b)
        (hslackOf b) (hprevOf b) (kOf (ι b)) (hkOf (ι b)) (iOf (ι b)) (hiOf (ι b)) hlt
      have hge := hminOf b (kOf (ι b)) (hkOf (ι b)) (iOf (ι b)) (hiOf (ι b)) hlt
      have hsl := hslackOf (ι b)
      change slack lam (stemStep lam b.val (kOf b) (hkOf b) (iOf b) (hiOf b)
        (hslackOf b) (hprevOf b)) (kOf (ι b)) (hkOf (ι b)) (iOf (ι b)) (hiOf (ι b)) < 0 at hsl
      linarith
    have hgt_neg : ¬ pairKey n (iOf b) (kOf b) < pairKey n (iOf (ι b)) (kOf (ι b)) := by
      intro hlt
      have hge := hminOf (ι b) (kOf b) (hkOf b) (iOf b) (hiOf b) hlt
      change 0 ≤ slack lam (stemStep lam b.val (kOf b) (hkOf b) (iOf b) (hiOf b)
        (hslackOf b) (hprevOf b)) (kOf b) (hkOf b) (iOf b) (hiOf b) at hge
      rw [stemStep_slack_at] at hge
      have hbi := bk_bounds b.val (kOf b) (hkOf b) (iOf b) (hiOf b)
      linarith [hbi.1]
    have heq : pairKey n (iOf (ι b)) (kOf (ι b)) = pairKey n (iOf b) (kOf b) := by omega
    have hpair := pairKey_inj heq
    exact Prod.ext hpair.1 hpair.2
  have hι_invol : ∀ b : Bad, ι (ι b) = b := by
    intro b
    apply Subtype.ext
    have hpk := hsame_pick b
    have hk_eq : kOf (ι b) = kOf b := congrArg Prod.snd hpk
    have hi_eq : iOf (ι b) = iOf b := congrArg Prod.fst hpk
    apply gt_ext
    intro j r
    change (stemStep lam (ι b).val (kOf (ι b)) (hkOf (ι b)) (iOf (ι b)) (hiOf (ι b))
      (hslackOf (ι b)) (hprevOf (ι b))).entry j r = b.val.entry j r
    have hstep_eq : ∀ (k' : Fin n) (hk' : 0 < k'.val) (i' : Fin n) (hi' : i'.val < k'.val)
        (hs' : slack lam (ι b).val k' hk' i' hi' < 0)
        (hp' : ∀ hi0 : 0 < i'.val, 0 ≤ slack lam (ι b).val k' hk' ⟨i'.val - 1, by omega⟩ (by dsimp; omega)),
        k' = kOf b → i' = iOf b →
        (stemStep lam (ι b).val k' hk' i' hi' hs' hp').entry j r = b.val.entry j r := by
      intro k' hk' i' hi' hs' hp' hke hie
      subst hke; subst hie
      unfold stemStep
      by_cases hj : j.val = (kOf b).val - 1
      · by_cases hr : r.val < (kOf b).val
        · simp only [updateRow, hj, hr, dif_pos]
          split_ifs with hlt heq
          · change (stemStep lam b.val (kOf b) (hkOf b) (iOf b) (hiOf b)
              (hslackOf b) (hprevOf b)).entry ⟨(kOf b).val - 1, by omega⟩ r = _
            have hjeq : (⟨(kOf b).val - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            rw [hjeq]
            simp only [stemStep, updateRow, hj, hr, dif_pos, hlt, if_pos]
            rw [hjeq]
          · have hreq : r = iOf b := Fin.ext heq
            subst hreq
            have hjeq : (⟨(kOf b).val - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            change bkL (stemStep lam b.val (kOf b) (hkOf b) (iOf b) (hiOf b)
              (hslackOf b) (hprevOf b)) (kOf b) (hkOf b) (iOf b) (hiOf b) -
              slack lam (stemStep lam b.val (kOf b) (hkOf b) (iOf b) (hiOf b)
              (hslackOf b) (hprevOf b)) (kOf b) (hkOf b) (iOf b) (hiOf b) - 1 = _
            rw [stemStep_slack_at]
            unfold stemStep
            rw [bkL_updateRow, hjeq]
            ring
          · have hjeq : (⟨(kOf b).val - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            change bkU (stemStep lam b.val (kOf b) (hkOf b) (iOf b) (hiOf b)
              (hslackOf b) (hprevOf b)) (kOf b) (hkOf b) r hr +
              bkL (stemStep lam b.val (kOf b) (hkOf b) (iOf b) (hiOf b)
              (hslackOf b) (hprevOf b)) (kOf b) (hkOf b) r hr -
              (stemStep lam b.val (kOf b) (hkOf b) (iOf b) (hiOf b)
              (hslackOf b) (hprevOf b)).entry ⟨(kOf b).val - 1, by omega⟩ r = _
            unfold stemStep
            rw [bkU_updateRow, bkL_updateRow, hjeq]
            simp only [updateRow, hj, hr, dif_pos, hlt, heq, if_neg, not_false_eq_true]
            rw [hjeq]
            ring
        · simp only [updateRow, hj, hr, dif_pos, dif_neg, not_false_eq_true]
          symm
          exact b.val.zero_above j r (by omega)
      · simp only [updateRow, hj, dif_neg, not_false_eq_true]
        change (stemStep lam b.val (kOf b) (hkOf b) (iOf b) (hiOf b)
          (hslackOf b) (hprevOf b)).entry j r = _
        simp only [stemStep, updateRow, hj, dif_neg, not_false_eq_true]
    exact hstep_eq (kOf (ι b)) (hkOf (ι b)) (iOf (ι b)) (hiOf (ι b))
      (hslackOf (ι b)) (hprevOf (ι b)) hk_eq hi_eq
  let F : Bad → Laurent n := fun b =>
    alternant (fun j : Fin n => lam.val j + gtWeight b.val j - (j.val : ℤ))
  have hF_neg : ∀ b : Bad, F (ι b) = -F b := by
    intro b
    dsimp only [F, ι]
    rw [stemStep_shifted_weight]
    have hne : (⟨(kOf b).val - 1, by omega⟩ : Fin n) ≠ kOf b := by
      intro h; have := congrArg Fin.val h; dsimp at this; have := hkOf b; omega
    exact alternant_swap _ _ _ hne
  have hsum_eq : (∑ x ∈ Finset.univ.filter (fun x : GTPattern hn μ => ¬ IsDominant lam x),
      alternant (fun j : Fin n => lam.val j + gtWeight x j - (j.val : ℤ))) =
      ∑ b : Bad, F b := by
    symm
    refine Finset.sum_bij (fun (b : Bad) _ => b.val)
      (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_eq]
  let e : Bad ≃ Bad := ⟨ι, ι, hι_invol, hι_invol⟩
  have hS : (∑ b : Bad, F b) = -(∑ b : Bad, F b) := by
    calc (∑ b : Bad, F b) = ∑ b : Bad, F (e b) := (Equiv.sum_comp e F).symm
      _ = ∑ b : Bad, (-F b) := Finset.sum_congr rfl (fun b _ => hF_neg b)
      _ = -(∑ b : Bad, F b) := by rw [Finset.sum_neg_distrib]
  apply AddMonoidAlgebra.ext
  ext v
  have hv := congrArg (fun g : Laurent n => g.coeff v) hS
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at hv
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  omega

end StembridgeInvolution

section MasterAndCorollaries

lemma master_alternant_mul_sGT {n : ℕ} (hn : 0 < n) (lam mu : Weight n)
    [Fintype (GTPattern hn mu)] :
    alternant (shift lam) * sGT hn mu =
      ∑ x ∈ (Finset.univ : Finset (GTPattern hn mu)).filter (IsDominant lam),
        alternant (fun j : Fin n => lam.val j + gtWeight x j - (j.val : ℤ)) := by
  rw [sGT_eq_sum]
  have hsym : ∀ σ : Equiv.Perm (Fin n), ∀ v : Lattice n,
      (∑ x : GTPattern hn mu, AddMonoidAlgebra.single (gtWeight x) (1 : ℤ)).coeff (v ∘ σ) =
      (∑ x : GTPattern hn mu, AddMonoidAlgebra.single (gtWeight x) (1 : ℤ)).coeff v := by
    intro σ v
    rw [← sGT_eq_sum hn mu]
    exact sGT_symm hn mu σ v
  rw [alternant_mul_symm (shift lam) gtWeight hsym]
  have heq : (∑ x : GTPattern hn mu, alternant (shift lam + gtWeight x)) =
      ∑ x : GTPattern hn mu,
        alternant (fun j : Fin n => lam.val j + gtWeight x j - (j.val : ℤ)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1; funext j; simp only [Pi.add_apply, shift]; ring
  rw [heq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (IsDominant lam)]
  rw [sum_non_dominant_alternant_zero lam, add_zero]

lemma dominant_add_antitone {n : ℕ} {hn : 0 < n} {lam mu : Weight n}
    {x : GTPattern hn mu} (hdom : IsDominant lam x) :
    Antitone (fun j : Fin n => lam.val j + gtWeight x j) := by
  have hadj : ∀ k : Fin n, (hk : 0 < k.val) →
      lam.val k + gtWeight x k ≤
      lam.val ⟨k.val - 1, by omega⟩ + gtWeight x ⟨k.val - 1, by omega⟩ := by
    intro k hk
    have hsl : 0 ≤ slack lam x k hk ⟨k.val - 1, by omega⟩ (by dsimp; omega) :=
      (isDominant_iff_slack lam x).mp hdom k hk ⟨k.val - 1, by omega⟩ (by dsimp; omega)
    have hpd_k : partialDiff x k hk ((⟨k.val - 1, by omega⟩ : Fin n).val + 1) (by dsimp; omega) =
        gtWeight x k - x.entry k k := by
      unfold partialDiff gtWeight
      simp only [hk, dif_pos]
      rw [gt_rowSum_fin x k, gt_rowSum_fin x ⟨k.val - 1, by omega⟩, Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin (k.val + 1), x.entry k ⟨i.val, by omega⟩) =
          (∑ r : Fin ((⟨k.val - 1, by omega⟩ : Fin n).val + 1), x.entry k ⟨r.val, by omega⟩) +
          x.entry k k := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        refine Finset.sum_bij (fun i _ => ⟨i.val, by dsimp; omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by have := j.isLt; dsimp at this; omega⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [h1]
      ring
    have hpd_prev : (if h1 : 1 < k.val then
          partialDiff x ⟨k.val - 1, by omega⟩ (by dsimp; omega)
            (⟨k.val - 1, by omega⟩ : Fin n).val (by dsimp; omega)
        else 0) =
        gtWeight x ⟨k.val - 1, by omega⟩ - x.entry ⟨k.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩ := by
      unfold gtWeight
      by_cases h1 : 1 < k.val
      · have hk1pos : 0 < (⟨k.val - 1, by omega⟩ : Fin n).val := by dsimp; omega
        simp only [h1, hk1pos, dif_pos]
        unfold partialDiff
        rw [Finset.sum_sub_distrib, gt_rowSum_fin x ⟨k.val - 1, by omega⟩,
            gt_rowSum_fin x ⟨(⟨k.val - 1, by omega⟩ : Fin n).val - 1, by dsimp; omega⟩]
        have htop : (∑ i : Fin ((⟨k.val - 1, by omega⟩ : Fin n).val + 1),
            x.entry ⟨k.val - 1, by omega⟩ ⟨i.val, by omega⟩) =
            (∑ r : Fin (k.val - 1), x.entry ⟨k.val - 1, by omega⟩ ⟨r.val, by omega⟩) +
            x.entry ⟨k.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩ := by
          rw [Fin.sum_univ_castSucc]
          rfl
        have hbot : (∑ i : Fin ((⟨(⟨k.val - 1, by omega⟩ : Fin n).val - 1, by dsimp; omega⟩ : Fin n).val + 1),
            x.entry ⟨(⟨k.val - 1, by omega⟩ : Fin n).val - 1, by dsimp; omega⟩ ⟨i.val, by omega⟩) =
            ∑ r : Fin (k.val - 1),
              x.entry ⟨(⟨k.val - 1, by omega⟩ : Fin n).val - 1, by dsimp; omega⟩ ⟨r.val, by omega⟩ := by
          refine Finset.sum_bij (fun i _ => ⟨i.val, by have := i.isLt; dsimp at this; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun r _ => ⟨⟨r.val, by dsimp; omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
        rw [htop, hbot]
        ring
      · have hk1pos : ¬ 0 < (⟨k.val - 1, by omega⟩ : Fin n).val := by dsimp; omega
        simp only [h1, hk1pos, dif_neg, not_false_eq_true, sub_zero]
        rw [gt_rowSum_fin x ⟨k.val - 1, by omega⟩]
        have h1' : (∑ i : Fin ((⟨k.val - 1, by omega⟩ : Fin n).val + 1),
            x.entry ⟨k.val - 1, by omega⟩ ⟨i.val, by omega⟩) =
            x.entry ⟨k.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩ := by
          rw [Finset.sum_eq_single (⟨0, by dsimp; omega⟩ : Fin ((⟨k.val - 1, by omega⟩ : Fin n).val + 1))]
          · congr 1; exact Fin.ext (by dsimp; omega)
          · intro b _ hb; exfalso; exact hb (Fin.ext (by have := b.isLt; dsimp at this; omega))
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1', sub_self]
    have hint := x.interlace ⟨k.val - 1, by omega⟩ (by dsimp; omega)
      ⟨k.val - 1, by omega⟩ (by dsimp; omega)
    have hkeq : (⟨(⟨k.val - 1, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) = k :=
      Fin.ext (by dsimp; omega)
    rw [hkeq] at hint
    unfold slack at hsl
    rw [hpd_k, hpd_prev] at hsl
    linarith [hint.2]
  intro a b hab
  suffices ∀ d (a b : Fin n), a.val + d = b.val →
      lam.val b + gtWeight x b ≤ lam.val a + gtWeight x a from
    this (b.val - a.val) a b (by omega)
  intro d
  induction d with
  | zero =>
    intro a b hab'
    have : a = b := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ d ih =>
    intro a b hab'
    have hb : 0 < b.val := by omega
    exact le_trans (hadj b hb) (ih a ⟨b.val - 1, by omega⟩ (by dsimp; omega))

def zeroWeight (n : ℕ) : Weight n := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

def constGT {n : ℕ} (hn : 0 < n) (μ : Weight n) : GTPattern hn μ where
  entry k i := if i.val ≤ k.val then μ.val i else 0
  top i := by simp [show i.val ≤ n - 1 by omega]
  interlace k hk i hi := by
    have h1 : i.val ≤ k.val + 1 := by omega
    have h2 : i.val + 1 ≤ k.val + 1 := by omega
    simp only [hi, h1, h2, if_pos]
    exact ⟨le_rfl, μ.property (by change i.val ≤ i.val + 1; omega)⟩
  zero_above k i hki := by simp [show ¬ i.val ≤ k.val by omega]

lemma constGT_weight {n : ℕ} (hn : 0 < n) (μ : Weight n) :
    gtWeight (constGT hn μ) = μ.val := by
  funext k
  unfold gtWeight
  by_cases hk : 0 < k.val
  · simp only [hk, dif_pos]
    rw [gt_rowSum_fin (constGT hn μ) k, gt_rowSum_fin (constGT hn μ) ⟨k.val - 1, by omega⟩]
    have h1 : (∑ i : Fin (k.val + 1), (constGT hn μ).entry k ⟨i.val, by omega⟩) =
        (∑ i : Fin k.val, μ.val ⟨i.val, by omega⟩) + μ.val k := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [constGT, Fin.val_castSucc, show i.val ≤ k.val by omega, if_pos]
      · simp only [constGT, Fin.val_last, le_refl, if_pos]
    have h2 : (∑ i : Fin ((⟨k.val - 1, by omega⟩ : Fin n).val + 1),
        (constGT hn μ).entry ⟨k.val - 1, by omega⟩ ⟨i.val, by omega⟩) =
        ∑ i : Fin k.val, μ.val ⟨i.val, by omega⟩ := by
      refine Finset.sum_bij (fun i _ => ⟨i.val, by have := i.isLt; dsimp at this; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by dsimp; omega⟩, Finset.mem_univ _, rfl⟩) ?_
      intro i _
      have hi := i.isLt; dsimp at hi
      simp only [constGT, show i.val ≤ k.val - 1 by omega, if_pos]
    rw [h1, h2]
    ring
  · simp only [hk, dif_neg, not_false_eq_true, sub_zero]
    rw [gt_rowSum_fin (constGT hn μ) k]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (k.val + 1))]
    · have hk0 : k = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
      subst hk0
      simp [constGT]
    · intro b _ hb; exfalso; exact hb (Fin.ext (by omega))
    · intro h; exact absurd (Finset.mem_univ _) h

lemma isDominant_zeroWeight_iff {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ) :
    IsDominant (zeroWeight n) x ↔ x = constGT hn μ := by
  constructor
  · intro hdom
    have hdiff_zero : ∀ (i : ℕ) (k : Fin n) (hk : 0 < k.val) (hik : i < k.val),
        x.entry k ⟨i, by omega⟩ = x.entry ⟨k.val - 1, by omega⟩ ⟨i, by omega⟩ := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro k hk hik
        have hsl := (isDominant_iff_slack (zeroWeight n) x).mp hdom k hk ⟨i, by omega⟩ (by dsimp; omega)
        have hpd_prev : (if h1 : 1 < k.val then
            partialDiff x ⟨k.val - 1, by omega⟩ (by dsimp; omega) i (by dsimp; omega) else 0) = 0 := by
          split_ifs with h1
          · unfold partialDiff
            apply Finset.sum_eq_zero
            intro r _
            have heq := ih r.val r.isLt ⟨k.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            rw [heq, sub_self]
          · rfl
        have hpd_k : partialDiff x k hk (i + 1) (by omega) =
            x.entry k ⟨i, by omega⟩ - x.entry ⟨k.val - 1, by omega⟩ ⟨i, by omega⟩ := by
          rw [partialDiff_succ x k hk i (by omega)]
          have h0 : partialDiff x k hk i (by omega) = 0 := by
            unfold partialDiff
            apply Finset.sum_eq_zero
            intro r _
            have heq := ih r.val r.isLt k hk (by omega)
            rw [heq, sub_self]
          rw [h0, zero_add]
        unfold slack zeroWeight at hsl
        dsimp at hsl
        rw [hpd_prev, hpd_k] at hsl
        have hint := x.interlace ⟨k.val - 1, by omega⟩ (by dsimp; omega) ⟨i, by omega⟩ (by dsimp; omega)
        have hkeq : (⟨(⟨k.val - 1, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) = k :=
          Fin.ext (by dsimp; omega)
        rw [hkeq] at hint
        linarith [hint.1]
    have hconst : ∀ d (k : Fin n), k.val + d = n - 1 → ∀ i : Fin n, i.val ≤ k.val →
        x.entry k i = μ.val i := by
      intro d
      induction d with
      | zero =>
        intro k hk i _
        have hk' : k = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by omega)
        subst hk'
        exact x.top i
      | succ d ih =>
        intro k hk i hi
        have hk1 : k.val + 1 < n := by omega
        have heq := hdiff_zero i.val ⟨k.val + 1, hk1⟩ (by dsimp; omega) (by dsimp; omega)
        have hkeq : (⟨(⟨k.val + 1, hk1⟩ : Fin n).val - 1, by dsimp; omega⟩ : Fin n) = k :=
          Fin.ext (by simp)
        rw [hkeq] at heq
        rw [← heq]
        exact ih ⟨k.val + 1, hk1⟩ (by dsimp; omega) i (by dsimp; omega)
    apply gt_ext
    intro k i
    unfold constGT
    by_cases hi : i.val ≤ k.val
    · simp only [hi, if_pos]
      exact hconst (n - 1 - k.val) k (by omega) i hi
    · simp only [hi, if_neg, not_false_eq_true]
      exact x.zero_above k i (by omega)
  · intro h
    subst h
    rw [isDominant_iff_slack]
    intro k hk i hi
    have hpd0 : ∀ (k' : Fin n) (hk' : 0 < k'.val) (m : ℕ) (hm : m ≤ k'.val),
        partialDiff (constGT hn μ) k' hk' m hm = 0 := by
      intro k' hk' m hm
      unfold partialDiff constGT
      apply Finset.sum_eq_zero
      intro r _
      simp [show r.val ≤ k'.val by omega, show r.val ≤ k'.val - 1 by omega]
    unfold slack zeroWeight
    dsimp
    rw [hpd0]
    split_ifs with h1
    · rw [hpd0]; simp
    · simp

lemma weyl_character_sGT {n : ℕ} (hn : 0 < n) (μ : Weight n) :
    denom n * sGT hn μ = alternant (shift μ) := by
  have : Finite (GTPattern hn μ) := gt_finite hn μ
  let : Fintype (GTPattern hn μ) := Fintype.ofFinite _
  have h := master_alternant_mul_sGT hn (zeroWeight n) μ
  have hsh0 : shift (zeroWeight n) = fun i : Fin n => -(i.val : ℤ) := by
    funext i; simp [shift, zeroWeight]
  rw [hsh0] at h
  change denom n * sGT hn μ = _ at h
  rw [h]
  rw [Finset.sum_eq_single (constGT hn μ)]
  · congr 1; funext j
    rw [constGT_weight]
    simp [zeroWeight, shift]
  · intro x hx hne
    exfalso
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hne ((isDominant_zeroWeight_iff x).mp hx)
  · intro hnot
    exfalso
    apply hnot
    simp [isDominant_zeroWeight_iff]

lemma sGT_shiftWeight {n : ℕ} (hn : 0 < n) (a : Weight n) (p : ℤ) :
    sGT hn (shiftWeight a p) = AddMonoidAlgebra.single (fun _ => p) (1 : ℤ) * sGT hn a := by
  have h : denom n * (sGT hn (shiftWeight a p) -
      AddMonoidAlgebra.single (fun _ => p) (1 : ℤ) * sGT hn a) = 0 := by
    rw [mul_sub, weyl_character_sGT, ← mul_assoc, mul_comm (denom n), mul_assoc,
        weyl_character_sGT]
    have halt : AddMonoidAlgebra.single (fun _ => p) (1 : ℤ) * alternant (shift a) =
        alternant (shift (shiftWeight a p)) := by
      unfold alternant
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
      funext i
      simp only [Pi.add_apply, Function.comp_apply, shift, shiftWeight]
      ring
    rw [halt, sub_self]
  exact sub_eq_zero.mp (denom_mul_eq_zero _ h)

def dualGT {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ) :
    GTPattern hn (dualWeight μ) where
  entry k i := if hi : i.val ≤ k.val then -x.entry k ⟨k.val - i.val, by omega⟩ else 0
  top i := by
    have hi : i.val ≤ n - 1 := by omega
    simp only [hi, dif_pos]
    rw [x.top]
    simp only [dualWeight, Fin.rev]
    congr 1
    exact congrArg μ.val (Fin.ext (by dsimp; omega))
  interlace k hk i hi := by
    have h1 : i.val ≤ k.val + 1 := by omega
    have h2 : i.val + 1 ≤ k.val + 1 := by omega
    simp only [hi, h1, h2, dif_pos]
    have hint := x.interlace k hk ⟨k.val - i.val, by omega⟩ (by dsimp; omega)
    have hrev : (⟨(⟨k.val - i.val, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
        ⟨k.val + 1 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
    have hrev2 : (⟨k.val + 1 - (i.val + 1), by omega⟩ : Fin n) =
        ⟨k.val - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hrev] at hint
    rw [hrev2]
    exact ⟨neg_le_neg hint.2, neg_le_neg hint.1⟩
  zero_above k i hki := by
    have : ¬ i.val ≤ k.val := by omega
    simp [this]

lemma dualGT_weight {n : ℕ} {hn : 0 < n} {μ : Weight n} (x : GTPattern hn μ) :
    gtWeight (dualGT x) = -gtWeight x := by
  have hrow : ∀ k : Fin n, (∑ i : Fin n, (dualGT x).entry k i) = -(∑ i : Fin n, x.entry k i) := by
    intro k
    rw [gt_rowSum_fin (dualGT x) k, gt_rowSum_fin x k, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun (i : Fin (k.val + 1)) _ => (⟨k.val - i.val, by omega⟩ : Fin (k.val + 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => by have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
      (fun j _ => ⟨⟨k.val - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun i _ => by simp only [dualGT, show i.val ≤ k.val by omega, dif_pos])
  funext k
  simp only [Pi.neg_apply, gtWeight, hrow]
  split_ifs <;> ring

lemma sGT_dualWeight {n : ℕ} (hn : 0 < n) (μ : Weight n) (v : Lattice n) :
    (sGT hn (dualWeight μ)).coeff v = (sGT hn μ).coeff (-v) := by
  have : Finite (GTPattern hn μ) := gt_finite hn μ
  have : Finite (GTPattern hn (dualWeight μ)) := gt_finite hn (dualWeight μ)
  let : Fintype (GTPattern hn μ) := Fintype.ofFinite _
  let : Fintype (GTPattern hn (dualWeight μ)) := Fintype.ofFinite _
  rw [sGT_eq_sum, sGT_eq_sum]
  let f : GTPattern hn μ → GTPattern hn (dualWeight μ) := dualGT
  let g : GTPattern hn (dualWeight μ) → GTPattern hn μ := fun y =>
    { entry := fun k i => if hi : i.val ≤ k.val then -y.entry k ⟨k.val - i.val, by omega⟩ else 0
      top := fun i => by
        have hi : i.val ≤ n - 1 := by omega
        simp only [hi, dif_pos]
        rw [y.top]
        simp only [dualWeight, Fin.rev]
        have hfin : (⟨n - (n - 1 - i.val + 1), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rw [hfin, neg_neg]
      interlace := fun k hk i hi => by
        have h1 : i.val ≤ k.val + 1 := by omega
        have h2 : i.val + 1 ≤ k.val + 1 := by omega
        simp only [hi, h1, h2, dif_pos]
        have hint := y.interlace k hk ⟨k.val - i.val, by omega⟩ (by dsimp; omega)
        have hrev : (⟨(⟨k.val - i.val, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
            ⟨k.val + 1 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have hrev2 : (⟨k.val + 1 - (i.val + 1), by omega⟩ : Fin n) =
            ⟨k.val - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hrev] at hint; rw [hrev2]
        exact ⟨neg_le_neg hint.2, neg_le_neg hint.1⟩
      zero_above := fun k i hki => by simp [show ¬ i.val ≤ k.val by omega] }
  let e : GTPattern hn μ ≃ GTPattern hn (dualWeight μ) :=
    ⟨f, g,
     fun x => by
       apply gt_ext; intro k i
       by_cases hi : i.val ≤ k.val
       · simp only [g, f, dualGT, hi, dif_pos, show k.val - i.val ≤ k.val by omega]
         have hfin : (⟨k.val - (k.val - i.val), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
         rw [hfin, neg_neg]
       · simp only [g, hi, dif_neg, not_false_eq_true]; exact (x.zero_above k i (by omega)).symm,
     fun y => by
       apply gt_ext; intro k i
       by_cases hi : i.val ≤ k.val
       · simp only [g, f, dualGT, hi, dif_pos, show k.val - i.val ≤ k.val by omega]
         have hfin : (⟨k.val - (k.val - i.val), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
         rw [hfin, neg_neg]
       · simp only [f, dualGT, hi, dif_neg, not_false_eq_true]; exact (y.zero_above k i (by omega)).symm⟩
  rw [← Equiv.sum_comp e]
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.finset_sum_apply, Finsupp.single_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hw : gtWeight (e x) = -gtWeight x := dualGT_weight x
  rw [hw]
  have hiff : -gtWeight x = v ↔ gtWeight x = -v := by
    constructor <;> intro h <;> rw [← neg_neg (gtWeight x)] <;> simp [h]
  simp [hiff]

lemma sGT_mul_decomp {n : ℕ} (hn : 0 < n) (lam mu : Weight n) :
    ∃ c : Weight n →₀ ℕ,
      sGT hn lam * sGT hn mu = c.sum (fun nu m => (m : ℤ) • sGT hn nu) ∧
      (∀ nu, c nu = lrMult hn lam mu nu) ∧
      (∀ nu, (c nu : ℤ) = (alternant (shift lam) * sGT hn mu).coeff (shift nu)) ∧
      (∀ d : Weight n →₀ ℤ, sGT hn lam * sGT hn mu = d.sum (fun nu m => m • sGT hn nu) →
        ∀ nu, d nu = (c nu : ℤ)) := by
  have : Finite (GTPattern hn mu) := gt_finite hn mu
  let : Fintype (GTPattern hn mu) := Fintype.ofFinite _
  let D : Finset (GTPattern hn mu) := Finset.univ.filter (IsDominant lam)
  let addW : GTPattern hn mu → Weight n := fun x =>
    if hx : IsDominant lam x then
      ⟨fun j => lam.val j + gtWeight x j, dominant_add_antitone hx⟩
    else lam
  let S : Finset (Weight n) := D.image addW
  have hcard : ∀ nu : Weight n,
      (D.filter (fun x => addW x = nu)).card = lrMult hn lam mu nu := by
    intro nu
    unfold lrMult
    rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨x, hx⟩ =>
          ⟨x, by
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            refine ⟨hx.1, fun i => ?_⟩
            have hadd := hx.2
            simp only [addW, hx.1, dif_pos] at hadd
            exact congrFun (congrArg Subtype.val hadd) i⟩
        invFun := fun ⟨x, hx⟩ =>
          ⟨x, by
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hx.1, ?_⟩
            simp only [addW, hx.1, dif_pos]
            apply Subtype.ext
            funext i
            exact hx.2 i⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  let c : Weight n →₀ ℕ :=
    { support := S.filter (fun nu => 0 < lrMult hn lam mu nu)
      toFun := fun nu => lrMult hn lam mu nu
      mem_support_toFun := fun nu => by
        simp only [Finset.mem_filter, ne_eq, Nat.pos_iff_ne_zero]
        constructor
        · intro h; exact h.2
        · intro hne
          refine ⟨?_, hne⟩
          have hpos : 0 < (D.filter (fun x => addW x = nu)).card := by
            rw [hcard nu]; omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
          simp only [Finset.mem_filter] at hx
          exact Finset.mem_image.mpr ⟨x, hx.1, hx.2⟩ }
  have hc_val : ∀ nu, c nu = lrMult hn lam mu nu := fun _ => rfl
  have hweyl_rhs' :
      alternant (shift lam) * sGT hn mu =
        c.sum (fun nu m => (m : ℤ) • alternant (shift nu)) := by
    rw [master_alternant_mul_sGT hn lam mu]
    have h1 : (∑ x ∈ D, alternant (fun j : Fin n => lam.val j + gtWeight x j - (j.val : ℤ))) =
        ∑ x ∈ D, alternant (shift (addW x)) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hdom : IsDominant lam x := (Finset.mem_filter.mp hx).2
      congr 1; funext j; simp [addW, hdom, shift]
    rw [h1]
    have hfiber : (∑ x ∈ D, alternant (shift (addW x))) =
        ∑ nu ∈ S, ((c nu : ℤ) • alternant (shift nu)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := addW) (t := S)
        (fun x hx => Finset.mem_image_of_mem addW hx)]
      refine Finset.sum_congr rfl (fun nu _ => ?_)
      have hconst : (∑ x ∈ D.filter (fun x => addW x = nu), alternant (shift (addW x))) =
          ∑ _x ∈ D.filter (fun x => addW x = nu), alternant (shift nu) :=
        Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
      rw [hconst, Finset.sum_const, hcard nu, hc_val nu, Nat.cast_smul_eq_nsmul]
    rw [hfiber, Finsupp.sum]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun nu hnu hnot => ?_)
    change nu ∉ S.filter (fun nu => 0 < lrMult hn lam mu nu) at hnot
    simp only [Finset.mem_filter] at hnot
    have h0 : c nu = 0 := by
      change lrMult hn lam mu nu = 0
      by_contra hne
      exact hnot ⟨hnu, Nat.pos_of_ne_zero hne⟩
    rw [h0]
    simp
  have hprod : sGT hn lam * sGT hn mu = c.sum (fun nu m => (m : ℤ) • sGT hn nu) := by
    have h : denom n * (sGT hn lam * sGT hn mu - c.sum (fun nu m => (m : ℤ) • sGT hn nu)) = 0 := by
      rw [mul_sub, ← mul_assoc, weyl_character_sGT, hweyl_rhs']
      rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      have hterm : (∑ nu ∈ c.support, denom n * ((c nu : ℤ) • sGT hn nu)) =
          ∑ nu ∈ c.support, (c nu : ℤ) • alternant (shift nu) := by
        refine Finset.sum_congr rfl (fun nu _ => ?_)
        rw [mul_smul_comm, weyl_character_sGT]
      rw [hterm, sub_self]
    exact sub_eq_zero.mp (denom_mul_eq_zero _ h)
  have hcoeff : ∀ nu, (c nu : ℤ) = (alternant (shift lam) * sGT hn mu).coeff (shift nu) := by
    intro nu
    rw [hweyl_rhs', Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hmem : nu ∈ c.support
    · rw [Finset.sum_eq_single nu]
      · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, alternant_shift_coeff, if_pos rfl,
            smul_eq_mul, mul_one]
      · intro b _ hne
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, alternant_shift_coeff, if_neg hne,
            smul_zero]
      · intro h; exact absurd hmem h
    · have h0 : c nu = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0]
      symm
      apply Finset.sum_eq_zero
      intro b hb
      have hne : b ≠ nu := fun h => hmem (h ▸ hb)
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, alternant_shift_coeff, if_neg hne,
          smul_zero]
  have huniq : ∀ d : Weight n →₀ ℤ, sGT hn lam * sGT hn mu = d.sum (fun nu m => m • sGT hn nu) →
      ∀ nu, d nu = (c nu : ℤ) := by
    intro d hd nu
    have hmul : alternant (shift lam) * sGT hn mu =
        d.sum (fun nu m => m • alternant (shift nu)) := by
      calc alternant (shift lam) * sGT hn mu
          = denom n * (sGT hn lam * sGT hn mu) := by rw [← mul_assoc, weyl_character_sGT]
        _ = denom n * d.sum (fun nu m => m • sGT hn nu) := by rw [hd]
        _ = d.sum (fun nu m => m • alternant (shift nu)) := by
            rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [mul_smul_comm, weyl_character_sGT]
    rw [hcoeff nu, hmul, Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hmem : nu ∈ d.support
    · rw [Finset.sum_eq_single nu]
      · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, alternant_shift_coeff, if_pos rfl,
            smul_eq_mul, mul_one]
      · intro b _ hne
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, alternant_shift_coeff, if_neg hne,
            smul_zero]
      · intro h; exact absurd hmem h
    · have h0 : d nu = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0]
      symm
      apply Finset.sum_eq_zero
      intro b hb
      have hne : b ≠ nu := fun h => hmem (h ▸ hb)
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, alternant_shift_coeff, if_neg hne,
          smul_zero]
  exact ⟨c, hprod, hc_val, hcoeff, huniq⟩

lemma lrMult_coeff {n : ℕ} (hn : 0 < n) (lam mu nu : Weight n) :
    (lrMult hn lam mu nu : ℤ) = (alternant (shift lam) * sGT hn mu).coeff (shift nu) := by
  obtain ⟨c, _, hc, hcoeff, _⟩ := sGT_mul_decomp hn lam mu
  rw [← hc nu, hcoeff nu]

lemma lrMult_shift {n : ℕ} (hn : 0 < n) (lam mu nu : Weight n) (p q : ℤ) :
    lrMult hn (shiftWeight lam p) (shiftWeight mu q) (shiftWeight nu (p + q)) =
      lrMult hn lam mu nu := by
  obtain ⟨c, hprod, hc, _, _⟩ := sGT_mul_decomp hn lam mu
  obtain ⟨c', _, hc', _, huniq'⟩ := sGT_mul_decomp hn (shiftWeight lam p) (shiftWeight mu q)
  let d : Weight n →₀ ℤ :=
    Finsupp.mapDomain (fun a => shiftWeight a (p + q)) (c.mapRange (Nat.cast : ℕ → ℤ) rfl)
  have hinj : Function.Injective (fun a : Weight n => shiftWeight a (p + q)) := by
    intro a b hab
    apply Subtype.ext; funext i
    have := congrFun (congrArg Subtype.val hab) i
    simp only [shiftWeight] at this
    omega
  have hd_sum : sGT hn (shiftWeight lam p) * sGT hn (shiftWeight mu q) =
      d.sum (fun a m => m • sGT hn a) := by
    rw [sGT_shiftWeight hn lam p, sGT_shiftWeight hn mu q]
    have hmul : AddMonoidAlgebra.single (fun _ => p) (1 : ℤ) * sGT hn lam *
        (AddMonoidAlgebra.single (fun _ => q) (1 : ℤ) * sGT hn mu) =
        AddMonoidAlgebra.single (fun _ => p + q) (1 : ℤ) * (sGT hn lam * sGT hn mu) := by
      have hs : AddMonoidAlgebra.single (fun _ : Fin n => p) (1 : ℤ) *
          AddMonoidAlgebra.single (fun _ : Fin n => q) (1 : ℤ) =
          AddMonoidAlgebra.single (fun _ : Fin n => p + q) (1 : ℤ) := by
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1
      calc _ = (AddMonoidAlgebra.single (fun _ => p) (1 : ℤ) *
            AddMonoidAlgebra.single (fun _ => q) (1 : ℤ)) * (sGT hn lam * sGT hn mu) := by ring
        _ = _ := by rw [hs]
    rw [hmul, hprod, Finsupp.sum, Finset.mul_sum]
    have hmap : d.sum (fun a m => m • sGT hn a) =
        (c.mapRange (Nat.cast : ℕ → ℤ) rfl).sum
          (fun a m => m • sGT hn (shiftWeight a (p + q))) := by
      exact Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _)
        (fun _ _ _ => add_smul _ _ _)
    rw [hmap]
    have hmr : (c.mapRange (Nat.cast : ℕ → ℤ) rfl).sum
        (fun a m => m • sGT hn (shiftWeight a (p + q))) =
        c.sum (fun a m => (m : ℤ) • sGT hn (shiftWeight a (p + q))) :=
      Finsupp.sum_mapRange_index (fun _ => zero_smul ℤ _)
    rw [hmr, Finsupp.sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [mul_smul_comm, sGT_shiftWeight hn a (p + q)]
  have heq := huniq' d hd_sum (shiftWeight nu (p + q))
  rw [Finsupp.mapDomain_apply hinj, Finsupp.mapRange_apply, hc nu, hc'] at heq
  exact Int.ofNat.inj heq.symm

lemma lrMult_comm {n : ℕ} (hn : 0 < n) (lam mu nu : Weight n) :
    lrMult hn lam mu nu = lrMult hn mu lam nu := by
  obtain ⟨c1, hprod1, hc1, _, _⟩ := sGT_mul_decomp hn lam mu
  obtain ⟨c2, _, hc2, _, huniq2⟩ := sGT_mul_decomp hn mu lam
  let d : Weight n →₀ ℤ := c1.mapRange (Nat.cast : ℕ → ℤ) rfl
  have hd : sGT hn mu * sGT hn lam = d.sum (fun a m => m • sGT hn a) := by
    rw [mul_comm, hprod1]
    have hmr : (c1.mapRange (Nat.cast : ℕ → ℤ) rfl).sum (fun a m => m • sGT hn a) =
        c1.sum (fun a m => (m : ℤ) • sGT hn a) :=
      Finsupp.sum_mapRange_index (fun _ => zero_smul ℤ _)
    exact hmr.symm
  have heq := huniq2 d hd nu
  rw [Finsupp.mapRange_apply, hc1 nu, hc2 nu] at heq
  exact Int.ofNat.inj heq

lemma alternant_mul_coeff {n : ℕ} (b : Lattice n) (f : Laurent n) (u : Lattice n) :
    (alternant b * f).coeff u =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) * f.coeff (u - b ∘ σ) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  unfold alternant
  rw [Finsupp.sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  have h1 : (∑ v ∈ f.coeff.support,
      (AddMonoidAlgebra.single (b ∘ σ) (Equiv.Perm.sign σ : ℤ) *
       AddMonoidAlgebra.single v (f.coeff v)).coeff u) =
      ∑ v ∈ f.coeff.support, if v = u - b ∘ σ then (Equiv.Perm.sign σ : ℤ) * f.coeff v else 0 := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hiff : b ∘ σ + v = u ↔ v = u - b ∘ σ := by
      constructor <;> intro h <;> funext i <;> have := congrFun h i <;> dsimp at * <;> omega
    by_cases h : v = u - b ∘ σ
    · simp [hiff.mpr h, h]
    · simp [mt hiff.mp h, h]
  rw [h1]
  by_cases hmem : u - b ∘ σ ∈ f.coeff.support
  · rw [Finset.sum_eq_single (u - b ∘ σ)]
    · simp
    · intro v _ hne; simp [hne]
    · intro h; exact absurd hmem h
  · have h0 : f.coeff (u - b ∘ σ) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [h0, mul_zero]
    apply Finset.sum_eq_zero
    intro v hv
    have hne : v ≠ u - b ∘ σ := fun h => hmem (h ▸ hv)
    simp [hne]

lemma lrMult_dual {n : ℕ} (hn : 0 < n) (lam mu nu : Weight n) :
    lrMult hn lam mu nu = lrMult hn nu (dualWeight mu) lam := by
  suffices (lrMult hn lam mu nu : ℤ) = (lrMult hn nu (dualWeight mu) lam : ℤ) from
    Nat.cast_injective this
  rw [lrMult_coeff hn lam mu nu, lrMult_coeff hn nu (dualWeight mu) lam]
  rw [alternant_mul_coeff, alternant_mul_coeff]
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.inv (Equiv.Perm (Fin n))
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hsgn : (Equiv.Perm.sign (e σ) : ℤ) = (Equiv.Perm.sign σ : ℤ) := by
    change (Equiv.Perm.sign σ⁻¹ : ℤ) = _
    rw [map_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsgn]
  congr 1
  rw [sGT_dualWeight]
  have harg : -(shift lam - shift nu ∘ σ) = (shift nu - shift lam ∘ (e σ)) ∘ σ := by
    funext i
    change -(shift lam i - shift nu (σ i)) = shift nu (σ i) - shift lam (σ.symm (σ i))
    rw [Equiv.symm_apply_apply]
    ring
  rw [harg]
  exact (sGT_symm hn mu σ (shift nu - shift lam ∘ (e σ))).symm

end MasterAndCorollaries

end OMA.P_mo_398071_c3

theorem OMA.solution : type_of% @OMA.S_mo_398071_c3.main := by
  intro n hn
  refine ⟨fun μ => OMA.P_mo_398071_c3.gt_finite hn μ,
    OMA.P_mo_398071_c3.sGT hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact OMA.P_mo_398071_c3.weyl_character_sGT hn a
  · intro t ht
    funext a
    have h : OMA.S_mo_398071_c3.denom n * (t a - OMA.P_mo_398071_c3.sGT hn a) = 0 := by
      rw [mul_sub, ht a, OMA.P_mo_398071_c3.weyl_character_sGT hn a, sub_self]
    exact sub_eq_zero.mp (OMA.P_mo_398071_c3.denom_mul_eq_zero _ h)
  · intro a
    rfl
  · intro lam mu
    obtain ⟨c, hprod, hc, _, huniq⟩ := OMA.P_mo_398071_c3.sGT_mul_decomp hn lam mu
    exact ⟨c, hprod, hc, huniq⟩
  · intro lam mu nu p q
    exact OMA.P_mo_398071_c3.lrMult_shift hn lam mu nu p q
  · intro lam mu nu
    exact OMA.P_mo_398071_c3.lrMult_comm hn lam mu nu
  · intro lam mu nu
    exact OMA.P_mo_398071_c3.lrMult_dual hn lam mu nu
  · intro lam mu nu hlam hmu hpos
    have : Finite (OMA.S_mo_398071_c3.GTPattern hn mu) := OMA.P_mo_398071_c3.gt_finite hn mu
    have : Finite (OMA.S_mo_398071_c3.GTPattern hn lam) := OMA.P_mo_398071_c3.gt_finite hn lam
    have hne1 : Nonempty {x : OMA.S_mo_398071_c3.GTPattern hn mu //
        OMA.S_mo_398071_c3.IsDominant lam x ∧
        ∀ i : Fin n, lam.val i + OMA.S_mo_398071_c3.gtWeight x i = nu.val i} :=
      (Nat.card_pos_iff.mp hpos).1
    have hpos_comm : 0 < OMA.S_mo_398071_c3.lrMult hn mu lam nu := by
      rw [← OMA.P_mo_398071_c3.lrMult_comm hn lam mu nu]
      exact hpos
    have hne2 : Nonempty {z : OMA.S_mo_398071_c3.GTPattern hn lam //
        OMA.S_mo_398071_c3.IsDominant mu z ∧
        ∀ i : Fin n, mu.val i + OMA.S_mo_398071_c3.gtWeight z i = nu.val i} :=
      (Nat.card_pos_iff.mp hpos_comm).1
    obtain ⟨⟨x, _, hx_eq⟩⟩ := hne1
    obtain ⟨⟨z, _, hz_eq⟩⟩ := hne2
    have hbounds : ∀ i : Fin n, mu.val i ≤ nu.val i ∧ nu.val i ≤ lam.val i := by
      intro i
      have h1 := OMA.P_mo_398071_c3.gt_weight_nonpos hmu x i
      have h2 := OMA.P_mo_398071_c3.gt_weight_nonneg hlam z i
      have he1 := hx_eq i
      have he2 := hz_eq i
      exact ⟨by linarith, by linarith⟩
    refine ⟨hbounds, ?_, ?_, ?_, ?_⟩
    · have hsum : (∑ i : Fin n, nu.val i) =
          ∑ i : Fin n, (lam.val i + OMA.S_mo_398071_c3.gtWeight x i) :=
        Finset.sum_congr rfl (fun i _ => (hx_eq i).symm)
      rw [hsum, Finset.sum_add_distrib, OMA.P_mo_398071_c3.gt_weight_sum x]
    · intro i
      simp only [OMA.S_mo_398071_c3.shiftWeight]
      have hle := mu.property (show i ≤ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ from by
        change i.val ≤ n - 1; omega)
      linarith
    · intro i
      simp only [OMA.S_mo_398071_c3.shiftWeight]
      have hle := mu.property (show i ≤ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ from by
        change i.val ≤ n - 1; omega)
      have hb := (hbounds i).1
      linarith
    · have hsh := OMA.P_mo_398071_c3.lrMult_shift hn lam mu nu 0
        (-mu.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      have hlam0 : OMA.S_mo_398071_c3.shiftWeight lam 0 = lam := by
        apply Subtype.ext; funext i; simp [OMA.S_mo_398071_c3.shiftWeight]
      rw [hlam0, zero_add] at hsh
      exact hsh.symm
