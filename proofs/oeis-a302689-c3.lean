import OMAStatements.S_oeis_a302689_c3

/-!
Proof of `OMA.S_oeis_a302689_c3.main`.

We first construct an explicit bijection `arrayEquiv` between `(k + 1) × 2` binary arrays
and pairs consisting of the two unconstrained corners `(x 0 1, x (Fin.last k) 0)` together
with the `k` NW-SE diagonal pairs `(x i.castSucc 0, x i.succ 1)`. Under this bijection,
the horizontal antidiagonal condition on `Fin 1` is vacuous and the vertical diagonal-sum
condition is equivalent to nondecreasing weights along the `k` diagonal pairs. Thus
`A258547 k = 4 * count k 0`.

The counting recurrence for `count k b` (evaluating `count k 0`, `count k 1`, `count k 2`
by induction on `k`) follows the structure from `oeis-a302689-c2`. This yields
`(A258547 k : ℤ) = 16 * 2 ^ k - 4 * k - 12`, from which `a n = A258547 (n - 4)` holds for
all `n > 4` and `a n ≠ A258547 (n - 5)` holds for all `n > 5`.
-/

namespace OMA.P_oeis_a302689_c3

open OMA.S_oeis_a302689_c3

abbrev Diag := Fin 2 × Fin 2

def weight (p : Diag) : ℕ := p.1.val + p.2.val

/-- Bijection rearranging a `(k + 1) × 2` binary array into its two unconstrained corners
`(x 0 1, x (Fin.last k) 0)` and its `k` NW-SE diagonal pairs `(x i.castSucc 0, x i.succ 1)`. -/
def arrayEquiv (k : ℕ) :
    (Fin (k + 1) → Fin (1 + 1) → Fin 2) ≃ (Fin 2 × Fin 2) × (Fin k → Diag) where
  toFun x := ((x 0 1, x (Fin.last k) 0), fun i => (x i.castSucc 0, x i.succ 1))
  invFun := fun ((tr, bl), d) r c =>
    if c = 0 then Fin.lastCases bl (fun i => (d i).1) r
    else Fin.cases tr (fun i => (d i).2) r
  left_inv x := by
    funext r c
    fin_cases c
    · change Fin.lastCases (x (Fin.last k) 0) (fun i => x i.castSucc 0) r = x r 0
      refine Fin.lastCases ?_ ?_ r <;> simp
    · change Fin.cases (x 0 1) (fun i => x i.succ 1) r = x r 1
      refine Fin.cases ?_ ?_ r <;> simp
  right_inv := by
    rintro ⟨⟨tr, bl⟩, d⟩
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => Prod.ext ?_ ?_) <;> simp

/-- A length-`k` sequence of diagonal pairs whose weights are bounded below by `b` and
nondecreasing. -/
abbrev NondecFrom (k b : ℕ) (d : Fin k → Diag) : Prop :=
  (∀ i : Fin k, b ≤ weight (d i)) ∧
  (∀ i₁ i₂ : Fin k, i₁ ≤ i₂ → weight (d i₁) ≤ weight (d i₂))

lemma good_iff {k : ℕ} (x : Fin (k + 1) → Fin (1 + 1) → Fin 2) :
    Good x ↔ NondecFrom k 0 (arrayEquiv k x).2 := by
  constructor
  · intro ⟨_, hv⟩
    refine ⟨fun _ => Nat.zero_le _, fun i₁ i₂ hle => ?_⟩
    have h := hv 0 i₁ i₂ hle
    have h0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    have h1 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    simp only [diagSum, h0, h1] at h
    simp only [arrayEquiv, weight]
    exact_mod_cast h
  · intro ⟨_, hm⟩
    refine ⟨fun i j₁ j₂ _ => ?_, fun j i₁ i₂ hle => ?_⟩
    · rw [Subsingleton.elim j₁ j₂]
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      have h := hm i₁ i₂ hle
      have h0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      have h1 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
      simp only [diagSum, h0, h1]
      simp only [arrayEquiv, weight] at h
      exact_mod_cast h

/-- Number of length-`k` diagonal sequences with weights at least `b` and nondecreasing. -/
def count (k b : ℕ) : ℕ :=
  (Finset.univ.filter (fun d : Fin k → Diag => NondecFrom k b d)).card

lemma A258547_eq (k : ℕ) : A258547 k = 4 * count k 0 := by
  unfold A258547 hardin count
  have h1 :
      (Finset.univ.filter (fun x : Fin (k + 1) → Fin (1 + 1) → Fin 2 => Good x)).card =
      (Finset.univ.filter (fun p : (Fin 2 × Fin 2) × (Fin k → Diag) => NondecFrom k 0 p.2)).card := by
    refine Finset.card_bij (fun x _ => arrayEquiv k x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (good_iff x).mp hx
    · intro x₁ _ x₂ _ h
      exact (arrayEquiv k).injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(arrayEquiv k).symm p, ?_, (arrayEquiv k).apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [good_iff, (arrayEquiv k).apply_symm_apply p]
      exact hp
  rw [h1]
  have h2 :
      Finset.univ.filter (fun p : (Fin 2 × Fin 2) × (Fin k → Diag) => NondecFrom k 0 p.2) =
      (Finset.univ : Finset (Fin 2 × Fin 2)) ×ˢ
        Finset.univ.filter (fun d : Fin k → Diag => NondecFrom k 0 d) := by
    ext ⟨c, d⟩
    simp
  rw [h2, Finset.card_product]
  simp

lemma nondecFrom_cons_iff {k b : ℕ} (p : Diag) (d : Fin k → Diag) :
    NondecFrom (k + 1) b (Fin.cons p d) ↔
    b ≤ weight p ∧ NondecFrom k (weight p) d := by
  constructor
  · rintro ⟨hb, hm⟩
    refine ⟨by simpa using hb 0, fun i => ?_, fun i₁ i₂ hle => ?_⟩
    · have h := hm 0 i.succ (Fin.zero_le _)
      simpa using h
    · have h := hm i₁.succ i₂.succ (Fin.succ_le_succ_iff.mpr hle)
      simpa using h
  · rintro ⟨hbp, hbd, hm⟩
    refine ⟨fun i => ?_, fun i₁ i₂ hle => ?_⟩
    · cases i using Fin.cases with
      | zero => simpa using hbp
      | succ j => simpa using le_trans hbp (hbd j)
    · cases i₁ using Fin.cases with
      | zero =>
        cases i₂ using Fin.cases with
        | zero => simp
        | succ j₂ => simpa using hbd j₂
      | succ j₁ =>
        cases i₂ using Fin.cases with
        | zero => exact absurd hle (by simp)
        | succ j₂ => simpa using hm j₁ j₂ (Fin.succ_le_succ_iff.mp hle)

lemma count_succ (k b : ℕ) :
    (count (k + 1) b : ℤ) =
    ∑ p : Diag, if b ≤ weight p then (count k (weight p) : ℤ) else 0 := by
  have hnat :
      count (k + 1) b = ∑ p : Diag, if b ≤ weight p then count k (weight p) else 0 := by
    unfold count
    have hcard :
        (Finset.univ.filter (fun d : Fin (k + 1) → Diag => NondecFrom (k + 1) b d)).card =
        (Finset.univ.filter (fun q : Diag × (Fin k → Diag) =>
          b ≤ weight q.1 ∧ NondecFrom k (weight q.1) q.2)).card := by
      refine Finset.card_bij
        (fun d _ => (Fin.consEquiv (fun _ : Fin (k + 1) => Diag)).symm d) ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        have hcons : Fin.cons (d 0) (Fin.tail d) = d := Fin.cons_self_tail d
        change b ≤ weight (d 0) ∧ NondecFrom k (weight (d 0)) (Fin.tail d)
        rw [← nondecFrom_cons_iff, hcons]
        exact hd
      · intro d₁ _ d₂ _ h
        exact (Fin.consEquiv (fun _ : Fin (k + 1) => Diag)).symm.injective h
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨Fin.cons q.1 q.2, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (nondecFrom_cons_iff q.1 q.2).mpr hq
        · ext <;> simp [Fin.consEquiv]
    rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : b ≤ weight p
    · rw [if_pos hp, Finset.card_filter]
      simp only [hp, true_and]
    · simp [hp]
  rw [hnat]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> rfl

lemma counts (k : ℕ) :
    (count k 0 : ℤ) = 4 * (2 : ℤ) ^ k - k - 3 ∧
    (count k 1 : ℤ) = 2 * (2 : ℤ) ^ k - 1 ∧
    (count k 2 : ℤ) = 1 := by
  induction k with
  | zero =>
    have h0 : ∀ b, count 0 b = 1 := fun b => by
      unfold count
      rw [Finset.filter_true_of_mem (fun _ _ => ⟨fun i => i.elim0, fun i => i.elim0⟩)]
      simp
    norm_num [h0]
  | succ k ih =>
    simp only [count_succ, Diag, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num [weight, ih.1, ih.2.1, ih.2.2, pow_succ]
    all_goals repeat' apply And.intro
    all_goals ring

lemma A258547_formula (k : ℕ) :
    (A258547 k : ℤ) = 16 * (2 : ℤ) ^ k - 4 * (k : ℤ) - 12 := by
  rw [A258547_eq]
  push_cast
  rw [(counts k).1]
  ring

end OMA.P_oeis_a302689_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a302689_c3.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
    rw [Nat.add_sub_cancel_left, OMA.P_oeis_a302689_c3.A258547_formula]
    unfold OMA.S_oeis_a302689_c3.a
    push_cast
    rw [pow_add]
    ring
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ n by omega)
    rw [Nat.add_sub_cancel_left, OMA.P_oeis_a302689_c3.A258547_formula]
    unfold OMA.S_oeis_a302689_c3.a
    intro heq
    have hpow : (1 : ℤ) ≤ (2 : ℤ) ^ k := one_le_pow₀ (by norm_num)
    have hdiff : 16 * (2 : ℤ) ^ k - 4 = 0 := by
      have h0 : (4 + (2 : ℤ) ^ (5 + k) - 4 * ((5 + k : ℕ) : ℤ)) -
          (16 * (2 : ℤ) ^ k - 4 * (k : ℤ) - 12) = 0 := sub_eq_zero.mpr heq
      push_cast at h0
      rw [pow_add] at h0
      linarith
    linarith
