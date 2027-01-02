import OMAStatements.S_oeis_a097724_c3

/-!
The polynomial recurrence argument is adapted from oeis-a097724.
The direct path count is the count appearing in oeis-a097724-c2.
Evaluating at zero distinguishes the reversed coefficients in increasing basis
degree from the coefficients that give the shifted polynomial.
-/

namespace OMA.P_oeis_a097724_c3

open OMA.S_oeis_a097724_c3 Polynomial
/-- The sum of `u k X` over the end heights of the paths counted by `ends n h b`. -/
noncomputable def P (n h : ℕ) (b : Bool) : ℤ[X] := ((ends n h b).map (fun k => u k X)).sum

noncomputable def V (n : ℕ) : ℤ[X] := if n = 0 then 0 else u (n - 1) (X + 1)

noncomputable def W (h : ℕ) : ℤ[X] := if h = 0 then 0 else u (h - 1) X

lemma u_ss (n : ℕ) (x : ℤ[X]) : u (n + 1 + 1) x = x * u (n + 1) x - u n x := by rw [u]

lemma u0 (x : ℤ[X]) : u 0 x = 1 := by rw [u]

lemma u1 (x : ℤ[X]) : u 1 x = x := by rw [u]

lemma W0 : W 0 = 0 := by simp [W]

lemma Ws (j : ℕ) : W (j + 1) = u j X := by simp [W]

lemma Vs (n : ℕ) : V (n + 1) = u n (X + 1) := by simp [V]

lemma U_step (n : ℕ) : u (n + 1) (X + 1) = (X + 1) * u n (X + 1) - V n := by
  rcases n with _ | n
  · simp [u, V]
  · rw [u_ss]; simp [V]

lemma P_form (n : ℕ) : ∀ h, P n h false = u h X * u n (X + 1) ∧
    P n h true = u h X * u n (X + 1) - W h * V n := by
  induction n with
  | zero => intro h; simp [P, ends, u, V]
  | succ n ih =>
    intro h
    have U := U_step n
    rcases h with _ | j
    · obtain ⟨h0F, -⟩ := ih 0
      obtain ⟨-, h1T⟩ := ih 1
      have e0 : P (n + 1) 0 false = P n 0 false + P n 1 true := by
        simp [P, ends, List.map_append, List.sum_append]
      have e1 : P (n + 1) 0 true = P n 0 false + P n 1 true := by
        simp [P, ends, List.map_append, List.sum_append]
      rw [e0, e1, h0F, h1T, U, Ws, W0, u0, u1]
      constructor <;> ring
    · obtain ⟨hjF, -⟩ := ih j
      obtain ⟨hj1F, -⟩ := ih (j + 1)
      obtain ⟨-, hj2T⟩ := ih (j + 1 + 1)
      have e0 : P (n + 1) (j + 1) false = P n (j + 1) false + P n (j + 1 + 1) true + P n j false := by
        simp only [P, ends, List.map_append, List.sum_append]
      have e1 : P (n + 1) (j + 1) true = P n (j + 1) false + P n (j + 1 + 1) true := by
        simp [P, ends, List.map_append, List.sum_append]
      rw [e0, e1, hjF, hj1F, hj2T, U, u_ss, Ws, Ws, Vs]
      constructor <;> ring

lemma ends_le (n : ℕ) : ∀ h b, ∀ x ∈ ends n h b, x ≤ n + h := by
  induction n with
  | zero => intro h b x hx; simp [ends] at hx; omega
  | succ n ih =>
    intro h b x hx
    rcases h with _ | j <;> cases b <;> simp only [ends, List.mem_append] at hx <;>
      first
      | (rcases hx with (hx | hx) | hx
         · have := ih _ _ x hx; omega
         · have := ih _ _ x hx; omega
         · first | simp at hx | (have := ih _ _ x hx; omega))

lemma list_sum_eq (L : List ℕ) (f : ℕ → ℤ[X]) (N : ℕ) (hL : ∀ x ∈ L, x < N) :
    (L.map f).sum = ∑ k ∈ Finset.range N, (L.count k : ℤ[X]) * f k := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons, ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))]
    have hx : x ∈ Finset.range N := Finset.mem_range.mpr (hL x List.mem_cons_self)
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, if_pos hx]
    ring

lemma forward (n : ℕ) : u n (X+1) =
    ∑ k ∈ Finset.range (n+1), (T n k : ℤ[X]) * u k X := by
  have h := (P_form n 0).1
  simp only [u, one_mul] at h
  rw [← h, P, list_sum_eq _ _ (n + 1) (fun x hx => by have := ends_le n 0 false x hx; omega)]
  rfl

lemma reversed_fails :
    u 3 (X+1) ≠ ∑ k ∈ Finset.range 4, (T 3 (3-k) : ℤ[X]) * u k X := by
  intro eq
  have h := congrArg (eval (0 : ℤ)) eq
  norm_num [Finset.sum_range_succ, T, ends, List.count_cons, u] at h

def NoPeak {n : ℕ} (s : Fin n → Step) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → ¬ (s i = Step.U ∧ s j = Step.D)

def AllowedFirst {n : ℕ} (b : Bool) (s : Fin n → Step) : Prop :=
  ∀ i : Fin n, i.val = 0 → b = true → s i ≠ Step.D

def Walk (n h : ℕ) (b : Bool) (k : ℕ) :=
  {s : Fin n → Step // (∀ m ≤ n, 0 ≤ (h : ℤ) + height s m) ∧
    NoPeak s ∧ AllowedFirst b s ∧ (h : ℤ) + height s n = k}

private def stepHeight (h : ℕ) : Step → ℕ
  | .U => h+1
  | .H => h
  | .D => h-1

private def stepAllowed (h : ℕ) (b : Bool) (d : Step) : Prop :=
  d = .D → 0 < h ∧ b = false

private lemma height_zero {n : ℕ} (s : Fin n → Step) : height s 0 = 0 := by
  simp [height]

private lemma height_cons {n : ℕ} (d : Step) (s : Fin n → Step) (m : ℕ) :
    height (Fin.cons d s) (m+1) = d.rise + height s m := by
  simp [height, Fin.sum_univ_succ]

private lemma peak_cons {n : ℕ} (d : Step) (s : Fin n → Step) :
    NoPeak (Fin.cons d s) ↔ AllowedFirst (decide (d = .U)) s ∧ NoPeak s := by
  simp only [NoPeak, AllowedFirst, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ, Nat.succ.injEq, zero_add, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, hfront⟩, htail⟩
    exact ⟨fun i hi hd hs => hfront i (by omega) ⟨hd, hs⟩, fun i j hij => (htail i).2 j hij⟩
  · rintro ⟨hfront, htail⟩
    exact ⟨⟨by omega, fun i hi ⟨hd, hs⟩ => hfront i (by omega) hd hs⟩,
      fun i => ⟨by omega, fun j hij => htail i j hij⟩⟩

private lemma first_cons {n : ℕ} (b : Bool) (d : Step) (s : Fin n → Step) :
    AllowedFirst b (Fin.cons d s) ↔ (d = .D → b = false) := by
  cases b <;> cases d <;> simp [AllowedFirst]

private lemma stepHeight_cast {h : ℕ} {d : Step} (hd : d = .D → 0 < h) :
    (stepHeight h d : ℤ) = (h : ℤ) + d.rise := by
  cases d <;> simp [stepHeight, Step.rise] at *
  omega

private lemma walk_cons {n h k : ℕ} {b : Bool} (d : Step) (s : Fin n → Step) :
    ((∀ m ≤ n+1, 0 ≤ (h : ℤ) + height (Fin.cons d s) m) ∧
      NoPeak (Fin.cons d s) ∧ AllowedFirst b (Fin.cons d s) ∧
      (h : ℤ) + height (Fin.cons d s) (n+1) = k) ↔
    stepAllowed h b d ∧
      ((∀ m ≤ n, 0 ≤ (stepHeight h d : ℤ) + height s m) ∧
        NoPeak s ∧ AllowedFirst (decide (d = .U)) s ∧
        (stepHeight h d : ℤ) + height s n = k) := by
  rw [peak_cons, first_cons, height_cons]
  constructor
  · rintro ⟨hn, ⟨hf, hp⟩, hb, hk⟩
    have hd : d = .D → 0 < h := by
      intro he
      have hn1 := hn 1 (by omega)
      rw [height_cons d s 0, height_zero, he] at hn1
      simp [Step.rise] at hn1
      omega
    have hc := stepHeight_cast hd
    refine ⟨fun e => ⟨hd e, hb e⟩, ?_, hp, hf, ?_⟩
    · intro m hm
      have hm' := hn (m+1) (by omega)
      rw [height_cons] at hm'
      omega
    · omega
  · rintro ⟨hd, hn, hp, hf, hk⟩
    have hc := stepHeight_cast (fun e => (hd e).1)
    refine ⟨?_, ⟨hf, hp⟩, fun e => (hd e).2, ?_⟩
    · intro m hm
      cases m with
      | zero => simp [height_zero]
      | succ m =>
        have hm' := hn m (by omega)
        rw [height_cons]
        omega
    · omega

private instance : Fintype Step :=
  ⟨{.H, .U, .D}, by intro d; cases d <;> simp⟩

private abbrev Branch (n h : ℕ) (b : Bool) (k : ℕ) (d : Step) :=
  {s : Fin n → Step // stepAllowed h b d ∧
    ((∀ m ≤ n, 0 ≤ (stepHeight h d : ℤ) + height s m) ∧
      NoPeak s ∧ AllowedFirst (decide (d = .U)) s ∧
      (stepHeight h d : ℤ) + height s n = k)}

private def splitWalk (n h : ℕ) (b : Bool) (k : ℕ) :
    Walk (n+1) h b k ≃ Σ d : Step, Branch n h b k d where
  toFun w := ⟨w.val 0, ⟨Fin.tail w.val, (walk_cons _ _).mp (by
    rw [Fin.cons_self_tail]
    exact w.property)⟩⟩
  invFun w := ⟨Fin.cons w.1 w.2.val, (walk_cons _ _).mpr w.2.property⟩
  left_inv w := Subtype.ext (Fin.cons_self_tail w.val)
  right_inv := by
    rintro ⟨d, s⟩
    apply Sigma.ext
    · change Fin.cons (α := fun _ : Fin (n+1) => Step) d s.val 0 = d
      simp
    · apply heq_of_eq
      apply Subtype.ext
      change Fin.tail (α := fun _ : Fin (n+1) => Step) (Fin.cons d s.val) = s.val
      simp

private lemma branchCard {n h k : ℕ} {b : Bool} {d : Step} (hd : stepAllowed h b d) :
    Nat.card (Branch n h b k d) =
      Nat.card (Walk n (stepHeight h d) (decide (d = .U)) k) := by
  exact Nat.card_congr {
    toFun := fun s => ⟨s.val, s.property.2⟩
    invFun := fun s => ⟨s.val, hd, s.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private lemma branchCard_zero {n h k : ℕ} {b : Bool} {d : Step}
    (hd : ¬ stepAllowed h b d) : Nat.card (Branch n h b k d) = 0 := by
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun s => hd s.property.1⟩)

private lemma cardWalk_zero (h : ℕ) (b : Bool) (k : ℕ) :
    Nat.card (Walk 0 h b k) = ([h] : List ℕ).count k := by
  have geom (s : Fin 0 → Step) :
      ((∀ m ≤ 0, 0 ≤ (h : ℤ) + height s m) ∧ NoPeak s ∧ AllowedFirst b s ∧
        (h : ℤ) + height s 0 = k) ↔ h = k := by
    simp [height, NoPeak, AllowedFirst]
  by_cases hk : h = k
  · have : Nonempty (Walk 0 h b k) := ⟨⟨Fin.elim0, (geom _).mpr hk⟩⟩
    have : Subsingleton (Walk 0 h b k) :=
      ⟨fun a b => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    simpa [hk] using (Nat.card_unique (α := Walk 0 h b k))
  · have hz : Nat.card (Walk 0 h b k) = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun s => hk ((geom s.val).mp s.property)⟩)
    simpa [hk, Ne.symm hk] using hz

lemma walkCard (n h : ℕ) (b : Bool) (k : ℕ) :
    Nat.card (Walk n h b k) = (ends n h b).count k := by
  induction n generalizing h b with
  | zero => exact cardWalk_zero h b k
  | succ n ih =>
    have allowedH : stepAllowed h b .H := by simp [stepAllowed]
    have allowedU : stepAllowed h b .U := by simp [stepAllowed]
    rw [Nat.card_congr (splitWalk n h b k), Nat.card_sigma]
    have sumStep (f : Step → ℕ) : ∑ d, f d = f .H + f .U + f .D := by
      have univStep : (Finset.univ : Finset Step) = {.H, .U, .D} := rfl
      rw [univStep, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, add_assoc]
    rw [sumStep]
    rw [branchCard allowedH, branchCard allowedU, ih, ih]
    have down (j : ℕ) : stepAllowed (j+1) false .D := by simp [stepAllowed]
    cases h with
    | zero =>
      rw [branchCard_zero (by simp [stepAllowed] : ¬ stepAllowed 0 b .D)]
      cases b <;> simp [ends, stepHeight]
    | succ h =>
      cases b with
      | false =>
        rw [branchCard (down h), ih]
        simp [ends, stepHeight, add_assoc]
      | true =>
        rw [branchCard_zero (by simp [stepAllowed] : ¬ stepAllowed (h+1) true .D)]
        simp [ends, stepHeight, add_assoc]

lemma count_eq (n k : ℕ) : count n k = T n k := by
  unfold count T
  rw [← walkCard]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro s
  simp [NoPeak, AllowedFirst]

end OMA.P_oeis_a097724_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a097724_c3.main :=
  ⟨OMA.P_oeis_a097724_c3.count_eq, OMA.P_oeis_a097724_c3.forward,
    OMA.P_oeis_a097724_c3.reversed_fails⟩
