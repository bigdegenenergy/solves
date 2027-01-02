import OMAStatements.S_mo_507023_c3

/-!
Proof for mo-507023-c3.

The uniform O(1/n) upper bound in Part 1 reuses the deterministic-envelope and
exponential-moment lemmas from mo-507023-c2.
Part 2 proves the explicit lower bound 1 / n^2 - q^(n - 1) / q^m for all m and n >= 1
via an independent set in the trajectory conflict graph on aperiodic starting contexts,
Caro-Wei, an exact finite counting bound on pairwise context collisions, and
Cauchy-Schwarz.
Part 3 refutes any exponential upper bound C * rho^n (0 <= rho < 1) on the limsup as
m tends to infinity directly from Part 2.
-/

open OMA.S_mo_507023_c3 Real Finset

namespace OMA.P_mo_507023_c3

section UpperBound

variable {q m n : ℕ}

abbrev Policy (q m : ℕ) := Word q m → Fin q

noncomputable def w (a b : Fin q) : ℝ := 1 / 2 + if b = a then 1 / 2 else 0

noncomputable def env (f : Policy q m) : {n : ℕ} → Word q m → Word q n → ℝ
  | 0, _, _ => 1
  | n + 1, x, y => w (f x) (y 0) * env f (n := n) (shift x (y 0)) (Fin.tail y)

lemma range_env (f : Policy q m) (x : Word q m) (y : Word q n) :
    0 ≤ env f x y ∧ env f x y ≤ 1 := by
  induction n generalizing x with
  | zero => simp [env]
  | succ n ih =>
    rw [env]
    have h := ih (shift x (y 0)) (Fin.tail y)
    unfold w
    split <;> constructor <;> linarith

lemma dominates [NeZero q] (P : Kernel q m) :
    ∃ f : Policy q m, ∀ x : Word q m, ∀ y : Word q n, pathProb P x y ≤ env f x y := by
  choose f _ hf using fun x => exists_max_image univ (P.prob x) univ_nonempty
  have hw (x : Word q m) (a : Fin q) : P.prob x a ≤ w (f x) a := by
    unfold w
    split
    · have h := single_le_sum (f := P.prob x) (fun b _ => P.nonneg x b) (mem_univ a)
      linarith [P.row_sum x]
    · rename_i ha
      have h := sum_le_sum_of_subset_of_nonneg (f := P.prob x)
        (subset_univ ({a, f x} : Finset (Fin q))) (fun b _ _ => P.nonneg x b)
      rw [sum_pair ha, P.row_sum] at h
      linarith [hf x a (mem_univ a)]
  refine ⟨f, ?_⟩
  intro x y
  induction n generalizing x with
  | zero => simp [pathProb, env]
  | succ n ih =>
    rw [pathProb, env]
    exact (mul_le_mul_of_nonneg_left (ih _ _) (P.nonneg _ _)).trans
      (mul_le_mul_of_nonneg_right (hw _ _) (range_env _ _ _).1)

lemma mass (hq : 2 ≤ q) (f : Policy q m) (x : Word q m) (n : ℕ) :
    (∑ y : Word q n, env f x y) ≤ (3 / 4 * (q : ℝ)) ^ n := by
  induction n generalizing x with
  | zero => simp [env, Word]
  | succ n ih =>
    let e := Fin.consEquiv (n := n) (fun _ => Fin q)
    rw [← e.sum_comp (env f x), Fintype.sum_prod_type]
    have hr : ∑ a : Fin q, w (f x) a ≤ 3 / 4 * (q : ℝ) := by
      simp [w, sum_add_distrib]
      linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
    calc
      _ ≤ ∑ a : Fin q, w (f x) a * (3 / 4 * (q : ℝ)) ^ n := by
        apply sum_le_sum
        intro a _
        change (∑ y : Word q n, env f x (Fin.cons a y)) ≤ _
        simp only [env, Fin.cons_zero, Fin.tail_cons, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (ih _) (by unfold w; split <;> norm_num)
      _ ≤ _ := by
        rw [← sum_mul, pow_succ']
        exact mul_le_mul_of_nonneg_right hr (by positivity)

noncomputable def t (n : ℕ) : ℝ := (n : ℝ) * log (4 / 3)

lemma moment (hq : 2 ≤ q) (f : Policy q m) (x : Word q m) (n : ℕ) :
    (∑ y : Word q n, exp (t n * env f x y)) ≤ 2 * (Fintype.card (Word q n) : ℝ) := by
  calc
    _ ≤ ∑ y : Word q n, (exp (t n) * env f x y + 1) := by
      apply sum_le_sum
      intro y _
      obtain ⟨ha, hb⟩ := range_env f x y
      have h := convexOn_exp.2 (Set.mem_univ (t n)) (Set.mem_univ 0)
        ha (sub_nonneg.mpr hb) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
      rw [mul_comm (t n)]
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
      have h := mul_le_mul_of_nonneg_left (mass hq f x n) (exp_pos (t n)).le
      have he : exp (t n) * (3 / 4 * (q : ℝ)) ^ n = (Fintype.card (Word q n) : ℝ) := by
        rw [t, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 4 / 3), ← mul_pow]
        simp [Word, show (4 : ℝ) / 3 * (3 / 4 * q) = q by ring]
      rw [he] at h
      linarith

lemma hasKernel (q m : ℕ) [NeZero q] : Nonempty (Kernel q m) :=
  ⟨⟨fun _ a => if a = 0 then 1 else 0, by intros; split <;> norm_num, by simp⟩⟩

lemma best [NeZero q] (Y : Targets q m n) :
    ∃ f : Policy q m, optimalScore Y * (Fintype.card (Word q m) : ℝ) ≤
      ∑ x, env f x (Y x) := by
  let := hasKernel q m
  obtain ⟨f, _, hf⟩ := exists_max_image univ
    (fun g : Policy q m => ∑ x, env g x (Y x)) univ_nonempty
  refine ⟨f, (le_div_iff₀ (by positivity : (0 : ℝ) < Fintype.card (Word q m))).mp ?_⟩
  apply ciSup_le
  intro P
  obtain ⟨g, hg⟩ := dominates (n := n) P
  exact div_le_div_of_nonneg_right
    ((sum_le_sum (fun x _ => hg x (Y x))).trans (hf g (mem_univ g))) (by positivity)

lemma total [NeZero q] (hq : 2 ≤ q) (m n : ℕ) :
    (∑ Y : Targets q m n, exp (t n * (optimalScore Y * Fintype.card (Word q m)))) ≤
      (Fintype.card (Targets q m n) : ℝ) *
        exp ((Fintype.card (Word q m) : ℝ) * log (2 * (q : ℝ))) := by
  let A (f : Policy q m) (x : Word q m) (y : Word q n) := exp (t n * env f x y)
  have ht : 0 ≤ t n := mul_nonneg (by positivity) (log_nonneg (by norm_num))
  calc
    _ ≤ ∑ Y : Targets q m n, ∑ f : Policy q m, ∏ x, A f x (Y x) := by
      apply sum_le_sum
      intro Y _
      obtain ⟨f, hf⟩ := best Y
      have h := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hf ht)
      rw [mul_sum, exp_sum] at h
      exact h.trans (single_le_sum (f := fun g : Policy q m => ∏ x, A g x (Y x))
        (fun g _ => prod_nonneg fun _ _ => (exp_pos _).le) (mem_univ f))
    _ ≤ ∑ _f : Policy q m, (2 * (Fintype.card (Word q n) : ℝ)) ^ Fintype.card (Word q m) := by
      rw [sum_comm]
      apply sum_le_sum
      intro f _
      rw [← Fintype.prod_sum (κ := fun _ : Word q m => Word q n) (A f)]
      exact (prod_le_prod (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
        (fun x _ => moment hq f x n)).trans (by simp)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, exp_nat_mul, exp_log (by positivity)]
      simp only [Policy, Targets, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_pow]
      ring

lemma avgBound [NeZero q] (hq : 2 ≤ q) (m n : ℕ) :
    t n * expectedScore q m n ≤ log (2 * (q : ℝ)) := by
  let N : ℝ := Fintype.card (Word q m)
  let L := log (2 * (q : ℝ))
  let D : ℝ := Fintype.card (Targets q m n)
  have hN : 0 < N := by unfold N; positivity
  have hD : 0 < D := by unfold D; positivity
  have h : (∑ Y : Targets q m n, (t n * (optimalScore Y * N) - N * L + 1)) ≤ D := by
    apply le_of_mul_le_mul_right _ (exp_pos (N * L))
    rw [sum_mul]
    refine le_trans (sum_le_sum ?_) (total hq m n)
    intro Y _
    refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans ?_
    rw [← exp_add, sub_add_cancel]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, sum_const,
    card_univ, nsmul_eq_mul, nsmul_eq_mul] at h
  change t n * ((∑ Y : Targets q m n, optimalScore Y) / D) ≤ L
  rw [← mul_div_assoc, div_le_iff₀ hD]
  apply le_of_mul_le_mul_right _ hN
  unfold D
  linarith

lemma upper_bound (hq : 2 ≤ q) :
    ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, (n : ℝ) * expectedScore q m n ≤ K := by
  let _ : NeZero q := ⟨by omega⟩
  let K := log (2 * (q : ℝ)) / log (4 / 3)
  have hlog : 0 < log (4 / 3) := log_pos (by norm_num)
  have hK : 0 < K := div_pos (log_pos (by
    linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq])) hlog
  refine ⟨K, hK, fun m n => ?_⟩
  apply (le_div_iff₀ hlog).mpr
  have h := avgBound hq m n
  unfold t at h
  linarith

end UpperBound

section LowerBound

open scoped Classical

variable {q m n : ℕ}

lemma pathProb_nonneg (P : Kernel q m) (x : Word q m) (y : Word q n) :
    0 ≤ pathProb P x y := by
  induction n generalizing x with
  | zero => simp [pathProb]
  | succ n ih =>
    rw [pathProb]
    exact mul_nonneg (P.nonneg _ _) (ih _ _)

lemma pathProb_le_one (P : Kernel q m) (x : Word q m) (y : Word q n) :
    pathProb P x y ≤ 1 := by
  induction n generalizing x with
  | zero => simp [pathProb]
  | succ n ih =>
    rw [pathProb]
    have hprob : P.prob x (y 0) ≤ 1 := by
      have h := single_le_sum (f := P.prob x) (fun a _ => P.nonneg x a) (mem_univ (y 0))
      linarith [P.row_sum x]
    calc
      P.prob x (y 0) * pathProb P (shift x (y 0)) (Fin.tail y)
          ≤ 1 * 1 := mul_le_mul hprob (ih _ _) (pathProb_nonneg P _ _) zero_le_one
      _ = 1 := one_mul 1

lemma kernelScore_nonneg [NeZero q] (P : Kernel q m) (Y : Targets q m n) :
    0 ≤ kernelScore P Y :=
  div_nonneg (sum_nonneg fun x _ => pathProb_nonneg P x (Y x)) (by positivity)

lemma kernelScore_le_one [NeZero q] (P : Kernel q m) (Y : Targets q m n) :
    kernelScore P Y ≤ 1 := by
  unfold kernelScore
  rw [div_le_one (by positivity)]
  calc
    ∑ x : Word q m, pathProb P x (Y x) ≤ ∑ _x : Word q m, (1 : ℝ) :=
      sum_le_sum fun x _ => pathProb_le_one P x (Y x)
    _ = (Fintype.card (Word q m) : ℝ) := by simp

lemma optimalScore_ge [NeZero q] (P : Kernel q m) (Y : Targets q m n) :
    kernelScore P Y ≤ optimalScore Y :=
  le_ciSup (f := fun P : Kernel q m => kernelScore P Y)
    ⟨1, by rintro _ ⟨P', rfl⟩; exact kernelScore_le_one P' Y⟩ P

lemma optimalScore_nonneg [NeZero q] (Y : Targets q m n) :
    0 ≤ optimalScore Y := by
  obtain ⟨P⟩ := hasKernel q m
  exact (kernelScore_nonneg P Y).trans (optimalScore_ge P Y)

lemma expectedScore_nonneg (q m n : ℕ) [NeZero q] :
    0 ≤ expectedScore q m n :=
  div_nonneg (sum_nonneg fun Y _ => optimalScore_nonneg Y) (by positivity)

/-- Context before emission `i` along starting word `x` and target `y`. -/
def ctx {q m n : ℕ} (x : Word q m) (y : Word q n) : ℕ → Word q m
  | 0 => x
  | i + 1 => if h : i < n then shift (ctx x y i) (y ⟨i, h⟩) else ctx x y i

lemma ctx_succ {q m n : ℕ} (x : Word q m) (y : Word q (n + 1)) (i : ℕ) (hi : i ≤ n) :
    ctx (shift x (y 0)) (Fin.tail y) i = ctx x y (i + 1) := by
  induction i with
  | zero =>
    simp [ctx]
  | succ i ih =>
    have hi' : i < n := by omega
    have hi'' : i + 1 < n + 1 := by omega
    simp only [ctx, hi', hi'', dite_true]
    rw [ih (by omega)]
    rfl

lemma pathProb_eq_prod {q m n : ℕ} (P : Kernel q m) (x : Word q m) (y : Word q n) :
    pathProb P x y = ∏ i : Fin n, P.prob (ctx x y i.val) (y i) := by
  induction n generalizing x with
  | zero => simp [pathProb]
  | succ n ih =>
    rw [pathProb, ih, Fin.prod_univ_succ]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [ctx_succ x y i.val (by omega)]
    rfl

def concatWord [NeZero q] {m n : ℕ} (x : Word q m) (y : Word q n) (k : ℕ) : Fin q :=
  if h1 : k < m then x ⟨k, h1⟩
  else if h2 : k - m < n then y ⟨k - m, h2⟩
  else 0

lemma ctx_apply [NeZero q] (x : Word q m) (y : Word q n) :
    ∀ i ≤ n, ∀ r : Fin m, ctx x y i r = concatWord x y (r.val + i) := by
  intro i
  induction i with
  | zero =>
    intro _ r
    simp [ctx, concatWord, r.isLt]
  | succ i ih =>
    intro hi r
    have hin : i < n := by omega
    simp only [ctx, hin, dite_true, shift]
    split_ifs with h1
    · rw [ih (by omega) ⟨r.val + 1, h1⟩]
      congr 1
      dsimp
      omega
    · simp only [concatWord]
      have h2 : ¬ (r.val + (i + 1) < m) := by omega
      have h3 : r.val + (i + 1) - m < n := by omega
      rw [dif_neg h2, dif_pos h3]
      congr 2
      omega

def IsGood (n : ℕ) (x : Word q m) : Prop :=
  ∀ i j : Fin n, ∀ hij : i < j, ∃ r : ℕ, ∃ h : r + j.val < m,
    x ⟨r + i.val, by have : i.val < j.val := hij; omega⟩ ≠ x ⟨r + j.val, h⟩

lemma ctx_inj_of_good [NeZero q] {x : Word q m} (hx : IsGood n x) (y : Word q n) :
    Function.Injective (fun i : Fin n => ctx x y i.val) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne hne
  rcases hlt_or with hlt | hlt
  · obtain ⟨r, hr, hne_x⟩ := hx i j hlt
    have heq := congrFun hij ⟨r, by omega⟩
    rw [ctx_apply x y i.val (by omega), ctx_apply x y j.val (by omega)] at heq
    simp only [concatWord, show r + i.val < m by omega, hr, dite_true] at heq
    exact hne_x heq
  · obtain ⟨r, hr, hne_x⟩ := hx j i hlt
    have heq := congrFun hij.symm ⟨r, by omega⟩
    rw [ctx_apply x y j.val (by omega), ctx_apply x y i.val (by omega)] at heq
    simp only [concatWord, show r + j.val < m by omega, hr, dite_true] at heq
    exact hne_x heq

def BadPair (i j : Fin n) (x : Word q m) : Prop :=
  ∀ r : ℕ, ∀ h1 : r + i.val < m, ∀ h2 : r + j.val < m, x ⟨r + i.val, h1⟩ = x ⟨r + j.val, h2⟩

lemma card_badPair_le (hq : 2 ≤ q) (hnm : n ≤ m) (i j : Fin n) (hij : i < j) :
    (univ.filter (fun x : Word q m => BadPair i j x)).card ≤ q ^ (n - 1) := by
  have hij' : i.val < j.val := hij
  let F : Word q m → Word q j.val := fun x k => x ⟨k.val, by omega⟩
  have hinj : Set.InjOn F (univ.filter (fun x : Word q m => BadPair i j x) : Set (Word q m)) := by
    intro x hx x' hx' hF
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
    have hkey : ∀ k (hk : k < m), x ⟨k, hk⟩ = x' ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        by_cases hkj : k < j.val
        · exact congrFun hF ⟨k, hkj⟩
        · have hr1 : k - j.val + i.val < m := by omega
          have hr2 : k - j.val + j.val < m := by omega
          have h1 := hx (k - j.val) hr1 hr2
          have h2 := hx' (k - j.val) hr1 hr2
          have hk1 : (⟨k - j.val + j.val, hr2⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
          rw [hk1] at h1 h2
          rw [← h1, ← h2]
          exact ih (k - j.val + i.val) (by omega) hr1
    funext k
    exact hkey k.val k.isLt
  have hcard := card_le_card_of_injOn F (fun _ _ => mem_univ _) hinj
  calc
    (univ.filter (fun x : Word q m => BadPair i j x)).card
        ≤ (univ : Finset (Word q j.val)).card := hcard
    _ = q ^ j.val := by simp [Word]
    _ ≤ q ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)

lemma card_bad_le (hq : 2 ≤ q) (hnm : n ≤ m) :
    (univ.filter (fun x : Word q m => ¬ IsGood n x)).card ≤ n ^ 2 * q ^ (n - 1) := by
  let P := (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  have hsub : univ.filter (fun x : Word q m => ¬ IsGood n x) ⊆
      P.biUnion (fun p => univ.filter (fun x : Word q m => BadPair p.1 p.2 x)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and, IsGood, not_forall, not_exists] at hx
    obtain ⟨i, j, hij, hbad⟩ := hx
    simp only [mem_biUnion, P, mem_filter, mem_univ, true_and]
    refine ⟨(i, j), hij, fun r _ h2 => ?_⟩
    exact Classical.not_not.mp (hbad r h2)
  calc
    (univ.filter (fun x : Word q m => ¬ IsGood n x)).card
        ≤ (P.biUnion (fun p => univ.filter (fun x : Word q m => BadPair p.1 p.2 x))).card :=
      card_le_card hsub
    _ ≤ ∑ p ∈ P, (univ.filter (fun x : Word q m => BadPair p.1 p.2 x)).card :=
      card_biUnion_le
    _ ≤ ∑ _p ∈ P, q ^ (n - 1) := by
      apply sum_le_sum
      intro p hp
      simp only [P, mem_filter, mem_univ, true_and] at hp
      exact card_badPair_le hq hnm p.1 p.2 hp
    _ = P.card * q ^ (n - 1) := by simp
    _ ≤ (univ : Finset (Fin n × Fin n)).card * q ^ (n - 1) :=
      Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
    _ = n ^ 2 * q ^ (n - 1) := by simp [sq]

lemma caro_wei {α : Type*} [DecidableEq α] (adj : α → α → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u) :
    ∀ V : Finset α, ∃ I ⊆ V,
      (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧
      ∑ v ∈ V, (1 : ℝ) / (((V.filter (adj v)).card : ℝ) + 1) ≤ (I.card : ℝ) := by
  intro V
  induction hcard : V.card using Nat.strong_induction_on generalizing V with
  | _ k ih =>
    by_cases hV : V.Nonempty
    · obtain ⟨v, hvV, hmin⟩ := exists_min_image V (fun u => (V.filter (adj u)).card) hV
      let N := insert v (V.filter (adj v))
      let V' := V \ N
      have hNV : N ⊆ V := by
        intro u hu
        simp only [N, mem_insert, mem_filter] at hu
        rcases hu with rfl | ⟨huV, _⟩
        · exact hvV
        · exact huV
      have hvN : v ∈ N := mem_insert_self v _
      have hvV' : v ∉ V' := by simp [V', hvN]
      have hV'lt : V'.card < k := by
        rw [← hcard]
        exact card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun heq => hvV' (heq ▸ hvV)⟩)
      obtain ⟨I', hI'sub, hI'ind, hI'sum⟩ := ih V'.card hV'lt V' rfl
      refine ⟨insert v I', insert_subset hvV (hI'sub.trans sdiff_subset), ?_, ?_⟩
      · intro u hu w hw
        simp only [mem_insert] at hu hw
        rcases hu with hu | hu' <;> rcases hw with hw | hw'
        · rw [hu, hw]; exact hirr v
        · rw [hu]
          have hwV' := hI'sub hw'
          simp only [V', N, mem_sdiff, mem_insert, mem_filter, not_or, not_and] at hwV'
          exact hwV'.2.2 hwV'.1
        · rw [hw]
          have huV' := hI'sub hu'
          simp only [V', N, mem_sdiff, mem_insert, mem_filter, not_or, not_and] at huV'
          intro hadj
          exact huV'.2.2 huV'.1 (hsym u v hadj)
        · exact hI'ind u hu' w hw'
      · have hdisj : Disjoint V' N := disjoint_sdiff_self_left
        have hunion : V' ∪ N = V := sdiff_union_of_subset hNV
        have hv_not_adj : v ∉ V.filter (adj v) := by simp [hirr v]
        have hNcard : (N.card : ℝ) = ((V.filter (adj v)).card : ℝ) + 1 := by
          simp [N, card_insert_of_notMem hv_not_adj]
        have hsumN : ∑ u ∈ N, (1 : ℝ) / (((V.filter (adj u)).card : ℝ) + 1) ≤ 1 := by
          calc
            ∑ u ∈ N, (1 : ℝ) / (((V.filter (adj u)).card : ℝ) + 1)
                ≤ ∑ _u ∈ N, (1 : ℝ) / (((V.filter (adj v)).card : ℝ) + 1) := by
              apply sum_le_sum
              intro u hu
              have hle : ((V.filter (adj v)).card : ℝ) + 1 ≤ ((V.filter (adj u)).card : ℝ) + 1 := by
                exact_mod_cast Nat.succ_le_succ (hmin u (hNV hu))
              exact one_div_le_one_div_of_le (by positivity) hle
            _ = (N.card : ℝ) * ((1 : ℝ) / (((V.filter (adj v)).card : ℝ) + 1)) := by
              simp [nsmul_eq_mul]
            _ = 1 := by
              rw [hNcard]
              field_simp
        have hsumV' : ∑ w ∈ V', (1 : ℝ) / (((V.filter (adj w)).card : ℝ) + 1) ≤ (I'.card : ℝ) := by
          refine le_trans (sum_le_sum ?_) hI'sum
          intro w _
          have hsub : V'.filter (adj w) ⊆ V.filter (adj w) :=
            filter_subset_filter _ sdiff_subset
          have hle : ((V'.filter (adj w)).card : ℝ) + 1 ≤ ((V.filter (adj w)).card : ℝ) + 1 := by
            exact_mod_cast Nat.succ_le_succ (card_le_card hsub)
          exact one_div_le_one_div_of_le (by positivity) hle
        have hv_not_I' : v ∉ I' := fun h => hvV' (hI'sub h)
        have hsplit : ∑ u ∈ V, (1 : ℝ) / (((V.filter (adj u)).card : ℝ) + 1) =
            ∑ w ∈ V', (1 : ℝ) / (((V.filter (adj w)).card : ℝ) + 1) +
            ∑ u ∈ N, (1 : ℝ) / (((V.filter (adj u)).card : ℝ) + 1) := by
          rw [← sum_union hdisj, hunion]
        rw [hsplit, card_insert_of_notMem hv_not_I', Nat.cast_add, Nat.cast_one]
        linarith
    · rw [not_nonempty_iff_eq_empty] at hV
      subst hV
      exact ⟨∅, Subset.rfl, by simp, by simp⟩

def conflict (Y : Targets q m n) (x x' : Word q m) : Prop :=
  x ≠ x' ∧ ∃ i j : Fin n, ctx x (Y x) i.val = ctx x' (Y x') j.val

noncomputable def detKernel [NeZero q] (f : Policy q m) : Kernel q m where
  prob z a := if a = f z then 1 else 0
  nonneg _ _ := by split_ifs <;> norm_num
  row_sum _ := by simp

noncomputable def policyOf [NeZero q] (Y : Targets q m n) (I : Finset (Word q m))
    (z : Word q m) : Fin q :=
  if h : ∃ p : Word q m × Fin n, p.1 ∈ I ∧ ctx p.1 (Y p.1) p.2.val = z then
    Y h.choose.1 h.choose.2
  else 0

lemma policyOf_apply [NeZero q] (Y : Targets q m n) (I : Finset (Word q m))
    (hgood : ∀ x ∈ I, IsGood n x)
    (hind : ∀ x ∈ I, ∀ x' ∈ I, ¬ conflict Y x x')
    {x : Word q m} (hx : x ∈ I) (i : Fin n) :
    policyOf Y I (ctx x (Y x) i.val) = Y x i := by
  have hex : ∃ p : Word q m × Fin n, p.1 ∈ I ∧ ctx p.1 (Y p.1) p.2.val = ctx x (Y x) i.val :=
    ⟨(x, i), hx, rfl⟩
  unfold policyOf
  rw [dif_pos hex]
  obtain ⟨hmem, heq⟩ := hex.choose_spec
  have hx_eq : hex.choose.1 = x := by
    by_contra hne
    exact hind hex.choose.1 hmem x hx ⟨hne, hex.choose.2, i, heq⟩
  have hi_eq : hex.choose.2 = i := by
    apply ctx_inj_of_good (hgood x hx) (Y x)
    simpa [hx_eq] using heq
  rw [hx_eq, hi_eq]

lemma optimalScore_ge_indep [NeZero q] (Y : Targets q m n) (I : Finset (Word q m))
    (hgood : ∀ x ∈ I, IsGood n x)
    (hind : ∀ x ∈ I, ∀ x' ∈ I, ¬ conflict Y x x') :
    (I.card : ℝ) / (Fintype.card (Word q m) : ℝ) ≤ optimalScore Y := by
  let P := detKernel (policyOf Y I)
  refine le_trans ?_ (optimalScore_ge P Y)
  unfold kernelScore
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (I.card : ℝ) = ∑ x ∈ I, (1 : ℝ) := by simp
  rw [h1]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun x _ _ => pathProb_nonneg P x (Y x)))
  apply sum_le_sum
  intro x hx
  rw [pathProb_eq_prod]
  apply le_of_eq
  symm
  apply prod_eq_one
  intro i _
  simp [P, detKernel, policyOf_apply Y I hgood hind hx i]

noncomputable def goodSet (q m n : ℕ) : Finset (Word q m) :=
  univ.filter (fun x : Word q m => IsGood n x)

lemma optimalScore_ge_caro_wei [NeZero q] (Y : Targets q m n) :
    (∑ x ∈ goodSet q m n,
      (1 : ℝ) / ((((goodSet q m n).filter (conflict Y x)).card : ℝ) + 1)) /
      (Fintype.card (Word q m) : ℝ) ≤ optimalScore Y := by
  classical
  have hsym : ∀ u v : Word q m, conflict Y u v → conflict Y v u := by
    rintro u v ⟨hne, i, j, hij⟩
    exact ⟨hne.symm, j, i, hij.symm⟩
  have hirr : ∀ u : Word q m, ¬ conflict Y u u := fun u h => h.1 rfl
  obtain ⟨I, hIsub, hIind, hIsum⟩ := caro_wei (conflict Y) hsym hirr (goodSet q m n)
  have hgood : ∀ x ∈ I, IsGood n x := by
    intro x hx
    have hx' := hIsub hx
    unfold goodSet at hx'
    simpa using hx'
  calc
    (∑ x ∈ goodSet q m n,
        (1 : ℝ) / ((((goodSet q m n).filter (conflict Y x)).card : ℝ) + 1)) /
        (Fintype.card (Word q m) : ℝ)
        ≤ (I.card : ℝ) / (Fintype.card (Word q m) : ℝ) :=
      div_le_div_of_nonneg_right hIsum (by positivity)
    _ ≤ optimalScore Y := optimalScore_ge_indep Y I hgood hIind

def MatchSuffix (x' z : Word q m) (j : Fin n) : Prop :=
  ∀ r : ℕ, ∀ h : r + j.val < m, x' ⟨r + j.val, h⟩ = z ⟨r, by omega⟩

lemma matchSuffix_of_ctx_eq [NeZero q] (x' z : Word q m)
    (y' : Word q n) (j : Fin n) (h : ctx x' y' j.val = z) :
    MatchSuffix x' z j := by
  intro r hr
  have heq := congrFun h ⟨r, by omega⟩
  rw [ctx_apply x' y' j.val (by omega)] at heq
  simpa [concatWord, hr] using heq

lemma card_matchSuffix_le (hnm : n ≤ m) (z : Word q m) (j : Fin n) :
    (univ.filter (fun x' : Word q m => MatchSuffix x' z j)).card ≤ q ^ j.val := by
  let F : Word q m → Word q j.val := fun x' k => x' ⟨k.val, by omega⟩
  have hinj : Set.InjOn F
      (univ.filter (fun x' : Word q m => MatchSuffix x' z j) : Set (Word q m)) := by
    intro x1 hx1 x2 hx2 hF
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx1 hx2
    funext k
    by_cases hk : k.val < j.val
    · exact congrFun hF ⟨k.val, hk⟩
    · have hr : k.val - j.val + j.val < m := by omega
      have h1 := hx1 (k.val - j.val) hr
      have h2 := hx2 (k.val - j.val) hr
      have hk' : (⟨k.val - j.val + j.val, hr⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
      rw [hk'] at h1 h2
      rw [h1, h2]
  have hcard := card_le_card_of_injOn F (fun _ _ => mem_univ _) hinj
  simpa [Word] using hcard

lemma card_y_eq_le [NeZero q] (hnm : n ≤ m) (x' z : Word q m) (j : Fin n) :
    (univ.filter (fun y' : Word q n => ctx x' y' j.val = z)).card ≤
      if MatchSuffix x' z j then q ^ (n - j.val) else 0 := by
  split_ifs with hm
  · let F : Word q n → Word q (n - j.val) := fun y' t => y' ⟨j.val + t.val, by omega⟩
    have hinj : Set.InjOn F
        (univ.filter (fun y' : Word q n => ctx x' y' j.val = z) : Set (Word q n)) := by
      intro y1 hy1 y2 hy2 hF
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy1 hy2
      funext t
      by_cases ht : t.val < j.val
      · have hr : m - j.val + t.val < m := by omega
        have e1 := congrFun hy1 ⟨m - j.val + t.val, hr⟩
        have e2 := congrFun hy2 ⟨m - j.val + t.val, hr⟩
        rw [ctx_apply x' y1 j.val (by omega)] at e1
        rw [ctx_apply x' y2 j.val (by omega)] at e2
        have hnot : ¬ (m - j.val + t.val + j.val < m) := by omega
        have hsub : m - j.val + t.val + j.val - m < n := by omega
        simp only [concatWord, dif_neg hnot, dif_pos hsub] at e1 e2
        have ht' : (⟨m - j.val + t.val + j.val - m, hsub⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
        rw [ht'] at e1 e2
        rw [e1, e2]
      · have h := congrFun hF ⟨t.val - j.val, by omega⟩
        simp only [F] at h
        have ht' : (⟨j.val + (t.val - j.val), by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
        rwa [ht'] at h
    have hcard := card_le_card_of_injOn F (fun _ _ => mem_univ _) hinj
    simpa [Word] using hcard
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro y' _ heq
    exact hm (matchSuffix_of_ctx_eq x' z y' j heq)

lemma sum_collision_single [NeZero q] (hnm : n ≤ m) (x x' : Word q m) (hxx' : x ≠ x')
    (i j : Fin n) :
    q ^ n * (∑ Y : Targets q m n, if ctx x (Y x) i.val = ctx x' (Y x') j.val then 1 else 0) ≤
      q ^ (n - j.val) *
        (∑ Y : Targets q m n, if MatchSuffix x' (ctx x (Y x) i.val) j then 1 else 0) := by
  classical
  let e := Equiv.piSplitAt x' (fun _ : Word q m => Word q n)
  let Rest := {u : Word q m // u ≠ x'} → Word q n
  have h1 : (∑ Y : Targets q m n, if ctx x (Y x) i.val = ctx x' (Y x') j.val then 1 else 0) ≤
      q ^ (n - j.val) *
        (∑ r : Rest, if MatchSuffix x' (ctx x (r ⟨x, hxx'⟩) i.val) j then 1 else 0) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    rw [mul_sum]
    apply sum_le_sum
    intro r _
    have hstep : (∑ y' : Word q n,
        if ctx x (e.symm (y', r) x) i.val = ctx x' (e.symm (y', r) x') j.val then 1 else 0) =
        (univ.filter (fun y' : Word q n => ctx x' y' j.val = ctx x (r ⟨x, hxx'⟩) i.val)).card := by
      rw [card_filter]
      apply sum_congr rfl
      intro y' _
      have hx1 : e.symm (y', r) x = r ⟨x, hxx'⟩ := by
        simp [e, Equiv.piSplitAt_symm_apply, hxx']
      have hx2 : e.symm (y', r) x' = y' := by
        simp [e, Equiv.piSplitAt_symm_apply]
      rw [hx1, hx2]
      by_cases h : ctx x (r ⟨x, hxx'⟩) i.val = ctx x' y' j.val
      · simp [h]
      · have h' : ctx x' y' j.val ≠ ctx x (r ⟨x, hxx'⟩) i.val := Ne.symm h
        simp [h, h']
    rw [hstep]
    have hc := card_y_eq_le hnm x' (ctx x (r ⟨x, hxx'⟩) i.val) j
    split_ifs at hc ⊢ with hm
    · simpa using hc
    · simpa using hc
  have h2 : (∑ Y : Targets q m n, if MatchSuffix x' (ctx x (Y x) i.val) j then 1 else 0) =
      q ^ n * (∑ r : Rest, if MatchSuffix x' (ctx x (r ⟨x, hxx'⟩) i.val) j then 1 else 0) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    have hinner : ∀ r : Rest,
        (∑ y' : Word q n,
          if MatchSuffix x' (ctx x (e.symm (y', r) x) i.val) j then 1 else 0) =
        q ^ n * (if MatchSuffix x' (ctx x (r ⟨x, hxx'⟩) i.val) j then 1 else 0) := by
      intro r
      have hcongr : ∀ y' : Word q n,
          (if MatchSuffix x' (ctx x (e.symm (y', r) x) i.val) j then 1 else 0) =
          (if MatchSuffix x' (ctx x (r ⟨x, hxx'⟩) i.val) j then 1 else 0) := by
        intro y'
        have hx1 : e.symm (y', r) x = r ⟨x, hxx'⟩ := by
          simp [e, Equiv.piSplitAt_symm_apply, hxx']
        rw [hx1]
      simp_rw [hcongr]
      simp [Word]
    simp_rw [hinner, ← mul_sum]
    rfl
  calc
    q ^ n * (∑ Y : Targets q m n, if ctx x (Y x) i.val = ctx x' (Y x') j.val then 1 else 0)
        ≤ q ^ n * (q ^ (n - j.val) *
            (∑ r : Rest, if MatchSuffix x' (ctx x (r ⟨x, hxx'⟩) i.val) j then 1 else 0)) :=
      Nat.mul_le_mul_left _ h1
    _ = q ^ (n - j.val) * (q ^ n *
          (∑ r : Rest, if MatchSuffix x' (ctx x (r ⟨x, hxx'⟩) i.val) j then 1 else 0)) := by
      ring
    _ = q ^ (n - j.val) *
          (∑ Y : Targets q m n, if MatchSuffix x' (ctx x (Y x) i.val) j then 1 else 0) := by
      rw [h2]

lemma sum_collision_pair [NeZero q] (hq : 2 ≤ q) (hnm : n ≤ m) (x : Word q m) (i j : Fin n) :
    (∑ x' ∈ univ.erase x, ∑ Y : Targets q m n,
      if ctx x (Y x) i.val = ctx x' (Y x') j.val then 1 else 0) ≤
      Fintype.card (Targets q m n) := by
  classical
  have hqn_pos : 0 < q ^ n := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ hqn_pos
  calc
    q ^ n * (∑ x' ∈ univ.erase x, ∑ Y : Targets q m n,
        if ctx x (Y x) i.val = ctx x' (Y x') j.val then 1 else 0)
        = ∑ x' ∈ univ.erase x, q ^ n * (∑ Y : Targets q m n,
            if ctx x (Y x) i.val = ctx x' (Y x') j.val then 1 else 0) := by
      rw [mul_sum]
    _ ≤ ∑ x' ∈ univ.erase x, q ^ (n - j.val) * (∑ Y : Targets q m n,
            if MatchSuffix x' (ctx x (Y x) i.val) j then 1 else 0) := by
      apply sum_le_sum
      intro x' hx'
      have hne : x ≠ x' := (ne_of_mem_erase hx').symm
      exact sum_collision_single hnm x x' hne i j
    _ = q ^ (n - j.val) * ∑ Y : Targets q m n, ∑ x' ∈ univ.erase x,
            if MatchSuffix x' (ctx x (Y x) i.val) j then 1 else 0 := by
      rw [← mul_sum, sum_comm]
    _ ≤ q ^ (n - j.val) * ∑ _Y : Targets q m n, q ^ j.val := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro Y _
      calc
        (∑ x' ∈ univ.erase x, if MatchSuffix x' (ctx x (Y x) i.val) j then 1 else 0)
            ≤ ∑ x' : Word q m, if MatchSuffix x' (ctx x (Y x) i.val) j then 1 else 0 := by
          apply sum_le_sum_of_subset (erase_subset _ _)
        _ = (univ.filter (fun x' : Word q m => MatchSuffix x' (ctx x (Y x) i.val) j)).card := by
          rw [card_filter]
        _ ≤ q ^ j.val := card_matchSuffix_le hnm (ctx x (Y x) i.val) j
    _ = q ^ (n - j.val) * (Fintype.card (Targets q m n) * q ^ j.val) := by
      simp
    _ = (q ^ (n - j.val) * q ^ j.val) * Fintype.card (Targets q m n) := by ring
    _ = q ^ n * Fintype.card (Targets q m n) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]

lemma sum_deg_le [NeZero q] (hq : 2 ≤ q) (hnm : n ≤ m) (hn : 1 ≤ n) (x : Word q m) :
    (∑ Y : Targets q m n, (((goodSet q m n).filter (conflict Y x)).card : ℝ)) ≤
      (Fintype.card (Targets q m n) : ℝ) * ((n : ℝ) ^ 2 - 1) := by
  classical
  let z0 : Fin n := ⟨0, hn⟩
  let P : Finset (Fin n × Fin n) := univ.erase (z0, z0)
  have hPcard : P.card = n ^ 2 - 1 := by
    simp [P, card_erase_of_mem, sq]
  have hnat : (∑ Y : Targets q m n, ((goodSet q m n).filter (conflict Y x)).card) ≤
      (n ^ 2 - 1) * Fintype.card (Targets q m n) := by
    calc
      ∑ Y : Targets q m n, ((goodSet q m n).filter (conflict Y x)).card
          ≤ ∑ Y : Targets q m n, ∑ x' ∈ univ.erase x, ∑ p ∈ P,
              if ctx x (Y x) p.1.val = ctx x' (Y x') p.2.val then 1 else 0 := by
        apply sum_le_sum
        intro Y _
        rw [card_eq_sum_ones]
        have hsub : (goodSet q m n).filter (conflict Y x) ⊆ univ.erase x := by
          intro x' hx'
          simp only [mem_filter] at hx'
          exact mem_erase.mpr ⟨hx'.2.1.symm, mem_univ x'⟩
        refine le_trans ?_ (sum_le_sum_of_subset hsub)
        apply sum_le_sum
        intro x' hx'
        simp only [mem_filter] at hx'
        obtain ⟨hne, i, j, hij⟩ := hx'.2
        have hp_mem : (i, j) ∈ P := by
          refine mem_erase.mpr ⟨?_, mem_univ _⟩
          intro heq
          have hi0 : i = z0 := congrArg Prod.fst heq
          have hj0 : j = z0 := congrArg Prod.snd heq
          subst hi0; subst hj0
          simp [z0, ctx] at hij
          exact hne hij
        calc
          1 = if ctx x (Y x) i.val = ctx x' (Y x') j.val then 1 else 0 := by rw [if_pos hij]
          _ ≤ ∑ p ∈ P, if ctx x (Y x) p.1.val = ctx x' (Y x') p.2.val then 1 else 0 :=
            single_le_sum (f := fun p : Fin n × Fin n =>
              if ctx x (Y x) p.1.val = ctx x' (Y x') p.2.val then 1 else 0)
              (fun _ _ => Nat.zero_le _) hp_mem
      _ = ∑ p ∈ P, ∑ x' ∈ univ.erase x, ∑ Y : Targets q m n,
            if ctx x (Y x) p.1.val = ctx x' (Y x') p.2.val then 1 else 0 := by
        rw [sum_comm]
        rw [sum_congr rfl fun _ _ => sum_comm]
        rw [sum_comm]
      _ ≤ ∑ _p ∈ P, Fintype.card (Targets q m n) := by
        apply sum_le_sum
        intro p _
        exact sum_collision_pair hq hnm x p.1 p.2
      _ = (n ^ 2 - 1) * Fintype.card (Targets q m n) := by
        rw [sum_const, smul_eq_mul, hPcard]
  have hcast : ((∑ Y : Targets q m n, ((goodSet q m n).filter (conflict Y x)).card : ℕ) : ℝ) ≤
      (((n ^ 2 - 1) * Fintype.card (Targets q m n) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hn2, Nat.cast_pow, Nat.cast_one] at hcast
  linarith

lemma lower_bound_of_ge [NeZero q] (hq : 2 ≤ q) (hn : 1 ≤ n) (hnm : n ≤ m) :
    1 / (n : ℝ) ^ 2 - (q : ℝ) ^ (n - 1) / (q : ℝ) ^ m ≤ expectedScore q m n := by
  classical
  let G := goodSet q m n
  let T : ℝ := Fintype.card (Targets q m n)
  let Qm : ℝ := Fintype.card (Word q m)
  have hT : 0 < T := by unfold T; positivity
  have hQm_eq : Qm = (q : ℝ) ^ m := by simp [Qm, Word]
  have hQm : 0 < Qm := by rw [hQm_eq]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hgood_plus_bad : (G.card : ℝ) + ((univ.filter (fun x : Word q m => ¬ IsGood n x)).card : ℝ) =
      Qm := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Word q m))) (fun x => IsGood n x)
    have h' : ((univ.filter (fun x : Word q m => IsGood n x)).card : ℝ) +
        ((univ.filter (fun x : Word q m => ¬ IsGood n x)).card : ℝ) =
        ((univ : Finset (Word q m)).card : ℝ) := by
      exact_mod_cast h
    simpa [G, goodSet, Qm] using h'
  have hbad : ((univ.filter (fun x : Word q m => ¬ IsGood n x)).card : ℝ) ≤
      (n : ℝ) ^ 2 * (q : ℝ) ^ (n - 1) := by
    exact_mod_cast card_bad_le hq hnm
  by_cases hG : G.Nonempty
  · let S : Finset (Targets q m n × Word q m) := univ ×ˢ G
    let D : Targets q m n × Word q m → ℝ := fun p =>
      (((G.filter (conflict p.1 p.2)).card : ℝ) + 1)
    have hDpos : ∀ p ∈ S, 0 < D p := fun p _ => by unfold D; positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun p => Real.sqrt (D p)) (fun p => 1 / Real.sqrt (D p))
    have hfg : ∑ p ∈ S, Real.sqrt (D p) * (1 / Real.sqrt (D p)) = (S.card : ℝ) := by
      calc
        ∑ p ∈ S, Real.sqrt (D p) * (1 / Real.sqrt (D p))
            = ∑ p ∈ S, (1 : ℝ) := by
          apply sum_congr rfl
          intro p hp
          have hs : Real.sqrt (D p) ≠ 0 := (Real.sqrt_pos.mpr (hDpos p hp)).ne'
          field_simp [hs]
        _ = (S.card : ℝ) := by simp
    have hf2 : ∑ p ∈ S, (Real.sqrt (D p)) ^ 2 = ∑ p ∈ S, D p := by
      apply sum_congr rfl
      intro p hp
      exact Real.sq_sqrt (hDpos p hp).le
    have hg2 : ∑ p ∈ S, (1 / Real.sqrt (D p)) ^ 2 = ∑ p ∈ S, 1 / D p := by
      apply sum_congr rfl
      intro p hp
      rw [div_pow, one_pow, Real.sq_sqrt (hDpos p hp).le]
    rw [hfg, hf2, hg2] at hcs
    have hScard : (S.card : ℝ) = T * (G.card : ℝ) := by
      simp [S, T, card_product]
    have hSpos : 0 < (S.card : ℝ) := by
      rw [hScard]
      have hGpos : (0 : ℝ) < (G.card : ℝ) := by exact_mod_cast hG.card_pos
      positivity
    have hsumD : ∑ p ∈ S, D p ≤ (S.card : ℝ) * (n : ℝ) ^ 2 := by
      rw [sum_product_right]
      calc
        ∑ x ∈ G, ∑ Y : Targets q m n, (((G.filter (conflict Y x)).card : ℝ) + 1)
            = ∑ x ∈ G, ((∑ Y : Targets q m n, ((G.filter (conflict Y x)).card : ℝ)) + T) := by
          apply sum_congr rfl
          intro x _
          rw [sum_add_distrib]
          simp [T]
        _ ≤ ∑ _x ∈ G, (T * ((n : ℝ) ^ 2 - 1) + T) := by
          apply sum_le_sum
          intro x _
          have h := sum_deg_le hq hnm hn x
          linarith
        _ = (G.card : ℝ) * (T * (n : ℝ) ^ 2) := by
          simp [nsmul_eq_mul]
          ring
        _ = (S.card : ℝ) * (n : ℝ) ^ 2 := by
          rw [hScard]
          ring
    have hinv_pos : 0 ≤ ∑ p ∈ S, 1 / D p :=
      sum_nonneg fun p hp => div_nonneg zero_le_one (hDpos p hp).le
    have hcs2 : (S.card : ℝ) ^ 2 ≤ ((S.card : ℝ) * (n : ℝ) ^ 2) * ∑ p ∈ S, 1 / D p :=
      hcs.trans (mul_le_mul_of_nonneg_right hsumD hinv_pos)
    have hsum_inv : (S.card : ℝ) / (n : ℝ) ^ 2 ≤ ∑ p ∈ S, 1 / D p := by
      rw [div_le_iff₀ (by positivity)]
      apply le_of_mul_le_mul_left _ hSpos
      nlinarith
    have hscore_lb : (G.card : ℝ) / ((n : ℝ) ^ 2 * Qm) ≤ expectedScore q m n := by
      unfold expectedScore
      change (G.card : ℝ) / ((n : ℝ) ^ 2 * Qm) ≤ (∑ Y : Targets q m n, optimalScore Y) / T
      have hcw : (∑ p ∈ S, 1 / D p) / Qm ≤ ∑ Y : Targets q m n, optimalScore Y := by
        rw [sum_product, sum_div]
        apply sum_le_sum
        intro Y _
        exact optimalScore_ge_caro_wei Y
      rw [div_le_div_iff₀ (by positivity) hT]
      have h1 : (G.card : ℝ) * T = (S.card : ℝ) := by rw [hScard]; ring
      rw [h1]
      have h2 : (S.card : ℝ) ≤ (∑ p ∈ S, 1 / D p) * (n : ℝ) ^ 2 := by
        rwa [div_le_iff₀ (by positivity)] at hsum_inv
      have h3 : (∑ p ∈ S, 1 / D p) ≤ (∑ Y : Targets q m n, optimalScore Y) * Qm := by
        rwa [div_le_iff₀ hQm] at hcw
      nlinarith [sq_pos_of_pos hn_pos]
    have hG_ge : Qm - (n : ℝ) ^ 2 * (q : ℝ) ^ (n - 1) ≤ (G.card : ℝ) := by linarith
    have halg : 1 / (n : ℝ) ^ 2 - (q : ℝ) ^ (n - 1) / (q : ℝ) ^ m =
        (Qm - (n : ℝ) ^ 2 * (q : ℝ) ^ (n - 1)) / ((n : ℝ) ^ 2 * Qm) := by
      rw [hQm_eq]
      field_simp
    rw [halg]
    exact (div_le_div_of_nonneg_right hG_ge (by positivity)).trans hscore_lb
  · rw [not_nonempty_iff_eq_empty] at hG
    have hG0 : (G.card : ℝ) = 0 := by simp [hG]
    have hQm_le : (q : ℝ) ^ m ≤ (n : ℝ) ^ 2 * (q : ℝ) ^ (n - 1) := by
      rw [← hQm_eq]
      linarith
    have hneg : 1 / (n : ℝ) ^ 2 - (q : ℝ) ^ (n - 1) / (q : ℝ) ^ m ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact hneg.trans (expectedScore_nonneg q m n)

lemma lower_bound (hq : 2 ≤ q) (m n : ℕ) (hn : 1 ≤ n) :
    1 / (n : ℝ) ^ 2 - (q : ℝ) ^ (n - 1) / (q : ℝ) ^ m ≤ expectedScore q m n := by
  let _ : NeZero q := ⟨by omega⟩
  by_cases hnm : n ≤ m
  · exact lower_bound_of_ge hq hn hnm
  · have hq_le : (q : ℝ) ^ m ≤ (q : ℝ) ^ (n - 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : (1 : ℝ) ≤ (q : ℝ) ^ (n - 1) / (q : ℝ) ^ m :=
      (one_le_div (by positivity)).mpr hq_le
    have h2 : 1 / (n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hneg : 1 / (n : ℝ) ^ 2 - (q : ℝ) ^ (n - 1) / (q : ℝ) ^ m ≤ 0 := by linarith
    exact hneg.trans (expectedScore_nonneg q m n)

end LowerBound

section NoExpDecay

lemma no_exp_decay {q : ℕ} (hq : 2 ≤ q) :
    ¬ ∃ C ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ N : ℕ,
      ∀ n ≥ N, ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M,
        expectedScore q m n ≤ C * ρ ^ n + ε := by
  rintro ⟨C, ρ, hρ0, hρ1, N, hbound⟩
  let B : ℝ := max C 0 + 1
  have hBpos : 0 < B := by positivity
  have hCB : C ≤ B := le_trans (le_max_left C 0) (by linarith)
  have hex_n : ∃ n ≥ max N 1, C * ρ ^ n < 1 / (2 * (n : ℝ) ^ 2) := by
    by_cases hρz : ρ = 0
    · refine ⟨max N 1, le_rfl, ?_⟩
      have hn1 : max N 1 ≠ 0 := by omega
      rw [hρz, zero_pow hn1, mul_zero]
      have : (0 : ℝ) < (max N 1 : ℝ) := by exact_mod_cast (show 0 < max N 1 by omega)
      positivity
    · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
      let t : ℝ := ρ⁻¹ - 1
      have ht : 0 < t := by
        have : 1 < ρ⁻¹ := one_lt_inv₀ hρpos |>.mpr hρ1
        linarith
      obtain ⟨k0, hk0⟩ := exists_nat_gt (18 * B / t ^ 3)
      let k : ℕ := max (max N 1) k0
      have hk1 : 1 ≤ k := le_trans (le_max_right N 1) (le_max_left _ _)
      have hk_gt : 18 * B / t ^ 3 < (k : ℝ) :=
        lt_of_lt_of_le hk0 (by exact_mod_cast le_max_right (max N 1) k0)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      refine ⟨3 * k, by omega, ?_⟩
      have hbern : 1 + (k : ℝ) * t ≤ (1 + t) ^ k := one_add_mul_le_pow (by linarith) k
      have hkt : (k : ℝ) * t ≤ ρ⁻¹ ^ k := by
        have h1t : 1 + t = ρ⁻¹ := by unfold t; ring
        rw [h1t] at hbern
        linarith
      have hcube : ((k : ℝ) * t) ^ 3 ≤ (ρ⁻¹ ^ k) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hkt 3
      have hpow : (ρ⁻¹ ^ k) ^ 3 * ρ ^ (3 * k) = 1 := by
        rw [← pow_mul, mul_comm k 3, ← mul_pow, inv_mul_cancel₀ hρpos.ne', one_pow]
      have hprod : ((k : ℝ) * t) ^ 3 * ρ ^ (3 * k) ≤ 1 := by
        calc
          ((k : ℝ) * t) ^ 3 * ρ ^ (3 * k)
              ≤ (ρ⁻¹ ^ k) ^ 3 * ρ ^ (3 * k) :=
            mul_le_mul_of_nonneg_right hcube (pow_nonneg hρpos.le _)
          _ = 1 := hpow
      have hrho_le : ρ ^ (3 * k) ≤ 1 / (((k : ℝ) * t) ^ 3) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hB_lt : B / (((k : ℝ) * t) ^ 3) < 1 / (2 * ((3 * k : ℕ) : ℝ) ^ 2) := by
        have h18 : 18 * B < (k : ℝ) * t ^ 3 := (div_lt_iff₀ (by positivity)).mp hk_gt
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith [sq_pos_of_pos hk_pos]
      calc
        C * ρ ^ (3 * k) ≤ B * ρ ^ (3 * k) :=
          mul_le_mul_of_nonneg_right hCB (pow_nonneg hρpos.le _)
        _ ≤ B * (1 / (((k : ℝ) * t) ^ 3)) :=
          mul_le_mul_of_nonneg_left hrho_le hBpos.le
        _ = B / (((k : ℝ) * t) ^ 3) := by ring
        _ < 1 / (2 * ((3 * k : ℕ) : ℝ) ^ 2) := hB_lt
  obtain ⟨n, hn, hCρ⟩ := hex_n
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let ε : ℝ := 1 / (4 * (n : ℝ) ^ 2)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨M, hM⟩ := hbound n hnN ε hε
  let d : ℕ := 4 * n ^ 2
  let m : ℕ := M + (n - 1) + d
  have hup := hM m (by omega)
  have hlo := lower_bound hq m n hn1
  have hpow_gt : (4 * (n : ℝ) ^ 2) < (q : ℝ) ^ (m - (n - 1)) := by
    have hlt1 : 4 * n ^ 2 < 2 ^ (m - (n - 1)) := by
      have hdm : 4 * n ^ 2 ≤ m - (n - 1) := by omega
      exact lt_of_le_of_lt hdm Nat.lt_two_pow_self
    have hle2 : 2 ^ (m - (n - 1)) ≤ q ^ (m - (n - 1)) := Nat.pow_le_pow_left hq _
    exact_mod_cast lt_of_lt_of_le hlt1 hle2
  have hfrac : (q : ℝ) ^ (n - 1) / (q : ℝ) ^ m < 1 / (4 * (n : ℝ) ^ 2) := by
    have hq_split : (q : ℝ) ^ m = (q : ℝ) ^ (n - 1) * (q : ℝ) ^ (m - (n - 1)) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hq_split, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hq_pos : (0 : ℝ) < (q : ℝ) ^ (n - 1) := by positivity
    nlinarith
  have hε_eq : ε = 1 / (4 * (n : ℝ) ^ 2) := rfl
  have h1 : 1 / (n : ℝ) ^ 2 = 1 / (2 * (n : ℝ) ^ 2) + 1 / (4 * (n : ℝ) ^ 2) +
      1 / (4 * (n : ℝ) ^ 2) := by ring
  linarith

end NoExpDecay

end OMA.P_mo_507023_c3

theorem OMA.solution : type_of% @OMA.S_mo_507023_c3.main := by
  intro q hq
  exact ⟨OMA.P_mo_507023_c3.upper_bound hq,
    OMA.P_mo_507023_c3.lower_bound hq,
    OMA.P_mo_507023_c3.no_exp_decay hq⟩
