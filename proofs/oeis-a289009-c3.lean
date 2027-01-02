import OMAStatements.S_oeis_a289009_c3

/-!
Disproof of `OMA.S_oeis_a289009_c3.main` (the OEIS A289009 conjecture that
`m = lim_{n -> infty} a(n) / n` exists and satisfies `-2 < m - a(n) / n < 0`
for every `n >= 1`).

Strategy:
1. Define the settled prefixes `v k = scan^[k] [false, false]` and an inductive
   predicate `Clean` for lists cleanly consumed by `scan` and `rewrite`.
2. Show that for all `k >= 7`, `v k = v (k - 1) ++ (state k).toList` where
   `state k` consists of a strictly decreasing list of earlier indices
   `idxs` (starting at `k - 4`) and one of three explicit cascade tails built
   from `1^m 0 1^(m-1) 0 ... 1^2 0 0 1`.
3. Deduce that `v k` is clean and ends in `true`, `iterate k = v k ++ [true]`
   for all `k >= 3`, the pointwise limit word `w` and its 1-positions sequence
   `a` exist, and `a ((v k).count true) = (v k).length` for all `k >= 3`.
4. Using a linear-time exact integer table for `((v k).length, (v k).count true)`
   up to `k = 88` and a quadratic strong induction for `k >= 89`, prove that
   with `P = 5796950485` and `Q = 10000000000`:
   - `(v 65).length * P < (v 65).count true * Q`, so `a(n0) / n0 < Q / P` at
     `n0 = (v 65).count true`;
   - `(v k).count true * Q <= (v k).length * P` for all `k >= 85`, so any limit
     `m = lim a(n) / n` must satisfy `Q / P <= m`.
   Hence `m - a(n0) / n0 > 0`, contradicting `m - a(n) / n < 0`.
-/

namespace OMA.P_oeis_a289009_c3

open OMA.S_oeis_a289009_c3

/-- Settled-prefix scanning step (drops an isolated final bit). -/
def scan : List Bool → List Bool
  | false :: false :: t => false :: false :: true :: false :: scan t
  | false :: true :: t => false :: false :: true :: scan t
  | true :: false :: t => false :: true :: true :: scan t
  | true :: true :: t => true :: scan (true :: t)
  | _ => []

/-- The `k`-th settled prefix starting from `[false, false]`. -/
def v (k : ℕ) : List Bool := scan^[k] [false, false]

lemma v_succ (k : ℕ) : v (k + 1) = scan (v k) :=
  Function.iterate_succ_apply' scan k [false, false]

/-- Lists whose bits are completely consumed by `scan` and `rewrite`. -/
inductive Clean : List Bool → Prop
  | nil : Clean []
  | zz {t} : Clean t → Clean (false :: false :: t)
  | zo {t} : Clean t → Clean (false :: true :: t)
  | oz {t} : Clean t → Clean (true :: false :: t)
  | oo {t} : Clean (true :: t) → Clean (true :: true :: t)

lemma Clean.append {u t : List Bool} (hu : Clean u) (ht : Clean t) : Clean (u ++ t) := by
  induction hu with
  | nil => exact ht
  | zz _ ih => exact Clean.zz ih
  | zo _ ih => exact Clean.zo ih
  | oz _ ih => exact Clean.oz ih
  | oo _ ih => exact Clean.oo ih

lemma Clean.scan_append {u : List Bool} (hu : Clean u) (t : List Bool) :
    scan (u ++ t) = scan u ++ scan t := by
  induction hu with
  | nil => rfl
  | zz _ ih => simp [scan, ih]
  | zo _ ih => simp [scan, ih]
  | oz _ ih => simp [scan, ih]
  | oo _ ih => simp [scan]; exact ih

lemma Clean.rewrite_append {u : List Bool} (hu : Clean u) (t : List Bool) :
    rewrite (u ++ t) = scan u ++ rewrite t := by
  induction hu with
  | nil => rfl
  | zz _ ih => simp [rewrite, scan, ih]
  | zo _ ih => simp [rewrite, scan, ih]
  | oz _ ih => simp [rewrite, scan, ih]
  | oo _ ih => simp [rewrite, scan]; exact ih

lemma Clean.ones_zero_append :
    ∀ (a : ℕ) {t : List Bool}, Clean t → Clean (List.replicate (a + 1) true ++ false :: t)
  | 0, _, ht => Clean.oz ht
  | a + 1, t, ht => by
    rw [List.replicate_succ, List.cons_append]
    have ih := Clean.ones_zero_append a ht
    rw [List.replicate_succ, List.cons_append] at ih
    exact Clean.oo ih

lemma scan_ones_zero_append :
    ∀ (a : ℕ) (t : List Bool),
      scan (List.replicate (a + 1) true ++ false :: t) =
        List.replicate a true ++ false :: true :: true :: scan t
  | 0, t => by simp [scan]
  | a + 1, t => by
    have ih := scan_ones_zero_append a t
    rw [List.replicate_succ, List.cons_append] at ih
    rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append]
    simp only [scan, ih, List.cons_append]

lemma v2_decomp : v 2 = [false, false, true, false, false, true] ++ [true] := by decide

lemma clean_v2_pre : Clean [false, false, true, false, false, true] :=
  Clean.zz (Clean.oz (Clean.zo Clean.nil))

lemma scan_v2_pre : scan [false, false, true, false, false, true] = v 3 := by decide

lemma scan_v2_append (t : List Bool) : scan (v 2 ++ t) = v 3 ++ scan (true :: t) := by
  rw [v2_decomp, List.append_assoc, List.singleton_append, clean_v2_pre.scan_append, scan_v2_pre]

lemma clean_v2_append {t : List Bool} (ht : Clean (true :: t)) : Clean (v 2 ++ t) := by
  rw [v2_decomp, List.append_assoc, List.singleton_append]
  exact clean_v2_pre.append ht

/-- Cascade word `1^m 0 1^(m-1) 0 ... 1^2 0 0 1` for `m >= 1`. -/
def cascade : ℕ → List Bool
  | 0 => []
  | 1 => [false, true]
  | m + 2 => List.replicate (m + 2) true ++ false :: cascade (m + 1)

lemma cascade_clean : ∀ m : ℕ, 1 ≤ m → Clean (cascade m)
  | 0, h => by omega
  | 1, _ => Clean.zo Clean.nil
  | m + 2, _ => by
    simpa [cascade] using Clean.ones_zero_append (m + 1) (cascade_clean (m + 1) (by omega))

lemma scan_cascade : ∀ m : ℕ, 2 ≤ m →
    scan (cascade m) = List.replicate (m - 1) true ++ false :: cascade m
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | m + 3, _ => by
    have ih := scan_cascade (m + 2) (by omega)
    rw [show m + 2 - 1 = m + 1 by omega] at ih
    rw [show m + 3 - 1 = m + 2 by omega]
    change scan (List.replicate (m + 3) true ++ false :: cascade (m + 2)) = _
    rw [scan_ones_zero_append (m + 2) (cascade (m + 2)), ih]
    change List.replicate (m + 2) true ++ false :: true :: true ::
      (List.replicate (m + 1) true ++ false :: cascade (m + 2)) =
      List.replicate (m + 2) true ++ false ::
      (List.replicate (m + 3) true ++ false :: cascade (m + 2))
    have hrep : true :: true :: List.replicate (m + 1) true = List.replicate (m + 3) true := by
      simp [List.replicate_succ]
    rw [← List.cons_append, ← List.cons_append, hrep]

lemma cascade_length_two : ∀ m : ℕ, 1 ≤ m → 2 * (cascade m).length = m * (m + 3)
  | 0, h => by omega
  | 1, _ => by decide
  | m + 2, _ => by
    have ih := cascade_length_two (m + 1) (by omega)
    simp only [cascade, List.length_append, List.length_replicate, List.length_cons]
    linarith

lemma cascade_length (m : ℕ) (hm : 1 ≤ m) : (cascade m).length = m * (m + 3) / 2 := by
  have h := cascade_length_two m hm
  omega

lemma cascade_count_two : ∀ m : ℕ, 1 ≤ m → 2 * (cascade m).count true = m * (m + 1)
  | 0, h => by omega
  | 1, _ => by decide
  | m + 2, _ => by
    have ih := cascade_count_two (m + 1) (by omega)
    simp [cascade]
    linarith

lemma cascade_count (m : ℕ) (hm : 1 ≤ m) : (cascade m).count true = m * (m + 1) / 2 := by
  have h := cascade_count_two m hm
  omega

lemma cascade_ends_true : ∀ m : ℕ, 1 ≤ m → ∃ p : List Bool, cascade m = p ++ [true]
  | 0, h => by omega
  | 1, _ => ⟨[false], rfl⟩
  | m + 2, _ => by
    obtain ⟨p, hp⟩ := cascade_ends_true (m + 1) (by omega)
    refine ⟨List.replicate (m + 2) true ++ false :: p, ?_⟩
    simp [cascade, hp]

/-- The three symbolic tail shapes appearing in `v k - v (k - 1)` for `k >= 7`. -/
inductive Tail
  | ones (a m : ℕ)
  | zero (m : ℕ)
  | zeroZero (m : ℕ)
  deriving DecidableEq

def Tail.toList : Tail → List Bool
  | .ones a m => List.replicate (a + 1) true ++ false :: cascade m
  | .zero m => false :: cascade m
  | .zeroZero m => false :: false :: List.replicate (m - 1) true ++ false :: cascade m

def Tail.lo : Tail → ℕ × ℕ
  | .ones a m => (a + 2 + m * (m + 3) / 2, a + 1 + m * (m + 1) / 2)
  | .zero m => (1 + m * (m + 3) / 2, m * (m + 1) / 2)
  | .zeroZero m => (m + 2 + m * (m + 3) / 2, m - 1 + m * (m + 1) / 2)

def Tail.valid (k : ℕ) : Tail → Prop
  | .ones a m => 3 ≤ m ∧ m ≤ k - 4 ∧ a + 1 ≤ m
  | .zero m => 4 ≤ m ∧ m ≤ k - 4
  | .zeroZero m => 4 ≤ m ∧ m ≤ k - 4

lemma Tail.clean {k : ℕ} {t : Tail} (ht : t.valid k) : Clean t.toList := by
  cases t with
  | ones a m =>
    have hm : 1 ≤ m := by have := ht.1; omega
    exact Clean.ones_zero_append a (cascade_clean m hm)
  | zero m =>
    obtain ⟨hm, _⟩ := ht
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    change Clean (false :: (List.replicate (m' + 2) true ++ false :: cascade (m' + 1)))
    rw [List.replicate_succ, List.cons_append]
    exact Clean.zo (Clean.ones_zero_append m' (cascade_clean (m' + 1) (by omega)))
  | zeroZero m =>
    obtain ⟨hm, _⟩ := ht
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    change Clean (false :: false :: (List.replicate (m' + 1) true ++ false :: cascade (m' + 2)))
    exact Clean.zz (Clean.ones_zero_append m' (cascade_clean (m' + 2) (by omega)))

lemma Tail.ends_true {k : ℕ} {t : Tail} (ht : t.valid k) : ∃ p, t.toList = p ++ [true] := by
  cases t with
  | ones a m =>
    have hm : 1 ≤ m := by have := ht.1; omega
    obtain ⟨p, hp⟩ := cascade_ends_true m hm
    exact ⟨List.replicate (a + 1) true ++ false :: p, by simp [Tail.toList, hp]⟩
  | zero m =>
    have hm : 1 ≤ m := by have := ht.1; omega
    obtain ⟨p, hp⟩ := cascade_ends_true m hm
    exact ⟨false :: p, by simp [Tail.toList, hp]⟩
  | zeroZero m =>
    have hm : 1 ≤ m := by have := ht.1; omega
    obtain ⟨p, hp⟩ := cascade_ends_true m hm
    exact ⟨false :: false :: List.replicate (m - 1) true ++ false :: p, by simp [Tail.toList, hp]⟩

lemma Tail.lo_eq {k : ℕ} {t : Tail} (ht : t.valid k) :
    t.lo = (t.toList.length, t.toList.count true) := by
  cases t with
  | ones a m =>
    have hm : 1 ≤ m := by have := ht.1; omega
    have hlen := cascade_length m hm
    have hcnt := cascade_count m hm
    simp [Tail.lo, Tail.toList, hlen, hcnt]
    omega
  | zero m =>
    have hm : 1 ≤ m := by have := ht.1; omega
    have hlen := cascade_length m hm
    have hcnt := cascade_count m hm
    simp [Tail.lo, Tail.toList, hlen, hcnt]
    omega
  | zeroZero m =>
    have hm4 : 4 ≤ m := ht.1
    have hlen := cascade_length m (by omega)
    have hcnt := cascade_count m (by omega)
    simp [Tail.lo, Tail.toList, hlen, hcnt]
    omega

lemma Tail.length_le {k : ℕ} {t : Tail} (hk : 7 ≤ k) (ht : t.valid k) :
    t.toList.length ≤ k * k := by
  have hlo := Tail.lo_eq ht
  have hlen : t.toList.length = t.lo.1 := by rw [hlo]
  rw [hlen]
  cases t with
  | ones a m =>
    simp only [Tail.lo]
    have hm : m ≤ k := by have := ht.2.1; omega
    have ha : a + 1 ≤ m := ht.2.2
    have h2 : 2 * (m * (m + 3) / 2) ≤ m * (m + 3) := Nat.mul_div_le _ 2
    nlinarith
  | zero m =>
    simp only [Tail.lo]
    have hm : m ≤ k := by have := ht.2; omega
    have h2 : 2 * (m * (m + 3) / 2) ≤ m * (m + 3) := Nat.mul_div_le _ 2
    nlinarith
  | zeroZero m =>
    simp only [Tail.lo]
    have hm : m ≤ k := by have := ht.2; omega
    have h2 : 2 * (m * (m + 3) / 2) ≤ m * (m + 3) := Nat.mul_div_le _ 2
    nlinarith

lemma Tail.scan_ones_zero {m : ℕ} (hm : 3 ≤ m) :
    scan (Tail.toList (.ones 0 m)) = Tail.toList (.zero (m + 1)) := by
  simp only [Tail.toList]
  rw [scan_ones_zero_append 0 (cascade m), scan_cascade m (by omega)]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel, List.replicate_zero, List.nil_append, cascade]
  have hrep : true :: true :: List.replicate m' true = List.replicate (m' + 2) true := by
    simp [List.replicate_succ]
  rw [← List.cons_append, ← List.cons_append, hrep]

lemma Tail.scan_ones_succ {a m : ℕ} (hm : 3 ≤ m) :
    scan (Tail.toList (.ones (a + 1) m)) = Tail.toList (.ones a (m + 1)) := by
  simp only [Tail.toList]
  rw [scan_ones_zero_append (a + 1) (cascade m), scan_cascade m (by omega)]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel, cascade]
  have hrep : true :: true :: List.replicate m' true = List.replicate (m' + 2) true := by
    simp [List.replicate_succ]
  rw [← List.cons_append, ← List.cons_append, hrep]

lemma Tail.scan_true_ones {a m : ℕ} (hm : 3 ≤ m) :
    scan (true :: Tail.toList (.ones a m)) = Tail.toList (.ones a (m + 1)) := by
  have h : true :: Tail.toList (.ones a m) = Tail.toList (.ones (a + 1) m) := by
    simp [Tail.toList, List.replicate_succ]
  rw [h]
  exact Tail.scan_ones_succ hm

lemma Tail.scan_zero {m : ℕ} (hm : 4 ≤ m) :
    scan (Tail.toList (.zero m)) = Tail.toList (.zeroZero m) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  simp only [Tail.toList]
  change scan (false :: (List.replicate (m' + 2) true ++ false :: cascade (m' + 1))) = _
  rw [List.replicate_succ, List.cons_append]
  simp only [scan]
  rw [scan_ones_zero_append m' (cascade (m' + 1)), scan_cascade (m' + 1) (by omega)]
  simp only [Nat.add_sub_cancel]
  change false :: false :: true :: (List.replicate m' true ++ false :: true :: true ::
    (List.replicate m' true ++ false :: cascade (m' + 1))) =
    false :: false :: (List.replicate (m' + 1) true ++ false ::
    (List.replicate (m' + 2) true ++ false :: cascade (m' + 1)))
  have htail : true :: true :: (List.replicate m' true ++ false :: cascade (m' + 1)) =
      List.replicate (m' + 2) true ++ false :: cascade (m' + 1) := by
    simp [List.replicate_succ]
  rw [htail]
  simp [List.replicate_succ]

lemma Tail.scan_zeroZero {m : ℕ} (hm : 4 ≤ m) :
    scan (Tail.toList (.zeroZero m)) = v 1 ++ Tail.toList (.ones (m - 3) (m + 1)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
  simp only [Tail.toList, Nat.add_sub_cancel]
  change scan (false :: false :: (List.replicate (m' + 2) true ++ false :: cascade (m' + 3))) = _
  simp only [scan]
  rw [scan_ones_zero_append (m' + 1) (cascade (m' + 3)), scan_cascade (m' + 3) (by omega)]
  simp only [cascade]
  change false :: false :: true :: false :: (List.replicate (m' + 1) true ++
    false :: true :: true :: (List.replicate (m' + 2) true ++ false :: cascade (m' + 3))) =
    [false, false, true, false] ++ (List.replicate (m' + 1) true ++
    false :: (List.replicate (m' + 4) true ++ false :: cascade (m' + 3)))
  have htail : true :: true :: (List.replicate (m' + 2) true ++ false :: cascade (m' + 3)) =
      List.replicate (m' + 4) true ++ false :: cascade (m' + 3) := by
    simp [List.replicate_succ]
  rw [htail]
  rfl

/-- Symbolic state representing `v k - v (k - 1)` for `k >= 7`. -/
structure State where
  idxs : List ℕ
  tail : Tail
  deriving DecidableEq

def stepState (st : State) : State :=
  let has2 := st.idxs.getLast? == some 2
  let idxs' := st.idxs.map (· + 1)
  match st.tail with
  | .ones a m =>
    if has2 then ⟨idxs', .ones a (m + 1)⟩
    else match a with
      | 0 => ⟨idxs', .zero (m + 1)⟩
      | a' + 1 => ⟨idxs', .ones a' (m + 1)⟩
  | .zero m => ⟨idxs', .zeroZero m⟩
  | .zeroZero m => ⟨idxs' ++ [1], .ones (m - 3) (m + 1)⟩

def state (k : ℕ) : State := stepState^[k - 7] ⟨[3], .ones 0 3⟩

lemma state_seven : state 7 = ⟨[3], .ones 0 3⟩ := rfl

lemma state_succ {k : ℕ} (hk : 7 ≤ k) : state (k + 1) = stepState (state k) := by
  have h : k + 1 - 7 = (k - 7) + 1 := by omega
  simp only [state, h, Function.iterate_succ_apply']

def State.toList (st : State) : List Bool :=
  (st.idxs.map v).flatten ++ st.tail.toList

def State.valid (k : ℕ) (st : State) : Prop :=
  st.tail.valid k ∧
  st.idxs.Pairwise (fun a b => b + 2 ≤ a) ∧
  (∀ j ∈ st.idxs, 1 ≤ j) ∧
  st.idxs.head? = some (k - 4) ∧
  ((∃ m, st.tail = .zero m ∨ st.tail = .zeroZero m) → ∀ j ∈ st.idxs, 3 ≤ j) ∧
  (st.idxs.getLast? = some 1 → ∃ a m, st.tail = .ones (a + 1) m)

lemma pairwise_last_le {l : List ℕ} (hp : l.Pairwise (fun a b => b + 2 ≤ a))
    {x : ℕ} (hx : l.getLast? = some x) : ∀ j ∈ l, x ≤ j := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hx
      intro j hj
      simp only [List.mem_singleton] at hj
      omega
    | cons b t' =>
      rw [List.pairwise_cons] at hp
      have hx' : (b :: t').getLast? = some x := by simpa using hx
      have htail := ih hp.2 hx'
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · have hbx : x ≤ b := htail b (List.mem_cons_self ..)
        have hab : b + 2 ≤ j := hp.1 b (List.mem_cons_self ..)
        omega
      · exact htail j hj'

lemma pairwise_gap {l : List ℕ} (hp : l.Pairwise (fun a b => b + 2 ≤ a)) :
    ∀ u ∈ l, ∀ w ∈ l, u = w ∨ u + 2 ≤ w ∨ w + 2 ≤ u := by
  induction l with
  | nil => intro u hu; simp at hu
  | cons c r ih =>
    rw [List.pairwise_cons] at hp
    intro u hu w hw
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hw with rfl | hw'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hp.1 w hw'))
    · exact Or.inr (Or.inl (hp.1 u hu'))
    · exact ih hp.2 u hu' w hw'

lemma pairwise_ne_two_init {l : List ℕ} (hp : l.Pairwise (fun a b => b + 2 ≤ a))
    (h1 : ∀ j ∈ l, 1 ≤ j) (hlast : l.getLast? ≠ some 2) : ∀ j ∈ l, j ≠ 2 := by
  intro j hj heq
  subst heq
  cases l with
  | nil => simp at hj
  | cons a t =>
    have hne : (a :: t) ≠ [] := List.cons_ne_nil _ _
    obtain ⟨x, hx⟩ : ∃ x, (a :: t).getLast? = some x := by
      exact ⟨(a :: t).getLast hne, List.getLast?_eq_getLast_of_ne_nil hne⟩
    have hx_mem : x ∈ a :: t := List.mem_of_getLast? hx
    have h2_le_x : x ≤ 2 := pairwise_last_le hp hx 2 hj
    have h1_le_x : 1 ≤ x := h1 x hx_mem
    have hx_ne2 : x ≠ 2 := by intro h; exact hlast (by rw [hx, h])
    have hx1 : x = 1 := by omega
    subst hx1
    rcases pairwise_gap hp 2 hj 1 hx_mem with h | h | h <;> omega

lemma split_last_two {l : List ℕ} (hp : l.Pairwise (fun a b => b + 2 ≤ a))
    (hlast : l.getLast? = some 2) :
    ∃ init : List ℕ, l = init ++ [2] ∧ ∀ j ∈ init, j ≠ 2 := by
  have hne : l ≠ [] := by intro h; simp [h] at hlast
  refine ⟨l.dropLast, ?_, ?_⟩
  · have h := List.dropLast_append_getLast hne
    have hgl : l.getLast hne = 2 := by
      have h1 := List.getLast?_eq_getLast_of_ne_nil hne
      rw [hlast] at h1
      exact Option.some.inj h1.symm
    rw [hgl] at h
    exact h.symm
  · intro j hj heq
    subst heq
    have h := List.dropLast_append_getLast hne
    have hgl : l.getLast hne = 2 := by
      have h1 := List.getLast?_eq_getLast_of_ne_nil hne
      rw [hlast] at h1
      exact Option.some.inj h1.symm
    rw [hgl] at h
    rw [← h, List.pairwise_append] at hp
    have := hp.2.2 2 hj 2 (List.mem_singleton_self 2)
    omega

lemma stepState_valid {k : ℕ} (hk : 7 ≤ k) {st : State} (hs : st.valid k) :
    (stepState st).valid (k + 1) := by
  obtain ⟨htv, hpw, hpos, hhead, hzero, hone⟩ := hs
  have hne : st.idxs ≠ [] := by intro h; simp [h] at hhead
  have hpw_map : (st.idxs.map (· + 1)).Pairwise (fun a b => b + 2 ≤ a) := by
    rw [List.pairwise_map]
    exact hpw.imp (by intro a b h; omega)
  have hpos_map : ∀ j ∈ st.idxs.map (· + 1), 1 ≤ j := by
    intro j hj
    rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
    have := hpos i hi
    omega
  have hhead_map : (st.idxs.map (· + 1)).head? = some (k + 1 - 4) := by
    cases h : st.idxs with
    | nil => simp [h] at hhead
    | cons a t =>
      simp only [h, List.head?_cons, Option.some.injEq] at hhead
      simp only [List.map_cons, List.head?_cons, Option.some.injEq]
      omega
  have hlast_map_ne1 : (st.idxs.map (· + 1)).getLast? ≠ some 1 := by
    intro h
    have hmem : 1 ∈ st.idxs.map (· + 1) := List.mem_of_getLast? h
    rcases List.mem_map.mp hmem with ⟨i, hi, hi1⟩
    have := hpos i hi
    omega
  cases htail : st.tail with
  | ones a m =>
    simp only [htail, Tail.valid] at htv
    simp only [stepState, htail]
    by_cases h2 : (st.idxs.getLast? == some 2) = true
    · simp only [h2, ↓reduceIte]
      refine ⟨⟨by omega, by omega, by omega⟩, hpw_map, hpos_map, hhead_map, ?_, ?_⟩
      · rintro ⟨m', hm' | hm'⟩ <;> simp at hm'
      · intro h; exact absurd h hlast_map_ne1
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hne2 : st.idxs.getLast? ≠ some 2 := by
        intro h; exact h2 (by simp [h])
      cases a with
      | zero =>
        refine ⟨⟨by omega, by omega⟩, hpw_map, hpos_map, hhead_map, ?_, ?_⟩
        · intro _ j hj
          rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
          obtain ⟨x, hx⟩ : ∃ x, st.idxs.getLast? = some x :=
            ⟨st.idxs.getLast hne, List.getLast?_eq_getLast_of_ne_nil hne⟩
          have hx_ne2 : x ≠ 2 := by intro h; exact hne2 (by rw [hx, h])
          have hx_ne1 : x ≠ 1 := by
            intro h
            have := hone (by rw [hx, h])
            rcases this with ⟨a', m', hm'⟩
            rw [htail] at hm'
            cases hm'
          have h1x : 1 ≤ x := hpos x (List.mem_of_getLast? hx)
          have hxi : x ≤ i := pairwise_last_le hpw hx i hi
          omega
        · intro h; exact absurd h hlast_map_ne1
      | succ a' =>
        refine ⟨⟨by omega, by omega, by omega⟩, hpw_map, hpos_map, hhead_map, ?_, ?_⟩
        · rintro ⟨m', hm' | hm'⟩ <;> simp at hm'
        · intro h; exact absurd h hlast_map_ne1
  | zero m =>
    simp only [htail, Tail.valid] at htv
    simp only [stepState, htail]
    have hge3 : ∀ j ∈ st.idxs, 3 ≤ j := hzero ⟨m, Or.inl htail⟩
    refine ⟨⟨by omega, by omega⟩, hpw_map, hpos_map, hhead_map, ?_, ?_⟩
    · intro _ j hj
      rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
      have := hge3 i hi
      omega
    · intro h; exact absurd h hlast_map_ne1
  | zeroZero m =>
    simp only [htail, Tail.valid] at htv
    simp only [stepState, htail]
    have hge3 : ∀ j ∈ st.idxs, 3 ≤ j := hzero ⟨m, Or.inr htail⟩
    refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hpw_map, List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      have := hge3 i hi
      omega
    · intro j hj
      rcases List.mem_append.mp hj with hj' | hj'
      · exact hpos_map j hj'
      · simp only [List.mem_singleton] at hj'; omega
    · cases h : st.idxs with
      | nil => simp [h] at hhead
      | cons a t =>
        simp only [h, List.head?_cons, Option.some.injEq] at hhead
        simp only [List.map_cons, List.cons_append, List.head?_cons, Option.some.injEq]
        omega
    · rintro ⟨m', hm' | hm'⟩ <;> simp at hm'
    · intro _
      refine ⟨m - 4, m + 1, ?_⟩
      rw [show m - 3 = (m - 4) + 1 by omega]

lemma state_valid : ∀ k : ℕ, 7 ≤ k → (state k).valid k
  | k, hk => by
    obtain ⟨d, rfl⟩ : ∃ d, k = 7 + d := ⟨k - 7, by omega⟩
    clear hk
    induction d with
    | zero =>
      simp only [Nat.add_zero, state_seven]
      refine ⟨⟨by omega, by omega, by omega⟩, List.pairwise_singleton _ _, ?_, rfl, ?_, ?_⟩
      · intro j hj; simp only [List.mem_singleton] at hj; omega
      · rintro ⟨m', hm' | hm'⟩ <;> simp at hm'
      · intro h; simp at h
    | succ d ih =>
      rw [show 7 + (d + 1) = (7 + d) + 1 by omega, state_succ (by omega)]
      exact stepState_valid (by omega) ih

lemma clean_flatten_map {idxs : List ℕ} (hcl : ∀ j ∈ idxs, Clean (v j)) :
    Clean (idxs.map v).flatten := by
  induction idxs with
  | nil => exact Clean.nil
  | cons a t ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact (hcl a (List.mem_cons_self ..)).append (ih (fun j hj => hcl j (List.mem_cons_of_mem _ hj)))

lemma scan_flatten_map {idxs : List ℕ} (hcl : ∀ j ∈ idxs, Clean (v j)) :
    scan (idxs.map v).flatten = ((idxs.map (· + 1)).map v).flatten := by
  induction idxs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [(hcl a (List.mem_cons_self ..)).scan_append, ← v_succ,
      ih (fun j hj => hcl j (List.mem_cons_of_mem _ hj))]

lemma clean_state_toList {k : ℕ} {st : State} (hs : st.valid k)
    (hcl : ∀ j ∈ st.idxs, j ≠ 2 → Clean (v j)) : Clean st.toList := by
  obtain ⟨htv, hpw, hpos, _, hzero, _⟩ := hs
  by_cases h2 : st.idxs.getLast? = some 2
  · obtain ⟨init, hinit, hne2⟩ := split_last_two hpw h2
    have hones : ∃ a m, st.tail = .ones a m := by
      cases htail : st.tail with
      | ones a m => exact ⟨a, m, rfl⟩
      | zero m =>
        have h3 := hzero ⟨m, Or.inl htail⟩ 2 (List.mem_of_getLast? h2)
        omega
      | zeroZero m =>
        have h3 := hzero ⟨m, Or.inr htail⟩ 2 (List.mem_of_getLast? h2)
        omega
    obtain ⟨a, m, htail⟩ := hones
    simp only [htail, Tail.valid] at htv
    have hcl_init : Clean (init.map v).flatten :=
      clean_flatten_map fun j hj =>
        hcl j (by rw [hinit]; exact List.mem_append_left _ hj) (hne2 j hj)
    have hcl_tail : Clean (true :: st.tail.toList) := by
      rw [htail]
      change Clean (true :: (List.replicate (a + 1) true ++ false :: cascade m))
      rw [← List.cons_append, ← List.replicate_succ]
      exact Clean.ones_zero_append (a + 1) (cascade_clean m (by omega))
    simp only [State.toList, hinit, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, List.append_assoc]
    exact hcl_init.append (clean_v2_append hcl_tail)
  · have hne2 := pairwise_ne_two_init hpw hpos h2
    exact (clean_flatten_map fun j hj => hcl j hj (hne2 j hj)).append (Tail.clean htv)

lemma scan_state_toList {k : ℕ} {st : State} (hs : st.valid k)
    (hcl : ∀ j ∈ st.idxs, j ≠ 2 → Clean (v j)) :
    scan st.toList = (stepState st).toList := by
  obtain ⟨htv, hpw, hpos, _, hzero, _⟩ := hs
  by_cases h2 : st.idxs.getLast? = some 2
  · obtain ⟨init, hinit, hne2⟩ := split_last_two hpw h2
    have hones : ∃ a m, st.tail = .ones a m := by
      cases htail : st.tail with
      | ones a m => exact ⟨a, m, rfl⟩
      | zero m =>
        have h3 := hzero ⟨m, Or.inl htail⟩ 2 (List.mem_of_getLast? h2)
        omega
      | zeroZero m =>
        have h3 := hzero ⟨m, Or.inr htail⟩ 2 (List.mem_of_getLast? h2)
        omega
    obtain ⟨a, m, htail⟩ := hones
    simp only [htail, Tail.valid] at htv
    have hcl_init : ∀ j ∈ init, Clean (v j) := fun j hj =>
      hcl j (by rw [hinit]; exact List.mem_append_left _ hj) (hne2 j hj)
    have h2b : (st.idxs.getLast? == some 2) = true := by simp [h2]
    simp only [State.toList, stepState, htail, h2b, ↓reduceIte]
    simp only [hinit, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, List.append_assoc]
    rw [(clean_flatten_map hcl_init).scan_append, scan_flatten_map hcl_init,
      scan_v2_append, Tail.scan_true_ones htv.1]
  · have hne2 := pairwise_ne_two_init hpw hpos h2
    have hcl_all : ∀ j ∈ st.idxs, Clean (v j) := fun j hj => hcl j hj (hne2 j hj)
    have h2b : (st.idxs.getLast? == some 2) = false := by
      simp [h2]
    simp only [State.toList]
    rw [(clean_flatten_map hcl_all).scan_append, scan_flatten_map hcl_all]
    cases htail : st.tail with
    | ones a m =>
      simp only [htail, Tail.valid] at htv
      cases a with
      | zero =>
        simp only [stepState, htail, h2b, Bool.false_eq_true, ↓reduceIte]
        rw [Tail.scan_ones_zero htv.1]
      | succ a' =>
        simp only [stepState, htail, h2b, Bool.false_eq_true, ↓reduceIte]
        rw [Tail.scan_ones_succ htv.1]
    | zero m =>
      simp only [htail, Tail.valid] at htv
      simp only [stepState, htail]
      rw [Tail.scan_zero htv.1]
    | zeroZero m =>
      simp only [htail, Tail.valid] at htv
      simp only [stepState, htail, List.map_append, List.flatten_append,
        List.map_singleton, List.flatten_singleton, List.append_assoc]
      rw [Tail.scan_zeroZero htv.1]

/-- Decidable cleanliness check for small base words `v 0 .. v 6`. -/
def isClean : List Bool → Bool
  | [] => true
  | false :: false :: t => isClean t
  | false :: true :: t => isClean t
  | true :: false :: t => isClean t
  | true :: true :: t => isClean (true :: t)
  | _ => false

lemma isClean_sound : ∀ l : List Bool, isClean l = true → Clean l
  | [], _ => Clean.nil
  | false :: false :: t, h => Clean.zz (isClean_sound t h)
  | false :: true :: t, h => Clean.zo (isClean_sound t h)
  | true :: false :: t, h => Clean.oz (isClean_sound t h)
  | true :: true :: t, h => Clean.oo (isClean_sound (true :: t) h)
  | [false], h => by simp [isClean] at h
  | [true], h => by simp [isClean] at h

lemma v_base_clean :
    isClean (v 0) = true ∧ isClean (v 1) = true ∧ isClean (v 3) = true ∧
    isClean (v 4) = true ∧ isClean (v 5) = true ∧ isClean (v 6) = true := by decide

lemma v7_eq : v 7 = v 6 ++ (state 7).toList := by decide

/-- Main structural theorem: `v k` is clean for all `k != 2` and satisfies the
exact symbolic decomposition `v k = v (k - 1) ++ (state k).toList` for all `k >= 7`. -/
theorem v_structure : ∀ k : ℕ,
    (k ≠ 2 → Clean (v k)) ∧
    (7 ≤ k → v k = v (k - 1) ++ (state k).toList) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk7 : k < 7
    · refine ⟨?_, fun h => by omega⟩
      intro hne2
      interval_cases k
      · exact isClean_sound _ v_base_clean.1
      · exact isClean_sound _ v_base_clean.2.1
      · exact absurd rfl hne2
      · exact isClean_sound _ v_base_clean.2.2.1
      · exact isClean_sound _ v_base_clean.2.2.2.1
      · exact isClean_sound _ v_base_clean.2.2.2.2.1
      · exact isClean_sound _ v_base_clean.2.2.2.2.2
    · by_cases heq7 : k = 7
      · subst heq7
        have hst7 : (state 7).valid 7 := state_valid 7 (by omega)
        have hcl7 : Clean (state 7).toList := clean_state_toList hst7 fun j hj hj2 => by
          have hj_lt : j < 7 := by
            simp only [state_seven, List.mem_singleton] at hj
            omega
          exact (ih j hj_lt).1 hj2
        refine ⟨fun _ => ?_, fun _ => v7_eq⟩
        rw [v7_eq]
        exact (ih 6 (by omega)).1 (by omega) |>.append hcl7
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hk'7 : 7 ≤ k' := by omega
        have hcl_k' : Clean (v k') := (ih k' (by omega)).1 (by omega)
        have hcl_prev : Clean (v (k' - 1)) := (ih (k' - 1) (by omega)).1 (by omega)
        have hdecomp_k' : v k' = v (k' - 1) ++ (state k').toList := (ih k' (by omega)).2 hk'7
        have hval_k' : (state k').valid k' := state_valid k' hk'7
        have hval_succ : (state (k' + 1)).valid (k' + 1) := state_valid (k' + 1) (by omega)
        have hidx_lt : ∀ j ∈ (state k').idxs, j < k' + 1 := by
          intro j hj
          have hpw := hval_k'.2.1
          have hhead := hval_k'.2.2.2.1
          cases h : (state k').idxs with
          | nil => simp [h] at hj
          | cons a t =>
            simp only [h, List.head?_cons, Option.some.injEq] at hhead
            rw [h] at hj hpw
            rcases List.mem_cons.mp hj with rfl | hj'
            · omega
            · rw [List.pairwise_cons] at hpw
              have := hpw.1 j hj'
              omega
        have hscan_st : scan (state k').toList = (state (k' + 1)).toList := by
          rw [state_succ hk'7]
          exact scan_state_toList hval_k' fun j hj hj2 => (ih j (hidx_lt j hj)).1 hj2
        have hdecomp_succ : v (k' + 1) = v k' ++ (state (k' + 1)).toList := by
          calc v (k' + 1)
              = scan (v k') := v_succ k'
            _ = scan (v (k' - 1) ++ (state k').toList) := by rw [hdecomp_k']
            _ = scan (v (k' - 1)) ++ scan (state k').toList := hcl_prev.scan_append _
            _ = v (k' - 1 + 1) ++ (state (k' + 1)).toList := by rw [← v_succ, hscan_st]
            _ = v k' ++ (state (k' + 1)).toList := by rw [show k' - 1 + 1 = k' by omega]
        have hidx_succ_lt : ∀ j ∈ (state (k' + 1)).idxs, j < k' + 1 := by
          intro j hj
          have hpw := hval_succ.2.1
          have hhead := hval_succ.2.2.2.1
          cases h : (state (k' + 1)).idxs with
          | nil => simp [h] at hj
          | cons a t =>
            simp only [h, List.head?_cons, Option.some.injEq] at hhead
            rw [h] at hj hpw
            rcases List.mem_cons.mp hj with rfl | hj'
            · omega
            · rw [List.pairwise_cons] at hpw
              have := hpw.1 j hj'
              omega
        have hcl_st_succ : Clean (state (k' + 1)).toList :=
          clean_state_toList hval_succ fun j hj hj2 => (ih j (hidx_succ_lt j hj)).1 hj2
        refine ⟨fun _ => ?_, fun _ => by simpa using hdecomp_succ⟩
        rw [hdecomp_succ]
        exact hcl_k'.append hcl_st_succ

lemma v_clean {k : ℕ} (hk : k ≠ 2) : Clean (v k) := (v_structure k).1 hk

lemma v_decomp {k : ℕ} (hk : 7 ≤ k) : v k = v (k - 1) ++ (state k).toList := (v_structure k).2 hk

lemma v_ends_true : ∀ k : ℕ, 3 ≤ k → ∃ p : List Bool, v k = p ++ [true] := by
  intro k hk
  by_cases hk7 : k < 7
  · interval_cases k
    · exact ⟨[false, false, true, false, false, true, true, false, false], by decide⟩
    · exact ⟨(v 4).dropLast, by decide⟩
    · exact ⟨(v 5).dropLast, by decide⟩
    · exact ⟨(v 6).dropLast, by decide⟩
  · have hval := state_valid k (by omega)
    obtain ⟨p, hp⟩ := Tail.ends_true hval.1
    refine ⟨v (k - 1) ++ ((state k).idxs.map v).flatten ++ p, ?_⟩
    rw [v_decomp (by omega), State.toList, hp]
    simp [List.append_assoc]

lemma v_prefix_step : ∀ k : ℕ, 3 ≤ k → v k <+: v (k + 1) := by
  intro k hk
  by_cases hk6 : k < 6
  · interval_cases k
    · exact ⟨[false, true, true, false, false, true], by decide⟩
    · exact ⟨[false, false, true, false, true, true, false, false, true], by decide⟩
    · exact ⟨(v 6).drop (v 5).length, by decide⟩
  · refine ⟨(state (k + 1)).toList, ?_⟩
    have h := v_decomp (k := k + 1) (by omega)
    simpa using h.symm

lemma v_prefix {k k' : ℕ} (hk : 3 ≤ k) (hle : k ≤ k') : v k <+: v k' := by
  induction hle with
  | refl => exact List.prefix_refl _
  | @step m hm ih => exact ih.trans (v_prefix_step m (le_trans hk hm))

lemma iterate_eq_v_append_true : ∀ k : ℕ, 3 ≤ k → iterate k = v k ++ [true] := by
  intro k hk
  obtain ⟨d, rfl⟩ : ∃ d, k = 3 + d := ⟨k - 3, by omega⟩
  clear hk
  induction d with
  | zero => decide
  | succ d ih =>
    have hiter : iterate (3 + (d + 1)) = rewrite (iterate (3 + d)) :=
      Function.iterate_succ_apply' rewrite (3 + d) [false, false]
    rw [hiter, ih, (v_clean (by omega)).rewrite_append, ← v_succ]
    rfl

lemma v_count_ge : ∀ k : ℕ, 3 ≤ k → k ≤ (v k).count true := by
  intro k hk
  obtain ⟨d, rfl⟩ : ∃ d, k = 3 + d := ⟨k - 3, by omega⟩
  clear hk
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases h6 : 3 + d < 6
    · have hd3 : d < 3 := by omega
      interval_cases d
      · decide
      · decide
      · decide
    · have hdecomp := v_decomp (k := 3 + (d + 1)) (by omega)
      rw [show 3 + (d + 1) - 1 = 3 + d by omega] at hdecomp
      have hval := state_valid (3 + (d + 1)) (by omega)
      obtain ⟨p, hp⟩ := Tail.ends_true hval.1
      rw [hdecomp, State.toList, hp]
      simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte]
      omega

lemma v_length_ge (k : ℕ) (hk : 3 ≤ k) : k ≤ (v k).length :=
  le_trans (v_count_ge k hk) List.count_le_length

lemma v_length_pos (k : ℕ) (hk : 3 ≤ k) : 1 ≤ (v k).length := by
  have := v_length_ge k hk; omega

/-- Construct the limit word `w` directly from settled prefixes `v`. -/
def limitWord (j : ℕ) : Bool := (v (j + 4)).getD j false

lemma limitWord_eq_v {k j : ℕ} (hk : 3 ≤ k) (hj : j < (v k).length) :
    (v k)[j]? = some (limitWord j) := by
  unfold limitWord
  have h1 : j < (v (j + 4)).length := by have := v_length_ge (j + 4) (by omega); omega
  have hgetD : (v (j + 4))[j]? = some ((v (j + 4)).getD j false) := by
    rw [List.getElem?_eq_getElem h1, List.getD_eq_getElem _ _ h1]
  by_cases hle : k ≤ j + 4
  · obtain ⟨t, ht⟩ := v_prefix hk hle
    have hpre : (v (j + 4))[j]? = (v k)[j]? := by
      rw [← ht, List.getElem?_append_left hj]
    rw [← hpre, hgetD]
  · obtain ⟨t, ht⟩ := v_prefix (by omega : 3 ≤ j + 4) (by omega : j + 4 ≤ k)
    rw [← ht, List.getElem?_append_left h1, hgetD]

lemma limitWord_isLimitWord : IsLimitWord limitWord := by
  intro j
  refine ⟨j + 4, fun k hk => ?_⟩
  rw [iterate_eq_v_append_true k (by omega)]
  have hj : j < (v k).length := by have := v_length_ge k (by omega); omega
  rw [List.getElem?_append_left hj, limitWord_eq_v (by omega) hj]

lemma limitWord_infinite_ones : Set.Infinite {j : ℕ | limitWord j = true} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hp⟩ := v_ends_true (N + 4) (by omega)
  have hlen : (v (N + 4)).length = p.length + 1 := by simp [hp]
  have hge : N + 4 ≤ p.length + 1 := by rw [← hlen]; exact v_length_ge (N + 4) (by omega)
  refine ⟨p.length, ?_, by omega⟩
  have h1 := limitWord_eq_v (k := N + 4) (j := p.length) (by omega) (by omega)
  have h2 : (v (N + 4))[p.length]? = some true := by
    simp [hp]
  rw [h2, Option.some.injEq] at h1
  exact h1.symm

/-- Construct the 1-indexed sequence of positions of `1` in `limitWord`. -/
noncomputable def onePos (n : ℕ) : ℕ := Nat.nth (fun j => limitWord j = true) (n - 1) + 1

lemma onePos_isOnePositions : IsOnePositions limitWord onePos := by
  have hinf := limitWord_infinite_ones
  refine ⟨fun n _ => Nat.succ_pos _, fun n hn => ?_, fun j => ?_⟩
  · unfold onePos
    have hlt : n - 1 < n := by omega
    have hmono := Nat.nth_strictMono hinf hlt
    simp only [Nat.add_sub_cancel]
    omega
  · constructor
    · intro hj
      refine ⟨Nat.count (fun i => limitWord i = true) j + 1, by omega, ?_⟩
      unfold onePos
      simp only [Nat.add_sub_cancel]
      rw [Nat.nth_count hj]
    · rintro ⟨n, hn, hEq⟩
      unfold onePos at hEq
      have hj : Nat.nth (fun i => limitWord i = true) (n - 1) = j := by omega
      rw [← hj]
      exact Nat.nth_mem_of_infinite hinf (n - 1)

lemma count_prefix_eq_list_count : ∀ (l : List Bool),
    (∀ j < l.length, limitWord j = l[j]!) →
    Nat.count (fun j => limitWord j = true) l.length = l.count true := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton xs b ih =>
    intro h
    rw [List.length_append, List.length_singleton, Nat.count_succ, List.count_append,
      List.count_singleton]
    have hxs : ∀ j < xs.length, limitWord j = xs[j]! := by
      intro j hj
      have hj' : j < (xs ++ [b]).length := by simp; omega
      rw [h j hj', List.getElem!_eq_getElem?_getD, List.getElem?_append_left hj,
        ← List.getElem!_eq_getElem?_getD]
    rw [ih hxs]
    have hb : limitWord xs.length = b := by
      have hj' : xs.length < (xs ++ [b]).length := by simp
      rw [h xs.length hj', List.getElem!_eq_getElem?_getD]
      simp
    cases b <;> simp [hb]

lemma onePos_at_v {k : ℕ} (hk : 3 ≤ k) :
    onePos ((v k).count true) = (v k).length := by
  obtain ⟨p, hp⟩ := v_ends_true k hk
  have hcnt : (v k).count true = p.count true + 1 := by simp [hp]
  have hlen : (v k).length = p.length + 1 := by simp [hp]
  have hagree : ∀ j < p.length, limitWord j = p[j]! := by
    intro j hj
    have hj' : j < (v k).length := by omega
    have h1 := limitWord_eq_v hk hj'
    rw [hp, List.getElem?_append_left hj, List.getElem?_eq_getElem hj, Option.some.injEq] at h1
    rw [← h1, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  have hlast : limitWord p.length = true := by
    have hj' : p.length < (v k).length := by omega
    have h1 := limitWord_eq_v hk hj'
    rw [hp] at h1
    simp only [List.getElem?_append_right (le_refl p.length), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at h1
    exact h1.symm
  have hcount : Nat.count (fun j => limitWord j = true) p.length = p.count true :=
    count_prefix_eq_list_count p hagree
  unfold onePos
  rw [hcnt, Nat.add_sub_cancel, ← hcount, Nat.nth_count hlast, hlen]

/-- Linear-time table computing `((v j).length, (v j).count true)` for `j = 0 .. 6 + n`. -/
def baseHist : List (ℕ × ℕ) :=
  [(2, 0), (4, 1), (7, 3), (10, 4), (16, 7), (25, 11), (39, 18)]

def sumIdxLO (hist : List (ℕ × ℕ)) (idxs : List ℕ) : ℕ × ℕ :=
  idxs.foldl (fun acc j =>
    let lo := hist.getD j (0, 0)
    (acc.1 + lo.1, acc.2 + lo.2)) (0, 0)

def stepTab (p : List (ℕ × ℕ) × State) : List (ℕ × ℕ) × State :=
  let hist := p.1
  let st := p.2
  let prev := hist.getLastD (0, 0)
  let slo := sumIdxLO hist st.idxs
  let tlo := st.tail.lo
  (hist ++ [(prev.1 + slo.1 + tlo.1, prev.2 + slo.2 + tlo.2)], stepState st)

def runTab (n : ℕ) : List (ℕ × ℕ) × State :=
  stepTab^[n] (baseHist, ⟨[3], .ones 0 3⟩)

lemma sumIdxLO_eq (hist : List (ℕ × ℕ)) (idxs : List ℕ)
    (h : ∀ j ∈ idxs, hist.getD j (0, 0) = ((v j).length, (v j).count true)) :
    sumIdxLO hist idxs = ((idxs.map v).flatten.length, (idxs.map v).flatten.count true) := by
  unfold sumIdxLO
  suffices ∀ (acc : ℕ × ℕ),
      idxs.foldl (fun a j => let lo := hist.getD j (0, 0); (a.1 + lo.1, a.2 + lo.2)) acc =
      (acc.1 + (idxs.map v).flatten.length, acc.2 + (idxs.map v).flatten.count true) by
    simpa using this (0, 0)
  induction idxs with
  | nil => intro acc; simp
  | cons a t ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.flatten_cons, List.length_append,
      List.count_append]
    rw [ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), h a (List.mem_cons_self ..)]
    exact Prod.ext (by omega) (by omega)

lemma baseHist_spec :
    ∀ j < 7, baseHist.getD j (0, 0) = ((v j).length, (v j).count true) := by
  intro j hj
  interval_cases j <;> decide

lemma getLastD_eq_getD {α : Type*} : ∀ (l : List α) (d : α), l ≠ [] →
    l.getLastD d = l.getD (l.length - 1) d
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | a :: b :: r, d, _ => by
    have ih := getLastD_eq_getD (b :: r) d (List.cons_ne_nil b r)
    have h1 : (a :: b :: r).getLastD d = (b :: r).getLastD d := rfl
    rw [h1, ih]
    simp [List.getD_eq_getElem?_getD]

lemma runTab_spec : ∀ n : ℕ,
    (runTab n).2 = state (7 + n) ∧
    (runTab n).1.length = 7 + n ∧
    ∀ j < 7 + n, (runTab n).1.getD j (0, 0) = ((v j).length, (v j).count true) := by
  intro n
  induction n with
  | zero => exact ⟨rfl, rfl, baseHist_spec⟩
  | succ n ih =>
    obtain ⟨hst, hlen, hget⟩ := ih
    have hstep : runTab (n + 1) = stepTab (runTab n) :=
      Function.iterate_succ_apply' stepTab n _
    rw [hstep]
    simp only [stepTab, hst]
    have hval := state_valid (7 + n) (by omega)
    have hidx_lt : ∀ j ∈ (state (7 + n)).idxs, j < 7 + n := by
      intro j hj
      have hpw := hval.2.1
      have hhead := hval.2.2.2.1
      cases h : (state (7 + n)).idxs with
      | nil => simp [h] at hj
      | cons a t =>
        simp only [h, List.head?_cons, Option.some.injEq] at hhead
        rw [h] at hj hpw
        rcases List.mem_cons.mp hj with rfl | hj'
        · omega
        · rw [List.pairwise_cons] at hpw
          have := hpw.1 j hj'
          omega
    have hprev : (runTab n).1.getLastD (0, 0) = ((v (6 + n)).length, (v (6 + n)).count true) := by
      have hne : (runTab n).1 ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
      rw [getLastD_eq_getD _ _ hne, hlen, show 7 + n - 1 = 6 + n by omega]
      exact hget (6 + n) (by omega)
    have hsl : sumIdxLO (runTab n).1 (state (7 + n)).idxs =
        (((state (7 + n)).idxs.map v).flatten.length,
         ((state (7 + n)).idxs.map v).flatten.count true) :=
      sumIdxLO_eq _ _ (fun j hj => hget j (hidx_lt j hj))
    have htlo := Tail.lo_eq hval.1
    have hnew : ((runTab n).1.getLastD (0, 0)).1 +
        (sumIdxLO (runTab n).1 (state (7 + n)).idxs).1 + (state (7 + n)).tail.lo.1 =
        (v (7 + n)).length ∧
        ((runTab n).1.getLastD (0, 0)).2 +
        (sumIdxLO (runTab n).1 (state (7 + n)).idxs).2 + (state (7 + n)).tail.lo.2 =
        (v (7 + n)).count true := by
      have hdec := v_decomp (k := 7 + n) (by omega)
      rw [show 7 + n - 1 = 6 + n by omega] at hdec
      rw [hprev, hsl, htlo, hdec, State.toList]
      simp [List.length_append, List.count_append, Nat.add_assoc]
    refine ⟨?_, ?_, ?_⟩
    · rw [show 7 + (n + 1) = (7 + n) + 1 by omega, state_succ (by omega)]
    · simp [hlen]; omega
    · intro j hj
      by_cases hlt : j < 7 + n
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
        exact hget j hlt
      · have hjeq : j = 7 + n := by omega
        subst hjeq
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        exact Prod.ext hnew.1 hnew.2

def P : ℕ := 5796950485
def Q : ℕ := 10000000000
def B : ℕ := 10000000000
def E : ℕ := 1080619112320

def checkCertOn (hist : List (ℕ × ℕ)) : Bool :=
  ((hist.getD 65 (0, 0)).1 * P + E == (hist.getD 65 (0, 0)).2 * Q) &&
  ((List.range 89).all fun j =>
    j == 65 || decide ((hist.getD j (0, 0)).2 * Q ≤ (hist.getD j (0, 0)).1 * P)) &&
  ([85, 86, 87, 88].all fun k =>
    decide ((hist.getD k (0, 0)).2 * Q + B * (k * k) ≤ (hist.getD k (0, 0)).1 * P))

lemma cert_true : checkCertOn (runTab 82).1 = true := by decide

lemma cert_65_of_check {hist : List (ℕ × ℕ)} (h : checkCertOn hist = true) :
    (hist.getD 65 (0, 0)).1 * P + E = (hist.getD 65 (0, 0)).2 * Q := by
  simp only [checkCertOn, Bool.and_eq_true] at h
  exact eq_of_beq h.1.1

lemma cert_le_of_check {hist : List (ℕ × ℕ)} (h : checkCertOn hist = true)
    {j : ℕ} (hj : j < 89) (hne : j ≠ 65) :
    (hist.getD j (0, 0)).2 * Q ≤ (hist.getD j (0, 0)).1 * P := by
  simp only [checkCertOn, Bool.and_eq_true, List.all_eq_true] at h
  have hj' := h.1.2 j (List.mem_range.mpr hj)
  have hne' : (j == 65) = false := beq_false_of_ne hne
  simp only [hne', Bool.false_or, decide_eq_true_eq] at hj'
  exact hj'

lemma cert_base_of_check {hist : List (ℕ × ℕ)} (h : checkCertOn hist = true)
    {k : ℕ} (hk1 : 85 ≤ k) (hk2 : k ≤ 88) :
    (hist.getD k (0, 0)).2 * Q + B * (k * k) ≤ (hist.getD k (0, 0)).1 * P := by
  simp only [checkCertOn, Bool.and_eq_true, List.all_eq_true] at h
  have hmem : k ∈ [85, 86, 87, 88] := by
    interval_cases k <;> simp
  have hk' := h.2 k hmem
  simp only [decide_eq_true_eq] at hk'
  exact hk'

lemma cert_65_aux {k : ℕ} (hk : k = 65) : (v k).length * P + E = (v k).count true * Q := by
  have h65 := cert_65_of_check cert_true
  have hspec := (runTab_spec 82).2.2 k (by omega)
  rw [← hk] at h65
  rw [hspec] at h65
  exact h65

lemma cert_65 : (v 65).length * P + E = (v 65).count true * Q := cert_65_aux rfl

lemma cert_le {j : ℕ} (hj : j < 89) (hne : j ≠ 65) :
    (v j).count true * Q ≤ (v j).length * P := by
  have hj' := cert_le_of_check cert_true hj hne
  have hspec := (runTab_spec 82).2.2 j (by omega)
  rw [hspec] at hj'
  exact hj'

lemma cert_base {k : ℕ} (hk1 : 85 ≤ k) (hk2 : k ≤ 88) :
    (v k).count true * Q + B * (k * k) ≤ (v k).length * P := by
  have hk' := cert_base_of_check cert_true hk1 hk2
  have hspec := (runTab_spec 82).2.2 k (by omega)
  rw [hspec] at hk'
  exact hk'

lemma nodup_sum_bound {l : List ℕ} (hnd : l.Nodup)
    (hle : ∀ j ∈ l, j ≠ 65 → (v j).count true * Q ≤ (v j).length * P) :
    (l.map v).flatten.count true * Q ≤ (l.map v).flatten.length * P + E := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.flatten_cons, List.count_append, List.length_append,
      Nat.add_mul]
    by_cases ha : a = 65
    · subst ha
      have hno65 : ∀ j ∈ t, (v j).count true * Q ≤ (v j).length * P := fun j hj =>
        hle j (List.mem_cons_of_mem _ hj) (fun h => hnd.1 (h ▸ hj))
      have htail : (t.map v).flatten.count true * Q ≤ (t.map v).flatten.length * P := by
        clear ih hnd hle
        induction t with
        | nil => simp
        | cons b r ihr =>
          simp only [List.map_cons, List.flatten_cons, List.count_append, List.length_append,
            Nat.add_mul]
          have hb := hno65 b (List.mem_cons_self ..)
          have hr := ihr (fun j hj => hno65 j (List.mem_cons_of_mem _ hj))
          omega
      have h65 := cert_65
      omega
    · have ha_le := hle a (List.mem_cons_self ..) ha
      have ht_le := ih hnd.2 (fun j hj => hle j (List.mem_cons_of_mem _ hj))
      omega

/-- Key inductive bound: for all `k >= 85`, `(v k).count true * Q + B * k^2 <= (v k).length * P`. -/
theorem upper_density_bound : ∀ k : ℕ, 85 ≤ k →
    (v k).count true * Q + B * (k * k) ≤ (v k).length * P := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk85
    by_cases hk89 : k < 89
    · exact cert_base hk85 (by omega)
    · have hval := state_valid k (by omega)
      have hpw := hval.2.1
      have hhead := hval.2.2.2.1
      cases hidxs : (state k).idxs with
      | nil => simp [hidxs] at hhead
      | cons a rest =>
        simp only [hidxs, List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        rw [hidxs, List.pairwise_cons] at hpw
        have hnd_rest : rest.Nodup := hpw.2.imp (by intro x y h; omega)
        have hrest_le : ∀ j ∈ rest, j ≠ 65 → (v j).count true * Q ≤ (v j).length * P := by
          intro j hj hj65
          have hj_lt : j < k := by have := hpw.1 j hj; omega
          by_cases hj85 : j < 85
          · exact cert_le (by omega) hj65
          · have := ih j hj_lt (by omega)
            omega
        have h1 : (v (k - 1)).count true * Q + B * ((k - 1) * (k - 1)) ≤ (v (k - 1)).length * P :=
          ih (k - 1) (by omega) (by omega)
        have h2 : (v (k - 4)).count true * Q + B * ((k - 4) * (k - 4)) ≤ (v (k - 4)).length * P :=
          ih (k - 4) (by omega) (by omega)
        have h3 := nodup_sum_bound hnd_rest hrest_le
        have ht_cnt : (state k).tail.toList.count true ≤ (state k).tail.toList.length :=
          List.count_le_length
        have ht_len : (state k).tail.toList.length ≤ k * k :=
          Tail.length_le (by omega) hval.1
        have ht_bound : (state k).tail.toList.count true * Q ≤
            (state k).tail.toList.length * P + k * k * (Q - P) := by
          have hPQ : P ≤ Q := by decide
          have hmul : (state k).tail.toList.count true * Q ≤ (state k).tail.toList.length * Q :=
            Nat.mul_le_mul_right Q ht_cnt
          have hsplit : (state k).tail.toList.length * Q =
              (state k).tail.toList.length * P + (state k).tail.toList.length * (Q - P) := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hPQ]
          have hmul2 : (state k).tail.toList.length * (Q - P) ≤ k * k * (Q - P) :=
            Nat.mul_le_mul_right (Q - P) ht_len
          omega
        have hdec := v_decomp (k := k) (by omega)
        rw [State.toList, hidxs, List.map_cons, List.flatten_cons] at hdec
        have hL : (v k).length = (v (k - 1)).length + (v (k - 4)).length +
            (rest.map v).flatten.length + (state k).tail.toList.length := by
          rw [hdec]; simp [List.length_append, Nat.add_assoc]
        have hO : (v k).count true = (v (k - 1)).count true + (v (k - 4)).count true +
            (rest.map v).flatten.count true + (state k).tail.toList.count true := by
          rw [hdec]; simp [List.count_append, Nat.add_assoc]
        have hquad : B * (k * k) + E + k * k * (Q - P) ≤
            B * ((k - 1) * (k - 1)) + B * ((k - 4) * (k - 4)) := by
          have hk89' : 89 ≤ k := by omega
          zify [hk89', (by omega : 1 ≤ k), (by omega : 4 ≤ k),
            (by decide : P ≤ Q)]
          norm_num [P, Q, B, E]
          nlinarith
        rw [hL, hO]
        simp only [Nat.add_mul]
        omega

end OMA.P_oeis_a289009_c3

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289009_c3.main) := by
  open OMA.S_oeis_a289009_c3 OMA.P_oeis_a289009_c3 in
  intro hmain
  obtain ⟨m, hlim, hbound⟩ := hmain limitWord onePos limitWord_isLimitWord onePos_isOnePositions
  let f : ℕ → ℕ := fun k => (v k).count true
  have hf_atTop : Filter.Tendsto f Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun N => ?_
    refine Filter.eventually_atTop.mpr ⟨max N 3, fun k hk => ?_⟩
    exact le_trans (le_max_left N 3) (le_trans hk (v_count_ge k (le_trans (le_max_right N 3) hk)))
  have hsub : Filter.Tendsto (fun k => (onePos (f k) : ℝ) / (f k : ℝ)) Filter.atTop (nhds m) :=
    hlim.comp hf_atTop
  have hQP_le_m : (Q : ℝ) / (P : ℝ) ≤ m := by
    refine ge_of_tendsto hsub ?_
    refine Filter.eventually_atTop.mpr ⟨85, fun k hk => ?_⟩
    have hfk_pos : (0 : ℝ) < (f k : ℝ) := by
      have : 1 ≤ f k := le_trans (by omega) (v_count_ge k (by omega))
      exact_mod_cast this
    have hP_pos : (0 : ℝ) < (P : ℝ) := by norm_num [P]
    have hone_eq : onePos (f k) = (v k).length := onePos_at_v (by omega)
    have hbound_nat : f k * Q ≤ (v k).length * P := by
      have h := upper_density_bound k hk
      exact le_trans (Nat.le_add_right _ _) h
    have hbound_real : (f k : ℝ) * (Q : ℝ) ≤ ((v k).length : ℝ) * (P : ℝ) := by
      exact_mod_cast hbound_nat
    rw [hone_eq, div_le_div_iff₀ hP_pos hfk_pos]
    linarith
  have h65_pos : 1 ≤ f 65 := le_trans (by omega) (v_count_ge 65 (by omega))
  have h65_pos_real : (0 : ℝ) < (f 65 : ℝ) := by exact_mod_cast h65_pos
  have hP_pos : (0 : ℝ) < (P : ℝ) := by norm_num [P]
  have h65_lt : (onePos (f 65) : ℝ) / (f 65 : ℝ) < (Q : ℝ) / (P : ℝ) := by
    rw [onePos_at_v (by omega), div_lt_div_iff₀ h65_pos_real hP_pos]
    have h65_nat : (v 65).length * P < f 65 * Q := by
      have h := cert_65
      have hE : 0 < E := by decide
      dsimp only [f]
      omega
    have h65_real : ((v 65).length : ℝ) * (P : ℝ) < (f 65 : ℝ) * (Q : ℝ) := by
      exact_mod_cast h65_nat
    linarith
  have hneg := (hbound (f 65) h65_pos).2
  linarith
