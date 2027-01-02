import OMAStatements.S_oeis_a007780_c2

open OMA.S_oeis_a007780_c2

namespace OMA

private instance : DecidableEq Place := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro e; cases e)

private def Good (h : Board) (p : Place) : Prop :=
  ∃ h', Turn h p h' ∧ Winnable h'

private theorem win_iff (h : Board) :
    Winnable h ↔ (h.left = 0 ∧ h.right = 0) ∨
      (0 < h.left ∧ Good h .left) ∨ (0 < h.right ∧ Good h .right) := by
  constructor
  · intro w
    cases w with
    | won _ l r => exact Or.inl ⟨l, r⟩
    | move _ p h' hp hn ht hw =>
      cases p with
      | left => exact Or.inr (Or.inl ⟨hn, h', ht, hw⟩)
      | right => exact Or.inr (Or.inr ⟨hn, h', ht, hw⟩)
      | ruma => exact (hp rfl).elim
  · rintro (⟨l, r⟩ | ⟨hn, h', ht, hw⟩ | ⟨hn, h', ht, hw⟩)
    · exact Winnable.won _ l r
    · exact Winnable.move _ .left h' (by decide) hn ht hw
    · exact Winnable.move _ .right h' (by decide) hn ht hw

private theorem good_iff (h : Board) (p : Place) :
    Good h p ↔
      if (sowFrom h p).1 = .ruma then Winnable (sowFrom h p).2
      else 2 ≤ (sowFrom h p).2.count (sowFrom h p).1 ∧
        Good (sowFrom h p).2 (sowFrom h p).1 := by
  by_cases e : (sowFrom h p).1 = .ruma
  · rw [if_pos e]
    constructor
    · rintro ⟨h', ht, hw⟩
      cases ht with
      | stop => exact hw
      | relay _ _ _ ne => exact (ne e).elim
    · intro hw
      exact ⟨_, Turn.stop _ _ e, hw⟩
  · rw [if_neg e]
    constructor
    · rintro ⟨h', ht, hw⟩
      cases ht with
      | stop _ _ he => exact (e he).elim
      | relay _ _ _ _ hn ht => exact ⟨hn, h', ht, hw⟩
    · rintro ⟨hn, h', ht, hw⟩
      exact ⟨h', Turn.relay _ _ _ e hn ht, hw⟩

private theorem sow_three (k : ℕ) (p : Place) (l r t : ℕ) :
    sow (3 * k) p ⟨l, r, t⟩ = (p, ⟨l + k, r + k, t + k⟩) := by
  induction k generalizing l r t with
  | zero => simp [sow]
  | succ k ih =>
    rw [show 3 * (k + 1) = (3 * k + 1) + 1 + 1 by omega]
    cases p <;> simp [sow, Place.next, Board.drop, ih, Nat.add_left_comm, Nat.add_comm]

private theorem power_bad (i : ℕ) (hi : 0 < i) (b t : ℕ) :
    ¬ Good ⟨3 ^ i, b, t⟩ .left ∧ ¬ Good ⟨b, 3 ^ i, t⟩ .right := by
  induction i generalizing b t with
  | zero => omega
  | succ i ih =>
    have e : 3 ^ (i + 1) = 3 * 3 ^ i := by rw [pow_succ, Nat.mul_comm]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · constructor <;> rw [good_iff, e] <;>
        simp [sowFrom, Board.count, Board.lift, sow, Place.next, Board.drop]
    · constructor
      · rw [good_iff, e]
        simpa [sowFrom, Board.count, Board.lift, sow_three] using
          fun _ : 2 ≤ 3 ^ i => (ih hpos (b + 3 ^ i) (t + 3 ^ i)).1
      · rw [good_iff, e]
        simpa [sowFrom, Board.count, Board.lift, sow_three] using
          fun _ : 2 ≤ 3 ^ i => (ih hpos (b + 3 ^ i) (t + 3 ^ i)).2

private theorem double_bad (i j b t : ℕ) (hb : b + 3 ^ i = 3 ^ (j + 1)) :
    ¬ Good ⟨2 * 3 ^ i, b, t⟩ .left ∧ ¬ Good ⟨b, 2 * 3 ^ i, t⟩ .right := by
  induction i generalizing b t with
  | zero =>
    have hp := power_bad (j + 1) (by omega) 0 (t + 1)
    have hn : b + 1 = 3 ^ (j + 1) := by simpa using hb
    constructor
    · rw [good_iff]
      change ¬ (if Place.ruma = .ruma then Winnable ⟨0, b + 1, t + 1⟩ else _)
      rw [if_pos rfl, win_iff, hn]
      have hpos : 0 < 3 ^ (j + 1) := by positivity
      simp [Nat.ne_of_gt hpos, hp.2]
    · rw [good_iff]
      change ¬ (if Place.left = .ruma then Winnable ⟨b + 1, 0, t + 1⟩
        else 2 ≤ b + 1 ∧ Good ⟨b + 1, 0, t + 1⟩ .left)
      simp [hn, hp.1]
  | succ i ih =>
    have e : 3 ^ (i + 1) = 3 * 3 ^ i := by rw [pow_succ, Nat.mul_comm]
    have hs : 2 * 3 ^ (i + 1) = 3 * (2 * 3 ^ i) := by rw [e]; ring
    have hh : b + 2 * 3 ^ i + 3 ^ i = 3 ^ (j + 1) := by rw [e] at hb; omega
    constructor
    · rw [good_iff, hs]
      simpa [sowFrom, Board.count, Board.lift, sow_three] using
        fun _ : 1 ≤ 3 ^ i => (ih _ (t + 2 * 3 ^ i) hh).1
    · rw [good_iff, hs]
      simpa [sowFrom, Board.count, Board.lift, sow_three] using
        fun _ : 1 ≤ 3 ^ i => (ih _ (t + 2 * 3 ^ i) hh).2

private def merge : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | some false, b => b
  | none, _ => none

private def game (h : Board) : Option Place → Prop
  | none => Winnable h
  | some p => Good h p

private theorem sow_add (m n : ℕ) (p : Place) (h : Board) :
    sow (m + n) p h = sow n (sow m p h).1 (sow m p h).2 := by
  induction m generalizing p h with
  | zero => simp [sow]
  | succ m ih => rw [Nat.succ_add]; exact ih _ _

private def sowFast (n : ℕ) (p : Place) (h : Board) : Place × Board :=
  let k := n / 3
  sow (n % 3) p ⟨h.left + k, h.right + k, h.ruma + k⟩

private theorem sowFast_eq (n : ℕ) (p : Place) (h : Board) :
    sowFast n p h = sow n p h := by
  cases h with
  | mk l r t =>
    calc
      _ = sow (3 * (n / 3) + n % 3) p ⟨l, r, t⟩ := by
        rw [sow_add, sow_three]
        rfl
      _ = _ := by rw [Nat.div_add_mod]

private def check : ℕ → Board → Option Place → Option Bool
  | 0, _, _ => none
  | k + 1, h, none =>
    if h.left = 0 ∧ h.right = 0 then some true
    else merge (if 0 < h.left then check k h (some .left) else some false)
      (if 0 < h.right then check k h (some .right) else some false)
  | k + 1, h, some p =>
    let (q, h') := sowFast (h.count p) p (h.lift p)
    if q = .ruma then check k h' none
    else if 2 ≤ h'.count q then check k h' (some q)
    else some false

private theorem merge_correct {x y : Option Bool} {P Q : Prop}
    (hx : ∀ a, x = some a → (a = true ↔ P))
    (hy : ∀ a, y = some a → (a = true ↔ Q)) :
    ∀ a, merge x y = some a → (a = true ↔ P ∨ Q) := by
  intro a ha
  cases x with
  | none => simp [merge] at ha
  | some b =>
    have hP := hx b rfl
    cases b with
    | false =>
      change y = some a at ha
      have hn : ¬ P := by simpa using hP
      rw [or_iff_right hn]
      exact hy a ha
    | true =>
      change some true = some a at ha
      cases ha
      simp [hP.mp rfl]

private theorem check_correct (k : ℕ) (h : Board) (p : Option Place) (a : Bool)
    (ha : check k h p = some a) : a = true ↔ game h p := by
  induction k generalizing h p a with
  | zero => simp [check] at ha
  | succ k ih =>
    cases p with
    | none =>
      simp only [game, win_iff]
      by_cases hz : h.left = 0 ∧ h.right = 0
      · simp_all [check]
      · simp only [check, if_neg hz] at ha
        rw [or_iff_right hz]
        apply merge_correct _ _ _ ha
        · intro b hb
          by_cases hp : 0 < h.left
          · rw [if_pos hp] at hb
            exact (ih h (some .left) b hb).trans (and_iff_right hp).symm
          · simp [hp] at hb ⊢
            simp [← hb]
        · intro b hb
          by_cases hp : 0 < h.right
          · rw [if_pos hp] at hb
            exact (ih h (some .right) b hb).trans (and_iff_right hp).symm
          · simp [hp] at hb ⊢
            simp [← hb]
    | some p =>
      rw [show game h (some p) = Good h p from rfl, good_iff]
      generalize he : sowFrom h p = out
      rcases out with ⟨q, h'⟩
      change sow (h.count p) p (h.lift p) = (q, h') at he
      by_cases hq : q = .ruma
      · simp only [check, sowFast_eq, he, hq, if_true] at ha ⊢
        exact ih h' none a ha
      · by_cases hn : 2 ≤ h'.count q
        · simp only [check, sowFast_eq, he, hq, hn, if_false, if_true, true_and] at ha ⊢
          exact ih h' (some q) a ha
        · simp only [check, sowFast_eq, he, hq, hn, if_false, false_and] at ha ⊢
          simp [← Option.some.inj ha]

private def listed (n : ℕ) : Prop :=
  n ∈ ([1, 2, 3, 6, 9, 11, 18, 20, 27, 30, 54, 81, 162, 168] : List ℕ)

private instance (n : ℕ) : Decidable (listed n) := by
  unfold listed
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem finite_check : ∀ n : Fin 201,
    check 100 ⟨n, n, 0⟩ none = some (decide (n.val = 0) || !decide (listed n)) := by
  decide +kernel

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a007780_c2.main := by
  have finite (n : ℕ) (hn : n ≤ 200) : Losing n ↔ listed n := by
    have he := check_correct 100 ⟨n, n, 0⟩ none _ (finite_check ⟨n, by omega⟩)
    change (_ = true ↔ Winnable ⟨n, n, 0⟩) at he
    by_cases hz : n = 0
    · subst n
      simp [Losing, listed]
    · rw [Losing, and_iff_right (Nat.pos_of_ne_zero hz), ← he]
      simp [hz]
  refine ⟨?_, ?_, finite⟩
  · intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact (finite 1 (by decide)).2 (by decide)
    · have hp : 0 < 3 ^ i := by positivity
      have hb := power_bad i hi (3 ^ i) 0
      simp [Losing, win_iff, hp, Nat.ne_of_gt hp, hb.1, hb.2]
  · intro i
    have hp : 0 < 2 * 3 ^ i := by positivity
    have he : 2 * 3 ^ i + 3 ^ i = 3 ^ (i + 1) := by rw [pow_succ]; omega
    have hb := double_bad i i (2 * 3 ^ i) 0 he
    simp [Losing, win_iff, hp, Nat.ne_of_gt hp, hb.1, hb.2]

