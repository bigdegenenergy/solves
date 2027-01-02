import OMAStatements.S_oeis_a284936_c2

open OMA.S_oeis_a284936_c2

namespace A284936Proof

def tile : Bool → List Bool
  | false => [false, true]
  | true => [true, true, false, false]

def code : Bool → List ℤ
  | false => [0]
  | true => [2, 1]

def sub : Bool → List Bool
  | false => [false, true]
  | true => [true, true, false, false]

def word : ℕ → List Bool
  | 0 => [false]
  | k + 1 => (word k).flatMap sub

theorem tiles (k : ℕ) : (word k).flatMap tile = iter (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((word k).flatMap sub).flatMap tile = (iter (k + 1)).flatMap sigma
    rw [← ih]
    simp only [List.flatMap_assoc]
    rfl

theorem codes (k : ℕ) : (word k).flatMap code = deviations k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [word, deviations, ← ih, List.flatMap_assoc]
    congr 1
    funext b
    cases b <;> decide

theorem devLength (k : ℕ) : (deviations k).length = 3 ^ k := by
  have h (l : List ℤ) : (l.flatMap tau).length = 3 * l.length := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
      have : (tau d).length = 3 := by
        unfold tau
        split <;> first | rfl | (split <;> rfl)
      omega
  induction k with
  | zero => rfl
  | succ k ih => rw [deviations, h, ih, pow_succ, Nat.mul_comm]

theorem stepPrefix (k : ℕ) : iter k <+: iter (k + 1) := by
  induction k with
  | zero => exact ⟨[true], rfl⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨l.flatMap sigma, ?_⟩
    change (iter k).flatMap sigma ++ l.flatMap sigma = (iter (k + 1)).flatMap sigma
    rw [← List.flatMap_append, hl]

theorem iterExtends (k j : ℕ) (h : k ≤ j) : iter k <+: iter j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j hj ih => exact ih.trans (stepPrefix j)

theorem iterLength (k : ℕ) : k + 1 ≤ (iter k).length := by
  have h (l : List Bool) : 2 * l.length ≤ (l.flatMap sigma).length := by
    induction l with
    | nil => simp
    | cons b l ih =>
      cases b <;> simp only [List.flatMap_cons, sigma, List.length_append, List.length_cons, List.length_nil] <;> omega
  induction k with
  | zero => decide
  | succ k ih =>
    have hh := h (iter k)
    change 2 * (iter k).length ≤ (iter k.succ).length at hh
    change k.succ + 1 ≤ (iter k.succ).length
    omega

theorem agrees (k i : ℕ) (hi : i < (iter k).length) :
    A284935 i = (iter k).getD i false := by
  unfold A284935
  let j := max k i
  have hk := iterExtends k j (le_max_left k i)
  have hi' := iterExtends i j (le_max_right k i)
  have hlen := iterLength i
  obtain ⟨a, ha⟩ := hk
  obtain ⟨b, hb⟩ := hi'
  have he : iter k ++ a = iter i ++ b := ha.trans hb.symm
  have hh := congrArg (fun l : List Bool => l.getD i false) he
  simpa [List.getD, List.getElem?_append, hi, show i < (iter i).length by omega] using hh.symm


def cnt (x : ℕ → Bool) (b : Bool) := Nat.count (fun i => x i = b)

theorem cntStep (x : ℕ → Bool) (b : Bool) (i : ℕ) :
    cnt x b (i + 1) = cnt x b i + if x i = b then 1 else 0 :=
  Nat.count_succ _ _

theorem cntTotal (x : ℕ → Bool) (i : ℕ) : cnt x false i + cnt x true i = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [cntStep, cntStep]; cases h : x i <;> simp [h] <;> omega

def bal (x : ℕ → Bool) (i : ℕ) : ℤ := (i : ℤ) - 2 * (cnt x false i : ℤ)

theorem balStep (x : ℕ → Bool) (i : ℕ) :
    bal x (i + 1) = bal x i + if x i then 1 else -1 := by
  unfold bal
  rw [cntStep]
  cases h : x i <;> simp [h] <;> omega

theorem errZero (x : ℕ → Bool) (i : ℕ) (h : x i = false) :
    zeroError x (cnt x false i + 1) = bal x i := by
  have hn : Nat.nth (fun j => x j = false) (cnt x false i) = i := Nat.nth_count (p := fun j => x j = false) h
  unfold zeroError pos
  rw [Nat.add_sub_cancel, hn]
  unfold bal
  omega

theorem errOne (x : ℕ → Bool) (i : ℕ) (h : x i = true) :
    oneError x (cnt x true i + 1) = bal x (i + 1) := by
  have hn : Nat.nth (fun j => x j = true) (cnt x true i) = i := Nat.nth_count (p := fun j => x j = true) h
  have ht := cntTotal x i
  unfold oneError pos
  rw [Nat.add_sub_cancel, hn, balStep]
  simp only [h, if_true]
  unfold bal
  omega

theorem small (d : ℤ) : d ∈ ({0, 1, 2} : Set ℤ) ↔ 0 ≤ d ∧ d ≤ 2 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

theorem transfer (x : ℕ → Bool)
    (hf : (Set.ofPred (fun i => x i = false)).Infinite)
    (ht : (Set.ofPred (fun i => x i = true)).Infinite) :
    zeroBound x ↔ oneBound x := by
  have hz : zeroBound x ↔ ∀ i, x i = false → 0 ≤ bal x i ∧ bal x i ≤ 2 := by
    constructor
    · intro h i hi
      exact (small _).mp (errZero x i hi ▸ h _ (by omega))
    · intro h n hn
      let i := Nat.nth (fun j => x j = false) (n - 1)
      have hi : x i = false := Nat.nth_mem_of_infinite hf _
      have hc : cnt x false i = n - 1 := Nat.count_nth_of_infinite hf _
      have he := errZero x i hi
      rw [show cnt x false i + 1 = n by omega] at he
      exact (small _).mpr (he.symm ▸ h i hi)
  have ho : oneBound x ↔ ∀ i, x i = true → 0 ≤ bal x (i + 1) ∧ bal x (i + 1) ≤ 2 := by
    constructor
    · intro h i hi
      exact (small _).mp (errOne x i hi ▸ h _ (by omega))
    · intro h n hn
      let i := Nat.nth (fun j => x j = true) (n - 1)
      have hi : x i = true := Nat.nth_mem_of_infinite ht _
      have hc : cnt x true i = n - 1 := Nat.count_nth_of_infinite ht _
      have he := errOne x i hi
      rw [show cnt x true i + 1 = n by omega] at he
      exact (small _).mpr (he.symm ▸ h i hi)
  rw [hz, ho]
  constructor
  · intro h i hi
    have low (m : ℕ) : -1 ≤ bal x m := by
      induction m with
      | zero => change (-1 : ℤ) ≤ 0; decide
      | succ j ih =>
        rw [balStep]
        cases hj : x j
        · have := (h j hj).1
          simp [hj]
          omega
        · simp [hj]; omega
    have high (m : ℕ) : bal x m ≤ 2 := by
      let j := Nat.nth (fun t => x t = false) (cnt x false m)
      have hj : x j = false := Nat.nth_mem_of_infinite hf _
      have hm : m ≤ j := Nat.le_nth_count hf _
      have hc : cnt x false j = cnt x false m := Nat.count_nth_of_infinite hf _
      have hb := (h j hj).2
      unfold bal at *
      omega
    refine ⟨?_, high _⟩
    have := low i
    rw [balStep]
    simp [hi]
    omega
  · intro h i hi
    have high (m : ℕ) : bal x m ≤ 2 := by
      induction m with
      | zero => change (0 : ℤ) ≤ 2; decide
      | succ j ih =>
        cases hj : x j
        · rw [balStep]; simp [hj]; omega
        · exact (h j hj).2
    have low (m : ℕ) : -1 ≤ bal x m := by
      let j := Nat.nth (fun t => x t = true) (cnt x true m)
      have hj : x j = true := Nat.nth_mem_of_infinite ht _
      have hm : m ≤ j := Nat.le_nth_count ht _
      have hc : cnt x true j = cnt x true m := Nat.count_nth_of_infinite ht _
      have hb := (h j hj).1
      rw [balStep] at hb
      simp only [hj, if_true] at hb
      have hm' := cntTotal x m
      have hj' := cntTotal x j
      unfold bal at *
      omega
    refine ⟨?_, high _⟩
    have hb := low (i + 1)
    rw [balStep] at hb
    simp [hi] at hb
    omega

def otherError (d : ℤ) : ℤ := if d = 0 then 0 else 3 - d

theorem tileLength (b : Bool) : (tile b).length = 2 * (code b).length := by
  cases b <;> decide

theorem tileCount (b c : Bool) :
    cnt (fun i => (tile b).getD i false) c (tile b).length = (code b).length := by
  cases b <;> cases c <;> decide

theorem tileErrors (b : Bool) (q : ℕ) (hq : q < (code b).length) :
    ∃ i j : ℕ, i < (tile b).length ∧ j < (tile b).length ∧
      (tile b).getD i false = false ∧ (tile b).getD j false = true ∧
      cnt (fun t => (tile b).getD t false) false i = q ∧
      cnt (fun t => (tile b).getD t false) true j = q ∧
      (code b)[q]? = some ((i : ℤ) - 2 * q) ∧
      2 * (q : ℤ) + 1 - j = otherError ((i : ℤ) - 2 * q) ∧
      0 ≤ (i : ℤ) - 2 * q ∧ (i : ℤ) - 2 * q ≤ 2 := by
  cases b
  · change q < 1 at hq
    interval_cases q
    exact ⟨0, 1, by decide⟩
  · change q < 2 at hq
    interval_cases q
    · exact ⟨2, 0, by decide⟩
    · exact ⟨3, 1, by decide⟩

theorem cntTile (x : ℕ → Bool) (a : ℕ) (b : Bool)
    (hx : ∀ t < (tile b).length, x (a + t) = (tile b).getD t false)
    (c : Bool) (j : ℕ) (hj : j ≤ (tile b).length) :
    cnt x c (a + j) = cnt x c a + cnt (fun t => (tile b).getD t false) c j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, cntStep, cntStep, ih (by omega), hx j (by omega)]
    omega

theorem getLeft (l r : List Bool) (i : ℕ) (h : i < l.length) :
    (l ++ r).getD i false = l.getD i false := by
  simp [List.getD, List.getElem?_append, h]

theorem getRight (l r : List Bool) (i : ℕ) :
    (l ++ r).getD (l.length + i) false = r.getD i false := by
  simp [List.getD, List.getElem?_append, show ¬ l.length + i < l.length by omega]

theorem wordErrors (x : ℕ → Bool) (w : List Bool) (a r q : ℕ)
    (ha : a = 2 * r) (hf : cnt x false a = r) (ht : cnt x true a = r)
    (hx : ∀ i < (w.flatMap tile).length, x (a + i) = (w.flatMap tile).getD i false)
    (hq : q < (w.flatMap code).length) :
    (w.flatMap code)[q]? = some (zeroError x (r + q + 1)) ∧
    oneError x (r + q + 1) = otherError (zeroError x (r + q + 1)) ∧
    0 ≤ zeroError x (r + q + 1) ∧ zeroError x (r + q + 1) ≤ 2 := by
  induction w generalizing a r q with
  | nil => simp at hq
  | cons b w ih =>
    simp only [List.flatMap_cons] at hx hq ⊢
    have hb (i : ℕ) (hi : i < (tile b).length) :
        x (a + i) = (tile b).getD i false := by
      rw [hx i (by simp only [List.length_append]; omega), getLeft _ _ _ hi]
    by_cases h : q < (code b).length
    · obtain ⟨i, j, hi, hj, hif, hjt, hic, hjc, hd, he, hl, hu⟩ := tileErrors b q h
      have hxi := (hb i hi).trans hif
      have hxj := (hb j hj).trans hjt
      have hci := cntTile x a b hb false i hi.le
      have hcj := cntTile x a b hb true j hj.le
      rw [hf, hic] at hci
      rw [ht, hjc] at hcj
      have hz := errZero x (a + i) hxi
      have ho := errOne x (a + j) hxj
      rw [hci] at hz
      rw [hcj, balStep, hxj] at ho
      simp only [if_true] at ho
      unfold bal at hz ho
      rw [hci] at hz
      have hcj' := cntTotal x (a + j)
      have hz' : zeroError x (r + q + 1) = (i : ℤ) - 2 * q := by omega
      have ho' : oneError x (r + q + 1) = 2 * (q : ℤ) + 1 - j := by omega
      rw [List.getElem?_append, if_pos h, hz', ho']
      exact ⟨hd, he, hl, hu⟩
    · have hlen := tileLength b
      have hf' := cntTile x a b hb false (tile b).length le_rfl
      have ht' := cntTile x a b hb true (tile b).length le_rfl
      rw [hf, tileCount] at hf'
      rw [ht, tileCount] at ht'
      have hx' (i : ℕ) (hi : i < (w.flatMap tile).length) :
          x (a + (tile b).length + i) = (w.flatMap tile).getD i false := by
        rw [Nat.add_assoc, hx _ (by simp only [List.length_append]; omega), getRight]
      have hq' : q - (code b).length < (w.flatMap code).length := by
        simp only [List.length_append] at hq
        omega
      have hh := ih (a + (tile b).length) (r + (code b).length)
        (q - (code b).length) (by omega) hf' ht' hx' hq'
      rw [show r + (code b).length + (q - (code b).length) + 1 = r + q + 1 by omega] at hh
      rwa [List.getElem?_append, if_neg h]

theorem atLevel (k n : ℕ) (hn : 1 ≤ n) (hk : n ≤ 3 ^ k) :
    (deviations k)[n - 1]? = some (zeroError A284935 n) ∧
    oneError A284935 n = otherError (zeroError A284935 n) ∧
    0 ≤ zeroError A284935 n ∧ zeroError A284935 n ≤ 2 := by
  have h := wordErrors A284935 (word k) 0 0 (n - 1) rfl rfl rfl
    (by simpa only [tiles, Nat.zero_add] using agrees (k + 1))
    (by rw [codes, devLength]; omega)
  rwa [codes, Nat.zero_add, show n - 1 + 1 = n by omega] at h

theorem powEnough (n : ℕ) : n ≤ 3 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < 3 ^ n := by positivity
    rw [pow_succ]
    omega

end A284936Proof

open A284936Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a284936_c2.main := by
  refine ⟨transfer, ?_, ?_, ?_⟩
  · intro n hn
    have h := atLevel n n hn (powEnough n)
    exact (small _).mpr h.2.2
  · intro n hn
    have h := atLevel n n hn (powEnough n)
    apply (small _).mpr
    rw [h.2.1]
    unfold otherError
    split <;> omega
  · intro k n hn hk
    have h := atLevel k n hn hk
    exact ⟨h.1, h.2.1⟩
