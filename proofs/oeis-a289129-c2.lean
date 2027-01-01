import OMAStatements.S_oeis_a289129_c2

open OMA.S_oeis_a289129_c2 Filter Topology

namespace OMA.P_oeis_a289129_c2

def blocks (l : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => l ++ blocks l n

abbrev H (n : ℕ) := 0 :: blocks [1, 1, 0] n
abbrev L (n : ℕ) := 0 :: blocks [1, 0] n

def Clean (p : List ℕ) : Prop := ∀ t, step (p ++ t) = step p ++ step t

lemma rotate (x : ℕ) (l : List ℕ) (n : ℕ) :
    blocks (x :: l) n ++ [x] = x :: blocks (l ++ [x]) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [blocks, List.append_assoc, ih]

lemma clean_append {p q : List ℕ} (hp : Clean p) (hq : Clean q) :
    Clean (p ++ q) := by
  intro t
  rw [List.append_assoc, hp, hq, hp, List.append_assoc]

lemma clean01 (n : ℕ) : Clean (blocks [0, 1] n) := by
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    apply clean_append (p := [0, 1]) (q := blocks [0, 1] n) _ ih
    intro t
    simp [step]

lemma run110 (n : ℕ) (t : List ℕ) :
    step (blocks [1, 1, 0] n ++ t) = blocks [1, 0] (2 * n) ++ step t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    simp [hn, blocks, step, ih]

lemma runH (n : ℕ) (t : List ℕ) :
    step ((0 :: H n) ++ t) = (0 :: L (2 * n + 1)) ++ step t := by
  simp [blocks, step, run110]

lemma cleanH (n : ℕ) : Clean (0 :: H n) := by
  intro t
  have h := runH n []
  simp only [List.append_nil, show step [] = [] from rfl] at h
  rw [runH, h]

lemma runL (n : ℕ) : step (L n) = H n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (0 :: 1 :: L n) = 0 :: 1 :: 1 :: H n
    simp [step, ih]

lemma sizes (l : List ℕ) (n : ℕ) :
    (blocks l n).length = n * l.length ∧ (blocks l n).count 0 = n * l.count 0 := by
  induction n with
  | zero => simp [blocks]
  | succ n ih => simp [blocks, List.count_append, ih.1, ih.2, Nat.succ_mul, Nat.add_comm]

lemma next_even (k : ℕ) {p : List ℕ} {m : ℕ} (hp : Clean p)
    (he : iter (2 * k + 2) = p ++ [0]) (ho : iter (2 * k + 3) = p ++ 0 :: H m) :
    iter (2 * k + 4) = iter (2 * k + 3) ++ L (2 * m + 1) := by
  have hs : iter (2 * k + 3) = step p ++ [0] := by
    change step (iter (2 * k + 2)) = _
    rw [he, hp]
    rfl
  calc
    iter (2 * k + 4) = step (p ++ 0 :: H m) := congrArg step ho
    _ = step p ++ step ((0 :: H m) ++ []) := by rw [hp, List.append_nil]
    _ = iter (2 * k + 3) ++ L (2 * m + 1) := by
      rw [runH, hs]
      simp [step, List.append_assoc]

lemma pair (k : ℕ) : ∃ p m, Clean p ∧
    iter (2 * k + 2) = p ++ [0] ∧
    iter (2 * k + 3) = (p ++ [0]) ++ H m ∧
    k + 1 ≤ (p ++ [0]).count 0 ∧
    3 * (p ++ [0]).length ≤ 7 * (p ++ [0]).count 0 := by
  induction k with
  | zero =>
    refine ⟨[0, 0, 1, 0, 0, 1], 1, ?_, by decide, by decide, by decide, by decide⟩
    intro t
    simp [step]
  | succ k ih =>
    obtain ⟨p, m, hp, he, ho, hc, hb⟩ := ih
    let o := iter (2 * k + 3)
    let q := 2 * m + 1
    have ho' : o = p ++ 0 :: H m := by simpa [o, List.append_assoc] using ho
    have hco : Clean o := by rw [ho']; exact clean_append hp (cleanH m)
    have hn : iter (2 * (k + 1) + 2) = o ++ L q := by
      rw [show 2 * (k + 1) + 2 = 2 * k + 4 by omega]
      exact next_even k hp he ho'
    have hf : iter (2 * (k + 1) + 3) = (o ++ L q) ++ H q := by
      rw [show 2 * (k + 1) + 3 = (2 * (k + 1) + 2) + 1 by omega, iter,
        hn, hco, runL]
      change step o ++ H q = _
      have ht : step o = o ++ L q := next_even k hp he ho'
      rw [ht]
    have ht : (o ++ blocks [0, 1] q) ++ [0] = o ++ L q := by
      rw [List.append_assoc, rotate 0 [1] q]
      rfl
    refine ⟨o ++ blocks [0, 1] q, q, clean_append hco (clean01 q),
      hn.trans ht.symm, hf.trans (congrArg (· ++ H q) ht.symm), ?_, ?_⟩
    all_goals
      rw [ht, show o = (p ++ [0]) ++ H m from ho]
      have ha := sizes [1, 1, 0] m
      have hd := sizes [1, 0] q
      simp [List.count_append, ha.1, ha.2, hd.1, hd.2] at *
      dsimp [q] at *
      omega

lemma prefix_step (n : ℕ) : iter n <+: iter (n + 1) ∧
    (iter n).length < (iter (n + 1)).length := by
  rcases n with _ | _ | n
  · exact ⟨⟨[1, 0], rfl⟩, by decide⟩
  · exact ⟨⟨[0, 1, 0], rfl⟩, by decide⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨p, m, _, he, ho, _, _⟩ := pair k
    rw [show n + 2 = 2 * k + 2 by omega, he]
    rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega, ho]
    exact ⟨⟨H m, rfl⟩, by simp⟩
  · obtain ⟨p, m, hp, he, ho, _, _⟩ := pair k
    have h := next_even k hp he (by simpa [List.append_assoc] using ho)
    rw [show n + 2 = 2 * k + 3 by omega, h]
    exact ⟨⟨L _, rfl⟩, by simp⟩

lemma prefix_iter {m n : ℕ} (h : m ≤ n) : iter m <+: iter n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => exact ih.trans (prefix_step n).1

lemma length_iter (n : ℕ) : n < (iter n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hh := (prefix_step n).2
    omega

lemma letter (i n : ℕ) (hi : i < (iter n).length) :
    W i = (iter n).getD i 0 := by
  have hj : i < (iter (i + 1)).length := by have h := length_iter (i + 1); omega
  rw [W, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
  rcases le_total (i + 1) n with h | h
  · exact (prefix_iter h).getElem hj
  · exact ((prefix_iter h).getElem hi).symm

lemma zeros (l : List ℕ) (h : ∀ i < l.length, W i = l.getD i 0) :
    Nat.count (fun i => W i = 0) l.length = l.count 0 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    have hleft (i : ℕ) (hi : i < l.length) : W i = l.getD i 0 := by
      rw [h i (by simp; omega), List.getD_eq_getElem _ _ hi,
        List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi]
    have hx : W l.length = x := by
      rw [h _ (by simp), List.getD_eq_getElem _ _ (by simp)]
      simp [List.getElem_append_right]
    rw [List.length_append, List.length_singleton, Nat.count_succ, ih hleft,
      hx, List.count_append]
    by_cases hzero : x = 0 <;> simp [hzero]

end OMA.P_oeis_a289129_c2

open OMA.P_oeis_a289129_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289129_c2.main) := by
  intro h
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    (h.1.eventually (eventually_gt_nhds (show (12 / 5 : ℝ) < 5 / 2 by norm_num)))
  let l := iter (2 * k + 2)
  let n := l.count 0
  obtain ⟨p, m, _, he, _, hc, hb⟩ := pair k
  rw [← he] at hc hb
  change k + 1 ≤ n at hc
  change 3 * l.length ≤ 7 * n at hb
  have hn : 0 < n := by omega
  have hcount := zeros l (fun i hi => letter i _ hi)
  have ha : a n ≤ l.length := by
    unfold a
    have hlt : n - 1 < Nat.count (fun i => W i = 0) l.length := by
      rw [hcount]
      change n - 1 < n
      omega
    have ht := Nat.nth_lt_of_lt_count hlt
    omega
  have hlarge := hk n (by omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have haR : (a n : ℝ) ≤ l.length := by exact_mod_cast ha
  have hbR : (3 : ℝ) * l.length ≤ 7 * n := by exact_mod_cast hb
  have hh := (lt_div_iff₀ hnR).mp hlarge
  linarith
