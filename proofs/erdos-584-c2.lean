import OMAStatements.S_erdos_584_c2
import Mathlib

/-!
Proof of erdos-584-c2. Source of the argument: J. Fox and B. Sudakov, On a problem of Duke-Erdos-Rodl on
cycle-connected subgraphs, https://arxiv.org/abs/0706.1920 , Theorem 1.2 (dependent random choice).

Outline. Let G have δ n^2 edges with δ^5 n large. Pass to a bipartite subgraph with sides A, B, |B| ≤ |A|, and minimum
degree at least m = δ n / 4. Call two vertices of A linked when they have at least q = δ^2 n / 81 common neighbours in
B. By the Bonferroni inequality a set of 8/δ vertices of A contains a linked pair, so for each pair u, v in B at most
7 * 9/δ common neighbours w of u, v are bad, that is, linked to at most 6 other common neighbours of u, v. Averaging
over w in A gives a w that is bad for at most 63 n / δ ordered pairs. Let A' be the vertices linked to w, and B' the
neighbours of w that lie in few bad pairs. Then A' and B' span at least δ^2 n^2 / 64 edges, every a in A' has many
neighbours in B', and every v in B' has more than 6 common neighbours in A' with all but few u in B'. So any a in A' and
b in B' are joined by a path of length 3 that avoids 6 given vertices; two such paths give the cycles of length 8, and
one gives the cycles of length 6 for edges that share a vertex.
-/

namespace OMAErdos584c2

open Classical in
/-- number of neighbours of x in S -/
noncomputable def dg {V : Type*} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ :=
  (S.filter (fun y => G.Adj x y)).card

open Classical in
/-- number of common neighbours of x and y in S -/
noncomputable def cd {V : Type*} (G : SimpleGraph V) (S : Finset V) (x y : V) : ℕ :=
  (S.filter (fun z => G.Adj x z ∧ G.Adj y z)).card

lemma sum_dg_comm {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
    ∑ a ∈ A, dg G B a = ∑ b ∈ B, dg G A b := by
  classical
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B) G.Adj
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  unfold dg
  congr 1
  ext x
  simp [Finset.mem_bipartiteBelow, G.adj_comm]

lemma dg_union {V : Type*} [DecidableEq V] (G : SimpleGraph V) {A B : Finset V} (h : Disjoint A B) (x : V) :
    dg G (A ∪ B) x = dg G A x + dg G B x := by
  classical
  unfold dg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

lemma dg_insert {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {A : Finset V} {v : V} (h : v ∉ A) (x : V) :
    dg G (insert v A) x = dg G A x + if G.Adj x v then 1 else 0 := by
  classical
  unfold dg
  rw [Finset.filter_insert]
  split_ifs with h1
  · rw [Finset.card_insert_of_notMem (by simp [h])]
  · simp

lemma sum_ite_adj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) :
    ∑ x ∈ A, (if G.Adj x v then 1 else 0) = dg G A v := by
  classical
  unfold dg
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

lemma exists_cut {V : Type*} [DecidableEq V] (G : SimpleGraph V) (T : Finset V) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = T ∧
      ∑ x ∈ T, dg G T x ≤ 4 * ∑ a ∈ A, dg G B a := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp, by simp, by simp⟩
  | insert v T hv ih =>
    obtain ⟨A, B, hd, hu, hc⟩ := ih
    have hvA : v ∉ A := fun h => hv (hu ▸ Finset.mem_union_left _ h)
    have hvB : v ∉ B := fun h => hv (hu ▸ Finset.mem_union_right _ h)
    have e1 : ∑ x ∈ insert v T, dg G (insert v T) x = ∑ x ∈ T, dg G T x + 2 * dg G T v := by
      rw [Finset.sum_insert hv, dg_insert G hv]
      simp only [dg_insert G hv, Finset.sum_add_distrib, sum_ite_adj]
      simp
      ring
    have e2 : dg G T v = dg G A v + dg G B v := by rw [← hu, dg_union G hd]
    rcases le_total (dg G A v) (dg G B v) with h | h
    · refine ⟨insert v A, B, by simp [hvB, hd], by rw [Finset.insert_union, hu], ?_⟩
      rw [e1, Finset.sum_insert hvA]
      omega
    · refine ⟨A, insert v B, by simp [hvA, hd], by rw [Finset.union_insert, hu], ?_⟩
      rw [e1]
      simp only [dg_insert G hvB, Finset.sum_add_distrib, sum_ite_adj]
      omega

lemma exists_mindeg {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A₀ B₀ : Finset V) (hd : Disjoint A₀ B₀)
    (m : ℝ) (hm : 0 ≤ m) (h : m * (A₀.card + B₀.card) < ((∑ a ∈ A₀, dg G B₀ a : ℕ) : ℝ)) :
    ∃ A B : Finset V, Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      (∀ a ∈ A, m ≤ dg G B a) ∧ (∀ b ∈ B, m ≤ dg G A b) := by
  classical
  let Φ : Finset V × Finset V → ℝ := fun p =>
    ((∑ a ∈ p.1, dg G p.2 a : ℕ) : ℝ) - m * (p.1.card + p.2.card)
  obtain ⟨⟨A, B⟩, hmem, hmax⟩ := Finset.exists_max_image (A₀.powerset ×ˢ B₀.powerset) Φ
    ⟨(A₀, B₀), by simp⟩
  simp only [Finset.mem_product, Finset.mem_powerset] at hmem
  have h0 := hmax (A₀, B₀) (by simp)
  have hpos : 0 < Φ (A, B) := lt_of_lt_of_le (by simp only [Φ]; linarith) h0
  refine ⟨A, B, Finset.disjoint_of_subset_left hmem.1 (Finset.disjoint_of_subset_right hmem.2 hd), ?_, ?_, ?_, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp only [Φ, Finset.sum_empty, Finset.card_empty] at hpos
    have : 0 ≤ m * (B.card : ℝ) := by positivity
    push_cast at hpos
    linarith
  · rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp only [Φ, dg, Finset.filter_empty, Finset.card_empty] at hpos
    have : 0 ≤ m * (A.card : ℝ) := by positivity
    simp at hpos
    linarith
  · intro a ha
    have h1 := hmax (A.erase a, B) (by simp [(Finset.erase_subset _ _).trans hmem.1, hmem.2])
    have h2 := Finset.add_sum_erase A (fun a => dg G B a) ha
    have h3 := Finset.card_erase_add_one ha
    simp only [Φ] at h1
    rw [← h2, ← h3] at h1
    push_cast at h1
    linarith
  · intro b hb
    have h1 := hmax (A, B.erase b) (by simp [(Finset.erase_subset _ _).trans hmem.2, hmem.1])
    have h2 := Finset.add_sum_erase B (fun b => dg G A b) hb
    have h3 := Finset.card_erase_add_one hb
    simp only [Φ] at h1
    rw [sum_dg_comm G A (B.erase b), sum_dg_comm G A B, ← h2, ← h3] at h1
    push_cast at h1
    linarith

lemma exists_indep {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (hR : ∀ x y, R x y → R y x)
    (D : ℕ) (s : ℕ) : ∀ L : Finset V,
    (∀ w ∈ L, (L.filter (fun z => z ≠ w ∧ R w z)).card ≤ D) → (D + 1) * s ≤ L.card →
    ∃ X ⊆ L, X.card = s ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ R x y := by
  induction s with
  | zero => exact fun L _ _ => ⟨∅, by simp, by simp, by simp⟩
  | succ s ih =>
    intro L hL hc
    have hne : L.Nonempty := by
      rw [← Finset.card_pos]
      have : 0 < (D + 1) * (s + 1) := by positivity
      omega
    obtain ⟨w, hw⟩ := hne
    let L' := L.filter (fun z => z ≠ w ∧ ¬ R w z)
    have hsub : L ⊆ insert w (L.filter (fun z => z ≠ w ∧ R w z)) ∪ L' := by
      intro z hz
      by_cases h1 : z = w <;> by_cases h2 : R w z <;> simp [L', hz, h1, h2]
      all_goals subst h1; simp_all
    have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_insert_le w (L.filter (fun z => z ≠ w ∧ R w z))
    have hc3 := hL w hw
    have hc4 : (D + 1) * s ≤ L'.card := by
      have : (D + 1) * (s + 1) = (D + 1) * s + (D + 1) := by ring
      omega
    obtain ⟨X, hX, hXc, hXi⟩ := ih L' (fun z hz => (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hL z (Finset.mem_of_mem_filter _ hz))) hc4
    have hwX : w ∉ X := fun h => by have := hX h; simp [L'] at this
    refine ⟨insert w X, ?_, by rw [Finset.card_insert_of_notMem hwX, hXc], ?_⟩
    · exact Finset.insert_subset hw (hX.trans (Finset.filter_subset _ _))
    · intro x hx y hy hxy
      have key : ∀ z ∈ X, ¬ R w z := fun z hz => by
        have := hX hz
        simp only [L', Finset.mem_filter] at this
        exact this.2.2
      rcases Finset.mem_insert.mp hx with hx' | hx' <;> rcases Finset.mem_insert.mp hy with hy' | hy'
      · exact absurd (hx'.trans hy'.symm) hxy
      · rw [hx']; exact key y hy'
      · rw [hy']; exact fun h => key x hx' (hR _ _ h)
      · exact hXi x hx' y hy' hxy

lemma bonferroni {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X B : Finset V) (m q n : ℝ)
    (hB : (B.card : ℝ) ≤ n) (hq0 : 0 ≤ q) (hm : ∀ x ∈ X, m ≤ dg G B x)
    (hq : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (cd G B x y : ℝ) ≤ q) :
    2 * (X.card * m) ≤ 2 * n + (X.card : ℝ) ^ 2 * q := by
  classical
  have h1 : ∀ b ∈ B, 2 * (dg G X b : ℝ) ≤ 2 + (((X.filter (fun y => G.Adj b y)).offDiag.card : ℕ) : ℝ) := by
    intro b _
    have e : (X.filter (fun y => G.Adj b y)).offDiag.card + dg G X b = dg G X b * dg G X b := by
      rw [Finset.offDiag_card]
      change dg G X b * dg G X b - dg G X b + dg G X b = _
      have := Nat.le_mul_self (dg G X b)
      omega
    have e' : (((X.filter (fun y => G.Adj b y)).offDiag.card : ℕ) : ℝ) + dg G X b = dg G X b * dg G X b := by
      exact_mod_cast e
    have : (0 : ℝ) ≤ ((dg G X b : ℝ) - 1) * ((dg G X b : ℝ) - 2) := by
      rcases Nat.lt_or_ge (dg G X b) 2 with h | h
      · interval_cases (dg G X b) <;> norm_num
      · have : (2 : ℝ) ≤ dg G X b := by exact_mod_cast h
        exact mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h2 := Finset.sum_le_sum h1
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : ∑ b ∈ B, (dg G X b : ℝ) = ∑ x ∈ X, (dg G B x : ℝ) := by
    exact_mod_cast (sum_dg_comm G B X)
  have h4 : (X.card : ℝ) * m ≤ ∑ x ∈ X, (dg G B x : ℝ) := by
    rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ hm
  have h5 : ∑ b ∈ B, (((X.filter (fun y => G.Adj b y)).offDiag.card : ℕ) : ℝ)
      = ∑ p ∈ X.offDiag, (cd G B p.1 p.2 : ℝ) := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := B) (t := X.offDiag)
      (fun b p => G.Adj p.1 b ∧ G.Adj p.2 b)
    have e1 : ∀ b ∈ B, (X.filter (fun y => G.Adj b y)).offDiag.card =
        (Finset.bipartiteAbove (fun b (p : V × V) => G.Adj p.1 b ∧ G.Adj p.2 b) X.offDiag b).card := by
      intro b _
      congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_bipartiteAbove, G.adj_comm b]
      tauto
    rw [← Finset.sum_congr rfl e1] at this
    exact_mod_cast this
  have h6 : ∑ p ∈ X.offDiag, (cd G B p.1 p.2 : ℝ) ≤ (X.card : ℝ) ^ 2 * q := by
    calc _ ≤ X.offDiag.card • q := Finset.sum_le_card_nsmul _ _ _ (fun p hp => by
            rw [Finset.mem_offDiag] at hp; exact hq _ hp.1 _ hp.2.1 hp.2.2)
      _ ≤ _ := by
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hq0
        rw [Finset.offDiag_card, pow_two]
        exact_mod_cast Nat.sub_le _ _
  rw [h3, h5] at h2
  linarith

lemma few_bad {V : Type*} [DecidableEq V] (G : SimpleGraph V) (T B : Finset V) (m q n : ℝ) (D s : ℕ)
    (hn : 0 < n) (hq0 : 0 ≤ q)
    (hB : (B.card : ℝ) ≤ n) (hm : ∀ x ∈ T, m ≤ dg G B x) (hs : 2 * n ≤ s * m) (hsq : (s : ℝ) ^ 2 * q ≤ n)
    (L : Finset V) (hLT : L ⊆ T)
    (hL : ∀ w ∈ L, ((T.filter (fun z => z ≠ w ∧ q ≤ (cd G B w z : ℝ))).card) ≤ D) :
    L.card ≤ (D + 1) * s := by
  classical
  by_contra! hc
  obtain ⟨X, hX, hXc, hXi⟩ := exists_indep (fun w z => q ≤ (cd G B w z : ℝ))
    (fun x y h => by simpa [cd, and_comm] using h) D s L
    (fun w hw => (Finset.card_le_card (Finset.filter_subset_filter _ hLT)).trans (hL w hw)) hc.le
  have := bonferroni G X B m q n hB hq0 (fun x hx => hm x (hLT (hX hx)))
    (fun x hx y hy hxy => (not_le.mp (hXi x hx y hy hxy)).le)
  rw [hXc] at this
  linarith

/-- the central counting lemma (dependent random choice) -/
lemma core {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (m q n r t : ℝ) (D s : ℕ)
    (hn : 0 < n) (hm0 : 0 ≤ m) (hq0 : 0 ≤ q) (ht : 0 < t) (hr : 0 ≤ r)
    (hA : (A.card : ℝ) ≤ n) (hBA : B.card ≤ A.card) (hAne : A.Nonempty)
    (hmA : ∀ a ∈ A, m ≤ dg G B a) (hmB : ∀ b ∈ B, m ≤ dg G A b)
    (hs : 2 * n ≤ s * m) (hsq : (s : ℝ) ^ 2 * q ≤ n) (hM : n * ((D + 1) * s) ≤ t * r) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (∀ a ∈ A', q - r ≤ dg G B' a) ∧
      (∀ v ∈ B', (((B'.filter (fun u => cd G A' v u ≤ D)).card : ℕ) : ℝ) < t) ∧
      m ^ 2 - q * n - n * r ≤ ((∑ a ∈ A', dg G B' a : ℕ) : ℝ) := by
  classical
  have hBn : (B.card : ℝ) ≤ n := le_trans (by exact_mod_cast hBA) hA
  let T : V × V → Finset V := fun p => A.filter (fun z => G.Adj p.1 z ∧ G.Adj p.2 z)
  let bad : V → V × V → Prop := fun w p => w ∈ T p ∧
    ((T p).filter (fun z => z ≠ w ∧ q ≤ (cd G B w z : ℝ))).card ≤ D
  -- choice of w
  have hw : ∃ w ∈ A, (((B ×ˢ B).filter (fun p => bad w p)).card : ℝ) ≤ n * ((D + 1) * s) := by
    by_contra! hcon
    have h1 : ∀ p ∈ B ×ˢ B, (A.filter (fun w => bad w p)).card ≤ (D + 1) * s := by
      intro p _
      refine few_bad G (T p) B m q n D s hn hq0 hBn (fun x hx => hmA x (Finset.mem_of_mem_filter _ hx)) hs hsq _ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2.1
      · intro x hx; exact (Finset.mem_filter.mp hx).2.2
    have h2 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B ×ˢ B) bad
    have h3 : ∑ p ∈ B ×ˢ B, (A.filter (fun w => bad w p)).card ≤ (B.card * B.card) * ((D + 1) * s) := by
      refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
      rw [Finset.card_product, smul_eq_mul]
    have h4 : (A.card : ℝ) * (n * ((D + 1) * s)) < ∑ w ∈ A, (((B ×ˢ B).filter (fun p => bad w p)).card : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty hAne hcon
    have h5 : ∑ w ∈ A, (((B ×ˢ B).filter (fun p => bad w p)).card : ℝ) ≤
        ((B.card : ℝ) * B.card) * ((D + 1) * s) := by
      have : ∑ w ∈ A, ((B ×ˢ B).filter (fun p => bad w p)).card ≤ (B.card * B.card) * ((D + 1) * s) :=
        le_trans (le_of_eq h2) h3
      exact_mod_cast this
    have h6 : ((B.card : ℝ) * B.card) * ((D + 1) * s) ≤ (A.card : ℝ) * (n * ((D + 1) * s)) := by
      have h7 : (B.card : ℝ) * B.card ≤ A.card * n :=
        mul_le_mul (by exact_mod_cast hBA) hBn (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h8 := mul_le_mul_of_nonneg_right h7 (show (0 : ℝ) ≤ (D + 1) * s by positivity)
      linarith
    linarith
  obtain ⟨w, hwA, hw⟩ := hw
  let B0 := B.filter (fun b => G.Adj w b)
  let B' := B0.filter (fun v => (((B.filter (fun u => bad w (v, u))).card : ℕ) : ℝ) < t)
  let A' := A.filter (fun a => q ≤ (cd G B w a : ℝ))
  have hcd : ∀ a, dg G B0 a = cd G B w a := by
    intro a
    simp only [dg, cd, B0, Finset.filter_filter]
  have hdel : ((B0 \ B').card : ℝ) ≤ r := by
    have h1 : ∀ v ∈ B0 \ B', t ≤ (((B.filter (fun u => bad w (v, u))).card : ℕ) : ℝ) := by
      intro v hv
      simp only [B', Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hv
      exact hv.2 hv.1
    have h2 : ((B0 \ B').card : ℝ) * t ≤ ∑ v ∈ B0 \ B', (((B.filter (fun u => bad w (v, u))).card : ℕ) : ℝ) := by
      rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ h1
    have h3 : ∑ v ∈ B0 \ B', (((B.filter (fun u => bad w (v, u))).card : ℕ) : ℝ) ≤
        ∑ v ∈ B, (((B.filter (fun u => bad w (v, u))).card : ℕ) : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
      exact (Finset.sdiff_subset).trans (Finset.filter_subset _ _)
    have h4 : ∑ v ∈ B, (((B.filter (fun u => bad w (v, u))).card : ℕ) : ℝ) =
        (((B ×ˢ B).filter (fun p => bad w p)).card : ℝ) := by
      have : ((B ×ˢ B).filter (fun p => bad w p)).card = ∑ v ∈ B, (B.filter (fun u => bad w (v, u))).card := by
        rw [Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun v _ => (Finset.card_filter _ _).symm
      rw [this]; push_cast; rfl
    have h5 : ((B0 \ B').card : ℝ) * t ≤ r * t := by linarith
    exact le_of_mul_le_mul_right h5 ht
  have hsub : B' ⊆ B0 := Finset.filter_subset _ _
  have hdg : ∀ a, (dg G B0 a : ℝ) ≤ dg G B' a + r := by
    intro a
    have h1 : dg G B0 a ≤ dg G B' a + (B0 \ B').card := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hsub]
      rw [dg_union G Finset.disjoint_sdiff]
      exact Nat.add_le_add_left (Finset.card_filter_le _ _) _
    have h1' : (dg G B0 a : ℝ) ≤ dg G B' a + ((B0 \ B').card : ℝ) := by exact_mod_cast h1
    linarith
  refine ⟨A', Finset.filter_subset _ _, B', hsub.trans (Finset.filter_subset _ _), ?_, ?_, ?_⟩
  · intro a ha
    have h1 := (Finset.mem_filter.mp ha).2
    rw [← hcd] at h1
    linarith [hdg a]
  · intro v hv
    have h1 := (Finset.mem_filter.mp hv).2
    refine lt_of_le_of_lt ?_ h1
    norm_cast
    refine Finset.card_le_card ?_
    intro u hu
    obtain ⟨huB, hu⟩ := Finset.mem_filter.mp hu
    have hvw := (Finset.mem_filter.mp (hsub hv)).2
    have huw := Finset.mem_filter.mp (hsub huB)
    refine Finset.mem_filter.mpr ⟨huw.1, Finset.mem_filter.mpr ⟨hwA, hvw.symm, huw.2.symm⟩, le_trans ?_ hu⟩
    refine Finset.card_le_card ?_
    intro z hz
    simp only [T, A', Finset.mem_filter] at hz ⊢
    exact ⟨⟨hz.1.1, hz.2.2⟩, hz.1.2⟩
  · have hB0 : m ≤ (B0.card : ℝ) := hmA w hwA
    have h1 : (B0.card : ℝ) * m ≤ ∑ b ∈ B0, (dg G A b : ℝ) := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ (fun b hb => hmB b (Finset.mem_of_mem_filter _ hb))
    have h2 : ∑ b ∈ B0, (dg G A b : ℝ) = ∑ a ∈ A, (dg G B0 a : ℝ) := by
      exact_mod_cast (sum_dg_comm G B0 A)
    have h3 : ∑ a ∈ A, (dg G B0 a : ℝ) =
        ∑ a ∈ A', (dg G B0 a : ℝ) + ∑ a ∈ A.filter (fun a => ¬ q ≤ (cd G B w a : ℝ)), (dg G B0 a : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h4 : ∑ a ∈ A.filter (fun a => ¬ q ≤ (cd G B w a : ℝ)), (dg G B0 a : ℝ) ≤ n * q := by
      refine (Finset.sum_le_card_nsmul _ _ q (fun a ha => ?_)).trans ?_
      · rw [hcd]; exact (not_le.mp (Finset.mem_filter.mp ha).2).le
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hA) hq0
        exact_mod_cast Finset.card_filter_le _ _
    have h5 : ∑ a ∈ A', (dg G B0 a : ℝ) ≤ ∑ a ∈ A', (dg G B' a : ℝ) + n * r := by
      refine (Finset.sum_le_sum (fun a _ => hdg a)).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      gcongr
      refine le_trans ?_ hA
      exact_mod_cast Finset.card_filter_le _ _
    have h6 : m ^ 2 ≤ (B0.card : ℝ) * m := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hB0 hm0
    push_cast
    linarith


lemma cyc6 {V : Type*} (H : SimpleGraph V) {x1 x2 x3 x4 x5 x6 : V}
    (h1 : H.Adj x1 x2) (h2 : H.Adj x2 x3) (h3 : H.Adj x3 x4) (h4 : H.Adj x4 x5) (h5 : H.Adj x5 x6)
    (h6 : H.Adj x6 x1) (hn : [x1, x2, x3, x4, x5, x6].Nodup) :
    ∃ p : H.Walk x1 x1, p.IsCycle ∧ p.length = 6 ∧
      p.edges = [s(x1, x2), s(x2, x3), s(x3, x4), s(x4, x5), s(x5, x6), s(x6, x1)] := by
  refine ⟨.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 .nil))))), ?_, rfl, rfl⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true] at hn
  obtain ⟨⟨a12, a13, a14, a15, a16, -⟩, ⟨a23, a24, a25, a26, -⟩, ⟨a34, a35, a36, -⟩, ⟨a45, a46, -⟩, ⟨a56, -⟩, -⟩ := hn
  constructor
  · simp [SimpleGraph.Walk.isPath_def, *, Ne.symm a12, Ne.symm a13, Ne.symm a14, Ne.symm a15, Ne.symm a16]
  · simp [*, Ne.symm a12, Ne.symm a13, Ne.symm a14, Ne.symm a15, Ne.symm a16]

lemma cyc8 {V : Type*} (H : SimpleGraph V) {x1 x2 x3 x4 x5 x6 x7 x8 : V}
    (h1 : H.Adj x1 x2) (h2 : H.Adj x2 x3) (h3 : H.Adj x3 x4) (h4 : H.Adj x4 x5) (h5 : H.Adj x5 x6)
    (h6 : H.Adj x6 x7) (h7 : H.Adj x7 x8) (h8 : H.Adj x8 x1) (hn : [x1, x2, x3, x4, x5, x6, x7, x8].Nodup) :
    ∃ p : H.Walk x1 x1, p.IsCycle ∧ p.length = 8 ∧
      p.edges = [s(x1, x2), s(x2, x3), s(x3, x4), s(x4, x5), s(x5, x6), s(x6, x7), s(x7, x8), s(x8, x1)] := by
  refine ⟨.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 (.cons h7 (.cons h8 .nil))))))), ?_, rfl, rfl⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true] at hn
  obtain ⟨⟨a12, a13, a14, a15, a16, a17, a18, -⟩, ⟨a23, a24, a25, a26, a27, a28, -⟩, ⟨a34, a35, a36, a37, a38, -⟩,
    ⟨a45, a46, a47, a48, -⟩, ⟨a56, a57, a58, -⟩, ⟨a67, a68, -⟩, ⟨a78, -⟩, -⟩ := hn
  constructor
  · simp [SimpleGraph.Walk.isPath_def, *, Ne.symm a12, Ne.symm a13, Ne.symm a14, Ne.symm a15, Ne.symm a16, Ne.symm a17, Ne.symm a18]
  · simp [*, Ne.symm a12, Ne.symm a13, Ne.symm a14, Ne.symm a15, Ne.symm a16, Ne.symm a17, Ne.symm a18]

/-- the bipartite graph between A and B -/
def bip {V : Type*} (G : SimpleGraph V) (A B : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))
  symm := ⟨fun x y h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

lemma bip_edge {V : Type*} {G : SimpleGraph V} {A B : Finset V} {e : Sym2 V} (he : e ∈ (bip G A B).edgeSet) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a b ∧ e = s(a, b) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases he with ⟨h, h1 | h1⟩
    · exact ⟨x, h1.1, y, h1.2, h, rfl⟩
    · exact ⟨y, h1.2, x, h1.1, h.symm, Sym2.eq_swap⟩

lemma bip_card {V : Type*} [Finite V] (G : SimpleGraph V) (A B : Finset V) (hd : Disjoint A B) :
    ∑ a ∈ A, dg G B a ≤ (bip G A B).edgeSet.ncard := by
  classical
  have h1 : ∑ a ∈ A, dg G B a = ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
  rw [h1, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun p => s(p.1, p.2)) ?_ ?_ (Set.toFinite _)
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp
    exact ⟨hp.2, Or.inl hp.1⟩
  · intro p hp p' hp' h
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp hp'
    rcases Sym2.eq_iff.mp h with h | h
    · exact Prod.ext h.1 h.2
    · exact absurd (h.1 ▸ hp'.1.2) (Finset.disjoint_left.mp hd hp.1.1)

lemma bip_cycles {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (hd : Disjoint A B)
    (hp : ∀ a ∈ A, ∀ b ∈ B, ∀ F : Finset V, F.card ≤ 6 →
      ∃ b1 ∈ B, ∃ a1 ∈ A, G.Adj a b1 ∧ G.Adj a1 b1 ∧ G.Adj a1 b ∧ b1 ∉ F ∧ a1 ∉ F) :
    (∀ e ∈ (bip G A B).edgeSet, ∀ f ∈ (bip G A B).edgeSet, e ≠ f → OMA.S_erdos_584_c2.OnShortCycle (bip G A B) 8 e f) ∧
    (∀ e ∈ (bip G A B).edgeSet, ∀ f ∈ (bip G A B).edgeSet, e ≠ f → (∃ v : V, v ∈ e ∧ v ∈ f) →
      OMA.S_erdos_584_c2.OnShortCycle (bip G A B) 6 e f) := by
  have hne : ∀ {a b}, a ∈ A → b ∈ B → a ≠ b := fun ha hb h => Finset.disjoint_left.mp hd ha (h ▸ hb)
  have hab : ∀ {a b}, a ∈ A → b ∈ B → G.Adj a b → (bip G A B).Adj a b := fun ha hb h => ⟨h, Or.inl ⟨ha, hb⟩⟩
  have hba : ∀ {a b}, a ∈ A → b ∈ B → G.Adj a b → (bip G A B).Adj b a :=
    fun ha hb h => ⟨h.symm, Or.inr ⟨hb, ha⟩⟩
  have case2 : ∀ a ∈ A, ∀ b ∈ B, ∀ b' ∈ B, G.Adj a b → G.Adj a b' → b ≠ b' →
      OMA.S_erdos_584_c2.OnShortCycle (bip G A B) 6 s(a, b) s(a, b') := by
    intro a ha b hb b' hb' h h' hbb
    obtain ⟨b0, hb0, a1, ha1, -, -, h1, -, n1⟩ := hp a ha b hb {a} (by simp)
    obtain ⟨b1, hb1, a2, ha2, h2, h3, h4, n2, n3⟩ := hp a1 ha1 b' hb' {a, a1, b, b'} (Finset.card_le_four.trans (by norm_num))
    simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at n1 n2 n3
    obtain ⟨p, p1, p2, p3⟩ := cyc6 (bip G A B) (hab ha hb h) (hba ha1 hb h1) (hab ha1 hb1 h2) (hba ha2 hb1 h3)
      (hab ha2 hb' h4) (hba ha hb' h') (by
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨hne ha hb, Ne.symm n1, hne ha hb1, Ne.symm n3.1, hne ha hb'⟩, ⟨(hne ha1 hb).symm, Ne.symm n2.2.2.1, (hne ha2 hb).symm, hbb⟩,
          ⟨hne ha1 hb1, Ne.symm n3.2.1, hne ha1 hb'⟩, ⟨(hne ha2 hb1).symm, n2.2.2.2⟩, hne ha2 hb'⟩)
    refine ⟨a, p, p1, by rw [p2]; decide, by rw [p2], by simp [p3], ?_⟩
    rw [p3, Sym2.eq_swap]; simp
  have case3 : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, G.Adj a b → G.Adj a' b → a ≠ a' →
      OMA.S_erdos_584_c2.OnShortCycle (bip G A B) 6 s(a, b) s(a', b) := by
    intro a ha a' ha' b hb h h' haa
    obtain ⟨b1, hb1, a0, ha0, h1, -, -, n1, -⟩ := hp a ha b hb {b} (by simp)
    obtain ⟨b2, hb2, a2, ha2, h2, h3, h4, n2, n3⟩ := hp a' ha' b1 hb1 {a, a', b, b1} (Finset.card_le_four.trans (by norm_num))
    simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at n1 n2 n3
    obtain ⟨p, p1, p2, p3⟩ := cyc6 (bip G A B) (hab ha hb h) (hba ha' hb h') (hab ha' hb2 h2) (hba ha2 hb2 h3)
      (hab ha2 hb1 h4) (hba ha hb1 h1) (by
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨hne ha hb, haa, hne ha hb2, Ne.symm n3.1, hne ha hb1⟩, ⟨(hne ha' hb).symm, Ne.symm n2.2.2.1, (hne ha2 hb).symm, Ne.symm n1⟩,
          ⟨hne ha' hb2, Ne.symm n3.2.1, hne ha' hb1⟩, ⟨(hne ha2 hb2).symm, n2.2.2.2⟩, hne ha2 hb1⟩)
    refine ⟨a, p, p1, by rw [p2]; decide, by rw [p2], by simp [p3], ?_⟩
    rw [p3, Sym2.eq_swap (a := a')]; simp
  have case1 : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, G.Adj a b → G.Adj a' b' → a ≠ a' → b ≠ b' →
      OMA.S_erdos_584_c2.OnShortCycle (bip G A B) 8 s(a, b) s(a', b') := by
    intro a ha a' ha' b hb b' hb' h h' haa hbb
    obtain ⟨b1, hb1, a1, ha1, h1, h2, h3, n1, n2⟩ := hp a ha b' hb' {a, a', b, b'} (Finset.card_le_four.trans (by norm_num))
    obtain ⟨b2, hb2, a2, ha2, h4, h5, h6, n3, n4⟩ := hp a' ha' b hb {a, a', b, b', a1, b1} (Finset.card_le_six)
    simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at n1 n2 n3 n4
    obtain ⟨p, p1, p2, p3⟩ := cyc8 (bip G A B) (hab ha hb1 h1) (hba ha1 hb1 h2) (hab ha1 hb' h3) (hba ha' hb' h')
      (hab ha' hb2 h4) (hba ha2 hb2 h5) (hab ha2 hb h6) (hba ha hb h) (by
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨hne ha hb1, Ne.symm n2.1, hne ha hb', haa, hne ha hb2, Ne.symm n4.1, hne ha hb⟩,
          ⟨(hne ha1 hb1).symm, n1.2.2.2, (hne ha' hb1).symm, Ne.symm n3.2.2.2.2.2, (hne ha2 hb1).symm, n1.2.2.1⟩,
          ⟨hne ha1 hb', n2.2.1, hne ha1 hb2, Ne.symm n4.2.2.2.2.1, hne ha1 hb⟩,
          ⟨(hne ha' hb').symm, Ne.symm n3.2.2.2.1, (hne ha2 hb').symm, Ne.symm hbb⟩,
          ⟨hne ha' hb2, Ne.symm n4.2.1, hne ha' hb⟩, ⟨(hne ha2 hb2).symm, n3.2.2.1⟩, hne ha2 hb⟩)
    refine ⟨a, p, p1, by rw [p2]; decide, by rw [p2], ?_, ?_⟩
    · rw [p3, Sym2.eq_swap]; simp
    · rw [p3, Sym2.eq_swap]; simp
  have mono : ∀ {e f}, OMA.S_erdos_584_c2.OnShortCycle (bip G A B) 6 e f → OMA.S_erdos_584_c2.OnShortCycle (bip G A B) 8 e f := by
    rintro e f ⟨v, p, h1, h2, h3, h4⟩
    exact ⟨v, p, h1, h2, by omega, h4⟩
  constructor
  · intro e he f hf hef
    obtain ⟨a, ha, b, hb, h, rfl⟩ := bip_edge he
    obtain ⟨a', ha', b', hb', h', rfl⟩ := bip_edge hf
    by_cases haa : a = a'
    · subst haa
      exact mono (case2 a ha b hb b' hb' h h' (fun h => hef (by rw [h])))
    · by_cases hbb : b = b'
      · subst hbb
        exact mono (case3 a ha a' ha' b hb h h' haa)
      · exact case1 a ha a' ha' b hb b' hb' h h' haa hbb
  · rintro e he f hf hef ⟨v, hv, hv'⟩
    obtain ⟨a, ha, b, hb, h, rfl⟩ := bip_edge he
    obtain ⟨a', ha', b', hb', h', rfl⟩ := bip_edge hf
    by_cases haa : a = a'
    · subst haa
      exact case2 a ha b hb b' hb' h h' (fun h => hef (by rw [h]))
    · have hbb : b = b' := by
        rw [Sym2.mem_iff] at hv hv'
        rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact absurd rfl haa
        · exact absurd rfl (hne ha hb')
        · exact absurd rfl (hne ha' hb)
        · rfl
      subst hbb
      exact case3 a ha a' ha' b hb h h' haa

lemma path3 {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (d t : ℝ)
    (h1 : ∀ a ∈ A, d ≤ dg G B a)
    (h2 : ∀ v ∈ B, (((B.filter (fun u => cd G A v u ≤ 6)).card : ℕ) : ℝ) < t) (h3 : t + 6 ≤ d) :
    ∀ a ∈ A, ∀ b ∈ B, ∀ F : Finset V, F.card ≤ 6 →
      ∃ b1 ∈ B, ∃ a1 ∈ A, G.Adj a b1 ∧ G.Adj a1 b1 ∧ G.Adj a1 b ∧ b1 ∉ F ∧ a1 ∉ F := by
  classical
  intro a ha b hb F hF
  have e1 := h1 a ha
  have e2 := h2 b hb
  have : ((B.filter (fun u => cd G A b u ≤ 6)) ∪ F).card < (B.filter (fun y => G.Adj a y)).card := by
    refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_
    have hF' : (F.card : ℝ) ≤ 6 := by exact_mod_cast hF
    have : (((B.filter (fun u => cd G A b u ≤ 6)).card : ℕ) : ℝ) + F.card < ((B.filter (fun y => G.Adj a y)).card : ℝ) := by
      change _ < (dg G B a : ℝ)
      linarith
    exact_mod_cast this
  obtain ⟨b1, hb1, hb1'⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and, not_le] at hb1 hb1'
  have h4 := hb1'.1 hb1.1
  obtain ⟨a1, ha1, ha1'⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hF h4)
  simp only [Finset.mem_filter] at ha1
  exact ⟨b1, hb1.1, a1, ha1.1, hb1.2, ha1.2.2.symm, ha1.2.1.symm, hb1'.2, ha1'⟩

/-- the explicit form, with a threshold in terms of the density -/
lemma explicit {n : ℕ} (G : SimpleGraph (Fin n)) (δ : ℝ) (hδ : 0 < δ) (hn : 0 < n)
    (he : (G.edgeSet.ncard : ℝ) = δ * (n : ℝ) ^ 2) (hbig : 4000000 ≤ δ ^ 5 * n) :
    ∃ A B : Finset (Fin n), Disjoint A B ∧
      1 / 64 * δ ^ 2 * (n : ℝ) ^ 2 ≤ ((bip G A B).edgeSet.ncard : ℝ) ∧
      (∀ a ∈ A, ∀ b ∈ B, ∀ F : Finset (Fin n), F.card ≤ 6 →
      ∃ b1 ∈ B, ∃ a1 ∈ A, G.Adj a b1 ∧ G.Adj a1 b1 ∧ G.Adj a1 b ∧ b1 ∉ F ∧ a1 ∉ F) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : ∀ S : Finset (Fin n), (S.card : ℝ) ≤ n := fun S => by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hsum : ∑ x ∈ (Finset.univ : Finset (Fin n)), dg G Finset.univ x = 2 * G.edgeSet.ncard := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [h2, ← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold dg
    congr 1
    ext y; simp
  obtain ⟨A₀, B₀, hd₀, hu₀, hc₀⟩ := exists_cut G (Finset.univ : Finset (Fin n))
  have hδ1 : δ ≤ 1 := by
    have h1 : ((∑ x ∈ (Finset.univ : Finset (Fin n)), dg G Finset.univ x : ℕ) : ℝ) ≤ n * n := by
      push_cast
      refine (Finset.sum_le_card_nsmul _ _ (n : ℝ) (fun x _ => hcard _)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard _) hn'.le
    rw [hsum] at h1
    push_cast at h1
    rw [he] at h1
    have : δ * (n : ℝ) ^ 2 ≤ 1 * (n : ℝ) ^ 2 := by nlinarith [mul_pos hδ (pow_pos hn' 2)]
    exact le_of_mul_le_mul_right this (by positivity)
  set m : ℝ := δ * n / 4 with hm
  have hmpos : 0 < m := by positivity
  have hcut : m * (A₀.card + B₀.card) < ((∑ a ∈ A₀, dg G B₀ a : ℕ) : ℝ) := by
    have h1 : (A₀.card : ℝ) + B₀.card = n := by
      have : A₀.card + B₀.card = n := by
        rw [← Finset.card_union_of_disjoint hd₀, hu₀, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast this
    have h2 : (2 : ℝ) * G.edgeSet.ncard ≤ 4 * ((∑ a ∈ A₀, dg G B₀ a : ℕ) : ℝ) := by
      rw [hsum] at hc₀
      exact_mod_cast hc₀
    rw [he] at h2
    rw [h1, hm]
    have : 0 < δ * (n : ℝ) ^ 2 := by positivity
    nlinarith
  obtain ⟨A, B, hd, hA, hB, hmA, hmB⟩ := exists_mindeg G A₀ B₀ hd₀ m hmpos.le hcut
  -- without loss of generality `B` is the smaller side
  obtain ⟨A, B, hd, hA, hBA, hmA, hmB⟩ : ∃ A B : Finset (Fin n), Disjoint A B ∧ A.Nonempty ∧ B.card ≤ A.card ∧
      (∀ a ∈ A, m ≤ dg G B a) ∧ (∀ b ∈ B, m ≤ dg G A b) := by
    rcases le_total B.card A.card with h | h
    · exact ⟨A, B, hd, hA, h, hmA, hmB⟩
    · exact ⟨B, A, hd.symm, hB, h, hmB, hmA⟩
  set q : ℝ := δ ^ 2 * n / 81 with hq
  have hqpos : 0 < q := by positivity
  set s : ℕ := ⌈8 / δ⌉₊ with hs
  have hs1 : 8 / δ ≤ s := Nat.le_ceil _
  have hs2 : (s : ℝ) ≤ 9 / δ := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 8 / δ by positivity)
    have h2 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    have h3 : 9 / δ = 8 / δ + 1 / δ := by ring
    rw [h3]; linarith
  have hδ2n : 4000000 ≤ δ ^ 2 * n := by
    have : δ ^ 5 * n ≤ δ ^ 2 * n := by
      refine mul_le_mul_of_nonneg_right ?_ hn'.le
      exact pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
    linarith
  obtain ⟨A', hA', B', hB', c1, c2, c3⟩ := core G A B m q n (q / 2) (q / 4) 6 s hn' hmpos.le hqpos.le
    (by positivity) (by positivity) (hcard A) hBA hA hmA hmB
    (by
      have : 8 / δ * m = 2 * n := by rw [hm]; field_simp; norm_num
      rw [← this]
      exact mul_le_mul_of_nonneg_right hs1 hmpos.le)
    (by
      have : (9 / δ) ^ 2 * q = n := by rw [hq]; field_simp; norm_num
      calc ((s : ℝ) ^ 2 * q : ℝ) ≤ (9 / δ) ^ 2 * q := by gcongr
        _ = (n : ℝ) := this)
    (by
      have h1 : (n : ℝ) * (((6 : ℕ) + 1) * s) ≤ n * (7 * (9 / δ)) := by
        push_cast
        have : (6 + 1 : ℝ) * s ≤ 7 * (9 / δ) := by linarith
        exact mul_le_mul_of_nonneg_left this hn'.le
      refine h1.trans ?_
      have h2 : q / 4 * (q / 2) = n * (1 / δ) * (δ ^ 5 * n / 52488) := by
        rw [hq]; field_simp; norm_num
      have h3 : (n : ℝ) * (7 * (9 / δ)) = n * (1 / δ) * 63 := by ring
      rw [h2, h3]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith)
  have hd' : Disjoint A' B' := Finset.disjoint_of_subset_left hA' (Finset.disjoint_of_subset_right hB' hd)
  refine ⟨A', B', hd', ?_, path3 G A' B' (q - q / 2) (q / 4) c1 c2 (by rw [hq]; linarith)⟩
  have h1 : ((∑ a ∈ A', dg G B' a : ℕ) : ℝ) ≤ ((bip G A' B').edgeSet.ncard : ℝ) := by
    exact_mod_cast bip_card G A' B' hd'
  refine le_trans (le_trans ?_ c3) h1
  have h2 : m ^ 2 - q * n - n * (q / 2) = (1 / 16 - 1 / 81 - 1 / 162) * (δ ^ 2 * (n : ℝ) ^ 2) := by
    rw [hm, hq]; ring
  rw [h2]
  have : 0 ≤ δ ^ 2 * (n : ℝ) ^ 2 := by positivity
  nlinarith

end OMAErdos584c2

open OMAErdos584c2 in
theorem OMA.solution : type_of% @OMA.S_erdos_584_c2.main := by
  intro β hβ
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 5 * β)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop 4000000, Filter.eventually_gt_atTop 0] with n hn hn0 G hG
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set δ : ℝ := (G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2 with hδ
  have hδ1 : (n : ℝ) ^ (-β) ≤ δ := by
    rw [hδ, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hG
    rw [← Real.rpow_natCast, ← Real.rpow_add hn']
    congr 1; push_cast; ring
  have hδ0 : 0 < δ := lt_of_lt_of_le (Real.rpow_pos_of_pos hn' _) hδ1
  have hbig : 4000000 ≤ δ ^ 5 * n := by
    have h1 : ((n : ℝ) ^ (-β)) ^ 5 * n = (n : ℝ) ^ (1 - 5 * β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
      nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn']
      congr 1; push_cast; ring
    rw [← h1] at hn
    refine hn.trans ?_
    gcongr
  obtain ⟨A, B, hd, h1, h2⟩ := explicit G δ hδ0 hn0 (by rw [hδ]; field_simp) hbig
  exact ⟨bip G A B, fun x y h => h.1, h1, bip_cycles G A B hd h2⟩
