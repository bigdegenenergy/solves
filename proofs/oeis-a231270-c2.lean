import OMAStatements.S_oeis_a231270_c2

open OMA.S_oeis_a231270_c2
open scoped BigOperators

private theorem upper {s : Numeral} (hs : valid s) (a : Finset ℕ) (v : ℕ → ℕ)
    (h : ∀ p ∈ s, p.1 ∈ a ∧ p.2 ≤ v p.1) :
    value s ≤ ∑ i ∈ a, v i * 1000 ^ i := by
  classical
  calc
    value s ≤ ∑ p ∈ s, v p.1 * 1000 ^ p.1 := by
      exact Finset.sum_le_sum fun p hp => Nat.mul_le_mul_right _ (h p hp).2
    _ = ∑ i ∈ s.image Prod.fst, v i * 1000 ^ i := by
      rw [Finset.sum_image]
      exact hs.1
    _ ≤ _ := Finset.sum_le_sum_of_subset fun i hi => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      exact (h p hp).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunkThree (k : ℕ) (hk : k < 1000) :
    k = 0 ∨ k = 3 ∨ 'i' ∈ chunk k ∨ 'l' ∈ chunk k ∨
      'o' ∈ chunk k ∨ 'n' ∈ chunk k := by
  have h : (List.range 1000).all (fun j => decide
      (j = 0 ∨ j = 3 ∨ 'i' ∈ chunk j ∨ 'l' ∈ chunk j ∨
        'o' ∈ chunk j ∨ 'n' ∈ chunk j)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunkSix (k : ℕ) (hk : k < 1000) :
    k = 0 ∨ k = 6 ∨ 't' ∈ chunk k ∨ 'h' ∈ chunk k ∨
      'r' ∈ chunk k ∨ 'e' ∈ chunk k := by
  have h : (List.range 1000).all (fun j => decide
      (j = 0 ∨ j = 6 ∨ 't' ∈ chunk j ∨ 'h' ∈ chunk j ∨
        'r' ∈ chunk j ∨ 'e' ∈ chunk j)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk))

private def places : Finset ℕ := {0, 2, 3, 10}

private theorem scalePlaces (k : ℕ) (hk : k < 102) :
    k ∈ places ∨ 't' ∈ scale k ∨ 'h' ∈ scale k ∨
      'r' ∈ scale k ∨ 'e' ∈ scale k := by
  have h : (List.range 102).all (fun j => decide
      (j ∈ places ∨ 't' ∈ scale j ∨ 'h' ∈ scale j ∨
        'r' ∈ scale j ∨ 'e' ∈ scale j)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk))

private theorem large {s t : Numeral} (hs : valid s) (ht : valid t)
    (hd : ∀ c, occurs s c → ¬ occurs t c) (hv : 999999 < value s) :
    value t = 3 ∧ value s ≤ lastRow := by
  have hplace : ∃ p ∈ s, 2 ≤ p.1 := by
    by_contra! h
    have hb := upper hs (Finset.range 2) (fun _ => 999) fun p hp =>
      ⟨Finset.mem_range.mpr (h p hp), by have := (hs.2 p hp).2.2; omega⟩
    norm_num [Finset.sum_range_succ] at hb
    omega
  obtain ⟨p, hp, hp2⟩ := hplace
  have hsuffix : ∀ c ∈ ['i', 'l', 'l', 'i', 'o', 'n'], occurs s c := by
    intro c hc
    refine Or.inr ⟨p, hp, List.mem_append_right _ ?_⟩
    rw [scale, if_neg (by omega), if_neg (by omega)]
    exact List.mem_append_right _ hc
  have ho : ∀ c ∈ ['i', 'l', 'l', 'i', 'o', 'n'], ¬ occurs t c :=
    fun c hc => hd c (hsuffix c hc)
  have htn : t.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    exact ho 'o' (by decide) (Or.inl ⟨he, by decide⟩)
  have htchunk : ∀ q ∈ t, q.2 = 3 := by
    intro q hq
    have hbad : ∀ c ∈ ['i', 'l', 'l', 'i', 'o', 'n'], c ∉ chunk q.2 :=
      fun c hc hm => ho c hc (Or.inr ⟨q, hq, List.mem_append_left _ hm⟩)
    rcases chunkThree q.2 (ht.2 q hq).2.2 with h | h | h | h | h | h
    · have := (ht.2 q hq).2.1
      omega
    · exact h
    · exact (hbad 'i' (by decide) h).elim
    · exact (hbad 'l' (by decide) h).elim
    · exact (hbad 'o' (by decide) h).elim
    · exact (hbad 'n' (by decide) h).elim
  have htplace : ∀ q ∈ t, q.1 = 0 := by
    intro q hq
    by_contra h0
    apply ho 'o' (by decide)
    refine Or.inr ⟨q, hq, List.mem_append_right _ ?_⟩
    rw [scale, if_neg h0]
    split
    · decide
    · exact List.mem_append_right _ (by decide)
  have htm : t = {(0, 3)} := by
    obtain ⟨q, hq⟩ := htn
    have he : ∀ q ∈ t, q = (0, 3) :=
      fun q hq => Prod.ext (htplace q hq) (htchunk q hq)
    ext z
    simpa only [Finset.mem_singleton] using
      (show z ∈ t ↔ z = (0, 3) from
        ⟨he z, fun hz => (hz.trans (he q hq).symm) ▸ hq⟩)
  have hr : ∀ c ∈ ['t', 'h', 'r', 'e'], ¬ occurs s c := by
    intro c hc hsc
    apply hd c hsc
    exact Or.inr ⟨(0, 3), by simp [htm], by
      change c ∈ ['t', 'h', 'r', 'e', 'e']
      simp at hc ⊢
      tauto⟩
  refine ⟨by norm_num [htm, value], ?_⟩
  have hb := upper hs places (fun _ => 6) (fun q hq => by
    have hl : ∀ c ∈ ['t', 'h', 'r', 'e'], c ∉ chunk q.2 :=
      fun c hc hm => hr c hc (Or.inr ⟨q, hq, List.mem_append_left _ hm⟩)
    have hs' : ∀ c ∈ ['t', 'h', 'r', 'e'], c ∉ scale q.1 :=
      fun c hc hm => hr c hc (Or.inr ⟨q, hq, List.mem_append_right _ hm⟩)
    refine ⟨?_, ?_⟩
    · rcases scalePlaces q.1 (hs.2 q hq).1 with h | h | h | h | h
      · exact h
      · exact (hs' 't' (by decide) h).elim
      · exact (hs' 'h' (by decide) h).elim
      · exact (hs' 'r' (by decide) h).elim
      · exact (hs' 'e' (by decide) h).elim
    · rcases chunkSix q.2 (hs.2 q hq).2.2 with h | h | h | h | h | h
      · omega
      · omega
      · exact (hl 't' (by decide) h).elim
      · exact (hl 'h' (by decide) h).elim
      · exact (hl 'r' (by decide) h).elim
      · exact (hl 'e' (by decide) h).elim)
  convert hb using 1
  decide

private def lastDigits : Numeral := {(0, 6), (2, 6), (3, 6), (10, 6)}

private theorem lastPair : inRow lastRow 3 := by
  refine ⟨lastDigits, {(0, 3)}, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [valid, lastDigits, Set.InjOn, Finset.mem_insert, Finset.mem_singleton]
  · simp [valid, Set.InjOn]
  · decide
  · decide
  · intro c hc ht
    have hs : ∀ q ∈ lastDigits, c ∈ chunk q.2 ++ scale q.1 →
        c ∉ ['t', 'h', 'r', 'e', 'e'] := by
      intro q hq
      simp only [lastDigits, Finset.mem_insert, Finset.mem_singleton] at hq
      have hdis (w : Word)
          (hw : w.all (fun d => decide (d ∉ ['t', 'h', 'r', 'e', 'e'])) = true)
          (hm : c ∈ w) : c ∉ ['t', 'h', 'r', 'e', 'e'] :=
        of_decide_eq_true (List.all_eq_true.mp hw c hm)
      intro hm
      rcases hq with rfl | rfl | rfl | rfl <;> exact hdis _ (by decide) hm
    rcases hc with ⟨he, _⟩ | ⟨q, hq, hm⟩
    · exact (by decide : lastDigits ≠ ∅) he
    · apply hs q hq hm
      rcases ht with ⟨he, _⟩ | ⟨z, hz, hmz⟩
      · exact ((by decide : ({(0, 3)} : Numeral) ≠ ∅) he).elim
      · rw [Finset.mem_singleton] at hz
        subst z
        exact hmz

private theorem finiteRows (B : ℕ) (bound : ∀ {s : Numeral}, valid s → value s ≤ B) :
    Set.Finite {p : ℕ × ℕ | inRow p.1 p.2} := by
  refine (Finset.finite_toSet ((Finset.range (B + 1)) ×ˢ (Finset.range (B + 1)))).subset ?_
  rintro ⟨r, x⟩ ⟨s, t, hs, ht, rfl, rfl, _⟩
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound hs)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (bound ht))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_oeis_a231270_c2.main := by
  let B := ∑ i ∈ Finset.range 102, 999 * 1000 ^ i
  have bound {s : Numeral} (hs : valid s) : value s ≤ B :=
    upper hs (Finset.range 102) (fun _ => 999) fun p hp =>
      ⟨Finset.mem_range.mpr (hs.2 p hp).1, by have := (hs.2 p hp).2.2; omega⟩
  have hl : 999999 < lastRow := by decide
  refine ⟨finiteRows B bound, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨s, t, hs, ht, he, rfl, hd⟩
      exact (large hs ht hd (he ▸ hl)).1
    · rintro rfl
      exact lastPair
  · rintro r x hr ⟨s, t, hs, ht, rfl, rfl, hd⟩
    exact (not_lt_of_ge (large hs ht hd (hl.trans hr)).2) hr
