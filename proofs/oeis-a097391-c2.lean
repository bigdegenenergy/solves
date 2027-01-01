import OMAStatements.S_oeis_a097391_c2
import Mathlib

namespace OMA_Helpers

open Finset OMA.S_oeis_a097391_c2

def wt (c : ℕ × ℕ) : ℕ := c.1 + c.2

/-- multisets supported on a list with prescribed total weight -/
def F : List (ℕ × ℕ) → ℕ → Finset (Multiset (ℕ × ℕ))
  | [], n => if n = 0 then {0} else ∅
  | a :: L, n => (range (n / wt a + 1)).biUnion fun j =>
      (F L (n - wt a * j)).image (fun h => Multiset.replicate j a + h)

theorem mem_F (L : List (ℕ × ℕ)) (hpos : ∀ a ∈ L, 0 < wt a) (n : ℕ)
    (h : Multiset (ℕ × ℕ)) :
    h ∈ F L n ↔ (∀ c ∈ h, c ∈ L) ∧ (h.map wt).sum = n := by
  induction L generalizing n h with
  | nil =>
    unfold F
    constructor
    · intro hh
      split_ifs at hh with h0
      · rw [Finset.mem_singleton] at hh
        subst hh
        simp [h0]
      · simp at hh
    · rintro ⟨h1, h2⟩
      have h0 : h = 0 := Multiset.eq_zero_of_forall_notMem (fun c hc => by simpa using h1 c hc)
      subst h0
      have : n = 0 := by simpa using h2.symm
      simp [this]
  | cons a L ih =>
    have hL : ∀ b ∈ L, 0 < wt b := fun b hb => hpos b (List.mem_cons_of_mem _ hb)
    have ha : 0 < wt a := hpos a List.mem_cons_self
    unfold F
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, k, hk, rfl⟩
      rw [ih hL] at hk
      have hj' : wt a * j ≤ n := by
        have := (Nat.le_div_iff_mul_le ha).1 (Nat.lt_succ_iff.1 hj)
        rwa [Nat.mul_comm]
      refine ⟨?_, ?_⟩
      · intro c hc
        rcases Multiset.mem_add.1 hc with hc | hc
        · rw [Multiset.eq_of_mem_replicate hc]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hk.1 c hc)
      · rw [Multiset.map_add, Multiset.sum_add, hk.2, Multiset.map_replicate,
          Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
        omega
    · rintro ⟨h1, h2⟩
      have hsplit : Multiset.replicate (h.count a) a + h.filter (fun c => ¬ c = a) = h := by
        rw [← Multiset.filter_eq']
        exact Multiset.filter_add_not _ _
      have hsum : wt a * h.count a + ((h.filter (fun c => ¬ c = a)).map wt).sum = n := by
        rw [← h2]
        conv_rhs => rw [← hsplit]
        rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
          Multiset.sum_replicate, smul_eq_mul, Nat.mul_comm]
      refine ⟨h.count a, ?_, h.filter (fun c => ¬ c = a), ?_, hsplit⟩
      · apply Nat.lt_succ_of_le
        rw [Nat.le_div_iff_mul_le ha, Nat.mul_comm]
        omega
      · rw [ih hL]
        refine ⟨?_, by omega⟩
        intro c hc
        rw [Multiset.mem_filter] at hc
        rcases List.mem_cons.1 (h1 c hc.1) with h3 | h3
        · exact absurd h3 hc.2
        · exact h3

theorem card_F (L : List (ℕ × ℕ)) (hpos : ∀ a ∈ L, 0 < wt a) (hnd : L.Nodup) (n : ℕ) :
    (F L n).card = coeff (L.map wt) n := by
  induction L generalizing n with
  | nil =>
    unfold F
    simp only [List.map_nil, coeff]
    split_ifs <;> simp
  | cons a L ih =>
    have hL : ∀ b ∈ L, 0 < wt b := fun b hb => hpos b (List.mem_cons_of_mem _ hb)
    have hnd' := List.nodup_cons.1 hnd
    unfold F
    simp only [List.map_cons, coeff]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_image_of_injective _ (fun x y hxy => add_left_cancel hxy), ih hL hnd'.2]
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨v, hv, huv⟩ := Finset.mem_image.1 hy
      rw [mem_F L hL] at hu hv
      have hu0 : u.count a = 0 := Multiset.count_eq_zero.2 fun hh => hnd'.1 (hu.1 a hh)
      have hv0 : v.count a = 0 := Multiset.count_eq_zero.2 fun hh => hnd'.1 (hv.1 a hh)
      have := congrArg (Multiset.count a) huv
      simp only [Multiset.count_add, Multiset.count_replicate_self, hu0, hv0] at this
      omega

def P (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).map (· + 1)).flatMap fun w => (List.range w).map fun i => (w - i, i)

def Q (n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun i => (i + 1, 0)

theorem mem_P (n : ℕ) (c : ℕ × ℕ) : c ∈ P n ↔ 0 < c.1 ∧ wt c ≤ n := by
  obtain ⟨a, b⟩ := c
  simp only [P, wt, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨w, ⟨i, hi, rfl⟩, j, hj, h1, h2⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨a + b, ⟨a + b - 1, by omega, by omega⟩, b, by omega, by omega, rfl⟩

theorem mem_Q (n : ℕ) (c : ℕ × ℕ) : c ∈ Q n ↔ 0 < c.1 ∧ wt c ≤ n ∧ c.2 = 0 := by
  obtain ⟨a, b⟩ := c
  simp only [Q, wt, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a - 1, by omega, by omega, h3.symm⟩

theorem nodup_Q (n : ℕ) : (Q n).Nodup := by
  refine List.Nodup.map ?_ List.nodup_range
  intro i j h
  simpa using h

theorem nodup_P (n : ℕ) : (P n).Nodup := by
  unfold P
  rw [List.nodup_flatMap]
  constructor
  · intro w _
    refine List.Nodup.map ?_ List.nodup_range
    intro i j h
    exact (Prod.mk.inj h).2
  · have h1 : ((List.range n).map (· + 1)).Nodup :=
      List.Nodup.map (fun i j h => by simpa using h) List.nodup_range
    refine List.Pairwise.imp ?_ h1
    intro u v huv
    simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
    rintro c ⟨i, hi, rfl⟩ ⟨j, hj, h⟩
    have h2 := Prod.mk.inj h
    omega

theorem map_Q (n : ℕ) : (Q n).map wt = (List.range n).map (· + 1) := by
  simp [Q, wt, Function.comp_def]

theorem map_P (n : ℕ) : (P n).map wt =
    ((List.range n).map (· + 1)).flatMap fun w => List.replicate w w := by
  unfold P
  rw [List.map_flatMap]
  congr 1
  funext w
  rw [List.eq_replicate_iff]
  refine ⟨by simp, ?_⟩
  intro b hb
  simp only [List.mem_map, List.mem_range, wt] at hb
  obtain ⟨c, ⟨i, hi, rfl⟩, rfl⟩ := hb
  simp only
  omega

theorem posP (n : ℕ) : ∀ a ∈ P n, 0 < wt a := fun a ha => by
  have := ((mem_P n a).1 ha).1
  unfold wt; omega

theorem posQ (n : ℕ) : ∀ a ∈ Q n, 0 < wt a := fun a ha => by
  have := ((mem_Q n a).1 ha).1
  unfold wt; omega

theorem adm_iff (n : ℕ) (h : Multiset (ℕ × ℕ)) :
    h ∈ F (P n) n \ F (Q n) n ↔ admissible n h := by
  rw [Finset.mem_sdiff, mem_F _ (posP n), mem_F _ (posQ n)]
  unfold admissible
  change _ ↔ _ ∧ _ ∧ (h.map wt).sum = n
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun c hc => ((mem_P n c).1 (h1 c hc)).1, ?_, h2⟩
    by_contra hne
    push Not at hne
    refine h3 ⟨fun c hc => ?_, h2⟩
    have := (mem_P n c).1 (h1 c hc)
    exact (mem_Q n c).2 ⟨this.1, this.2, Nat.le_zero.1 (hne c hc)⟩
  · rintro ⟨h1, ⟨c, hc, hc2⟩, h2⟩
    refine ⟨⟨fun d hd => (mem_P n d).2 ⟨h1 d hd, ?_⟩, h2⟩, fun h3 => ?_⟩
    · rw [← h2]
      exact Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem wt hd)
    · have := ((mem_Q n c).1 (h3.1 c hc)).2.2
      omega

theorem card_adm (n : ℕ) : (F (P n) n \ F (Q n) n).card = solidCount (n + 2) / 3 := by
  have hsub : F (Q n) n ⊆ F (P n) n := by
    intro h hh
    rw [mem_F _ (posQ n)] at hh
    rw [mem_F _ (posP n)]
    refine ⟨fun c hc => ?_, hh.2⟩
    have := (mem_Q n c).1 (hh.1 c hc)
    exact (mem_P n c).2 ⟨this.1, this.2.1⟩
  rw [Finset.card_sdiff_of_subset hsub, card_F _ (posP n) (nodup_P n),
    card_F _ (posQ n) (nodup_Q n), map_P, map_Q]
  simp only [solidCount, Nat.add_sub_cancel]
  rw [Nat.mul_div_cancel_left _ (by norm_num)]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a097391_c2.main := by
  intro n _
  exact ⟨(Finset.equivFinOfCardEq (OMA_Helpers.card_adm n)).symm.trans
    (Equiv.subtypeEquivRight (OMA_Helpers.adm_iff n))⟩
