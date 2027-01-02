import OMAStatements.S_mo_219194_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_219194_c2

namespace OMA.P_mo_219194_c2

section AssignIndex

def prevSum {k : ℕ} (f : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j => j < i), f j

lemma prefixSum_eq_prevSum_add {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    prefixSum f i = prevSum f i + f i := by
  unfold prefixSum prevSum
  have h : Finset.univ.filter (fun j : Fin k => j ≤ i) =
      insert i (Finset.univ.filter (fun j : Fin k => j < i)) := by
    ext j
    simp [le_iff_eq_or_lt, eq_comm]
  rw [h, Finset.sum_insert (by simp)]
  omega

lemma prefixSum_mono {k : ℕ} (f : Fin k → ℕ) {i j : Fin k} (hij : i ≤ j) :
    prefixSum f i ≤ prefixSum f j := by
  unfold prefixSum
  apply Finset.sum_le_sum_of_subset
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact le_trans hx hij

lemma prefixSum_le_prevSum_of_lt {k : ℕ} (f : Fin k → ℕ) {i j : Fin k} (hij : i < j) :
    prefixSum f i ≤ prevSum f j := by
  unfold prefixSum prevSum
  apply Finset.sum_le_sum_of_subset
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact lt_of_le_of_lt hx hij

lemma prefixSum_le_total {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    prefixSum f i ≤ ∑ j, f j := by
  unfold prefixSum
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

lemma prefixSum_last {k : ℕ} (f : Fin k → ℕ) (hk : 0 < k) :
    prefixSum f ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = ∑ j, f j := by
  unfold prefixSum
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact Nat.le_sub_one_of_lt j.isLt

lemma prevSum_eq_zero_of_zero {k : ℕ} (f : Fin k → ℕ) {i : Fin k} (hi : i.val = 0) :
    prevSum f i = 0 := by
  unfold prevSum
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact absurd hj (by change ¬ j.val < i.val; omega)

lemma prevSum_eq_prefixSum_pred {k : ℕ} (f : Fin k → ℕ) {i : Fin k} (hi : 0 < i.val) :
    prevSum f i = prefixSum f ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  unfold prevSum prefixSum
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change j.val < i.val ↔ j.val ≤ i.val - 1
  omega

lemma assignIndex_spec {k : ℕ} (f : Fin k → ℕ) (e : Fin (∑ i, f i)) :
    prevSum f (assignIndex f e) ≤ e.val ∧ e.val < prefixSum f (assignIndex f e) := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk => by
    subst hk
    exact Fin.elim0 e
  have hex : ∃ i ∈ List.finRange k, decide (e.val < prefixSum f i) = true := by
    refine ⟨⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, List.mem_finRange _, ?_⟩
    rw [decide_eq_true_iff, prefixSum_last f hk]
    exact e.isLt
  have hsome : ((List.finRange k).find? (fun i => decide (e.val < prefixSum f i))).isSome = true :=
    List.find?_isSome.mpr hex
  rcases Option.isSome_iff_exists.mp hsome with ⟨m, hm⟩
  have hassign : assignIndex f e = m := by
    unfold assignIndex
    rw [hm]
  rw [hassign]
  rw [List.find?_eq_some_iff_append] at hm
  rcases hm with ⟨hmpred, as, bs, hrange, hprev⟩
  rw [decide_eq_true_iff] at hmpred
  refine ⟨?_, hmpred⟩
  by_cases hmz : m.val = 0
  · rw [prevSum_eq_zero_of_zero f hmz]
    exact Nat.zero_le _
  · have hmpos : 0 < m.val := Nat.pos_of_ne_zero hmz
    let p : Fin k := ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩
    rw [prevSum_eq_prefixSum_pred f hmpos]
    have hpm : p ∈ as := by
      have hidx_p : (List.finRange k).idxOf p = p.val := by
        have hnodup : (List.finRange k).Nodup := List.nodup_finRange k
        have h := List.Nodup.idxOf_getElem hnodup p.val (by simp [p.isLt])
        simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at h
        exact h
      have hidx_m : (List.finRange k).idxOf m = m.val := by
        have hnodup : (List.finRange k).Nodup := List.nodup_finRange k
        have h := List.Nodup.idxOf_getElem hnodup m.val (by simp [m.isLt])
        simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at h
        exact h
      have hnodup_as : (as ++ m :: bs).Nodup := by
        rw [← hrange]
        exact List.nodup_finRange k
      have hm_not_in_as : m ∉ as := by
        intro hmem
        exact (List.nodup_append.mp hnodup_as).2.2 m hmem m (by simp) rfl
      have hidx_m_len : (List.finRange k).idxOf m = as.length := by
        rw [hrange, List.idxOf_append_of_notMem hm_not_in_as, List.idxOf_cons_self, add_zero]
      have hlen : as.length = m.val := by omega
      have hp_lt : p.val < as.length := by
        change m.val - 1 < as.length
        omega
      have heq : as[p.val]'hp_lt = p := by
        have h1 : (as ++ m :: bs)[p.val]'(by simp; omega) = as[p.val]'hp_lt :=
          List.getElem_append_left hp_lt
        have h2 : (as ++ m :: bs)[p.val]'(by simp; omega) =
            (List.finRange k)[p.val]'(by simp [p.isLt]) := by
          simp [← hrange]
        rw [← h1, h2]
        simp [List.getElem_finRange]
      rw [← heq]
      exact List.getElem_mem hp_lt
    have hnot : ¬ (e.val < prefixSum f p) := by
      have := hprev p hpm
      simpa using this
    change prefixSum f p ≤ e.val
    exact Nat.le_of_not_lt hnot

lemma assignIndex_eq_iff {k : ℕ} (f : Fin k → ℕ) (e : Fin (∑ i, f i)) (i : Fin k) :
    assignIndex f e = i ↔ prevSum f i ≤ e.val ∧ e.val < prefixSum f i := by
  constructor
  · rintro rfl
    exact assignIndex_spec f e
  · intro ⟨hlo, hhi⟩
    have ⟨hlo', hhi'⟩ := assignIndex_spec f e
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := prefixSum_le_prevSum_of_lt f hlt
      omega
    · have := prefixSum_le_prevSum_of_lt f hgt
      omega

lemma card_assignIndex_eq {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    (Finset.univ.filter (fun e : Fin (∑ j, f j) => assignIndex f e = i)).card = f i := by
  have hbij : (Finset.univ.filter (fun e : Fin (∑ j, f j) => assignIndex f e = i)).card =
      (Finset.Ico (prevSum f i) (prefixSum f i)).card := by
    refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, assignIndex_eq_iff] at he
      exact Finset.mem_Ico.mpr he
    · intro e1 _ e2 _ h
      exact Fin.ext h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      have hntot : n < ∑ j, f j := lt_of_lt_of_le hn.2 (prefixSum_le_total f i)
      refine ⟨⟨n, hntot⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, assignIndex_eq_iff]
      exact hn
  rw [hbij, Nat.card_Ico, prefixSum_eq_prevSum_add]
  omega

lemma card_baseRow_eq {m0 : ℕ} (r : Fin m0 → ℕ) (i : Fin m0) :
    (Finset.univ.filter (fun e : Fin (∑ j, r j) => baseRow r e = i)).card = r i :=
  card_assignIndex_eq r i

lemma card_baseCol_eq {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (j : Fin n0) :
    (Finset.univ.filter (fun e : Fin (∑ i, r i) => baseCol r c hbal e = j)).card = c j := by
  have hbij : (Finset.univ.filter (fun e : Fin (∑ i, r i) => baseCol r c hbal e = j)).card =
      (Finset.univ.filter (fun e : Fin (∑ j, c j) => assignIndex c e = j)).card := by
    refine Finset.card_bij (fun e _ => Fin.cast hbal e) ?_ ?_ ?_
    · intro e he
      unfold baseCol at he
      simpa using he
    · intro e1 _ e2 _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro e he
      refine ⟨Fin.cast hbal.symm e, ?_, by ext; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      unfold baseCol
      simpa using he
  rw [hbij, card_assignIndex_eq c j]

lemma le_maxRowWeight {m0 : ℕ} (r : Fin m0 → ℕ) (i : Fin m0) :
    r i ≤ maxRowWeight r :=
  Finset.le_sup (Finset.mem_univ i)

lemma le_maxColWeight {n0 : ℕ} (c : Fin n0 → ℕ) (j : Fin n0) :
    c j ≤ maxColWeight c :=
  Finset.le_sup (Finset.mem_univ j)

lemma card_row_ne_le {m0 : ℕ} (r : Fin m0 → ℕ) (e0 : Fin (∑ i, r i)) (i : Fin m0)
    (h0 : baseRow r e0 = i) :
    (Finset.univ.filter (fun e : Fin (∑ i, r i) => baseRow r e = i ∧ e ≠ e0)).card ≤
      maxRowWeight r - 1 := by
  have hsub : Finset.univ.filter (fun e : Fin (∑ i, r i) => baseRow r e = i ∧ e ≠ e0) =
      (Finset.univ.filter (fun e : Fin (∑ i, r i) => baseRow r e = i)).erase e0 := by
    ext e
    simp [and_comm]
  rw [hsub, Finset.card_erase_of_mem (by simp [h0]), card_baseRow_eq r i]
  exact Nat.sub_le_sub_right (le_maxRowWeight r i) 1

lemma card_col_ne_le {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (e0 : Fin (∑ i, r i)) (j : Fin n0)
    (h0 : baseCol r c hbal e0 = j) :
    (Finset.univ.filter (fun e : Fin (∑ i, r i) => baseCol r c hbal e = j ∧ e ≠ e0)).card ≤
      maxColWeight c - 1 := by
  have hsub : Finset.univ.filter (fun e : Fin (∑ i, r i) => baseCol r c hbal e = j ∧ e ≠ e0) =
      (Finset.univ.filter (fun e : Fin (∑ i, r i) => baseCol r c hbal e = j)).erase e0 := by
    ext e
    simp [and_comm]
  rw [hsub, Finset.card_erase_of_mem (by simp [h0]), card_baseCol_eq r c hbal j]
  exact Nat.sub_le_sub_right (le_maxColWeight c j) 1

lemma card_parallel_ne_le {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (e0 : Fin (∑ i, r i)) :
    (Finset.univ.filter (fun e : Fin (∑ i, r i) =>
      baseRow r e = baseRow r e0 ∧ baseCol r c hbal e = baseCol r c hbal e0 ∧ e ≠ e0)).card ≤
      min (maxRowWeight r) (maxColWeight c) - 1 := by
  have h1 : (Finset.univ.filter (fun e : Fin (∑ i, r i) =>
      baseRow r e = baseRow r e0 ∧ baseCol r c hbal e = baseCol r c hbal e0 ∧ e ≠ e0)).card ≤
      maxRowWeight r - 1 := by
    refine le_trans (Finset.card_le_card ?_) (card_row_ne_le r e0 (baseRow r e0) rfl)
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨he.1, he.2.2⟩
  have h2 : (Finset.univ.filter (fun e : Fin (∑ i, r i) =>
      baseRow r e = baseRow r e0 ∧ baseCol r c hbal e = baseCol r c hbal e0 ∧ e ≠ e0)).card ≤
      maxColWeight c - 1 := by
    refine le_trans (Finset.card_le_card ?_)
      (card_col_ne_le r c hbal e0 (baseCol r c hbal e0) rfl)
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨he.2.1, he.2.2⟩
  omega

lemma card_quad_last_le {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (e2 e3 : Fin (∑ i, r i)) :
    (Finset.univ.filter (fun e4 : Fin (∑ i, r i) =>
      baseRow r e4 = baseRow r e3 ∧ baseCol r c hbal e4 = baseCol r c hbal e2 ∧
      e4 ≠ e2 ∧ e4 ≠ e3)).card ≤
      min (maxRowWeight r) (maxColWeight c) - 1 := by
  have h1 : (Finset.univ.filter (fun e4 : Fin (∑ i, r i) =>
      baseRow r e4 = baseRow r e3 ∧ baseCol r c hbal e4 = baseCol r c hbal e2 ∧
      e4 ≠ e2 ∧ e4 ≠ e3)).card ≤ maxRowWeight r - 1 := by
    refine le_trans (Finset.card_le_card ?_) (card_row_ne_le r e3 (baseRow r e3) rfl)
    intro e4 he4
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he4 ⊢
    exact ⟨he4.1, he4.2.2.2⟩
  have h2 : (Finset.univ.filter (fun e4 : Fin (∑ i, r i) =>
      baseRow r e4 = baseRow r e3 ∧ baseCol r c hbal e4 = baseCol r c hbal e2 ∧
      e4 ≠ e2 ∧ e4 ≠ e3)).card ≤ maxColWeight c - 1 := by
    refine le_trans (Finset.card_le_card ?_)
      (card_col_ne_le r c hbal e2 (baseCol r c hbal e2) rfl)
    intro e4 he4
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he4 ⊢
    exact ⟨he4.2.1, he4.2.2.1⟩
  omega

end AssignIndex

section ZModCount

lemma two_mul_eq_imp {L : ℕ} [NeZero L] {x x0 : ZMod L} (h : 2 * x = 2 * x0) :
    x = x0 ∨ x = x0 + ((L / 2 : ℕ) : ZMod L) := by
  have hsub : (2 : ZMod L) * (x - x0) = 0 := by
    rw [mul_sub, h, sub_self]
  let d : ZMod L := x - x0
  have hcast : ((2 * d.val : ℕ) : ZMod L) = 0 := by
    simpa [Nat.cast_mul, d] using hsub
  have hdvd : L ∣ 2 * d.val := (ZMod.natCast_eq_zero_iff (2 * d.val) L).mp hcast
  have hLpos : 0 < L := NeZero.pos L
  have hdlt : d.val < L := ZMod.val_lt d
  rcases hdvd with ⟨q, hq⟩
  have hqlt : q < 2 := by nlinarith
  have hqcases : q = 0 ∨ q = 1 := by omega
  rcases hqcases with hq0 | hq1
  · left
    rw [hq0, mul_zero] at hq
    have hdv : d.val = 0 := by omega
    have hd0 : d = 0 := by
      rw [← ZMod.natCast_zmod_val d, hdv, Nat.cast_zero]
    exact sub_eq_zero.mp hd0
  · right
    rw [hq1, mul_one] at hq
    have hdv : d.val = L / 2 := by omega
    have hdval : d = ((L / 2 : ℕ) : ZMod L) := by
      rw [← ZMod.natCast_zmod_val d, hdv]
    have : x = x0 + d := by simp [d]
    rw [this, hdval]

lemma card_mul_two_eq_le (L : ℕ) [NeZero L] (y : ZMod L) :
    (Finset.univ.filter (fun x : ZMod L => 2 * x = y)).card ≤ 2 := by
  by_cases hne : (Finset.univ.filter (fun x : ZMod L => 2 * x = y)).Nonempty
  · rcases hne with ⟨x0, hx0⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0
    have hsub : Finset.univ.filter (fun x : ZMod L => 2 * x = y) ⊆
        {x0, x0 + ((L / 2 : ℕ) : ZMod L)} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact two_mul_eq_imp (hx.trans hx0.symm)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

lemma card_fun_eq_at {E L : ℕ} [NeZero L] (i : Fin E) (f : (Fin E → ZMod L) → ZMod L)
    (hf : ∀ a x, f (Function.update a i x) = f a) :
    (Finset.univ.filter (fun a : Fin E → ZMod L => a i = f a)).card = L ^ (E - 1) := by
  let S := {j : Fin E // j ≠ i}
  have hbij : (Finset.univ.filter (fun a : Fin E → ZMod L => a i = f a)).card =
      Fintype.card (S → ZMod L) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun a _ j => a j.val) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro a1 ha1 a2 ha2 h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
      have hne : ∀ j : Fin E, j ≠ i → a1 j = a2 j := fun j hj => congrFun h ⟨j, hj⟩
      have heq_upd : Function.update a1 i (a2 i) = a2 := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, hne j hj]
      have hf_eq : f a1 = f a2 := by
        rw [← heq_upd, hf]
      funext j
      by_cases hj : j = i
      · subst hj
        rw [ha1, ha2, hf_eq]
      · exact hne j hj
    · intro g _
      let base : Fin E → ZMod L := fun j => if hj : j = i then 0 else g ⟨j, hj⟩
      let a : Fin E → ZMod L := Function.update base i (f base)
      refine ⟨a, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : a i = f base := Function.update_self i (f base) base
        have h2 : f a = f base := hf base (f base)
        rw [h1, h2]
      · funext ⟨j, hj⟩
        simp [a, base, hj]
  rw [hbij, Fintype.card_fun, ZMod.card L]
  have hScard : Fintype.card S = E - 1 := by
    simp [S, Fintype.card_subtype_compl, Fintype.card_unique]
  rw [hScard]

lemma card_fun_two_mul_eq_two_mul_le {E L : ℕ} [NeZero L] {e1 e2 : Fin E} (hne : e1 ≠ e2) :
    (Finset.univ.filter (fun a : Fin E → ZMod L => 2 * a e1 = 2 * a e2)).card ≤
      2 * L ^ (E - 1) := by
  let S := {j : Fin E // j ≠ e1}
  let proj : (Fin E → ZMod L) → (S → ZMod L) := fun a j => a j.val
  rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := (Finset.univ : Finset (S → ZMod L)))
      (fun _ _ => Finset.mem_univ _)]
  calc
    ∑ g : S → ZMod L,
        ((Finset.univ.filter (fun a : Fin E → ZMod L => 2 * a e1 = 2 * a e2)).filter
          (fun a => proj a = g)).card
      ≤ ∑ _g : S → ZMod L, 2 := by
        apply Finset.sum_le_sum
        intro g _
        have hcard :
            ((Finset.univ.filter (fun a : Fin E → ZMod L => 2 * a e1 = 2 * a e2)).filter
              (fun a => proj a = g)).card ≤
            (Finset.univ.filter (fun x : ZMod L => 2 * x = 2 * g ⟨e2, hne.symm⟩)).card := by
          refine Finset.card_le_card_of_injOn (fun a => a e1) ?_ ?_
          · intro a ha
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            have h2 : a e2 = g ⟨e2, hne.symm⟩ := congrFun ha.2 ⟨e2, hne.symm⟩
            rw [← h2]
            exact ha.1
          · intro a1 ha1 a2 ha2 h
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
            funext j
            by_cases hj : j = e1
            · subst hj; exact h
            · exact (congrFun ha1.2 ⟨j, hj⟩).trans (congrFun ha2.2 ⟨j, hj⟩).symm
        exact le_trans hcard (card_mul_two_eq_le L _)
    _ = Fintype.card (S → ZMod L) * 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = 2 * L ^ (E - 1) := by
        rw [Fintype.card_fun, ZMod.card L]
        have hScard : Fintype.card S = E - 1 := by
          simp [S, Fintype.card_subtype_compl, Fintype.card_unique]
        rw [hScard, mul_comm]

end ZModCount

section Part1

theorem admissible_valid {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L]
    (a : Fin (∑ i, r i) → ZMod L)
    (hadm : ShiftAdmissible r c hbal L a) :
    IsValidLiftedLDPC r c L (liftedMatrix r c hbal L a) := by
  have hrow : ∀ p : Fin m0 × ZMod L, (∑ q, liftedMatrix r c hbal L a p q) = r p.1 := by
    intro p
    unfold liftedMatrix
    rw [Finset.sum_boole, Nat.cast_id]
    have hbij :
        (Finset.univ.filter (fun q : Fin n0 × ZMod L =>
          ∃ e : Fin (∑ i, r i),
            baseRow r e = p.1 ∧ baseCol r c hbal e = q.1 ∧ p.2 = q.2 + a e)).card =
        (Finset.univ.filter (fun e : Fin (∑ i, r i) => baseRow r e = p.1)).card := by
      symm
      refine Finset.card_bij (fun e _ => (baseCol r c hbal e, p.2 - a e)) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨e, he, rfl, by ring⟩
      · intro e1 he1 e2 he2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
        have hcol : baseCol r c hbal e1 = baseCol r c hbal e2 := congrArg Prod.fst heq
        have hsh : p.2 - a e1 = p.2 - a e2 := congrArg Prod.snd heq
        have ha : a e1 = a e2 := by
          have := congrArg (fun z => p.2 - z) hsh
          simpa using this
        by_contra hne
        exact hadm.1 e1 e2 hne (he1.trans he2.symm) hcol ha
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases hq with ⟨e, hre, hce, hpe⟩
        refine ⟨e, ?_, ?_⟩
        · simp [hre]
        · exact Prod.ext hce (by rw [hpe]; ring)
    rw [hbij, card_baseRow_eq r p.1]
  have hcol : ∀ q : Fin n0 × ZMod L, (∑ p, liftedMatrix r c hbal L a p q) = c q.1 := by
    intro q
    unfold liftedMatrix
    rw [Finset.sum_boole, Nat.cast_id]
    have hbij :
        (Finset.univ.filter (fun p : Fin m0 × ZMod L =>
          ∃ e : Fin (∑ i, r i),
            baseRow r e = p.1 ∧ baseCol r c hbal e = q.1 ∧ p.2 = q.2 + a e)).card =
        (Finset.univ.filter (fun e : Fin (∑ i, r i) => baseCol r c hbal e = q.1)).card := by
      symm
      refine Finset.card_bij (fun e _ => (baseRow r e, q.2 + a e)) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨e, rfl, he, rfl⟩
      · intro e1 he1 e2 he2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
        have hroweq : baseRow r e1 = baseRow r e2 := congrArg Prod.fst heq
        have hsh : q.2 + a e1 = q.2 + a e2 := congrArg Prod.snd heq
        have ha : a e1 = a e2 := add_left_cancel hsh
        by_contra hne
        exact hadm.1 e1 e2 hne hroweq (he1.trans he2.symm) ha
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨e, hre, hce, hpe⟩
        refine ⟨e, ?_, ?_⟩
        · simp [hce]
        · exact Prod.ext hre hpe.symm
    rw [hbij, card_baseCol_eq r c hbal q.1]
  refine ⟨?_, hrow, hcol, ?_, ?_, ?_⟩
  · intro p q
    unfold liftedMatrix
    split_ifs <;> simp
  · intro w
    have hfilt :
        Finset.univ.filter (fun p : Fin m0 × ZMod L =>
          (∑ q, liftedMatrix r c hbal L a p q) = w) =
        (Finset.univ.filter (fun i : Fin m0 => r i = w)) ×ˢ (Finset.univ : Finset (ZMod L)) := by
      ext p
      simp [hrow p]
    rw [hfilt, Finset.card_product, Finset.card_univ, ZMod.card L, mul_comm]
  · intro w
    have hfilt :
        Finset.univ.filter (fun q : Fin n0 × ZMod L =>
          (∑ p, liftedMatrix r c hbal L a p q) = w) =
        (Finset.univ.filter (fun j : Fin n0 => c j = w)) ×ˢ (Finset.univ : Finset (ZMod L)) := by
      ext q
      simp [hcol q]
    rw [hfilt, Finset.card_product, Finset.card_univ, ZMod.card L, mul_comm]
  · intro q1 q2 hqne
    have hprod_eq : ∀ p : Fin m0 × ZMod L,
        liftedMatrix r c hbal L a p q1 * liftedMatrix r c hbal L a p q2 =
        if (∃ e1 : Fin (∑ i, r i),
              baseRow r e1 = p.1 ∧ baseCol r c hbal e1 = q1.1 ∧ p.2 = q1.2 + a e1) ∧
           (∃ e2 : Fin (∑ i, r i),
              baseRow r e2 = p.1 ∧ baseCol r c hbal e2 = q2.1 ∧ p.2 = q2.2 + a e2)
        then 1 else 0 := by
      intro p
      unfold liftedMatrix
      split_ifs <;> simp_all
    simp_rw [hprod_eq]
    rw [Finset.sum_boole, Nat.cast_id]
    by_contra hgt
    have h1lt : 1 < (Finset.univ.filter (fun p : Fin m0 × ZMod L =>
        (∃ e1 : Fin (∑ i, r i),
          baseRow r e1 = p.1 ∧ baseCol r c hbal e1 = q1.1 ∧ p.2 = q1.2 + a e1) ∧
        (∃ e2 : Fin (∑ i, r i),
          baseRow r e2 = p.1 ∧ baseCol r c hbal e2 = q2.1 ∧ p.2 = q2.2 + a e2))).card := by
      omega
    rcases Finset.one_lt_card.mp h1lt with ⟨p1, hp1, p2, hp2, hpne⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with ⟨⟨e1, hr1, hc1, hs1⟩, ⟨e2, hr2, hc2, hs2⟩⟩
    rcases hp2 with ⟨⟨e3, hr3, hc3, hs3⟩, ⟨e4, hr4, hc4, hs4⟩⟩
    have he12 : e1 ≠ e2 := by
      intro h
      subst h
      apply hqne
      exact Prod.ext (hc1.symm.trans hc2) (add_right_cancel (hs1.symm.trans hs2))
    have he13 : e1 ≠ e3 := by
      intro h
      subst h
      apply hpne
      exact Prod.ext (hr1.symm.trans hr3) (hs1.trans hs3.symm)
    have he42 : e4 ≠ e2 := by
      intro h
      subst h
      apply hpne
      exact Prod.ext (hr2.symm.trans hr4) (hs2.trans hs4.symm)
    have he43 : e4 ≠ e3 := by
      intro h
      subst h
      apply hqne
      exact Prod.ext (hc3.symm.trans hc4) (add_right_cancel (hs3.symm.trans hs4))
    have hsum : a e1 + a e4 = a e2 + a e3 := by
      have h1 : q1.2 + a e1 + (q2.2 + a e4) = q2.2 + a e2 + (q1.2 + a e3) := by
        rw [← hs1, ← hs4, ← hs2, ← hs3]
      linear_combination h1
    exact hadm.2 e1 e2 e3 e4 (hr1.trans hr2.symm) (hr3.trans hr4.symm)
      (hc1.trans hc3.symm) (hc2.trans hc4.symm) he12 he13 he42 he43 hsum

end Part1

section Part2

open Classical in
theorem uniform_bound {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L] :
    ((Finset.univ.filter (ShiftAdmissible r c hbal L)).card : ℝ) /
        (Fintype.card (Fin (∑ i, r i) → ZMod L) : ℝ) ≥
      1 - (uniformFailureBound r c : ℝ) / (L : ℝ) := by
  let E := ∑ i, r i
  let rmax := maxRowWeight r
  let cmax := maxColWeight c
  let dmin := min rmax cmax
  let pairs : Finset (Fin E × Fin E) :=
    Finset.univ.filter (fun p =>
      p.1 < p.2 ∧ baseRow r p.1 = baseRow r p.2 ∧ baseCol r c hbal p.1 = baseCol r c hbal p.2)
  let quads : Finset (Fin E × Fin E × Fin E × Fin E) :=
    Finset.univ.filter (fun q =>
      baseRow r q.1 = baseRow r q.2.1 ∧
      baseRow r q.2.2.1 = baseRow r q.2.2.2 ∧
      baseCol r c hbal q.1 = baseCol r c hbal q.2.2.1 ∧
      baseCol r c hbal q.2.1 = baseCol r c hbal q.2.2.2 ∧
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.2.2 ≠ q.2.1 ∧ q.2.2.2 ≠ q.2.2.1 ∧
      (q.1 ≠ q.2.2.2 ∨ q.2.1 ≠ q.2.2.1))
  let badA : Finset (Fin E → ZMod L) :=
    pairs.biUnion (fun p => Finset.univ.filter (fun a => 2 * a p.1 = 2 * a p.2))
  let badQ : Finset (Fin E → ZMod L) :=
    quads.biUnion (fun q =>
      Finset.univ.filter (fun a => a q.1 + a q.2.2.2 = a q.2.1 + a q.2.2.1))
  let bad : Finset (Fin E → ZMod L) :=
    Finset.univ.filter (fun a => ¬ ShiftAdmissible r c hbal L a)
  have hbad_sub : bad ⊆ badA ∪ badQ := by
    intro a ha
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, ShiftAdmissible, not_and_or,
      not_forall, not_not] at ha
    rw [Finset.mem_union]
    rcases ha with ⟨e1, e2, hne, hr, hc, haeq⟩ |
        ⟨e1, e2, e3, e4, hr12, hr34, hc13, hc24, h12, h13, h42, h43, hsum⟩
    · left
      simp only [badA, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, pairs]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(e1, e2), ⟨hlt, hr, hc⟩, by rw [haeq]⟩
      · exact ⟨(e2, e1), ⟨hgt, hr.symm, hc.symm⟩, by rw [haeq]⟩
    · by_cases h14 : e1 ≠ e4
      · right
        simp only [badQ, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, quads]
        exact ⟨(e1, e2, e3, e4),
          ⟨hr12, hr34, hc13, hc24, h12, h13, h42, h43, Or.inl h14⟩, hsum⟩
      · by_cases h23 : e2 ≠ e3
        · right
          simp only [badQ, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, quads]
          exact ⟨(e1, e2, e3, e4),
            ⟨hr12, hr34, hc13, hc24, h12, h13, h42, h43, Or.inr h23⟩, hsum⟩
        · left
          push Not at h14 h23
          subst h14; subst h23
          simp only [badA, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, pairs]
          have heq2 : 2 * a e1 = 2 * a e2 := by linear_combination hsum
          rcases lt_or_gt_of_ne h12 with hlt | hgt
          · exact ⟨(e1, e2), ⟨hlt, hr12, hc13⟩, heq2⟩
          · exact ⟨(e2, e1), ⟨hgt, hr12.symm, hc13.symm⟩, heq2.symm⟩
  have hbadA_card : badA.card ≤ E * (dmin - 1) * L ^ (E - 1) := by
    have h1 : badA.card ≤ pairs.card * (2 * L ^ (E - 1)) := by
      calc
        badA.card ≤ ∑ p ∈ pairs,
            (Finset.univ.filter (fun a : Fin E → ZMod L => 2 * a p.1 = 2 * a p.2)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ pairs, (2 * L ^ (E - 1)) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact card_fun_two_mul_eq_two_mul_le (ne_of_lt hp.1)
        _ = pairs.card * (2 * L ^ (E - 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
    have hpairs : 2 * pairs.card ≤ E * (dmin - 1) := by
      let ordPairs : Finset (Fin E × Fin E) :=
        Finset.univ.filter (fun p =>
          p.1 ≠ p.2 ∧ baseRow r p.1 = baseRow r p.2 ∧ baseCol r c hbal p.1 = baseCol r c hbal p.2)
      let pairs' : Finset (Fin E × Fin E) :=
        Finset.univ.filter (fun p =>
          p.2 < p.1 ∧ baseRow r p.1 = baseRow r p.2 ∧ baseCol r c hbal p.1 = baseCol r c hbal p.2)
      have hdisj : Disjoint pairs pairs' := by
        rw [Finset.disjoint_left]
        intro p hp hp'
        simp only [pairs, pairs', Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
        exact lt_asymm hp.1 hp'.1
      have hunion_sub : pairs ∪ pairs' ⊆ ordPairs := by
        intro p hp
        simp only [Finset.mem_union, pairs, pairs', ordPairs, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp ⊢
        rcases hp with h | h
        · exact ⟨ne_of_lt h.1, h.2.1, h.2.2⟩
        · exact ⟨ne_of_gt h.1, h.2.1, h.2.2⟩
      have hcard_eq : pairs'.card = pairs.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          simp only [pairs, pairs', Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, hp.2.1.symm, hp.2.2.symm⟩
        · intro p1 _ p2 _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp
          refine ⟨(p.2, p.1), ?_, by simp⟩
          simp only [pairs, pairs', Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, hp.2.1.symm, hp.2.2.symm⟩
      have hle_ord : 2 * pairs.card ≤ ordPairs.card := by
        calc
          2 * pairs.card = pairs.card + pairs'.card := by omega
          _ = (pairs ∪ pairs').card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ ordPairs.card := Finset.card_le_card hunion_sub
      have hord_le : ordPairs.card ≤ E * (dmin - 1) := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := (Finset.univ : Finset (Fin E)))
          (fun p _ => Finset.mem_univ p.1)]
        calc
          ∑ e1 : Fin E,
              (ordPairs.filter (fun p => p.1 = e1)).card
            ≤ ∑ _e1 : Fin E, (dmin - 1) := by
              apply Finset.sum_le_sum
              intro e1 _
              have hcard_e1 :
                  (ordPairs.filter (fun p => p.1 = e1)).card ≤
                  (Finset.univ.filter (fun e2 : Fin E =>
                    baseRow r e2 = baseRow r e1 ∧
                    baseCol r c hbal e2 = baseCol r c hbal e1 ∧
                    e2 ≠ e1)).card := by
                refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
                · intro p hp
                  simp only [Finset.mem_coe, ordPairs, Finset.mem_filter, Finset.mem_univ,
                    true_and] at hp ⊢
                  rcases hp with ⟨⟨hne, hr, hc⟩, h1⟩
                  exact ⟨by rw [← h1]; exact hr.symm, by rw [← h1]; exact hc.symm,
                    by rw [← h1]; exact hne.symm⟩
                · intro p1 hp1 p2 hp2 h
                  simp only [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
                  exact Prod.ext (hp1.2.trans hp2.2.symm) h
              exact le_trans hcard_e1 (card_parallel_ne_le r c hbal e1)
          _ = E * (dmin - 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact le_trans hle_ord hord_le
    calc
      badA.card ≤ pairs.card * (2 * L ^ (E - 1)) := h1
      _ = (2 * pairs.card) * L ^ (E - 1) := by ring
      _ ≤ E * (dmin - 1) * L ^ (E - 1) := Nat.mul_le_mul_right _ hpairs
  have hbadQ_card : badQ.card ≤ E * (rmax - 1) * (cmax - 1) * (dmin - 1) * L ^ (E - 1) := by
    have h1 : badQ.card ≤ quads.card * L ^ (E - 1) := by
      calc
        badQ.card ≤ ∑ q ∈ quads,
            (Finset.univ.filter (fun a : Fin E → ZMod L =>
              a q.1 + a q.2.2.2 = a q.2.1 + a q.2.2.1)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ quads, L ^ (E - 1) := by
          apply Finset.sum_le_sum
          intro q hq
          simp only [quads, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          rcases hq with ⟨_, _, _, _, h12, h13, h42, h43, h14 | h23⟩
          · have heq :
                Finset.univ.filter (fun a : Fin E → ZMod L =>
                  a q.1 + a q.2.2.2 = a q.2.1 + a q.2.2.1) =
                Finset.univ.filter (fun a : Fin E → ZMod L =>
                  a q.2.2.2 = a q.2.1 + a q.2.2.1 - a q.1) := by
              ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor <;> intro h <;> linear_combination h
            rw [heq, card_fun_eq_at q.2.2.2 (fun a => a q.2.1 + a q.2.2.1 - a q.1) (by
              intro a x
              simp [h42.symm, h43.symm, h14])]
          · have heq :
                Finset.univ.filter (fun a : Fin E → ZMod L =>
                  a q.1 + a q.2.2.2 = a q.2.1 + a q.2.2.1) =
                Finset.univ.filter (fun a : Fin E → ZMod L =>
                  a q.2.2.1 = a q.1 + a q.2.2.2 - a q.2.1) := by
              ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor <;> intro h <;> linear_combination -h
            rw [heq, card_fun_eq_at q.2.2.1 (fun a => a q.1 + a q.2.2.2 - a q.2.1) (by
              intro a x
              simp [h13, h43, h23])]
        _ = quads.card * L ^ (E - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
    have hquads_card : quads.card ≤ E * (rmax - 1) * (cmax - 1) * (dmin - 1) := by
      let S1 : Fin E → Finset (Fin E) :=
        fun e1 => Finset.univ.filter (fun e2 => baseRow r e2 = baseRow r e1 ∧ e2 ≠ e1)
      let S2 : Fin E → Finset (Fin E) :=
        fun e1 => Finset.univ.filter (fun e3 => baseCol r c hbal e3 = baseCol r c hbal e1 ∧ e3 ≠ e1)
      let S3 : Fin E → Fin E → Finset (Fin E) :=
        fun e2 e3 => Finset.univ.filter (fun e4 =>
          baseRow r e4 = baseRow r e3 ∧ baseCol r c hbal e4 = baseCol r c hbal e2 ∧
          e4 ≠ e2 ∧ e4 ≠ e3)
      have hsub : quads ⊆
          Finset.univ.biUnion (fun e1 : Fin E =>
            (S1 e1).biUnion (fun e2 =>
              (S2 e1).biUnion (fun e3 =>
                (S3 e2 e3).image (fun e4 => (e1, e2, e3, e4))))) := by
        intro q hq
        simp only [quads, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases hq with ⟨hr12, hr34, hc13, hc24, h12, h13, h42, h43, _⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, S1, S2, S3,
          Finset.mem_filter]
        exact ⟨q.1, q.2.1, ⟨hr12.symm, h12.symm⟩, q.2.2.1, ⟨hc13.symm, h13.symm⟩,
          q.2.2.2, ⟨hr34.symm, hc24.symm, h42, h43⟩, rfl⟩
      calc
        quads.card ≤ (Finset.univ.biUnion (fun e1 : Fin E =>
            (S1 e1).biUnion (fun e2 =>
              (S2 e1).biUnion (fun e3 =>
                (S3 e2 e3).image (fun e4 => (e1, e2, e3, e4)))))).card := Finset.card_le_card hsub
        _ ≤ ∑ e1 : Fin E,
            ((S1 e1).biUnion (fun e2 =>
              (S2 e1).biUnion (fun e3 =>
                (S3 e2 e3).image (fun e4 => (e1, e2, e3, e4))))).card := Finset.card_biUnion_le
        _ ≤ ∑ e1 : Fin E, ∑ e2 ∈ S1 e1, ∑ e3 ∈ S2 e1, (S3 e2 e3).card := by
          apply Finset.sum_le_sum
          intro e1 _
          refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun e2 _ => ?_)
          refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun e3 _ => ?_)
          exact Finset.card_image_le
        _ ≤ ∑ e1 : Fin E, ∑ e2 ∈ S1 e1, ∑ _e3 ∈ S2 e1, (dmin - 1) := by
          apply Finset.sum_le_sum; intro e1 _
          apply Finset.sum_le_sum; intro e2 _
          apply Finset.sum_le_sum; intro e3 _
          exact card_quad_last_le r c hbal e2 e3
        _ ≤ ∑ e1 : Fin E, ∑ _e2 ∈ S1 e1, (cmax - 1) * (dmin - 1) := by
          apply Finset.sum_le_sum; intro e1 _
          apply Finset.sum_le_sum; intro e2 _
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (card_col_ne_le r c hbal e1 (baseCol r c hbal e1) rfl)
        _ ≤ ∑ _e1 : Fin E, (rmax - 1) * ((cmax - 1) * (dmin - 1)) := by
          apply Finset.sum_le_sum; intro e1 _
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (card_row_ne_le r e1 (baseRow r e1) rfl)
        _ = E * (rmax - 1) * (cmax - 1) * (dmin - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
    exact le_trans h1 (Nat.mul_le_mul_right _ hquads_card)
  have hbad_card : bad.card ≤ uniformFailureBound r c * L ^ (E - 1) := by
    calc
      bad.card ≤ (badA ∪ badQ).card := Finset.card_le_card hbad_sub
      _ ≤ badA.card + badQ.card := Finset.card_union_le _ _
      _ ≤ E * (dmin - 1) * L ^ (E - 1) +
          E * (rmax - 1) * (cmax - 1) * (dmin - 1) * L ^ (E - 1) :=
        Nat.add_le_add hbadA_card hbadQ_card
      _ = uniformFailureBound r c * L ^ (E - 1) := by
        unfold uniformFailureBound
        dsimp only [E, rmax, cmax, dmin]
        ring
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hcard_total : Fintype.card (Fin E → ZMod L) = L ^ E := by
    rw [Fintype.card_fun, ZMod.card L, Fintype.card_fin]
  have hsplit : (Finset.univ.filter (ShiftAdmissible r c hbal L)).card + bad.card =
      Fintype.card (Fin E → ZMod L) := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := ShiftAdmissible r c hbal L)
    simpa [bad, Finset.card_univ] using this
  have hsplitR : ((Finset.univ.filter (ShiftAdmissible r c hbal L)).card : ℝ) +
      (bad.card : ℝ) = (Fintype.card (Fin E → ZMod L) : ℝ) := by
    exact_mod_cast hsplit
  have htotpos : (0 : ℝ) < (Fintype.card (Fin E → ZMod L) : ℝ) := by
    rw [hcard_total]
    exact_mod_cast Nat.pow_pos (NeZero.pos L)
  have hdiv_le : (bad.card : ℝ) / (Fintype.card (Fin E → ZMod L) : ℝ) ≤
      (uniformFailureBound r c : ℝ) / (L : ℝ) := by
    by_cases hE : E = 0
    · have hK0 : uniformFailureBound r c = 0 := by
        unfold uniformFailureBound
        change E * _ * _ = 0
        rw [hE]
        simp
      have hbad0 : bad.card = 0 := by
        rw [hK0] at hbad_card
        simpa using hbad_card
      rw [hbad0, hK0]
      simp
    · have hpow : (L ^ E : ℕ) = L * L ^ (E - 1) := by
        have h1 : E = (E - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ']
      have hbadR : (bad.card : ℝ) ≤ (uniformFailureBound r c : ℝ) * ((L ^ (E - 1) : ℕ) : ℝ) := by
        exact_mod_cast hbad_card
      have hpowpos : (0 : ℝ) < ((L ^ (E - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_pos (NeZero.pos L)
      rw [hcard_total, hpow, Nat.cast_mul]
      calc
        (bad.card : ℝ) / ((L : ℝ) * ((L ^ (E - 1) : ℕ) : ℝ))
          ≤ ((uniformFailureBound r c : ℝ) * ((L ^ (E - 1) : ℕ) : ℝ)) /
              ((L : ℝ) * ((L ^ (E - 1) : ℕ) : ℝ)) := by
            exact div_le_div_of_nonneg_right hbadR (le_of_lt (mul_pos hLpos hpowpos))
        _ = (uniformFailureBound r c : ℝ) / (L : ℝ) := by
            rw [mul_div_mul_right _ _ (ne_of_gt hpowpos)]
  have hgood_eq :
      ((Finset.univ.filter (ShiftAdmissible r c hbal L)).card : ℝ) /
        (Fintype.card (Fin E → ZMod L) : ℝ) =
      1 - (bad.card : ℝ) / (Fintype.card (Fin E → ZMod L) : ℝ) := by
    have : ((Finset.univ.filter (ShiftAdmissible r c hbal L)).card : ℝ) =
        (Fintype.card (Fin E → ZMod L) : ℝ) - (bad.card : ℝ) := by linarith
    rw [this, sub_div, div_self (ne_of_gt htotpos)]
  change ((Finset.univ.filter (ShiftAdmissible r c hbal L)).card : ℝ) /
      (Fintype.card (Fin E → ZMod L) : ℝ) ≥ 1 - (uniformFailureBound r c : ℝ) / (L : ℝ)
  rw [hgood_eq]
  linarith

end Part2

section Part3

theorem forbiddenShifts_card_le {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L]
    {k : ℕ} (hk : k < ∑ i, r i) (prev : Fin k → ZMod L) :
    (forbiddenShifts r c hbal L hk prev).card ≤ sequentialForbiddenBound r c := by
  let ek : Fin (∑ i, r i) := ⟨k, hk⟩
  let parallel : Finset (Fin k) :=
    Finset.univ.filter (fun e =>
      baseRow r ⟨e.val, lt_trans e.isLt hk⟩ = baseRow r ek ∧
      baseCol r c hbal ⟨e.val, lt_trans e.isLt hk⟩ = baseCol r c hbal ek)
  let bad1 : Finset (ZMod L) :=
    Finset.univ.filter (fun x => ∃ e ∈ parallel, 2 * x = 2 * prev e)
  let bad2 : Finset (ZMod L) :=
    Finset.univ.filter (fun x =>
      ∃ e2 ∈ parallel, ∃ e3 ∈ parallel, e2 ≠ e3 ∧ 2 * x = prev e2 + prev e3)
  let bad3 : Finset (ZMod L) :=
    Finset.univ.filter (fun x =>
      ∃ e2 e3 e4 : Fin k,
        baseRow r ⟨e2.val, lt_trans e2.isLt hk⟩ = baseRow r ek ∧
        baseCol r c hbal ⟨e3.val, lt_trans e3.isLt hk⟩ = baseCol r c hbal ek ∧
        baseRow r ⟨e4.val, lt_trans e4.isLt hk⟩ = baseRow r ⟨e3.val, lt_trans e3.isLt hk⟩ ∧
        baseCol r c hbal ⟨e4.val, lt_trans e4.isLt hk⟩ = baseCol r c hbal ⟨e2.val, lt_trans e2.isLt hk⟩ ∧
        e4 ≠ e2 ∧ e4 ≠ e3 ∧
        x = prev e2 + prev e3 - prev e4)
  let rmax := maxRowWeight r
  let cmax := maxColWeight c
  let dmin := min rmax cmax
  have hpar_le : parallel.card ≤ dmin - 1 := by
    have hinj : parallel.card ≤
        (Finset.univ.filter (fun e : Fin (∑ i, r i) =>
          baseRow r e = baseRow r ek ∧ baseCol r c hbal e = baseCol r c hbal ek ∧ e ≠ ek)).card := by
      refine Finset.card_le_card_of_injOn (fun e : Fin k => (⟨e.val, lt_trans e.isLt hk⟩ : Fin (∑ i, r i)))
        ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, parallel, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        refine ⟨he.1, he.2, ?_⟩
        intro h
        exact absurd (congrArg Fin.val h) (ne_of_lt e.isLt)
      · intro e1 _ e2 _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
    exact le_trans hinj (card_parallel_ne_le r c hbal ek)
  have hbad1_le : bad1.card ≤ 2 * (dmin - 1) := by
    have hsub : bad1 ⊆ parallel.biUnion (fun e => Finset.univ.filter (fun x : ZMod L => 2 * x = 2 * prev e)) := by
      intro x hx
      simp only [bad1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
      exact hx
    calc
      bad1.card ≤ ∑ e ∈ parallel, (Finset.univ.filter (fun x : ZMod L => 2 * x = 2 * prev e)).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ parallel, 2 := Finset.sum_le_sum (fun e _ => card_mul_two_eq_le L _)
      _ = 2 * parallel.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * (dmin - 1) := Nat.mul_le_mul_left 2 hpar_le
  have hbad2_le : bad2.card ≤ 2 * (dmin - 1) ^ 2 := by
    have hsub : bad2 ⊆ (parallel ×ˢ parallel).biUnion
        (fun p => Finset.univ.filter (fun x : ZMod L => 2 * x = prev p.1 + prev p.2)) := by
      intro x hx
      simp only [bad2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product] at hx ⊢
      rcases hx with ⟨e2, he2, e3, he3, _, heq⟩
      exact ⟨(e2, e3), ⟨he2, he3⟩, heq⟩
    calc
      bad2.card ≤ ∑ p ∈ parallel ×ˢ parallel,
          (Finset.univ.filter (fun x : ZMod L => 2 * x = prev p.1 + prev p.2)).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ parallel ×ˢ parallel, 2 := Finset.sum_le_sum (fun _ _ => card_mul_two_eq_le L _)
      _ = 2 * (parallel.card * parallel.card) := by
        rw [Finset.sum_const, Finset.card_product, smul_eq_mul, mul_comm]
      _ ≤ 2 * ((dmin - 1) * (dmin - 1)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hpar_le hpar_le)
      _ = 2 * (dmin - 1) ^ 2 := by ring
  have hbad3_le : bad3.card ≤ (rmax - 1) * (cmax - 1) * (dmin - 1) := by
    let S2 : Finset (Fin k) :=
      Finset.univ.filter (fun e2 => baseRow r ⟨e2.val, lt_trans e2.isLt hk⟩ = baseRow r ek)
    let S3 : Finset (Fin k) :=
      Finset.univ.filter (fun e3 => baseCol r c hbal ⟨e3.val, lt_trans e3.isLt hk⟩ = baseCol r c hbal ek)
    let S4 : Fin k → Fin k → Finset (Fin k) := fun e2 e3 =>
      Finset.univ.filter (fun e4 =>
        baseRow r ⟨e4.val, lt_trans e4.isLt hk⟩ = baseRow r ⟨e3.val, lt_trans e3.isLt hk⟩ ∧
        baseCol r c hbal ⟨e4.val, lt_trans e4.isLt hk⟩ = baseCol r c hbal ⟨e2.val, lt_trans e2.isLt hk⟩ ∧
        e4 ≠ e2 ∧ e4 ≠ e3)
    have hS2_le : S2.card ≤ rmax - 1 := by
      have hinj : S2.card ≤
          (Finset.univ.filter (fun e : Fin (∑ i, r i) => baseRow r e = baseRow r ek ∧ e ≠ ek)).card := by
        refine Finset.card_le_card_of_injOn (fun e : Fin k => (⟨e.val, lt_trans e.isLt hk⟩ : Fin (∑ i, r i)))
          ?_ ?_
        · intro e he
          simp only [Finset.mem_coe, S2, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact ⟨he, fun h => absurd (congrArg Fin.val h) (ne_of_lt e.isLt)⟩
        · intro e1 _ e2 _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
      exact le_trans hinj (card_row_ne_le r ek (baseRow r ek) rfl)
    have hS3_le : S3.card ≤ cmax - 1 := by
      have hinj : S3.card ≤
          (Finset.univ.filter (fun e : Fin (∑ i, r i) =>
            baseCol r c hbal e = baseCol r c hbal ek ∧ e ≠ ek)).card := by
        refine Finset.card_le_card_of_injOn (fun e : Fin k => (⟨e.val, lt_trans e.isLt hk⟩ : Fin (∑ i, r i)))
          ?_ ?_
        · intro e he
          simp only [Finset.mem_coe, S3, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact ⟨he, fun h => absurd (congrArg Fin.val h) (ne_of_lt e.isLt)⟩
        · intro e1 _ e2 _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
      exact le_trans hinj (card_col_ne_le r c hbal ek (baseCol r c hbal ek) rfl)
    have hS4_le : ∀ e2 e3 : Fin k, (S4 e2 e3).card ≤ dmin - 1 := by
      intro e2 e3
      let f2 : Fin (∑ i, r i) := ⟨e2.val, lt_trans e2.isLt hk⟩
      let f3 : Fin (∑ i, r i) := ⟨e3.val, lt_trans e3.isLt hk⟩
      have hinj : (S4 e2 e3).card ≤
          (Finset.univ.filter (fun e4 : Fin (∑ i, r i) =>
            baseRow r e4 = baseRow r f3 ∧ baseCol r c hbal e4 = baseCol r c hbal f2 ∧
            e4 ≠ f2 ∧ e4 ≠ f3)).card := by
        refine Finset.card_le_card_of_injOn (fun e : Fin k => (⟨e.val, lt_trans e.isLt hk⟩ : Fin (∑ i, r i)))
          ?_ ?_
        · intro e he
          simp only [Finset.mem_coe, S4, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          refine ⟨he.1, he.2.1, ?_, ?_⟩
          · intro h; exact he.2.2.1 (Fin.ext (by simpa [f2] using congrArg Fin.val h))
          · intro h; exact he.2.2.2 (Fin.ext (by simpa [f3] using congrArg Fin.val h))
        · intro e1 _ e2' _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
      exact le_trans hinj (card_quad_last_le r c hbal f2 f3)
    have hsub : bad3 ⊆ S2.biUnion (fun e2 => S3.biUnion (fun e3 =>
        (S4 e2 e3).image (fun e4 => prev e2 + prev e3 - prev e4))) := by
      intro x hx
      simp only [bad3, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨e2, e3, e4, hr2, hc3, hr4, hc4, h42, h43, hxeq⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, S2, S3, S4, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨e2, hr2, e3, hc3, e4, ⟨hr4, hc4, h42, h43⟩, hxeq.symm⟩
    calc
      bad3.card ≤ (S2.biUnion (fun e2 => S3.biUnion (fun e3 =>
          (S4 e2 e3).image (fun e4 => prev e2 + prev e3 - prev e4)))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ e2 ∈ S2, ∑ e3 ∈ S3, (S4 e2 e3).card := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun e2 _ => ?_)
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun e3 _ => ?_)
        exact Finset.card_image_le
      _ ≤ ∑ _e2 ∈ S2, ∑ _e3 ∈ S3, (dmin - 1) := by
        apply Finset.sum_le_sum; intro e2 _
        apply Finset.sum_le_sum; intro e3 _
        exact hS4_le e2 e3
      _ = S2.card * (S3.card * (dmin - 1)) := by
        simp [Finset.sum_const, smul_eq_mul]
      _ ≤ (rmax - 1) * ((cmax - 1) * (dmin - 1)) :=
        Nat.mul_le_mul hS2_le (Nat.mul_le_mul_right _ hS3_le)
      _ = (rmax - 1) * (cmax - 1) * (dmin - 1) := by ring
  change (bad1 ∪ bad2 ∪ bad3).card ≤ sequentialForbiddenBound r c
  calc
    (bad1 ∪ bad2 ∪ bad3).card ≤ (bad1 ∪ bad2).card + bad3.card := Finset.card_union_le _ _
    _ ≤ bad1.card + bad2.card + bad3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 2 * (dmin - 1) + 2 * (dmin - 1) ^ 2 + (rmax - 1) * (cmax - 1) * (dmin - 1) :=
      Nat.add_le_add (Nat.add_le_add hbad1_le hbad2_le) hbad3_le
    _ = sequentialForbiddenBound r c := rfl

end Part3

section Part4

lemma firstAllowed_not_mem (L : ℕ) [NeZero L] (bad : Finset (ZMod L)) (hcard : bad.card < L) :
    firstAllowed L bad ∉ bad := by
  have hlt : bad.card < (Finset.univ : Finset (ZMod L)).card := by
    rw [Finset.card_univ, ZMod.card L]
    exact hcard
  have hex : ∃ y : ZMod L, y ∉ bad := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (ZMod L)) ⊆ bad := fun y _ => h y
    exact not_le_of_gt hlt (Finset.card_le_card hsub)
  rcases hex with ⟨y, hy⟩
  have hfind_ex : ∃ i ∈ List.finRange L, decide ((i.val : ZMod L) ∉ bad) = true := by
    refine ⟨⟨y.val, ZMod.val_lt y⟩, List.mem_finRange _, ?_⟩
    rw [decide_eq_true_iff]
    simpa [ZMod.natCast_zmod_val] using hy
  have hsome : ((List.finRange L).find? (fun i : Fin L => decide ((i.val : ZMod L) ∉ bad))).isSome =
      true := List.find?_isSome.mpr hfind_ex
  rcases Option.isSome_iff_exists.mp hsome with ⟨i, hi⟩
  have hpred : (i.val : ZMod L) ∉ bad := by
    have := List.find?_some hi
    simpa using this
  unfold firstAllowed
  rw [hi]
  exact hpred

def ShiftAdmissiblePrefix {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L]
    {k : ℕ} (hk : k ≤ ∑ i, r i) (a : Fin k → ZMod L) : Prop :=
  (∀ e1 e2 : Fin k,
      e1 ≠ e2 →
      baseRow r (Fin.castLE hk e1) = baseRow r (Fin.castLE hk e2) →
      baseCol r c hbal (Fin.castLE hk e1) = baseCol r c hbal (Fin.castLE hk e2) →
      a e1 ≠ a e2) ∧
  (∀ e1 e2 e3 e4 : Fin k,
      baseRow r (Fin.castLE hk e1) = baseRow r (Fin.castLE hk e2) →
      baseRow r (Fin.castLE hk e3) = baseRow r (Fin.castLE hk e4) →
      baseCol r c hbal (Fin.castLE hk e1) = baseCol r c hbal (Fin.castLE hk e3) →
      baseCol r c hbal (Fin.castLE hk e2) = baseCol r c hbal (Fin.castLE hk e4) →
      e1 ≠ e2 → e1 ≠ e3 → e4 ≠ e2 → e4 ≠ e3 →
      a e1 + a e4 ≠ a e2 + a e3)

lemma snoc_not_bad_quad {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L]
    {k : ℕ} (hk : k < ∑ i, r i) (prev : Fin k → ZMod L)
    (x : ZMod L) (hx : x ∉ forbiddenShifts r c hbal L hk prev)
    (e2 e3 e4 : Fin (k + 1))
    (hr12 : baseRow r (Fin.castLE (Nat.succ_le_of_lt hk) (Fin.last k)) =
      baseRow r (Fin.castLE (Nat.succ_le_of_lt hk) e2))
    (hr34 : baseRow r (Fin.castLE (Nat.succ_le_of_lt hk) e3) =
      baseRow r (Fin.castLE (Nat.succ_le_of_lt hk) e4))
    (hc13 : baseCol r c hbal (Fin.castLE (Nat.succ_le_of_lt hk) (Fin.last k)) =
      baseCol r c hbal (Fin.castLE (Nat.succ_le_of_lt hk) e3))
    (hc24 : baseCol r c hbal (Fin.castLE (Nat.succ_le_of_lt hk) e2) =
      baseCol r c hbal (Fin.castLE (Nat.succ_le_of_lt hk) e4))
    (h12 : Fin.last k ≠ e2) (h13 : Fin.last k ≠ e3) (h42 : e4 ≠ e2) (h43 : e4 ≠ e3) :
    Fin.snoc (α := fun _ => ZMod L) prev x (Fin.last k) +
        Fin.snoc (α := fun _ => ZMod L) prev x e4 ≠
      Fin.snoc (α := fun _ => ZMod L) prev x e2 +
        Fin.snoc (α := fun _ => ZMod L) prev x e3 := by
  have he2_lt : e2.val < k := by
    have := e2.isLt
    have hne : e2.val ≠ k := fun h => h12 (Fin.ext h.symm)
    omega
  have he3_lt : e3.val < k := by
    have := e3.isLt
    have hne : e3.val ≠ k := fun h => h13 (Fin.ext h.symm)
    omega
  let f2 : Fin k := ⟨e2.val, he2_lt⟩
  let f3 : Fin k := ⟨e3.val, he3_lt⟩
  have he2_eq : e2 = f2.castSucc := Fin.ext rfl
  have he3_eq : e3 = f3.castSucc := Fin.ext rfl
  have hsnoc_last : Fin.snoc (α := fun _ => ZMod L) prev x (Fin.last k) = x := by
    simp [Fin.snoc_last]
  have hsnoc_2 : Fin.snoc (α := fun _ => ZMod L) prev x e2 = prev f2 := by
    rw [he2_eq, Fin.snoc_castSucc]
  have hsnoc_3 : Fin.snoc (α := fun _ => ZMod L) prev x e3 = prev f3 := by
    rw [he3_eq, Fin.snoc_castSucc]
  rw [hsnoc_last, hsnoc_2, hsnoc_3]
  unfold forbiddenShifts at hx
  simp only [Finset.mem_union, not_or] at hx
  rcases hx with ⟨⟨hx1, hx2⟩, hx3⟩
  by_cases h4last : e4 = Fin.last k
  · rw [h4last, hsnoc_last]
    have hpar2 : baseRow r ⟨f2.val, lt_trans f2.isLt hk⟩ = baseRow r ⟨k, hk⟩ ∧
        baseCol r c hbal ⟨f2.val, lt_trans f2.isLt hk⟩ = baseCol r c hbal ⟨k, hk⟩ := by
      refine ⟨?_, ?_⟩
      · simpa [Fin.castLE, f2] using hr12.symm
      · rw [h4last] at hc24
        simpa [Fin.castLE, f2] using hc24
    have hpar3 : baseRow r ⟨f3.val, lt_trans f3.isLt hk⟩ = baseRow r ⟨k, hk⟩ ∧
        baseCol r c hbal ⟨f3.val, lt_trans f3.isLt hk⟩ = baseCol r c hbal ⟨k, hk⟩ := by
      refine ⟨?_, ?_⟩
      · rw [h4last] at hr34
        simpa [Fin.castLE, f3] using hr34
      · simpa [Fin.castLE, f3] using hc13.symm
    by_cases hf23 : f2 = f3
    · intro hsum
      rw [← hf23] at hsum
      apply hx1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f2, hpar2, by linear_combination hsum⟩
    · intro hsum
      apply hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f2, hpar2, f3, hpar3, hf23, by linear_combination hsum⟩
  · have he4_lt : e4.val < k := by
      have := e4.isLt
      have hne : e4.val ≠ k := fun h => h4last (Fin.ext h)
      omega
    let f4 : Fin k := ⟨e4.val, he4_lt⟩
    have he4_eq : e4 = f4.castSucc := Fin.ext rfl
    rw [he4_eq, Fin.snoc_castSucc]
    intro hsum
    apply hx3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨f2, f3, f4, ?_, ?_, ?_, ?_, ?_, ?_, by linear_combination hsum⟩
    · simpa [Fin.castLE, f2] using hr12.symm
    · simpa [Fin.castLE, f3] using hc13.symm
    · simpa [Fin.castLE, f3, f4] using hr34.symm
    · simpa [Fin.castLE, f2, f4] using hc24.symm
    · intro h; exact h42 (Fin.ext (by simpa [f2, f4] using congrArg Fin.val h))
    · intro h; exact h43 (Fin.ext (by simpa [f3, f4] using congrArg Fin.val h))

lemma greedyPrefix_admissible {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L]
    (hB : sequentialForbiddenBound r c < L) :
    ∀ (k : ℕ) (hk : k ≤ ∑ i, r i),
      ShiftAdmissiblePrefix r c hbal L hk (greedyPrefix r c hbal L k hk) := by
  intro k
  induction k with
  | zero =>
    intro hk
    exact ⟨fun e1 => Fin.elim0 e1, fun e1 => Fin.elim0 e1⟩
  | succ k ih =>
    intro hk
    have hk' : k ≤ ∑ i, r i := Nat.le_of_succ_le hk
    have hprev := ih hk'
    set prev := greedyPrefix r c hbal L k hk'
    set bad := forbiddenShifts r c hbal L hk prev
    set x := firstAllowed L bad
    have hcard : bad.card < L := lt_of_le_of_lt (forbiddenShifts_card_le r c hbal L hk prev) hB
    have hx : x ∉ bad := firstAllowed_not_mem L bad hcard
    have hsnoc_def : greedyPrefix r c hbal L (k + 1) hk =
        Fin.snoc (α := fun _ => ZMod L) prev x := rfl
    rw [hsnoc_def]
    constructor
    · intro e1 e2 hne hr hc
      by_cases h1 : e1 = Fin.last k
      · subst h1
        have he2_lt : e2.val < k := by
          have := e2.isLt
          have hne' : e2.val ≠ k := fun h => hne (Fin.ext h.symm)
          omega
        let f2 : Fin k := ⟨e2.val, he2_lt⟩
        have he2_eq : e2 = f2.castSucc := Fin.ext rfl
        rw [Fin.snoc_last, he2_eq, Fin.snoc_castSucc]
        intro heq
        apply hx
        simp only [bad, forbiddenShifts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        left; left
        exact ⟨f2, ⟨by simpa [Fin.castLE, f2] using hr.symm,
          by simpa [Fin.castLE, f2] using hc.symm⟩, by rw [heq]⟩
      · by_cases h2 : e2 = Fin.last k
        · subst h2
          have he1_lt : e1.val < k := by
            have := e1.isLt
            have hne' : e1.val ≠ k := fun h => hne (Fin.ext h)
            omega
          let f1 : Fin k := ⟨e1.val, he1_lt⟩
          have he1_eq : e1 = f1.castSucc := Fin.ext rfl
          rw [he1_eq, Fin.snoc_castSucc, Fin.snoc_last]
          intro heq
          apply hx
          simp only [bad, forbiddenShifts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]
          left; left
          exact ⟨f1, ⟨by simpa [Fin.castLE, f1] using hr,
            by simpa [Fin.castLE, f1] using hc⟩, by rw [heq]⟩
        · have he1_lt : e1.val < k := by
            have := e1.isLt; have : e1.val ≠ k := fun h => h1 (Fin.ext h); omega
          have he2_lt : e2.val < k := by
            have := e2.isLt; have : e2.val ≠ k := fun h => h2 (Fin.ext h); omega
          let f1 : Fin k := ⟨e1.val, he1_lt⟩
          let f2 : Fin k := ⟨e2.val, he2_lt⟩
          rw [show e1 = f1.castSucc from Fin.ext rfl, show e2 = f2.castSucc from Fin.ext rfl,
            Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hprev.1 f1 f2 (fun h => hne (Fin.ext (by simpa [f1, f2] using congrArg Fin.val h)))
            hr hc
    · intro e1 e2 e3 e4 hr12 hr34 hc13 hc24 h12 h13 h42 h43
      by_cases h1 : e1 = Fin.last k
      · subst h1
        exact snoc_not_bad_quad r c hbal L hk prev x hx e2 e3 e4 hr12 hr34 hc13 hc24 h12 h13 h42 h43
      · by_cases h4 : e4 = Fin.last k
        · subst h4
          intro hsum
          exact snoc_not_bad_quad r c hbal L hk prev x hx e3 e2 e1
            hr34.symm hr12.symm hc24.symm hc13.symm h43 h42 h13 h12
            (by linear_combination hsum)
        · by_cases h2 : e2 = Fin.last k
          · subst h2
            intro hsum
            exact snoc_not_bad_quad r c hbal L hk prev x hx e1 e4 e3
              hr12.symm hr34.symm hc24 hc13 h12.symm h42.symm h13.symm h43.symm
              (by linear_combination -hsum)
          · by_cases h3 : e3 = Fin.last k
            · subst h3
              intro hsum
              exact snoc_not_bad_quad r c hbal L hk prev x hx e4 e1 e2
                hr34 hr12 hc13.symm hc24.symm h43.symm h13.symm h42.symm h12.symm
                (by linear_combination -hsum)
            · have he1_lt : e1.val < k := by
                have := e1.isLt; have : e1.val ≠ k := fun h => h1 (Fin.ext h); omega
              have he2_lt : e2.val < k := by
                have := e2.isLt; have : e2.val ≠ k := fun h => h2 (Fin.ext h); omega
              have he3_lt : e3.val < k := by
                have := e3.isLt; have : e3.val ≠ k := fun h => h3 (Fin.ext h); omega
              have he4_lt : e4.val < k := by
                have := e4.isLt; have : e4.val ≠ k := fun h => h4 (Fin.ext h); omega
              let f1 : Fin k := ⟨e1.val, he1_lt⟩
              let f2 : Fin k := ⟨e2.val, he2_lt⟩
              let f3 : Fin k := ⟨e3.val, he3_lt⟩
              let f4 : Fin k := ⟨e4.val, he4_lt⟩
              rw [show e1 = f1.castSucc from Fin.ext rfl, show e2 = f2.castSucc from Fin.ext rfl,
                show e3 = f3.castSucc from Fin.ext rfl, show e4 = f4.castSucc from Fin.ext rfl,
                Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hprev.2 f1 f2 f3 f4 hr12 hr34 hc13 hc24
                (fun h => h12 (Fin.ext (by simpa [f1, f2] using congrArg Fin.val h)))
                (fun h => h13 (Fin.ext (by simpa [f1, f3] using congrArg Fin.val h)))
                (fun h => h42 (Fin.ext (by simpa [f4, f2] using congrArg Fin.val h)))
                (fun h => h43 (Fin.ext (by simpa [f4, f3] using congrArg Fin.val h)))

theorem greedyShifts_admissible_and_valid {m0 n0 : ℕ} (r : Fin m0 → ℕ) (c : Fin n0 → ℕ)
    (hbal : ∑ i, r i = ∑ j, c j) (L : ℕ) [NeZero L]
    (hB : sequentialForbiddenBound r c < L) :
    ShiftAdmissible r c hbal L (greedyShifts r c hbal L) ∧
    IsValidLiftedLDPC r c L (liftedMatrix r c hbal L (greedyShifts r c hbal L)) := by
  have hadm : ShiftAdmissible r c hbal L (greedyShifts r c hbal L) := by
    have h := greedyPrefix_admissible r c hbal L hB (∑ i, r i) le_rfl
    exact ⟨fun e1 e2 hne hr hc => h.1 e1 e2 hne hr hc,
      fun e1 e2 e3 e4 hr12 hr34 hc13 hc24 h12 h13 h42 h43 =>
        h.2 e1 e2 e3 e4 hr12 hr34 hc13 hc24 h12 h13 h42 h43⟩
  exact ⟨hadm, admissible_valid r c hbal L _ hadm⟩

end Part4

section Part5

open Classical in
theorem example_instantiation :
    ∃ hbal : ∑ i, exampleRows i = ∑ j, exampleCols j,
      (∀ (L : ℕ) [NeZero L], 29 ≤ L →
        IsValidLiftedLDPC exampleRows exampleCols L
          (liftedMatrix exampleRows exampleCols hbal L
            (greedyShifts exampleRows exampleCols hbal L))) ∧
      ((Finset.univ.filter (ShiftAdmissible exampleRows exampleCols hbal 10000)).card : ℝ) /
          (Fintype.card (Fin (∑ i, exampleRows i) → ZMod 10000) : ℝ) > 95 / 100 := by
  have hbal : ∑ i, exampleRows i = ∑ j, exampleCols j := by decide
  refine ⟨hbal, ?_, ?_⟩
  · intro L _ hL
    have hB : sequentialForbiddenBound exampleRows exampleCols = 28 := by decide
    exact (greedyShifts_admissible_and_valid exampleRows exampleCols hbal L (by omega)).2
  · have hK : uniformFailureBound exampleRows exampleCols = 414 := by decide
    have hprob := uniform_bound exampleRows exampleCols hbal 10000
    rw [hK] at hprob
    linarith

end Part5

end OMA.P_mo_219194_c2

theorem OMA.solution : type_of% @OMA.S_mo_219194_c2.main := by
  exact ⟨fun r c hbal L _ a ha => OMA.P_mo_219194_c2.admissible_valid r c hbal L a ha,
    fun r c hbal L _ => OMA.P_mo_219194_c2.uniform_bound r c hbal L,
    fun r c hbal L _ _ hk prev => OMA.P_mo_219194_c2.forbiddenShifts_card_le r c hbal L hk prev,
    fun r c hbal L _ hB => OMA.P_mo_219194_c2.greedyShifts_admissible_and_valid r c hbal L hB,
    OMA.P_mo_219194_c2.example_instantiation⟩
