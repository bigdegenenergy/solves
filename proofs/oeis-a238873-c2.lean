import OMAStatements.S_oeis_a238873_c2

open OMA.S_oeis_a238873_c2
open scoped BigOperators

namespace OMA

private theorem choose_iff {y : List ℕ} (hy : y.Pairwise (· ≥ ·)) :
    Choosable y ↔ Superdiagonal y := by
  constructor
  · rintro ⟨z, hz, hb⟩ i
    let e (j : Fin (y.length - i.val)) : Fin y.length :=
      ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
    let f (j : Fin (y.length - i.val)) : Fin (y.get i) :=
      ⟨z (e j) - 1, by
        have h := hb (e j)
        have hs : y.get (e j) ≤ y.get i := by
          by_cases he : e j = i
          · rw [he]
          · exact List.pairwise_iff_get.mp hy i (e j) (by
              apply Nat.lt_of_le_of_ne
              · dsimp [e]; omega
              · intro h'; exact he (Fin.ext h'.symm))
        omega⟩
    simpa using Fintype.card_le_of_injective f (by
      intro u v h
      have h' := congrArg Fin.val h
      change z (e u) - 1 = z (e v) - 1 at h'
      have hu := (hb (e u)).1
      have hv := (hb (e v)).1
      have hh := congrArg Fin.val (hz (show z (e u) = z (e v) by omega))
      apply Fin.ext
      change i.val + u.val = i.val + v.val at hh
      omega)
  · intro h
    refine ⟨fun i => y.length - i.val, ?_, fun i => ⟨?_, h i⟩⟩
    · intro i j hij
      apply Fin.ext
      change y.length - i.val = y.length - j.val at hij
      have := i.isLt
      have := j.isLt
      omega
    · change 1 ≤ y.length - i.val
      have := i.isLt
      omega

private def Good (s : Multiset ℕ) : Prop :=
  ∀ t, (s.filter (· ≤ t)).card ≤ t

open Multiset

private theorem good_le {s u : Multiset ℕ} (h : s ≤ u) (hu : Good u) : Good s :=
  fun t => (card_le_card (filter_le_filter _ h)).trans (hu t)

private theorem bounded_card {s : Multiset ℕ} {j : ℕ}
    (h : ∀ x ∈ s, x ≤ j) (g : Good s) : s.card ≤ j := by
  simpa only [filter_eq_self.mpr h] using g j

private theorem good_add {s u : Multiset ℕ} {j : ℕ}
    (h : ∀ x ∈ u, x = j) (g : Good s) (hc : (s + u).card ≤ j) : Good (s + u) := by
  intro t
  by_cases ht : j ≤ t
  · exact (card_le_card (filter_le _ _)).trans (hc.trans ht)
  · have hz : u.filter (· ≤ t) = 0 := filter_eq_nil.mpr fun x hx => by
      simpa [h x hx] using ht
    rw [filter_add, hz, add_zero]
    exact g t

private theorem good_list (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) :
    Good (l : Multiset ℕ) ↔ Superdiagonal l := by
  induction l with
  | nil => simp [Good, Superdiagonal]
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    constructor
    · intro g i
      refine Fin.cases ?_ (fun j => ?_) i
      · apply bounded_card (s := ((a :: l : List ℕ) : Multiset ℕ)) (j := a) ?_ g
        intro x hx
        change x ∈ a :: l at hx
        exact (List.mem_cons.mp hx).elim le_of_eq (hl.1 x)
      · have h := (ih hl.2).mp (good_le (le_cons_self (l : Multiset ℕ) a) g) j
        simpa [Nat.succ_sub_succ_eq_sub] using h
    · intro h
      have ha : (l.length + 1) ≤ a := h 0
      have hg := (ih hl.2).mpr (fun j => by
        simpa [Nat.succ_sub_succ_eq_sub] using h j.succ)
      change Good (a ::ₘ (l : Multiset ℕ))
      rw [← singleton_add, add_comm]
      apply good_add (j := a) (by simp) hg
      simpa [add_comm] using ha

private theorem good_sort (s : Multiset ℕ) :
    Good s ↔ Superdiagonal (s.sort (· ≥ ·)) := by
  simpa only [Multiset.sort_eq] using good_list _ (Multiset.pairwise_sort s (· ≥ ·))

private theorem good_pos {s : Multiset ℕ} (g : Good s) {x : ℕ} (hx : x ∈ s) : 0 < x := by
  have h := g 0
  have hz := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  by_contra hn
  have hh : x ∈ s.filter (· ≤ 0) := mem_filter.mpr ⟨hx, by omega⟩
  rw [hz] at hh
  exact notMem_zero _ hh

private def A (j n : ℕ) :=
  {s : Multiset ℕ // s.sum = n ∧ (∀ x ∈ s, x ≤ j) ∧ Good s}

private def B (j k n : ℕ) :=
  {s : A j n // s.val.card = k}

private instance (j n : ℕ) : Finite (A j n) :=
  Finite.of_injective (fun s => (⟨s.val, good_pos s.property.2.2, s.property.1⟩ : Nat.Partition n))
    (fun _ _ h => Subtype.ext (congrArg Nat.Partition.parts h))

private instance (j k n : ℕ) : Finite (B j k n) :=
  inferInstanceAs (Finite {s : A j n // s.val.card = k})

private theorem count_zero_bound (n : ℕ) : Nat.card (A 0 n) = (if n = 0 then 1 else 0) := by
  classical
  have hz (s : A 0 n) : s.val = 0 :=
    eq_zero_of_forall_notMem fun x hx => (Nat.not_lt_of_le (s.property.2.1 x hx)) (good_pos s.property.2.2 hx)
  by_cases hn : n = 0
  · subst n
    letI : Nonempty (A 0 0) := ⟨⟨0, by simp [Good]⟩⟩
    letI : Subsingleton (A 0 0) := ⟨fun s u => Subtype.ext ((hz s).trans (hz u).symm)⟩
    simpa using (Nat.card_unique (α := A 0 0))
  · letI : IsEmpty (A 0 n) := ⟨fun s => hn (by simpa [hz s] using s.property.1.symm)⟩
    simp [hn]

private theorem sum_split (j : ℕ) (s : Multiset ℕ) (h : ∀ x ∈ s, x ≤ j + 1) :
    s.filter (· ≤ j) + replicate (s.count (j + 1)) (j + 1) = s := by
  rw [← filter_eq']
  have he : s.filter (· = j + 1) = s.filter (fun x => ¬ x ≤ j) := by
    apply filter_congr
    intro x hx
    have := h x hx
    omega
  rw [he, filter_add_not]

private theorem sum_rep (i j : ℕ) : (replicate i j).sum = j * i := by
  simp [sum_replicate, nsmul_eq_mul, Nat.mul_comm]

private theorem F_count (j k n : ℕ) : Nat.card (B j k n) = F j k n := by
  classical
  induction j generalizing k n with
  | zero =>
    rw [F]
    by_cases h : k = 0 ∧ n = 0
    · obtain ⟨rfl, rfl⟩ := h
      letI : Nonempty (B 0 0 0) := ⟨⟨⟨0, by simp [Good]⟩, rfl⟩⟩
      letI : Subsingleton (B 0 0 0) :=
        ⟨fun x y => Subtype.ext (Subtype.ext ((card_eq_zero.mp x.property).trans
          (card_eq_zero.mp y.property).symm))⟩
      simpa using (Nat.card_unique (α := B 0 0 0))
    · letI : IsEmpty (B 0 k n) := ⟨fun s => by
        have hk := bounded_card s.val.property.2.1 s.val.property.2.2
        rw [s.property] at hk
        have hz := card_eq_zero.mp (s.property.trans (Nat.eq_zero_of_le_zero hk))
        exact h ⟨Nat.eq_zero_of_le_zero hk, by simpa [hz] using s.val.property.1.symm⟩⟩
      simp [h]
  | succ j ih =>
    rw [F]
    split_ifs with hk
    swap
    · letI : IsEmpty (B (j + 1) k n) := ⟨fun s => hk (s.property ▸
        bounded_card s.val.property.2.1 s.val.property.2.2)⟩
      simp
    let C (i : Fin (k + 1)) := B j (k - i.val) (n - (j + 1) * i.val) × PLift ((j + 1) * i.val ≤ n)
    have extC (x y : Σ i, C i) (hi : x.1 = y.1)
        (hv : x.2.1.val.val = y.2.1.val.val) : x = y := by
      rcases x with ⟨i, x⟩
      rcases y with ⟨r, y⟩
      dsimp at hi hv
      subst r
      exact congrArg (Sigma.mk i) (Prod.ext (Subtype.ext (Subtype.ext hv)) (Subsingleton.elim _ _))
    have e : B (j + 1) k n ≃ Σ i, C i := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro s
        let u := s.val.val
        let i := u.count (j + 1)
        let v := u.filter (· ≤ j)
        have hs : v + replicate i (j + 1) = u := sum_split j u s.val.property.2.1
        have hc := congrArg Multiset.card hs
        have hn := congrArg Multiset.sum hs
        simp only [card_add, card_replicate] at hc
        simp only [sum_add, sum_rep] at hn
        rw [s.property] at hc
        rw [s.val.property.1] at hn
        refine ⟨⟨i, by omega⟩, ⟨⟨v, ?_, ?_, good_le (filter_le _ _) s.val.property.2.2⟩, ?_⟩, ⟨?_⟩⟩
        · change v.sum = n - (j + 1) * i
          omega
        · intro x hx
          exact (mem_filter.mp (show x ∈ u.filter (· ≤ j) from hx)).2
        · change v.card = k - i
          omega
        · change (j + 1) * i ≤ n
          omega
      · rintro ⟨i, v, ⟨hi⟩⟩
        let u := v.val.val + replicate i.val (j + 1)
        have hn := v.val.property.1
        have hc := v.property
        have hcard : u.card = k := by
          simp only [u, card_add, card_replicate, hc]
          have := i.isLt
          omega
        refine ⟨⟨u, ?_, ?_, ?_⟩, hcard⟩
        · simp only [u, sum_add, sum_rep, hn]
          omega
        · intro x hx
          rcases mem_add.mp hx with hx | hx
          · exact (v.val.property.2.1 x hx).trans (Nat.le_succ j)
          · exact le_of_eq (eq_of_mem_replicate hx)
        · exact good_add (fun _ => eq_of_mem_replicate) v.val.property.2.2 (hcard.le.trans hk)
      · intro s
        apply Subtype.ext
        apply Subtype.ext
        exact sum_split j s.val.val s.val.property.2.1
      · rintro ⟨i, v, hi⟩
        have hm : j + 1 ∉ v.val.val := fun h => by
          have := v.val.property.2.1 _ h
          omega
        have hc : (v.val.val + replicate i.val (j + 1)).count (j + 1) = i.val := by
          simp [count_add, hm]
        have hf : (v.val.val + replicate i.val (j + 1)).filter (· ≤ j) = v.val.val := by
          rw [filter_add, filter_eq_self.mpr v.val.property.2.1, filter_eq_nil.mpr, add_zero]
          intro x hx
          rw [eq_of_mem_replicate hx]
          omega
        exact extC _ _ (Fin.ext hc) hf
    rw [Nat.card_congr e, Nat.card_sigma, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    change Nat.card (B j (k - i.val) (n - (j + 1) * i.val) × PLift ((j + 1) * i.val ≤ n)) = _
    rw [Nat.card_prod, ih]
    by_cases h : (j + 1) * i.val ≤ n
    · letI : Nonempty (PLift ((j + 1) * i.val ≤ n)) := ⟨⟨h⟩⟩
      simp [h, Nat.card_unique]
    · letI : IsEmpty (PLift ((j + 1) * i.val ≤ n)) := ⟨fun x => h x.down⟩
      simp [h]

private theorem count_add_max (j n : ℕ) (hjn : j < n) :
    Nat.card (A (j + 1) n) = Nat.card (A j n) +
      ∑ k ∈ Finset.range (j + 1), F (j + 1) k (n - (j + 1)) := by
  classical
  let P (s : A (j + 1) n) := j + 1 ∈ s.val
  let D := {s : A (j + 1) (n - (j + 1)) // s.val.card ≤ j}
  have e₀ : {s : A (j + 1) n // ¬ P s} ≃ A j n := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s
      refine ⟨s.val.val, s.val.property.1, ?_, s.val.property.2.2⟩
      intro x hx
      have := s.val.property.2.1 x hx
      have hn : x ≠ j + 1 := by
        intro h
        have hp : j + 1 ∉ s.val.val := s.property
        exact hp (h ▸ hx)
      omega
    · intro s
      refine ⟨⟨s.val, s.property.1, fun x hx => (s.property.2.1 x hx).trans (Nat.le_succ j),
        s.property.2.2⟩, ?_⟩
      intro h
      have := s.property.2.1 (j + 1) h
      omega
    · intro s; rfl
    · intro s; rfl
  have e₁ : {s : A (j + 1) n // P s} ≃ D := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s
      have hm : j + 1 ∈ s.val.val := s.property
      have hn := congrArg Multiset.sum (cons_erase hm)
      rw [sum_cons, s.val.property.1] at hn
      exact ⟨⟨s.val.val.erase (j + 1), by omega, fun x hx =>
        s.val.property.2.1 x (mem_of_mem_erase hx),
        good_le (erase_le _ _) s.val.property.2.2⟩, by
          change (s.val.val.erase (j + 1)).card ≤ j
          have hc := card_erase_add_one hm
          have hb := bounded_card s.val.property.2.1 s.val.property.2.2
          omega⟩
    · intro s
      refine ⟨⟨(j + 1) ::ₘ s.val.val, ?_, ?_, ?_⟩, mem_cons_self _ _⟩
      · rw [sum_cons, s.val.property.1]
        omega
      · intro x hx
        exact (mem_cons.mp hx).elim (fun h => h.le) (s.val.property.2.1 x)
      · rw [← singleton_add, add_comm]
        apply good_add (j := j + 1) (by simp) s.val.property.2.2
        simpa using Nat.succ_le_succ s.property
    · intro s
      exact Subtype.ext (Subtype.ext (cons_erase s.property))
    · intro s
      exact Subtype.ext (Subtype.ext (erase_cons_head _ _))
  let f : D → Fin (j + 1) := fun s => ⟨s.val.val.card, Nat.lt_succ_of_le s.property⟩
  have e₂ : D ≃ Σ k : Fin (j + 1), B (j + 1) k.val (n - (j + 1)) := by
    refine (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight fun k => ?_)
    refine ⟨fun s => ⟨s.val.val, congrArg Fin.val s.property⟩,
      fun s => ⟨⟨s.val, by have := k.isLt; have := s.property; omega⟩, Fin.ext s.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr (Equiv.sumCompl P), Nat.card_sum, Nat.card_congr e₀,
    Nat.card_congr (e₁.trans e₂), Nat.card_sigma, add_comm,
    ← Fin.sum_univ_eq_sum_range]
  simp only [F_count]

private theorem count_bounded (j n : ℕ) (h : j ≤ n) :
    Nat.card (A j n) = (if n = 0 then 1 else 0) +
      ∑ i ∈ Finset.range j, ∑ k ∈ Finset.range (i + 1), F (i + 1) k (n - (i + 1)) := by
  induction j with
  | zero => simpa using count_zero_bound n
  | succ j ih =>
    rw [count_add_max j n (by omega), ih (by omega),
      Finset.sum_range_succ (fun i => ∑ k ∈ Finset.range (i + 1), F (i + 1) k (n - (i + 1))) j,
      add_assoc]

private theorem count_main (n : ℕ) : a n = Nat.card (A n n) := by
  apply Nat.card_congr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    exact ⟨s.val.parts, s.val.parts_sum, fun _ => s.val.le_of_mem_parts, (good_sort _).mpr s.property⟩
  · intro s
    exact ⟨⟨s.val, good_pos s.property.2.2, s.property.1⟩, (good_sort _).mp s.property.2.2⟩
  · intro s
    exact Subtype.ext (Nat.Partition.ext rfl)
  · intro s
    rfl

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a238873_c2.main := by
  intro n
  constructor
  · unfold a
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro p
    exact (choose_iff (Multiset.pairwise_sort _ _)).symm
  · exact (count_main n).trans (count_bounded n n le_rfl)

