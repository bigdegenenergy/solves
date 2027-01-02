import OMAStatements.S_mo_173033_c3

namespace OMA.P_mo_173033_c3

open OMA.S_mo_173033_c3

variable {α β : Type*} {n : ℕ}

private theorem scan_cost (step : α → β → β × ℕ) (xs : List α) (a : β) (c : ℕ)
    (h : ∀ x ∈ xs, ∀ b, (step x b).2 ≤ c) :
    (scan step xs a).2 ≤ 1 + xs.length * (1 + c) := by
  induction xs generalizing a with
  | nil => simp [scan]
  | cons x xs ih =>
    change 1 + (step x a).2 + (scan step xs (step x a).1).2 ≤ _
    have hx := h x (by simp) a
    have ht := ih (step x a).1 (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, Nat.succ_mul]
    omega

private theorem scan_sum (step : α → β → β × ℕ) (p : β → ℕ) (f : α → ℕ)
    (xs : List α) (a : β)
    (h : ∀ x ∈ xs, ∀ b, p (step x b).1 = p b + f x) :
    p (scan step xs a).1 = p a + (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp [scan]
  | cons x xs ih =>
    change p (scan step xs (step x a).1).1 = _
    rw [ih (step x a).1 (fun y hy => h y (by simp [hy])), h x (by simp)]
    simp [Nat.add_assoc]

private theorem scan_all (step : α → β → β × ℕ) (p : β → Prop) (q : α → Prop)
    (xs : List α) (a : β)
    (h : ∀ x ∈ xs, ∀ b, p (step x b).1 ↔ q x ∧ p b) :
    p (scan step xs a).1 ↔ (∀ x ∈ xs, q x) ∧ p a := by
  induction xs generalizing a with
  | nil => simp [scan]
  | cons x xs ih =>
    change p (scan step xs (step x a).1).1 ↔ _
    rw [ih (step x a).1 (fun y hy => h y (by simp [hy])), h x (by simp)]
    simp only [List.forall_mem_cons]
    tauto

private theorem scan_any (step : α → β → β × ℕ) (p : β → Prop) (q : α → Prop)
    (xs : List α) (a : β)
    (h : ∀ x ∈ xs, ∀ b, p (step x b).1 ↔ q x ∨ p b) :
    p (scan step xs a).1 ↔ (∃ x ∈ xs, q x) ∨ p a := by
  induction xs generalizing a with
  | nil => simp [scan]
  | cons x xs ih =>
    change p (scan step xs (step x a).1).1 ↔ _
    rw [ih (step x a).1 (fun y hy => h y (by simp [hy])), h x (by simp)]
    have hex : (∃ y ∈ x :: xs, q y) ↔ q x ∨ ∃ y ∈ xs, q y := by
      constructor
      · rintro ⟨y, hy, hq⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inl hq
        · exact Or.inr ⟨y, hy, hq⟩
      · rintro (hq | ⟨y, hy, hq⟩)
        · exact ⟨x, List.mem_cons_self, hq⟩
        · exact ⟨y, List.mem_cons_of_mem x hy, hq⟩
    rw [hex]
    exact or_left_comm.trans or_assoc.symm

private theorem occurrences_val (xs : List (Fin n)) (u : Fin n) :
    (occurrences xs u).1 = xs.count u := by
  unfold occurrences
  change id (scan _ xs 0).1 = _
  rw [scan_sum _ id (fun v => if v = u then 1 else 0) _ _ (by intros; rfl)]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [id_eq, List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq] at *
    omega

private theorem occurrences_cost (xs : List (Fin n)) (u : Fin n) :
    (occurrences xs u).2 ≤ 1 + xs.length := by
  simpa [occurrences] using
    (scan_cost (fun (v : Fin n) (a : ℕ) => (a + if v = u then 1 else 0, 0))
      xs 0 0 (by simp))

private theorem row_cost (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (vs xs : List (Fin n)) (u : Fin n) :
    (row G vs xs u).2 ≤ 1 + vs.length * (3 + 2 * xs.length) := by
  unfold row
  have bound := scan_cost
    (fun v (count : ℕ) =>
      let (a, t) := occurrences xs u
      let (b, s) := occurrences xs v
      (count + if 0 < a ∧ 0 < b ∧ G.Adj u v then 1 else 0, t + s))
    vs 0 (2 + 2 * xs.length) (by
      intro v _ a
      change (occurrences xs u).2 + (occurrences xs v).2 ≤ _
      have hu := occurrences_cost xs u
      have hv := occurrences_cost xs v
      omega)
  rw [show 1 + (2 + 2 * xs.length) = 3 + 2 * xs.length by omega] at bound
  exact bound

private theorem score_cost (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (xs : List (Fin n)) (k : ℕ) (hx : xs.length = k) :
    (score G (List.finRange n) xs).2 ≤ leafBound n k := by
  have h : (summarize G (List.finRange n) xs).2 ≤
      1 + n * (3 + k + n * (3 + 2 * k)) := by
    unfold summarize
    have bound := scan_cost
      (fun u acc =>
        let (a, t) := occurrences xs u
        let (d, s) := row G (List.finRange n) xs u
        (⟨acc.distinct && decide (a ≤ 1), acc.sum + d, max acc.max d⟩, t + s))
      (List.finRange n) (⟨true, 0, 0⟩ : Totals)
      (2 + k + n * (3 + 2 * k)) (by
        intro u _ a
        change (occurrences xs u).2 + (row G (List.finRange n) xs u).2 ≤ _
        have c := occurrences_cost xs u
        have d := row_cost G (List.finRange n) xs u
        rw [hx] at c
        rw [List.length_finRange, hx] at d
        omega)
    rw [List.length_finRange, show 1 + (2 + k + n * (3 + 2 * k)) =
      3 + k + n * (3 + 2 * k) by omega] at bound
    exact bound
  change (summarize G (List.finRange n) xs).2 + 1 ≤ _
  unfold leafBound
  omega

private theorem explore_cost (vs : List (Fin n)) (evaluate : List (Fin n) → Scores × ℕ)
    (K B : ℕ) (hb : vs.length + 1 ≤ B)
    (he : ∀ xs, xs.length = K → (evaluate xs).2 ≤ B)
    (k : ℕ) (xs : List (Fin n)) (hx : k + xs.length = K) :
    (explore vs evaluate k xs).2 ≤ (vs.length + 1) ^ k * B := by
  induction k generalizing xs with
  | zero => simpa [explore] using he xs (by simpa using hx)
  | succ k ih =>
    let T := (vs.length + 1) ^ k * B
    have ht : vs.length + 1 ≤ T :=
      hb.trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
    rw [explore]
    calc
      _ ≤ 1 + vs.length * (1 + T) := scan_cost _ _ _ _ (by
        intro u _ a
        change (explore vs evaluate k (u :: xs)).2 ≤ _
        apply ih
        simp only [List.length_cons]
        omega)
      _ ≤ (vs.length + 1) * T := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
        omega
      _ = _ := by simp [T, pow_succ, Nat.mul_comm, Nat.mul_left_comm]

private def internal (G : SimpleGraph (Fin n)) (xs : List (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := u ∈ xs ∧ v ∈ xs ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.2.2⟩

private instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (xs : List (Fin n)) : DecidableRel (internal G xs).Adj := fun u v => by
  unfold internal
  infer_instance

private theorem row_val (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (xs : List (Fin n)) (u : Fin n) :
    (row G (List.finRange n) xs u).1 = (internal G xs).degree u := by
  change id (row G (List.finRange n) xs u).1 = _
  unfold row
  rw [scan_sum _ id (fun v => if (internal G xs).Adj u v then 1 else 0) _ _ (by
    intro v _ a
    change a + (if 0 < (occurrences xs u).1 ∧ 0 < (occurrences xs v).1 ∧ G.Adj u v
      then 1 else 0) = _
    simp [occurrences_val, List.count_pos_iff, internal])]
  simp only [id_eq, Nat.zero_add, ← Fin.sum_univ_def, Finset.sum_boole,
    Nat.cast_id, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

private theorem summary_distinct (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (xs : List (Fin n)) :
    (summarize G (List.finRange n) xs).1.distinct = true ↔ xs.Nodup := by
  unfold summarize
  rw [scan_all _ (fun a : Totals => a.distinct = true) (fun u => xs.count u ≤ 1) _ _ (by
    intro u _ a
    change (a.distinct && decide ((occurrences xs u).1 ≤ 1)) = true ↔ _
    simp [occurrences_val, and_comm])]
  simp [List.nodup_iff_count_le_one]

private theorem summary_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (xs : List (Fin n)) :
    (summarize G (List.finRange n) xs).1.sum =
      2 * (internal G xs).edgeFinset.card := by
  unfold summarize
  rw [scan_sum _ Totals.sum (fun u => (internal G xs).degree u) _ _ (by
    intro u _ a
    change a.sum + (row G (List.finRange n) xs u).1 = _
    rw [row_val])]
  simpa [← Fin.sum_univ_def] using (internal G xs).sum_degrees_eq_twice_card_edges

private theorem summary_max (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (xs : List (Fin n)) (r : ℕ) :
    (summarize G (List.finRange n) xs).1.max ≤ r ↔
      ∀ u, (internal G xs).degree u ≤ r := by
  unfold summarize
  rw [scan_all _ (fun a : Totals => a.max ≤ r) (fun u => (internal G xs).degree u ≤ r) _ _ (by
    intro u _ a
    change max a.max (row G (List.finRange n) xs u).1 ≤ r ↔ _
    rw [row_val, max_le_iff, and_comm])]
  simp

private theorem score_global (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (xs : List (Fin n)) (r : ℕ) :
    (score G (List.finRange n) xs).1.1 ≤ ↑r ↔
      xs.Nodup ∧ Nat.card (internal G xs).edgeSet ≤ r := by
  let a := (summarize G (List.finRange n) xs).1
  change (if a.distinct then ((↑(a.sum / 2) : WithTop ℕ), ↑a.max) else impossible).1 ≤ ↑r ↔ _
  by_cases h : a.distinct = true
  · have hx := (summary_distinct G xs).mp h
    simp only [if_pos h, hx, true_and]
    refine Iff.trans ?_ (show a.sum / 2 ≤ r ↔ _ from ?_)
    · exact WithTop.coe_le_coe (α := ℕ)
    · change (summarize G (List.finRange n) xs).1.sum / 2 ≤ r ↔ _
      rw [summary_sum, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
      omega
  · have hx := mt (summary_distinct G xs).mpr h
    simp [if_neg h, hx, impossible]

private theorem score_local (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (xs : List (Fin n)) (r : ℕ) :
    (score G (List.finRange n) xs).1.2 ≤ ↑r ↔
      xs.Nodup ∧ ∀ u, Nat.card ((internal G xs).neighborSet u) ≤ r := by
  let a := (summarize G (List.finRange n) xs).1
  change (if a.distinct then ((↑(a.sum / 2) : WithTop ℕ), ↑a.max) else impossible).2 ≤ ↑r ↔ _
  by_cases h : a.distinct = true
  · have hx := (summary_distinct G xs).mp h
    simp only [if_pos h, hx, true_and]
    refine Iff.trans ?_ (show a.max ≤ r ↔ _ from ?_)
    · exact WithTop.coe_le_coe (α := ℕ)
    · change (summarize G (List.finRange n) xs).1.max ≤ r ↔ _
      rw [summary_max]
      simp only [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  · have hx := mt (summary_distinct G xs).mpr h
    simp [if_neg h, hx, impossible]

private theorem explore_spec (evaluate : List (Fin n) → Scores × ℕ) (p : Scores → Prop)
    (h0 : ¬ p impossible) (hmin : ∀ a b, p (improve a b) ↔ p a ∨ p b)
    (k : ℕ) (ys : List (Fin n)) :
    p (explore (List.finRange n) evaluate k ys).1 ↔
      ∃ xs : List (Fin n), xs.length = k ∧ p (evaluate (xs ++ ys)).1 := by
  induction k generalizing ys with
  | zero => simp [explore]
  | succ k ih =>
    rw [explore, scan_any _ p (fun u => p (explore (List.finRange n) evaluate k (u :: ys)).1)
      _ _ (fun u _ b => hmin _ _)]
    simp only [h0, or_false, List.mem_finRange, true_and, ih]
    constructor
    · rintro ⟨u, xs, hlen, hp⟩
      refine ⟨xs ++ [u], by simp [hlen], ?_⟩
      simpa [List.append_assoc] using hp
    · rintro ⟨xs, hlen, hp⟩
      have hne : xs ≠ [] := by
        intro h
        simp [h] at hlen
      have hs := List.dropLast_append_getLast hne
      refine ⟨xs.getLast hne, xs.dropLast, ?_, ?_⟩
      · simp [hlen]
      · rwa [← List.singleton_append, ← List.append_assoc, hs]

private theorem destroys_iff (G D : SimpleGraph (Fin n)) (k : ℕ) :
    ¬ smallAlpha k (G \ D) ↔
      ∃ xs : List (Fin n), xs.length = k ∧ xs.Nodup ∧ internal G xs ≤ D := by
  classical
  unfold smallAlpha
  push Not
  constructor
  · rintro ⟨xs, hlen, hnd, h⟩
    refine ⟨xs, hlen, hnd, ?_⟩
    intro u v huv
    simp only [internal] at huv
    by_contra hn
    exact h u huv.1 v huv.2.1 ⟨huv.2.2, hn⟩
  · rintro ⟨xs, hlen, hnd, h⟩
    refine ⟨xs, hlen, hnd, fun u hu v hv hadj => hadj.2 ?_⟩
    apply h
    simpa only [internal] using And.intro hu (And.intro hv hadj.1)

private theorem deletion_spec (G : SimpleGraph (Fin n)) (k : ℕ)
    (p : SimpleGraph (Fin n) → Prop)
    (hmono : ∀ {D E : SimpleGraph (Fin n)}, D ≤ E → p E → p D) :
    (∃ D : SimpleGraph (Fin n), D ≤ G ∧ ¬ smallAlpha k (G \ D) ∧ p D) ↔
      ∃ xs : List (Fin n), xs.length = k ∧ xs.Nodup ∧ p (internal G xs) := by
  constructor
  · rintro ⟨D, _, hd, hp⟩
    obtain ⟨xs, hlen, hnd, hle⟩ := (destroys_iff G D k).mp hd
    exact ⟨xs, hlen, hnd, hmono hle hp⟩
  · rintro ⟨xs, hlen, hnd, hp⟩
    refine ⟨internal G xs, ?_, ?_, hp⟩
    · intro u v h
      simp only [internal] at h
      exact h.2.2
    · exact (destroys_iff G (internal G xs) k).mpr ⟨xs, hlen, hnd, le_rfl⟩

theorem solve : type_of% @OMA.S_mo_173033_c3.main := by
  intro n k G hG
  refine ⟨?_, ?_, ?_⟩
  · intro H hGH hg xs hlen hnd
    obtain ⟨u, hu, v, hv, hadj⟩ := hg xs hlen hnd
    exact ⟨u, hu, v, hv, hGH hadj⟩
  · have h := explore_cost (List.finRange n) (score G (List.finRange n)) k (leafBound n k)
        (by simp only [List.length_finRange, leafBound]; omega)
        (fun xs hx => score_cost G xs k hx) k [] (by simp)
    simpa [compute] using (Nat.add_le_add_left (by simpa using h :
      (explore (List.finRange n) (score G (List.finRange n)) k []).2 ≤ _) (n + 2))
  · intro r
    have hglobal := explore_spec (score G (List.finRange n))
      (fun a => a.1 ≤ (↑r : WithTop ℕ)) (by simp [impossible])
      (fun a b => by simp [improve]) k []
    have hlocal := explore_spec (score G (List.finRange n))
      (fun a => a.2 ≤ (↑r : WithTop ℕ)) (by simp [impossible])
      (fun a b => by simp [improve]) k []
    constructor
    · rw [deletion_spec G k (fun D => Nat.card D.edgeSet ≤ r) (fun h he =>
        (Nat.card_mono (Set.toFinite _) (SimpleGraph.edgeSet_mono h)).trans he)]
      simpa [compute, score_global] using hglobal
    · rw [deletion_spec G k (fun D => ∀ v, Nat.card (D.neighborSet v) ≤ r) (fun h he v =>
        (Nat.card_mono (Set.toFinite _) (fun _ hu => h hu)).trans (he v))]
      simpa [compute, score_local] using hlocal

end OMA.P_mo_173033_c3

theorem OMA.solution : type_of% @OMA.S_mo_173033_c3.main :=
  OMA.P_mo_173033_c3.solve
