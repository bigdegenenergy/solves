import OMAStatements.S_mo_301381_c3

/-!
The enumeration and counting arguments from mo-301381-c2 extend to either
choice for each trivial partition. The lower bound uses only schedules whose
rounds are nonempty matchings. With at least three vertices, these rounds also
have more than one block.
-/
namespace OMA.P_mo_301381_c3

open OMA.S_mo_301381_c3

variable {n : ℕ}
variable (d b : Bool)

private theorem iso_self (K : Schedule n) : Iso K K := by
  exact ⟨Equiv.refl _, by simp [relabel]⟩

private theorem rel_comp (K : Schedule n) (s t : Equiv.Perm (Fin n)) :
    relabel t (relabel s K) = relabel (s.trans t) K := by
  simp [relabel, Finset.image_image, Function.comp_def]

private theorem inv_rel (K : Schedule n) (s : Equiv.Perm (Fin n)) :
    relabel s.symm (relabel s K) = K := by
  simp [relabel, Finset.image_image, Function.comp_def]

private theorem flip_iso {K L : Schedule n} (h : Iso K L) : Iso L K := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨s.symm, inv_rel K s⟩

private theorem join_iso {K L M : Schedule n} (h : Iso K L) (g : Iso L M) :
    Iso K M := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨t, rfl⟩ := g
  exact ⟨s.trans t, (rel_comp K s t).symm⟩

private theorem test_yes (K : Schedule n) (rs : List (Schedule n)) :
    true ∈ tests K rs ↔ ∃ L ∈ rs, Iso K L := by
  simp [tests, Iso, mem_permsOfList_iff]

private theorem test_len (K : Schedule n) (rs : List (Schedule n)) :
    (tests K rs).length = rs.length * n.factorial := by
  induction rs with
  | nil => simp [tests]
  | cons L rs ih =>
    simp only [tests, List.flatMap_cons, List.length_append, List.length_map,
      length_permsOfList, List.length_finRange, List.length_cons] at *
    rw [ih, Nat.add_mul, one_mul, Nat.add_comm]

private theorem position_mem (e : Edge n) : e ∈ positions n ↔ e.1 < e.2 := by
  simp only [positions, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h =>
    ⟨List.mem_map.mpr ⟨finProdFinEquiv e, by simp, Equiv.symm_apply_apply _ _⟩, h⟩⟩

private theorem positions_nodup (n : ℕ) : (positions n).Nodup :=
  ((List.nodup_finRange _).map finProdFinEquiv.symm.injective).filter _

private theorem positions_len (n : ℕ) : (positions n).length ≤ n*n := by
  unfold positions
  exact (List.length_filter_le ..).trans (by simp)

/-- 用已经处理的边作为颜色名，可以实现任意指定的颜色相等关系。 -/
private theorem table_covers (c : Edge n → Edge n) (es : List (Edge n)) (hd : es.Nodup) :
    ∃ f ∈ tables es, (∀ p ∈ es, f p ∈ es) ∧
      ∀ p ∈ es, ∀ q ∈ es, (f p = f q ↔ c p = c q) := by
  induction es with
  | nil => exact ⟨id, by simp [tables], by simp, by simp⟩
  | cons e es ih =>
    obtain ⟨hne, hd⟩ := List.nodup_cons.mp hd
    obtain ⟨f, hf, hr, heq⟩ := ih hd
    have aux : ∃ t ∈ e :: (es.map f).dedup, t ∈ e :: es ∧
        ∀ q ∈ es, (t = f q ↔ c e = c q) := by
      by_cases he : ∃ p ∈ es, c e = c p
      · obtain ⟨p, hp, hg⟩ := he
        refine ⟨f p, List.mem_cons_of_mem _ (List.mem_dedup.mpr (List.mem_map_of_mem hp)),
          List.mem_cons_of_mem _ (hr p hp), ?_⟩
        intro q hq
        rw [heq p hp q hq, hg]
      · refine ⟨e, List.mem_cons_self, List.mem_cons_self, ?_⟩
        intro q hq
        exact iff_of_false (fun h => hne (h.symm ▸ hr q hq)) (fun h => he ⟨q,hq,h⟩)
    obtain ⟨t, ht, ht', hte⟩ := aux
    refine ⟨Function.update f e t,
      List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨t, ht, rfl⟩⟩, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simpa using ht'
      · rw [Function.update_of_ne (show p ≠ e by rintro rfl; contradiction)]
        exact List.mem_cons_of_mem _ (hr _ hp)
    · have hu (p) (hp : p ∈ es) : Function.update f e t p = f p :=
        Function.update_of_ne (show p ≠ e by rintro rfl; contradiction) _ _
      intro p hp0 q hq0
      rcases List.mem_cons.mp hp0 with rfl | hp <;> rcases List.mem_cons.mp hq0 with rfl | hq
      · simp
      · rw [Function.update_self, hu q hq, hte _ hq]
      · rw [Function.update_self, hu p hp, eq_comm, hte _ hp, eq_comm]
      · rw [hu _ hp, hu _ hq, heq _ hp _ hq]

private theorem flat_bound {α β : Type} (l : List α) (f : α → List β)
    (k : ℕ) (h : ∀ a, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, add_mul, one_mul,
      Nat.add_comm _ k]
    exact Nat.add_le_add (h _) ih

private theorem input_len (n : ℕ) :
    (inputs n).length ≤ (n*n)^(n*n) * 2 := by
  have h (es : List (Edge n)) (he : es.length ≤ n*n) :
      (tables es).length ≤ (n*n)^es.length := by
    induction es with
    | nil => simp [tables]
    | cons e es ih =>
      rw [List.length_cons] at he
      rw [tables, List.length_cons, pow_succ]
      refine (flat_bound _ _ (n*n) ?_).trans
        (Nat.mul_le_mul_right _ (ih (by omega)))
      intro f
      rw [List.length_map, List.length_cons]
      have hh := List.Sublist.length_le (List.dedup_sublist (l := es.map f))
      rw [List.length_map] at hh
      omega
  have hl := positions_len n
  apply (flat_bound _ _ 2 (by simp)).trans
  apply Nat.mul_le_mul_right
  apply (h _ hl).trans
  by_cases hz : n*n = 0
  · rw [show (positions n).length = n*n by omega]
  · exact Nat.pow_le_pow_right (by omega) hl

private theorem scan_spec (xs : List (Code n)) :
    (∀ K ∈ (scan d b xs).1, Admissible d b K) ∧
    (scan d b xs).1.Pairwise (fun K L => ¬ Iso K L) ∧
    (∀ x ∈ xs, Admissible d b (decode x) → ∃ L ∈ (scan d b xs).1, Iso (decode x) L) := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    obtain ⟨hs, hp, hc⟩ := ih
    by_cases hv : Admissible d b (decode x)
    · by_cases ht : true ∈ tests (decode x) (scan d b xs).1
      · simp only [scan, if_pos hv, if_pos ht, List.forall_mem_cons]
        exact ⟨hs, hp, fun _ => (test_yes ..).mp ht, hc⟩
      · simp only [scan, if_pos hv, if_neg ht, List.forall_mem_cons, List.pairwise_cons]
        refine ⟨⟨hv, hs⟩, ⟨?_, hp⟩, ?_, ?_⟩
        · exact fun L hL hi => ht ((test_yes ..).mpr ⟨L, hL, hi⟩)
        · exact fun _ => ⟨_, List.mem_cons_self, iso_self _⟩
        · intro y hy h
          obtain ⟨L, hL, hi⟩ := hc y hy h
          exact ⟨L, List.mem_cons_of_mem _ hL, hi⟩
    · simp only [scan, if_neg hv, List.forall_mem_cons]
      exact ⟨hs, hp, fun h => (hv h).elim, hc⟩

private theorem scan_bound (xs : List (Code n)) :
    (scan d b xs).1.length ≤ xs.length ∧
    (scan d b xs).2 ≤ xs.length * (1 + xs.length * n.factorial) := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    have h := Nat.mul_le_mul_right n.factorial ih.1
    have h' : (scan d b xs).2 + 1 + (scan d b xs).1.length * n.factorial ≤
        (xs.length + 1) * (1 + (xs.length + 1) * n.factorial) := by
      nlinarith [ih.2]
    simp only [scan, List.length_cons]
    split
    · simp only [test_len]
      split
      · exact ⟨Nat.le.step ih.1, h'⟩
      · exact ⟨Nat.succ_le_succ ih.1, h'⟩
    · exact ⟨Nat.le.step ih.1, le_trans (Nat.le_add_right _ _) h'⟩

@[simp] private theorem edge_mem (e : Edge n) : e ∈ edges n ↔ e.1 ≠ e.2 := by
  simp [edges]

@[simp] private theorem row_mem (c : Edge n → Edge n) (e p : Edge n) :
    p ∈ row c e ↔ p.1 ≠ p.2 ∧ c (key p.1 p.2) = c (key e.1 e.2) := by
  simp [row]

private theorem key_sym (i j : Fin n) : key i j = key j i := by
  simp [key, min_comm, max_comm]

private theorem key_lt {i j : Fin n} (h : i < j) : key i j = (i,j) := by
  simp [key, h.le]

/-- 每轮取其中任一条有向边为标识。空轮次单独记录，不需要选边。 -/
private theorem represent (K : Schedule n) (h : IsKlatsch K) :
    ∃ x : Code n, decode x = K := by
  classical
  let f : Edge n → Round n := fun e =>
    if he : e.1 ≠ e.2 then (h.2 e.1 e.2 he).choose else ∅
  have hf (e : Edge n) (he : e.1 ≠ e.2) :
      f e ∈ K ∧ e ∈ f e ∧ ∀ s ∈ K, e ∈ s → s = f e := by
    simp only [f, dif_pos he]
    exact (h.2 _ _ he).choose_spec
  have hk (e : Edge n) (he : e.1 ≠ e.2) : f (key e.1 e.2) = f e := by
    obtain ⟨i,j⟩ := e
    change i ≠ j at he
    rcases lt_or_gt_of_ne he with hl | hl
    · rw [key_lt hl]
    · rw [key_sym, key_lt hl]
      obtain ⟨hm, hm', _⟩ := hf (i,j) he
      exact ((hf (j,i) he.symm).2.2 _ hm
        (((h.1 _ hm).2.1 i j (.inr hm')).resolve_left he.symm)).symm
  let c : Edge n → Edge n := fun e =>
    if he : (f e).Nonempty then he.choose else e
  have hc (e : Edge n) (he : e.1 ≠ e.2) : c e ∈ f e := by
    have hn : (f e).Nonempty := ⟨e, (hf e he).2.1⟩
    simp only [c, dif_pos hn]
    exact hn.choose_spec
  have hkey (e : Edge n) (he : e.1 ≠ e.2) : c (key e.1 e.2) = (show (f e).Nonempty from
      ⟨e, (hf e he).2.1⟩).choose := by
    have hn : (f e).Nonempty := ⟨e, (hf e he).2.1⟩
    unfold c
    rw [hk e he, dif_pos hn]
  have hr (e : Edge n) (he : e.1 ≠ e.2) : row c e = f e := by
    ext p
    rw [row_mem]
    constructor
    · rintro ⟨hp, heq⟩
      have ha := hc (key p.1 p.2) (by
        rcases lt_or_gt_of_ne hp with hl | hl
        · rw [key_lt hl]; exact hp
        · rw [key_sym, key_lt hl]; exact hp.symm)
      rw [hk p hp, heq, hkey e he] at ha
      have hb : (f e).Nonempty := ⟨e, (hf e he).2.1⟩
      have hne : hb.choose.1 ≠ hb.choose.2 := by
        intro hh
        have hx := hb.choose_spec
        rw [← Prod.eta hb.choose, hh] at hx
        exact (h.1 _ (hf e he).1).1 _ hx
      have un := (hf hb.choose hne).2.2
      rw [(un _ (hf e he).1 hb.choose_spec).trans (un _ (hf p hp).1 ha).symm]
      exact (hf p hp).2.1
    · intro hm
      have hp : p.1 ≠ p.2 := by
        intro hh
        obtain ⟨a,b⟩ := p
        change a = b at hh
        subst b
        exact (h.1 _ (hf e he).1).1 _ hm
      refine ⟨hp, ?_⟩
      have heq := (hf p hp).2.2 _ (hf e he).1 hm
      unfold c
      rw [hk p hp, hk e he, heq]
      have hn : (f p).Nonempty := ⟨p, (hf p hp).2.1⟩
      rw [dif_pos hn, dif_pos hn]
  have hi : (edges n).image (row c) = K.erase ∅ := by
    ext r
    rw [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨e, he, rfl⟩
      have hn := (edge_mem _).mp he
      rw [hr e hn]
      exact ⟨Finset.nonempty_iff_ne_empty.mp ⟨e, (hf e hn).2.1⟩, (hf e hn).1⟩
    · rintro ⟨hne, hm⟩
      obtain ⟨⟨i,j⟩, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hn : i ≠ j := by
        rintro rfl
        exact (h.1 r hm).1 i hp
      exact ⟨(i,j), (edge_mem _).mpr hn, (hr _ hn).trans ((hf (i,j) hn).2.2 _ hm hp).symm⟩
  by_cases hd : ∅ ∈ K
  · exact ⟨(true, c), by simp [decode, hi, Finset.insert_erase hd]⟩
  · exact ⟨(false, c), by simp [decode, hi, Finset.erase_eq_of_notMem hd]⟩

private theorem input_covers (x : Code n) :
    ∃ y ∈ inputs n, decode y = decode x := by
  obtain ⟨b, c⟩ := x
  obtain ⟨f, hf, _, he⟩ := table_covers c _ (positions_nodup n)
  refine ⟨(b, f), List.mem_flatMap.mpr ⟨f, hf, by cases b <;> simp⟩, ?_⟩
  have hk (e : Edge n) (h : e.1 ≠ e.2) : key e.1 e.2 ∈ positions n := by
    rw [position_mem]
    rcases lt_or_gt_of_ne h with hl | hl
    · rw [key_lt hl]; exact hl
    · rw [key_sym, key_lt hl]; exact hl
  have hi : (edges n).image (row f) = (edges n).image (row c) := by
    apply Finset.image_congr
    intro e hm
    ext p
    rw [row_mem, row_mem]
    by_cases hp : p.1 ≠ p.2
    · rw [he _ (hk p hp) _ (hk e ((edge_mem _).mp hm))]
    · simp [hp]
  simp [decode, hi]

private theorem enumeration (n : ℕ) :
    (∀ K ∈ (generate d b n).1, Admissible d b K) ∧
    (generate d b n).1.Pairwise (fun K L => ¬ Iso K L) ∧
    (∀ K : Schedule n, Admissible d b K → ∃! L, L ∈ (generate d b n).1 ∧ Iso K L) := by
  obtain ⟨hs, hp, hc⟩ := scan_spec d b (inputs n)
  refine ⟨hs, hp, ?_⟩
  intro K hK
  obtain ⟨x, rfl⟩ := represent K hK.1
  obtain ⟨y, hy, he⟩ := input_covers x
  obtain ⟨L, hL, hi⟩ := hc y hy (he.symm ▸ hK)
  rw [he] at hi
  refine ⟨L, ⟨hL, hi⟩, ?_⟩
  rintro M ⟨hM, hj⟩
  let : Std.Symm (fun A B : Schedule n => ¬ Iso A B) :=
    ⟨fun _ _ g gi => g (flip_iso gi)⟩
  by_contra hne
  exact hp.forall hM hL hne (join_iso (flip_iso hj) hi)

/- 为估计输出数的下界，考虑相同颜色的不同边没有公共顶点的情形。
此时每个颜色类都是匹配，补上单元素块就得到一个分区。 -/
private theorem matching (c : Edge n → Edge n)
    (hc : ∀ i j k : Fin n, i ≠ j → j ≠ k → c (key i j) = c (key j k) → i = k) :
    IsKlatsch (decode (false, c)) := by
  simp only [decode, Bool.false_eq_true, if_false]
  constructor
  · intro r hr
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hr
    refine ⟨by simp, ?_, ?_⟩
    · intro i j h
      rcases h with h | h
      · exact .inl h.symm
      rw [row_mem] at h
      exact .inr ((row_mem ..).mpr ⟨h.1.symm, by rw [key_sym]; exact h.2⟩)
    · intro i j k h g
      rcases h with rfl | h
      · exact g
      rcases g with rfl | g
      · exact .inr h
      rw [row_mem] at h g
      exact .inl (hc i j k h.1 g.1 (h.2.trans g.2.symm))
  · intro i j hij
    refine ⟨row c (i,j), Finset.mem_image_of_mem _ ((edge_mem _).mpr hij),
      (row_mem ..).mpr ⟨hij, rfl⟩, ?_⟩
    intro s hs hm
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
    rw [row_mem] at hm
    ext p
    rw [row_mem, row_mem, hm.2]

/- 取 4k 个顶点分为四组。将前两组间的 k² 条边与后两组间的 k² 条边
按任意双射配对。每对边组成一轮，其余每条边各自组成一轮。 -/
variable {k : ℕ}

private def leftGrid (h : 4*k ≤ n) (a : Edge k) : Edge n :=
  (⟨a.1.val, by omega⟩, ⟨k + a.2.val, by omega⟩)

private def rightGrid (h : 4*k ≤ n) (a : Edge k) : Edge n :=
  (⟨2*k + a.1.val, by omega⟩, ⟨3*k + a.2.val, by omega⟩)

private theorem left_inj (h : 4*k ≤ n) : Function.Injective (leftGrid h) := by
  intro a b he
  simp [leftGrid, Fin.ext_iff] at he
  exact Prod.ext (Fin.ext he.1) (Fin.ext he.2)

private theorem right_inj (h : 4*k ≤ n) : Function.Injective (rightGrid h) := by
  intro a b he
  simp [rightGrid, Fin.ext_iff] at he
  exact Prod.ext (Fin.ext he.1) (Fin.ext he.2)

private noncomputable def paint (h : 4*k ≤ n) (σ : Equiv.Perm (Edge k)) (e : Edge n) :
    Edge n := by
  classical
  exact if he : ∃ a, rightGrid h a = e then leftGrid h (σ he.choose) else e

private theorem paint_left (h : 4*k ≤ n) (σ : Equiv.Perm (Edge k)) (a : Edge k) :
    paint h σ (leftGrid h a) = leftGrid h a := by
  have hn : ¬ ∃ b, rightGrid h b = leftGrid h a := by
    rintro ⟨b,hb⟩
    simp only [rightGrid, leftGrid, Prod.mk.injEq, Fin.mk.injEq] at hb
    omega
  simp [paint, hn]

private theorem paint_right (h : 4*k ≤ n) (σ : Equiv.Perm (Edge k)) (a : Edge k) :
    paint h σ (rightGrid h a) = leftGrid h (σ a) := by
  have he : ∃ b, rightGrid h b = rightGrid h a := ⟨a,rfl⟩
  rw [paint, dif_pos he, right_inj h he.choose_spec]

private theorem separate (h : 4*k ≤ n) (a b : Edge k) (i j t : Fin n)
    (ha : rightGrid h a = key i j) (hb : leftGrid h b = key j t) : False := by
  have hl := min_le_right i j
  have hr := le_max_left j t
  simp only [rightGrid, leftGrid, key, Prod.mk.injEq] at ha hb
  rw [← ha.1] at hl
  rw [← hb.2] at hr
  have hl' : 2*k + a.1.val ≤ j.val := hl
  have hr' : j.val ≤ k + b.2.val := hr
  omega

private theorem painted_matching (h : 4*k ≤ n) (σ : Equiv.Perm (Edge k)) :
    ∀ i j t : Fin n, i ≠ j → j ≠ t →
      paint h σ (key i j) = paint h σ (key j t) → i = t := by
  intro i j t hij hjt he
  suffices hh : key i j = key j t by
    rcases lt_or_gt_of_ne hij with ha | ha <;> rcases lt_or_gt_of_ne hjt with hb | hb <;>
      simp [key, ha.le, hb.le] at hh <;> omega
  by_cases ha : ∃ a, rightGrid h a = key i j
  · obtain ⟨a, ha⟩ := ha
    rw [← ha, paint_right] at he
    by_cases hb : ∃ b, rightGrid h b = key j t
    · obtain ⟨b, hb⟩ := hb
      rw [← hb, paint_right] at he
      rw [← ha, ← hb, σ.injective (left_inj h he)]
    · rw [paint, dif_neg hb] at he
      exact (separate h a (σ a) i j t ha he).elim
  · rw [paint, dif_neg ha] at he
    by_cases hb : ∃ b, rightGrid h b = key j t
    · obtain ⟨b,hb⟩ := hb
      rw [← hb, paint_right] at he
      exact (separate h b (σ b) t j i (hb.trans (key_sym ..)) (he.symm.trans (key_sym ..))).elim
    · rw [paint, dif_neg hb] at he
      exact he

/-- 每条右侧边的同轮伙伴唯一确定，因而可以恢复整个置换。 -/
private theorem painted_inj (h : 4*k ≤ n) :
    Function.Injective (fun σ => decode (false, paint h σ)) := by
  intro σ τ he
  change decode (false, paint h σ) = decode (false, paint h τ) at he
  ext a : 1
  have hr : (rightGrid h a).1 < (rightGrid h a).2 := by
    simp only [rightGrid, Fin.lt_def]
    omega
  have hl : (leftGrid h (σ a)).1 < (leftGrid h (σ a)).2 := by
    simp only [leftGrid, Fin.lt_def]
    omega
  let r := row (paint h σ) (rightGrid h a)
  have hm : r ∈ decode (false, paint h σ) := by
    exact Finset.mem_image_of_mem _ ((edge_mem _).mpr hr.ne)
  have ha : rightGrid h a ∈ r := (row_mem ..).mpr ⟨hr.ne, rfl⟩
  have hb : leftGrid h (σ a) ∈ r := by
    unfold r
    rw [row_mem]
    exact ⟨hl.ne, by rw [key_lt hl, key_lt hr, Prod.eta, Prod.eta, paint_left, paint_right]⟩
  rw [he] at hm
  change r ∈ (edges n).image (row (paint h τ)) at hm
  obtain ⟨e, _, he'⟩ := Finset.mem_image.mp hm
  rw [← he', row_mem] at ha hb
  have hg := hb.2.trans ha.2.symm
  rw [key_lt hl, key_lt hr, Prod.eta, Prod.eta, paint_left, paint_right] at hg
  exact left_inj h hg

private theorem painted_admissible (hn : 3 ≤ n) (h : 4*k ≤ n)
    (σ : Equiv.Perm (Edge k)) : Admissible d b (decode (false, paint h σ)) := by
  refine ⟨matching _ (painted_matching h σ), ?_, ?_⟩
  · intro _ he
    change ∅ ∈ (edges n).image (row (paint h σ)) at he
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp he
    have hm : e ∈ row (paint h σ) e :=
      (row_mem ..).mpr ⟨(edge_mem e).mp he, rfl⟩
    rw [heq] at hm
    exact Finset.notMem_empty e hm
  · intro _ _ he
    change edges n ∈ (edges n).image (row (paint h σ)) at he
    obtain ⟨e, _, heq⟩ := Finset.mem_image.mp he
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    let t : Fin n := ⟨2, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    have hjt : j ≠ t := by simp [j, t, Fin.ext_iff]
    have hit : i ≠ t := by simp [i, t, Fin.ext_iff]
    have ha : (i, j) ∈ row (paint h σ) e := by
      rw [heq]
      exact (edge_mem (i, j)).mpr hij
    have hb : (j, t) ∈ row (paint h σ) e := by
      rw [heq]
      exact (edge_mem (j, t)).mpr hjt
    exact hit (painted_matching h σ i j t hij hjt
      (((row_mem ..).mp ha).2.trans ((row_mem ..).mp hb).2.symm))

private theorem many (hn : 3 ≤ n) (h : 4*k ≤ n) :
    (k*k).factorial ≤ n.factorial * (generate d b n).1.length := by
  let rs := (generate d b n).1
  have ex (σ : Equiv.Perm (Edge k)) :
      ∃ p : Equiv.Perm (Fin n) × Fin rs.length,
        relabel p.1 (decode (false, paint h σ)) = rs.get p.2 := by
    obtain ⟨L, ⟨hm, t, ht⟩, _⟩ := (enumeration d b n).2.2 _ (painted_admissible d b hn h σ)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    exact ⟨(t,i), ht.trans hi.symm⟩
  choose f hf using ex
  have hinj : Function.Injective f := by
    intro σ τ he
    have ha := hf σ
    rw [he, ← hf τ] at ha
    apply painted_inj h
    simpa only [inv_rel] using congrArg (relabel (f τ).1.symm) ha
  simpa only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Edge, rs]
    using Fintype.card_le_of_injective f hinj

/-- 每个同构类至多包含 n! 个带标号的日程。扣除这一因子后，
输出数的 32 次幂仍足以覆盖所有长度 n²、字母表大小 n+1 的词。 -/
private theorem output_lower (hn : 128 ≤ n) :
    (n+1)^(n*n) ≤ (generate d b n).1.length ^ 32 := by
  let k := n / 4
  let q := (n*n + 31) / 32
  have hk : 4*k ≤ n := by unfold k; omega
  have hk' : n ≤ 4*k + 3 := by unfold k; omega
  have hk'' : 32 ≤ k := by unfold k; omega
  have hd : 32*q ≤ n*n + 31 := by unfold q; omega
  have hd' : n*n ≤ q*32 := by unfold q; omega
  have hsum : n + q ≤ k*k := by
    nlinarith [Nat.mul_le_mul hk' hk', Nat.mul_le_mul_left k hk'']
  have hl : (n+1)^q ≤ (generate d b n).1.length := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
    exact Nat.factorial_mul_pow_le_factorial.trans
      ((Nat.factorial_le hsum).trans (many d b (by omega) hk))
  calc
    _ ≤ (n+1)^(q*32) := Nat.pow_le_pow_right (by omega) hd'
    _ = ((n+1)^q)^32 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left hl _

private theorem total_bound (hn : 128 ≤ n) :
    (generate d b n).2 ≤ (generate d b n).1.length ^ 256 := by
  let B := (n+1)^(n*n)
  have hm : n ≤ n*n := by nlinarith
  have hb : 2 ≤ B := by
    calc
      2 ≤ (n+1)^1 := by rw [pow_one]; omega
      _ ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
  have hp : n.factorial ≤ B := by
    exact (Nat.factorial_le_pow n).trans ((Nat.pow_le_pow_left (Nat.le_succ n) n).trans
      (Nat.pow_le_pow_right (by omega) hm))
  have hi : (inputs n).length ≤ B^3 := by
    apply (input_len n).trans
    rw [pow_succ B 2]
    apply Nat.mul_le_mul _ hb
    unfold B
    rw [← pow_mul, Nat.mul_comm (n*n) 2, pow_mul (n+1) 2 (n*n)]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have ht : 1 + (inputs n).length * n.factorial ≤ B^5 := by
    have ht' : (inputs n).length * n.factorial ≤ B^4 := by
      rw [pow_succ B 3]
      exact Nat.mul_le_mul hi hp
    have hpos : 0 < B^4 := by positivity
    rw [pow_succ B 4]
    nlinarith
  calc
    _ ≤ (inputs n).length * (1 + (inputs n).length * n.factorial) :=
      (scan_bound d b _).2
    _ ≤ B^3 * B^5 := Nat.mul_le_mul hi ht
    _ = B^8 := (pow_add B 3 5).symm
    _ ≤ ((generate d b n).1.length ^ 32)^8 := Nat.pow_le_pow_left (output_lower d b hn) _
    _ = _ := (pow_mul _ 32 8).symm

end OMA.P_mo_301381_c3

open OMA.P_mo_301381_c3

theorem OMA.solution : type_of% @OMA.S_mo_301381_c3.main :=
  fun d b => ⟨enumeration d b, fun _ hn => total_bound d b hn⟩
