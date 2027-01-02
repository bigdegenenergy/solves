import OMAStatements.S_mo_215895_c2

open OMA.S_mo_215895_c2

private def Hits (s : List ℕ) (e : Edge) := ∃ x ∈ verts e, x ∈ s

private theorem miss_spec (s : List ℕ) (e : Edge) :
    misses s e = true ↔ ¬ Hits s e := by
  simp [misses, Hits, verts]

private theorem removeOne {x : ℕ} {t : List ℕ} (hx : x ∈ t) :
    ∃ r : List ℕ, r.length + 1 = t.length ∧
      (∀ y, y ∈ t ↔ y = x ∨ y ∈ r) := by
  induction t with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨t, rfl, fun _ => List.mem_cons⟩
    · obtain ⟨r, hr, hm⟩ := ih hx
      refine ⟨a :: r, by simp; omega, fun y => ?_⟩
      simp only [List.mem_cons, hm y]
      tauto

private theorem head_mem_of_some {α : Type} {l : List α} {x : α}
    (h : l.head? = some x) : x ∈ l := by
  cases l <;> simp_all

private theorem tree_hits (g : List Edge) (n : ℕ) (s t : List ℕ)
    (ht : t.length ≤ n) (hh : ∀ e ∈ g, Hits (s ++ t) e) :
    ∃ u : List ℕ, (∀ x ∈ u, x ∈ t ∧ x ∈ (explore g s n).1) ∧
      ∀ e ∈ g, Hits (s ++ u) e := by
  have emptyCase (n : ℕ) (s t : List ℕ) (h : ∀ e ∈ g, Hits s e) :
      ∃ u : List ℕ, (∀ x ∈ u, x ∈ t ∧ x ∈ (explore g s n).1) ∧
        ∀ e ∈ g, Hits (s ++ u) e :=
    ⟨[], by simp, by simpa using h⟩
  induction n generalizing s t with
  | zero =>
    have he : t = [] := by simpa using ht
    subst t
    exact emptyCase _ _ _ (by simpa using hh)
  | succ n ih =>
    cases he : (g.filter (misses s)).head? with
    | none =>
      apply emptyCase
      intro e heg
      by_contra h
      have hm : e ∈ g.filter (misses s) :=
        List.mem_filter.mpr ⟨heg, (miss_spec s e).mpr h⟩
      cases hl : g.filter (misses s) with
      | nil => simp [hl] at hm
      | cons a l => simp [hl] at he
    | some e =>
      have hm := List.mem_filter.mp (head_mem_of_some he)
      have hn := (miss_spec s e).mp hm.2
      obtain ⟨x, hx, hxt⟩ := hh e hm.1
      have hxt : x ∈ t := (List.mem_append.mp hxt).resolve_left
        (fun h => hn ⟨x, hx, h⟩)
      obtain ⟨r, hr, hp⟩ := removeOne hxt
      have hh' : ∀ f ∈ g, Hits ((x :: s) ++ r) f := by
        intro f hf
        obtain ⟨y, hy, hym⟩ := hh f hf
        exact ⟨y, hy, by
          simp only [List.mem_append, List.mem_cons, hp] at *
          tauto⟩
      obtain ⟨u, hu, hU⟩ := ih (x :: s) r (by omega) hh'
      refine ⟨x :: u, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨hxt, by simp [explore, he, hx]⟩
        · obtain ⟨hyr, hyt⟩ := hu y hy
          refine ⟨(hp y).mpr (Or.inr hyr), ?_⟩
          simp only [verts, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;>
            simp [explore, he, hyt]
      · intro f hf
        obtain ⟨y, hy, hym⟩ := hU f hf
        exact ⟨y, hy, by simp only [List.mem_append, List.mem_cons] at *; tauto⟩

private def nodes : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + 3 * nodes n

private theorem bounds (g : List Edge) (s : List ℕ) (n : ℕ) :
    (explore g s n).1.length ≤ 3 * nodes n ∧
      (explore g s n).2 ≤ nodes n * g.length := by
  induction n generalizing s with
  | zero => simp [explore, nodes]
  | succ n ih =>
    cases he : (g.filter (misses s)).head? with
    | none =>
      simp [explore, he, nodes, Nat.add_mul]
    | some e =>
      obtain ⟨ha, ha'⟩ := ih (e.a :: s)
      obtain ⟨hb, hb'⟩ := ih (e.b :: s)
      obtain ⟨hc, hc'⟩ := ih (e.c :: s)
      simp only [explore, he, List.length_append, verts, List.length_cons,
        List.length_nil, nodes, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      constructor
      · omega
      · omega

private theorem good_spec (g : List Edge) (s : List ℕ) :
    (g.filter (bad s)).isEmpty = true ↔ Proper g (fun x => s.contains x) := by
  simp only [List.isEmpty_iff, List.filter_eq_nil_iff, Proper, bad, misses]
  simp [verts]
  constructor <;> intro h e he <;> have h := h e he <;> tauto

theorem OMA.solution : type_of% @OMA.S_mo_215895_c2.main := by
  intro g hu hi
  let l := (explore g [] 3).1
  let c := l.sublists.filter fun s => (g.filter (bad s)).isEmpty
  have hc : ∀ s, s ∈ c ↔ List.Sublist s l ∧ Proper g (fun x => s.contains x) := by
    intro s
    change _ ∈ List.filter _ _ ↔ _
    rw [List.mem_filter, List.mem_sublists, good_spec]
  have hs : (solve g).1 = c.head? := rfl
  have hL : l.length ≤ 39 := (bounds g [] 3).1
  refine ⟨hL, ?_, ?_, ?_⟩
  · have hB : (explore g [] 3).2 ≤ 13 * g.length := (bounds g [] 3).2
    have hC : l.sublists.length ≤ 2^39 := by
      rw [List.length_sublists]
      exact Nat.pow_le_pow_right (by decide) hL
    change (explore g [] 3).2 + l.sublists.length * g.length ≤ _
    rw [Nat.add_mul]
    exact Nat.add_le_add hB (Nat.mul_le_mul_right _ hC)
  · intro s h
    exact ((hc s).mp (head_mem_of_some (hs.symm.trans h))).2
  · rw [hs]
    constructor
    · intro h
      rintro ⟨color, hcolor⟩
      have empty : ∀ s, s ∉ c := by intro s hm; cases c <;> simp_all
      by_cases hV : ∀ e ∈ g, ∀ x ∈ verts e, x ∈ l
      · apply empty (l.filter color)
        apply (hc _).mpr
        refine ⟨List.filter_sublist, ?_⟩
        intro e he
        obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := hcolor e he
        exact ⟨⟨x, hx, by simpa [hV e he x hx] using hx'⟩,
          ⟨y, hy, by simpa [hy']⟩⟩
      · push_neg at hV
        obtain ⟨e, heg, x, hxe, hxl⟩ := hV
        have hit : ∀ f ∈ g, Hits ([] ++ verts e) f := by
          intro f hfg
          obtain ⟨y, hy, hy'⟩ := hi f hfg e heg
          exact ⟨y, hy, by simpa using hy'⟩
        obtain ⟨u, hU, hhit⟩ := tree_hits g 3 [] (verts e) (by simp [verts]) hit
        let s := l.filter (fun y => u.contains y)
        have hm (y : ℕ) : y ∈ s ↔ y ∈ u := by
          simp only [s, List.mem_filter, List.contains_iff_mem]
          exact ⟨And.right, fun h => ⟨(hU y h).2, h⟩⟩
        have hxu : x ∉ u := fun h => hxl (hU x h).2
        apply empty s
        apply (hc s).mpr
        refine ⟨List.filter_sublist, ?_⟩
        intro f hf
        obtain ⟨y, hy, hyu⟩ := hhit f hf
        have hyu : y ∈ u := by simpa using hyu
        refine ⟨⟨y, hy, by simpa using (hm y).mpr hyu⟩, ?_⟩
        by_contra hn
        have allU : ∀ z ∈ verts f, z ∈ u := by
          intro z hz
          by_contra hz'
          exact hn ⟨z, hz, by simpa using fun hzS => hz' ((hm z).mp hzS)⟩
        have ha := allU f.a (by simp [verts])
        have hb := allU f.b (by simp [verts])
        have hd := allU f.c (by simp [verts])
        have ha' := (hU f.a ha).1
        have hb' := (hU f.b hb).1
        have hd' := (hU f.c hd).1
        have nd := hu f hf
        simp [verts] at nd hxe ha' hb' hd'
        grind
    · intro h
      cases he : c with
      | nil => rfl
      | cons s cs =>
        exact False.elim (h ⟨_, ((hc s).mp (by simp [he])).2⟩)
