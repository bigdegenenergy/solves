import OMAStatements.S_mo_403541_c2

open OMA.S_mo_403541_c2

namespace OMA

private theorem splitLeft {A : Type} (p q x y : List A)
    (h : p ++ x = q ++ y) (hlen : p.length ≤ q.length) :
    ∃ d, q = p ++ d ∧ x = d ++ y := by
  induction p generalizing q with
  | nil => exact ⟨q, rfl, h⟩
  | cons a p ih =>
    cases q with
    | nil => simp at hlen
    | cons b q =>
      simp only [List.cons_append, List.cons.injEq] at h
      have hl : p.length ≤ q.length := by simpa using hlen
      obtain ⟨d, hd, hx⟩ := ih q h.2 hl
      exact ⟨d, by simp [h.1, hd], hx⟩

private theorem splitRight {A : Type} (p q x y : List A)
    (h : x ++ p = y ++ q) (hlen : p.length ≤ q.length) :
    ∃ d, q = d ++ p ∧ x = y ++ d := by
  obtain ⟨d, hd, hx⟩ := splitLeft p.reverse q.reverse x.reverse y.reverse
    (by simpa using congrArg List.reverse h) (by simpa using hlen)
  exact ⟨d.reverse, by simpa using congrArg List.reverse hd,
    by simpa using congrArg List.reverse hx⟩

private theorem flattenMem {A : Type} {N : Set (List A)} (e : [] ∈ N)
    (m : ∀ u v, u ∈ N → v ∈ N → u ++ v ∈ N)
    (L : List (List A)) (h : ∀ u ∈ L, minimal N u) : L.flatten ∈ N := by
  induction L with
  | nil => exact e
  | cons u t ih =>
    exact m u t.flatten (h u (by simp)).1 (ih (fun v hv => h v (by simp [hv])))

private theorem factor {A : Type} {N : Set (List A)}
    (w : List A) (hw : w ∈ N) :
    ∃ L : List (List A), (∀ v ∈ L, minimal N v) ∧ L.flatten = w := by
  classical
  by_cases he : w = []
  · exact ⟨[], by simp, he.symm⟩
  by_cases hm : minimal N w
  · exact ⟨[w], by simpa, by simp⟩
  have h : ∃ u v, u ∈ N ∧ v ∈ N ∧ w = u ++ v ∧ u ≠ [] ∧ v ≠ [] := by
    by_contra hn
    apply hm
    refine ⟨hw, he, ?_⟩
    intro u v hu hv huv
    by_contra hh
    exact hn ⟨u, v, hu, hv, huv, fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩
  obtain ⟨u, v, hu, hv, huv, hune, hvne⟩ := h
  have hlu : u.length < w.length := by
    have : v.length ≠ 0 := by simpa using hvne
    simp [huv]
    omega
  have hlv : v.length < w.length := by
    have : u.length ≠ 0 := by simpa using hune
    simp [huv]
    omega
  obtain ⟨U, hU, rfl⟩ := factor u hu
  obtain ⟨V, hV, rfl⟩ := factor v hv
  refine ⟨U ++ V, ?_, by simpa using huv.symm⟩
  intro z hz
  exact (List.mem_append.mp hz).elim (hU z) (hV z)
termination_by w.length

private theorem cut {A : Type} {N : Set (List A)} (e : [] ∈ N)
    (m : ∀ u v, u ∈ N → v ∈ N → u ++ v ∈ N)
    (c : coverCode (minimal N)) {w : List A} (hw : minimal N w)
    (L : List (List A)) (a b : List A) (hL : ∀ u ∈ L, minimal N u)
    (h : a ++ w ++ b = L.flatten) : a ∈ N ∧ b ∈ N := by
  have hn : L ≠ [] := by
    intro hz
    simp [hz, hw.2.1] at h
  by_cases hf : ∀ u t, L = u :: t → a.length < u.length
  · by_cases hb : ∀ t u, L = t ++ [u] → b.length < u.length
    · obtain ⟨_, rfl, rfl⟩ := c w hw L a b hn hL h hf hb
      exact ⟨e, e⟩
    · push_neg at hb
      obtain ⟨t, u, rfl, hlen⟩ := hb
      obtain ⟨d, hd, hh⟩ := splitRight u b t.flatten (a ++ w)
        (by simpa using h.symm) hlen
      have ht : ∀ v ∈ t, minimal N v := fun v hv => hL v (by simp [hv])
      have hs : t.length < (t ++ [u]).length := by simp
      obtain ⟨ha, hdm⟩ := cut e m c hw t a d ht (by simpa [List.append_assoc] using hh.symm)
      exact ⟨ha, hd ▸ m d u hdm (hL u (by simp)).1⟩
  · push_neg at hf
    obtain ⟨u, t, rfl, hlen⟩ := hf
    obtain ⟨d, hd, hh⟩ := splitLeft u a t.flatten (w ++ b)
      (by simpa [List.append_assoc] using h.symm) hlen
    have ht : ∀ v ∈ t, minimal N v := fun v hv => hL v (by simp [hv])
    have hs : t.length < (u :: t).length := by simp
    obtain ⟨hdm, hb⟩ := cut e m c hw t d b ht (by simpa [List.append_assoc] using hh.symm)
    exact ⟨hd ▸ m u d (hL u (by simp)).1 hdm, hb⟩
termination_by L.length

end OMA

open OMA
theorem OMA.solution : type_of% @OMA.S_mo_403541_c2.main := by
  intro A N e m
  constructor
  · intro c w hw L a b hn hL h hf hb
    obtain ⟨ha, hbN⟩ := c a w b hw.1 hw.2.1 (h ▸ flattenMem e m L hL)
    have hae : a = [] := by
      cases L with
      | nil => exact False.elim (hn rfl)
      | cons u t =>
        have hu := hL u (by simp)
        obtain ⟨d, hd, _⟩ := splitLeft a u (w ++ b) t.flatten
          (by simpa [List.append_assoc] using h) (Nat.le_of_lt (hf u t rfl))
        by_contra han
        have hm := (c [] a d ha han (by simpa [hd] using hu.1)).2
        rcases hu.2.2 a d ha hm hd with he | he
        · exact han he
        · simpa [hd, he] using hf u t rfl
    have hbe : b = [] := by
      cases L using List.reverseRecOn with
      | nil => exact False.elim (hn rfl)
      | append_singleton t u =>
        have hu := hL u (by simp)
        obtain ⟨d, hd, _⟩ := splitRight b u (a ++ w) t.flatten
          (by simpa using h) (Nat.le_of_lt (hb t u rfl))
        by_contra hbn
        have hm := (c d b [] hbN hbn (by simpa [hd] using hu.1)).1
        rcases hu.2.2 d b hm hbN hd with he | he
        · simpa [hd, he] using hb t u rfl
        · exact hbn he
    have heq : w = L.flatten := by simpa [hae, hbe] using h
    refine ⟨?_, hae, hbe⟩
    cases L with
    | nil => exact False.elim (hn rfl)
    | cons u t =>
      have hu := hL u (by simp)
      have ht : ∀ v ∈ t, minimal N v := fun v hv => hL v (by simp [hv])
      have hf0 := (hw.2.2 u t.flatten hu.1 (flattenMem e m t ht) heq).resolve_left hu.2.1
      cases t with
      | nil => simpa using heq.symm
      | cons v s =>
        have hv := (ht v (by simp)).2.1
        simp at hf0
        exact False.elim (hv hf0.1)
  · intro c a n b hn hne h
    obtain ⟨L, hL, hflat⟩ := factor n hn
    have step (L : List (List A)) (a b : List A)
        (hL : ∀ u ∈ L, minimal N u) (hne : L ≠ [])
        (h : a ++ L.flatten ++ b ∈ N) : a ∈ N ∧ b ∈ N := by
      induction L generalizing a with
      | nil => exact False.elim (hne rfl)
      | cons u t ih =>
        obtain ⟨T, hT, he⟩ := factor (a ++ (u :: t).flatten ++ b) h
        obtain ⟨ha, ht⟩ := cut e m c (hL u (by simp)) T a (t.flatten ++ b) hT
          (by simpa [List.append_assoc] using he.symm)
        refine ⟨ha, ?_⟩
        by_cases hz : t = []
        · simpa [hz] using ht
        · exact (ih [] (fun v hv => hL v (by simp [hv])) hz (by simpa using ht)).2
    exact step L a b hL (by intro hz; exact hne (by simpa [hz] using hflat.symm))
      (by simpa only [hflat] using h)

