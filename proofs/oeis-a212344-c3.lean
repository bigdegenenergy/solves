import OMAStatements.S_oeis_a212344_c3

/-!
# Proof of OEIS A212344 (edition `oeis-a212344-c3`)

Source: https://oeis.org/A212344

This proof establishes all conjectures in OEIS A212344:
- The combinatorial Catalan bijection `a (n + 3) = 5 * catalan n` and linear recurrence
  `(n - 2) * a n = 2 * (2 * n - 7) * a (n - 1)` are adapted from `oeis-a212344-c2`.
- The hypergeometric formal power series solution and uniqueness of the second continued
  fraction `IsCF2` are adapted from `oeis-a212344`.
- The remaining parts prove existence and uniqueness for the first formal continued
  fraction `IsCF1`, the real analytic generating function identity
  `∑_{n ≥ 0} a(n + 3) x^n = 5 * (1 - Real.sqrt (1 - 4 * x)) / (2 * x)` on `|x| < 1 / 4`,
  non-vanishing of all intermediate denominators, and exact closed forms and convergence
  of the finite convergents of both continued fractions on `|x| < 1 / 4`.
-/

namespace OMA.P_oeis_a212344_c3

open List Finset OMA.S_oeis_a212344_c3
open scoped Classical

/-! ## Part 1: Combinatorial bijection and recurrence (adapted from `oeis-a212344-c2`) -/

private abbrev Word := List ℕ

private def Above (l r : Word) : Prop := ∀ x ∈ l, ∀ z ∈ r, z < x

private lemma parts {l r : Word} (h : Avoids132 (l ++ r)) : Avoids132 l ∧ Avoids132 r := by
  constructor
  · intro p y q e x hx z hz
    exact h p y (q ++ r) (by simp [e]) x hx z (mem_append_left _ hz)
  · intro p y q e x hx z hz
    exact h (l ++ p) y q (by simp [e]) x (mem_append_right _ hx) z hz

private lemma splitAtEntry {l r p q : Word} {y : ℕ} (e : l ++ r = p ++ y :: q) :
    (∃ t, l = p ++ y :: t ∧ q = t ++ r) ∨
    (∃ t, p = l ++ t ∧ r = t ++ y :: q) := by
  rcases append_eq_append_iff.mp e with h | ⟨t, hl, ht⟩
  · exact Or.inr h
  rcases cons_eq_append_iff.mp ht with ⟨rfl, rfl⟩ | ⟨s, rfl, hs⟩
  · exact Or.inr ⟨[], by simp [hl], rfl⟩
  · exact Or.inl ⟨s, hl, hs⟩

private lemma join {l r : Word} (hl : Avoids132 l) (hr : Avoids132 r) (d : Above l r) :
    Avoids132 (l ++ r) := by
  intro p y q e x hx z hz a c
  rcases splitAtEntry e with ⟨t, el, rfl⟩ | ⟨t, rfl, er⟩
  · rcases mem_append.mp hz with h | h
    · exact hl p y t el x hx z h a c
    · exact (d x (by rw [el]; exact mem_append_left _ hx) z h).asymm a
  · rcases mem_append.mp hx with h | h
    · exact (d x h z (by rw [er]; simp [hz])).asymm a
    · exact hr t y q er x h z hz a c

private lemma addMax {l : Word} {m : ℕ} (hl : Avoids132 l) (d : ∀ x ∈ l, x < m) :
    Avoids132 (l ++ [m]) := by
  intro p y q e x hx z hz a c
  rcases splitAtEntry e with ⟨t, el, rfl⟩ | ⟨t, rfl, er⟩
  · rcases mem_append.mp hz with h | h
    · exact hl p y t el x hx z h a c
    · simp only [List.mem_singleton] at h
      subst z
      exact (d y (by simp [el])).asymm c
  · have := congrArg List.length er
    simp at this
    have hq : q = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hq] at hz

private noncomputable def av (b n : ℕ) : Finset Word :=
  (range' b n).permutations.toFinset.filter Avoids132

private lemma mem_av {w : Word} {b n : ℕ} :
    w ∈ av b n ↔ w.Perm (range' b n) ∧ Avoids132 w := by
  simp [av, mem_permutations]

private lemma size {w : Word} {b n : ℕ} (h : w ∈ av b n) : w.length = n := by
  simpa using (mem_av.mp h).1.length_eq

private lemma bounds {w : Word} {b n : ℕ} (h : w.Perm (range' b n)) {x : ℕ} (hx : x ∈ w) :
    b ≤ x ∧ x < b + n := by
  simpa using h.mem_iff.mp hx

private lemma combine {l r : Word} {b i j : ℕ}
    (hl : l.Perm (range' (b + j) i)) (hr : r.Perm (range' b j)) :
    (l ++ r).Perm (range' b (i + j)) := by
  apply perm_append_comm.trans
  have e : range' b j ++ range' (b + j) i = range' b (i + j) := by
    rw [add_comm i j, ← range'_append (s := b) (m := j) (n := i) (step := 1), one_mul]
  rw [← e]
  exact hr.append hl

private lemma aboveOf {l r : Word} {b i j : ℕ}
    (hl : l.Perm (range' (b + j) i)) (hr : r.Perm (range' b j)) :
    Above l r := fun _ hx _ hz => lt_of_lt_of_le (bounds hr hz).2 (bounds hl hx).1

private lemma cancelLeft {l r t : Word} (h : (l ++ r).Perm (l ++ t)) : r.Perm t := by
  induction l with
  | nil => exact h
  | cons x l ih => exact ih h.cons_inv

private lemma separate {l r : Word} {b i j : ℕ}
    (h : (l ++ r).Perm (range' b (i + j))) (d : Above l r)
    (hi : l.length = i) (hj : r.length = j) :
    l.Perm (range' (b + j) i) ∧ r.Perm (range' b j) := by
  have nd := nodup_append.mp (h.nodup_iff.mpr (nodup_range' 1))
  have sub : l.toFinset ⊆ (range' (b + j) i).toFinset := by
    intro x hx
    replace hx := List.mem_toFinset.mp hx
    have bx := bounds h (mem_append_left r hx)
    have small : r.toFinset ⊆ Finset.Ico b x := by
      intro z hz
      replace hz := List.mem_toFinset.mp hz
      exact Finset.mem_Ico.mpr ⟨(bounds h (mem_append_right l hz)).1, d x hx z hz⟩
    have le := Finset.card_le_card small
    rw [List.toFinset_card_of_nodup nd.2.1, hj, Nat.card_Ico] at le
    simp only [List.mem_toFinset, List.mem_range'_1]
    omega
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [List.toFinset_card_of_nodup nd.1, List.toFinset_card_of_nodup (nodup_range' 1),
      length_range', hi])
  have pl : l.Perm (range' (b + j) i) := by
    apply (perm_ext_iff_of_nodup nd.1 (nodup_range' 1)).mpr
    intro x
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp eq x
  refine ⟨pl, ?_⟩
  have e := h.trans (combine pl (List.Perm.refl (range' b j))).symm
  exact cancelLeft e

private lemma pivotPerm {l r : Word} {b n : ℕ} :
    (l ++ (b + n) :: r).Perm (range' b (n + 1)) ↔
      (l ++ r).Perm (range' b n) := by
  rw [range'_1_concat]
  constructor
  · intro h
    exact (perm_middle.symm.trans (h.trans perm_append_comm)).cons_inv
  · intro h
    exact perm_middle.trans ((h.cons _).trans (perm_append_comm (l₁ := [b + n])))

private lemma pivot {l r : Word} {b n i j : ℕ}
    (e : i + j = n) (hi : l.length = i) (hj : r.length = j) :
    l ++ (b + n) :: r ∈ av b (n + 1) ↔ l ∈ av (b + j) i ∧ r ∈ av b j := by
  rw [mem_av, pivotPerm, mem_av, mem_av]
  subst n
  constructor
  · rintro ⟨p, h⟩
    have d : Above l r := by
      intro x hx z hz
      have ne := (nodup_append.mp (p.nodup_iff.mpr (nodup_range' 1))).2.2 x hx z hz
      have lt := (bounds p (mem_append_right l hz)).2
      exact lt_of_not_ge fun le => h l _ r rfl x hx z hz (lt_of_le_of_ne le ne) lt
    obtain ⟨pl, pr⟩ := separate p d hi hj
    exact ⟨⟨pl, (parts h).1⟩, pr, (parts (l := [_]) (r := r) (parts h).2).2⟩
  · rintro ⟨⟨pl, hl⟩, pr, hr⟩
    have p := combine pl pr
    refine ⟨p, ?_⟩
    have al := addMax hl (m := b + (i + j)) fun _ hx => (bounds p (mem_append_left r hx)).2
    rw [← List.singleton_append, ← List.append_assoc]
    apply join al hr
    intro x hx z hz
    rcases mem_append.mp hx with h | h
    · exact aboveOf pl pr x h z hz
    · rw [List.mem_singleton] at h
      subst x
      exact (bounds p (mem_append_right l hz)).2

private lemma uniquePivot {l r s t : Word} {m : ℕ} (hl : m ∉ l) (hs : m ∉ s)
    (e : l ++ m :: r = s ++ m :: t) : l = s := by
  rcases append_eq_append_iff.mp e with ⟨u, rfl, h⟩ | ⟨u, rfl, h⟩
  · rcases cons_eq_append_iff.mp h with ⟨rfl, _⟩ | ⟨v, rfl, _⟩
    · simp
    · simp at hs
  · rcases cons_eq_append_iff.mp h with ⟨rfl, _⟩ | ⟨v, rfl, _⟩
    · simp
    · simp at hl

private noncomputable def bucket (b n : ℕ) (k : Fin (n + 1)) : Finset Word :=
  ((av (b + (n - k.val)) k.val) ×ˢ (av b (n - k.val))).image
    fun u => u.1 ++ (b + n) :: u.2

private lemma partition (b n : ℕ) :
    av b (n + 1) = Finset.univ.biUnion (bucket b n) := by
  ext w
  rw [Finset.mem_biUnion]
  constructor
  · intro hw
    have hm : b + n ∈ w := (mem_av.mp hw).1.mem_iff.mpr (by simp)
    obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hm
    have len := size hw
    simp only [length_append, length_cons] at len
    have ht : t.length = n - s.length := by omega
    refine ⟨⟨s.length, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr
      ((pivot (by omega : s.length + (n - s.length) = n) rfl ht).mp hw), rfl⟩
  · rintro ⟨k, _, hk⟩
    obtain ⟨⟨s, t⟩, h, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp h
    exact (pivot (by omega : k.val + (n - k.val) = n) (size hs) (size ht)).mpr ⟨hs, ht⟩

private lemma bucketDisjoint (b n : ℕ) :
    (↑(Finset.univ : Finset (Fin (n + 1))) : Set _).PairwiseDisjoint (bucket b n) := by
  intro k _ u _ ne
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨⟨s, t⟩, h, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨⟨l, r⟩, g, eq⟩ := Finset.mem_image.mp hw'
  have hs : s ∈ av (b + (n - k.val)) k.val := (Finset.mem_product.mp h).1
  have hl : l ∈ av (b + (n - u.val)) u.val := (Finset.mem_product.mp g).1
  have e : l = s := uniquePivot (m := b + n) (r := r) (t := t)
    (fun hx => by have := (bounds (mem_av.mp hl).1 hx).2; omega)
    (fun hx => by have := (bounds (mem_av.mp hs).1 hx).2; omega) eq
  exact ne (Fin.ext ((size hs).symm.trans (e ▸ size hl)))

private lemma countAv (n b : ℕ) : (av b n).card = catalan n := by
  induction n using Nat.case_strong_induction_on generalizing b with
  | hz =>
    have h : av b 0 = {[]} := by
      ext w
      rw [Finset.mem_singleton]
      constructor
      · exact fun hw => List.length_eq_zero_iff.mp (size hw)
      · rintro rfl
        rw [mem_av]
        simp [Avoids132]
    rw [h, Finset.card_singleton, catalan_zero]
  | hi n ih =>
    rw [partition, Finset.card_biUnion (bucketDisjoint b n), catalan_succ]
    apply Finset.sum_congr rfl
    intro k _
    unfold bucket
    rw [Finset.card_image_iff.mpr, Finset.card_product,
      ih k.val (by omega), ih (n - k.val) (by omega)]
    rintro ⟨s, t⟩ hs ⟨l, r⟩ hl eq
    have len : s.length = l.length :=
      (size (Finset.mem_product.mp hs).1).trans (size (Finset.mem_product.mp hl).1).symm
    obtain ⟨e, f⟩ := List.append_inj (t₁ := (b + n) :: t) (t₂ := (b + n) :: r) eq len
    exact Prod.ext e (List.cons.inj f).2

private lemma scoreBound (p r : Word) : matchesNW p r ≤ r.length := by
  induction r generalizing p with
  | nil => simp [matchesNW]
  | cons y r ih =>
    rw [matchesNW, length_cons]
    specialize ih (p ++ [y])
    split <;> omega

private lemma firstThree {l r : Word} (len : l.length = 3) :
    matchesNW [] (l ++ r) = matchesNW l r := by
  match l with
  | x :: y :: z :: [] =>
    simp only [List.cons_append, List.nil_append, matchesNW]
    have h₁ := List.length_filter_le (fun a => decide (y < a)) [x]
    have h₂ := List.length_filter_le (fun a => decide (z < a)) [x, y]
    simp only [length_cons, length_nil] at h₁ h₂
    rw [if_neg (by simp), if_neg (by omega), if_neg (by omega)]
    simp
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at len

private lemma threshold {l t : Word} {y : ℕ} (len : l.length = 3) (d : Above l t) :
    3 ≤ ((l ++ t).filter (fun x => y < x)).length ↔ ∀ x ∈ l, y < x := by
  rw [List.filter_append, length_append]
  constructor
  · intro h
    by_contra! bad
    obtain ⟨x, hx, hxy⟩ := bad
    have ht : t.filter (fun a => y < a) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      obtain ⟨hz, hy⟩ := List.mem_filter.mp hz
      exact (not_lt_of_ge ((d x hx z hz).le.trans hxy)) (of_decide_eq_true hy)
    rw [ht, length_nil] at h
    have le := List.length_filter_le (fun a => decide (y < a)) l
    have eq : l.filter (fun a => y < a) = l :=
      List.filter_sublist.eq_of_length (by omega)
    exact (not_lt_of_ge hxy) (of_decide_eq_true (List.filter_eq_self.mp eq x hx))
  · intro h
    rw [List.filter_eq_self.mpr (by simpa using h), len]
    omega

private lemma fullScore {l r t : Word} (len : l.length = 3) (d : Above l t) :
    matchesNW (l ++ t) r = r.length ↔ Above l r := by
  induction r generalizing t with
  | nil => simp [matchesNW, Above]
  | cons y r ih =>
    rw [matchesNW, length_cons, List.append_assoc]
    by_cases hy : ∀ x ∈ l, y < x
    · rw [if_pos ((threshold len d).mpr hy), Nat.add_comm 1, Nat.add_right_cancel_iff,
        ih (t := t ++ [y]) (by
          intro x hx z hz
          rcases List.mem_append.mp hz with h | h
          · exact d x hx z h
          · rw [List.mem_singleton] at h
            subst z; exact hy x hx)]
      constructor
      · intro h x hx z hz
        rcases List.mem_cons.mp hz with rfl | hm
        · exact hy x hx
        · exact h x hx z hm
      · exact fun h x hx z hz => h x hx z (List.mem_cons_of_mem _ hz)
    · rw [if_neg (mt (threshold len d).mp hy)]
      have bound := scoreBound (l ++ (t ++ [y])) r
      constructor
      · intro h
        omega
      · exact fun h => False.elim (hy fun x hx => h x hx y (by simp))

private lemma topThree {l r : Word} (len : l.length = 3) :
    matchesNW [] (l ++ r) = r.length ↔ Above l r := by
  rw [firstThree len]
  simpa using (fullScore (r := r) (t := []) len (by simp [Above]))

private lemma a_eq_card (n : ℕ) :
    a n = ((List.range n).permutations.toFinset.filter fun w =>
      Avoids132 w ∧ matchesNW [] w = n - 3).card := by
  unfold a Q
  rw [Polynomial.finsetSum_coeff]
  have h1 : ∀ w : Word,
      (Polynomial.X ^ matchesNW [] w : Polynomial ℕ).coeff (n - 3) =
        if matchesNW [] w = n - 3 then 1 else 0 := by
    intro w
    rw [Polynomial.coeff_X_pow]
    by_cases h : matchesNW [] w = n - 3
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  simp_rw [h1, Finset.sum_boole, Nat.cast_id]
  rw [Finset.filter_filter]

lemma coefficient (n : ℕ) : a (n + 3) = 5 * catalan n := by
  let f : Word × Word → Word := fun u => u.1 ++ u.2
  have eq : ((List.range (n + 3)).permutations.toFinset.filter fun w =>
      Avoids132 w ∧ matchesNW [] w = n + 3 - 3) =
      ((av n 3) ×ˢ (av 0 n)).image f := by
    ext w
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_permutations, List.range_eq_range',
      Nat.add_sub_cancel, Finset.mem_image]
    constructor
    · rintro ⟨p, h, score⟩
      have len : w.length = n + 3 := by simpa using p.length_eq
      let l := w.take 3
      let r := w.drop 3
      have e : l ++ r = w := List.take_append_drop _ _
      have hi : l.length = 3 := by simp [l, len]
      have hj : r.length = n := by simp [r, len]
      have d := (topThree (r := r) hi).mp (by rw [e, hj, score])
      have hp : (l ++ r).Perm (range' 0 (3 + n)) := by rw [e, Nat.add_comm 3]; exact p
      obtain ⟨pl, pr⟩ := separate hp d hi hj
      rw [Nat.zero_add] at pl
      obtain ⟨hl, hr⟩ := parts (l := l) (r := r) (by rw [e]; exact h)
      exact ⟨(l, r), Finset.mem_product.mpr
        ⟨mem_av.mpr ⟨pl, hl⟩, mem_av.mpr ⟨pr, hr⟩⟩, e⟩
    · rintro ⟨⟨l, r⟩, hm, rfl⟩
      obtain ⟨hl, hr⟩ := Finset.mem_product.mp hm
      have hi := size hl
      have hj := size hr
      obtain ⟨pl, al⟩ := mem_av.mp hl
      obtain ⟨pr, ar⟩ := mem_av.mp hr
      have pl' : l.Perm (range' (0 + n) 3) := by simpa using pl
      have d := aboveOf pl' pr
      refine ⟨?_, join al ar d, ((topThree hi).mpr d).trans hj⟩
      rw [Nat.add_comm n 3]
      exact combine pl' pr
  have inj : Set.InjOn f ↑((av n 3) ×ˢ (av 0 n)) := by
    rintro ⟨s, t⟩ hs ⟨l, r⟩ hl e
    have len : s.length = l.length :=
      (size (Finset.mem_product.mp hs).1).trans (size (Finset.mem_product.mp hl).1).symm
    obtain ⟨h, g⟩ := List.append_inj (t₁ := t) (t₂ := r) e len
    exact Prod.ext h g
  rw [a_eq_card, eq, Finset.card_image_iff.mpr inj, Finset.card_product,
    countAv, countAv, catalan_three]

lemma step (n : ℕ) : (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n + 1 by omega)
  rw [succ_mul_catalan_eq_centralBinom (n + 1), Nat.succ_mul_centralBinom_succ,
    ← succ_mul_catalan_eq_centralBinom n]
  ring

lemma recurrence (n : ℕ) (hn : 4 ≤ n) :
    (n - 2) * a n = 2 * (2 * n - 7) * a (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 4 + m - 2 = m + 2 := by omega
  have h2 : 2 * (4 + m) - 7 = 2 * m + 1 := by omega
  have h3 : 4 + m - 1 = m + 3 := by omega
  have h4 : 4 + m = (m + 1) + 3 := by omega
  rw [h1, h2, h3, h4, coefficient (m + 1), coefficient m]
  calc (m + 2) * (5 * catalan (m + 1))
      = 5 * ((m + 2) * catalan (m + 1)) := by ring
    _ = 5 * (2 * (2 * m + 1) * catalan m) := by rw [step m]
    _ = 2 * (2 * m + 1) * (5 * catalan m) := by ring

/-! ## Part 2: Formal power series identities (CF2 adapted from `oeis-a212344`) -/

section FormalPowerSeries

open PowerSeries

private def hcoeff (k : ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => hcoeff k n * (2 * ((2 * k + 2 * n + 1 : ℕ) : ℚ) / ((k + n + 2 : ℕ) : ℚ))

private def F21 (k : ℕ) : PowerSeries ℚ :=
  mk (hcoeff k)

private lemma F21_coeff0 (k : ℕ) : coeff 0 (F21 k) = 1 := by
  simp [F21, hcoeff]

private lemma F21_isUnit (k : ℕ) : IsUnit (F21 k) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, F21_coeff0]
  exact isUnit_one

private noncomputable def invF21 (k : ℕ) : PowerSeries ℚ :=
  (((F21_isUnit k).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)

private lemma F21_mul_invF21 (k : ℕ) : F21 k * invF21 k = 1 := by
  change ((F21_isUnit k).unit : PowerSeries ℚ) *
    (((F21_isUnit k).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = 1
  exact Units.mul_inv (F21_isUnit k).unit

private lemma hcoeff_shift (k n : ℕ) :
    hcoeff k (n + 1) =
      (2 * (2 * (k : ℚ) + 1) / ((k : ℚ) + 2)) * hcoeff (k + 1) n := by
  induction n with
  | zero =>
      simp only [hcoeff, one_mul, mul_one]
      push_cast; ring
  | succ n ih =>
      change hcoeff k (n + 1) *
          (2 * ((2 * k + 2 * (n + 1) + 1 : ℕ) : ℚ) / ((k + (n + 1) + 2 : ℕ) : ℚ)) =
        (2 * (2 * (k : ℚ) + 1) / ((k : ℚ) + 2)) *
          (hcoeff (k + 1) n *
            (2 * ((2 * (k + 1) + 2 * n + 1 : ℕ) : ℚ) / ((k + 1 + n + 2 : ℕ) : ℚ)))
      rw [ih]
      have h1 : ((2 * (k + 1) + 2 * n + 1 : ℕ) : ℚ) = ((2 * k + 2 * (n + 1) + 1 : ℕ) : ℚ) := by
        congr 1; omega
      have h2 : ((k + 1 + n + 2 : ℕ) : ℚ) = ((k + (n + 1) + 2 : ℕ) : ℚ) := by
        congr 1; omega
      rw [h1, h2]; ring

private lemma hcoeff_contiguous (k n : ℕ) :
    ((k : ℚ) + 2) * ((k : ℚ) + 3) * hcoeff k (n + 1) =
      ((k : ℚ) + 2) * ((k : ℚ) + 3) * hcoeff (k + 1) (n + 1) +
      2 * (2 * (k : ℚ) + 1) * ((k : ℚ) + 3) * hcoeff (k + 1) n -
      2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3) * hcoeff (k + 2) n := by
  have h1 := hcoeff_shift k n
  have h2 := hcoeff_shift (k + 1) n
  have hk2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  have hk3 : ((k : ℚ) + 3) ≠ 0 := by positivity
  have h1' : ((k : ℚ) + 2) * hcoeff k (n + 1) = 2 * (2 * (k : ℚ) + 1) * hcoeff (k + 1) n := by
    rw [h1]; field_simp [hk2]
  have h2' : ((k : ℚ) + 3) * hcoeff (k + 1) (n + 1) =
      2 * (2 * (k : ℚ) + 3) * hcoeff (k + 2) n := by
    rw [h2]
    have hc1 : (2 * ((k + 1 : ℕ) : ℚ) + 1) = 2 * (k : ℚ) + 3 := by push_cast; ring
    have hc2 : (((k + 1 : ℕ) : ℚ) + 2) = (k : ℚ) + 3 := by push_cast; ring
    rw [hc1, hc2]; field_simp [hk3]
  calc ((k : ℚ) + 2) * ((k : ℚ) + 3) * hcoeff k (n + 1)
      = ((k : ℚ) + 3) * (((k : ℚ) + 2) * hcoeff k (n + 1)) := by ring
    _ = ((k : ℚ) + 3) * (2 * (2 * (k : ℚ) + 1) * hcoeff (k + 1) n) := by rw [h1']
    _ = ((k : ℚ) + 2) * (2 * (2 * (k : ℚ) + 3) * hcoeff (k + 2) n) +
        2 * (2 * (k : ℚ) + 1) * ((k : ℚ) + 3) * hcoeff (k + 1) n -
        2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3) * hcoeff (k + 2) n := by ring
    _ = ((k : ℚ) + 2) * (((k : ℚ) + 3) * hcoeff (k + 1) (n + 1)) +
        2 * (2 * (k : ℚ) + 1) * ((k : ℚ) + 3) * hcoeff (k + 1) n -
        2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3) * hcoeff (k + 2) n := by rw [← h2']
    _ = ((k : ℚ) + 2) * ((k : ℚ) + 3) * hcoeff (k + 1) (n + 1) +
        2 * (2 * (k : ℚ) + 1) * ((k : ℚ) + 3) * hcoeff (k + 1) n -
        2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3) * hcoeff (k + 2) n := by ring

private lemma F21_contiguous (k : ℕ) :
    C (((k : ℚ) + 2) * ((k : ℚ) + 3)) * F21 k =
      (C ((k : ℚ) + 2) + C (2 * (2 * (k : ℚ) + 1)) * X) *
        (C ((k : ℚ) + 3) * F21 (k + 1)) -
      C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X * F21 (k + 2) := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
      conv_rhs => rw [add_mul]
      rw [map_sub, map_add]
      simp only [mul_assoc, coeff_C_mul, coeff_zero_X_mul, F21_coeff0]
      ring
  | succ n =>
      have hL : coeff (n + 1)
          (C (((k : ℚ) + 2) * ((k : ℚ) + 3)) * F21 k) =
          ((k : ℚ) + 2) * ((k : ℚ) + 3) * hcoeff k (n + 1) := by
        rw [coeff_C_mul]; simp [F21]
      have hR1 : coeff (n + 1)
          (C ((k : ℚ) + 2) * (C ((k : ℚ) + 3) * F21 (k + 1))) =
          ((k : ℚ) + 2) * ((k : ℚ) + 3) * hcoeff (k + 1) (n + 1) := by
        rw [coeff_C_mul, coeff_C_mul]; simp [F21]; ring
      have hR2 : coeff (n + 1)
          (C (2 * (2 * (k : ℚ) + 1)) * X *
            (C ((k : ℚ) + 3) * F21 (k + 1))) =
          2 * (2 * (k : ℚ) + 1) * ((k : ℚ) + 3) * hcoeff (k + 1) n := by
        rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_C_mul]
        simp [F21]; ring
      have hR3 : coeff (n + 1)
          (C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X * F21 (k + 2)) =
          2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3) * hcoeff (k + 2) n := by
        rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
        simp [F21]
      conv_rhs => rw [add_mul]
      rw [map_sub, map_add, hL, hR1, hR2, hR3]
      exact hcoeff_contiguous k n

private noncomputable def T_sol (k : ℕ) : PowerSeries ℚ :=
  C ((k : ℚ) + 2) * F21 k * invF21 (k + 1)

private lemma T_sol_coeff0 (k : ℕ) : coeff 0 (T_sol k) = (k : ℚ) + 2 := by
  have hinv0 : coeff 0 (invF21 (k + 1)) = 1 := by
    have h0 := congrArg (coeff 0) (F21_mul_invF21 (k + 1))
    rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        F21_coeff0, one_mul, coeff_one, if_pos rfl] at h0
    exact h0
  rw [T_sol, coeff_zero_eq_constantCoeff, map_mul, map_mul,
      constantCoeff_C, ← coeff_zero_eq_constantCoeff,
      F21_coeff0, hinv0]
  ring

private lemma T_sol_isCF2 : IsCF2 T_sol := by
  intro k
  refine ⟨T_sol_coeff0 k, ?_⟩
  have hcontig := F21_contiguous k
  have hmul := congrArg (· * invF21 (k + 2)) hcontig
  have hL : T_sol k * T_sol (k + 1) =
      C (((k : ℚ) + 2) * ((k : ℚ) + 3)) * F21 k * invF21 (k + 2) := by
    rw [T_sol, T_sol]
    have hc : (((k + 1 : ℕ) : ℚ) + 2) = (k : ℚ) + 3 := by push_cast; ring
    rw [hc]
    calc C ((k : ℚ) + 2) * F21 k * invF21 (k + 1) *
          (C ((k : ℚ) + 3) * F21 (k + 1) * invF21 (k + 2))
        = (C ((k : ℚ) + 2) * C ((k : ℚ) + 3)) * F21 k *
            (F21 (k + 1) * invF21 (k + 1)) * invF21 (k + 2) := by ring
      _ = C (((k : ℚ) + 2) * ((k : ℚ) + 3)) * F21 k * 1 * invF21 (k + 2) := by
            rw [← map_mul, F21_mul_invF21]
      _ = C (((k : ℚ) + 2) * ((k : ℚ) + 3)) * F21 k * invF21 (k + 2) := by ring
  rw [hL, hmul]
  have hR1 : C ((k : ℚ) + 3) * F21 (k + 1) * invF21 (k + 2) = T_sol (k + 1) := by
    rw [T_sol]
    have hc : (((k + 1 : ℕ) : ℚ) + 2) = (k : ℚ) + 3 := by push_cast; ring
    rw [hc]
  calc ((C ((k : ℚ) + 2) + C (2 * (2 * (k : ℚ) + 1)) * X) *
          (C ((k : ℚ) + 3) * F21 (k + 1)) -
        C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X * F21 (k + 2)) *
          invF21 (k + 2)
      = (C ((k : ℚ) + 2) + C (2 * (2 * (k : ℚ) + 1)) * X) *
          (C ((k : ℚ) + 3) * F21 (k + 1) * invF21 (k + 2)) -
        C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X *
          (F21 (k + 2) * invF21 (k + 2)) := by ring
    _ = (C ((k : ℚ) + 2) + C (2 * (2 * (k : ℚ) + 1)) * X) *
          T_sol (k + 1) -
        C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X := by
          rw [hR1, F21_mul_invF21, mul_one]

private lemma cf2_unique {T1 T2 : ℕ → PowerSeries ℚ}
    (h1 : IsCF2 T1) (h2 : IsCF2 T2) :
    ∀ n k, coeff n (T1 k) = coeff n (T2 k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro k
      cases n with
      | zero =>
          rw [(h1 k).1, (h2 k).1]
      | succ n =>
          have hdiff : ∀ T : ℕ → PowerSeries ℚ, IsCF2 T →
              (T k - C ((k : ℚ) + 2)) * T (k + 1) =
                X * (C (2 * (2 * (k : ℚ) + 1)) * T (k + 1) -
                  C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3))) := by
            intro T hT
            have h := (hT k).2
            calc (T k - C ((k : ℚ) + 2)) * T (k + 1)
                = T k * T (k + 1) - C ((k : ℚ) + 2) * T (k + 1) := by ring
              _ = (C ((k : ℚ) + 2) + C (2 * (2 * (k : ℚ) + 1)) * X) *
                    T (k + 1) -
                  C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X -
                  C ((k : ℚ) + 2) * T (k + 1) := by rw [h]
              _ = X * (C (2 * (2 * (k : ℚ) + 1)) * T (k + 1) -
                    C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3))) := by ring
          have hc1 := congrArg (coeff (n + 1)) (hdiff T1 h1)
          have hc2 := congrArg (coeff (n + 1)) (hdiff T2 h2)
          rw [coeff_succ_X_mul, map_sub, coeff_C_mul] at hc1 hc2
          have hrhs : 2 * (2 * (k : ℚ) + 1) * coeff n (T1 (k + 1)) -
                coeff n (C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3))) =
              2 * (2 * (k : ℚ) + 1) * coeff n (T2 (k + 1)) -
                coeff n (C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3))) := by
            rw [ih n (Nat.lt_succ_self n) (k + 1)]
          have hlhs : coeff (n + 1) ((T1 k - C ((k : ℚ) + 2)) * T1 (k + 1)) =
              coeff (n + 1) ((T2 k - C ((k : ℚ) + 2)) * T2 (k + 1)) := by
            rw [hc1, hc2, hrhs]
          have hsplit : ∀ T : ℕ → PowerSeries ℚ, IsCF2 T →
              coeff (n + 1) ((T k - C ((k : ℚ) + 2)) * T (k + 1)) =
                coeff (n + 1) (T k) * ((k : ℚ) + 3) +
                ∑ i ∈ Finset.range n,
                  coeff (i + 1) (T k) * coeff (n - i) (T (k + 1)) := by
            intro T hT
            rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun i j => coeff i (T k - C ((k : ℚ) + 2)) *
                    coeff j (T (k + 1))) (n + 1),
                Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self]
            have h0 : coeff 0 (T k - C ((k : ℚ) + 2)) = 0 := by
              rw [map_sub, (hT k).1, coeff_zero_C, sub_self]
            have hlast : coeff (n + 1) (T k - C ((k : ℚ) + 2)) *
                coeff 0 (T (k + 1)) = coeff (n + 1) (T k) * ((k : ℚ) + 3) := by
              rw [map_sub, coeff_C, if_neg (Nat.succ_ne_zero n), sub_zero, (hT (k + 1)).1]
              push_cast; ring
            rw [h0, zero_mul, add_zero, hlast, add_comm]
            congr 1
            apply Finset.sum_congr rfl; intro i _
            rw [map_sub, coeff_C, if_neg (Nat.succ_ne_zero i), sub_zero]
            have hsub : n + 1 - (i + 1) = n - i := by omega
            rw [hsub]
          rw [hsplit T1 h1, hsplit T2 h2] at hlhs
          have hsum_eq :
              ∑ i ∈ Finset.range n,
                coeff (i + 1) (T1 k) * coeff (n - i) (T1 (k + 1)) =
              ∑ i ∈ Finset.range n,
                coeff (i + 1) (T2 k) * coeff (n - i) (T2 (k + 1)) := by
            apply Finset.sum_congr rfl; intro i hi
            have hi' : i < n := Finset.mem_range.mp hi
            rw [ih (i + 1) (by omega) k, ih (n - i) (by omega) (k + 1)]
          rw [hsum_eq] at hlhs
          have hk3 : ((k : ℚ) + 3) ≠ 0 := by positivity
          exact mul_right_cancel₀ hk3 (add_right_cancel hlhs)

private lemma hcoeff_zero_eq_catalan (n : ℕ) :
    hcoeff 0 n = (catalan n : ℚ) := by
  induction n with
  | zero => simp [hcoeff, catalan_zero]
  | succ n ih =>
      simp only [hcoeff, ih]
      have hst : ((n : ℚ) + 2) * (catalan (n + 1) : ℚ) =
          2 * (2 * (n : ℚ) + 1) * (catalan n : ℚ) := by
        have h := step n
        exact_mod_cast h
      have hn2 : ((n : ℚ) + 2) ≠ 0 := by positivity
      have h1 : ((2 * 0 + 2 * n + 1 : ℕ) : ℚ) = 2 * (n : ℚ) + 1 := by push_cast; ring
      have h2 : ((0 + n + 2 : ℕ) : ℚ) = (n : ℚ) + 2 := by push_cast; ring
      rw [h1, h2]
      field_simp [hn2]
      linarith

private lemma F21_zero_quad :
    X * F21 0 ^ 2 - F21 0 + 1 = 0 := by
  have hrec : F21 0 = 1 + X * F21 0 ^ 2 := by
    apply PowerSeries.ext; intro n
    cases n with
    | zero =>
        rw [map_add, coeff_one, if_pos rfl, coeff_zero_X_mul, add_zero, F21_coeff0]
    | succ n =>
        rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
          coeff_succ_X_mul, sq, coeff_mul]
        simp only [F21, coeff_mk, hcoeff_zero_eq_catalan]
        rw [catalan_succ' n]
        push_cast
        rfl
  linear_combination -hrec

private lemma F21_one_eq_sq : F21 1 = F21 0 ^ 2 := by
  have hX : X * F21 1 = F21 0 - 1 := by
    apply PowerSeries.ext; intro n
    cases n with
    | zero =>
        rw [coeff_zero_X_mul, map_sub, F21_coeff0, coeff_one,
            if_pos rfl, sub_self]
    | succ n =>
        rw [coeff_succ_X_mul, map_sub, coeff_one,
            if_neg (Nat.succ_ne_zero n), sub_zero]
        simp only [F21, coeff_mk]
        have h := hcoeff_shift 0 n
        norm_num at h
        exact h.symm
  have hX2 : X * F21 0 ^ 2 = F21 0 - 1 := by
    have h := F21_zero_quad
    linear_combination h
  have heq : X * F21 1 = X * F21 0 ^ 2 := by rw [hX, hX2]
  apply PowerSeries.ext; intro n
  have hc := congrArg (coeff (n + 1)) heq
  rw [coeff_succ_X_mul, coeff_succ_X_mul] at hc
  exact hc

private lemma gfSeries_eq : gfSeries = C 5 * F21 0 := by
  apply PowerSeries.ext; intro n
  rw [gfSeries, coeff_mk, coeff_C_mul, F21, coeff_mk, hcoeff_zero_eq_catalan, coefficient n]
  push_cast; ring

lemma gfSeries_quad :
    X * gfSeries ^ 2 - C 5 * gfSeries + C 25 = 0 := by
  rw [gfSeries_eq]
  have hq := F21_zero_quad
  have h25 : (C (5 : ℚ)) ^ 2 = C 25 := by
    rw [← map_pow]; norm_num
  calc X * (C 5 * F21 0) ^ 2 - C 5 * (C 5 * F21 0) + C 25
      = (C (5 : ℚ)) ^ 2 * (X * F21 0 ^ 2 - F21 0 + 1) := by
          rw [← h25]; ring
    _ = 0 := by rw [hq, mul_zero]

lemma cf1_exists : ∃ T : ℕ → PowerSeries ℚ, IsCF1 T := by
  refine ⟨fun _ => F21 0, fun _ => ⟨?_, ?_⟩⟩
  · rw [F21_coeff0]; norm_num
  · have hq := F21_zero_quad
    linear_combination hq

lemma cf1_unique {T : ℕ → PowerSeries ℚ} (hT : IsCF1 T) :
    ∀ n k, coeff n (T k) = coeff n (F21 0) := by
  have hrec : ∀ k, T k = 1 + X * (T k * T (k + 1)) := by
    intro k
    have h := (hT k).2
    linear_combination -h
  have hFrec : F21 0 = 1 + X * (F21 0 * F21 0) := by
    have hq := F21_zero_quad
    linear_combination -hq
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro k
      cases n with
      | zero =>
          rw [hrec k, map_add, coeff_one, if_pos rfl, coeff_zero_X_mul, add_zero, F21_coeff0]
      | succ n =>
          rw [hrec k, hFrec, map_add, map_add, coeff_one, if_neg (Nat.succ_ne_zero n),
            zero_add, zero_add, coeff_succ_X_mul, coeff_succ_X_mul, coeff_mul, coeff_mul]
          apply Finset.sum_congr rfl
          intro p hp
          have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rw [ih p.1 (by omega) k, ih p.2 (by omega) (k + 1)]

lemma gfSeries_eq_cf1 {T : ℕ → PowerSeries ℚ} (hT : IsCF1 T) :
    gfSeries = C 5 * T 0 := by
  have hT0 : T 0 = F21 0 := PowerSeries.ext fun n => cf1_unique hT n 0
  rw [gfSeries_eq, hT0]

lemma cf2_exists : ∃ T : ℕ → PowerSeries ℚ, IsCF2 T :=
  ⟨T_sol, T_sol_isCF2⟩

lemma gfSeries_mul_cf2 {T : ℕ → PowerSeries ℚ} (hT : IsCF2 T) :
    gfSeries * T 0 = C 10 := by
  have hT0 : T 0 = T_sol 0 := PowerSeries.ext fun n => cf2_unique hT T_sol_isCF2 n 0
  rw [gfSeries_eq, hT0, T_sol]
  calc C 5 * F21 0 * (C (((0 : ℕ) : ℚ) + 2) * F21 0 * invF21 1)
      = (C (5 : ℚ) * C 2) * (F21 0 ^ 2 * invF21 1) := by
          simp only [Nat.cast_zero, zero_add]; ring
    _ = C 10 * (F21 1 * invF21 1) := by
          rw [← map_mul, F21_one_eq_sq]; norm_num
    _ = C 10 := by rw [F21_mul_invF21, mul_one]

end FormalPowerSeries

/-! ## Part 3: Analytic generating function and real continued fractions on `|x| < 1 / 4` -/

section RealAnalysis

private lemma catalan_pos (n : ℕ) : 0 < catalan n := by
  induction n with
  | zero => simp [catalan_zero]
  | succ n ih =>
      have h := step n
      have hpos : 0 < 2 * (2 * n + 1) * catalan n := by positivity
      have hmul : 0 < (n + 2) * catalan (n + 1) := h.symm ▸ hpos
      exact Nat.pos_of_mul_pos_left hmul

private lemma catalan_le_four_mul (n : ℕ) : catalan (n + 1) ≤ 4 * catalan n := by
  have h := step n
  have hle : (n + 2) * catalan (n + 1) ≤ (n + 2) * (4 * catalan n) := by
    rw [h]
    have hcoeff : 2 * (2 * n + 1) ≤ (n + 2) * 4 := by omega
    calc 2 * (2 * n + 1) * catalan n
        ≤ (n + 2) * 4 * catalan n := Nat.mul_le_mul_right _ hcoeff
      _ = (n + 2) * (4 * catalan n) := by ring
  exact Nat.le_of_mul_le_mul_left hle (by omega)

private lemma catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n := by
  induction n with
  | zero => simp [catalan_zero]
  | succ n ih =>
      calc catalan (n + 1) ≤ 4 * catalan n := catalan_le_four_mul n
        _ ≤ 4 * 4 ^ n := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (n + 1) := by ring

private lemma catalan_step_real (n : ℕ) :
    ((n : ℝ) + 2) * (catalan (n + 1) : ℝ) = 2 * (2 * (n : ℝ) + 1) * (catalan n : ℝ) := by
  have h := step n
  exact_mod_cast h

private lemma sum_catalan_quarter (N : ℕ) :
    ∑ n ∈ Finset.range N, (catalan n : ℝ) * (1 / 4 : ℝ) ^ n =
      2 - 2 * ((N : ℝ) + 1) * (catalan N : ℝ) * (1 / 4 : ℝ) ^ N := by
  induction N with
  | zero => simp [catalan_zero]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hst := catalan_step_real N
      have hpow : (1 / 4 : ℝ) ^ (N + 1) = (1 / 4 : ℝ) ^ N * (1 / 4 : ℝ) := pow_succ _ _
      rw [hpow]
      push_cast
      calc 2 - 2 * ((N : ℝ) + 1) * (catalan N : ℝ) * (1 / 4 : ℝ) ^ N +
              (catalan N : ℝ) * (1 / 4 : ℝ) ^ N
          = 2 - (1 / 2 : ℝ) * (2 * (2 * (N : ℝ) + 1) * (catalan N : ℝ)) *
              (1 / 4 : ℝ) ^ N := by ring
        _ = 2 - (1 / 2 : ℝ) * (((N : ℝ) + 2) * (catalan (N + 1) : ℝ)) *
              (1 / 4 : ℝ) ^ N := by rw [← hst]
        _ = 2 - 2 * ((N : ℝ) + 1 + 1) * (catalan (N + 1) : ℝ) *
              ((1 / 4 : ℝ) ^ N * (1 / 4 : ℝ)) := by ring

private lemma alt_sum_pos (f : ℕ → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hdec : ∀ i, f (i + 1) < f i)
    (n : ℕ) : 0 < ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * f i := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
      match n with
      | 0 =>
          simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul]
          linarith [hf0 1, hdec 0]
      | 1 =>
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          simp only [pow_zero, one_mul, pow_one, neg_mul]
          linarith [hdec 0]
      | n + 2 =>
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have hshift : ∀ i, (-1 : ℝ) ^ (i + 1 + 1) * f (i + 1 + 1) =
              (-1 : ℝ) ^ i * f (i + 2) := by
            intro i
            rw [show i + 1 + 1 = i + 2 by omega, pow_add,
              show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
          simp_rw [hshift]
          simp only [Nat.zero_add, pow_zero, one_mul, pow_one, neg_mul]
          have hrest := ih n (by omega) (fun i => f (i + 2))
            (fun i => hf0 (i + 2)) (fun i => hdec (i + 2))
          have hdiff : 0 < f 0 - f 1 := sub_pos.mpr (hdec 0)
          linarith

private noncomputable def C_val (x : ℝ) : ℝ :=
  if x = 0 then 1 else (1 - Real.sqrt (1 - 4 * x)) / (2 * x)

private lemma gfReal_eq_five_mul (x : ℝ) : gfReal x = 5 * C_val x := by
  unfold gfReal C_val
  split_ifs <;> ring

private lemma C_val_eq_div {x : ℝ} (hx : |x| < 1 / 4) :
    C_val x = 2 / (1 + Real.sqrt (1 - 4 * x)) := by
  have h14 : 0 < 1 - 4 * x := by linarith [(abs_lt.mp hx).2]
  have hs_pos : 0 < Real.sqrt (1 - 4 * x) := Real.sqrt_pos.mpr h14
  have hs_sq : Real.sqrt (1 - 4 * x) ^ 2 = 1 - 4 * x := Real.sq_sqrt h14.le
  unfold C_val
  split_ifs with h0
  · subst h0; norm_num
  · have hden1 : 2 * x ≠ 0 := mul_ne_zero (by norm_num) h0
    have hden2 : 1 + Real.sqrt (1 - 4 * x) ≠ 0 := by linarith
    rw [div_eq_div_iff hden1 hden2]
    nlinarith [hs_sq]

private lemma C_val_pos {x : ℝ} (hx : |x| < 1 / 4) : 0 < C_val x := by
  rw [C_val_eq_div hx]
  have h14 : 0 < 1 - 4 * x := by linarith [(abs_lt.mp hx).2]
  have hs_pos : 0 < Real.sqrt (1 - 4 * x) := Real.sqrt_pos.mpr h14
  positivity

private lemma summable_norm_catalan {x : ℝ} (hx : |x| < 1 / 4) :
    Summable fun n : ℕ => ‖(catalan n : ℝ) * x ^ n‖ := by
  have h4x : 4 * |x| < 1 := by linarith
  have hgeom : Summable fun n : ℕ => (4 * |x|) ^ n :=
    summable_geometric_of_lt_one (by positivity) h4x
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hgeom
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _), mul_pow]
  have hc : (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast catalan_le_four_pow n
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg (abs_nonneg x) n)

private lemma summable_catalan_succ {x : ℝ} (hx : |x| < 1 / 4) :
    Summable fun n : ℕ => (catalan (n + 1) : ℝ) * x ^ n := by
  have h4x : 4 * |x| < 1 := by linarith
  have hgeom : Summable fun n : ℕ => 4 * (4 * |x|) ^ n :=
    (summable_geometric_of_lt_one (by positivity) h4x).mul_left 4
  refine Summable.of_norm_bounded hgeom fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _), mul_pow]
  have hc1 : (catalan (n + 1) : ℝ) ≤ 4 * (catalan n : ℝ) := by
    exact_mod_cast catalan_le_four_mul n
  have hc2 : (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast catalan_le_four_pow n
  calc (catalan (n + 1) : ℝ) * |x| ^ n
      ≤ (4 * (4 : ℝ) ^ n) * |x| ^ n :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (abs_nonneg x) n)
    _ = 4 * ((4 : ℝ) ^ n * |x| ^ n) := by ring

private lemma tsum_catalan_sq {x : ℝ} (hx : |x| < 1 / 4) :
    (∑' n : ℕ, (catalan n : ℝ) * x ^ n) ^ 2 =
      ∑' n : ℕ, (catalan (n + 1) : ℝ) * x ^ n := by
  have hnorm := summable_norm_catalan hx
  rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm hnorm]
  congr 1
  ext n
  have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((catalan p.1 : ℝ) * x ^ p.1) * ((catalan p.2 : ℝ) * x ^ p.2) =
        ((catalan p.1 : ℝ) * (catalan p.2 : ℝ)) * x ^ n := by
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [show ((catalan p.1 : ℝ) * x ^ p.1) * ((catalan p.2 : ℝ) * x ^ p.2) =
        ((catalan p.1 : ℝ) * (catalan p.2 : ℝ)) * (x ^ p.1 * x ^ p.2) by ring,
      ← pow_add, hp']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, catalan_succ' n]
  push_cast
  rfl

private lemma hasSum_catalan {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ => (catalan n : ℝ) * x ^ n) (C_val x) := by
  have hnorm := summable_norm_catalan hx
  have hsum : Summable fun n : ℕ => (catalan n : ℝ) * x ^ n := hnorm.of_norm
  set S : ℝ := ∑' n : ℕ, (catalan n : ℝ) * x ^ n
  have hHas : HasSum (fun n : ℕ => (catalan n : ℝ) * x ^ n) S := hsum.hasSum
  suffices hSeq : S = C_val x by rwa [← hSeq]
  by_cases h0 : x = 0
  · subst h0
    have h0' : HasSum (fun n : ℕ => (catalan n : ℝ) * (0 : ℝ) ^ n) 1 := by
      have heq : (fun n : ℕ => (catalan n : ℝ) * (0 : ℝ) ^ n) =
          fun n : ℕ => if n = 0 then (1 : ℝ) else 0 := by
        ext n
        cases n with
        | zero => simp [catalan_zero]
        | succ n => simp
      rw [heq]
      exact hasSum_ite_eq 0 1
    rw [show S = ∑' n : ℕ, (catalan n : ℝ) * (0 : ℝ) ^ n from rfl, h0'.tsum_eq]
    simp [C_val]
  · have hquad : x * S ^ 2 - S + 1 = 0 := by
      have hsq := tsum_catalan_sq hx
      have hsplit := hsum.tsum_eq_zero_add
      have hmul : x * (∑' n : ℕ, (catalan (n + 1) : ℝ) * x ^ n) =
          ∑' n : ℕ, (catalan (n + 1) : ℝ) * x ^ (n + 1) := by
        rw [← tsum_mul_left]
        congr 1; ext n; rw [pow_succ]; ring
      have h0term : (catalan 0 : ℝ) * x ^ 0 = 1 := by simp [catalan_zero]
      have hS_eq : S = 1 + x * S ^ 2 := by
        calc S = (catalan 0 : ℝ) * x ^ 0 +
              ∑' n : ℕ, (catalan (n + 1) : ℝ) * x ^ (n + 1) := hsplit
          _ = 1 + x * (∑' n : ℕ, (catalan (n + 1) : ℝ) * x ^ n) := by rw [h0term, ← hmul]
          _ = 1 + x * S ^ 2 := by rw [← hsq]
      linarith
    have hsq_eq : (1 - 2 * x * S) ^ 2 = 1 - 4 * x := by
      linear_combination 4 * x * hquad
    have hnonneg : 0 ≤ 1 - 2 * x * S := by
      rcases le_or_gt 0 x with hx0 | hx0
      · have hS_le : S ≤ 2 := by
          apply le_of_tendsto hHas.tendsto_sum_nat
          filter_upwards with N
          have hle : ∑ n ∈ Finset.range N, (catalan n : ℝ) * x ^ n ≤
              ∑ n ∈ Finset.range N, (catalan n : ℝ) * (1 / 4 : ℝ) ^ n := by
            apply Finset.sum_le_sum
            intro n _
            have hx4 : x ≤ 1 / 4 := by linarith [(abs_lt.mp hx).2]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx4 n) (Nat.cast_nonneg _)
          have hlt := sum_catalan_quarter N
          have hpos : 0 ≤ 2 * ((N : ℝ) + 1) * (catalan N : ℝ) * (1 / 4 : ℝ) ^ N := by positivity
          linarith
        have hx4 : x < 1 / 4 := (abs_lt.mp hx).2
        nlinarith
      · have hS_nonneg : 0 ≤ S := by
          have htend := (hHas.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
          apply ge_of_tendsto htend
          filter_upwards with N
          have heq : ∑ i ∈ Finset.range (N + 1), (catalan i : ℝ) * x ^ i =
              ∑ i ∈ Finset.range (N + 1), (-1 : ℝ) ^ i * ((catalan i : ℝ) * |x| ^ i) := by
            apply Finset.sum_congr rfl
            intro i _
            have hxabs : x = -|x| := by rw [abs_of_neg hx0]; ring
            conv_lhs => rw [hxabs]
            rw [show -|x| = (-1 : ℝ) * |x| by ring, mul_pow]
            ring
          dsimp only [Function.comp_apply]
          rw [heq]
          have hpos := alt_sum_pos (fun i => (catalan i : ℝ) * |x| ^ i)
            (fun i => by positivity)
            (fun i => by
              rw [pow_succ]
              have hc : (catalan (i + 1) : ℝ) ≤ 4 * (catalan i : ℝ) := by
                exact_mod_cast catalan_le_four_mul i
              have hcpos : (0 : ℝ) < (catalan i : ℝ) := Nat.cast_pos.mpr (catalan_pos i)
              have hax : 0 < |x| := abs_pos.mpr h0
              have hpowpos : 0 < |x| ^ i := pow_pos hax i
              have h4x : 4 * |x| < 1 := by linarith
              calc (catalan (i + 1) : ℝ) * (|x| ^ i * |x|)
                  ≤ (4 * (catalan i : ℝ)) * (|x| ^ i * |x|) :=
                    mul_le_mul_of_nonneg_right hc (by positivity)
                _ = (4 * |x|) * ((catalan i : ℝ) * |x| ^ i) := by ring
                _ < 1 * ((catalan i : ℝ) * |x| ^ i) :=
                    mul_lt_mul_of_pos_right h4x (mul_pos hcpos hpowpos)
                _ = (catalan i : ℝ) * |x| ^ i := one_mul _)
            N
          exact hpos.le
        nlinarith
    have hsqrt : 1 - 2 * x * S = Real.sqrt (1 - 4 * x) := by
      rw [← hsq_eq, Real.sqrt_sq hnonneg]
    unfold C_val
    rw [if_neg h0]
    have h2x : 2 * x ≠ 0 := mul_ne_zero (by norm_num) h0
    field_simp [h2x]
    linarith

private lemma hasSum_catalan_succ {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ => (catalan (n + 1) : ℝ) * x ^ n) (C_val x ^ 2) := by
  have hsum := summable_catalan_succ hx
  have htsum : (∑' n : ℕ, (catalan (n + 1) : ℝ) * x ^ n) = C_val x ^ 2 := by
    rw [← tsum_catalan_sq hx, (hasSum_catalan hx).tsum_eq]
  rw [← htsum]
  exact hsum.hasSum

lemma hasSum_a {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ => (a (n + 3) : ℝ) * x ^ n) (gfReal x) := by
  rw [gfReal_eq_five_mul]
  have hf : (fun n : ℕ => (a (n + 3) : ℝ) * x ^ n) =
      fun n : ℕ => 5 * ((catalan n : ℝ) * x ^ n) := by
    ext n
    rw [coefficient n]
    push_cast; ring
  rw [hf]
  exact (hasSum_catalan hx).mul_left 5

/-! ### First continued fraction over `ℝ` -/

private lemma cf1Conv_zero (N : ℕ) : cf1Conv 0 N = 1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
      simp [cf1Conv, ih]

private lemma cf1Conv_formula {x : ℝ} (hx : |x| < 1 / 4) :
    let s := Real.sqrt (1 - 4 * x)
    let ρ := (1 - s) / (1 + s)
    ∀ N : ℕ, cf1Conv x N = (1 + ρ) * (1 - ρ ^ (N + 1)) / (1 - ρ ^ (N + 2)) := by
  intro s ρ
  have h14 : 0 < 1 - 4 * x := by linarith [(abs_lt.mp hx).2]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h14
  have hs_sq : s ^ 2 = 1 - 4 * x := Real.sq_sqrt h14.le
  have h1s : 1 + s ≠ 0 := by linarith
  have hρ_abs : |ρ| < 1 := by
    rw [show ρ = (1 - s) / (1 + s) from rfl, abs_div, abs_of_pos (by linarith : 0 < 1 + s),
      div_lt_one (by linarith : 0 < 1 + s), abs_lt]
    constructor <;> linarith
  have hpow_pos : ∀ m : ℕ, 0 < 1 - ρ ^ (m + 1) := by
    intro m
    have hlt : |ρ ^ (m + 1)| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg ρ) hρ_abs (Nat.succ_ne_zero m)
    linarith [(abs_lt.mp hlt).2]
  have h1ρ : 1 + ρ = 2 / (1 + s) := by
    dsimp only [ρ]
    field_simp [h1s]
    ring
  have h1ρ_pos : 0 < 1 + ρ := by
    rw [h1ρ]; positivity
  have hx_eq : x = ρ / (1 + ρ) ^ 2 := by
    rw [h1ρ]
    dsimp only [ρ]
    field_simp [h1s]
    nlinarith [hs_sq]
  intro N
  induction N with
  | zero =>
      simp only [cf1Conv]
      have hden : 1 - ρ ^ 2 ≠ 0 := (hpow_pos 1).ne'
      field_simp [hden]
      ring
  | succ N ih =>
      simp only [cf1Conv, ih]
      have h1 : 1 - ρ ^ (N + 1) ≠ 0 := (hpow_pos N).ne'
      have h2 : 1 - ρ ^ (N + 2) ≠ 0 := (hpow_pos (N + 1)).ne'
      have h3 : 1 - ρ ^ (N + 3) ≠ 0 := (hpow_pos (N + 2)).ne'
      have h1ρ_ne : 1 + ρ ≠ 0 := h1ρ_pos.ne'
      have hu_ne : (1 + ρ) * (1 - ρ ^ (N + 1)) / (1 - ρ ^ (N + 2)) ≠ 0 := by
        positivity
      have hdenom :
          x - 1 / ((1 + ρ) * (1 - ρ ^ (N + 1)) / (1 - ρ ^ (N + 2))) =
            -(1 - ρ ^ (N + 3)) / ((1 + ρ) ^ 2 * (1 - ρ ^ (N + 1))) := by
        rw [hx_eq]
        have hp1 : ρ ^ (N + 2) = ρ * ρ ^ (N + 1) := by rw [pow_succ']
        have hp2 : ρ ^ (N + 3) = ρ * ρ ^ (N + 2) := by rw [pow_succ']
        field_simp [h1ρ_ne, h1, h2]
        linear_combination (1 + ρ) * (ρ * hp1 - hp2)
      rw [hdenom, hx_eq]
      have hp1 : ρ ^ (N + 2) = ρ * ρ ^ (N + 1) := by rw [pow_succ']
      have hp2 : ρ ^ (N + 3) = ρ * ρ ^ (N + 2) := by rw [pow_succ']
      field_simp [h1ρ_ne, h1, h3]
      linear_combination -(ρ ^ 2 * hp1 - ρ * hp2)

lemma cf1_part {x : ℝ} (hx : |x| < 1 / 4) :
    (∀ N : ℕ, cf1Conv x N ≠ 0 ∧ x - 1 / cf1Conv x N ≠ 0) ∧
    Filter.Tendsto (fun N => 5 * cf1Conv x N) Filter.atTop (nhds (gfReal x)) := by
  by_cases h0 : x = 0
  · subst h0
    refine ⟨fun N => ?_, ?_⟩
    · rw [cf1Conv_zero]
      norm_num
    · have heq : (fun N => 5 * cf1Conv 0 N) = fun _ => (5 : ℝ) := by
        ext N; rw [cf1Conv_zero]; ring
      rw [heq]
      simp only [gfReal, ↓reduceIte]
      exact tendsto_const_nhds
  · set s := Real.sqrt (1 - 4 * x)
    set ρ := (1 - s) / (1 + s)
    have h14 : 0 < 1 - 4 * x := by linarith [(abs_lt.mp hx).2]
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h14
    have hs_sq : s ^ 2 = 1 - 4 * x := Real.sq_sqrt h14.le
    have h1s : 1 + s ≠ 0 := by linarith
    have hρ_abs : |ρ| < 1 := by
      rw [show ρ = (1 - s) / (1 + s) from rfl, abs_div, abs_of_pos (by linarith : 0 < 1 + s),
        div_lt_one (by linarith : 0 < 1 + s), abs_lt]
      constructor <;> linarith
    have hpow_pos : ∀ m : ℕ, 0 < 1 - ρ ^ (m + 1) := by
      intro m
      have hlt : |ρ ^ (m + 1)| < 1 := by
        rw [abs_pow]
        exact pow_lt_one₀ (abs_nonneg ρ) hρ_abs (Nat.succ_ne_zero m)
      linarith [(abs_lt.mp hlt).2]
    have h1ρ : 1 + ρ = 2 / (1 + s) := by
      dsimp only [ρ]
      field_simp [h1s]
      ring
    have h1ρ_pos : 0 < 1 + ρ := by rw [h1ρ]; positivity
    have hx_eq : x = ρ / (1 + ρ) ^ 2 := by
      rw [h1ρ]; dsimp only [ρ]; field_simp [h1s]; nlinarith [hs_sq]
    have hform := cf1Conv_formula hx
    constructor
    · intro N
      have hN : cf1Conv x N = (1 + ρ) * (1 - ρ ^ (N + 1)) / (1 - ρ ^ (N + 2)) := hform N
      have h1 : 0 < 1 - ρ ^ (N + 1) := hpow_pos N
      have h2 : 0 < 1 - ρ ^ (N + 2) := hpow_pos (N + 1)
      have h3 : 0 < 1 - ρ ^ (N + 3) := hpow_pos (N + 2)
      refine ⟨?_, ?_⟩
      · rw [hN]; positivity
      · rw [hN, hx_eq]
        have hden_eq :
            ρ / (1 + ρ) ^ 2 - 1 / ((1 + ρ) * (1 - ρ ^ (N + 1)) / (1 - ρ ^ (N + 2))) =
              -(1 - ρ ^ (N + 3)) / ((1 + ρ) ^ 2 * (1 - ρ ^ (N + 1))) := by
          have hp1 : ρ ^ (N + 2) = ρ * ρ ^ (N + 1) := by rw [pow_succ']
          have hp2 : ρ ^ (N + 3) = ρ * ρ ^ (N + 2) := by rw [pow_succ']
          field_simp [h1ρ_pos.ne', h1.ne', h2.ne']
          linear_combination (1 + ρ) * (ρ * hp1 - hp2)
        rw [hden_eq]
        have hneg : -(1 - ρ ^ (N + 3)) / ((1 + ρ) ^ 2 * (1 - ρ ^ (N + 1))) < 0 :=
          div_neg_of_neg_of_pos (by linarith) (by positivity)
        exact hneg.ne
    · have hgf : gfReal x = 5 * (1 + ρ) := by
        rw [gfReal_eq_five_mul, C_val_eq_div hx, h1ρ]
      rw [hgf]
      have hpow0 : Filter.Tendsto (fun N : ℕ => ρ ^ N) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ_abs
      have hnum : Filter.Tendsto (fun N : ℕ => 5 * ((1 + ρ) * (1 - ρ ^ (N + 1))))
          Filter.atTop (nhds (5 * ((1 + ρ) * (1 - 0)))) :=
        ((tendsto_const_nhds.sub (hpow0.comp (Filter.tendsto_add_atTop_nat 1))).const_mul
          (1 + ρ)).const_mul 5
      have hden : Filter.Tendsto (fun N : ℕ => 1 - ρ ^ (N + 2))
          Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (hpow0.comp (Filter.tendsto_add_atTop_nat 2))
      have hdiv := hnum.div hden (by norm_num)
      have heq : (fun N : ℕ => 5 * cf1Conv x N) =
          fun N : ℕ => 5 * ((1 + ρ) * (1 - ρ ^ (N + 1))) / (1 - ρ ^ (N + 2)) := by
        ext N
        rw [hform N]; ring
      rw [heq]
      have hlim : 5 * ((1 + ρ) * (1 - 0)) / (1 - 0) = 5 * (1 + ρ) := by ring
      rwa [hlim] at hdiv

/-! ### Second continued fraction over `ℝ` -/

private noncomputable def cf2Q (x : ℝ) (k L : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, (catalan (k + i) : ℝ) / (catalan k : ℝ) * x ^ i

private lemma cf2Q_one (x : ℝ) (k : ℕ) : cf2Q x k 1 = 1 := by
  simp only [cf2Q, Finset.sum_range_one, add_zero, pow_zero, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr (catalan_pos k).ne')

private lemma cf2Q_succ (x : ℝ) (k L : ℕ) :
    cf2Q x k (L + 1) =
      1 + (2 * (2 * (k : ℝ) + 1) / ((k : ℝ) + 2)) * x * cf2Q x (k + 1) L := by
  unfold cf2Q
  rw [Finset.sum_range_succ']
  simp only [add_zero, pow_zero, mul_one]
  have hck : (catalan k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos k).ne'
  have hck1 : (catalan (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos (k + 1)).ne'
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  rw [div_self hck, add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hst := catalan_step_real k
  have hratio : (catalan (k + 1) : ℝ) / (catalan k : ℝ) =
      2 * (2 * (k : ℝ) + 1) / ((k : ℝ) + 2) := by
    rw [div_eq_div_iff hck hk2]; linarith
  rw [← hratio, show k + (i + 1) = k + 1 + i by omega, pow_succ']
  field_simp [hck, hck1]

private lemma cf2Q_pos {x : ℝ} (hx : |x| < 1 / 4) (k L : ℕ) :
    0 < cf2Q x k (L + 1) := by
  rcases le_or_gt 0 x with hx0 | hx0
  · unfold cf2Q
    rw [Finset.sum_range_succ']
    simp only [add_zero, pow_zero, mul_one]
    have hck : (catalan k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos k).ne'
    rw [div_self hck]
    have hnonneg : 0 ≤ ∑ i ∈ Finset.range L,
        (catalan (k + (i + 1)) : ℝ) / (catalan k : ℝ) * x ^ (i + 1) := by
      apply Finset.sum_nonneg
      intro i _
      positivity
    linarith
  · have h0 : x ≠ 0 := hx0.ne
    have heq : cf2Q x k (L + 1) =
        ∑ i ∈ Finset.range (L + 1),
          (-1 : ℝ) ^ i * ((catalan (k + i) : ℝ) / (catalan k : ℝ) * |x| ^ i) := by
      unfold cf2Q
      apply Finset.sum_congr rfl
      intro i _
      have hxabs : x = (-1 : ℝ) * |x| := by rw [abs_of_neg hx0]; ring
      conv_lhs => rw [hxabs]
      rw [mul_pow]; ring
    rw [heq]
    apply alt_sum_pos
    · intro i; positivity
    · intro i
      rw [pow_succ, show k + (i + 1) = (k + i) + 1 by omega]
      have hc : (catalan (k + i + 1) : ℝ) ≤ 4 * (catalan (k + i) : ℝ) := by
        exact_mod_cast catalan_le_four_mul (k + i)
      have hck : (0 : ℝ) < (catalan k : ℝ) := Nat.cast_pos.mpr (catalan_pos k)
      have hcki : (0 : ℝ) < (catalan (k + i) : ℝ) := Nat.cast_pos.mpr (catalan_pos (k + i))
      have hax : 0 < |x| := abs_pos.mpr h0
      have hpowpos : 0 < |x| ^ i := pow_pos hax i
      have h4x : 4 * |x| < 1 := by linarith
      have htermpos : 0 < (catalan (k + i) : ℝ) / (catalan k : ℝ) * |x| ^ i := by positivity
      calc (catalan (k + i + 1) : ℝ) / (catalan k : ℝ) * (|x| ^ i * |x|)
          ≤ (4 * (catalan (k + i) : ℝ)) / (catalan k : ℝ) * (|x| ^ i * |x|) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hck.le) (by positivity)
        _ = (4 * |x|) * ((catalan (k + i) : ℝ) / (catalan k : ℝ) * |x| ^ i) := by ring
        _ < 1 * ((catalan (k + i) : ℝ) / (catalan k : ℝ) * |x| ^ i) :=
            mul_lt_mul_of_pos_right h4x htermpos
        _ = (catalan (k + i) : ℝ) / (catalan k : ℝ) * |x| ^ i := one_mul _

private lemma cf2Tail_eq {x : ℝ} (hx : |x| < 1 / 4) (m k : ℕ) :
    cf2Tail x m k = ((k : ℝ) + 2) * cf2Q x k (m + 2) / cf2Q x (k + 1) (m + 1) := by
  induction m generalizing k with
  | zero =>
      simp only [cf2Tail]
      rw [cf2Q_one, div_one, cf2Q_succ, cf2Q_one, mul_one]
      have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hk2]
      ring
  | succ m ih =>
      simp only [cf2Tail, ih (k + 1)]
      have hq1 : cf2Q x (k + 1) (m + 2) ≠ 0 := (cf2Q_pos hx (k + 1) (m + 1)).ne'
      have hq2 : cf2Q x (k + 2) (m + 1) ≠ 0 := (cf2Q_pos hx (k + 2) m).ne'
      have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      have hk3 : ((k : ℝ) + 3) ≠ 0 := by positivity
      have hr1 := cf2Q_succ x k (m + 2)
      have hr2 := cf2Q_succ x (k + 1) (m + 1)
      have hcast1 : (((k + 1 : ℕ) : ℝ) + 2) = (k : ℝ) + 3 := by push_cast; ring
      have hcast2 : 2 * (((k + 1 : ℕ) : ℝ)) + 1 = 2 * (k : ℝ) + 3 := by push_cast; ring
      rw [hcast1, hcast2] at hr2
      rw [hcast1]
      rw [hr1]
      have hr2' : ((k : ℝ) + 3) * cf2Q x (k + 1) (m + 2) =
          ((k : ℝ) + 3) + 2 * (2 * (k : ℝ) + 3) * x * cf2Q x (k + 2) (m + 1) := by
        rw [hr2]; field_simp [hk3]
      field_simp [hk2, hk3, hq1, hq2]
      linear_combination ((k : ℝ) + 2) * hr2'

lemma cf2_part {x : ℝ} (hx : |x| < 1 / 4) :
    (∀ m k : ℕ, cf2Tail x m k ≠ 0) ∧
    Filter.Tendsto (fun N => 10 / cf2Tail x N 0) Filter.atTop (nhds (gfReal x)) := by
  constructor
  · intro m k
    rw [cf2Tail_eq hx m k]
    have h1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h2 : 0 < cf2Q x k (m + 2) := cf2Q_pos hx k (m + 1)
    have h3 : 0 < cf2Q x (k + 1) (m + 1) := cf2Q_pos hx (k + 1) m
    positivity
  · have heq : (fun N : ℕ => 10 / cf2Tail x N 0) =
        fun N : ℕ => (5 * cf2Q x 1 (N + 1)) / cf2Q x 0 (N + 2) := by
      ext N
      rw [cf2Tail_eq hx N 0]
      have hq0 : cf2Q x 0 (N + 2) ≠ 0 := (cf2Q_pos hx 0 (N + 1)).ne'
      have hq1 : cf2Q x 1 (N + 1) ≠ 0 := (cf2Q_pos hx 1 N).ne'
      push_cast
      field_simp [hq0, hq1]
      ring
    rw [heq]
    have hq0_eq : ∀ N : ℕ,
        cf2Q x 0 (N + 2) = ∑ i ∈ Finset.range (N + 2), (catalan i : ℝ) * x ^ i := by
      intro N
      unfold cf2Q
      apply Finset.sum_congr rfl
      intro i _
      simp [catalan_zero]
    have hq1_eq : ∀ N : ℕ,
        cf2Q x 1 (N + 1) = ∑ i ∈ Finset.range (N + 1), (catalan (i + 1) : ℝ) * x ^ i := by
      intro N
      unfold cf2Q
      apply Finset.sum_congr rfl
      intro i _
      simp [catalan_one, add_comm]
    have hden : Filter.Tendsto (fun N : ℕ => cf2Q x 0 (N + 2))
        Filter.atTop (nhds (C_val x)) := by
      simp_rw [hq0_eq]
      exact (hasSum_catalan hx).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 2)
    have hnum : Filter.Tendsto (fun N : ℕ => 5 * cf2Q x 1 (N + 1))
        Filter.atTop (nhds (5 * C_val x ^ 2)) := by
      simp_rw [hq1_eq]
      exact ((hasSum_catalan_succ hx).tendsto_sum_nat.comp
        (Filter.tendsto_add_atTop_nat 1)).const_mul 5
    have hdiv := hnum.div hden (C_val_pos hx).ne'
    have htarget : 5 * C_val x ^ 2 / C_val x = gfReal x := by
      rw [gfReal_eq_five_mul]
      have hC := (C_val_pos hx).ne'
      field_simp [hC]
    rwa [htarget] at hdiv

end RealAnalysis

end OMA.P_oeis_a212344_c3

theorem OMA.solution : type_of% @OMA.S_oeis_a212344_c3.main := by
  refine ⟨OMA.P_oeis_a212344_c3.coefficient,
    OMA.P_oeis_a212344_c3.recurrence,
    OMA.P_oeis_a212344_c3.gfSeries_quad,
    ⟨OMA.P_oeis_a212344_c3.cf1_exists, fun _ h => OMA.P_oeis_a212344_c3.gfSeries_eq_cf1 h⟩,
    ⟨OMA.P_oeis_a212344_c3.cf2_exists, fun _ h => OMA.P_oeis_a212344_c3.gfSeries_mul_cf2 h⟩,
    fun x hx => ?_⟩
  obtain ⟨hcf1_ne, hcf1_lim⟩ := OMA.P_oeis_a212344_c3.cf1_part hx
  obtain ⟨hcf2_ne, hcf2_lim⟩ := OMA.P_oeis_a212344_c3.cf2_part hx
  exact ⟨OMA.P_oeis_a212344_c3.hasSum_a hx, hcf1_ne, hcf1_lim, hcf2_ne, hcf2_lim⟩
