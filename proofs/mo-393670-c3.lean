import OMAStatements.S_mo_393670_c3

/-!
Proof of OMA.S_mo_393670_c3.main

The canonical word lemmas (`pack_inj`, `word_inj`, `length_code`, `invariant`,
`extract`, `zero_code`, `finish`, `split_code`, `same_word`, `realize`,
`selected`, `same_size`) are adapted from `mo-393670-c2`.

The remainder of the proof establishes:
1. Finiteness of general planar and spherical classes for each `(n, m)`, and
   of reduced planar and spherical classes for each `n`.
2. Planar counting recurrences (both general and reduced) by finite double
   counting on top-level multiset multiplicities.
3. A unified centroid theorem for spherical equivalence classes (using a
   well-founded descent to the canonical centroid or bicentroid) that yields
   both the general spherical formula and the reduced spherical formula.
-/

namespace OMA.P_mo_393670_c3

open OMA.S_mo_393670_c3 OMA.S_mo_393670_c3.Diagram

/-! Part 1: Canonical word lemmas (adapted from mo-393670-c2) -/

lemma pack_inj : Function.Injective pack := fun xs => by
  induction xs with
  | nil => rintro (_ | _) h <;> simp_all [pack]
  | cons x xs ih =>
    rintro (_ | ⟨y, ys⟩) h <;> simp [pack] at h
    obtain ⟨rfl, ht⟩ := List.append_inj h.2 h.1
    rw [ih ht]

lemma word_inj : Function.Injective word := fun x y h => by
  simpa using congrArg Multiset.ofList (pack_inj h)

lemma length_code (a : Diagram) : (word (code a)).length = size a := by
  have aux (k : Region) : (word k).length = (k.map (·.length + 1)).sum := by
    conv_rhs => rw [← k.sort_eq (· ≤ ·)]
    exact List.length_flatMap ..
  induction a <;> simp_all [code, circle, size]
  omega

lemma invariant {a b : Diagram} (h : Plane a b) :
    code a = code b ∧ ∀ k, below a k = below b k := by
  induction h <;>
    simp_all [code, below, add_comm, add_left_comm, add_assoc, Finset.union_comm,
      Finset.union_left_comm]

lemma extract (b : Diagram) (w : List ℕ) (h : w ∈ code b) :
    ∃ x r, Plane b (join x r) ∧ code x = {w} ∧ (x = dot ∨ ∃ y, x = ring y) := by
  induction b with
  | empty => simp [code] at h
  | join a b ha hb =>
    rcases Multiset.mem_add.mp h with h | h
    · obtain ⟨x, r, hr, hw⟩ := ha h
      exact ⟨x, _, (Plane.add hr (.refl b)).trans (.assoc ..), hw⟩
    · obtain ⟨x, r, hr, hw⟩ := hb h
      exact ⟨x, _, (Plane.comm a b).trans ((Plane.add hr (.refl a)).trans (.assoc ..)), hw⟩
  | _ => exact ⟨_, _, (Plane.unit _).symm, by simp_all [code, circle], by simp⟩

lemma zero_code (z : Diagram) (h : code z = 0) : Plane z empty := by
  induction z with
  | empty => exact .refl _
  | join u v hu hv =>
    simp [code] at h
    exact (Plane.add (hu h.1) (hv h.2)).trans (.unit _)
  | _ => simp [code, circle] at h

lemma finish {a y : Diagram} : (∃ r, Plane y (join a r) ∧ code r = 0) → Plane y a
  | ⟨r, hr, e⟩ => hr.trans ((Plane.add (.refl a) (zero_code r e)).trans (.unit _))

lemma split_code (a b : Diagram) (k : Region) (h : code b = code a + k) :
    ∃ r, Plane b (join a r) ∧ code r = k := by
  induction a generalizing b k with
  | empty => exact ⟨b, (Plane.unit b).symm.trans (.comm ..), by simpa [code] using h⟩
  | dot =>
    obtain ⟨x, r, hr, hw, rfl | ⟨y, rfl⟩⟩ := extract b [] (by simp [h, code])
    · exact ⟨r, hr, add_left_cancel ((invariant hr).1.symm.trans h)⟩
    · simp [code, circle] at hw
  | ring a ih =>
    obtain ⟨x, r, hr, hw, rfl | ⟨y, rfl⟩⟩ :=
      extract b (0 :: word (code a)) (by simp [h, code, circle])
    · simp [code] at hw
    have e : code y = code a := word_inj (by simpa [code, circle] using hw)
    have hp := hr.trans (Plane.add (.wrap (finish (ih y 0 (by simpa using e)))) (.refl r))
    exact ⟨r, hp, add_left_cancel ((invariant hp).1.symm.trans h)⟩
  | join a c ha hc =>
    rw [code, add_assoc] at h
    obtain ⟨u, hu, eu⟩ := ha b _ h
    obtain ⟨r, hr, er⟩ := hc u _ eu
    exact ⟨r, hu.trans ((Plane.add (.refl a) hr).trans (Plane.assoc ..).symm), er⟩

lemma same_word {s a b} (h : Same s a b) : canonicalWord s a = canonicalWord s b := by
  induction h with
  | flat e => simp only [canonicalWord, (invariant e).1, (invariant e).2]
  | infinity a b e =>
    simp only [canonicalWord, e, if_true]
    congr 1
    ext
    simp [below, code, add_comm (circle _)]
    tauto
  | _ => simp_all

lemma realize (a k c : Diagram) (w : List ℕ) (hc : Same true c (join a k))
    (h : w ∈ below a (code k)) : ∃ b, Same true c b ∧ word (code b) = w := by
  induction a generalizing k with
  | empty | dot => simp [below] at h
  | ring a ih =>
    have flip := hc.trans ((Same.infinity a k rfl).trans (.flat (.comm ..)))
    rcases Finset.mem_insert.mp h with he | he
    · exact ⟨_, flip, he.symm⟩
    · exact ih (ring k) flip he
  | join a d ha hd =>
    rcases Finset.mem_union.mp h with he | he
    · exact ha (join d k) (hc.trans (.flat (.assoc ..))) he
    · exact hd (join a k)
        (hc.trans (.flat ((Plane.add (.comm a d) (.refl k)).trans (.assoc ..)))) he

lemma selected (s : Bool) (a : Diagram) :
    ∃ b, Same s a b ∧ word (code b) = canonicalWord s a := by
  cases s
  · exact ⟨a, .flat (.refl _), rfl⟩
  · rcases Finset.mem_insert.mp (Finset.min'_mem _
      (Finset.insert_nonempty (word (code a)) (below a 0))) with e | e
    · exact ⟨a, .flat (.refl _), e.symm⟩
    · exact realize a empty a _ (.flat (Plane.unit a).symm) e

lemma same_size {s a b} (h : Same s a b) : size a = size b := by
  induction h with
  | flat e => rw [← length_code, ← length_code, (invariant e).1]
  | infinity => simp [size]; omega
  | _ => omega

lemma part_canonical : ∀ (sphere : Bool) (a b : Diagram),
    (canonicalWord sphere a).length = size a ∧
    (canonicalWord sphere a = canonicalWord sphere b ↔ Same sphere a b) := by
  intro s a b
  obtain ⟨x, hx, ex⟩ := selected s a
  refine ⟨by rw [← ex, length_code, same_size hx], fun he => ?_, same_word⟩
  obtain ⟨y, hy, ey⟩ := selected s b
  have h := word_inj (ex.trans (he.trans ey.symm))
  exact hx.trans ((Same.flat (finish (split_code y x 0 (by simpa using h)))).trans hy.symm)

/-! Part 2: Basic invariants and quotient helpers -/

lemma plane_iff_code {a b : Diagram} : Plane a b ↔ code a = code b := by
  refine ⟨fun h => (invariant h).1, fun h => ?_⟩
  exact finish (split_code b a 0 (by simpa using h))

lemma same_false_iff_plane {a b : Diagram} : Same false a b ↔ Plane a b := by
  refine ⟨fun h => ?_, Same.flat⟩
  induction h with
  | flat h => exact h
  | infinity _ _ e => cases e
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma plane_dots {a b : Diagram} (h : Plane a b) : dots a = dots b := by
  induction h <;> simp_all [dots] <;> omega

lemma plane_rings {a b : Diagram} (h : Plane a b) : rings a = rings b := by
  induction h <;> simp_all [rings] <;> omega

lemma same_dots {s a b} (h : Same s a b) : dots a = dots b := by
  induction h with
  | flat e => exact plane_dots e
  | infinity => simp [dots]; omega
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma same_rings {s a b} (h : Same s a b) : rings a = rings b := by
  induction h with
  | flat e => exact plane_rings e
  | infinity => simp [rings]; omega
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma size_eq (a : Diagram) : size a = dots a + 2 * rings a := by
  induction a <;> simp_all [size, dots, rings] <;> omega

lemma plane_reduced {a b : Diagram} (h : Plane a b) : PlanarReduced a ↔ PlanarReduced b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | unit => simp [PlanarReduced]
  | comm => simp [PlanarReduced, and_comm]
  | assoc => simp [PlanarReduced, and_assoc]
  | add _ _ ih1 ih2 => simp [PlanarReduced, ih1, ih2]
  | wrap h ih =>
    simp only [PlanarReduced]
    refine ⟨fun ⟨hr, hne, hnr⟩ => ⟨ih.mp hr, fun he => hne (h.trans he),
        fun ⟨c, hc⟩ => hnr ⟨c, h.trans hc⟩⟩,
      fun ⟨hr, hne, hnr⟩ => ⟨ih.mpr hr, fun he => hne (h.symm.trans he),
        fun ⟨c, hc⟩ => hnr ⟨c, h.symm.trans hc⟩⟩⟩

lemma sphericalReduced_same {a b : Diagram} (h : Same true a b) :
    SphericalReduced a ↔ SphericalReduced b := by
  refine ⟨fun ha c hc => ha c (h.trans hc), fun hb c hc => hb c (h.symm.trans hc)⟩

lemma sphericalReduced_imp_planar {a : Diagram} (h : SphericalReduced a) : PlanarReduced a :=
  h a (.flat (.refl a))

lemma exists_plane_ring_iff (a : Diagram) :
    (∃ b, Plane a (ring b)) ↔ (code a).card = 1 ∧ code a ≠ {[]} := by
  constructor
  · rintro ⟨b, hb⟩
    have hc := (invariant hb).1
    rw [hc]
    simp [code, circle]
  · rintro ⟨hcard, hne⟩
    obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp hcard
    obtain ⟨x, r, hr, hx, rfl | ⟨y, rfl⟩⟩ := extract a w (by simp [hw])
    · have h0 : code r = 0 := by
        have := (invariant hr).1
        rw [hw, code, hx] at this
        simpa using add_left_cancel (a := {w}) (by simpa using this.symm)
      have hax : Plane a dot := finish ⟨r, hr, h0⟩
      exact absurd ((invariant hax).1) hne
    · have h0 : code r = 0 := by
        have := (invariant hr).1
        rw [hw, code, hx] at this
        simpa using add_left_cancel (a := {w}) (by simpa using this.symm)
      exact ⟨y, finish ⟨r, hr, h0⟩⟩

lemma bcond_iff (a : Diagram) :
    (¬ Plane a empty ∧ ¬ ∃ b, Plane a (ring b)) ↔ 2 ≤ (code a).card ∨ code a = {[]} := by
  rw [plane_iff_code, code, exists_plane_ring_iff]
  constructor
  · rintro ⟨hne, hnr⟩
    by_cases h1 : (code a).card = 1
    · right
      by_contra hdot
      exact hnr ⟨h1, hdot⟩
    · left
      have h0 : (code a).card ≠ 0 := by
        intro hc
        exact hne (Multiset.card_eq_zero.mp hc)
      omega
  · rintro (h2 | hdot)
    · refine ⟨fun h0 => by simp [h0] at h2, fun ⟨h1, _⟩ => by omega⟩
    · simp [hdot]

/-! Part 3: Finiteness of all four diagram classes -/

lemma word_le_of_bound (u : Region) (L : ℕ)
    (h : ∀ w ∈ u, w.length ≤ L ∧ ∀ x ∈ w, x ≤ L) :
    ∀ x ∈ word u, x ≤ L := by
  intro x hx
  simp only [word, pack, List.mem_flatMap, List.mem_cons] at hx
  obtain ⟨w, hw, rfl | hxw⟩ := hx
  · have hwu : w ∈ u := (Multiset.mem_sort (· ≤ ·)).mp hw
    exact (h w hwu).1
  · have hwu : w ∈ u := (Multiset.mem_sort (· ≤ ·)).mp hw
    exact (h w hwu).2 x hxw

lemma code_bound (a : Diagram) :
    ∀ w ∈ code a, w.length ≤ size a ∧ ∀ x ∈ w, x ≤ size a := by
  induction a with
  | empty => simp [code]
  | dot => simp [code, size]
  | ring a ih =>
    intro w hw
    simp only [code, circle, Multiset.mem_singleton] at hw
    subst hw
    refine ⟨by simp [length_code, size], ?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.zero_le _
    · exact le_trans (word_le_of_bound (code a) (size a) ih x hx) (by simp [size])
  | join a b iha ihb =>
    intro w hw
    simp only [code, Multiset.mem_add] at hw
    rcases hw with hwa | hwb
    · exact ⟨le_trans (iha w hwa).1 (by simp [size]),
        fun x hx => le_trans ((iha w hwa).2 x hx) (by simp [size])⟩
    · exact ⟨le_trans (ihb w hwb).1 (by simp [size]),
        fun x hx => le_trans ((ihb w hwb).2 x hx) (by simp [size])⟩

lemma canonicalWord_le_size (s : Bool) (a : Diagram) :
    ∀ x ∈ canonicalWord s a, x ≤ size a := by
  obtain ⟨b, hb, eb⟩ := selected s a
  intro x hx
  rw [← eb] at hx
  rw [same_size hb]
  exact word_le_of_bound (code b) (size b) (code_bound b) x hx

lemma reduced_rings_bound (a : Diagram) (ha : PlanarReduced a) :
    (code a ≠ 0 → rings a + 1 ≤ 2 * dots a) ∧
    (code a ≠ 0 → (¬ ∃ b, Plane a (ring b)) → rings a + 2 ≤ 2 * dots a) ∧
    (code a = 0 → rings a = 0 ∧ dots a = 0) := by
  induction a with
  | empty => simp [code, rings, dots]
  | dot => simp [code, rings, dots]
  | ring a ih =>
    obtain ⟨hra, hne, hnr⟩ := ha
    have hca : code a ≠ 0 := fun h => hne (plane_iff_code.mpr h)
    obtain ⟨_, h2, _⟩ := ih hra
    have hba := h2 hca hnr
    refine ⟨fun _ => by simp [rings, dots]; omega,
      fun _ hnr' => absurd ⟨a, Plane.refl (ring a)⟩ hnr',
      fun h0 => by simp [code, circle] at h0⟩
  | join a b iha ihb =>
    obtain ⟨ha1, ha2, ha0⟩ := iha ha.1
    obtain ⟨hb1, hb2, hb0⟩ := ihb ha.2
    refine ⟨fun hne => ?_, fun hne hnr => ?_, fun h0 => ?_⟩
    · by_cases hca : code a = 0
      · have hcb : code b ≠ 0 := by intro h; exact hne (by simp [code, hca, h])
        have ⟨ra, da⟩ := ha0 hca
        have := hb1 hcb
        simp [rings, dots, ra, da]; omega
      · by_cases hcb : code b = 0
        · have ⟨rb, db⟩ := hb0 hcb
          have := ha1 hca
          simp [rings, dots, rb, db]; omega
        · have := ha1 hca
          have := hb1 hcb
          simp [rings, dots]; omega
    · by_cases hca : code a = 0
      · have hcb : code b ≠ 0 := by intro h; exact hne (by simp [code, hca, h])
        have ⟨ra, da⟩ := ha0 hca
        have hpab : Plane (join a b) b :=
          (Plane.comm a b).trans ((Plane.add (.refl b) (zero_code a hca)).trans (.unit b))
        have hnrb : ¬ ∃ c, Plane b (ring c) := fun ⟨c, hc⟩ => hnr ⟨c, hpab.trans hc⟩
        have := hb2 hcb hnrb
        simp [rings, dots, ra, da]; omega
      · by_cases hcb : code b = 0
        · have ⟨rb, db⟩ := hb0 hcb
          have hpab : Plane (join a b) a :=
            (Plane.add (.refl a) (zero_code b hcb)).trans (.unit a)
          have hnra : ¬ ∃ c, Plane a (ring c) := fun ⟨c, hc⟩ => hnr ⟨c, hpab.trans hc⟩
          have := ha2 hca hnra
          simp [rings, dots, rb, db]; omega
        · have := ha1 hca
          have := hb1 hcb
          simp [rings, dots]; omega
    · simp only [code, add_eq_zero] at h0
      have ⟨ra, da⟩ := ha0 h0.1
      have ⟨rb, db⟩ := hb0 h0.2
      simp [rings, dots, ra, da, rb, db]

lemma reduced_size_bound {a : Diagram} (ha : PlanarReduced a) : size a ≤ 5 * dots a := by
  have h := reduced_rings_bound a ha
  rw [size_eq]
  by_cases hc : code a = 0
  · obtain ⟨hr, hd⟩ := h.2.2 hc; omega
  · have := h.1 hc; omega

lemma quot_plane_eq_iff {P : Diagram → Prop} {x y : { d : Diagram // P d }} :
    Quot.mk (fun a b : { d : Diagram // P d } => Plane a.1 b.1) x =
      Quot.mk (fun a b : { d : Diagram // P d } => Plane a.1 b.1) y ↔ Plane x.1 y.1 := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have hc := congrArg (Quot.lift (fun a : { d : Diagram // P d } => code a.1)
    (fun _ _ hp => (invariant hp).1)) h
  exact plane_iff_code.mpr hc

lemma quot_same_eq_iff {P : Diagram → Prop} {x y : { d : Diagram // P d }} :
    Quot.mk (fun a b : { d : Diagram // P d } => Same true a.1 b.1) x =
      Quot.mk (fun a b : { d : Diagram // P d } => Same true a.1 b.1) y ↔ Same true x.1 y.1 := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have hc := congrArg (Quot.lift (fun a : { d : Diagram // P d } => canonicalWord true a.1)
    (fun _ _ hs => same_word hs)) h
  exact (part_canonical true x.1 y.1).2.mp hc

lemma quot_plane_mk_out (a : Diagram) : Plane (Quot.mk Plane a).out a := by
  have hc := congrArg (Quot.lift code (fun _ _ h => (invariant h).1)) (Quot.out_eq (Quot.mk Plane a))
  exact plane_iff_code.mpr hc

lemma quot_sub_plane_mk_out {P : Diagram → Prop} (a : { d : Diagram // P d }) :
    Plane (Quot.mk (fun x y : { d : Diagram // P d } => Plane x.1 y.1) a).out.1 a.1 :=
  quot_plane_eq_iff.mp (Quot.out_eq (Quot.mk _ a))

lemma card_subtype_add_compl {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Fintype.card { x // p x } + Fintype.card { x // ¬ p x } = Fintype.card α := by
  have h1 := Fintype.card_subtype_compl p
  have h2 := Fintype.card_subtype_le p
  omega

lemma finite_general (n m : ℕ) : Finite (PlanarClass n m) ∧ Finite (SphericalClass n m) := by
  let N := n + 2 * m
  have mkFin : ∀ (s : Bool),
      Finite (Quot (fun a b : { d : Diagram // dots d = n ∧ rings d = m } => Same s a.1 b.1)) := by
    intro s
    let f : Quot (fun a b : { d : Diagram // dots d = n ∧ rings d = m } => Same s a.1 b.1) →
        (Fin N → Fin (N + 1)) :=
      Quot.lift
        (fun a i =>
          have hlen : (canonicalWord s a.1).length = N := by
            rw [(part_canonical s a.1 a.1).1, size_eq, a.2.1, a.2.2]
          have hi : i.1 < (canonicalWord s a.1).length := by omega
          ⟨(canonicalWord s a.1)[i.1]'hi,
            Nat.lt_succ_of_le (by
              have hle := canonicalWord_le_size s a.1 _ (List.getElem_mem hi)
              rw [size_eq, a.2.1, a.2.2] at hle
              exact hle)⟩)
        (fun a b h => by
          funext i
          apply Fin.ext
          simp only [same_word h])
    refine Finite.of_injective f ?_
    intro x y hxy
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b hab => ?_)) hxy
    apply Quot.sound
    apply (part_canonical s a.1 b.1).2.mp
    have hlena : (canonicalWord s a.1).length = N := by
      rw [(part_canonical s a.1 a.1).1, size_eq, a.2.1, a.2.2]
    have hlenb : (canonicalWord s b.1).length = N := by
      rw [(part_canonical s b.1 b.1).1, size_eq, b.2.1, b.2.2]
    apply List.ext_getElem (hlena.trans hlenb.symm)
    intro i hi1 hi2
    have hi : i < N := hlena ▸ hi1
    exact congrArg Fin.val (congrFun hab ⟨i, hi⟩)
  refine ⟨?_, mkFin true⟩
  have := mkFin false
  let g : PlanarClass n m →
      Quot (fun a b : { d : Diagram // dots d = n ∧ rings d = m } => Same false a.1 b.1) :=
    Quot.lift (fun a => Quot.mk _ a) (fun _ _ h => Quot.sound (Same.flat h))
  refine Finite.of_injective g ?_
  intro x y hxy
  refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b hab => ?_)) hxy
  have hc := congrArg (Quot.lift (fun z : { d : Diagram // dots d = n ∧ rings d = m } =>
    canonicalWord false z.1) (fun _ _ h => same_word h)) hab
  exact Quot.sound (same_false_iff_plane.mp ((part_canonical false a.1 b.1).2.mp hc))

lemma finite_reduced (n : ℕ) :
    Finite (ReducedPlanarClass n) ∧ Finite (ReducedSphericalClass n) := by
  let N := 5 * n
  have mkFin : ∀ (s : Bool) (P : Diagram → Prop) (_ : ∀ a, P a → PlanarReduced a ∧ dots a = n),
      Finite (Quot (fun a b : { d : Diagram // P d } => Same s a.1 b.1)) := by
    intro s P hP
    let f : Quot (fun a b : { d : Diagram // P d } => Same s a.1 b.1) →
        Fin (N + 1) × (Fin N → Fin (N + 1)) :=
      Quot.lift
        (fun a =>
          have hsle : size a.1 ≤ N := by
            have := reduced_size_bound (hP a.1 a.2).1
            rw [(hP a.1 a.2).2] at this
            exact this
          have hlen : (canonicalWord s a.1).length = size a.1 := (part_canonical s a.1 a.1).1
          (⟨(canonicalWord s a.1).length, Nat.lt_succ_of_le (hlen.symm ▸ hsle)⟩,
            fun i => if hi : i.1 < (canonicalWord s a.1).length then
              ⟨(canonicalWord s a.1)[i.1]'hi,
                Nat.lt_succ_of_le (le_trans (canonicalWord_le_size s a.1 _ (List.getElem_mem hi)) hsle)⟩
            else ⟨0, Nat.zero_lt_succ _⟩))
        (fun a b h => by
          have hw : canonicalWord s a.1 = canonicalWord s b.1 := same_word h
          apply Prod.ext
          · apply Fin.ext; exact congrArg List.length hw
          · funext i
            apply Fin.ext
            simp only [hw])
    refine Finite.of_injective f ?_
    intro x y hxy
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b hab => ?_)) hxy
    apply Quot.sound
    apply (part_canonical s a.1 b.1).2.mp
    have hsle : size a.1 ≤ N := by
      have := reduced_size_bound (hP a.1 a.2).1; rw [(hP a.1 a.2).2] at this; exact this
    have hlena : (canonicalWord s a.1).length = size a.1 := (part_canonical s a.1 a.1).1
    have hlen : (canonicalWord s a.1).length = (canonicalWord s b.1).length := by
      have := congrArg (fun p => p.1.1) hab
      simpa [f] using this
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have hiN : i < N := lt_of_lt_of_le hi1 (hlen ▸ by omega)
    have hfn := congrArg Fin.val (congrFun (congrArg Prod.snd hab) ⟨i, hiN⟩)
    simpa [f, hi1, hi2] using hfn
  refine ⟨?_, mkFin true (fun d => SphericalReduced d ∧ dots d = n)
    (fun a h => ⟨sphericalReduced_imp_planar h.1, h.2⟩)⟩
  have := mkFin false (fun d => PlanarReduced d ∧ dots d = n) (fun _ h => h)
  let g : ReducedPlanarClass n →
      Quot (fun a b : { d : Diagram // PlanarReduced d ∧ dots d = n } => Same false a.1 b.1) :=
    Quot.lift (fun a => Quot.mk _ a) (fun _ _ h => Quot.sound (Same.flat h))
  refine Finite.of_injective g ?_
  intro x y hxy
  refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b hab => ?_)) hxy
  have hc := congrArg (Quot.lift (fun z : { d : Diagram // PlanarReduced d ∧ dots d = n } =>
    canonicalWord false z.1) (fun _ _ h => same_word h)) hab
  exact Quot.sound (same_false_iff_plane.mp ((part_canonical false a.1 b.1).2.mp hc))

/-! Part 4: Base cases (`m = 0` and `n = 0`) -/

def repDiag : ℕ → Diagram → Diagram
  | 0, _ => empty
  | k + 1, d => join d (repDiag k d)

lemma dots_repDiag (k : ℕ) (d : Diagram) : dots (repDiag k d) = k * dots d := by
  induction k with
  | zero => simp [repDiag, dots]
  | succ k ih => simp [repDiag, dots, ih, Nat.succ_mul]; omega

lemma rings_repDiag (k : ℕ) (d : Diagram) : rings (repDiag k d) = k * rings d := by
  induction k with
  | zero => simp [repDiag, rings]
  | succ k ih => simp [repDiag, rings, ih, Nat.succ_mul]; omega

lemma code_repDiag (k : ℕ) (d : Diagram) : code (repDiag k d) = k • code d := by
  induction k with
  | zero => simp [repDiag, code]
  | succ k ih => simp [repDiag, code, ih, add_nsmul, add_comm]

lemma code_repDiag_dot (k : ℕ) : code (repDiag k dot) = Multiset.replicate k [] := by
  rw [code_repDiag, code, Multiset.nsmul_singleton]

lemma code_repDiag_ring (k : ℕ) (c : Diagram) :
    code (repDiag k (ring c)) = Multiset.replicate k (0 :: word (code c)) := by
  rw [code_repDiag, code, circle, Multiset.nsmul_singleton]

lemma reduced_repDiag {k : ℕ} {d : Diagram} (hd : PlanarReduced d) :
    PlanarReduced (repDiag k d) := by
  induction k with
  | zero => simp [repDiag, PlanarReduced]
  | succ k ih => exact ⟨hd, ih⟩

lemma code_of_rings_zero (a : Diagram) (h : rings a = 0) :
    code a = Multiset.replicate (dots a) [] := by
  induction a with
  | empty => simp [code, dots]
  | dot => simp [code, dots]
  | ring a _ => simp [rings] at h
  | join a b iha ihb =>
    simp only [rings, Nat.add_eq_zero_iff] at h
    rw [code, iha h.1, ihb h.2, dots, Multiset.replicate_add]

lemma base_general_zero (n : ℕ) : planarCount n 0 = 1 ∧ sphericalCount n 0 = 1 := by
  have hd : dots (repDiag n dot) = n ∧ rings (repDiag n dot) = 0 := by
    simp [dots_repDiag, rings_repDiag, dots, rings]
  have hp : Subsingleton (PlanarClass n 0) := ⟨fun x y =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (plane_iff_code.mpr (by
      rw [code_of_rings_zero a.1 a.2.2, code_of_rings_zero b.1 b.2.2, a.2.1, b.2.1]))⟩
  have hs : Subsingleton (SphericalClass n 0) := ⟨fun x y =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (Same.flat (plane_iff_code.mpr (by
      rw [code_of_rings_zero a.1 a.2.2, code_of_rings_zero b.1 b.2.2, a.2.1, b.2.1])))⟩
  haveI : Unique (PlanarClass n 0) :=
    { default := Quot.mk _ ⟨repDiag n dot, hd⟩, uniq := fun x => Subsingleton.elim x _ }
  haveI : Unique (SphericalClass n 0) :=
    { default := Quot.mk _ ⟨repDiag n dot, hd⟩, uniq := fun x => Subsingleton.elim x _ }
  exact ⟨by simp [planarCount], by simp [sphericalCount]⟩

lemma reduced_dots_zero_plane_empty {a : Diagram} (ha : PlanarReduced a) (hd : dots a = 0) :
    Plane a empty := by
  have hc : code a = 0 := by
    by_contra hne
    have := (reduced_rings_bound a ha).1 hne
    omega
  exact zero_code a hc

lemma sphericalReduced_empty : SphericalReduced empty := by
  intro b hb
  have hd : dots b = 0 := (same_dots hb).symm
  have hr : rings b = 0 := (same_rings hb).symm
  have hp : Plane b empty := zero_code b (by rw [code_of_rings_zero b hr, hd]; simp)
  exact (plane_reduced hp).mpr trivial

lemma base_reduced_zero : reducedPlanarCount 0 = 1 ∧ reducedSphericalCount 0 = 1 := by
  have hp : Subsingleton (ReducedPlanarClass 0) := ⟨fun x y =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound
      ((reduced_dots_zero_plane_empty a.2.1 a.2.2).trans
        (reduced_dots_zero_plane_empty b.2.1 b.2.2).symm)⟩
  have hs : Subsingleton (ReducedSphericalClass 0) := ⟨fun x y =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.sound (Same.flat
      ((reduced_dots_zero_plane_empty (sphericalReduced_imp_planar a.2.1) a.2.2).trans
        (reduced_dots_zero_plane_empty (sphericalReduced_imp_planar b.2.1) b.2.2).symm))⟩
  haveI : Unique (ReducedPlanarClass 0) :=
    { default := Quot.mk _ ⟨empty, trivial, rfl⟩, uniq := fun x => Subsingleton.elim x _ }
  haveI : Unique (ReducedSphericalClass 0) :=
    { default := Quot.mk _ ⟨empty, sphericalReduced_empty, rfl⟩,
      uniq := fun x => Subsingleton.elim x _ }
  exact ⟨by simp [reducedPlanarCount], by simp [reducedSphericalCount]⟩

/-! Part 5: Double-counting helpers and planar recurrences -/

lemma sum_Icc_ite_le (c m : ℕ) (h : c ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (if k ≤ c then 1 else 0) = c := by
  induction m generalizing c with
  | zero =>
    have : c = 0 := Nat.eq_zero_of_le_zero h
    simp [this]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m))]
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · have hle : c ≤ m := Nat.lt_succ_iff.mp hlt
      rw [ih c hle, if_neg (by omega), add_zero]
    · have hall : ∑ k ∈ Finset.Icc 1 m, (if k ≤ m + 1 then 1 else 0) = m := by
        calc ∑ k ∈ Finset.Icc 1 m, (if k ≤ m + 1 then 1 else 0)
            = ∑ k ∈ Finset.Icc 1 m, (if k ≤ m then 1 else 0) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkm := (Finset.mem_Icc.mp hk).2
              simp [hkm, Nat.le_succ_of_le hkm]
          _ = m := ih m le_rfl
      rw [hall, if_pos le_rfl]

lemma replicate_le_iff_le_count {α : Type*} [DecidableEq α] (k : ℕ) (w : α) (u : Multiset α) :
    Multiset.replicate k w ≤ u ↔ k ≤ u.count w := by
  rw [Multiset.le_iff_count]
  constructor
  · intro h
    simpa [Multiset.count_replicate] using h w
  · intro h a
    rw [Multiset.count_replicate]
    split_ifs with ha
    · subst ha; exact h
    · exact Nat.zero_le _

lemma split_rep {a d : Diagram} {k : ℕ} (hk : Multiset.replicate k (0 :: word (code d)) ≤ code a) :
    ∃ r, Plane a (join (repDiag k (ring d)) r) ∧
      code r = code a - Multiset.replicate k (0 :: word (code d)) := by
  have heq : code a = code (repDiag k (ring d)) + (code a - Multiset.replicate k (0 :: word (code d))) := by
    rw [code_repDiag_ring, add_comm, tsub_add_cancel_of_le hk]
  exact split_code (repDiag k (ring d)) a _ heq

lemma split_rep_dot {a : Diagram} {k : ℕ} (hk : Multiset.replicate k [] ≤ code a) :
    ∃ r, Plane a (join (repDiag k dot) r) ∧ code r = code a - Multiset.replicate k [] := by
  have heq : code a = code (repDiag k dot) + (code a - Multiset.replicate k []) := by
    rw [code_repDiag_dot, add_comm, tsub_add_cancel_of_le hk]
  exact split_code (repDiag k dot) a _ heq

def planarCode {n m : ℕ} : PlanarClass n m → Region :=
  Quot.lift (fun a => code a.1) (fun _ _ h => (invariant h).1)

def planarRingWord {n m : ℕ} (c : PlanarClass n m) : List ℕ :=
  0 :: word (planarCode c)

lemma planarRingWord_inj {n1 m1 n2 m2 : ℕ} {c1 : PlanarClass n1 m1} {c2 : PlanarClass n2 m2}
    (h : planarRingWord c1 = planarRingWord c2) :
    n1 = n2 ∧ m1 = m2 ∧ HEq c1 c2 := by
  refine Quot.inductionOn c1 (fun a => Quot.inductionOn c2 (fun b hab => ?_)) h
  have hw : word (code a.1) = word (code b.1) := by
    simpa [planarRingWord, planarCode] using hab
  have hp : Plane a.1 b.1 := plane_iff_code.mpr (word_inj hw)
  have hn : n1 = n2 := a.2.1.symm.trans ((plane_dots hp).trans b.2.1)
  have hm : m1 = m2 := a.2.2.symm.trans ((plane_rings hp).trans b.2.2)
  subst hn; subst hm
  exact ⟨rfl, rfl, heq_of_eq (Quot.sound hp)⟩

lemma rings_eq_sum_counts (n m : ℕ) [∀ a b, Fintype (PlanarClass a b)] :
    ∀ d : Diagram, dots d ≤ n → rings d ≤ m →
      rings d =
        ∑ b ∈ Finset.range m, ∑ a ∈ Finset.range (n + 1),
          ∑ c : PlanarClass a b, (code d).count (planarRingWord c) * (b + 1) := by
  intro d
  induction d with
  | empty =>
    intro _ _
    simp [rings, code]
  | dot =>
    intro _ _
    simp [rings, code, planarRingWord]
  | ring d0 _ =>
    intro hdn hdm
    have hb0 : rings d0 ∈ Finset.range m := Finset.mem_range.mpr (by simpa [rings] using hdm)
    have ha0 : dots d0 ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [dots] using hdn))
    let c0 : PlanarClass (dots d0) (rings d0) := Quot.mk _ ⟨d0, rfl, rfl⟩
    symm
    rw [Finset.sum_eq_single (rings d0)]
    · rw [Finset.sum_eq_single (dots d0)]
      · rw [Finset.sum_eq_single c0]
        · change Multiset.count (planarRingWord c0) {planarRingWord c0} * (rings d0 + 1) = _
          simp [rings]
        · intro c _ hne
          change Multiset.count (planarRingWord c) {planarRingWord c0} * _ = 0
          rw [Multiset.count_singleton, if_neg]
          · simp
          · intro heq; exact hne (eq_of_heq (planarRingWord_inj heq).2.2)
        · intro h; exact absurd (Finset.mem_univ c0) h
      · intro a _ hne
        refine Finset.sum_eq_zero fun c _ => ?_
        change Multiset.count (planarRingWord c) {planarRingWord c0} * _ = 0
        rw [Multiset.count_singleton, if_neg]
        · simp
        · intro heq; exact hne (planarRingWord_inj heq).1
      · intro h; exact absurd ha0 h
    · intro b _ hne
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
      change Multiset.count (planarRingWord c) {planarRingWord c0} * _ = 0
      rw [Multiset.count_singleton, if_neg]
      · simp
      · intro heq; exact hne (planarRingWord_inj heq).2.1
    · intro h; exact absurd hb0 h
  | join d1 d2 ih1 ih2 =>
    intro hdn hdm
    simp only [dots, rings] at hdn hdm ⊢
    rw [ih1 (by omega) (by omega), ih2 (by omega) (by omega)]
    simp only [code, Multiset.count_add, add_mul, Finset.sum_add_distrib]

lemma card_planar_count_ge (n m k a b : ℕ) [∀ p q, Fintype (PlanarClass p q)]
    (c : PlanarClass a b) (hfit : k * (b + 1) ≤ m ∧ k * a ≤ n) :
    Fintype.card { x : PlanarClass n m // k ≤ (planarCode x).count (planarRingWord c) } =
      Fintype.card (PlanarClass (n - k * a) (m - k * (b + 1))) := by
  refine Quot.inductionOn c fun dc => ?_
  refine Fintype.card_congr
    { toFun := fun x =>
        let d := x.1.out
        have hd : k ≤ (code d.1).count (0 :: word (code dc.1)) := by
          have := x.2; rw [← Quot.out_eq x.1] at this; exact this
        let r := (split_rep ((replicate_le_iff_le_count k _ _).mpr hd)).choose
        have hr := (split_rep ((replicate_le_iff_le_count k _ _).mpr hd)).choose_spec
        Quot.mk _ ⟨r, by
          have hdt : dots d.1 = dots (join (repDiag k (ring dc.1)) r) := plane_dots hr.1
          have hm' : rings d.1 = rings (join (repDiag k (ring dc.1)) r) := plane_rings hr.1
          have hd1 : dots d.1 = n := d.2.1
          have hr1 : rings d.1 = m := d.2.2
          simp only [dots, dots_repDiag, dc.2.1] at hdt
          simp only [rings, rings_repDiag, dc.2.2] at hm'
          have hfit1 := hfit.1; have hfit2 := hfit.2
          exact ⟨by omega, by omega⟩⟩
      invFun := fun y =>
        ⟨Quot.liftOn y
          (fun r => Quot.mk _ ⟨join (repDiag k (ring dc.1)) r.1, by
            simp only [dots, dots_repDiag, dc.2.1, r.2.1, rings, rings_repDiag, dc.2.2, r.2.2]
            exact ⟨Nat.add_sub_of_le hfit.2, Nat.add_sub_of_le hfit.1⟩⟩)
          (fun r1 r2 hp => Quot.sound (Plane.add (.refl _) hp)),
          by
            refine Quot.inductionOn y fun r => ?_
            change k ≤ (code (join (repDiag k (ring dc.1)) r.1)).count (0 :: word (code dc.1))
            rw [code, code_repDiag_ring, Multiset.count_add, Multiset.count_replicate_self]
            omega⟩
      left_inv := fun x => by
        dsimp only
        apply Subtype.ext
        have hd : k ≤ (code x.1.out.1).count (0 :: word (code dc.1)) := by
          have := x.2; rw [← Quot.out_eq x.1] at this; exact this
        exact (quot_plane_eq_iff.mpr ((split_rep ((replicate_le_iff_le_count k _ _).mpr hd)).choose_spec.1).symm).trans
          (Quot.out_eq x.1)
      right_inv := fun y => by
        refine Quot.inductionOn y fun r => ?_
        dsimp only
        set qd : PlanarClass n m := Quot.mk _ ⟨join (repDiag k (ring dc.1)) r.1, by
          simp only [dots, dots_repDiag, dc.2.1, r.2.1, rings, rings_repDiag, dc.2.2, r.2.2]
          exact ⟨Nat.add_sub_of_le hfit.2, Nat.add_sub_of_le hfit.1⟩⟩
        have hp_out : Plane qd.out.1 (join (repDiag k (ring dc.1)) r.1) :=
          quot_sub_plane_mk_out _
        have hcode_out : code qd.out.1 = Multiset.replicate k (0 :: word (code dc.1)) + code r.1 := by
          rw [(invariant hp_out).1, code, code_repDiag_ring]
        have hd : k ≤ (code qd.out.1).count (0 :: word (code dc.1)) := by
          rw [hcode_out, Multiset.count_add, Multiset.count_replicate_self]; omega
        apply Quot.sound
        rw [plane_iff_code, (split_rep ((replicate_le_iff_le_count k _ _).mpr hd)).choose_spec.2,
          hcode_out, add_comm, add_tsub_cancel_right] }

lemma planar_recurrence (n m : ℕ) :
    m * planarCount n m =
      ∑ k ∈ Finset.Icc 1 m,
        ∑ b ∈ Finset.range (m / k),
          ∑ a ∈ Finset.range (n / k + 1),
            (b + 1) * planarCount a b * planarCount (n - k * a) (m - k * (b + 1)) := by
  classical
  haveI : ∀ a b, Fintype (PlanarClass a b) := fun a b =>
    haveI := (finite_general a b).1
    Fintype.ofFinite (PlanarClass a b)
  simp only [planarCount, Nat.card_eq_fintype_card]
  have hstep1 : m * Fintype.card (PlanarClass n m) =
      ∑ x : PlanarClass n m,
        ∑ b ∈ Finset.range m, ∑ a ∈ Finset.range (n + 1),
          ∑ c : PlanarClass a b,
            ((planarCode x).count (planarRingWord c)) * (b + 1) := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Quot.inductionOn x fun d => ?_
    have := rings_eq_sum_counts n m d.1 (le_of_eq d.2.1) (le_of_eq d.2.2)
    simpa [d.2.2, planarCode] using this
  have hcnt_le : ∀ (x : PlanarClass n m) (b : ℕ) (a : ℕ) (c : PlanarClass a b),
      (planarCode x).count (planarRingWord c) ≤ m := by
    intro x b a c
    refine Quot.inductionOn x fun d => Quot.inductionOn c fun dc => ?_
    change (code d.1).count (0 :: word (code dc.1)) ≤ m
    have hle : Multiset.replicate ((code d.1).count (0 :: word (code dc.1))) (0 :: word (code dc.1)) ≤
        code d.1 := (replicate_le_iff_le_count _ _ _).mpr le_rfl
    obtain ⟨r, hr, _⟩ := split_rep hle
    have hpr := plane_rings hr
    simp only [rings, rings_repDiag, d.2.2] at hpr
    nlinarith
  have hstep2 : ∀ (x : PlanarClass n m) (b a : ℕ) (c : PlanarClass a b),
      (planarCode x).count (planarRingWord c) * (b + 1) =
        ∑ k ∈ Finset.Icc 1 m,
          if k ≤ (planarCode x).count (planarRingWord c) then b + 1 else 0 := by
    intro x b a c
    have hsum := sum_Icc_ite_le ((planarCode x).count (planarRingWord c)) m (hcnt_le x b a c)
    conv_lhs => rw [← hsum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [hstep1]
  simp_rw [hstep2]
  have hswap :
      (∑ x : PlanarClass n m, ∑ b ∈ Finset.range m, ∑ a ∈ Finset.range (n + 1),
        ∑ c : PlanarClass a b, ∑ k ∈ Finset.Icc 1 m,
          if k ≤ (planarCode x).count (planarRingWord c) then b + 1 else 0) =
      ∑ k ∈ Finset.Icc 1 m, ∑ b ∈ Finset.range m, ∑ a ∈ Finset.range (n + 1),
        ∑ c : PlanarClass a b, ∑ x : PlanarClass n m,
          if k ≤ (planarCode x).count (planarRingWord c) then b + 1 else 0 := by
    trans (∑ b ∈ Finset.range m, ∑ a ∈ Finset.range (n + 1),
      ∑ c : PlanarClass a b, ∑ k ∈ Finset.Icc 1 m, ∑ x : PlanarClass n m,
        if k ≤ (planarCode x).count (planarRingWord c) then b + 1 else 0)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    · trans (∑ b ∈ Finset.range m, ∑ a ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.Icc 1 m, ∑ c : PlanarClass a b, ∑ x : PlanarClass n m,
          if k ≤ (planarCode x).count (planarRingWord c) then b + 1 else 0)
      · exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · trans (∑ b ∈ Finset.range m, ∑ k ∈ Finset.Icc 1 m, ∑ a ∈ Finset.range (n + 1),
          ∑ c : PlanarClass a b, ∑ x : PlanarClass n m,
            if k ≤ (planarCode x).count (planarRingWord c) then b + 1 else 0)
        · exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
        · exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hcard_fiber : ∀ (b a : ℕ) (c : PlanarClass a b),
      (∑ x : PlanarClass n m,
        if k ≤ (planarCode x).count (planarRingWord c) then b + 1 else 0) =
      if k * (b + 1) ≤ m ∧ k * a ≤ n then
        (b + 1) * Fintype.card (PlanarClass (n - k * a) (m - k * (b + 1)))
      else 0 := by
    intro b a c
    by_cases hfit : k * (b + 1) ≤ m ∧ k * a ≤ n
    · rw [if_pos hfit, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        smul_eq_mul, mul_comm, ← Fintype.card_subtype, card_planar_count_ge n m k a b c hfit]
    · rw [if_neg hfit]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg]
      intro hkx
      apply hfit
      refine Quot.inductionOn x (fun d => Quot.inductionOn c (fun dc h => ?_)) hkx
      have hle := (replicate_le_iff_le_count k _ _).mpr h
      obtain ⟨r, hr, _⟩ := split_rep hle
      have hd := plane_dots hr
      have hm' := plane_rings hr
      simp only [dots, dots_repDiag, dc.2.1, d.2.1] at hd
      simp only [rings, rings_repDiag, dc.2.2, d.2.2] at hm'
      exact ⟨by omega, by omega⟩
  simp_rw [hcard_fiber]
  have hsub_b : Finset.range (m / k) ⊆ Finset.range m := by
    intro b hb
    rw [Finset.mem_range] at hb ⊢
    have : (b + 1) * k ≤ m := (Nat.le_div_iff_mul_le (by omega)).mp hb
    nlinarith
  have hsub_a : Finset.range (n / k + 1) ⊆ Finset.range (n + 1) := by
    intro a ha
    rw [Finset.mem_range] at ha ⊢
    have : a * k ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp (Nat.lt_succ_iff.mp ha)
    nlinarith
  rw [← Finset.sum_subset hsub_b]
  · refine Finset.sum_congr rfl fun b hb => ?_
    have hbm : k * (b + 1) ≤ m := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega)).mp (Finset.mem_range.mp hb)
    rw [← Finset.sum_subset hsub_a]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have han : k * a ≤ n := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (by omega)).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
      simp only [hbm, han, and_self, ite_true, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      ring
    · intro a _ ha
      have hnot : ¬ k * a ≤ n := by
        intro hle
        apply ha
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle)
      simp [hnot]
  · intro b _ hb
    have hnot : ¬ k * (b + 1) ≤ m := by
      intro hle
      apply hb
      rw [Finset.mem_range]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle)
    simp [hnot]

/-! Part 6: Reduced planar diagrams and recurrence -/

def BDiag (a : Diagram) : Prop :=
  PlanarReduced a ∧ ¬ Plane a empty ∧ ¬ ∃ b, Plane a (ring b)

lemma bdiag_plane {a b : Diagram} (h : Plane a b) : BDiag a ↔ BDiag b := by
  refine ⟨fun ⟨hr, hne, hnr⟩ => ⟨(plane_reduced h).mp hr, fun he => hne (h.trans he),
      fun ⟨c, hc⟩ => hnr ⟨c, h.trans hc⟩⟩,
    fun ⟨hr, hne, hnr⟩ => ⟨(plane_reduced h).mpr hr, fun he => hne (h.symm.trans he),
      fun ⟨c, hc⟩ => hnr ⟨c, h.symm.trans hc⟩⟩⟩

lemma bdiag_dots_pos {a : Diagram} (h : BDiag a) : 1 ≤ dots a := by
  by_contra h0
  have hd : dots a = 0 := by omega
  exact h.2.1 (reduced_dots_zero_plane_empty h.1 hd)

def redCode {n : ℕ} : ReducedPlanarClass n → Region :=
  Quot.lift (fun a => code a.1) (fun _ _ h => (invariant h).1)

def IsSingleRing {n : ℕ} : ReducedPlanarClass n → Prop :=
  Quot.lift (fun a => ∃ b, Plane a.1 (ring b))
    (fun _ _ h => propext ⟨fun ⟨c, hc⟩ => ⟨c, h.symm.trans hc⟩, fun ⟨c, hc⟩ => ⟨c, h.trans hc⟩⟩)

abbrev NonRingClass (n : ℕ) := { x : ReducedPlanarClass n // ¬ IsSingleRing x }
abbrev SingleRingClass (n : ℕ) := { x : ReducedPlanarClass n // IsSingleRing x }

def nonRingWord {n : ℕ} (c : NonRingClass n) : List ℕ :=
  0 :: word (redCode c.1)

lemma nonRingWord_inj {n1 n2 : ℕ} {c1 : NonRingClass n1} {c2 : NonRingClass n2}
    (h : nonRingWord c1 = nonRingWord c2) :
    n1 = n2 ∧ HEq c1 c2 := by
  rcases c1 with ⟨x1, hx1⟩
  rcases c2 with ⟨x2, hx2⟩
  refine Quot.inductionOn x1 (fun a ha1 => Quot.inductionOn x2 (fun b ha2 hab => ?_) hx2) hx1 h
  have hw : word (code a.1) = word (code b.1) := by
    simpa [nonRingWord, redCode] using hab
  have hp : Plane a.1 b.1 := plane_iff_code.mpr (word_inj hw)
  have hn : n1 = n2 := a.2.2.symm.trans ((plane_dots hp).trans b.2.2)
  subst hn
  exact ⟨rfl, heq_of_eq (Subtype.ext (Quot.sound hp))⟩

lemma reduced_planar_double (n : ℕ) (hn : 1 ≤ n) :
    reducedPlanarCount n = 2 * Nat.card (NonRingClass n) := by
  classical
  haveI : Fintype (ReducedPlanarClass n) :=
    haveI := (finite_reduced n).1
    Fintype.ofFinite _
  simp only [reducedPlanarCount, Nat.card_eq_fintype_card]
  have e : NonRingClass n ≃ SingleRingClass n :=
    { toFun := fun x =>
        ⟨Quot.liftOn x.1
          (fun a =>
            if h : ¬ ∃ b, Plane a.1 (ring b) then
              Quot.mk _ ⟨ring a.1, ⟨a.2.1, fun he => by
                have := plane_dots he; simp [dots] at this; omega, h⟩, by simp [dots, a.2.2]⟩
            else Quot.mk _ a)
          (fun a1 a2 hp => by
            have hiff : (¬ ∃ b, Plane a1.1 (ring b)) ↔ (¬ ∃ b, Plane a2.1 (ring b)) :=
              not_congr ⟨fun ⟨c, hc⟩ => ⟨c, hp.symm.trans hc⟩, fun ⟨c, hc⟩ => ⟨c, hp.trans hc⟩⟩
            by_cases h1 : ¬ ∃ b, Plane a1.1 (ring b)
            · have h2 := hiff.mp h1
              simp only [dif_pos h1, dif_pos h2]
              exact Quot.sound (Plane.wrap hp)
            · have h2 := mt hiff.mpr h1
              simp only [dif_neg h1, dif_neg h2]
              exact Quot.sound hp),
          by
            rcases x with ⟨x, hx⟩
            refine Quot.inductionOn x (fun a ha => ?_) hx
            have hna : ¬ ∃ b, Plane a.1 (ring b) := ha
            simp only [dif_pos hna]
            exact ⟨a.1, Plane.refl _⟩⟩
      invFun := fun y =>
        ⟨Quot.liftOn y.1
          (fun a =>
            if h : ∃ b, Plane a.1 (ring b) then
              let b := h.choose
              have hb : Plane a.1 (ring b) := h.choose_spec
              have hrb : PlanarReduced (ring b) := (plane_reduced hb).mp a.2.1
              Quot.mk _ ⟨b, hrb.1, by have := plane_dots hb; simp [dots] at this; omega⟩
            else Quot.mk _ a)
          (fun a1 a2 hp => by
            have hiff : (∃ b, Plane a1.1 (ring b)) ↔ (∃ b, Plane a2.1 (ring b)) :=
              ⟨fun ⟨c, hc⟩ => ⟨c, hp.symm.trans hc⟩, fun ⟨c, hc⟩ => ⟨c, hp.trans hc⟩⟩
            by_cases h1 : ∃ b, Plane a1.1 (ring b)
            · have h2 := hiff.mp h1
              simp only [dif_pos h1, dif_pos h2]
              apply Quot.sound
              have hring : Plane (ring h1.choose) (ring h2.choose) :=
                (h1.choose_spec.symm.trans hp).trans h2.choose_spec
              have hc := (invariant hring).1
              simp only [code, circle, Multiset.singleton_inj, List.cons.injEq, true_and] at hc
              exact plane_iff_code.mpr (word_inj hc)
            · have h2 := mt hiff.mpr h1
              simp only [dif_neg h1, dif_neg h2]
              exact Quot.sound hp),
          by
            rcases y with ⟨y, hy⟩
            refine Quot.inductionOn y (fun a ha => ?_) hy
            have hya : ∃ b, Plane a.1 (ring b) := ha
            simp only [dif_pos hya]
            have hrb : PlanarReduced (ring hya.choose) := (plane_reduced hya.choose_spec).mp a.2.1
            exact hrb.2.2⟩
      left_inv := fun x => by
        rcases x with ⟨x, hx⟩
        refine Quot.inductionOn x (fun a ha => ?_) hx
        apply Subtype.ext
        have hna : ¬ ∃ b, Plane a.1 (ring b) := ha
        have hya : ∃ b, Plane (ring a.1) (ring b) := ⟨a.1, Plane.refl _⟩
        simp only [dif_pos hna, dif_pos hya]
        apply Quot.sound
        have hc := (invariant hya.choose_spec).1
        simp only [code, circle, Multiset.singleton_inj, List.cons.injEq, true_and] at hc
        exact (plane_iff_code.mpr (word_inj hc)).symm
      right_inv := fun y => by
        rcases y with ⟨y, hy⟩
        refine Quot.inductionOn y (fun a ha => ?_) hy
        apply Subtype.ext
        have hya : ∃ b, Plane a.1 (ring b) := ha
        have hrb : PlanarReduced (ring hya.choose) := (plane_reduced hya.choose_spec).mp a.2.1
        have hnb : ¬ ∃ c, Plane hya.choose (ring c) := hrb.2.2
        simp only [dif_pos hya, dif_pos hnb]
        exact Quot.sound hya.choose_spec.symm }
  have hpart := card_subtype_add_compl (IsSingleRing (n := n))
  change Fintype.card (SingleRingClass n) + Fintype.card (NonRingClass n) =
    Fintype.card (ReducedPlanarClass n) at hpart
  have hcard_e := Fintype.card_congr e
  omega

lemma dots_eq_sum_reduced (n : ℕ) [∀ w, Fintype (NonRingClass w)] :
    ∀ d : Diagram, PlanarReduced d → dots d ≤ n →
      dots d = (code d).count [] +
        ∑ w ∈ Finset.Icc 1 n, ∑ c : NonRingClass w, (code d).count (nonRingWord c) * w := by
  intro d
  induction d with
  | empty => intro _ _; simp [dots, code]
  | dot => intro _ _; simp [dots, code, nonRingWord]
  | ring d0 _ =>
    intro hr hdn
    have hb : BDiag d0 := hr
    have hpos : 1 ≤ dots d0 := bdiag_dots_pos hb
    have hw0 : dots d0 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hpos, by simpa [dots] using hdn⟩
    let c0 : NonRingClass (dots d0) := ⟨Quot.mk _ ⟨d0, hr.1, rfl⟩, hr.2.2⟩
    have hdot0 : (code (ring d0)).count [] = 0 := by simp [code, circle]
    rw [hdot0, zero_add]
    symm
    rw [Finset.sum_eq_single (dots d0)]
    · rw [Finset.sum_eq_single c0]
      · change Multiset.count (nonRingWord c0) {nonRingWord c0} * dots d0 = _
        simp [dots]
      · intro c _ hne
        change Multiset.count (nonRingWord c) {nonRingWord c0} * _ = 0
        rw [Multiset.count_singleton, if_neg]
        · simp
        · intro heq; exact hne (eq_of_heq (nonRingWord_inj heq).2)
      · intro h; exact absurd (Finset.mem_univ c0) h
    · intro w _ hne
      refine Finset.sum_eq_zero fun c _ => ?_
      change Multiset.count (nonRingWord c) {nonRingWord c0} * _ = 0
      rw [Multiset.count_singleton, if_neg]
      · simp
      · intro heq; exact hne (nonRingWord_inj heq).1
    · intro h; exact absurd hw0 h
  | join d1 d2 ih1 ih2 =>
    intro hr hdn
    simp only [dots] at hdn ⊢
    rw [ih1 hr.1 (by omega), ih2 hr.2 (by omega)]
    simp only [code, Multiset.count_add, add_mul, Finset.sum_add_distrib]
    ring

lemma card_reduced_ring_ge (n w k : ℕ) [∀ m, Fintype (ReducedPlanarClass m)]
    (hw1 : 1 ≤ w) (c : NonRingClass w) (hfit : k * w ≤ n) :
    Fintype.card { x : ReducedPlanarClass n // k ≤ (redCode x).count (nonRingWord c) } =
      Fintype.card (ReducedPlanarClass (n - k * w)) := by
  rcases c with ⟨c, hc⟩
  refine Quot.inductionOn c (fun dc hdc => ?_) hc
  have hring_red : PlanarReduced (ring dc.1) :=
    ⟨dc.2.1, fun he => by have := plane_dots he; rw [dc.2.2, dots] at this; omega, hdc⟩
  refine Fintype.card_congr
    { toFun := fun x =>
        let d := x.1.out
        have hd : k ≤ (code d.1).count (0 :: word (code dc.1)) := by
          have := x.2; rw [← Quot.out_eq x.1] at this; exact this
        let r := (split_rep ((replicate_le_iff_le_count k _ _).mpr hd)).choose
        have hr := (split_rep ((replicate_le_iff_le_count k _ _).mpr hd)).choose_spec
        Quot.mk _ ⟨r, ((plane_reduced hr.1).mp d.2.1).2, by
          have hdt : dots d.1 = dots (join (repDiag k (ring dc.1)) r) := plane_dots hr.1
          have hd1 : dots d.1 = n := d.2.2
          simp only [dots, dots_repDiag, dc.2.2] at hdt
          omega⟩
      invFun := fun y =>
        ⟨Quot.liftOn y
          (fun r => Quot.mk _ ⟨join (repDiag k (ring dc.1)) r.1,
            ⟨reduced_repDiag hring_red, r.2.1⟩, by
            simp only [dots, dots_repDiag, dc.2.2, r.2.2]; omega⟩)
          (fun r1 r2 hp => Quot.sound (Plane.add (.refl _) hp)),
          by
            refine Quot.inductionOn y fun r => ?_
            change k ≤ (code (join (repDiag k (ring dc.1)) r.1)).count (0 :: word (code dc.1))
            rw [code, code_repDiag_ring, Multiset.count_add, Multiset.count_replicate_self]
            omega⟩
      left_inv := fun x => by
        dsimp only
        apply Subtype.ext
        have hd : k ≤ (code x.1.out.1).count (0 :: word (code dc.1)) := by
          have := x.2; rw [← Quot.out_eq x.1] at this; exact this
        exact (quot_plane_eq_iff.mpr ((split_rep ((replicate_le_iff_le_count k _ _).mpr hd)).choose_spec.1).symm).trans
          (Quot.out_eq x.1)
      right_inv := fun y => by
        refine Quot.inductionOn y fun r => ?_
        dsimp only
        set qd : ReducedPlanarClass n := Quot.mk _ ⟨join (repDiag k (ring dc.1)) r.1,
          ⟨reduced_repDiag hring_red, r.2.1⟩, by simp only [dots, dots_repDiag, dc.2.2, r.2.2]; omega⟩
        have hp_out : Plane qd.out.1 (join (repDiag k (ring dc.1)) r.1) := quot_sub_plane_mk_out _
        have hcode_out : code qd.out.1 = Multiset.replicate k (0 :: word (code dc.1)) + code r.1 := by
          rw [(invariant hp_out).1, code, code_repDiag_ring]
        have hd : k ≤ (code qd.out.1).count (0 :: word (code dc.1)) := by
          rw [hcode_out, Multiset.count_add, Multiset.count_replicate_self]; omega
        apply Quot.sound
        rw [plane_iff_code, (split_rep ((replicate_le_iff_le_count k _ _).mpr hd)).choose_spec.2,
          hcode_out, add_comm, add_tsub_cancel_right] }

lemma reduced_planar_recurrence (n : ℕ) (hn : 1 ≤ n) :
    n * (reducedPlanarCount n / 2) =
      ∑ k ∈ Finset.Icc 1 n, reducedPlanarCount (n - k) +
      ∑ w ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Icc 1 (n / w),
        w * (reducedPlanarCount w / 2) * reducedPlanarCount (n - k * w) := by
  classical
  haveI : ∀ w, Fintype (ReducedPlanarClass w) := fun w =>
    haveI := (finite_reduced w).1
    Fintype.ofFinite _
  haveI : ∀ w, Fintype (NonRingClass w) := fun w => Fintype.ofFinite _
  have hbn : ∀ w, 1 ≤ w → reducedPlanarCount w / 2 = Fintype.card (NonRingClass w) := by
    intro w hw
    rw [reduced_planar_double w hw, Nat.mul_div_right _ (by omega), Nat.card_eq_fintype_card]
  have hstep1 : n * Fintype.card (ReducedPlanarClass n) =
      (∑ x : ReducedPlanarClass n, (redCode x).count []) +
      ∑ x : ReducedPlanarClass n, ∑ w ∈ Finset.Icc 1 n,
        ∑ c : NonRingClass w, (redCode x).count (nonRingWord c) * w := by
    rw [← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Quot.inductionOn x fun d => ?_
    have := dots_eq_sum_reduced n d.1 d.2.1 (le_of_eq d.2.2)
    simpa [d.2.2, redCode] using this
  have hdot_le : ∀ x : ReducedPlanarClass n, (redCode x).count [] ≤ n := by
    intro x
    refine Quot.inductionOn x fun d => ?_
    change (code d.1).count [] ≤ n
    have hle := (replicate_le_iff_le_count ((code d.1).count []) [] (code d.1)).mpr le_rfl
    obtain ⟨r, hr, _⟩ := split_rep_dot hle
    have hdt := plane_dots hr
    simp only [dots, dots_repDiag, mul_one, d.2.2] at hdt
    omega
  have hdots_sum : (∑ x : ReducedPlanarClass n, (redCode x).count []) =
      ∑ k ∈ Finset.Icc 1 n, Fintype.card (ReducedPlanarClass (n - k)) := by
    have h1 : ∀ x : ReducedPlanarClass n,
        (redCode x).count [] = ∑ k ∈ Finset.Icc 1 n, if k ≤ (redCode x).count [] then 1 else 0 :=
      fun x => (sum_Icc_ite_le _ n (hdot_le x)).symm
    rw [Finset.sum_congr rfl fun x _ => h1 x]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [← Finset.card_filter]
    have hcard : (Finset.univ.filter fun x : ReducedPlanarClass n => k ≤ (redCode x).count []).card =
        Fintype.card { x : ReducedPlanarClass n // k ≤ (redCode x).count [] } :=
      (Fintype.card_subtype _).symm
    rw [hcard]
    refine Fintype.card_congr
      { toFun := fun x =>
          let d := x.1.out
          have hd : k ≤ (code d.1).count [] := by
            have := x.2; rw [← Quot.out_eq x.1] at this; exact this
          let r := (split_rep_dot ((replicate_le_iff_le_count k _ _).mpr hd)).choose
          have hr := (split_rep_dot ((replicate_le_iff_le_count k _ _).mpr hd)).choose_spec
          Quot.mk _ ⟨r, ((plane_reduced hr.1).mp d.2.1).2, by
            have hdt : dots d.1 = dots (join (repDiag k dot) r) := plane_dots hr.1
            have hd1 : dots d.1 = n := d.2.2
            simp only [dots, dots_repDiag, mul_one] at hdt
            omega⟩
        invFun := fun y =>
          ⟨Quot.liftOn y
            (fun r => Quot.mk _ ⟨join (repDiag k dot) r.1, ⟨reduced_repDiag trivial, r.2.1⟩, by
              simp only [dots, dots_repDiag, mul_one, r.2.2]; omega⟩)
            (fun r1 r2 hp => Quot.sound (Plane.add (.refl _) hp)),
            by
              refine Quot.inductionOn y fun r => ?_
              change k ≤ (code (join (repDiag k dot) r.1)).count []
              rw [code, code_repDiag_dot, Multiset.count_add, Multiset.count_replicate_self]
              omega⟩
        left_inv := fun x => by
          dsimp only
          apply Subtype.ext
          have hd : k ≤ (code x.1.out.1).count [] := by
            have := x.2; rw [← Quot.out_eq x.1] at this; exact this
          exact (quot_plane_eq_iff.mpr ((split_rep_dot ((replicate_le_iff_le_count k _ _).mpr hd)).choose_spec.1).symm).trans
            (Quot.out_eq x.1)
        right_inv := fun y => by
          refine Quot.inductionOn y fun r => ?_
          dsimp only
          set qd : ReducedPlanarClass n := Quot.mk _ ⟨join (repDiag k dot) r.1,
            ⟨reduced_repDiag trivial, r.2.1⟩, by simp only [dots, dots_repDiag, mul_one, r.2.2]; omega⟩
          have hp_out : Plane qd.out.1 (join (repDiag k dot) r.1) := quot_sub_plane_mk_out _
          have hcode_out : code qd.out.1 = Multiset.replicate k [] + code r.1 := by
            rw [(invariant hp_out).1, code, code_repDiag_dot]
          have hd : k ≤ (code qd.out.1).count [] := by
            rw [hcode_out, Multiset.count_add, Multiset.count_replicate_self]; omega
          apply Quot.sound
          rw [plane_iff_code, (split_rep_dot ((replicate_le_iff_le_count k _ _).mpr hd)).choose_spec.2,
            hcode_out, add_comm, add_tsub_cancel_right] }
  have hring_le : ∀ (x : ReducedPlanarClass n) (w : ℕ) (hw : 1 ≤ w) (c : NonRingClass w),
      (redCode x).count (nonRingWord c) ≤ n := by
    intro x w hw c
    rcases c with ⟨c, hc⟩
    refine Quot.inductionOn x (fun d => Quot.inductionOn c (fun dc _ => ?_) hc)
    change (code d.1).count (0 :: word (code dc.1)) ≤ n
    have hle := (replicate_le_iff_le_count ((code d.1).count (0 :: word (code dc.1))) _ _).mpr le_rfl
    obtain ⟨r, hr, _⟩ := split_rep hle
    have hd := plane_dots hr
    simp only [dots, dots_repDiag, dc.2.2, d.2.2] at hd
    nlinarith
  have hrings_sum :
      (∑ x : ReducedPlanarClass n, ∑ w ∈ Finset.Icc 1 n,
        ∑ c : NonRingClass w, (redCode x).count (nonRingWord c) * w) =
      ∑ w ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n / w),
        w * Fintype.card (NonRingClass w) * Fintype.card (ReducedPlanarClass (n - k * w)) := by
    have h1 : ∀ (x : ReducedPlanarClass n) (w : ℕ), w ∈ Finset.Icc 1 n →
        ∀ c : NonRingClass w,
          (redCode x).count (nonRingWord c) * w =
            ∑ k ∈ Finset.Icc 1 n, if k ≤ (redCode x).count (nonRingWord c) then w else 0 := by
      intro x w hw c
      have hsum := sum_Icc_ite_le _ n (hring_le x w (Finset.mem_Icc.mp hw).1 c)
      conv_lhs => rw [← hsum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
    have hstep : (∑ x : ReducedPlanarClass n, ∑ c : NonRingClass w,
        (redCode x).count (nonRingWord c) * w) =
        ∑ k ∈ Finset.Icc 1 n, ∑ c : NonRingClass w, ∑ x : ReducedPlanarClass n,
          if k ≤ (redCode x).count (nonRingWord c) then w else 0 := by
      have ha : (∑ x : ReducedPlanarClass n, ∑ c : NonRingClass w,
          (redCode x).count (nonRingWord c) * w) =
          ∑ x : ReducedPlanarClass n, ∑ c : NonRingClass w, ∑ k ∈ Finset.Icc 1 n,
            if k ≤ (redCode x).count (nonRingWord c) then w else 0 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => h1 x w hw c
      rw [ha, Finset.sum_comm]
      trans (∑ c : NonRingClass w, ∑ k ∈ Finset.Icc 1 n, ∑ x : ReducedPlanarClass n,
          if k ≤ (redCode x).count (nonRingWord c) then w else 0)
      · exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hstep]
    have hsub : Finset.Icc 1 (n / w) ⊆ Finset.Icc 1 n := by
      intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1, le_trans hk.2 (Nat.div_le_self n w)⟩
    have hfiber : ∀ k ∈ Finset.Icc 1 n, ∀ c : NonRingClass w,
        (∑ x : ReducedPlanarClass n, if k ≤ (redCode x).count (nonRingWord c) then w else 0) =
        if k * w ≤ n then w * Fintype.card (ReducedPlanarClass (n - k * w)) else 0 := by
      intro k hk c
      by_cases hfit : k * w ≤ n
      · rw [if_pos hfit, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          smul_eq_mul, mul_comm, ← Fintype.card_subtype, card_reduced_ring_ge n w k hw1 c hfit]
      · rw [if_neg hfit]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [if_neg]
        intro hkx
        apply hfit
        rcases c with ⟨c, hc⟩
        refine Quot.inductionOn x (fun d => Quot.inductionOn c (fun dc _ h => ?_) hc) hkx
        have hle := (replicate_le_iff_le_count k _ _).mpr h
        obtain ⟨r, hr, _⟩ := split_rep hle
        have hd := plane_dots hr
        simp only [dots, dots_repDiag, dc.2.2, d.2.2] at hd
        omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkw : k * w ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp (Finset.mem_Icc.mp hk).2
      have hsumc : (∑ c : NonRingClass w, ∑ x : ReducedPlanarClass n,
          if k ≤ (redCode x).count (nonRingWord c) then w else 0) =
          ∑ _c : NonRingClass w, w * Fintype.card (ReducedPlanarClass (n - k * w)) :=
        Finset.sum_congr rfl fun c _ => by rw [hfiber k (hsub hk) c, if_pos hkw]
      rw [hsumc, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      ring
    · intro k hk hk_not
      have hnot : ¬ k * w ≤ n := by
        intro hle
        apply hk_not
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Nat.le_div_iff_mul_le (by omega)).mpr hle⟩
      refine Finset.sum_eq_zero fun c _ => by rw [hfiber k hk c, if_neg hnot]
  have hsplit_n :
      (∑ w ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 (n / w),
        w * Fintype.card (NonRingClass w) * Fintype.card (ReducedPlanarClass (n - k * w))) =
      n * Fintype.card (NonRingClass n) +
      ∑ w ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Icc 1 (n / w),
        w * Fintype.card (NonRingClass w) * Fintype.card (ReducedPlanarClass (n - k * w)) := by
    have hIcc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    congr 1
    have hdiv : n / n = 1 := Nat.div_self (by omega)
    rw [hdiv]
    have h0 : Fintype.card (ReducedPlanarClass 0) = 1 := by
      rw [← Nat.card_eq_fintype_card]; exact base_reduced_zero.1
    simp [h0]
  have hdbl : Fintype.card (ReducedPlanarClass n) = 2 * Fintype.card (NonRingClass n) := by
    simpa [reducedPlanarCount, Nat.card_eq_fintype_card] using reduced_planar_double n hn
  have hall : n * (2 * Fintype.card (NonRingClass n)) =
      (∑ k ∈ Finset.Icc 1 n, Fintype.card (ReducedPlanarClass (n - k))) +
      (n * Fintype.card (NonRingClass n) +
        ∑ w ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Icc 1 (n / w),
          w * Fintype.card (NonRingClass w) * Fintype.card (ReducedPlanarClass (n - k * w))) := by
    rw [← hdbl, hstep1, hdots_sum, hrings_sum, hsplit_n]
  have hrhs1 : (∑ k ∈ Finset.Icc 1 n, reducedPlanarCount (n - k)) =
      ∑ k ∈ Finset.Icc 1 n, Fintype.card (ReducedPlanarClass (n - k)) :=
    Finset.sum_congr rfl fun k _ => by simp [reducedPlanarCount, Nat.card_eq_fintype_card]
  have hrhs2 : (∑ w ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Icc 1 (n / w),
        w * (reducedPlanarCount w / 2) * reducedPlanarCount (n - k * w)) =
      ∑ w ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Icc 1 (n / w),
        w * Fintype.card (NonRingClass w) * Fintype.card (ReducedPlanarClass (n - k * w)) :=
    Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun k _ => by
      rw [hbn w (Finset.mem_Ico.mp hw).1]
      simp [reducedPlanarCount, Nat.card_eq_fintype_card]
  rw [hbn n hn, hrhs1, hrhs2]
  linarith

/-! Part 7: Unified Centroid Theorem for Spherical Equivalence Classes -/

structure CentroidSystem where
  R : Diagram → Prop
  B : Diagram → Prop
  W : Diagram → ℕ
  R_same : ∀ {a b}, Same true a b → R a → R b
  B_plane : ∀ {a b}, Plane a b → B a → B b
  W_plane : ∀ {a b}, Plane a b → W a = W b
  W_join_ring : ∀ u v, W (join (ring u) v) = W u + W v
  R_split : ∀ {a u v}, R a → Plane a (join (ring u) v) → B u ∧ B v
  B_pos : ∀ {u}, B u → 1 ≤ W u
  R_two_rings : ∀ {a c1 c2 r}, R a →
    Plane a (join (ring c1) (join (ring c2) r)) → W c1 + W c2 < W a

namespace CentroidSystem

lemma W_same (cs : CentroidSystem) {a b : Diagram} (h : Same true a b) : cs.W a = cs.W b := by
  induction h with
  | flat e => exact cs.W_plane e
  | infinity u v _ => rw [cs.W_join_ring, cs.W_join_ring, add_comm]
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma split_two_rings {a u1 v1 u2 v2 : Diagram}
    (h1 : Plane a (join (ring u1) v1)) (h2 : Plane a (join (ring u2) v2))
    (hne : ¬ Plane u1 u2) :
    ∃ r, Plane a (join (ring u1) (join (ring u2) r)) := by
  have hc1 := (invariant h1).1
  have hc2 := (invariant h2).1
  have hmem2 : (0 :: word (code u2)) ∈ code a := by
    rw [hc2, code, code, circle]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
  have hneq : (0 :: word (code u2)) ≠ (0 :: word (code u1)) := by
    intro heq
    apply hne
    have hw : word (code u2) = word (code u1) := by simpa using heq
    exact plane_iff_code.mpr (word_inj hw).symm
  have hmemv1 : (0 :: word (code u2)) ∈ code v1 := by
    rw [hc1, code, code, circle, Multiset.mem_add, Multiset.mem_singleton] at hmem2
    exact hmem2.resolve_left hneq
  have hle : circle (code u2) ≤ code v1 := by
    rw [circle, Multiset.singleton_le]; exact hmemv1
  have hv1 : code v1 = code (ring u2) + (code v1 - circle (code u2)) := by
    rw [code, add_comm, tsub_add_cancel_of_le hle]
  obtain ⟨r, hr, _⟩ := split_code (ring u2) v1 _ hv1
  exact ⟨r, h1.trans (Plane.add (.refl _) hr)⟩

lemma unique_large_child (cs : CentroidSystem) {a u1 v1 u2 v2 : Diagram}
    (ha : cs.R a) (h1 : Plane a (join (ring u1) v1)) (h2 : Plane a (join (ring u2) v2))
    (hw1 : cs.W a ≤ 2 * cs.W u1) (hw2 : cs.W a ≤ 2 * cs.W u2) :
    Plane u1 u2 ∧ Plane v1 v2 := by
  have hu : Plane u1 u2 := by
    by_contra hne
    obtain ⟨r, hr⟩ := split_two_rings h1 h2 hne
    have hlt := cs.R_two_rings ha hr
    omega
  have hv : Plane v1 v2 := by
    have hc := (invariant (h1.symm.trans h2)).1
    simp only [code, circle, (invariant hu).1] at hc
    exact plane_iff_code.mpr (add_left_cancel hc)
  exact ⟨hu, hv⟩

noncomputable def heavyWeight (cs : CentroidSystem) (a : Diagram) : ℕ := by
  classical
  exact if h : ∃ u v, Plane a (join (ring u) v) ∧ cs.W a < 2 * cs.W u then
    cs.W h.choose
  else 0

lemma heavyWeight_plane (cs : CentroidSystem) {a b : Diagram} (h : Plane a b) (ha : cs.R a) :
    cs.heavyWeight a = cs.heavyWeight b := by
  classical
  have hb : cs.R b := cs.R_same (.flat h) ha
  have hiff : (∃ u v, Plane a (join (ring u) v) ∧ cs.W a < 2 * cs.W u) ↔
      (∃ u v, Plane b (join (ring u) v) ∧ cs.W b < 2 * cs.W u) := by
    constructor <;> rintro ⟨u, v, hp, hw⟩
    · exact ⟨u, v, h.symm.trans hp, cs.W_plane h ▸ hw⟩
    · exact ⟨u, v, h.trans hp, (cs.W_plane h).symm ▸ hw⟩
  simp only [heavyWeight]
  by_cases h1 : ∃ u v, Plane a (join (ring u) v) ∧ cs.W a < 2 * cs.W u
  · have h2 := hiff.mp h1
    simp only [dif_pos h1, dif_pos h2]
    obtain ⟨v1, hp1, hw1⟩ := h1.choose_spec
    obtain ⟨v2, hp2, hw2⟩ := h2.choose_spec
    have ⟨hu, _⟩ := cs.unique_large_child ha hp1 (h.trans hp2) (le_of_lt hw1)
      (le_of_lt (by rw [cs.W_plane h]; exact hw2))
    exact cs.W_plane hu
  · have h2 : ¬ ∃ u v, Plane b (join (ring u) v) ∧ cs.W b < 2 * cs.W u := mt hiff.mpr h1
    simp only [dif_neg h1, dif_neg h2]

lemma heavyWeight_eq (cs : CentroidSystem) {a u v : Diagram} (ha : cs.R a)
    (hp : Plane a (join (ring u) v)) (hw : cs.W a < 2 * cs.W u) :
    cs.heavyWeight a = cs.W u := by
  classical
  have hex : ∃ u' v', Plane a (join (ring u') v') ∧ cs.W a < 2 * cs.W u' := ⟨u, v, hp, hw⟩
  simp only [heavyWeight, dif_pos hex]
  obtain ⟨v', hp', hw'⟩ := hex.choose_spec
  exact cs.W_plane (cs.unique_large_child ha hp' hp (le_of_lt hw') (le_of_lt hw)).1

lemma heavyWeight_step_lt (cs : CentroidSystem) {a u v : Diagram} (ha : cs.R a)
    (hp : Plane a (join (ring u) v)) (hw : cs.W a < 2 * cs.W u) :
    cs.heavyWeight (join (ring v) u) < cs.heavyWeight a := by
  classical
  rw [cs.heavyWeight_eq ha hp hw]
  have ha' : cs.R (join (ring v) u) :=
    cs.R_same ((Same.flat hp).trans (Same.infinity u v rfl)) ha
  have hwa : cs.W a = cs.W u + cs.W v := (cs.W_plane hp).trans (cs.W_join_ring u v)
  have hwa' : cs.W (join (ring v) u) = cs.W v + cs.W u := cs.W_join_ring v u
  have hbu : 1 ≤ cs.W u := cs.B_pos (cs.R_split ha hp).1
  simp only [heavyWeight]
  split_ifs with h'
  · obtain ⟨w, hpw, hww⟩ := h'.choose_spec
    have hne : ¬ Plane v h'.choose := by
      intro hveq
      have := cs.W_plane hveq
      omega
    obtain ⟨r, hr⟩ := split_two_rings (Plane.refl (join (ring v) u)) hpw hne
    have hlt := cs.R_two_rings ha' hr
    omega
  · omega

open Classical in
noncomputable def centroidClass (cs : CentroidSystem) (a : Diagram) : Finset (List ℕ) :=
  if ha : cs.R a then
    if h1 : ∃ u v, Plane a (join (ring u) v) ∧ cs.W a < 2 * cs.W u then
      cs.centroidClass (join (ring h1.choose_spec.choose) h1.choose)
    else if h2 : ∃ u v, Plane a (join (ring u) v) ∧ cs.W a = 2 * cs.W u then
      {word (code (join (ring h2.choose) h2.choose_spec.choose)),
       word (code (join (ring h2.choose_spec.choose) h2.choose))}
    else
      {word (code a)}
  else ∅
termination_by cs.heavyWeight a
decreasing_by
  exact cs.heavyWeight_step_lt ha h1.choose_spec.choose_spec.1 h1.choose_spec.choose_spec.2

lemma centroidClass_plane (cs : CentroidSystem) :
    ∀ k a b, cs.heavyWeight a = k → Plane a b → cs.centroidClass a = cs.centroidClass b := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b hk hp
    by_cases ha : cs.R a
    · have hb : cs.R b := cs.R_same (.flat hp) ha
      have hiff1 : (∃ u v, Plane a (join (ring u) v) ∧ cs.W a < 2 * cs.W u) ↔
          (∃ u v, Plane b (join (ring u) v) ∧ cs.W b < 2 * cs.W u) := by
        constructor <;> rintro ⟨u, v, h, hw⟩
        · exact ⟨u, v, hp.symm.trans h, cs.W_plane hp ▸ hw⟩
        · exact ⟨u, v, hp.trans h, (cs.W_plane hp).symm ▸ hw⟩
      have hiff2 : (∃ u v, Plane a (join (ring u) v) ∧ cs.W a = 2 * cs.W u) ↔
          (∃ u v, Plane b (join (ring u) v) ∧ cs.W b = 2 * cs.W u) := by
        constructor <;> rintro ⟨u, v, h, hw⟩
        · exact ⟨u, v, hp.symm.trans h, cs.W_plane hp ▸ hw⟩
        · exact ⟨u, v, hp.trans h, (cs.W_plane hp).symm ▸ hw⟩
      rw [centroidClass, centroidClass]
      simp only [dif_pos ha, dif_pos hb]
      by_cases h1 : ∃ u v, Plane a (join (ring u) v) ∧ cs.W a < 2 * cs.W u
      · have h1' := hiff1.mp h1
        simp only [dif_pos h1, dif_pos h1']
        obtain ⟨hp1, hw1⟩ := h1.choose_spec.choose_spec
        obtain ⟨hp1', hw1'⟩ := h1'.choose_spec.choose_spec
        have ⟨hu, hv⟩ := cs.unique_large_child ha hp1 (hp.trans hp1') (le_of_lt hw1)
          (le_of_lt (by rw [cs.W_plane hp]; exact hw1'))
        have hlt := cs.heavyWeight_step_lt ha hp1 hw1
        exact ih _ (hk ▸ hlt) _ _ rfl (Plane.add (Plane.wrap hv) hu)
      · have h1' : ¬ ∃ u v, Plane b (join (ring u) v) ∧ cs.W b < 2 * cs.W u := mt hiff1.mpr h1
        simp only [dif_neg h1, dif_neg h1']
        by_cases h2 : ∃ u v, Plane a (join (ring u) v) ∧ cs.W a = 2 * cs.W u
        · have h2' := hiff2.mp h2
          simp only [dif_pos h2, dif_pos h2']
          obtain ⟨hp2, hw2⟩ := h2.choose_spec.choose_spec
          obtain ⟨hp2', hw2'⟩ := h2'.choose_spec.choose_spec
          have ⟨hu, hv⟩ := cs.unique_large_child ha hp2 (hp.trans hp2') (le_of_eq hw2)
            (le_of_eq (by rw [cs.W_plane hp]; exact hw2'))
          have hc1 := (invariant (Plane.add (Plane.wrap hu) hv)).1
          have hc2 := (invariant (Plane.add (Plane.wrap hv) hu)).1
          simp only [hc1, hc2]
        · have h2' : ¬ ∃ u v, Plane b (join (ring u) v) ∧ cs.W b = 2 * cs.W u := mt hiff2.mpr h2
          simp only [dif_neg h2, dif_neg h2', (invariant hp).1]
    · have hb : ¬ cs.R b := fun h => ha (cs.R_same (.flat hp.symm) h)
      rw [centroidClass, centroidClass, dif_neg ha, dif_neg hb]

lemma centroidClass_heavy (cs : CentroidSystem) {a u v : Diagram} (ha : cs.R a)
    (hp : Plane a (join (ring u) v)) (hw : cs.W a < 2 * cs.W u) :
    cs.centroidClass a = cs.centroidClass (join (ring v) u) := by
  classical
  have h1 : ∃ u' v', Plane a (join (ring u') v') ∧ cs.W a < 2 * cs.W u' := ⟨u, v, hp, hw⟩
  conv_lhs => rw [centroidClass, dif_pos ha, dif_pos h1]
  obtain ⟨hp1, hw1⟩ := h1.choose_spec.choose_spec
  have ⟨hu, hv⟩ := cs.unique_large_child ha hp1 hp (le_of_lt hw1) (le_of_lt hw)
  exact cs.centroidClass_plane _ _ _ rfl (Plane.add (Plane.wrap hv) hu)

lemma centroidClass_half (cs : CentroidSystem) {a u v : Diagram} (ha : cs.R a)
    (hp : Plane a (join (ring u) v)) (hw : cs.W a = 2 * cs.W u) :
    cs.centroidClass a = {word (code (join (ring u) v)), word (code (join (ring v) u))} := by
  classical
  have hno1 : ¬ ∃ u' v', Plane a (join (ring u') v') ∧ cs.W a < 2 * cs.W u' := by
    rintro ⟨u', v', hp', hw'⟩
    have ⟨hu, _⟩ := cs.unique_large_child ha hp hp' (le_of_eq hw) (le_of_lt hw')
    have := cs.W_plane hu
    omega
  have h2 : ∃ u' v', Plane a (join (ring u') v') ∧ cs.W a = 2 * cs.W u' := ⟨u, v, hp, hw⟩
  rw [centroidClass, dif_pos ha, dif_neg hno1, dif_pos h2]
  obtain ⟨hp2, hw2⟩ := h2.choose_spec.choose_spec
  have ⟨hu, hv⟩ := cs.unique_large_child ha hp2 hp (le_of_eq hw2) (le_of_eq hw)
  have hc1 := (invariant (Plane.add (Plane.wrap hu) hv)).1
  have hc2 := (invariant (Plane.add (Plane.wrap hv) hu)).1
  simp only [hc1, hc2]

lemma centroidClass_strict (cs : CentroidSystem) {a : Diagram} (ha : cs.R a)
    (hno : ∀ u v, Plane a (join (ring u) v) → 2 * cs.W u < cs.W a) :
    cs.centroidClass a = {word (code a)} := by
  classical
  have hno1 : ¬ ∃ u v, Plane a (join (ring u) v) ∧ cs.W a < 2 * cs.W u := by
    rintro ⟨u, v, hp, hw⟩; have := hno u v hp; omega
  have hno2 : ¬ ∃ u v, Plane a (join (ring u) v) ∧ cs.W a = 2 * cs.W u := by
    rintro ⟨u, v, hp, hw⟩; have := hno u v hp; omega
  rw [centroidClass, dif_pos ha, dif_neg hno1, dif_neg hno2]

lemma centroidClass_same (cs : CentroidSystem) {a b : Diagram} (h : Same true a b) :
    cs.centroidClass a = cs.centroidClass b := by
  induction h with
  | flat hp => exact cs.centroidClass_plane _ _ _ rfl hp
  | infinity u v _ =>
    by_cases ha : cs.R (join (ring u) v)
    · have hb : cs.R (join (ring v) u) := cs.R_same (Same.infinity u v rfl) ha
      have hwa := cs.W_join_ring u v
      have hwb := cs.W_join_ring v u
      rcases lt_trichotomy (cs.W v) (cs.W u) with hlt | heq | hgt
      · exact cs.centroidClass_heavy ha (Plane.refl _) (by omega)
      · rw [cs.centroidClass_half ha (Plane.refl _) (by omega),
          cs.centroidClass_half hb (Plane.refl _) (by omega), Finset.pair_comm]
      · exact (cs.centroidClass_heavy hb (Plane.refl _) (by omega)).symm
    · have hb : ¬ cs.R (join (ring v) u) := fun h => ha (cs.R_same (Same.infinity v u rfl) h)
      rw [centroidClass, centroidClass, dif_neg ha, dif_neg hb]
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma exists_centroid (cs : CentroidSystem) :
    ∀ k a, cs.heavyWeight a = k → cs.R a →
      ∃ b, Same true a b ∧ ¬ ∃ u v, Plane b (join (ring u) v) ∧ cs.W b < 2 * cs.W u := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a hk ha
    by_cases h1 : ∃ u v, Plane a (join (ring u) v) ∧ cs.W a < 2 * cs.W u
    · obtain ⟨u, v, hp, hw⟩ := h1
      have hlt := cs.heavyWeight_step_lt ha hp hw
      have ha' : cs.R (join (ring v) u) :=
        cs.R_same ((Same.flat hp).trans (Same.infinity u v rfl)) ha
      obtain ⟨b, hb, hnb⟩ := ih _ (hk ▸ hlt) _ rfl ha'
      exact ⟨b, ((Same.flat hp).trans (Same.infinity u v rfl)).trans hb, hnb⟩
    · exact ⟨a, .flat (.refl a), h1⟩

abbrev AllPlanar := Quot Plane

def joinRing : AllPlanar → AllPlanar → AllPlanar :=
  Quot.lift₂ (fun u v => Quot.mk Plane (join (ring u) v))
    (fun _ _ _ h => Quot.sound (Plane.add (.refl _) h))
    (fun _ _ _ h => Quot.sound (Plane.add (Plane.wrap h) (.refl _)))

def Bq (cs : CentroidSystem) : AllPlanar → Prop :=
  Quot.lift cs.B (fun _ _ h => propext ⟨cs.B_plane h, cs.B_plane h.symm⟩)

def Wq (cs : CentroidSystem) : AllPlanar → ℕ :=
  Quot.lift cs.W (fun _ _ h => cs.W_plane h)

abbrev PairSet (cs : CentroidSystem) (P : Diagram → Prop)
    (hP_same : ∀ {a b}, Same true a b → P a → P b) :=
  { p : AllPlanar × AllPlanar //
    cs.Bq p.1 ∧ cs.Bq p.2 ∧
    Quot.lift P (fun _ _ h => propext ⟨hP_same (.flat h), hP_same (.flat h.symm)⟩)
      (joinRing p.1 p.2) }

abbrev DiagSet (cs : CentroidSystem) (P : Diagram → Prop)
    (hP_same : ∀ {a b}, Same true a b → P a → P b) :=
  { u : AllPlanar //
    cs.Bq u ∧
    Quot.lift P (fun _ _ h => propext ⟨hP_same (.flat h), hP_same (.flat h.symm)⟩)
      (joinRing u u) }

lemma pairs_split_card (cs : CentroidSystem) (P : Diagram → Prop)
    (hP_same : ∀ {a b}, Same true a b → P a → P b)
    (hfinPairs : Finite (PairSet cs P hP_same)) :
    let Pairs := PairSet cs P hP_same
    Nat.card Pairs =
      2 * Nat.card { p : Pairs // cs.Wq p.1.2 < cs.Wq p.1.1 } +
      Nat.card { p : Pairs // cs.Wq p.1.1 = cs.Wq p.1.2 ∧ p.1.1 ≠ p.1.2 } +
      Nat.card (DiagSet cs P hP_same) := by
  classical
  intro Pairs
  haveI : Fintype Pairs := Fintype.ofFinite Pairs
  have : Finite (DiagSet cs P hP_same) :=
    Finite.of_injective (fun u : DiagSet cs P hP_same => (⟨(u.1, u.1), u.2.1, u.2.1, u.2.2⟩ : Pairs))
      (fun u1 u2 h => Subtype.ext (congrArg (fun p => p.1.1) h))
  haveI : Fintype (DiagSet cs P hP_same) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  let PairsGT := { p : Pairs // cs.Wq p.1.2 < cs.Wq p.1.1 }
  let PairsLT := { p : Pairs // cs.Wq p.1.1 < cs.Wq p.1.2 }
  let PairsOff := { p : Pairs // cs.Wq p.1.1 = cs.Wq p.1.2 ∧ p.1.1 ≠ p.1.2 }
  let PairsDiag := { p : Pairs // cs.Wq p.1.1 = cs.Wq p.1.2 ∧ p.1.1 = p.1.2 }
  have hgt_lt : Fintype.card PairsGT = Fintype.card PairsLT := by
    refine Fintype.card_congr
      { toFun := fun p =>
          ⟨⟨(p.1.1.2, p.1.1.1), p.1.2.2.1, p.1.2.1, by
            have hp := p.1.2.2.2
            refine Quot.inductionOn p.1.1.1 (fun u0 => Quot.inductionOn p.1.1.2 (fun v0 hp0 => ?_)) hp
            exact hP_same (Same.infinity u0 v0 rfl) hp0⟩, p.2⟩
        invFun := fun p =>
          ⟨⟨(p.1.1.2, p.1.1.1), p.1.2.2.1, p.1.2.1, by
            have hp := p.1.2.2.2
            refine Quot.inductionOn p.1.1.1 (fun u0 => Quot.inductionOn p.1.1.2 (fun v0 hp0 => ?_)) hp
            exact hP_same (Same.infinity u0 v0 rfl) hp0⟩, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hdiag : Fintype.card PairsDiag = Fintype.card (DiagSet cs P hP_same) := by
    refine Fintype.card_congr
      { toFun := fun p => ⟨p.1.1.1, p.1.2.1, by
          have := p.1.2.2.2; rw [← p.2.2] at this; exact this⟩
        invFun := fun u => ⟨⟨(u.1, u.1), u.2.1, u.2.1, u.2.2⟩, rfl, rfl⟩
        left_inv := fun ⟨⟨⟨u, v⟩, _⟩, _, heq⟩ => by
          dsimp only at heq ⊢
          apply Subtype.ext; apply Subtype.ext; exact Prod.ext rfl heq
        right_inv := fun _ => rfl }
  have h1 := card_subtype_add_compl (fun p : Pairs => cs.Wq p.1.2 < cs.Wq p.1.1)
  have h2 : Fintype.card { p : Pairs // ¬ cs.Wq p.1.2 < cs.Wq p.1.1 } =
      Fintype.card PairsLT + Fintype.card { p : Pairs // cs.Wq p.1.1 = cs.Wq p.1.2 } := by
    have e : { p : Pairs // ¬ cs.Wq p.1.2 < cs.Wq p.1.1 } ≃
        PairsLT ⊕ { p : Pairs // cs.Wq p.1.1 = cs.Wq p.1.2 } :=
      { toFun := fun ⟨p, hp⟩ =>
          if h : cs.Wq p.1.1 < cs.Wq p.1.2 then Sum.inl ⟨p, h⟩
          else Sum.inr ⟨p, by omega⟩
        invFun := fun s => match s with
          | Sum.inl ⟨p, h⟩ => ⟨p, by omega⟩
          | Sum.inr ⟨p, h⟩ => ⟨p, by omega⟩
        left_inv := fun ⟨p, hp⟩ => by dsimp only; split_ifs <;> rfl
        right_inv := fun s => by
          rcases s with ⟨p, h⟩ | ⟨p, h⟩
          · dsimp only; simp [h]
          · dsimp only
            have hnot : ¬ cs.Wq p.1.1 < cs.Wq p.1.2 := by omega
            simp [hnot] }
    simpa using Fintype.card_congr e
  have h3 : Fintype.card { p : Pairs // cs.Wq p.1.1 = cs.Wq p.1.2 } =
      Fintype.card PairsOff + Fintype.card PairsDiag := by
    have e : { p : Pairs // cs.Wq p.1.1 = cs.Wq p.1.2 } ≃ PairsOff ⊕ PairsDiag :=
      { toFun := fun ⟨p, hp⟩ =>
          if h : p.1.1 = p.1.2 then Sum.inr ⟨p, hp, h⟩ else Sum.inl ⟨p, hp, h⟩
        invFun := fun s => match s with
          | Sum.inl ⟨p, h1, _⟩ => ⟨p, h1⟩
          | Sum.inr ⟨p, h1, _⟩ => ⟨p, h1⟩
        left_inv := fun ⟨p, hp⟩ => by dsimp only; split_ifs <;> rfl
        right_inv := fun s => by
          rcases s with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
          · dsimp only; simp [h2]
          · dsimp only; simp [h2] }
    simpa using Fintype.card_congr e
  change Fintype.card PairsGT + Fintype.card { p : Pairs // ¬ cs.Wq p.1.2 < cs.Wq p.1.1 } =
    Fintype.card Pairs at h1
  dsimp only [PairsGT, PairsLT, PairsOff, PairsDiag] at hgt_lt hdiag h1 h2 h3 ⊢
  omega

abbrev VSet (P : Diagram → Prop) :=
  Quot (fun a b : { d : Diagram // P d } => Plane a.1 b.1)

abbrev USet (P : Diagram → Prop) :=
  Quot (fun a b : { d : Diagram // P d } => Same true a.1 b.1)

def isHeavyV (cs : CentroidSystem) {P : Diagram → Prop} : VSet P → Prop :=
  Quot.lift
    (fun a => ∃ u v, Plane a.1 (join (ring u) v) ∧ cs.W a.1 < 2 * cs.W u)
    (fun _ _ h => propext ⟨fun ⟨u, v, hp, hw⟩ => ⟨u, v, h.symm.trans hp, by rw [← cs.W_plane h]; exact hw⟩,
      fun ⟨u, v, hp, hw⟩ => ⟨u, v, h.trans hp, by rw [cs.W_plane h]; exact hw⟩⟩)

def isHalfV (cs : CentroidSystem) {P : Diagram → Prop} : VSet P → Prop :=
  Quot.lift
    (fun a => ∃ u v, Plane a.1 (join (ring u) v) ∧ cs.W a.1 = 2 * cs.W u)
    (fun _ _ h => propext ⟨fun ⟨u, v, hp, hw⟩ => ⟨u, v, h.symm.trans hp, by rw [← cs.W_plane h]; exact hw⟩,
      fun ⟨u, v, hp, hw⟩ => ⟨u, v, h.trans hp, by rw [cs.W_plane h]; exact hw⟩⟩)

def isDiagV {P : Diagram → Prop} : VSet P → Prop :=
  Quot.lift
    (fun a => ∃ u, Plane a.1 (join (ring u) u))
    (fun _ _ h => propext ⟨fun ⟨u, hp⟩ => ⟨u, h.symm.trans hp⟩, fun ⟨u, hp⟩ => ⟨u, h.trans hp⟩⟩)

def isOffV (cs : CentroidSystem) {P : Diagram → Prop} (x : VSet P) : Prop :=
  cs.isHalfV x ∧ ¬ isDiagV x

def isStrictV (cs : CentroidSystem) {P : Diagram → Prop} (x : VSet P) : Prop :=
  ¬ cs.isHeavyV x ∧ ¬ cs.isHalfV x

noncomputable def pairToV (cs : CentroidSystem) {P : Diagram → Prop}
    {hP_same : ∀ {a b}, Same true a b → P a → P b}
    (p : PairSet cs P hP_same) : VSet P :=
  Quot.mk _ ⟨join (ring p.1.1.out) p.1.2.out, by
    have hp := p.2.2.2
    rw [← Quot.out_eq p.1.1, ← Quot.out_eq p.1.2] at hp
    exact hp⟩

lemma pairToV_mk (cs : CentroidSystem) {P : Diagram → Prop}
    {hP_same : ∀ {a b}, Same true a b → P a → P b}
    (u v : Diagram) (hbu : cs.B u) (hbv : cs.B v) (hp : P (join (ring u) v)) :
    cs.pairToV (hP_same := hP_same) ⟨(Quot.mk Plane u, Quot.mk Plane v), hbu, hbv, hp⟩ =
      Quot.mk _ ⟨join (ring u) v, hp⟩ :=
  Quot.sound (Plane.add (Plane.wrap (quot_plane_mk_out u)) (quot_plane_mk_out v))

lemma card_heavy_eq (cs : CentroidSystem) (P : Diagram → Prop)
    (hP_same : ∀ {a b}, Same true a b → P a → P b) (hP_R : ∀ {a}, P a → cs.R a) :
    Nat.card { p : PairSet cs P hP_same // cs.Wq p.1.2 < cs.Wq p.1.1 } =
      Nat.card { x : VSet P // cs.isHeavyV x } := by
  refine Nat.card_congr
    { toFun := fun ⟨p, hlt⟩ => ⟨cs.pairToV p, by
        have hlt' : cs.W p.1.2.out < cs.W p.1.1.out := by
          have := hlt; rw [← Quot.out_eq p.1.1, ← Quot.out_eq p.1.2] at this; exact this
        exact ⟨p.1.1.out, p.1.2.out, Plane.refl _, by rw [cs.W_join_ring]; omega⟩⟩
      invFun := fun ⟨x, hx⟩ =>
        have ha : ∃ u v, Plane x.out.1 (join (ring u) v) ∧ cs.W x.out.1 < 2 * cs.W u := by
          have := hx; rw [← Quot.out_eq x] at this; exact this
        have hspec := ha.choose_spec.choose_spec
        have hsp := cs.R_split (hP_R x.out.2) hspec.1
        have hpuv : P (join (ring ha.choose) ha.choose_spec.choose) := hP_same (.flat hspec.1) x.out.2
        have hlt : cs.W ha.choose_spec.choose < cs.W ha.choose := by
          have h1 := (cs.W_plane hspec.1).trans (cs.W_join_ring ha.choose ha.choose_spec.choose)
          have h2 := hspec.2
          omega
        ⟨⟨(Quot.mk Plane ha.choose, Quot.mk Plane ha.choose_spec.choose), hsp.1, hsp.2, hpuv⟩, hlt⟩
      left_inv := fun ⟨p, hlt⟩ => by
        apply Subtype.ext; apply Subtype.ext
        dsimp only
        have hp0 : P (join (ring p.1.1.out) p.1.2.out) := by
          have := p.2.2.2; rw [← Quot.out_eq p.1.1, ← Quot.out_eq p.1.2] at this; exact this
        have hlt0 : cs.W p.1.2.out < cs.W p.1.1.out := by
          have := hlt; rw [← Quot.out_eq p.1.1, ← Quot.out_eq p.1.2] at this; exact this
        have hy_out : Plane (cs.pairToV p).out.1 (join (ring p.1.1.out) p.1.2.out) :=
          quot_sub_plane_mk_out ⟨join (ring p.1.1.out) p.1.2.out, hp0⟩
        have ha : ∃ u' v', Plane (cs.pairToV p).out.1 (join (ring u') v') ∧
            cs.W (cs.pairToV p).out.1 < 2 * cs.W u' :=
          ⟨p.1.1.out, p.1.2.out, hy_out, by rw [cs.W_plane hy_out, cs.W_join_ring]; omega⟩
        have hspec := ha.choose_spec.choose_spec
        have ⟨hu, hv⟩ := cs.unique_large_child (hP_R (cs.pairToV p).out.2) hspec.1 hy_out
          (le_of_lt hspec.2)
          (le_of_lt (by rw [cs.W_plane hy_out, cs.W_join_ring]; omega))
        exact Prod.ext ((Quot.sound hu).trans (Quot.out_eq p.1.1))
          ((Quot.sound hv).trans (Quot.out_eq p.1.2))
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        dsimp only
        have ha : ∃ u v, Plane x.out.1 (join (ring u) v) ∧ cs.W x.out.1 < 2 * cs.W u := by
          have := hx; rw [← Quot.out_eq x] at this; exact this
        have hspec := ha.choose_spec.choose_spec
        have hsp := cs.R_split (hP_R x.out.2) hspec.1
        have hpuv : P (join (ring ha.choose) ha.choose_spec.choose) := hP_same (.flat hspec.1) x.out.2
        exact (cs.pairToV_mk (hP_same := hP_same) ha.choose ha.choose_spec.choose hsp.1 hsp.2 hpuv).trans
          ((quot_plane_eq_iff.mpr hspec.1.symm).trans (Quot.out_eq x)) }

lemma card_off_eq (cs : CentroidSystem) (P : Diagram → Prop)
    (hP_same : ∀ {a b}, Same true a b → P a → P b) (hP_R : ∀ {a}, P a → cs.R a) :
    Nat.card { p : PairSet cs P hP_same // cs.Wq p.1.1 = cs.Wq p.1.2 ∧ p.1.1 ≠ p.1.2 } =
      Nat.card { x : VSet P // cs.isOffV x } := by
  refine Nat.card_congr
    { toFun := fun ⟨p, heq, hne⟩ => ⟨cs.pairToV p, by
        have hp0 : P (join (ring p.1.1.out) p.1.2.out) := by
          have := p.2.2.2; rw [← Quot.out_eq p.1.1, ← Quot.out_eq p.1.2] at this; exact this
        have heq0 : cs.W p.1.1.out = cs.W p.1.2.out := by
          have := heq; rw [← Quot.out_eq p.1.1, ← Quot.out_eq p.1.2] at this; exact this
        refine ⟨⟨p.1.1.out, p.1.2.out, Plane.refl _, by rw [cs.W_join_ring]; omega⟩, ?_⟩
        rintro ⟨w, hw⟩
        have ⟨hu, hv⟩ := cs.unique_large_child (hP_R hp0) (Plane.refl _) hw
          (le_of_eq (by rw [cs.W_join_ring]; omega))
          (le_of_eq (by rw [cs.W_plane hw, cs.W_join_ring]; omega))
        exact hne ((Quot.out_eq p.1.1).symm.trans ((Quot.sound (hu.trans hv.symm)).trans (Quot.out_eq p.1.2)))⟩
      invFun := fun ⟨x, hx⟩ =>
        have ha : ∃ u v, Plane x.out.1 (join (ring u) v) ∧ cs.W x.out.1 = 2 * cs.W u := by
          have := hx.1; rw [← Quot.out_eq x] at this; exact this
        have hnd : ¬ ∃ w, Plane x.out.1 (join (ring w) w) := by
          have := hx.2; rw [← Quot.out_eq x] at this; exact this
        have hspec := ha.choose_spec.choose_spec
        have hsp := cs.R_split (hP_R x.out.2) hspec.1
        have hpuv : P (join (ring ha.choose) ha.choose_spec.choose) := hP_same (.flat hspec.1) x.out.2
        have heq : cs.W ha.choose = cs.W ha.choose_spec.choose := by
          have h1 := (cs.W_plane hspec.1).trans (cs.W_join_ring ha.choose ha.choose_spec.choose)
          have h2 := hspec.2
          omega
        have hne : Quot.mk Plane ha.choose ≠ Quot.mk Plane ha.choose_spec.choose := by
          intro hq
          have huv : Plane ha.choose ha.choose_spec.choose := by
            have hc := congrArg (Quot.lift code (fun _ _ e => (invariant e).1)) hq
            exact plane_iff_code.mpr hc
          exact hnd ⟨ha.choose, hspec.1.trans (Plane.add (.refl _) huv.symm)⟩
        ⟨⟨(Quot.mk Plane ha.choose, Quot.mk Plane ha.choose_spec.choose), hsp.1, hsp.2, hpuv⟩, heq, hne⟩
      left_inv := fun ⟨p, heq, hne⟩ => by
        apply Subtype.ext; apply Subtype.ext
        dsimp only
        have hp0 : P (join (ring p.1.1.out) p.1.2.out) := by
          have := p.2.2.2; rw [← Quot.out_eq p.1.1, ← Quot.out_eq p.1.2] at this; exact this
        have heq0 : cs.W p.1.1.out = cs.W p.1.2.out := by
          have := heq; rw [← Quot.out_eq p.1.1, ← Quot.out_eq p.1.2] at this; exact this
        have hy_out : Plane (cs.pairToV p).out.1 (join (ring p.1.1.out) p.1.2.out) :=
          quot_sub_plane_mk_out ⟨join (ring p.1.1.out) p.1.2.out, hp0⟩
        have ha : ∃ u' v', Plane (cs.pairToV p).out.1 (join (ring u') v') ∧
            cs.W (cs.pairToV p).out.1 = 2 * cs.W u' :=
          ⟨p.1.1.out, p.1.2.out, hy_out, by rw [cs.W_plane hy_out, cs.W_join_ring]; omega⟩
        have hspec := ha.choose_spec.choose_spec
        have ⟨hu, hv⟩ := cs.unique_large_child (hP_R (cs.pairToV p).out.2) hspec.1 hy_out
          (le_of_eq hspec.2)
          (le_of_eq (by rw [cs.W_plane hy_out, cs.W_join_ring]; omega))
        exact Prod.ext ((Quot.sound hu).trans (Quot.out_eq p.1.1))
          ((Quot.sound hv).trans (Quot.out_eq p.1.2))
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        dsimp only
        have ha : ∃ u v, Plane x.out.1 (join (ring u) v) ∧ cs.W x.out.1 = 2 * cs.W u := by
          have := hx.1; rw [← Quot.out_eq x] at this; exact this
        have hspec := ha.choose_spec.choose_spec
        have hsp := cs.R_split (hP_R x.out.2) hspec.1
        have hpuv : P (join (ring ha.choose) ha.choose_spec.choose) := hP_same (.flat hspec.1) x.out.2
        exact (cs.pairToV_mk (hP_same := hP_same) ha.choose ha.choose_spec.choose hsp.1 hsp.2 hpuv).trans
          ((quot_plane_eq_iff.mpr hspec.1.symm).trans (Quot.out_eq x)) }

lemma card_diag_eq (cs : CentroidSystem) (P : Diagram → Prop)
    (hP_same : ∀ {a b}, Same true a b → P a → P b) (hP_R : ∀ {a}, P a → cs.R a) :
    Nat.card (DiagSet cs P hP_same) = Nat.card { x : VSet P // isDiagV x } := by
  refine Nat.card_congr
    { toFun := fun ⟨u, hbu, hp⟩ => ⟨cs.pairToV (hP_same := hP_same) ⟨(u, u), hbu, hbu, hp⟩, ⟨u.out, Plane.refl _⟩⟩
      invFun := fun ⟨x, hx⟩ =>
        have ha : ∃ u, Plane x.out.1 (join (ring u) u) := by
          have := hx; rw [← Quot.out_eq x] at this; exact this
        have hspec := ha.choose_spec
        have hsp := cs.R_split (hP_R x.out.2) hspec
        have hpu : P (join (ring ha.choose) ha.choose) := hP_same (.flat hspec) x.out.2
        ⟨Quot.mk Plane ha.choose, hsp.1, hpu⟩
      left_inv := fun ⟨u, hbu, hp⟩ => by
        apply Subtype.ext
        dsimp only
        have hp0 : P (join (ring u.out) u.out) := by
          have := hp; rw [← Quot.out_eq u] at this; exact this
        let y : VSet P := cs.pairToV (hP_same := hP_same) ⟨(u, u), hbu, hbu, hp⟩
        have hy_out : Plane y.out.1 (join (ring u.out) u.out) :=
          quot_sub_plane_mk_out ⟨join (ring u.out) u.out, hp0⟩
        have ha : ∃ u', Plane y.out.1 (join (ring u') u') := ⟨u.out, hy_out⟩
        have ⟨hu, _⟩ := cs.unique_large_child (hP_R y.out.2) ha.choose_spec hy_out
          (le_of_eq (by rw [cs.W_plane ha.choose_spec, cs.W_join_ring]; omega))
          (le_of_eq (by rw [cs.W_plane hy_out, cs.W_join_ring]; omega))
        exact (Quot.sound hu).trans (Quot.out_eq u)
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        dsimp only
        have ha : ∃ u, Plane x.out.1 (join (ring u) u) := by
          have := hx; rw [← Quot.out_eq x] at this; exact this
        have hspec := ha.choose_spec
        have hsp := cs.R_split (hP_R x.out.2) hspec
        have hpu : P (join (ring ha.choose) ha.choose) := hP_same (.flat hspec) x.out.2
        exact (cs.pairToV_mk ha.choose ha.choose hsp.1 hsp.1 hpu).trans
          ((quot_plane_eq_iff.mpr hspec.symm).trans (Quot.out_eq x)) }

lemma centroid_card_identity (cs : CentroidSystem) (P : Diagram → Prop)
    (hP_same : ∀ {a b}, Same true a b → P a → P b)
    (hP_R : ∀ {a}, P a → cs.R a)
    (hfinV : Finite (VSet P))
    (hfinPairs : Finite (PairSet cs P hP_same)) :
    2 * Nat.card (USet P) + Nat.card (PairSet cs P hP_same) =
    2 * Nat.card (VSet P) + Nat.card (DiagSet cs P hP_same) := by
  classical
  let V := VSet P
  let U := USet P
  let q : V → U := Quot.lift (fun a => Quot.mk _ a) (fun _ _ h => Quot.sound (Same.flat h))
  have hq_surj : Function.Surjective q := fun s =>
    Quot.inductionOn s fun a => ⟨Quot.mk _ a, rfl⟩
  have : Finite U := Finite.of_surjective q hq_surj
  haveI : Fintype V := Fintype.ofFinite V
  haveI : Fintype U := Fintype.ofFinite U
  let Pairs := PairSet cs P hP_same
  let Diag := DiagSet cs P hP_same
  haveI : Fintype Pairs := Fintype.ofFinite Pairs
  have : Finite Diag :=
    Finite.of_injective (fun u : Diag => (⟨(u.1, u.1), u.2.1, u.2.1, u.2.2⟩ : Pairs))
      (fun u1 u2 h => Subtype.ext (congrArg (fun p => p.1.1) h))
  haveI : Fintype Diag := Fintype.ofFinite Diag
  simp only [Nat.card_eq_fintype_card]
  have hPairs_split := pairs_split_card cs P hP_same hfinPairs
  have hcard_heavy := card_heavy_eq cs P hP_same hP_R
  have hcard_off := card_off_eq cs P hP_same hP_R
  have hcard_diag := card_diag_eq cs P hP_same hP_R
  simp only [Nat.card_eq_fintype_card] at hPairs_split hcard_heavy hcard_off hcard_diag
  let isHeavy := cs.isHeavyV (P := P)
  let isHalf := cs.isHalfV (P := P)
  let isDiag := isDiagV (P := P)
  let isOff := cs.isOffV (P := P)
  let isStrict := cs.isStrictV (P := P)
  have hdisj_hh : ∀ x : V, ¬ (isHeavy x ∧ isHalf x) := by
    intro x
    refine Quot.inductionOn x fun a ⟨⟨u1, v1, hp1, hw1⟩, ⟨u2, v2, hp2, hw2⟩⟩ => ?_
    have ⟨hu, _⟩ := cs.unique_large_child (hP_R a.2) hp1 hp2 (le_of_lt hw1) (le_of_eq hw2)
    have := cs.W_plane hu
    omega
  have hdiag_imp_half : ∀ x : V, isDiag x → isHalf x := by
    intro x
    refine Quot.inductionOn x fun a ⟨u, hp⟩ => ⟨u, u, hp, by
      rw [cs.W_plane hp, cs.W_join_ring]; omega⟩
  -- 2. Partition of V: |V| = |heavy| + |strict| + |diag| + |off|
  have hV_split : Fintype.card V =
      Fintype.card { x : V // isHeavy x } + Fintype.card { x : V // isStrict x } +
      Fintype.card { x : V // isDiag x } + Fintype.card { x : V // isOff x } := by
    have e : V ≃ ({ x : V // isHeavy x } ⊕ { x : V // isStrict x }) ⊕
        ({ x : V // isDiag x } ⊕ { x : V // isOff x }) :=
      { toFun := fun x =>
          if h1 : isHeavy x then Sum.inl (Sum.inl ⟨x, h1⟩)
          else if h2 : isHalf x then
            if h3 : isDiag x then Sum.inr (Sum.inl ⟨x, h3⟩)
            else Sum.inr (Sum.inr ⟨x, h2, h3⟩)
          else Sum.inl (Sum.inr ⟨x, h1, h2⟩)
        invFun := fun s => match s with
          | Sum.inl (Sum.inl x) => x.1
          | Sum.inl (Sum.inr x) => x.1
          | Sum.inr (Sum.inl x) => x.1
          | Sum.inr (Sum.inr x) => x.1
        left_inv := fun x => by dsimp only; split_ifs <;> rfl
        right_inv := fun s => by
          dsimp only
          rcases s with (⟨x, hx⟩ | ⟨x, hx⟩) | (⟨x, hx⟩ | ⟨x, hx⟩)
          · rw [dif_pos hx]
          · rw [dif_neg hx.1, dif_neg hx.2]
          · have h1 : ¬ isHeavy x := fun hh => hdisj_hh x ⟨hh, hdiag_imp_half x hx⟩
            rw [dif_neg h1, dif_pos (hdiag_imp_half x hx), dif_pos hx]
          · have h1 : ¬ isHeavy x := fun hh => hdisj_hh x ⟨hh, hx.1⟩
            rw [dif_neg h1, dif_pos hx.1, dif_neg hx.2] }
    have := Fintype.card_congr e
    simp only [Fintype.card_sum] at this
    omega
  -- 3. Fiberwise sum over centroids: 2 * |U| = 2 * |strict| + 2 * |diag| + |off|
  let Cent := { x : V // ¬ isHeavy x }
  let wCent : Cent → ℕ := fun x => if isOff x.1 then 1 else 2
  have hcent_sum1 : (∑ x : Cent, wCent x) =
      2 * Fintype.card { x : V // isStrict x } +
      2 * Fintype.card { x : V // isDiag x } +
      Fintype.card { x : V // isOff x } := by
    let e : Cent ≃ ({ x : V // isStrict x } ⊕ { x : V // isDiag x }) ⊕ { x : V // isOff x } :=
      { toFun := fun ⟨x, hx⟩ =>
          if h2 : isHalf x then
            if h3 : isDiag x then Sum.inl (Sum.inr ⟨x, h3⟩)
            else Sum.inr ⟨x, h2, h3⟩
          else Sum.inl (Sum.inl ⟨x, hx, h2⟩)
        invFun := fun s => match s with
          | Sum.inl (Sum.inl x) => ⟨x.1, x.2.1⟩
          | Sum.inl (Sum.inr x) => ⟨x.1, fun hh => hdisj_hh x.1 ⟨hh, hdiag_imp_half x.1 x.2⟩⟩
          | Sum.inr x => ⟨x.1, fun hh => hdisj_hh x.1 ⟨hh, x.2.1⟩⟩
        left_inv := fun ⟨x, hx⟩ => by dsimp only; split_ifs <;> rfl
        right_inv := fun s => by
          dsimp only
          rcases s with (⟨x, hx⟩ | ⟨x, hx⟩) | ⟨x, hx⟩
          · dsimp only; rw [dif_neg hx.2]
          · dsimp only; rw [dif_pos (hdiag_imp_half x hx), dif_pos hx]
          · dsimp only; rw [dif_pos hx.1, dif_neg hx.2] }
    rw [Fintype.sum_equiv e (fun x => wCent x) (fun s => wCent (e.symm s)) (fun x => by simp)]
    simp only [Fintype.sum_sum_type, wCent, e, Equiv.coe_fn_symm_mk]
    have h1 : (∑ x : { x : V // isStrict x }, if isOff x.1 then 1 else 2) =
        2 * Fintype.card { x : V // isStrict x } := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x _ => if_neg (fun h => x.2.2 h.1)
    have h2 : (∑ x : { x : V // isDiag x }, if isOff x.1 then 1 else 2) =
        2 * Fintype.card { x : V // isDiag x } := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x _ => if_neg (fun h => h.2 x.2)
    have h3 : (∑ x : { x : V // isOff x }, if isOff x.1 then 1 else 2) =
        Fintype.card { x : V // isOff x } := by
      rw [← mul_one (Fintype.card _), ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x _ => if_pos x.2
    rw [h1, h2, h3]
  have hcent_sum2 : (∑ x : Cent, wCent x) = 2 * Fintype.card U := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset Cent) (fun x : Cent => q x.1)]
    rw [mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Quot.inductionOn s fun a0 => ?_
    obtain ⟨b, hb_same, hb_nh⟩ := cs.exists_centroid _ a0.1 rfl (hP_R a0.2)
    have hbP : P b := hP_same hb_same a0.2
    let yb : Cent := ⟨Quot.mk _ ⟨b, hbP⟩, hb_nh⟩
    have hyb_q : q yb.1 = Quot.mk _ a0 := Quot.sound hb_same.symm
    -- Every centroid z in the fiber has word (code z) ∈ centroidClass b
    have hmem_cent : ∀ z : Cent, q z.1 = Quot.mk _ a0 →
        Quot.liftOn z.1 (fun d => word (code d.1) ∈ cs.centroidClass b)
          (fun _ _ hp => propext (by rw [(invariant hp).1])) := by
      intro z hz
      rcases z with ⟨z, hznh⟩
      refine Quot.inductionOn z (fun d hdz hzq => ?_) hznh hz
      change word (code d.1) ∈ cs.centroidClass b
      have hsame_db : Same true d.1 b := by
        have hda : Same true d.1 a0.1 := quot_same_eq_iff.mp hzq
        exact hda.trans hb_same
      rw [cs.centroidClass_same hsame_db.symm]
      by_cases hh : ∃ u v, Plane d.1 (join (ring u) v) ∧ cs.W d.1 = 2 * cs.W u
      · obtain ⟨u, v, hp, hw⟩ := hh
        rw [cs.centroidClass_half (hP_R d.2) hp hw, (invariant hp).1]
        exact Finset.mem_insert_self _ _
      · rw [cs.centroidClass_strict (hP_R d.2) (fun u v hp => by
          by_contra hge
          rcases Nat.lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
          · exact hdz ⟨u, v, hp, hlt⟩
          · exact hh ⟨u, v, hp, heq⟩)]
        exact Finset.mem_singleton_self _
    by_cases hhalf : isHalf yb.1
    · obtain ⟨u, v, hpuv, hwuv⟩ := hhalf
      have hpu : P (join (ring v) u) :=
        hP_same ((Same.flat hpuv).trans (Same.infinity u v rfl)) hbP
      have hnh2 : ¬ ∃ u' v', Plane (join (ring v) u) (join (ring u') v') ∧
          cs.W (join (ring v) u) < 2 * cs.W u' := by
        rintro ⟨u', v', hp', hw'⟩
        have hwa : cs.W (join (ring v) u) = 2 * cs.W v := by
          have := (cs.W_plane hpuv).trans (cs.W_join_ring u v)
          rw [cs.W_join_ring]; omega
        have ⟨hv', _⟩ := cs.unique_large_child (hP_R hpu) (Plane.refl _) hp'
          (le_of_eq hwa) (le_of_lt hw')
        have := cs.W_plane hv'
        omega
      let yb' : Cent := ⟨Quot.mk _ ⟨join (ring v) u, hpu⟩, hnh2⟩
      have hyb'_q : q yb'.1 = Quot.mk _ a0 :=
        (quot_same_eq_iff.mpr ((Same.infinity v u rfl).trans (.flat hpuv.symm))).trans hyb_q
      have hfib_eq : Finset.univ.filter (fun x : Cent => q x.1 = Quot.mk _ a0) = {yb, yb'} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hz
          have hmem := hmem_cent z hz
          rcases z with ⟨z, hznh⟩
          refine Quot.inductionOn z (fun d _ hm => ?_) hznh hmem
          change word (code d.1) ∈ cs.centroidClass b at hm
          rw [cs.centroidClass_half (hP_R hbP) hpuv hwuv, Finset.mem_insert,
            Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · left
            apply Subtype.ext
            exact Quot.sound ((plane_iff_code.mpr (word_inj h1)).trans hpuv.symm)
          · right
            apply Subtype.ext
            exact Quot.sound (plane_iff_code.mpr (word_inj h2))
        · rintro (rfl | rfl)
          · exact hyb_q
          · exact hyb'_q
      rw [hfib_eq]
      by_cases hdiag : isDiag yb.1
      · have heq_y : yb = yb' := by
          obtain ⟨w, hw⟩ := hdiag
          have ⟨hu, hv⟩ := cs.unique_large_child (hP_R hbP) hpuv hw
            (le_of_eq hwuv) (le_of_eq (by rw [cs.W_plane hw, cs.W_join_ring]; omega))
          have huv : Plane u v := hu.trans hv.symm
          apply Subtype.ext
          exact Quot.sound (hpuv.trans (Plane.add (Plane.wrap huv) huv.symm))
        rw [heq_y, Finset.pair_eq_singleton, Finset.sum_singleton, ← heq_y]
        dsimp only [wCent]
        rw [if_neg (fun h => h.2 hdiag)]
      · have hne_y : yb ≠ yb' := by
          intro heq_y
          have hp2 : Plane b (join (ring v) u) :=
            quot_plane_eq_iff.mp (congrArg Subtype.val heq_y)
          have hwa : cs.W b = 2 * cs.W v := by
            have h1 := (cs.W_plane hpuv).trans (cs.W_join_ring u v)
            have h2 : cs.W b = 2 * cs.W u := hwuv
            omega
          have ⟨huv, _⟩ := cs.unique_large_child (hP_R hbP) hpuv hp2
            (le_of_eq hwuv) (le_of_eq hwa)
          exact hdiag ⟨u, hpuv.trans (Plane.add (.refl _) huv.symm)⟩
        have hoff1 : isOff yb.1 := ⟨⟨u, v, hpuv, hwuv⟩, hdiag⟩
        have hoff2 : isOff yb'.1 := by
          refine ⟨⟨v, u, Plane.refl _, by
            have := (cs.W_plane hpuv).trans (cs.W_join_ring u v)
            rw [cs.W_join_ring]; omega⟩, fun ⟨w, hw⟩ => ?_⟩
          have hwa : cs.W (join (ring v) u) = 2 * cs.W v := by
            have := (cs.W_plane hpuv).trans (cs.W_join_ring u v)
            rw [cs.W_join_ring]; omega
          have ⟨hvw, huw⟩ := cs.unique_large_child (hP_R hpu) (Plane.refl _) hw
            (le_of_eq hwa) (le_of_eq (by rw [cs.W_plane hw, cs.W_join_ring]; omega))
          exact hdiag ⟨u, hpuv.trans (Plane.add (.refl _) (hvw.trans huw.symm))⟩
        rw [Finset.sum_pair hne_y]
        simp [wCent, hoff1, hoff2]
    · have hfib_eq : Finset.univ.filter (fun x : Cent => q x.1 = Quot.mk _ a0) = {yb} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hz
          have hmem := hmem_cent z hz
          rcases z with ⟨z, hznh⟩
          refine Quot.inductionOn z (fun d _ hm => ?_) hznh hmem
          change word (code d.1) ∈ cs.centroidClass b at hm
          rw [cs.centroidClass_strict (hP_R hbP) (fun u v hp => by
            by_contra hge
            rcases Nat.lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
            · exact hb_nh ⟨u, v, hp, hlt⟩
            · exact hhalf ⟨u, v, hp, heq⟩), Finset.mem_singleton] at hm
          apply Subtype.ext
          exact Quot.sound (plane_iff_code.mpr (word_inj hm))
        · rintro rfl; exact hyb_q
      rw [hfib_eq, Finset.sum_singleton]
      dsimp only [wCent]
      rw [if_neg (fun h => hhalf h.1)]
  dsimp only [V, U, Pairs, Diag, isHeavy, isHalf, isDiag, isOff, isStrict] at hPairs_split hcard_heavy hcard_off hcard_diag hV_split hcent_sum1 hcent_sum2 ⊢
  omega

end CentroidSystem

/-! Part 8: General spherical count via `CentroidSystem` -/

def generalCentroid : CentroidSystem where
  R := fun _ => True
  B := fun _ => True
  W := fun a => rings a + 1
  R_same := fun _ _ => trivial
  B_plane := fun _ _ => trivial
  W_plane := fun h => by rw [plane_rings h]
  W_join_ring := fun u v => by simp [rings]; omega
  R_split := fun _ _ => ⟨trivial, trivial⟩
  B_pos := fun _ => by omega
  R_two_rings := fun _ h => by
    have := plane_rings h
    simp [rings] at this ⊢
    omega

lemma sigma_planar_ext {n k n1 n2 m1 m2 : ℕ} {hn1 : n1 < n + 1} {hn2 : n2 < n + 1}
    {hm1 : m1 < k + 1} {hm2 : m2 < k + 1}
    {x1 : PlanarClass n1 m1} {y1 : PlanarClass (n - n1) (k - m1)}
    {x2 : PlanarClass n2 m2} {y2 : PlanarClass (n - n2) (k - m2)}
    (hn : n1 = n2) (hm : m1 = m2) (hx : HEq x1 x2) (hy : HEq y1 y2) :
    (⟨⟨n1, hn1⟩, ⟨m1, hm1⟩, (x1, y1)⟩ :
      Σ a : Fin (n + 1), Σ b : Fin (k + 1), PlanarClass a.1 b.1 × PlanarClass (n - a.1) (k - b.1)) =
    ⟨⟨n2, hn2⟩, ⟨m2, hm2⟩, (x2, y2)⟩ := by
  subst hn; subst hm; subst hx; subst hy; rfl

lemma general_spherical_formula (n k : ℕ) :
    2 * sphericalCount n (k + 1) +
      ∑ n1 ∈ Finset.range (n + 1), ∑ m1 ∈ Finset.range (k + 1),
        planarCount n1 m1 * planarCount (n - n1) (k - m1) =
      2 * planarCount n (k + 1) +
        if 2 ∣ n ∧ 2 ∣ k then planarCount (n / 2) (k / 2) else 0 := by
  classical
  haveI : ∀ a b, Fintype (PlanarClass a b) := fun a b =>
    haveI := (finite_general a b).1
    Fintype.ofFinite _
  let P : Diagram → Prop := fun d => dots d = n ∧ rings d = k + 1
  have hP_same : ∀ {a b}, Same true a b → P a → P b :=
    fun h ha => ⟨(same_dots h).symm.trans ha.1, (same_rings h).symm.trans ha.2⟩
  let Pairs := CentroidSystem.PairSet generalCentroid P hP_same
  let Diag := CentroidSystem.DiagSet generalCentroid P hP_same
  let PairIdx := Σ n1 : Fin (n + 1), Σ m1 : Fin (k + 1),
    PlanarClass n1.1 m1.1 × PlanarClass (n - n1.1) (k - m1.1)
  have ePairs : Pairs ≃ PairIdx :=
    { toFun := fun p =>
        let u := p.1.1.out
        let v := p.1.2.out
        have hp : P (join (ring u) v) := by
          have := p.2.2.2; rw [← Quot.out_eq p.1.1, ← Quot.out_eq p.1.2] at this; exact this
        have hd : dots u + dots v = n := by simpa [P, dots] using hp.1
        have hr : rings u + rings v = k := by
          have := hp.2; simp only [rings] at this; omega
        ⟨⟨dots u, by omega⟩, ⟨rings u, by omega⟩,
          (Quot.mk _ ⟨u, rfl, rfl⟩, Quot.mk _ ⟨v, by dsimp only; omega, by dsimp only; omega⟩)⟩
      invFun := fun ⟨n1, m1, x, y⟩ =>
        ⟨(Quot.liftOn x (fun a => Quot.mk Plane a.1) (fun _ _ h => Quot.sound h),
          Quot.liftOn y (fun b => Quot.mk Plane b.1) (fun _ _ h => Quot.sound h)),
          by refine Quot.inductionOn x fun _ => trivial,
          by refine Quot.inductionOn y fun _ => trivial,
          by
            refine Quot.inductionOn x fun a => Quot.inductionOn y fun b => ?_
            change dots (join (ring a.1) b.1) = n ∧ rings (join (ring a.1) b.1) = k + 1
            simp only [dots, rings, a.2.1, a.2.2, b.2.1, b.2.2]
            exact ⟨by omega, by omega⟩⟩
      left_inv := fun ⟨⟨u, v⟩, hbu, hbv, hp⟩ => by
        dsimp only
        apply Subtype.ext
        exact Prod.ext (Quot.out_eq u) (Quot.out_eq v)
      right_inv := fun ⟨n1, m1, x, y⟩ => by
        refine Quot.inductionOn x fun a => Quot.inductionOn y fun b => ?_
        dsimp only
        have hu := quot_plane_mk_out a.1
        have hv := quot_plane_mk_out b.1
        have hdu : dots (Quot.mk Plane a.1).out = n1.1 := (plane_dots hu).trans a.2.1
        have hru : rings (Quot.mk Plane a.1).out = m1.1 := (plane_rings hu).trans a.2.2
        refine sigma_planar_ext hdu hru ?_ ?_
        · have : ∀ {n' m' : ℕ} (hn' : n' = n1.1) (hm' : m' = m1.1)
              (h1 : dots (Quot.mk Plane a.1).out = n' ∧ rings (Quot.mk Plane a.1).out = m'),
              HEq (Quot.mk (fun x y : { d : Diagram // dots d = n' ∧ rings d = m' } => Plane x.1 y.1)
                ⟨(Quot.mk Plane a.1).out, h1⟩) (Quot.mk _ a : PlanarClass n1.1 m1.1) := by
            intro n' m' hn' hm' h1; subst hn'; subst hm'; exact heq_of_eq (Quot.sound hu)
          exact this hdu hru ⟨rfl, rfl⟩
        · have : ∀ {n' m' : ℕ} (hn' : n' = n1.1) (hm' : m' = m1.1)
              (h1 : dots (Quot.mk Plane b.1).out = n - n' ∧ rings (Quot.mk Plane b.1).out = k - m'),
              HEq (Quot.mk (fun x y : { d : Diagram // dots d = n - n' ∧ rings d = k - m' } => Plane x.1 y.1)
                ⟨(Quot.mk Plane b.1).out, h1⟩) (Quot.mk _ b : PlanarClass (n - n1.1) (k - m1.1)) := by
            intro n' m' hn' hm' h1; subst hn'; subst hm'; exact heq_of_eq (Quot.sound hv)
          exact this hdu hru _ }
  have hfinPairs : Finite Pairs := Finite.of_equiv PairIdx ePairs.symm
  have hmain := generalCentroid.centroid_card_identity P hP_same (fun _ => trivial)
    (finite_general n (k + 1)).1 hfinPairs
  have hcardPairs : Nat.card Pairs =
      ∑ n1 ∈ Finset.range (n + 1), ∑ m1 ∈ Finset.range (k + 1),
        planarCount n1 m1 * planarCount (n - n1) (k - m1) := by
    rw [Nat.card_congr ePairs, Nat.card_eq_fintype_card]
    simp only [PairIdx, Fintype.card_sigma, Fintype.card_prod, planarCount, Nat.card_eq_fintype_card]
    rw [Fin.sum_univ_eq_sum_range (fun n1 => ∑ m1 : Fin (k + 1),
      Fintype.card (PlanarClass n1 m1.1) * Fintype.card (PlanarClass (n - n1) (k - m1.1)))]
    refine Finset.sum_congr rfl fun n1 _ =>
      Fin.sum_univ_eq_sum_range (fun m1 => Fintype.card (PlanarClass n1 m1) *
        Fintype.card (PlanarClass (n - n1) (k - m1))) (k + 1)
  have hcardDiag : Nat.card Diag =
      if 2 ∣ n ∧ 2 ∣ k then planarCount (n / 2) (k / 2) else 0 := by
    by_cases hdiv : 2 ∣ n ∧ 2 ∣ k
    · rw [if_pos hdiv]
      have eDiag : Diag ≃ PlanarClass (n / 2) (k / 2) :=
        { toFun := fun u =>
            let d := u.1.out
            have hp : P (join (ring d) d) := by
              have := u.2.2; rw [← Quot.out_eq u.1] at this; exact this
            have hd : dots d + dots d = n := by simpa [P, dots] using hp.1
            have hr : rings d + 1 + rings d = k + 1 := by simpa [P, rings] using hp.2
            Quot.mk _ ⟨d, by omega, by omega⟩
          invFun := fun x =>
            ⟨Quot.liftOn x (fun a => Quot.mk Plane a.1) (fun _ _ h => Quot.sound h),
              by refine Quot.inductionOn x fun _ => trivial,
              by
                refine Quot.inductionOn x fun a => ?_
                change dots (join (ring a.1) a.1) = n ∧ rings (join (ring a.1) a.1) = k + 1
                obtain ⟨n', hn'⟩ := hdiv.1; obtain ⟨k', hk'⟩ := hdiv.2
                simp only [dots, rings, a.2.1, a.2.2]
                omega⟩
          left_inv := fun ⟨u, _, hp⟩ => by
            dsimp only; apply Subtype.ext; exact Quot.out_eq u
          right_inv := fun x => by
            refine Quot.inductionOn x fun a => ?_
            dsimp only
            exact Quot.sound (quot_plane_mk_out a.1) }
      rw [Nat.card_congr eDiag, planarCount]
    · rw [if_neg hdiv]
      haveI : IsEmpty Diag := ⟨fun ⟨u, _, hp⟩ =>
        Quot.inductionOn u (fun d hd => by
          change dots (join (ring d) d) = n ∧ rings (join (ring d) d) = k + 1 at hd
          simp only [dots, rings] at hd
          exact hdiv ⟨⟨dots d, by omega⟩, ⟨rings d, by omega⟩⟩) hp⟩
      haveI : Fintype Diag := ⟨∅, fun x => IsEmpty.elim ‹IsEmpty Diag› x⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  change 2 * sphericalCount n (k + 1) + Nat.card Pairs =
    2 * planarCount n (k + 1) + Nat.card Diag at hmain
  rw [hcardPairs, hcardDiag] at hmain
  exact hmain

/-! Part 9: Characterization of `SphericalReduced` and reduced spherical count -/

def VCond (a : Diagram) : Prop :=
  PlanarReduced a ∧ ((code a).count [] ≥ 1 ∨ (code a).card ≥ 3)

lemma vcond_plane {a b : Diagram} (h : Plane a b) : VCond a ↔ VCond b := by
  simp only [VCond, plane_reduced h, (invariant h).1]

lemma vcond_join_ring {u v : Diagram} (h : VCond (join (ring u) v)) :
    BDiag u ∧ BDiag v := by
  have hu : BDiag u := h.1.1
  have hv_red : PlanarReduced v := h.1.2
  have hcode : code (join (ring u) v) = circle (code u) + code v := rfl
  have hcnt : (code (join (ring u) v)).count [] = (code v).count [] := by
    rw [hcode, Multiset.count_add, circle, Multiset.count_singleton, if_neg (by simp), zero_add]
  have hcard : (code (join (ring u) v)).card = 1 + (code v).card := by
    rw [hcode, Multiset.card_add, circle, Multiset.card_singleton]
  have hv_bc : 2 ≤ (code v).card ∨ code v = {[]} := by
    rcases h.2 with h1 | h3
    · rw [hcnt] at h1
      by_cases hc : 2 ≤ (code v).card
      · exact Or.inl hc
      · right
        have hmem : [] ∈ code v := Multiset.count_pos.mp (by omega)
        have hpos : 1 ≤ (code v).card := Multiset.card_pos.mpr (fun h0 => by simp [h0] at hmem)
        have h1' : (code v).card = 1 := by omega
        obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp h1'
        rw [hw, Multiset.mem_singleton] at hmem
        rw [hw, hmem]
    · left; omega
  exact ⟨hu, hv_red, (bcond_iff v).mpr hv_bc⟩

lemma vcond_of_bdiag_join_ring {u v : Diagram} (hu : BDiag u) (hv : BDiag v) :
    VCond (join (ring u) v) := by
  refine ⟨⟨hu, hv.1⟩, ?_⟩
  have hbc := (bcond_iff v).mp hv.2
  rcases hbc with h2 | hdot
  · right
    rw [code, code, circle, Multiset.card_add, Multiset.card_singleton]
    omega
  · left
    rw [code, code, circle, hdot, Multiset.count_add, Multiset.count_singleton_self]
    omega

lemma vcond_same {a b : Diagram} (h : Same true a b) : VCond a ↔ VCond b := by
  induction h with
  | flat hp => exact vcond_plane hp
  | infinity u v _ =>
    exact ⟨fun h => let ⟨hu, hv⟩ := vcond_join_ring h; vcond_of_bdiag_join_ring hv hu,
      fun h => let ⟨hv, hu⟩ := vcond_join_ring h; vcond_of_bdiag_join_ring hu hv⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma sphericalReduced_iff_vcond {a : Diagram} (hd : 1 ≤ dots a) :
    SphericalReduced a ↔ VCond a := by
  constructor
  · intro hs
    refine ⟨sphericalReduced_imp_planar hs, ?_⟩
    by_contra hnot
    have hcnt0 : ¬ (code a).count [] ≥ 1 := fun h => hnot (Or.inl h)
    have hcard2 : ¬ (code a).card ≥ 3 := fun h => hnot (Or.inr h)
    have hcnt : (code a).count [] = 0 := by omega
    have hne0 : code a ≠ 0 := by
      intro h0
      have := (reduced_rings_bound a (sphericalReduced_imp_planar hs)).2.2 h0
      omega
    have hpos : 1 ≤ (code a).card := Multiset.card_pos.mpr hne0
    rcases Nat.lt_or_eq_of_le (show (code a).card ≤ 2 by omega) with h1 | h2
    · have hc1 : (code a).card = 1 := by omega
      have hndot : code a ≠ {[]} := by
        intro heq; rw [heq, Multiset.count_singleton_self] at hcnt; omega
      obtain ⟨u, hu⟩ := (exists_plane_ring_iff a).mpr ⟨hc1, hndot⟩
      have hsame : Same true a (join (ring empty) u) :=
        (Same.flat (hu.trans (Plane.unit _).symm)).trans (Same.infinity u empty rfl)
      have hred := hs _ hsame
      exact hred.1.2.1 (Plane.refl empty)
    · -- card = 2 and count [] = 0 -> a ~ join (ring u) (ring v)
      have hnotmem : [] ∉ code a := Multiset.count_eq_zero.mp hcnt
      obtain ⟨w1, hw1⟩ := Multiset.exists_mem_of_ne_zero hne0
      obtain ⟨x1, r1, hr1, hx1, rfl | ⟨u, rfl⟩⟩ := extract a w1 hw1
      · exfalso
        have : w1 = [] := by
          have : [] ∈ ({w1} : Region) := by rw [← hx1]; exact Multiset.mem_singleton_self _
          exact (Multiset.mem_singleton.mp this).symm
        exact hnotmem (this ▸ hw1)
      · have hcr1 : (code r1).card = 1 := by
          have := congrArg Multiset.card (invariant hr1).1
          rw [code, code, circle, Multiset.card_add, Multiset.card_singleton] at this
          omega
        have hr1_ndot : code r1 ≠ {[]} := by
          intro heq
          have hmem : [] ∈ code a := by
            rw [(invariant hr1).1, code, heq, Multiset.mem_add]
            exact Or.inr (Multiset.mem_singleton_self _)
          exact hnotmem hmem
        obtain ⟨v, hv⟩ := (exists_plane_ring_iff r1).mpr ⟨hcr1, hr1_ndot⟩
        have hpa : Plane a (join (ring u) (ring v)) := hr1.trans (Plane.add (.refl _) hv)
        have hsame : Same true a (join (ring (ring v)) u) :=
          (Same.flat hpa).trans (Same.infinity u (ring v) rfl)
        have hred := hs _ hsame
        exact hred.1.2.2 ⟨v, Plane.refl (ring v)⟩
  · intro hv b hb
    exact ((vcond_same hb).mp hv).1

def reducedCentroid : CentroidSystem where
  R := fun a => SphericalReduced a ∧ 1 ≤ dots a
  B := BDiag
  W := dots
  R_same := fun h ⟨hs, hd⟩ => ⟨(sphericalReduced_same h).mp hs, (same_dots h).symm ▸ hd⟩
  B_plane := fun h => (bdiag_plane h).mp
  W_plane := fun h => plane_dots h
  W_join_ring := fun u v => by simp [dots]
  R_split := fun ⟨hs, hd⟩ hp =>
    vcond_join_ring ((vcond_plane hp).mp ((sphericalReduced_iff_vcond hd).mp hs))
  B_pos := fun h => bdiag_dots_pos h
  R_two_rings := fun {a c1 c2 r} ⟨hs, hd⟩ hp => by
    have hv := (vcond_plane hp).mp ((sphericalReduced_iff_vcond hd).mp hs)
    have hr_red : PlanarReduced r := hv.1.2.2
    have hne : code r ≠ 0 := by
      intro h0
      have hcnt : (code (join (ring c1) (join (ring c2) r))).count [] = 0 := by
        simp [code, circle, h0]
      have hcard : (code (join (ring c1) (join (ring c2) r))).card = 2 := by
        simp [code, circle, h0]
      rcases hv.2 with h1 | h3 <;> omega
    have hr_pos : 1 ≤ dots r := by
      have := (reduced_rings_bound r hr_red).1 hne
      omega
    have hpeq := plane_dots hp
    simp only [dots] at hpeq hr_pos ⊢
    omega

lemma sigma_nonring_ext {n i1 i2 : ℕ} {hi1 : i1 ∈ Finset.Ico 1 n} {hi2 : i2 ∈ Finset.Ico 1 n}
    {x1 : NonRingClass i1} {y1 : NonRingClass (n - i1)}
    {x2 : NonRingClass i2} {y2 : NonRingClass (n - i2)}
    (hi : i1 = i2) (hx : HEq x1 x2) (hy : HEq y1 y2) :
    (⟨⟨i1, hi1⟩, (x1, y1)⟩ :
      Σ i : Finset.Ico 1 n, NonRingClass i.1 × NonRingClass (n - i.1)) =
    ⟨⟨i2, hi2⟩, (x2, y2)⟩ := by
  subst hi; subst hx; subst hy; rfl

lemma reduced_spherical_formula (n : ℕ) (hn : 1 ≤ n) :
    reducedSphericalCount n +
      ∑ i ∈ Finset.Ico 1 n, (reducedPlanarCount i / 2) * (reducedPlanarCount (n - i) / 2) =
      reducedPlanarCount n / 2 := by
  classical
  haveI : ∀ w, Fintype (ReducedPlanarClass w) := fun w =>
    haveI := (finite_reduced w).1
    Fintype.ofFinite _
  haveI : ∀ w, Fintype (NonRingClass w) := fun w => Fintype.ofFinite _
  have hbn : ∀ w, 1 ≤ w → reducedPlanarCount w / 2 = Fintype.card (NonRingClass w) := by
    intro w hw
    rw [reduced_planar_double w hw, Nat.mul_div_right _ (by omega), Nat.card_eq_fintype_card]
  let P : Diagram → Prop := fun d => SphericalReduced d ∧ dots d = n
  have hP_same : ∀ {a b}, Same true a b → P a → P b :=
    fun h ha => ⟨(sphericalReduced_same h).mp ha.1, (same_dots h).symm.trans ha.2⟩
  have hP_R : ∀ {a}, P a → reducedCentroid.R a := fun h => ⟨h.1, by omega⟩
  let V := Quot (fun a b : { d : Diagram // P d } => Plane a.1 b.1)
  have hfinV : Finite V := by
    refine Finite.of_injective
      (Quot.lift (fun a : { d : Diagram // P d } =>
          (Quot.mk _ ⟨a.1, sphericalReduced_imp_planar a.2.1, a.2.2⟩ : ReducedPlanarClass n))
        (fun _ _ h => Quot.sound h)) ?_
    intro x y hxy
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b hab => ?_)) hxy
    dsimp only at hab
    exact Quot.sound ((quot_plane_eq_iff (P := fun d => PlanarReduced d ∧ dots d = n)).mp hab)
  haveI : Fintype V := Fintype.ofFinite V
  let Pairs := CentroidSystem.PairSet reducedCentroid P hP_same
  let Diag := CentroidSystem.DiagSet reducedCentroid P hP_same
  let PairIdx := Σ i : Finset.Ico 1 n, NonRingClass i.1 × NonRingClass (n - i.1)
  have ePairs : Pairs ≃ PairIdx :=
    { toFun := fun p =>
        let u := p.1.1.out
        let v := p.1.2.out
        have hbu : BDiag u := by have := p.2.1; rw [← Quot.out_eq p.1.1] at this; exact this
        have hbv : BDiag v := by have := p.2.2.1; rw [← Quot.out_eq p.1.2] at this; exact this
        have hp : P (join (ring u) v) := by
          have := p.2.2.2; rw [← Quot.out_eq p.1.1, ← Quot.out_eq p.1.2] at this; exact this
        have hu1 : 1 ≤ dots u := bdiag_dots_pos hbu
        have hv1 : 1 ≤ dots v := bdiag_dots_pos hbv
        have hsum : dots u + dots v = n := by simpa [P, dots] using hp.2
        ⟨⟨dots u, Finset.mem_Ico.mpr ⟨hu1, by omega⟩⟩,
          (⟨Quot.mk _ ⟨u, hbu.1, rfl⟩, hbu.2.2⟩,
           ⟨Quot.mk _ ⟨v, hbv.1, by dsimp only; omega⟩, hbv.2.2⟩)⟩
      invFun := fun ⟨i, x, y⟩ =>
        ⟨(Quot.liftOn x.1 (fun a => Quot.mk Plane a.1) (fun _ _ h => Quot.sound h),
          Quot.liftOn y.1 (fun b => Quot.mk Plane b.1) (fun _ _ h => Quot.sound h)),
          by
            rcases x with ⟨x, hx⟩
            refine Quot.inductionOn x (fun a ha => ?_) hx
            exact ⟨a.2.1, fun he => by
              have hdt := plane_dots he; have hi1 := (Finset.mem_Ico.mp i.2).1
              rw [a.2.2, dots] at hdt; omega, ha⟩,
          by
            rcases y with ⟨y, hy⟩
            refine Quot.inductionOn y (fun b hb => ?_) hy
            exact ⟨b.2.1, fun he => by
              have hdt := plane_dots he; have hi2 := (Finset.mem_Ico.mp i.2).2
              rw [b.2.2, dots] at hdt; omega, hb⟩,
          by
            rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
            refine Quot.inductionOn x (fun a ha => Quot.inductionOn y (fun b hb => ?_) hy) hx
            have hi := Finset.mem_Ico.mp i.2
            have hba : BDiag a.1 := ⟨a.2.1, fun he => by
              have hdt := plane_dots he; rw [a.2.2, dots] at hdt; omega, ha⟩
            have hbb : BDiag b.1 := ⟨b.2.1, fun he => by
              have hdt := plane_dots he; rw [b.2.2, dots] at hdt; omega, hb⟩
            have hdn : dots (join (ring a.1) b.1) = n := by
              simp only [dots, a.2.2, b.2.2]; omega
            exact ⟨(sphericalReduced_iff_vcond (by omega)).mpr (vcond_of_bdiag_join_ring hba hbb),
              hdn⟩⟩
      left_inv := fun ⟨⟨u, v⟩, hbu, hbv, hp⟩ => by
        dsimp only; apply Subtype.ext; exact Prod.ext (Quot.out_eq u) (Quot.out_eq v)
      right_inv := fun ⟨i, ⟨x, hx⟩, ⟨y, hy⟩⟩ => by
        refine Quot.inductionOn x (fun a ha => Quot.inductionOn y (fun b hb => ?_) hy) hx
        dsimp only
        have hu := quot_plane_mk_out a.1
        have hv := quot_plane_mk_out b.1
        have hdu : dots (Quot.mk Plane a.1).out = i.1 := (plane_dots hu).trans a.2.2
        refine sigma_nonring_ext hdu ?_ ?_
        · have : ∀ {j : ℕ} (hj : j = i.1) (h1 : PlanarReduced (Quot.mk Plane a.1).out ∧ dots (Quot.mk Plane a.1).out = j)
              (h2 : ¬ IsSingleRing (Quot.mk _ ⟨(Quot.mk Plane a.1).out, h1⟩)),
              HEq (⟨Quot.mk _ ⟨(Quot.mk Plane a.1).out, h1⟩, h2⟩ : NonRingClass j)
                (⟨Quot.mk _ a, ha⟩ : NonRingClass i.1) := by
            intro j hj h1 h2; subst hj; exact heq_of_eq (Subtype.ext (Quot.sound hu))
          exact this hdu _ _
        · have : ∀ {j : ℕ} (hj : j = i.1) (h1 : PlanarReduced (Quot.mk Plane b.1).out ∧ dots (Quot.mk Plane b.1).out = n - j)
              (h2 : ¬ IsSingleRing (Quot.mk _ ⟨(Quot.mk Plane b.1).out, h1⟩)),
              HEq (⟨Quot.mk _ ⟨(Quot.mk Plane b.1).out, h1⟩, h2⟩ : NonRingClass (n - j))
                (⟨Quot.mk _ b, hb⟩ : NonRingClass (n - i.1)) := by
            intro j hj h1 h2; subst hj; exact heq_of_eq (Subtype.ext (Quot.sound hv))
          exact this hdu _ _ }
  have hfinPairs : Finite Pairs := Finite.of_equiv PairIdx ePairs.symm
  haveI : Fintype Pairs := Fintype.ofFinite Pairs
  have hfinDiag : Finite Diag :=
    Finite.of_injective (fun u : Diag => (⟨(u.1, u.1), u.2.1, u.2.1, u.2.2⟩ : Pairs))
      (fun u1 u2 h => Subtype.ext (congrArg (fun p => p.1.1) h))
  haveI : Fintype Diag := Fintype.ofFinite Diag
  have heq1 := reducedCentroid.centroid_card_identity P hP_same hP_R hfinV hfinPairs
  let Bad := { x : NonRingClass n // ¬ Quot.liftOn x.1 (fun d => SphericalReduced d.1)
    (fun _ _ h => propext (sphericalReduced_same (.flat h))) }
  let Good := { x : NonRingClass n // Quot.liftOn x.1 (fun d => SphericalReduced d.1)
    (fun _ _ h => propext (sphericalReduced_same (.flat h))) }
  have hGoodV : Fintype.card Good = Fintype.card V := by
    refine Fintype.card_congr
      { toFun := fun ⟨⟨x, _⟩, hx⟩ =>
          let a := x.out
          have hs : SphericalReduced a.1 := by
            have h' : Quot.liftOn (Quot.mk _ a) (fun d => SphericalReduced d.1)
                (fun _ _ h => propext (sphericalReduced_same (.flat h))) := by
              rw [Quot.out_eq x]; exact hx
            exact h'
          Quot.mk _ ⟨a.1, hs, a.2.2⟩
        invFun := fun y =>
          ⟨⟨Quot.liftOn y (fun a => Quot.mk _ ⟨a.1, sphericalReduced_imp_planar a.2.1, a.2.2⟩)
              (fun _ _ h => Quot.sound h),
            by
              refine Quot.inductionOn y fun a => ?_
              rintro ⟨c, hc⟩
              have hv := (sphericalReduced_iff_vcond (by omega)).mp a.2.1
              have hcode := (invariant hc).1
              have hcnt : (code a.1).count [] = 0 := by rw [hcode, code, circle]; simp
              have hcard : (code a.1).card = 1 := by rw [hcode, code, circle]; simp
              rcases hv.2 with h1 | h3 <;> omega⟩,
            by refine Quot.inductionOn y fun a => a.2.1⟩
        left_inv := fun ⟨⟨x, hx1⟩, hx2⟩ => by
          dsimp only; apply Subtype.ext; apply Subtype.ext; exact Quot.out_eq x
        right_inv := fun y => by
          refine Quot.inductionOn y fun a => ?_
          dsimp only
          exact Quot.sound (quot_sub_plane_mk_out ⟨a.1, sphericalReduced_imp_planar a.2.1, a.2.2⟩) }
  let toBad : Pairs → Bad := fun p =>
    let u := p.1.1.out
    let v := p.1.2.out
    have hbu : BDiag u := by have := p.2.1; rw [← Quot.out_eq p.1.1] at this; exact this
    have hbv : BDiag v := by have := p.2.2.1; rw [← Quot.out_eq p.1.2] at this; exact this
    have hp : P (join (ring u) v) := by
      have := p.2.2.2; rw [← Quot.out_eq p.1.1, ← Quot.out_eq p.1.2] at this; exact this
    ⟨⟨Quot.mk _ ⟨join (ring u) (ring v), ⟨hbu, hbv⟩, by simp only [dots]; exact hp.2⟩, by
      dsimp only [IsSingleRing]
      rw [exists_plane_ring_iff]
      intro ⟨hcard, _⟩
      simp [code, circle] at hcard⟩, by
      intro hs
      have hsame : Same true (join (ring u) (ring v)) (join (ring (ring v)) u) :=
        Same.infinity u (ring v) rfl
      exact (hs _ hsame).1.2.2 ⟨v, Plane.refl _⟩⟩
  have htoBad_spec : ∀ (u v : Diagram) (hbu : BDiag u) (hbv : BDiag v) (hp : P (join (ring u) v)),
      (toBad ⟨(Quot.mk Plane u, Quot.mk Plane v), hbu, hbv, hp⟩).1.1 =
        Quot.mk _ ⟨join (ring u) (ring v), ⟨hbu, hbv⟩, by simp only [dots]; exact hp.2⟩ := by
    intro u v hbu hbv hp
    exact Quot.sound (Plane.add (Plane.wrap (quot_plane_mk_out u)) (Plane.wrap (quot_plane_mk_out v)))
  have hBad_eq : 2 * Fintype.card Bad = Fintype.card Pairs + Fintype.card Diag := by
    let wP : Pairs → ℕ := fun p => if p.1.1 = p.1.2 then 2 else 1
    have hsum1 : (∑ p : Pairs, wP p) = Fintype.card Pairs + Fintype.card Diag := by
      have h1 : (∑ p : Pairs, wP p) =
          (∑ _p : Pairs, 1) + ∑ p : Pairs, if p.1.1 = p.1.2 then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by simp only [wP]; split_ifs <;> omega
      rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      congr 1
      rw [← Finset.card_filter]
      have hsub : (Finset.univ.filter fun p : Pairs => p.1.1 = p.1.2).card =
          Fintype.card { p : Pairs // p.1.1 = p.1.2 } := (Fintype.card_subtype _).symm
      rw [hsub]
      refine Fintype.card_congr
        { toFun := fun p => ⟨p.1.1.1, p.1.2.1, by
            have := p.1.2.2.2; rw [← p.2] at this; exact this⟩
          invFun := fun u => ⟨⟨(u.1, u.1), u.2.1, u.2.1, u.2.2⟩, rfl⟩
          left_inv := fun ⟨⟨⟨u, v⟩, _⟩, heq⟩ => by
            dsimp only at heq ⊢
            apply Subtype.ext; apply Subtype.ext; exact Prod.ext rfl heq
          right_inv := fun _ => rfl }
    have hsum2 : (∑ p : Pairs, wP p) = 2 * Fintype.card Bad := by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset Pairs) toBad]
      rw [mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun y _ => ?_
      rcases y with ⟨⟨y, hy1⟩, hy2⟩
      refine Quot.inductionOn y (fun a ha1 ha2 => ?_) hy1 hy2
      have hnotv : ¬ VCond a.1 := fun hv => ha2 ((sphericalReduced_iff_vcond (by omega)).mpr hv)
      have hcnt0 : (code a.1).count [] = 0 := by
        by_contra h; apply hnotv; exact ⟨a.2.1, Or.inl (by omega)⟩
      have hcard2 : (code a.1).card ≤ 2 := by
        by_contra h; apply hnotv; exact ⟨a.2.1, Or.inr (by omega)⟩
      have hbc : 2 ≤ (code a.1).card ∨ code a.1 = {[]} := (bcond_iff a.1).mp
        ⟨fun he => by have := plane_dots he; simp [dots] at this; omega, ha1⟩
      have hcard_eq2 : (code a.1).card = 2 := by
        rcases hbc with h2 | hdot
        · omega
        · rw [hdot, Multiset.count_singleton_self] at hcnt0; omega
      have hnotmem : [] ∉ code a.1 := Multiset.count_eq_zero.mp hcnt0
      have hne0_a : code a.1 ≠ 0 := fun h0 => by rw [h0, Multiset.card_zero] at hcard_eq2; omega
      obtain ⟨w1, hw1⟩ := Multiset.exists_mem_of_ne_zero hne0_a
      obtain ⟨x1, r1, hr1, hx1, rfl | ⟨u0, rfl⟩⟩ := extract a.1 w1 hw1
      · exfalso
        have : w1 = [] := by
          have : [] ∈ ({w1} : Region) := by rw [← hx1]; exact Multiset.mem_singleton_self _
          exact (Multiset.mem_singleton.mp this).symm
        exact hnotmem (this ▸ hw1)
      · have hcr1 : (code r1).card = 1 := by
          have := congrArg Multiset.card (invariant hr1).1
          rw [code, code, circle, Multiset.card_add, Multiset.card_singleton] at this
          omega
        have hr1_ndot : code r1 ≠ {[]} := by
          intro heq
          have hmem : [] ∈ code a.1 := by
            rw [(invariant hr1).1, code, heq, Multiset.mem_add]
            exact Or.inr (Multiset.mem_singleton_self _)
          exact hnotmem hmem
        obtain ⟨v0, hv0⟩ := (exists_plane_ring_iff r1).mpr ⟨hcr1, hr1_ndot⟩
        have hpa : Plane a.1 (join (ring u0) (ring v0)) := hr1.trans (Plane.add (.refl _) hv0)
        have hred2 := (plane_reduced hpa).mp a.2.1
        have hbu0 : BDiag u0 := hred2.1
        have hbv0 : BDiag v0 := hred2.2
        have hdsum : dots u0 + dots v0 = n := by
          have := plane_dots hpa; simp [dots] at this; omega
        have hp1 : P (join (ring u0) v0) :=
          ⟨(sphericalReduced_iff_vcond (by simp [dots]; omega)).mpr
            (vcond_of_bdiag_join_ring hbu0 hbv0), by simp [dots, hdsum]⟩
        have hp2 : P (join (ring v0) u0) := hP_same (Same.infinity u0 v0 rfl) hp1
        let p1 : Pairs := ⟨(Quot.mk Plane u0, Quot.mk Plane v0), hbu0, hbv0, hp1⟩
        let p2 : Pairs := ⟨(Quot.mk Plane v0, Quot.mk Plane u0), hbv0, hbu0, hp2⟩
        have hfib : Finset.univ.filter (fun p : Pairs =>
            toBad p = ⟨⟨Quot.mk _ a, ha1⟩, ha2⟩) = {p1, p2} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          rcases p with ⟨⟨u, v⟩, hbu, hbv, hp⟩
          refine Quot.inductionOn u (fun u1 => Quot.inductionOn v (fun v1 hbu1 hbv1 hp1' => ?_)) hbu hbv hp
          have hcond : BDiag u1 ∧ BDiag v1 ∧ dots u1 + dots v1 = n := ⟨hbu1, hbv1, hp1'.2⟩
          constructor
          · intro hto
            have heq_q := congrArg (fun z => z.1.1) hto
            rw [htoBad_spec u1 v1 hbu1 hbv1 hp1'] at heq_q
            have hpl : Plane (join (ring u1) (ring v1)) a.1 := quot_plane_eq_iff.mp heq_q
            have hc := (invariant (hpl.trans hpa)).1
            simp only [code, circle] at hc
            have hmem : (0 :: word (code u1)) ∈ ({0 :: word (code u0)} + {0 :: word (code v0)} : Region) := by
              rw [← hc]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
            rw [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at hmem
            rcases hmem with hu | hv
            · left
              have hu' : Plane u1 u0 := plane_iff_code.mpr (word_inj (by simpa using hu))
              have hv' : Plane v1 v0 := by
                rw [(invariant hu').1] at hc
                have hc' := add_left_cancel hc
                simp only [Multiset.singleton_inj, List.cons.injEq, true_and] at hc'
                exact plane_iff_code.mpr (word_inj hc')
              exact Subtype.ext (Prod.ext (Quot.sound hu') (Quot.sound hv'))
            · right
              have hu' : Plane u1 v0 := plane_iff_code.mpr (word_inj (by simpa using hv))
              have hv' : Plane v1 u0 := by
                rw [(invariant hu').1, add_comm ({0 :: word (code u0)} : Region)] at hc
                have hc' := add_left_cancel hc
                simp only [Multiset.singleton_inj, List.cons.injEq, true_and] at hc'
                exact plane_iff_code.mpr (word_inj hc')
              exact Subtype.ext (Prod.ext (Quot.sound hu') (Quot.sound hv'))
          · rintro (heq | heq)
            · have hu' : Plane u1 u0 := by
                have := congrArg (fun z => z.1.1) heq
                have hc := congrArg (Quot.lift code (fun _ _ e => (invariant e).1)) this
                exact plane_iff_code.mpr hc
              have hv' : Plane v1 v0 := by
                have := congrArg (fun z => z.1.2) heq
                have hc := congrArg (Quot.lift code (fun _ _ e => (invariant e).1)) this
                exact plane_iff_code.mpr hc
              apply Subtype.ext; apply Subtype.ext
              rw [htoBad_spec u1 v1 hbu1 hbv1 hp1']
              exact Quot.sound ((Plane.add (Plane.wrap hu') (Plane.wrap hv')).trans hpa.symm)
            · have hu' : Plane u1 v0 := by
                have := congrArg (fun z => z.1.1) heq
                have hc := congrArg (Quot.lift code (fun _ _ e => (invariant e).1)) this
                exact plane_iff_code.mpr hc
              have hv' : Plane v1 u0 := by
                have := congrArg (fun z => z.1.2) heq
                have hc := congrArg (Quot.lift code (fun _ _ e => (invariant e).1)) this
                exact plane_iff_code.mpr hc
              apply Subtype.ext; apply Subtype.ext
              rw [htoBad_spec u1 v1 hbu1 hbv1 hp1']
              exact Quot.sound (((Plane.add (Plane.wrap hu') (Plane.wrap hv')).trans
                (Plane.comm _ _)).trans hpa.symm)
        rw [hfib]
        by_cases heq12 : p1 = p2
        · rw [heq12, Finset.pair_eq_singleton, Finset.sum_singleton]
          have huv : Quot.mk Plane u0 = Quot.mk Plane v0 :=
            congrArg (fun z => z.1.1) heq12
          simp [wP, p2, huv]
        · have huv : Quot.mk Plane u0 ≠ Quot.mk Plane v0 := by
            intro h; apply heq12; apply Subtype.ext; exact Prod.ext h h.symm
          rw [Finset.sum_pair heq12]
          simp [wP, p1, p2, huv, Ne.symm huv]
    omega
  have hNR_split : Fintype.card (NonRingClass n) = Fintype.card Good + Fintype.card Bad := by
    have h := card_subtype_add_compl (fun x : NonRingClass n =>
      Quot.liftOn x.1 (fun d => SphericalReduced d.1)
        (fun _ _ h => propext (sphericalReduced_same (.flat h))))
    change Fintype.card Good + Fintype.card Bad = Fintype.card (NonRingClass n) at h
    omega
  have hcardPairs : Nat.card Pairs =
      ∑ i ∈ Finset.Ico 1 n, (reducedPlanarCount i / 2) * (reducedPlanarCount (n - i) / 2) := by
    rw [Nat.card_congr ePairs, Nat.card_eq_fintype_card]
    simp only [PairIdx, Fintype.card_sigma, Fintype.card_prod]
    rw [Finset.sum_coe_sort (Finset.Ico 1 n)
      (fun i => Fintype.card (NonRingClass i) * Fintype.card (NonRingClass (n - i)))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 := (Finset.mem_Ico.mp hi).1
    have hi2 := (Finset.mem_Ico.mp hi).2
    rw [hbn i hi1, hbn (n - i) (by omega)]
  have hbn_n := hbn n hn
  have heq1' : 2 * reducedSphericalCount n + Fintype.card Pairs =
      2 * Fintype.card V + Fintype.card Diag := by
    simpa only [reducedSphericalCount, Nat.card_eq_fintype_card] using heq1
  rw [Nat.card_eq_fintype_card] at hcardPairs
  omega

end OMA.P_mo_393670_c3

open OMA.S_mo_393670_c3 OMA.P_mo_393670_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_393670_c3.main := by
  refine ⟨part_canonical, finite_general, base_general_zero, planar_recurrence,
    general_spherical_formula, finite_reduced, base_reduced_zero, ?_⟩
  intro n hn
  refine ⟨?_, reduced_planar_recurrence n hn, reduced_spherical_formula n hn⟩
  rw [reduced_planar_double n hn]
  exact dvd_mul_right 2 _
