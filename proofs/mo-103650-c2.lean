import OMAStatements.S_mo_103650_c2

open OMA.S_mo_103650_c2
open SimpleGraph

namespace OMA

noncomputable section

private def toOption {V : Type} {G : SimpleGraph V} {m : ℕ} (p : Parts G m) :
    Coloring G m := by
  classical
  refine ⟨fun x => if hx : x ∈ p.1 then some (p.2.1 ⟨x, hx⟩) else none, ?_⟩
  intro x y ha he
  by_cases hx : x ∈ p.1
  · by_cases hy : y ∈ p.1
    · simp [hx, hy] at he
      exact (p.2.2 ⟨x, hx⟩ ⟨y, hy⟩ ha he).elim
    · simp [hx, hy] at he
  · simp [hx]

private theorem hasColor {α : Type} {o : Option α} (h : o ≠ none) : o.isSome := by
  cases o with
  | none => exact (h rfl).elim
  | some => rfl

private def toPart {V : Type} {G : SimpleGraph V} {m : ℕ} (c : Coloring G m) :
    Parts G m := by
  refine ⟨{x | c.1 x ≠ none}, ⟨fun x => (c.1 x).get (hasColor x.2), ?_⟩⟩
  intro x y ha he
  have hx := Option.some_get (hasColor x.2)
  have hy := Option.some_get (hasColor y.2)
  exact x.2 (c.2 x y ha (hx.symm.trans ((congrArg some he).trans hy)))

private theorem option_part {V : Type} {G : SimpleGraph V} {m : ℕ} (c : Coloring G m) :
    toOption (toPart c) = c := by
  classical
  apply Subtype.ext
  funext x
  simp only [toOption]
  split
  · exact Option.some_get _
  · rename_i hx
    exact (not_ne_iff.mp (show ¬ c.1 x ≠ none from hx)).symm

private theorem option_injective {V : Type} {G : SimpleGraph V} {m : ℕ} :
    Function.Injective (@toOption V G m) := by
  classical
  intro p q h
  have hh (x : V) := congrFun (congrArg Subtype.val h) x
  have hs : p.1 = q.1 := by
    ext x
    have he := hh x
    by_cases hp : x ∈ p.1 <;> by_cases hq : x ∈ q.1 <;>
      simp only [toOption, dif_pos, dif_neg, hp, hq] at he <;>
      simp_all
  obtain ⟨S, p⟩ := p
  obtain ⟨T, q⟩ := q
  change S = T at hs
  subst T
  congr 1
  apply Subtype.ext
  funext x
  simpa [toOption, x.2] using hh x

private def patterns {V : Type} (G : SimpleGraph V) :=
  Σ S : Set V, {r : Setoid S // ∀ x y : S, G.Adj x y → ¬ r.r x y}

private instance {V : Type} [Finite V] (G : SimpleGraph V) : Finite (patterns G) := by
  classical
  letI (S : Set V) : Finite (Setoid S) :=
    Finite.of_injective (fun r : Setoid S => r.r) (by
      intro a b h
      cases a
      cases b
      cases h
      rfl)
  unfold patterns
  infer_instance

private def encode {V : Type} {G : SimpleGraph V} {m : ℕ} (p : Parts G m) :
    Σ a : patterns G, Quotient a.2.1 ↪ Fin m :=
  ⟨⟨p.1, ⟨Setoid.ker p.2.1, p.2.2⟩⟩,
    ⟨Quotient.lift p.2.1 (fun _ _ h => h), by
      intro a b h
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact Quotient.sound h⟩⟩

private def decode {V : Type} {G : SimpleGraph V} {m : ℕ}
    (a : Σ a : patterns G, Quotient a.2.1 ↪ Fin m) : Parts G m :=
  ⟨a.1.1, ⟨fun x => a.2 (Quotient.mk _ x), fun x y h he =>
    a.1.2.2 x y h (Quotient.exact (a.2.injective he))⟩⟩

private theorem pattern_ext {V : Type} {G : SimpleGraph V} {m : ℕ} {S : Set V}
    (a b : {r : Setoid S // ∀ x y : S, G.Adj x y → ¬ r.r x y})
    (f : Quotient a.1 ↪ Fin m) (g : Quotient b.1 ↪ Fin m)
    (hr : a = b) (he : ∀ x, f (Quotient.mk _ x) = g (Quotient.mk _ x)) :
    (⟨⟨S, a⟩, f⟩ : Σ a : patterns G, Quotient a.2.1 ↪ Fin m) = ⟨⟨S, b⟩, g⟩ := by
  subst b
  have hf : f = g := by
    apply Function.Embedding.ext
    intro x
    exact Quotient.inductionOn x he
  subst g
  rfl

private theorem encode_decode {V : Type} {G : SimpleGraph V} {m : ℕ}
    (a : Σ a : patterns G, Quotient a.2.1 ↪ Fin m) : encode (decode a) = a := by
  obtain ⟨⟨S, r⟩, e⟩ := a
  apply pattern_ext
  · apply Subtype.ext
    ext x y
    change e (Quotient.mk _ x) = e (Quotient.mk _ y) ↔ r.1.r x y
    exact ⟨fun h => Quotient.exact (e.injective h), fun h => congrArg e (Quotient.sound h)⟩
  · intro x
    rfl

private def falling (n : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C ((i : ℤ) + 1))

private theorem falling_eval (n m : ℕ) :
    (falling n).eval ((m : ℤ) + 1) = (m.descFactorial n : ℤ) := by
  rw [falling, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, add_sub_add_right_eq_sub]
  by_cases h : n ≤ m
  · rw [Nat.descFactorial_eq_prod_range]
    push_cast
    apply Finset.prod_congr rfl
    intro i hi
    rw [Int.ofNat_sub (Nat.le_trans (Nat.le_of_lt (Finset.mem_range.mp hi)) h)]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m < n)) (sub_self _)

private theorem card_poly {V : Type} [Finite V] (G : SimpleGraph V) :
    ∃ p : Polynomial ℤ, ∀ m : ℕ,
      Module.finrank ℚ (A G m) = Nat.card (Coloring G m) ∧
      p.eval ((m : ℤ) + 1) = (Module.finrank ℚ (A G m) : ℤ) := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite (patterns G)
  refine ⟨∑ a : patterns G, falling (Nat.card (Quotient a.2.1)), fun m => ?_⟩
  letI := Fintype.ofFinite (Coloring G m)
  have hd : Module.finrank ℚ (A G m) = Nat.card (Coloring G m) := by
    rw [Nat.card_eq_fintype_card, Module.finrank_fintype_fun_eq_card]
  refine ⟨hd, ?_⟩
  letI (a : patterns G) := Fintype.ofFinite (Quotient a.2.1)
  let E : Parts G m ≃ (Σ a : patterns G, Quotient a.2.1 ↪ Fin m) :=
    { toFun := encode
      invFun := decode
      left_inv := fun _ => rfl
      right_inv := encode_decode }
  let B : Parts G m ≃ Coloring G m :=
    Equiv.ofBijective toOption ⟨option_injective, fun c => ⟨toPart c, option_part c⟩⟩
  rw [hd, Nat.card_congr (B.symm.trans E), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [Polynomial.eval_finsetSum, falling_eval, Nat.card_eq_fintype_card, Fintype.card_embedding_eq]

private theorem collapse_val {V : Type} {u v x : V} (h : u ≠ v) (hx : x ≠ v) :
    (collapse h x).val = x := by
  simp [collapse, hx]

private theorem collapse_end {V : Type} {u v : V} (h : u ≠ v) :
    collapse h v = collapse h u := by
  apply Subtype.ext
  simp [collapse, h]

private theorem collapse_coe {V : Type} {u v : V} (h : u ≠ v) (a : {w // w ≠ v}) :
    collapse h a.1 = a := Subtype.ext (collapse_val h a.2)

private theorem collapse_same {V : Type} {u v x y : V} (h : u ≠ v)
    (hne : x ≠ y) (he : collapse h x = collapse h y) : s(x,y) = s(u,v) := by
  by_cases hx : x = v
  · subst x
    have hy : y ≠ v := Ne.symm hne
    rw [collapse_end h] at he
    have hh := congrArg Subtype.val he
    rw [collapse_val h h, collapse_val h hy] at hh
    subst y
    exact Sym2.eq_swap
  · by_cases hy : y = v
    · subst y
      rw [collapse_end h] at he
      have hh := congrArg Subtype.val he
      rw [collapse_val h hx, collapse_val h h] at hh
      subst x
      rfl
    · exact (hne ((collapse_val h hx).symm.trans
        ((congrArg Subtype.val he).trans (collapse_val h hy)))).elim

section Edge
variable {V : Type} {G : SimpleGraph V} {u v : V} (h : G.Adj u v)

private def del {m : ℕ} (c : Coloring G m) : Coloring (G.deleteEdges {s(u,v)}) m :=
  ⟨c.1, fun x y ha => c.2 x y ha.1⟩

private def liftC {m : ℕ} (c : Coloring (contract G h.ne) m) : Coloring (G.deleteEdges {s(u,v)}) m :=
  ⟨fun x => c.1 (collapse h.ne x), fun x y ha he =>
    c.2 _ _ ⟨fun hh => (SimpleGraph.deleteEdges_adj.mp ha).2 (Set.mem_singleton_iff.mpr (collapse_same h.ne ha.1.ne hh)),
      x, y, ha.1, rfl, rfl⟩ he⟩

private def zeroU {m : ℕ} (c : Coloring (contract G h.ne) m) : Prop :=
  c.1 (collapse h.ne u) = none

private def liftE {m : ℕ} (c : Coloring (extract G u v) m) : Coloring (contract G h.ne) m := by
  classical
  refine ⟨fun a => if ha : a.1 ≠ u then c.1 ⟨a.1, ha, a.2⟩ else none, ?_⟩
  intro a b hab he
  by_cases ha : a.1 ≠ u
  · by_cases hb : b.1 ≠ u
    · obtain ⟨_, x, y, hxy, hx, hy⟩ := hab
      have pre (z : V) (d : {w // w ≠ v}) (hd : d.1 ≠ u)
          (hz : collapse h.ne z = d) : z = d.1 := by
        by_cases hv : z = v
        · subst z
          rw [collapse_end h.ne] at hz
          exact (hd ((congrArg Subtype.val hz).symm.trans (collapse_val h.ne h.ne))).elim
        · exact (collapse_val h.ne hv).symm.trans (congrArg Subtype.val hz)
      rw [pre x a ha hx, pre y b hb hy] at hxy
      simp only [dif_pos ha, dif_pos hb] at he ⊢
      exact c.2 ⟨a.1, ha, a.2⟩ ⟨b.1, hb, b.2⟩ hxy he
    · simpa [hb] using he
  · simp [ha]

private def restE {m : ℕ} (c : Coloring (contract G h.ne) m) : Coloring (extract G u v) m :=
  ⟨fun a => c.1 ⟨a.1, a.2.2⟩, fun x y ha he =>
    c.2 ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩
      ⟨fun hh => (show G.Adj x.1 y.1 from ha).ne (congrArg (fun a : {w : V // w ≠ v} => a.1) hh),
        x.1, y.1, ha, collapse_coe h.ne ⟨x.1, x.2.2⟩, collapse_coe h.ne ⟨y.1, y.2.2⟩⟩ he⟩

private theorem extE {m : ℕ} (c : Coloring (contract G h.ne) m) (hc : zeroU h c) :
    liftE h (restE h c) = c := by
  classical
  apply Subtype.ext
  funext a
  change (if ha : a.1 ≠ u then (restE h c).1 ⟨a.1, ha, a.2⟩ else none) = c.1 a
  split
  · rfl
  · have ha : a = collapse h.ne u :=
      Subtype.ext ((not_ne_iff.mp ‹¬ a.1 ≠ u›).trans (collapse_val h.ne h.ne).symm)
    exact (congrArg c.1 ha).trans hc |>.symm

private theorem liftE_zero {m : ℕ} (c : Coloring (extract G u v) m) : zeroU h (liftE h c) := by
  classical
  simp [zeroU, liftE, collapse_val h.ne h.ne]

private theorem rest_liftE {m : ℕ} (c : Coloring (extract G u v) m) : restE h (liftE h c) = c := by
  classical
  apply Subtype.ext
  funext a
  simp [restE, liftE, a.2.1]

private theorem liftC_inj {m : ℕ} : Function.Injective (@liftC V G u v h m) := by
  intro a b he
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val he) x.1
  simpa [liftC, collapse_coe h.ne x] using hh

include h in
private theorem good_iff {m : ℕ} (c : Coloring (G.deleteEdges {s(u,v)}) m) :
    Valid G c.1 ↔ c.1 u = c.1 v → c.1 u = none := by
  refine ⟨fun hc => hc u v h, ?_⟩
  intro hc x y ha he
  by_cases hh : s(x,y) = s(u,v)
  · rcases Sym2.eq_iff.mp hh with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simpa [hx, hy] using hc (by simpa [hx, hy] using he)
    · subst x
      subst y
      exact he.trans (hc he.symm)
  · exact c.2 x y (SimpleGraph.deleteEdges_adj.mpr ⟨ha, fun hm => hh (Set.mem_singleton_iff.mp hm)⟩) he

private def restC {m : ℕ} (c : Coloring (G.deleteEdges {s(u,v)}) m) (he : c.1 u = c.1 v) : Coloring (contract G h.ne) m := by
  have key (x : V) : c.1 (collapse h.ne x).1 = c.1 x := by
    by_cases hx : x = v
    · subst x
      rw [collapse_end h.ne, collapse_val h.ne h.ne, he]
    · rw [collapse_val h.ne hx]
  refine ⟨fun a => c.1 a.1, ?_⟩
  intro a b ⟨hne, x, y, ha, hx, hy⟩ hh
  subst a
  subst b
  change c.1 (collapse h.ne x).1 = c.1 (collapse h.ne y).1 at hh
  change c.1 (collapse h.ne x).1 = none
  rw [key, key] at hh
  rw [key]
  apply c.2 x y (SimpleGraph.deleteEdges_adj.mpr ⟨ha, ?_⟩) hh
  intro hs
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hs) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne (collapse_end h.ne).symm
  · exact hne (collapse_end h.ne)

private theorem lift_restC {m : ℕ} (c : Coloring (G.deleteEdges {s(u,v)}) m) (he : c.1 u = c.1 v) :
    liftC h (restC h c he) = c := by
  apply Subtype.ext
  funext x
  change c.1 (collapse h.ne x).1 = c.1 x
  by_cases hx : x = v
  · subst x
    rw [collapse_end h.ne, collapse_val h.ne h.ne, he]
  · rw [collapse_val h.ne hx]

private theorem liftC_good {m : ℕ} (c : Coloring (contract G h.ne) m) :
    Valid G (liftC h c).1 ↔ zeroU h c := by
  rw [good_iff h]
  change (c.1 (collapse h.ne u) = c.1 (collapse h.ne v) → zeroU h c) ↔ zeroU h c
  rw [collapse_end h.ne]
  simp

private def iArrow : Arrow G (G.deleteEdges {s(u,v)}) := by
  classical
  refine ⟨fun m => ⟨⟨fun f c => if hc : Valid G c.1 then f ⟨c.1, hc⟩ else 0, ?_⟩, ?_⟩, ?_⟩
  · intro f g
    funext c
    by_cases hc : Valid G c.1 <;> simp [hc]
  · intro a f
    funext c
    change (if hc : Valid G c.1 then (a • f) ⟨c.1, hc⟩ else 0) = _
    by_cases hc : Valid G c.1 <;> simp [hc]
  · intro m n e f
    funext c
    have H : Valid G (recolor e c).1 ↔ Valid G c.1 := by
      constructor
      · intro hc x y ha he
        simpa [recolor] using hc x y ha (congrArg (Option.map e) he)
      · intro hc x y ha he
        simp [recolor, hc x y ha (Option.map_injective e.injective he)]
    simp only [pull, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hc : Valid G c.1
    · rw [dif_pos (H.mpr hc), dif_pos hc]
      rfl
    · rw [dif_neg (hc ∘ H.mp), dif_neg hc]

private def jArrow : Arrow (G.deleteEdges {s(u,v)}) (contract G h.ne) := by
  classical
  refine ⟨fun m => ⟨⟨fun f c => if zeroU h c then 0 else f (liftC h c), ?_⟩, ?_⟩, ?_⟩
  · intro f g
    funext c
    by_cases hc : zeroU h c <;> simp [hc]
  · intro a f
    funext c
    change (if zeroU h c then 0 else (a • f) (liftC h c)) = _
    by_cases hc : zeroU h c <;> simp [hc]
  · intro m n e f
    funext c
    have H : zeroU h (recolor e c) ↔ zeroU h c := by simp [zeroU, recolor]
    have L : liftC h (recolor e c) = recolor e (liftC h c) := rfl
    simp [pull, H, L]

private def kArrow : Arrow (contract G h.ne) (extract G u v) := by
  classical
  refine ⟨fun m => ⟨⟨fun f c => f (liftE h c), fun _ _ => rfl⟩, fun _ _ => rfl⟩, ?_⟩
  intro m n e f
  funext c
  have H : liftE h (recolor e c) = recolor e (liftE h c) := by
    apply Subtype.ext
    funext x
    by_cases hx : x.1 = u <;> simp [liftE, recolor, hx]
  simp [pull, H]

private theorem exact_edge :
    ∃ (i : Arrow G (G.deleteEdges {s(u,v)})) (j : Arrow (G.deleteEdges {s(u,v)}) (contract G h.ne)) (k : Arrow (contract G h.ne) (extract G u v)),
      ∀ m, Function.Injective (i.app m) ∧
        LinearMap.range (i.app m) = LinearMap.ker (j.app m) ∧
        LinearMap.range (j.app m) = LinearMap.ker (k.app m) ∧
        Function.Surjective (k.app m) := by
  classical
  refine ⟨iArrow (G := G) (u := u) (v := v), jArrow h, kArrow h, fun m => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro f g he
    funext c
    have hh := congrFun he (del (u := u) (v := v) c)
    simpa [iArrow, del, c.2] using hh
  · ext f
    change (∃ g, (iArrow (G := G) (u := u) (v := v)).app m g = f) ↔ (jArrow h).app m f = 0
    constructor
    · rintro ⟨g, rfl⟩
      funext c
      by_cases hc : zeroU h c <;> simp [jArrow, iArrow, hc, liftC_good h]
    · intro hf
      refine ⟨fun c => f (del (u := u) (v := v) c), ?_⟩
      funext c
      by_cases hc : Valid G c.1
      · simp [iArrow, hc, del]
      · have hh := congrFun hf (restC h c (by
          by_contra hn
          exact hc ((good_iff h c).mpr fun he => (hn he).elim)))
        have hr := lift_restC h c (by
          by_contra hn
          exact hc ((good_iff h c).mpr fun he => (hn he).elim))
        have hz : ¬ zeroU h (restC h c _) := fun hz =>
          hc (hr ▸ (liftC_good h _).mpr hz)
        simpa [iArrow, jArrow, hc, hz, hr] using hh.symm
  · ext f
    change (∃ g, (jArrow h).app m g = f) ↔ (kArrow h).app m f = 0
    constructor
    · rintro ⟨g, rfl⟩
      funext c
      simp [kArrow, jArrow, liftE_zero h]
    · intro hf
      refine ⟨fun c => if he : ∃ a : Coloring (contract G h.ne) m, liftC h a = c then f (Classical.choose he) else 0, ?_⟩
      funext c
      by_cases hc : zeroU h c
      · have hh := congrFun hf (restE h c)
        simpa [jArrow, kArrow, hc, extE h c hc] using hh.symm
      · have he : ∃ a : Coloring (contract G h.ne) m, liftC h a = liftC h c := ⟨c, rfl⟩
        have hh := liftC_inj h (Classical.choose_spec he)
        change (if zeroU h c then 0 else (if he : ∃ a, liftC h a = liftC h c then f (Classical.choose he) else 0)) = f c
        rw [if_neg hc, dif_pos he, hh]
  · intro f
    exact ⟨fun c => f (restE h c), funext fun c => congrArg f (rest_liftE h c)⟩

end Edge

end
end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_103650_c2.main := by
  classical
  refine ⟨fun V _ G => ⟨?_, ?_, ?_, card_poly G⟩, fun V _ G u v h => exact_edge h⟩
  · refine ⟨fun _ => Equiv.ofBijective toOption ⟨option_injective,
      fun c => ⟨toPart c, option_part c⟩⟩, ?_⟩
    intro m n e p
    apply Subtype.ext
    funext x
    change (toOption (mapParts e p)).1 x = (recolor e (toOption p)).1 x
    by_cases hx : x ∈ p.1 <;> simp [toOption, recolor, mapParts, hx]
  · intro m
    apply LinearMap.ext
    intro f
    funext c
    apply congrArg f
    apply Subtype.ext
    funext x
    cases hx : c.1 x <;> simp [recolor, hx]
  · intro l m n e d
    apply LinearMap.ext
    intro f
    funext c
    apply congrArg f
    apply Subtype.ext
    funext x
    cases hx : c.1 x <;> simp [recolor, hx]
